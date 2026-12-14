// Mbarrier phases with no bar.sync (#1697): the patterns thread_phased accepts (bad = 0), each with one link of what the
// threads know removed (bad = 1). Built for sm_90a, loaded by phases.py. err: wrong words, timeouts, thread-chunks.
typedef unsigned u32; typedef unsigned long long u64;
#define OP(s) asm volatile(s:::"memory")
#define BAR(id,n) asm volatile("bar.sync %0,%1;"::"r"(id),"r"(n):"memory")
static __device__ u32 sh(const volatile void*p){u32 a;asm volatile("{.reg .u64 a;cvta.to.shared.u64 a,%1;cvt.u32.u64 %0,a;}":"=r"(a):"l"((u64)p));return a;}
static __device__ void minit(u32 m,u32 n){asm volatile("mbarrier.init.shared::cta.b64 [%0],%1;"::"r"(m),"r"(n):"memory");}
static __device__ void arrive(u32 m){asm volatile("mbarrier.arrive.shared::cta.b64 _,[%0];"::"r"(m):"memory");}
static __device__ void expect(u32 m){asm volatile("mbarrier.arrive.expect_tx.shared::cta.b64 _,[%0],2048;"::"r"(m):"memory");}
static __device__ void load(u32 d,const float*s,u32 m){asm volatile("cp.async.bulk.shared::cluster.global.mbarrier::complete_tx::bytes [%0],[%1],2048,[%2];"::"r"(d),"l"(s),"r"(m):"memory");}
static __device__ u32 mwait(u32 m,u32 parity,volatile u32*stop){ // 1 when the budget ran out or another thread's did
  u64 t=clock64(); u32 ok=0;
  do{ asm volatile("{.reg .pred P;mbarrier.try_wait.parity.shared::cta.b64 P,[%1],%2;selp.b32 %0,1,0,P;}":"=r"(ok):"r"(m),"r"(parity):"memory"); if(!ok&&*stop)return 1; }while(!ok&&clock64()-t<20000000);
  if(!ok)*stop=1; return !ok;
}
static __device__ u32 mix(u32 x){x^=x>>16;x*=0x7feb352d;x^=x>>15;x*=0x846ca68b;return x^(x>>16);}
static __device__ void spin(u32 n){u64 t=clock64();while(clock64()-t<n);}
enum{LEAD_TX,STAGE_RING,CONVERTER,LEAD_WAIT,RING_OVER_TX};
// 256 threads, two roles of 128. Chunk g loads 512 equal words val(c(g)).
extern "C" __global__ void phases(u32*err,const float*G,u32 chunks,u32 test,u32 bad,u32 n,u32 seed){
  extern __shared__ __align__(128) float S[]; u32 t=threadIdx.x,w=t/32,r1=t>>7,i=t&127,wrong=0,late=0,done=0;
  volatile u32*stop=(volatile u32*)(S+30); volatile float*D=S+32; const u32 m0=sh(S),d0=sh(D);
  #define FULL(s) (m0+8*(s))
  #define EMPTY(s) (m0+24+8*(s))
  #define RAW(s) (m0+48+8*(s))
  #define STAGE(s) (d0+2048*(s))
  #define CH(g) (mix(seed+(g)*977+blockIdx.x*7919)%chunks)
  #define VAL(g) ((float)(1+(CH(g)&1023)))
  #define W(m,q) (late||(late=mwait(m,q,stop)))
  if(t==0){*stop=0; for(u32 s=0;s<3;s++){minit(FULL(s),test==CONVERTER?128:1);minit(EMPTY(s),128);minit(RAW(s),1);} OP("fence.mbarrier_init.release.cluster;");}
  BAR(0,256);
  #define JIT(g) do{u32 h=mix(seed+(g)*31+w*131071+blockIdx.x);if(!(h&3))spin((h>>4)%3000);}while(0)
  if(test==LEAD_TX){ // one thread expects and loads, then its whole role waits. bad: the role skips every odd phase's wait, so it waits for phase g+1 without knowing that phase g is complete
    if(!r1)for(u32 g=0;g<2*n;g+=2,done++){
      if(i==0){expect(FULL(0));load(STAGE(0),G+512*CH(g),FULL(0));}
      if(!bad){W(FULL(0),0);JIT(g);if(!late)wrong+=D[i+384]!=VAL(g);}
      BAR(1,128); if(i==0){W(FULL(0),0);expect(FULL(0));load(STAGE(0),G+512*CH(g+1),FULL(0));}
      W(FULL(0),1); float x=D[i+384]; if(!late)wrong+=x!=VAL(g+1);
      BAR(1,128); if(*stop)break; BAR(1,128); }
  } else if(test==STAGE_RING||test==RING_OVER_TX){ // ring of 2: the consumer arrives on a stage's empty mbarrier again one ring later, with no barrier. bad: it skips the full wait in every other ring.
    // Then the producer can expect on a full mbarrier whose copy is still in flight: an arrival on a used-up count (RING_OVER_TX, may trap). STAGE_RING's bad form prevents that: its producer also waits for full.
    if(t==0)for(u32 g=0;g<n&&!late;g++,done++){u32 s=g&1,p=g>>1&1; if(W(EMPTY(s),!p))break; if(bad&&test==STAGE_RING&&g>1&&W(FULL(s),!p))break; expect(FULL(s));load(STAGE(s),G+512*CH(g),FULL(s));}
    if(t==0&&bad&&test==STAGE_RING&&!late)for(u32 g=n-2;g<n;g++)W(FULL(g&1),g>>1&1); // the last copies land
    if(r1)for(u32 g=0;g<n&&!late;g++,done++){u32 s=g&1,p=g>>1&1; if(!bad||!p){if(W(FULL(s),p))break;} JIT(g); if(!bad||!p)wrong+=D[512*s+i+384]!=VAL(g); arrive(EMPTY(s));}
  } else if(test==CONVERTER){ // role 0 converts raw stage s to output stage 3+s and arrives on full; with no barrier its thread 0 then waits for a free stage and loads two chunks ahead. bad: without that wait
    #define ISSUE(g) do{u32 q=(g)%3;if((g)<n&&!late){if(!(bad&&(g)>2)&&W(EMPTY(q),!((g)/3&1)))break;expect(RAW(q));load(STAGE(q),G+512*CH(g),RAW(q));}}while(0)
    if(t==0){ISSUE(0);ISSUE(1);}
    for(u32 g=0;g<n&&!late;g++,done++){u32 s=g%3,p=g/3&1; volatile float*R=D+512*s,*O=D+512*(3+s);
      if(!r1){ if(W(RAW(s),p))break; JIT(g); for(u32 k=i;k<512;k+=128)O[k]=R[k]+.5f; arrive(FULL(s)); if(t==0)ISSUE(g+2); }
      else { if(W(FULL(s),p))break; JIT(g); for(u32 k=i;k<512;k+=128)wrong+=O[k^64]!=VAL(g)+.5f; arrive(EMPTY(s)); } }
  } else { // LEAD_WAIT: every thread of role 1 waits before it reads; bad: one thread waits for its role
    if(t==0){expect(FULL(0));load(STAGE(0),G+512*CH(0),FULL(0));} if(r1){if(!bad||i==0)W(FULL(0),0); float x=D[i]; if(!late)wrong+=x!=VAL(0); done++;}
  }
  if(test==LEAD_WAIT&&t==0)late=mwait(FULL(0),0,stop); // the load lands before the block ends
  BAR(0,256); spin(100000); BAR(0,256); // a hazard form may leave a copy in flight
  atomicAdd(&err[0],wrong);atomicAdd(&err[1],late);atomicAdd(&err[2],done);
}
