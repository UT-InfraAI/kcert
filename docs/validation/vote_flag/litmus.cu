// Litmus for the warp vote through flag words (#1702, ActVoteStore / ActVoteRead of spec/machine/EpochStep.v, and P7,
// spec/target/PtxVoteSync.v). bad=1 commits the hazard the monitor rejects; bad=0 is the same code with the missing step added.
// err[0]: thread-rounds with a wrong decision. err[1]: rounds in which two checked threads of the block decided differently.
// err[2]: thread-rounds checked.
#include <cstdint>
typedef uint32_t u32; typedef uint64_t u64;
#define BAR(id,n) asm volatile("bar.sync %0, %1;"::"r"(id),"r"(n):"memory")
#define ALL() asm volatile("bar.sync 0;":::"memory")
static __device__ u32 mix(u32 x){x^=x>>16;x*=0x7feb352du;x^=x>>15;x*=0x846ca68bu;return x^(x>>16);}
static __device__ void spin(u32 n){u64 t=clock64();while(clock64()-t<n);}
static __device__ void jit(u32 h){spin((h>>8)%((h&7)?300:6000));}  // warp-wide random delay
static __device__ u32 vote_all(bool p){u32 r,q=p;asm volatile("{.reg .pred a,b;setp.ne.b32 a,%1,0;vote.sync.all.pred b,a,0xffffffff;selp.b32 %0,1,0,b;}":"=r"(r):"r"(q));return r;}
static __device__ u32 vote_any(bool p){u32 r,q=p;asm volatile("{.reg .pred a,b;setp.ne.b32 a,%1,0;vote.sync.any.pred b,a,0xffffffff;selp.b32 %0,1,0,b;}":"=r"(r):"r"(q));return r;}
enum{ SAME_ROLE,OTHER_ROLE,WRONG_BAR,OVERWRITE,STALE,PARTIAL,BARE_VOTE,P7_VOTE };
// 128 threads. Role 0: warps 0,1; role 1: warps 2,3. F: flag words 0..3, one per warp. fail: the thread whose guard fails, or none.
// Every round starts from words that hold the opposite decision.
extern "C" __global__ void vote_litmus(u32*err,u32 test,u32 bad,u32 rounds,u32 seed){
  extern __shared__ __align__(128) u32 S[]; volatile u32*F=S,*D=S+32,*P=S+192; u32 t=threadIdx.x,w=t/32,lane=t&31,r1=w>>1,wrong=0,split=0,n=0;
  for(u32 r=0;r<rounds;r++){
    u32 h=mix(seed+r*977+blockIdx.x*7919),hw=mix(h+w*131071); bool pass=h&1; u32 who=(h>>1)&127; if(test!=SAME_ROLE&&test!=PARTIAL&&test!=BARE_VOTE)who&=63; if(test==PARTIAL)who|=96;
    bool g=pass||t!=who; u32 W=test==SAME_ROLE||test==PARTIAL||test==BARE_VOTE?4:2; // voting warps
    if(lane==0)F[w]=!pass; ALL();
    #define VOTE(p) do{u32 v_=vote_all(p);if(lane==0)F[w]=v_;}while(0)
    #define READ(k) ({u32 a_=1;for(u32 j=0;j<(k);j++)a_&=F[j];a_;})
    u32 got=0,want=pass; bool chk=true;
    switch(test){
    case SAME_ROLE:  jit(hw); VOTE(g); if(!bad)BAR(1,128); got=READ(W); break;                      // missing: bar.sync of the voting warps
    case OTHER_ROLE: if(!r1){jit(hw);VOTE(g);} if(!bad)BAR(1,128); got=READ(W); chk=r1; break;      // missing: bar.sync with the reader
    case WRONG_BAR:  if(!r1){jit(hw);VOTE(g);} if(!bad)BAR(1,128); else if(!r1)BAR(2,64); got=READ(W); chk=r1; break; // a bar.sync of the voters only
    case OVERWRITE:  if(!r1)VOTE(g); BAR(1,128); if(r1){jit(hw);got=READ(W);} if(!bad)BAR(1,128);   // missing: bar.sync before the next vote
                     if(!r1){jit(hw);u32 v=vote_all(!pass);if(lane==0)F[w]=v;} chk=r1; break;
    case STALE:      if(!r1&&!bad)VOTE(g); BAR(1,128); got=READ(W); chk=r1; break;                  // missing: this evaluation's vote
    case PARTIAL:    VOTE(g); BAR(1,128); got=READ(bad?3:4); break;                                 // one voting warp's word is not read
    case BARE_VOTE:  if(bad)got=vote_all(g); else {VOTE(g);BAR(1,128);got=READ(W);} break;          // the warp's own vote as a block decision
    case P7_VOTE: {  // every lane of vote.sync all against the 32 predicates; the "bad" form runs vote.sync any, to show the check detects
        u32 k=mix(hw+1)&3; bool q=k==0||(k==1?lane!=(hw>>3&31):k==2?mix(hw+lane)&1:(mix(hw+lane)&15)!=0);
        P[t]=q; got=bad?vote_any(q):vote_all(q); ALL(); want=1; for(u32 j=0;j<32;j++)want&=P[w*32+j]; break; }
    }
    wrong+=chk&&got!=want; n+=chk; D[t]=chk?got:2; ALL();
    if(t==0&&test!=P7_VOTE){u32 m=0;for(u32 j=0;j<128;j++)m|=1u<<D[j]; split+=(m&3)==3;} ALL();
  }
  atomicAdd(&err[0],wrong); atomicAdd(&err[1],split); atomicAdd(&err[2],n);
}
