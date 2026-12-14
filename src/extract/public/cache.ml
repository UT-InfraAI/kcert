(* Bounded content-addressed LRU cache for stateless worker stage handles.
   Cache key: (stage_hash, contract_hash, profile, device, policy, schedule_hash, witness_hash) -> entry. *)

type key = string * string * string * string * string * string * string

type 'a node = {
  key : key;
  mutable value : 'a;
  mutable prev : 'a node option;
  mutable next : 'a node option;
}

type 'a t = {
  mutable capacity : int;
  table : (key, 'a node) Hashtbl.t;
  mutable head : 'a node option;
  mutable tail : 'a node option;
  mutable hits : int;
  mutable misses : int;
  mutable evictions : int;
}

let default_capacity () =
  match Sys.getenv_opt "KCERT_WORKER_CACHE_CAPACITY" with
  | Some s -> (match int_of_string_opt s with Some n when n >= 1 -> n | _ -> 512)
  | None -> 512

let create ?(capacity = default_capacity ()) () =
  let cap = if capacity < 1 then 1 else capacity in
  {
    capacity = cap;
    table = Hashtbl.create (min cap 256);
    head = None;
    tail = None;
    hits = 0;
    misses = 0;
    evictions = 0;
  }

let unlink c node =
  (match node.prev with
   | Some p -> p.next <- node.next
   | None -> c.head <- node.next);
  (match node.next with
   | Some n -> n.prev <- node.prev
   | None -> c.tail <- node.prev);
  node.prev <- None;
  node.next <- None

let push_front c node =
  node.prev <- None;
  node.next <- c.head;
  (match c.head with
   | Some h -> h.prev <- Some node
   | None -> c.tail <- Some node);
  c.head <- Some node

let evict_tail c =
  match c.tail with
  | None -> ()
  | Some last ->
    unlink c last;
    Hashtbl.remove c.table last.key;
    c.evictions <- c.evictions + 1

let get c k =
  match Hashtbl.find_opt c.table k with
  | None ->
    c.misses <- c.misses + 1;
    None
  | Some node ->
    c.hits <- c.hits + 1;
    unlink c node;
    push_front c node;
    Some node.value

let put c k v =
  match Hashtbl.find_opt c.table k with
  | Some node ->
    node.value <- v;
    unlink c node;
    push_front c node
  | None ->
    while Hashtbl.length c.table >= c.capacity do
      evict_tail c
    done;
    let node = { key = k; value = v; prev = None; next = None } in
    Hashtbl.replace c.table k node;
    push_front c node

let set_capacity c cap =
  let cap = if cap < 1 then 1 else cap in
  c.capacity <- cap;
  while Hashtbl.length c.table > c.capacity do
    evict_tail c
  done

let size c = Hashtbl.length c.table
let stats c = (c.hits, c.misses, c.evictions, Hashtbl.length c.table, c.capacity)
