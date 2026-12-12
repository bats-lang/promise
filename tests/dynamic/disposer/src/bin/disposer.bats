(* promise-disposer: a linear payload that rides a promise is freed by the
   disposer given where the promise is made, and no module implements
   dispose. The payload is a linked list of linear nodes, so the disposer
   must walk it; the run is under valgrind (no-leaks). Each line prints
   how many nodes the disposer freed. *)

#include "share/atspre_staload.hats"

#use promise as P

datavtype chain(int) =
  | Nil(0)
  | {n:nat} Cons(n+1) of (int, chain(n))

vtypedef list_ = [n:nat] chain(n)

val freed = ref<int>(0)

(* Frees every node, by recursion on the length *)
fun free_chain {n:nat} .<n>. (c: chain(n)): void =
  case+ c of
  | ~Nil() => ()
  | ~Cons(_, rest) => let
      val () = !freed := !freed + 1
    in free_chain(rest) end

fn free_list (l: list_): void = free_chain(l)

fun make {n:nat} .<n>. (n: int(n)): chain(n) =
  if n = 0 then Nil() else Cons(n, make(n - 1))

(* A consumer that takes a list: frees it the same way *)
fn take (l: list_): void = free_list(l)

fn report (name: string, before: int): void =
  println! (name, " ", !freed - before)

(* A list of length k, let go in each way a promise can be *)
fn run {k:nat} (k: int(k)): void = let
  val () = println! ("length ", k)
  (* Dropped before it resolves: freed when it comes *)
  val before = !freed
  val @(p, r) = $P.create_with_disposer<list_>(free_list)
  val () = $P.discard<list_>(p)
  val () = $P.resolve<list_>(r, make(k))
  val () = report("discarded-then-resolved", before)
  (* Dropped after it resolves *)
  val before = !freed
  val @(p, r) = $P.create_with_disposer<list_>(free_list)
  val () = $P.resolve<list_>(r, make(k))
  val () = $P.discard<list_>(p)
  val () = report("resolved-then-discarded", before)
  (* A ready value, from resolved and from ret *)
  val before = !freed
  val () = $P.discard<list_>($P.resolved_with_disposer<list_>(make(k), free_list))
  val () = $P.discard<list_>($P.ret_with_disposer<list_>(make(k), free_list))
  val () = report("ready-discarded", before)
  (* Taken by extract and by finish: the consumer frees it, once *)
  val before = !freed
  val () = take($P.extract<list_>($P.resolved_with_disposer<list_>(make(k), free_list)))
  val @(p, r) = $P.create_with_disposer<list_>(free_list)
  val () = $P.finish<list_>(p, llam (l) => take(l))
  val () = $P.resolve<list_>(r, make(k))
  val () = report("taken", before)
in () end

implement main0 () = let
  val () = run(0)
  val () = run(1)
  val () = run(5)
in () end
