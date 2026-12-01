(* A closure that captures a linear value is no plain function *)
datavtype chain(int) =
  | Nil(0)
  | {n:nat} Cons(n+1) of (int, chain(n))

vtypedef list_ = [n:nat] chain(n)

fun free_chain {n:nat} .<n>. (c: chain(n)): void =
  case+ c of
  | ~Nil() => ()
  | ~Cons(_, rest) => free_chain(rest)

fn _static_use (kept: list_): void =
  discard<list_>(resolved_with_disposer<list_>(Nil(),
    llam (l: list_): void => let val () = free_chain(l) val () = free_chain(kept) in end))
