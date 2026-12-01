(* A disposer that frees only the head leaves the tail unconsumed *)
datavtype chain(int) =
  | Nil(0)
  | {n:nat} Cons(n+1) of (int, chain(n))

vtypedef list_ = [n:nat] chain(n)

fun free_chain {n:nat} .<n>. (c: chain(n)): void =
  case+ c of
  | ~Nil() => ()
  | ~Cons(_, rest) => free_chain(rest)

fn _static_head_only (l: list_): void =
  case+ l of
  | ~Nil() => ()
  | ~Cons(_, rest) => ()

fn _static_use (): void =
  discard<list_>(resolved_with_disposer<list_>(Nil(), _static_head_only))
