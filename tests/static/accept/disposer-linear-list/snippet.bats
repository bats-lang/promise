(* promise-disposer: a recursive linear payload is created, resolved and
   discarded with no implement of dispose anywhere *)
datavtype chain(int) =
  | Nil(0)
  | {n:nat} Cons(n+1) of (int, chain(n))

vtypedef list_ = [n:nat] chain(n)

fun free_chain {n:nat} .<n>. (c: chain(n)): void =
  case+ c of
  | ~Nil() => ()
  | ~Cons(_, rest) => free_chain(rest)

fn _static_free_list (l: list_): void = free_chain(l)

fn _static_disposer_list (): void = let
  val @(p, r) = create_with_disposer<list_>(_static_free_list)
  val () = resolve<list_>(r, Nil())
  val () = discard<list_>(p)
  val () = discard<list_>(resolved_with_disposer<list_>(Nil(), _static_free_list))
  val () = discard<list_>(ret_with_disposer<list_>(Nil(), _static_free_list))
in () end
