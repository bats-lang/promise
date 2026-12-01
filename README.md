# promise

Linear async promises for bats. Each promise must be consumed exactly once — the
type system prevents double-awaits, forgotten promises, and double-resolves.

So must its value. A payload is a `vt@ype`, so a linear value (a
`datavtype`, a blob) rides a promise and the compiler makes its one
consumer take it. wasm has no garbage collector: a boxed value nobody
frees is leaked, so a payload with anything to free is a `datavtype`,
never a boxed `datatype`. A value no consumer takes (the promise let go
before or after it resolved) is given to its disposer, which frees it.

A promise moves through three states tracked at the type level:
**Pending -> Resolved -> Chained**. The `resolver` is a write-once handle
consumed by `resolve`. The state is a datasort, not a number: code over
any state is written `{s:$P.promise_state}`.

## Disposing a value nobody took

A payload with anything to free comes with a disposer next to its
declaration, passed where the promise is made (`create_with_disposer`,
`resolved_with_disposer`, `ret_with_disposer`). It frees every part of
the value, a list or a tree by a loop or a recursion with a termination
metric, and no module implements `dispose`:

```
datavtype reading = Reading of int

fn free_reading (reading: reading): void = let
  val+ ~Reading(_) = reading
in () end

val @(p, r) = $P.create_with_disposer<reading>(free_reading)
```

`create`, `resolved` and `ret` read the template `dispose<a>` instead
(deprecated, removal bats-lang/promise#76).

### Consumption

A continuation is a linear closure (`llam`): it runs once, and promise
frees it after it runs. A `lam` closure could never be freed and does
not type-check.

### Stashing (for host boundary crossing)

The host (JS) can fire any int, so a stashed resolver carries `Int`
(`[v:int] int v`). The receiver bounds the value with its own checks,
with no cast
