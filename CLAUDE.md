# promise


## promise-disposer: the freeing function is an argument (#58)

A value no consumer takes is freed by the disposer kept with the promise, `promise_disposer(a) = (a) -<fun1> void`.
`create_with_disposer`, `resolved_with_disposer` and `ret_with_disposer` take it, so no module implements
`dispose<...>` for its payload (the orphan rule for templates, bats#565, is then not in play). A datavtype that rides
a promise comes with a disposer next to its declaration, which frees every part of the value (a list by a loop or a
recursion with a termination metric), and passes it where the promise is made.

What the type states: `-<fun1>` is a plain function, so it holds no linear resource (a `llam` is refused: linearity
mismatch) and runs the same wherever the promise is consumed; its linear parameter must be consumed, so a disposer that
drops the value or frees only a list's head is refused; the parameter is the payload type `a`, so a disposer of another
type is refused. What it cannot state: that the disposer frees exactly once or that it returns nothing but a
`void` (a view on the result would add a proof argument every dependent must build and says no more than linearity
already does), and that it frees the value rather than hands it to a global. The research is on #58.

The forms that read `dispose<a>` (`create`, `resolved`, `ret`, `dispose`) stay with their types, deprecated, removal
bats-lang/promise#76; `tests/dynamic/dispose` calls each. `and_then`'s own promise still reads `dispose<b>`.
Tests: `tests/dynamic/disposer` (valgrind, `no-leaks`: a list of 0, 1 and 5 nodes dropped before and after resolving,
taken by extract and finish), `tests/static/accept/disposer-linear-list` and `tests/static/reject/disposer-*`.
