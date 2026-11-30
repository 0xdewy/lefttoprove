# head

The first profile is stdin-only `head -n N` for bounded nonnegative `N`. Output through the Nth LF, or all input if EOF comes earlier. The GNU reference accepts `N = 0` and emits empty output. The proof concerns the emitted bytes and allows read-ahead.

[Rocq contract](Contract.v) · [Scope and reference fixtures](https://lefttoprove.com/bundles/head.json)
