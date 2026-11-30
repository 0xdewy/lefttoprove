# cat

The first profile copies a finite byte stream from stdin to stdout with no arguments. Successful writes of nonempty buffers make positive progress. Prove byte-for-byte equality across read boundaries and short writes. The first milestone, `implements_copy`, covers byte-at-a-time copying through the [root](../root/SPEC.md) interface and its modeled errors. It has a [checked proof](README.md).

[Rocq contract](Contract.v) · [Scope and reference fixtures](https://lefttoprove.com/bundles/cat.json)
