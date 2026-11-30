# wc

The first profile is stdin-only `wc -l -c` in the C locale. Count LF bytes and total bytes, in that order. The proof covers finite inputs whose counts fit the implementation's documented counter range. Prove that the counts hold for every segmentation of the input into read chunks and that the rendered fields match the pinned GNU reference.

[Rocq contract](Contract.v) · [Scope and reference fixtures](https://lefttoprove.com/bundles/wc.json)
