# wc

The first profile is stdin-only `wc -l -c` in the C locale, with stdin connected to a pipe. Count LF bytes and total bytes, in that order, and print them as `"%7d %7d\n"`. GNU pads to 7 columns when stdin isn't a regular file, and a Wasm command can't tell the difference, so the pipe form is the one in scope.

The proof covers finite inputs shorter than the implementation's documented counter range, the `bound` in `implements_counts`. When the implementation reads in chunks, the counts must hold for every way the input splits into reads. An implementation that reads one byte per call through [root](../root/SPEC.md) meets this trivially. The rendered fields must match the pinned GNU reference on the [fixtures](https://lefttoprove.com/bundles/wc.json). Proving the decimal rendering in Rocq is welcome but not required.

[Rocq contract](Contract.v) · [Scope and reference fixtures](https://lefttoprove.com/bundles/wc.json)
