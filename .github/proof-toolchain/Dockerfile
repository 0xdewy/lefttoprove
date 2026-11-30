# Rocq 9.0.1, OCaml 4.14.2, linux/amd64.
FROM rocq/rocq-prover@sha256:3ed9c46fa02e9fd7748a959abebb11b36f8818d10738dcc93edc67354c313ce2

ENV WASMCERT=/home/rocq/wasmcert
RUN git init "$WASMCERT" \
 && git -C "$WASMCERT" fetch --depth=1 https://github.com/WasmCert/WasmCert-Rocq.git 58a3d3f8b7af4dc8aa9351f254a9e672643b21f8 \
 && git -C "$WASMCERT" checkout --detach FETCH_HEAD
RUN opam update \
 && curl --fail --location --silent --show-error --retry 3 \
      https://deb.debian.org/debian/pool/main/f/flocq/flocq_4.2.2.orig.tar.bz2 \
      --output /tmp/flocq.tar.bz2 \
 && echo "176914d121c09ee07679afd302fc42675592c4c3db2c1e3a71ad69b03c2b0a89  /tmp/flocq.tar.bz2" | sha256sum -c - \
 && mkdir /tmp/flocq \
 && tar -xjf /tmp/flocq.tar.bz2 -C /tmp/flocq --strip-components=1 \
 && opam show --raw coq-flocq.4.2.2 > /tmp/flocq-package.opam \
 && sed '/^url {/,/^}/d' /tmp/flocq-package.opam > /tmp/flocq/coq-flocq.opam \
 && opam pin add --yes --no-action coq-flocq.4.2.2 /tmp/flocq \
 && opam install --yes --jobs=4 \
      coq.9.0.1 rocq-core.9.0.1 rocq-runtime.9.0.1 rocq-stdlib.9.0.0 \
      dune.3.21.1 coq-compcert.3.17 coq-flocq.4.2.2 coq-ext-lib.0.13.1 \
      coq-mathcomp-ssreflect.2.4.0 rocq-parseque.0.3.1 cmdliner.2.1.1 wasm.2.0.2 zarith.1.14 \
 && cd "$WASMCERT" \
 && opam exec -- dune build -j 4 theories/opsem.vo theories/binary_format_parser.vo theories/memory_list.vo

RUN archive=wasm-tools-1.252.0-x86_64-linux.tar.gz \
 && curl --fail --location --silent --show-error --retry 3 \
      "https://github.com/bytecodealliance/wasm-tools/releases/download/v1.252.0/$archive" \
      --output "/tmp/$archive" \
 && echo "097b1181d5b2bc3f2ebc44b4e72edf18308902023f1f1483a1a7dc1268ea988d  /tmp/$archive" | sha256sum -c - \
 && mkdir -p /home/rocq/bin \
 && tar -xz -f "/tmp/$archive" -C /home/rocq/bin --strip-components=1 wasm-tools-1.252.0-x86_64-linux/wasm-tools \
 && rm "/tmp/$archive"
ENV PATH="/home/rocq/bin:${PATH}"

ENTRYPOINT []
