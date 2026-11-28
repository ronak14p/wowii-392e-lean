# Subdivided bipartite branches refute two matching bounds for 2-domination

One connected graph refutes Graffiti.pc Conjectures 392e and 392f. Its degree-two vertices have an independent open neighborhood. A family of graphs has arbitrarily large additive violations of both bounds.

The manuscript is in [paper.pdf](paper.pdf). [Challenge.lean](Challenge.lean) specifies the two statements. [Solution.lean](Solution.lean) proves both from Mathlib.

## Verification

With the pinned toolchain installed and its bin directory on PATH, run the following commands.

```sh
lake build
lake env leanchecker -v Challenge Solution
lake comparator --paranoid
python3 verify.py
sha256sum -c SHA256SUMS.txt
```

Ronak Patel (Avon Labs). Apache-2.0. An AI assistant helped with the proof, code and manuscript.
