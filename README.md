# Small clique-free degenerate graphs with maximum chromatic number

Lean 4 / Mathlib formal verification companion

This repository accompanies the paper *Small clique-free degenerate graphs with maximum chromatic number*. It contains 46 Lean research and audit modules, a locked Lake workspace, and summaries of the recorded successful compilation.

## Exact main theorem

`GeneralResearch.all_clique_parameters` in `GeneralMain.lean` proves that, for every natural number k, there is a natural number C≥1 such that for every natural number d there exist a finite nonempty simple graph G, an injective natural-number vertex labeling, and a natural number m with:

- G has no clique of size k+3;
- every vertex has at most d neighbors with smaller labels;
- the standard Mathlib chromatic number of G is d+1;
- `Fintype.card V ≤ 2^m` and `m^(k+1) ≤ C*d^(k+2)`.

The constant C is chosen before d. The theorem includes d=0. The labeling condition witnesses d-degeneracy. Taking r=k+3 gives the integer form of the claimed fixed-r bound. The ordinary real-root/logarithm conversion to the exponential asymptotic bound is explained in the paper; no separate Lean theorem using real `rpow` or `BigO` is claimed.

`GeneralResearch.unpacked_bound` in `IndependentGeneralAudit.lean` exposes these graph-theoretic conditions directly, without retaining an opaque construction-record assumption. The theorem does not assume a covering family, a noncolorable terminal graph, or a successful strategy as an unproved external hypothesis.

## Fixed environment

| Component | Pin |
|---|---|
| Lean toolchain | `leanprover/lean4:v4.33.1` |
| Lean compiler commit | `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` |
| Mathlib commit | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Lake target | `Research` |

## Standard reader reproduction

With Elan/Lake installed and access to the pinned public dependencies, run from this directory:

```sh
lake exe cache get
lake build Research
lake env lean GeneralMain.lean
lake env lean IndependentGeneralAudit.lean
```

Lake uses the committed `lake-manifest.json` to resolve Mathlib and its transitive dependencies. The lockfile was generated with Lean 4.33.1 from the pinned Mathlib revision during repository preparation. The `Research` target includes the main theorem and retained auxiliary roots. Cache retrieval uses upstream compiled modules; it is not a complete source rebuild of Mathlib. The attachment does not contain the Lean toolchain, the full Mathlib repository, or their binary caches.

## What was actually checked

The recorded verification rebuilt all 46 local research modules in a clean separate local output directory using the pinned Lean compiler, in dependency order. Local imports came from newly generated local compiled modules. Upstream Mathlib dependencies used pinned caches and a source-audited overlay for missing upstream modules. This was not a fresh network Lake build or a rebuild of every upstream dependency from source.

`verification/build_results.json` records 46 planned modules, 46 results, completion, and zero exit status for every module. `verification/source_manifest.json` preserves the SHA-256 of every compiled research module. `verification/environment.json` records the environment and method. The published records summarize the historical verification results and use repository-relative source paths.

The axiom lists in `verification/axioms.json` were transcribed from the historical Lean output and contain only `propext`, `Classical.choice`, and `Quot.sound`. No `sorry`, `admit`, custom axiom or `native_decide` is used in the delivered proofs. Classical choice is a stated logical dependency, not an executable implementation of the construction.

The writing stage copied the Lean source files unchanged. It did not claim a new full Lean compilation. To check file integrity against the retained records, run:

```sh
python3 verify_sources.py
```

This script verifies hashes and recorded statuses; it does not replace kernel checking.

## Scope of the 46 preserved modules

The main fixed-r proof uses the triangle-free base, the actual block attachment and ordering lemmas, the finite heavy/rainbow covering families, the balanced-output recursion, the terminal construction, and integer numerical estimates. Additional preserved modules concern earlier counting/closure questions and finite examples, or a triangle-free Monte Carlo corollary. Their presence does not assert that every historical conjecture explored in those files has been solved.

The finite certificates establish their specified finite statements.

Formal verification establishes the stated proposition in the specified logical environment. It does not establish historical priority, journal acceptance, or human authorship and understanding. No archival DOI or publication status is asserted.

## License

The included Lean project and repository materials are provided under [Apache License 2.0](LICENSE), to the extent the licensor holds rights in them. Mathlib is a separately fetched dependency under its own upstream license; it is not vendored here. The associated manuscript and private submission documents are not included or licensed by this repository.
