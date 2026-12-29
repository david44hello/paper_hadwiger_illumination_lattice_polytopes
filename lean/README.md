<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved, given three cited theorems from the literature (listed below; no custom Lean axioms).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | the proofs build with Lean's own kernel | passed |
| nanoda | an independent proof checker, run alongside Comparator | passed |
| Comparator | the 32 compared theorems match their stated Lean declarations in `RegistryChallenge.lean` | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_hadwiger_illumination_lattice_polytopes/
<!-- LIVE-LINKS-END -->

# Centrally Symmetric Lattice Polytopes of Volume at Most 6 Without Triangular Two-Faces Satisfy Hadwiger's (1957) Illumination Conjecture

Theorem numbers as in version 1 of the paper.

The paper is dated December 29, 2026 (Zenodo DOI `10.5281/zenodo.25754638`; concept DOI `10.5281/zenodo.25754637`). The [front page](../README.md) identifies the paper and licensing terms.

Theorems 1.1–1.5, Theorems 5.2, 5.3, and 6.2, Corollary 4.1, and Propositions 7.1 and 7.2 are formalized in 32 compared Lean 4.37.1 (`Mathlib v4.37.1`) declarations using only Lean's three standard axioms, with no custom Lean axioms, no external computer checks, and no assumed steps of this paper's own argument. Nineteen of the 32 declarations are proved unconditionally from Mathlib; the remaining 13 take one to three explicitly stated cited literature theorems as `Prop` hypotheses (these three cited literature results are not proved in this repository):

- `SchneiderBrunnMinkowskiEq`: R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory* (2nd ed., 2014), Theorem 7.1.1 (Brunn–Minkowski inequality and homothetic equality characterization for compact convex sets of positive Lebesgue measure in `ℝ^m`, `m ≥ 1`).
- `HenningYeoLinear4Uniform`: M. A. Henning and A. Yeo, *Transversals in uniform linear hypergraphs*, `arXiv:1802.01825` (2018), Theorem 7 (see also *Transversals in Linear Uniform Hypergraphs*, Springer, 2020): every finite linear `4`-uniform hypergraph `(V, E)` admits a transversal of size at most `(|V| + |E|) / 5`.
- `StehlikTauCritical`: M. Stehlík, *Minimal connected τ-critical hypergraphs*, *Graphs and Combinatorics* 22 (2006), 421–426: every finite nonempty connected `τ`-critical hypergraph without empty edges or edge containment satisfies `|E| ≥ 2 τ(E) - 1`.

| Paper label | Lean declaration | Cited literature hypotheses |
| --- | --- | --- |
| Theorem 1.1(a) | `theorem_1_1_a` | none |
| Theorem 1.1(b) | `theorem_1_1_b` | none |
| Theorem 1.1(c) | `theorem_1_1_c` | none |
| Theorem 1.1(d) | `theorem_1_1_d` | `SchneiderBrunnMinkowskiEq` |
| Theorem 1.2(a) | `theorem_1_2_a` | `SchneiderBrunnMinkowskiEq` |
| Theorem 1.2(b) | `theorem_1_2_b` | `SchneiderBrunnMinkowskiEq` |
| Theorem 1.2(b) (vertex-generated) | `theorem_1_2_b_vertex_generated` | `SchneiderBrunnMinkowskiEq` |
| Theorem 1.2(c) | `theorem_1_2_c` | `SchneiderBrunnMinkowskiEq` |
| Theorem 1.3(a) (integral equations without measurability/`IntegrableOn` on `F`) | `theorem_1_3_a` | none |
| Theorem 1.3(b) | `theorem_1_3_b` | none |
| Theorem 1.3(c) | `theorem_1_3_c` | none |
| Theorem 1.3(d) | `theorem_1_3_d` | none |
| Corollary 4.1 | `corollary_4_1` | none |
| Theorem 1.4(a) (collinear) | `theorem_1_4_a_collinear` | none |
| Theorem 1.4(a) (planar) | `theorem_1_4_a_planar` | none |
| Theorem 1.4(a) (hexagon) | `theorem_1_4_a_hexagon` | none |
| Theorem 1.4(b) | `theorem_1_4_b` | `HenningYeoLinear4Uniform` |
| Theorem 5.2 | `theorem_5_2` | none |
| Theorem 5.3 | `theorem_5_3` | none |
| Theorem 1.4(c) | `theorem_1_4_c` | none |
| Theorem 1.4(c) (tiling iff) | `theorem_1_4_c_tiling_iff` | none |
| Theorem 1.4(d)(i) (reduction) | `theorem_1_4_d_i_reduction` | `HenningYeoLinear4Uniform`, `StehlikTauCritical` |
| Theorem 1.4(d)(i) (length-23) | `theorem_1_4_d_i` | `HenningYeoLinear4Uniform`, `StehlikTauCritical` |
| Theorem 6.2(a) | `theorem_6_2_a` | none |
| Theorem 6.2(b) | `theorem_6_2_b` | none |
| Theorem 1.4(d)(ii) | `theorem_1_4_d_ii` | none |
| Proposition 7.1 | `proposition_7_1` | `HenningYeoLinear4Uniform`, `StehlikTauCritical` |
| Proposition 7.2 | `proposition_7_2` | `StehlikTauCritical` |
| Theorem 1.5(a) | `theorem_1_5_a` | `HenningYeoLinear4Uniform`, `StehlikTauCritical` |
| Theorem 1.5(b) (centrally symmetric) | `theorem_1_5_b_cs` | `SchneiderBrunnMinkowskiEq`, `HenningYeoLinear4Uniform` |
| Theorem 1.5(b) (without central symmetry) | `theorem_1_5_b_nonsym` | none |
| Theorem 1.5(c) | `theorem_1_5_c` | `SchneiderBrunnMinkowskiEq`, `HenningYeoLinear4Uniform`, `StehlikTauCritical` |

- [Core definitions](LatticeVolumesIllumination/Defs.lean)
- [Top-level theorem statements](LatticeVolumesIllumination/Paper/Statements.lean)
- [Comparison statements](RegistryChallenge.lean)
- [Proof guide](WHAT_TO_READ.md)
- [Claim map](CLAIM_MAP.tsv)

## How to verify

Install Lean with [elan](https://github.com/leanprover/elan) and Bash. The toolchain and manifest pin Lean and Mathlib to `v4.37.1`. From this folder run

```sh
bash scripts/check.sh
lake env lean PrintAxioms.lean
lake --no-cache comparator
```

The first command scans all local Lean files for prohibited constructs (allowing `sorry` only in `RegistryChallenge.lean`), builds the library and `RegistrySolution`, and runs `PrintAxioms.lean`. The second prints the theorem types and kernel axiom dependencies for all 32 compared declarations. The third compares all 32 proved theorems in [RegistrySolution.lean](RegistrySolution.lean) against the 32 intentionally open statements in [RegistryChallenge.lean](RegistryChallenge.lean) via [comparator.json](comparator.json), ending with `Your solution is okay!`

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE).
