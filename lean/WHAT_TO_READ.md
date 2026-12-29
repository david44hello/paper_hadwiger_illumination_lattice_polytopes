# Reading the formalization

Theorem numbers refer to version 1 of *Centrally Symmetric Lattice Polytopes of Volume at Most 6 Without Triangular Two-Faces Satisfy Hadwiger's (1957) Illumination Conjecture*, dated December 29, 2026 (Zenodo DOI `10.5281/zenodo.25754638`; concept DOI `10.5281/zenodo.25754637`).

Start with [the top-level statements](LatticeVolumesIllumination/Paper/Statements.lean) and [the core definitions](LatticeVolumesIllumination/Defs.lean). The file [RegistryChallenge.lean](RegistryChallenge.lean) restates the definitions used by the 32 comparison statements and leaves their proof bodies open (`sorry`) for verification with `lake comparator`. The file [RegistrySolution.lean](RegistrySolution.lean) imports the complete proofs.

The comments above the compared theorems summarize them; see each Lean signature below for all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## Scope, axioms, and cited literature hypotheses

All 32 compared declarations—covering Theorems 1.1(a)–(d), 1.2(a)–(c) (including the vertex-generated specialization), 1.3(a)–(d), Corollary 4.1, Theorems 1.4(a)–(d), 5.2, 5.3, 6.2(a)–(b), Propositions 7.1–7.2, and Theorems 1.5(a)–(c)—are proved in Lean 4.37.1 (`Mathlib v4.37.1`) using only Lean's three standard axioms, with no custom Lean axioms, no external computer checks, and no assumed steps of this paper's own argument.

Nineteen declarations are proved unconditionally from Mathlib (`theorem_1_1_a`, `theorem_1_1_b`, `theorem_1_1_c`, `theorem_1_3_a`, `theorem_1_3_b`, `theorem_1_3_c`, `theorem_1_3_d`, `corollary_4_1`, `theorem_1_4_a_collinear`, `theorem_1_4_a_planar`, `theorem_1_4_a_hexagon`, `theorem_5_2`, `theorem_5_3`, `theorem_1_4_c`, `theorem_1_4_c_tiling_iff`, `theorem_6_2_a`, `theorem_6_2_b`, `theorem_1_4_d_ii`, and `theorem_1_5_b_nonsym`). The remaining 13 declarations take one to three explicitly stated cited literature theorems as `Prop` hypotheses defined in `LatticeVolumesIllumination/Defs.lean`:

- **`SchneiderBrunnMinkowskiEq`** (Schneider 2014, Theorem 7.1.1): Brunn–Minkowski inequality and homothetic equality characterization for compact convex sets of positive Lebesgue measure in `ℝ^m` (`m ≥ 1`). Used in `theorem_1_1_d`, `theorem_1_2_a`, `theorem_1_2_b`, `theorem_1_2_b_vertex_generated`, `theorem_1_2_c`, `theorem_1_5_b_cs`, and `theorem_1_5_c`.
- **`HenningYeoLinear4Uniform`** (Henning–Yeo, `arXiv:1802.01825`, Theorem 7; see also *Transversals in Linear Uniform Hypergraphs*, Springer, 2020): every finite linear `4`-uniform hypergraph `(V, E)` admits a transversal of size at most `(|V| + |E|) / 5`. Used in `theorem_1_4_b`, `theorem_1_4_d_i_reduction`, `theorem_1_4_d_i`, `proposition_7_1`, `theorem_1_5_a`, `theorem_1_5_b_cs`, and `theorem_1_5_c`.
- **`StehlikTauCritical`** (Stehlík, *Graphs and Combinatorics* 22 (2006), 421–426): every finite nonempty connected `τ`-critical hypergraph without empty edges or edge containment satisfies `|E| ≥ 2 τ(E) - 1`. Used in `theorem_1_4_d_i_reduction`, `theorem_1_4_d_i`, `proposition_7_1`, `proposition_7_2`, `theorem_1_5_a`, and `theorem_1_5_c`.

## Definitions and absence of silent defaults

All definitions referenced by the 32 compared statements live in [LatticeVolumesIllumination/Defs.lean](LatticeVolumesIllumination/Defs.lean), in the same order as in [RegistryChallenge.lean](RegistryChallenge.lean):

- **Convex bodies and illumination (`IsConvexBody`, `Illuminates`, `minLights`, `illuminationNumber`):** Every theorem invoking `minLights` or `illuminationNumber` assumes `IsConvexBody K` (`Convex ℝ K`, `IsCompact K`, `(interior K).Nonempty`) or `IsLatticePolytope Λ P` (which implies compactness and nonempty interior) in `ℝ^d` (`d ≥ 1`). For any finite `Y ⊆ ∂K` or compact `∂K`, finitely many directions illuminate `Y` and `∂K`, so the `sInf` in `minLights` and `illuminationNumber` is taken over a nonempty subset of `ℕ` and never triggers `sInf ∅ = 0`.
- **Polytopes, faces, and normalized lattice volume (`IsFullDimPolytope`, `IsLatticePolytope`, `latticeCovolume`, `normalizedLatticeVolume`):** `latticeCovolume Λ` is defined via `sInf { |det B| | B generates Λ }`; whenever `IsFullLattice Λ` holds, `Λ` has an invertible real basis so the determinant set is nonempty and bounded below by a positive constant, giving `0 < latticeCovolume Λ` and avoiding division by zero in `normalizedLatticeVolume Λ P = volume.real P / latticeCovolume Λ`.
- **Measure translate envelopes (`translateMeasure`, `translateEnvelope`, `IsEquivalentToLebesgueOn`, `uniformLebesgueOn`):** `translateEnvelope μ Y` is `(sInf {r : ℝ≥0∞ | ∃ ν, (∀ y ∈ Y, translateMeasure μ y ≤ ν) ∧ ν Set.univ = r}).toReal`; every theorem invoking it applies it to a probability measure `μ` and finite `Y : Finset`, so `sInf ≤ Y.card < ⊤` and `ENNReal.toReal ⊤ = 0` is not triggered.
- **Coset superlevels and rational polytopes (`IsNRationalPolytopeOn`, `basisFundDomain`):** Under `0 < N` and `1 ≤ d`, `N^d ≥ 1` and `1 ≤ q` guard every denominator `q` and `q * N^d`.
- **Balanced triangles and 15 paired-coloring tests (`IsBalancedTriangles`, `PassesCrossPairingTest`, `PassesSingleCrossTest`, `PassesOneOfFifteenTests`):** `IsBalancedTriangles` is defined over `[AddCommGroup E]` by `F.card = 6` and `a₁ + a₂ + a₃ = b₁ + b₂ + b₃` (`4D` theorems add `affineDim (F : Set (Fin d → ℝ)) = 4`), and the paired-coloring tests are expressed via odd-cycle absence on `crossPairingGraph` and `L`-coset conditions inside `diffGroup F`, with no external helper maps assumed in the signatures.
- **Dimension guards:** `trapezoidPrism` and `zonogonHPrism` take `(hn : 2 ≤ n)` directly and constrain `2 ≤ i.val` on `Fin n`, avoiding `ℕ` subtraction.

## Proof architecture

| Module | Role |
| --- | --- |
| `LatticeVolumesIllumination/Defs.lean` | All core definitions and the three cited literature `Prop` hypotheses referenced by the 32 compared theorems. |
| `LatticeVolumesIllumination/Sec2/Zonotope.lean` | Paper Lemma 2.2(a)–(c) (`lemma_2_1_a`–`c`): zonotope characterization from centrally symmetric `2`-faces, two-value facet-slack parallelotope criterion, and `V(P) ≥ 3` with `H × [0, 1]^{d-2}` equality. |
| `LatticeVolumesIllumination/Sec2/PlanarPoly.lean` | Paper Lemma 2.3(a)–(b) (`lemma_2_2_a`, `lemma_2_2_b`): `I(P) ≤ 3` for non-parallelogram planar convex polygons, `I(P) = 4` for parallelograms, and vertex-generated quadrilaterals are parallelograms. |
| `LatticeVolumesIllumination/Sec2/HeightDescent.lean` | Paper Lemma 2.4(a)–(c) (`lemma_2_3_a`, `lemma_2_3_b_int`, `lemma_2_3_b_real`, `lemma_2_3_c`): height descent chains and first-layer illumination transfer. |
| `LatticeVolumesIllumination/Sec2/LocalFour.lean` | Paper Lemma 2.5 (`lemma_2_4_i`, `lemma_2_4_ii`): local four-height illumination (`I(P) ≤ 2^n`, equality iff parallelotope). |
| `LatticeVolumesIllumination/Sec3/VolumesAC.lean` | Theorems 1.1(a) and 1.1(c): `V(P) ≥ 1` and strict bound `V(P) > 2` with a `≥ 5`-gon `2`-face. |
| `LatticeVolumesIllumination/Sec3/VolumesB.lean` | Theorem 1.1(b): `V(P) ≥ 3/2` for nonparallelotopes and uniqueness of `T × [0, 1]^{n-2}`. |
| `LatticeVolumesIllumination/Sec3/VolumesDAndIllum.lean` | Theorem 1.1(d) (`V(P) ≥ 3` and `H × [0, 1]^{n-2}`) and Theorems 1.2(a)–(c) (small-volume centrally symmetric Hadwiger illumination and parallelotope rigidity, via `SchneiderBrunnMinkowskiEq`). |
| `LatticeVolumesIllumination/Sec4/CosetStrict.lean` | Theorem 1.3(a) (integral equations without measurability/`IntegrableOn` on `F`), Theorems 1.3(b)–(d), and Corollary 4.1: Borel fundamental-domain coset-superlevel decomposition, finite atomic attainment, strictness characterization, and singleton-coset test. |
| `LatticeVolumesIllumination/Sec5/PlanarHexagon.lean` | Theorem 1.4(a) (hexagon): standalone planar convex hexagon sumset bound `card(F + Z) ≥ 18`. |
| `LatticeVolumesIllumination/Sec5/PlanarSumset.lean` | Theorem 1.4(a) (collinear and planar): finite-input sumset bounds without reflection. |
| `LatticeVolumesIllumination/Sec5/FiveReflected.lean` | Theorem 1.4(b): reflected `card(F) ≤ 5` sumset bound via `HenningYeoLinear4Uniform`. |
| `LatticeVolumesIllumination/Sec5/TileDoubling.lean` | Lemma 5.1(a)–(b) and Lemma 5.1(c) for affinely independent `F` and open sections with `card(F) ≤ 4`. |
| `LatticeVolumesIllumination/Sec5/Rank4Tile.lean` | Theorem 5.2 (`theorem_5_2_proof`): cyclic translational tilings outside balanced triangles in affine dimension `4` (combined into Theorem 1.4(c) in `Paper/Statements.lean`). |
| `LatticeVolumesIllumination/Sec5/BalancedNontile.lean` | Theorem 5.3: finite three-shift counting argument excluding even nonperiodic tilings of balanced-triangles six-point sets in `ℝ^d`. |
| `LatticeVolumesIllumination/Sec6/ShortRelations.lean` | Theorem 1.4(d)(i) (reduction and length-23 criterion): minimal failure reduction `card(Z) ≤ 41, m(Z) ≤ 21` and length-`23` short balanced relation criterion (via `HenningYeoLinear4Uniform` and `StehlikTauCritical`). |
| `LatticeVolumesIllumination/Sec6/PairedColors.lean` | Theorems 6.2(a), 6.2(b), and 1.4(d)(ii): the six cross-pairing and nine single-cross hereditary paired-coloring tests. |
| `LatticeVolumesIllumination/Sec7/Prop48Eight.lean` | Proposition 7.1: small sumset bound `card(F + Y) ≤ 48 → m(Y) ≤ 8` (via `HenningYeoLinear4Uniform` and `StehlikTauCritical`). |
| `LatticeVolumesIllumination/Sec7/Prop17Three.lean` | Proposition 7.2: linear-overlap bound `3 * card(F + Y) > 17 * m(Y)` (via `StehlikTauCritical`). |
| `LatticeVolumesIllumination/Sec7/LatticeSix.lean` | Theorems 1.5(a) (via `HenningYeoLinear4Uniform`, `StehlikTauCritical`), 1.5(b) (centrally symmetric via `SchneiderBrunnMinkowskiEq`, `HenningYeoLinear4Uniform`; without central symmetry unconditionally), and 1.5(c) (via `SchneiderBrunnMinkowskiEq`, `HenningYeoLinear4Uniform`, `StehlikTauCritical`). |
| `LatticeVolumesIllumination/Paper/Statements.lean` | Top-level module exposing all 32 compared declarations. |

## Verification

From the `lean/` directory:

- `bash scripts/check.sh` scans all local Lean files for prohibited constructs (allowing `sorry` only in `RegistryChallenge.lean`), builds `LatticeVolumesIllumination` and `RegistrySolution`, and runs `PrintAxioms.lean`.
- `lake env lean PrintAxioms.lean` prints the types and kernel axiom dependencies of all 32 declarations.
- `lake --no-cache comparator` verifies that the 32 proved theorems in `RegistrySolution` match the 32 open statements in `RegistryChallenge` (via `comparator.json`) using only Lean's three standard axioms.
- Independent proof-term checking can additionally be run with `nanoda` via `lake --no-cache comparator`.
