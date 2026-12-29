-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Core Definitions for Sharp Lower Lattice Volumes, Six-Point Lattice Sections, and Hadwiger Illumination

All definitions referenced by the main theorems of the paper live in this single module:
- Convex bodies (`IsConvexBody`), central symmetry (`IsCentrallySymmetric`),
  illumination (`Illuminates`, `IlluminatesSet`, `minLights`, `illuminationNumber`),
  compatibility (`AreCompatible`, `compatGraph`), criticality (`IsCriticalSet`).
- Polytopes (`IsPolytope`, `IsFullDimPolytope`), faces (`IsFace`, `IsTwoFace`, `IsFacet`,
  `HasNoTriangularTwoFace`), parallelotopes (`unitCube`, `IsParallelotope`,
  `IsParallelotopeFace`, `IsParallelogram`), vertex-generated polytopes (`IsVertexGenerated`).
- Discrete lattices (`IsRankRLattice`, `IsFullLattice`, `integerLattice`, `latticeCovolume`,
  `IsLatticePolytope`, `normalizedLatticeVolume`, `IsLatticeAffineEquiv`), and the extremal
  prisms `trapezoid2D`, `trapezoidPrism`, `zonogonH2D`, `zonogonHPrism`.
- Measure translate envelopes (`translateMeasure`, `translateEnvelope`, `measureSupport`,
  `IsNormalizedFacetSlack`, `IsNRationalPolytopeOn`, `diffGroup`, `basisFundDomain`,
  `uniformAtomicMeasure`, `uniformLebesgueOn`, `IsEquivalentToLebesgueOn`).
- Reflection hypothesis (`SatisfiesReflection`), translational tilings (`TilesAddGroup`),
  balanced triangles (`IsBalancedTriangles`), distinct differences (`HasDistinctNonzeroDiffs`),
  short balanced relations (`PreservesShortBalancedRelations`), overlap graph (`overlapGraph`),
  and the fifteen hereditary paired-coloring tests (`crossPairingGraph`, `PassesCrossPairingTest`,
  `PassesSingleCrossTest`, `PassesOneOfFifteenTests`).
- Open lattice sections (`openSection`, `maxOpenSectionSize`).
- The three named external theorem hypotheses (`SchneiderBrunnMinkowskiEq`,
  `HenningYeoLinear4Uniform`, `StehlikTauCritical`), with zero custom axioms.
-/

open MeasureTheory Set
open scoped Pointwise ENNReal

@[expose] public section

namespace LatticeVolumesIllumination

/-! ### 1. Convex bodies, illumination, and compatibility -/

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A convex body in a real normed space: compact, convex, with nonempty interior. -/
def IsConvexBody (K : Set E) : Prop :=
  Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty

/-- `K` is centrally symmetric about some center `o : E`: `2 • o - x ∈ K ↔ x ∈ K`. -/
def IsCentrallySymmetric (K : Set E) : Prop :=
  ∃ o : E, ∀ x : E, (2 : ℝ) • o - x ∈ K ↔ x ∈ K

/-- A nonzero vector `u` illuminates `x` in `K` if `x + s • u ∈ interior K` for some `s > 0`. -/
def Illuminates (K : Set E) (u x : E) : Prop :=
  u ≠ 0 ∧ ∃ s : ℝ, 0 < s ∧ x + s • u ∈ interior K

/-- A finite set of directions `U` illuminates every point of `X` in `K`. -/
def IlluminatesSet (K : Set E) (U : Finset E) (X : Set E) : Prop :=
  ∀ x ∈ X, ∃ u ∈ U, Illuminates K u x

/-- Minimum number `m(X)` of nonzero directions illuminating `X` in `K`.
Vanishes for `X = ∅`, and equals the true minimum whenever a finite illuminating cover exists. -/
noncomputable def minLights (K : Set E) (X : Set E) : ℕ :=
  sInf {n : ℕ | ∃ U : Finset E, U.card ≤ n ∧ IlluminatesSet K U X}

/-- The illumination number `I(K) = m(∂K)` of a convex body `K`. -/
noncomputable def illuminationNumber (K : Set E) : ℕ :=
  minLights K (frontier K)

/-- Two distinct points `x, y` are compatible in `K` if a single direction illuminates both. -/
def AreCompatible (K : Set E) (x y : E) : Prop :=
  x ≠ y ∧ ∃ u : E, Illuminates K u x ∧ Illuminates K u y

/-- The compatibility graph on a finite set `Z`: distinct points sharing a common light. -/
def compatGraph (K : Set E) (Z : Finset E) : SimpleGraph Z where
  Adj x y := AreCompatible K x.1 y.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, let ⟨u, hu1, hu2⟩ := h.2; ⟨u, hu2, hu1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `Z` is critical for illumination in `K`: removing any point strictly decreases `m(Z)`. -/
def IsCriticalSet (K : Set E) (Z : Finset E) : Prop :=
  ∀ z ∈ Z, minLights K ((Z : Set E) \ {z}) < minLights K (Z : Set E)

/-- Affine dimension of a set `S ⊆ E`: the `ℝ`-dimension of its direction space `vectorSpan ℝ S`. -/
noncomputable def affineDim (S : Set E) : ℕ :=
  Module.finrank ℝ (vectorSpan ℝ S)

/-- A convex polytope is the convex hull of a finite set of points. -/
def IsPolytope (P : Set E) : Prop :=
  ∃ S : Finset E, P = convexHull ℝ (S : Set E)

/-- A nonempty exposed face of `P` (including `P` itself via `φ = 0`). -/
def IsFace (P F : Set E) : Prop :=
  F ⊆ P ∧ F.Nonempty ∧ ∃ φ : E →ᵃ[ℝ] ℝ, (∀ x ∈ P, 0 ≤ φ x) ∧ F = {x ∈ P | φ x = 0}

/-- A `2`-dimensional face of `P` (taking `P` itself when `affineDim P = 2`). -/
def IsTwoFace (P F : Set E) : Prop :=
  IsFace P F ∧ affineDim F = 2

/-- A facet of `P`: a proper nonempty face of codimension `1` in `affineSpan ℝ P`. -/
def IsFacet (P F : Set E) : Prop :=
  IsFace P F ∧ F ≠ P ∧ affineDim F + 1 = affineDim P

/-- `P` has no triangular `2`-face: every `2`-dimensional face has at least `4` extreme points. -/
def HasNoTriangularTwoFace (P : Set E) : Prop :=
  ∀ F : Set E, IsTwoFace P F → 4 ≤ (F.extremePoints ℝ).ncard

/-- `P` is vertex-generated if `P + vert(P) = 2 • P`. -/
def IsVertexGenerated (P : Set E) : Prop :=
  P + P.extremePoints ℝ = (2 : ℝ) • P

/-- The standard unit cube `[0, 1]^n` in `ℝ^n = Fin n → ℝ`. -/
def unitCube (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}

/-- A face `F` is a parallelotope in its own affine hull: an injective affine image of `[0,1]^k`
where `k = affineDim F`. -/
def IsParallelotopeFace (F : Set E) : Prop :=
  ∃ e : (Fin (affineDim F) → ℝ) →ᵃ[ℝ] E,
    Function.Injective e ∧ e '' unitCube (affineDim F) = F

/-- A `2`-dimensional face `F` is a parallelogram. -/
def IsParallelogram (F : Set E) : Prop :=
  affineDim F = 2 ∧ IsParallelotopeFace F

end Geometry

/-! ### 2. Full-dimensional polytopes, lattices, normalized volume, and extremal prisms -/

section LatticePolytopes

/-- A full-dimensional `n`-polytope in `ℝ^n`: a polytope with nonempty interior. -/
def IsFullDimPolytope {n : ℕ} (P : Set (Fin n → ℝ)) : Prop :=
  IsPolytope P ∧ (interior P).Nonempty

/-- A parallelotope in `ℝ^n`: an invertible affine image of `[0, 1]^n`. -/
def IsParallelotope {n : ℕ} (P : Set (Fin n → ℝ)) : Prop :=
  ∃ e : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ), e '' unitCube n = P

/-- The standard integer lattice `ℤ^n ⊂ ℝ^n`. -/
def integerLattice (n : ℕ) : AddSubgroup (Fin n → ℝ) where
  carrier := {x | ∀ i, ∃ k : ℤ, x i = k}
  add_mem' := by
    rintro x y hx hy i
    obtain ⟨kx, hkx⟩ := hx i
    obtain ⟨ky, hky⟩ := hy i
    exact ⟨kx + ky, by simp [hkx, hky]⟩
  zero_mem' := fun _ => ⟨0, by simp⟩
  neg_mem' := by
    rintro x hx i
    obtain ⟨kx, hkx⟩ := hx i
    exact ⟨-kx, by simp [hkx]⟩

/-- `Λ` is a discrete lattice of rank `r` in `ℝ^d`: generated over `ℤ` by `r` vectors that are
`ℝ`-linearly independent. -/
def IsRankRLattice {d : ℕ} (r : ℕ) (Λ : AddSubgroup (Fin d → ℝ)) : Prop :=
  ∃ v : Fin r → (Fin d → ℝ), LinearIndependent ℝ v ∧
    (Λ : Set (Fin d → ℝ)) = (Submodule.span ℤ (Set.range v) : Set (Fin d → ℝ))

/-- `Λ` is a full-rank (rank `n`) discrete lattice in `ℝ^n`. -/
def IsFullLattice {n : ℕ} (Λ : AddSubgroup (Fin n → ℝ)) : Prop :=
  IsRankRLattice n Λ

/-- The covolume `covol(Λ)` of a full-rank lattice `Λ ⊂ ℝ^n`, defined as the absolute determinant
of any `ℤ`-basis of `Λ` (which is independent of the choice of `ℤ`-basis). -/
noncomputable def latticeCovolume {n : ℕ} (Λ : AddSubgroup (Fin n → ℝ)) : ℝ :=
  sInf {r : ℝ | ∃ b : Module.Basis (Fin n) ℝ (Fin n → ℝ),
    (Λ : Set (Fin n → ℝ)) = (Submodule.span ℤ (Set.range b) : Set (Fin n → ℝ)) ∧
    r = |Matrix.det (Matrix.of (fun i j => b j i))|}

/-- A lattice `n`-polytope with respect to a full-rank lattice `Λ ⊂ ℝ^n`: a full-dimensional
polytope whose vertices lie in a single coset of `Λ` (equivalently in `Λ` after translating
one vertex to the origin). -/
def IsLatticePolytope {n : ℕ} (Λ : AddSubgroup (Fin n → ℝ)) (P : Set (Fin n → ℝ)) : Prop :=
  IsFullDimPolytope P ∧ IsFullLattice Λ ∧
    ∃ v₀ ∈ P.extremePoints ℝ, ∀ v ∈ P.extremePoints ℝ, v - v₀ ∈ Λ

/-- Normalized lattice volume `V(P) = vol_n(P) / covol(Λ)` (with no factorial factor). -/
noncomputable def normalizedLatticeVolume {n : ℕ} (Λ : AddSubgroup (Fin n → ℝ))
    (P : Set (Fin n → ℝ)) : ℝ :=
  volume.real P / latticeCovolume Λ

/-- `P` (with lattice `Λ`) equals `Q` (with standard lattice `ℤ^n`) up to lattice coordinates
and translation: an invertible affine map whose linear part maps `Λ` onto `ℤ^n` sends `P` to `Q`. -/
def IsLatticeAffineEquiv {n : ℕ} (Λ : AddSubgroup (Fin n → ℝ))
    (P Q : Set (Fin n → ℝ)) : Prop :=
  ∃ e : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ),
    e.linear '' (Λ : Set (Fin n → ℝ)) = (integerLattice n : Set (Fin n → ℝ)) ∧
    e '' P = Q

/-- The extremal trapezoid `T = conv{(0,0), (2,0), (1,1), (0,1)} ⊂ ℝ^2` of area `3/2`. -/
def trapezoid2D : Set (Fin 2 → ℝ) :=
  convexHull ℝ ({![(0 : ℝ), 0], ![2, 0], ![1, 1], ![0, 1]} : Set (Fin 2 → ℝ))

/-- The extremal prism `T × [0, 1]^{n-2} ⊂ ℝ^n` (`n ≥ 2`) of normalized volume `3/2`. -/
def trapezoidPrism {n : ℕ} (hn : 2 ≤ n) : Set (Fin n → ℝ) :=
  {x | (![x ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩,
          x ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hn⟩] ∈ trapezoid2D) ∧
       ∀ i : Fin n, 2 ≤ i.val → x i ∈ Set.Icc (0 : ℝ) 1}

/-- The extremal centrally symmetric zonogon `H = [0,(1,0)] + [0,(0,1)] + [0,(1,1)] ⊂ ℝ^2`
of area `3`. -/
def zonogonH2D : Set (Fin 2 → ℝ) :=
  segment ℝ ![(0 : ℝ), 0] ![1, 0] +
  segment ℝ ![(0 : ℝ), 0] ![0, 1] +
  segment ℝ ![(0 : ℝ), 0] ![1, 1]

/-- The extremal centrally symmetric prism `H × [0, 1]^{n-2} ⊂ ℝ^n` (`n ≥ 2`) of volume `3`. -/
def zonogonHPrism {n : ℕ} (hn : 2 ≤ n) : Set (Fin n → ℝ) :=
  {x | (![x ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩,
          x ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hn⟩] ∈ zonogonH2D) ∧
       ∀ i : Fin n, 2 ≤ i.val → x i ∈ Set.Icc (0 : ℝ) 1}

end LatticePolytopes

/-! ### 3. Measure translate envelopes, N-rational polytopes, and fundamental domains -/

section MeasureDefs

variable {E : Type*} [MeasurableSpace E] [Add E]

/-- Topological support of a measure `μ`: points whose every open neighborhood has positive
`μ`-measure. -/
def measureSupport {F : Type*} [TopologicalSpace F] [MeasurableSpace F] (μ : Measure F) : Set F :=
  {x | ∀ O : Set F, IsOpen O → x ∈ O → 0 < μ O}

/-- The translate `μ_y = (τ_y)_* μ` of `μ` by `y`. -/
noncomputable def translateMeasure (μ : Measure E) (y : E) : Measure E :=
  μ.map (fun t => t + y)

/-- The translate envelope mass `V_μ(Y) = (⋁_{y ∈ Y} μ_y)(univ)`. Vanishes for `Y = ∅`. -/
noncomputable def translateEnvelope (μ : Measure E) (Y : Set E) : ℝ :=
  (sInf {r : ℝ≥0∞ | ∃ ν : Measure E,
    (∀ y ∈ Y, translateMeasure μ y ≤ ν) ∧ ν Set.univ = r}).toReal

/-- Uniform atomic probability measure on a finite nonempty set `F`. -/
noncomputable def uniformAtomicMeasure {F : Type*} [MeasurableSpace F] (S : Finset F) :
    Measure F :=
  ((S.card : ℝ≥0∞)⁻¹) • ∑ x ∈ S, Measure.dirac x

/-- Uniform Lebesgue probability measure `λ_U` on a bounded open set `U ⊂ ℝ^d`. -/
noncomputable def uniformLebesgueOn {d : ℕ} (U : Set (Fin d → ℝ)) : Measure (Fin d → ℝ) :=
  (volume U)⁻¹ • volume.restrict U

/-- `μ` is equivalent to Lebesgue measure restricted to `U` (mutually absolutely continuous). -/
def IsEquivalentToLebesgueOn {d : ℕ} (μ : Measure (Fin d → ℝ)) (U : Set (Fin d → ℝ)) : Prop :=
  μ ≪ volume.restrict U ∧ volume.restrict U ≪ μ

/-- A normalized facet slack `g` of `K`: `min_K g = 0`, `max_K g = 1`, and `{g = 0} ∩ K` is a
facet of `K`. -/
def IsNormalizedFacetSlack {d : ℕ} (K : Set (Fin d → ℝ)) (g : (Fin d → ℝ) →ᵃ[ℝ] ℝ) : Prop :=
  (∀ x ∈ K, 0 ≤ g x ∧ g x ≤ 1) ∧
  (∃ x ∈ K, g x = 0) ∧
  (∃ x ∈ K, g x = 1) ∧
  IsFacet K {x ∈ K | g x = 0}

/-- A polytope `K ⊂ ℝ^d` is `N`-rational on `Y` (`N ≥ 1`) if every normalized facet slack `g` of
`K` satisfies `g(y) ∈ (1/N) ℤ` for all `y ∈ Y`. -/
def IsNRationalPolytopeOn {d : ℕ} (N : ℕ) (K : Set (Fin d → ℝ)) (Y : Finset (Fin d → ℝ)) : Prop :=
  0 < N ∧ IsFullDimPolytope K ∧
    ∀ g : (Fin d → ℝ) →ᵃ[ℝ] ℝ, IsNormalizedFacetSlack K g →
      ∀ y ∈ Y, ∃ k : ℤ, g y = (k : ℝ) / (N : ℝ)

/-- Difference subgroup `Γ_S = ⟨S - S⟩` generated by all pairwise differences in `S`. -/
def diffGroup {G : Type*} [AddCommGroup G] (S : Set G) : AddSubgroup G :=
  AddSubgroup.closure {x | ∃ a ∈ S, ∃ b ∈ S, x = a - b}

/-- Borel fundamental domain `D = [0, 1)^r × ℝ^{d-r}` in a basis `b` of `ℝ^d` extending a
`ℤ`-basis of a rank-`r` lattice `Λ`. -/
def basisFundDomain {d r : ℕ} (b : Module.Basis (Fin d) ℝ (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  {x | ∀ i : Fin d, i.val < r → b.repr x i ∈ Set.Ico (0 : ℝ) 1}

end MeasureDefs

/-! ### 4. Finite-input sumsets, translational tilings, short relations, and paired colorings -/

section FiniteInputDefs

/-- `F` satisfies the reflection hypothesis in `K`: there exists `p` with `p - F ⊆ int(K)`. -/
def SatisfiesReflection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (F : Finset E) : Prop :=
  ∃ p : E, ∀ f ∈ F, p - f ∈ interior K

/-- A finite subset `S` of an additive subgroup `Γ` tiles `Γ` by translations if there exists
`B ⊆ Γ` such that every `γ ∈ Γ` has a unique representation `γ = s + b` (`s ∈ S`, `b ∈ B`). -/
def TilesAddGroup {G : Type*} [AddCommGroup G] (S : Finset G) (Γ : AddSubgroup G) : Prop :=
  (∀ s ∈ S, s ∈ Γ) ∧
    ∃ B : Set G, B ⊆ (Γ : Set G) ∧
      ∀ γ ∈ Γ, ∃! sb : G × G, sb.1 ∈ S ∧ sb.2 ∈ B ∧ sb.1 + sb.2 = γ

/-- A six-point set `F` is in the balanced-triangles class: `F = {a₁, a₂, a₃, b₁, b₂, b₃}` with
`|F| = 6` and `a₁ + a₂ + a₃ = b₁ + b₂ + b₃`. (Affine-invariant.) -/
def IsBalancedTriangles {E : Type*} [AddCommGroup E] (F : Finset E) : Prop :=
  F.card = 6 ∧
    ∃ a₁ a₂ a₃ b₁ b₂ b₃ : E,
      (F : Set E) = {a₁, a₂, a₃, b₁, b₂, b₃} ∧ a₁ + a₂ + a₃ = b₁ + b₂ + b₃

/-- All nonzero ordered differences in `F` are distinct. -/
def HasDistinctNonzeroDiffs {E : Type*} [AddCommGroup E] (F : Finset E) : Prop :=
  ∀ f₁ ∈ F, ∀ f₂ ∈ F, ∀ g₁ ∈ F, ∀ g₂ ∈ F,
    f₁ ≠ f₂ → f₁ - f₂ = g₁ - g₂ → f₁ = g₁ ∧ f₂ = g₂

/-- `c : E → ZMod 6` restricts to a bijection `F → ZMod 6` preserving every balanced additive
relation `∑_{i=1}^ℓ f_i = ∑_{i=1}^ℓ g_i` (`f_i, g_i ∈ F`) of length `1 ≤ ℓ ≤ L`. -/
def PreservesShortBalancedRelations {E : Type*} [AddCommGroup E]
    (F : Finset E) (L : ℕ) (c : E → ZMod 6) : Prop :=
  Set.BijOn c (F : Set E) Set.univ ∧
    ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ L → ∀ f g : Fin ℓ → E,
      (∀ i, f i ∈ F) → (∀ i, g i ∈ F) →
      (∑ i, f i = ∑ i, g i) → (∑ i, c (f i) = ∑ i, c (g i))

/-- The overlap graph on a finite set `Y` with respect to `F`: distinct `y, z ∈ Y` are adjacent
when `(F + y) ∩ (F + z)` is nonempty. -/
def overlapGraph {E : Type*} [AddCommGroup E] [DecidableEq E]
    (F Y : Finset E) : SimpleGraph Y where
  Adj y z := y ≠ z ∧ ((F.image (· + y.1)) ∩ (F.image (· + z.1))).Nonempty
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Finset.inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Cross-pairing graph on `F + Y₀` with edges `{y + aᵢ, y + bᵢ}` (`y ∈ Y₀`, `i ∈ {1, 2, 3}`). -/
def crossPairingGraph {E : Type*} [AddCommGroup E] [DecidableEq E]
    (a₁ a₂ a₃ b₁ b₂ b₃ : E) (F Y₀ : Finset E) : SimpleGraph (F + Y₀) where
  Adj x w := x ≠ w ∧ ∃ y ∈ Y₀,
    (x.1 = y + a₁ ∧ w.1 = y + b₁) ∨ (x.1 = y + b₁ ∧ w.1 = y + a₁) ∨
    (x.1 = y + a₂ ∧ w.1 = y + b₂) ∨ (x.1 = y + b₂ ∧ w.1 = y + a₂) ∨
    (x.1 = y + a₃ ∧ w.1 = y + b₃) ∨ (x.1 = y + b₃ ∧ w.1 = y + a₃)
  symm := ⟨by
    rintro x w ⟨hne, y, hy, h⟩
    refine ⟨hne.symm, y, hy, ?_⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))))⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Cross-pairing test (Theorem 6.2(a)): the cross-pairing graph on `F + Y₀` has no odd cycle. -/
def PassesCrossPairingTest {E : Type*} [AddCommGroup E] [DecidableEq E]
    (a₁ a₂ a₃ b₁ b₂ b₃ : E) (F Y₀ : Finset E) : Prop :=
  ∀ (v : F + Y₀) (p : (crossPairingGraph a₁ a₂ a₃ b₁ b₂ b₃ F Y₀).Walk v v),
    p.IsCycle → ¬ Odd p.length

/-- Single-cross pairing test (Theorem 6.2(b)): for the partition `{a₁, a₂}, {b₁, b₂}, {a₃, b₃}`
with `L = ⟨a₁ - a₂, b₁ - b₂, a₃ - b₃⟩`, `Y₀` lies in a single `⟨F - F⟩`-coset `y₀ + ⟨F - F⟩`
and its image in `⟨F - F⟩ / L` (where `a₃ - a₁` represents `(1, 0)` and `b₁ - a₁` represents
`(0, 1)`) contains no `n : ℤ` with both `(n, 0)` and `(n, 1)` together with `(n + 1, 0)` or
`(n + 1, 1)`. -/
def PassesSingleCrossTest {E : Type*} [AddCommGroup E] [DecidableEq E]
    (a₁ a₂ a₃ b₁ b₂ b₃ : E) (F Y₀ : Finset E) : Prop :=
  let L := AddSubgroup.closure ({a₁ - a₂, b₁ - b₂, a₃ - b₃} : Set E)
  ∃ y₀ : E, (∀ y ∈ Y₀, y - y₀ ∈ diffGroup (F : Set E)) ∧
    ¬ ∃ n : ℤ,
      (∃ y ∈ Y₀, (y - y₀) - n • (a₃ - a₁) ∈ L) ∧
      (∃ y ∈ Y₀, (y - y₀) - (n • (a₃ - a₁) + (b₁ - a₁)) ∈ L) ∧
      ((∃ y ∈ Y₀, (y - y₀) - (n + 1) • (a₃ - a₁) ∈ L) ∨
       (∃ y ∈ Y₀, (y - y₀) - ((n + 1) • (a₃ - a₁) + (b₁ - a₁)) ∈ L))

/-- At least one of the 15 hereditary paired-coloring tests of Theorem 6.2 succeeds on `Y₀`. -/
def PassesOneOfFifteenTests {E : Type*} [AddCommGroup E] [DecidableEq E]
    (F Y₀ : Finset E) : Prop :=
  ∃ a₁ a₂ a₃ b₁ b₂ b₃ : E,
    F = {a₁, a₂, a₃, b₁, b₂, b₃} ∧ a₁ + a₂ + a₃ = b₁ + b₂ + b₃ ∧
    (PassesCrossPairingTest a₁ a₂ a₃ b₁ b₂ b₃ F Y₀ ∨
     PassesSingleCrossTest a₁ a₂ a₃ b₁ b₂ b₃ F Y₀)

/-! ### 5. Open lattice sections -/

/-- The open lattice section `(t + Λ) ∩ U`. -/
def openSection {d : ℕ} (U : Set (Fin d → ℝ)) (Λ : AddSubgroup (Fin d → ℝ))
    (t : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {x ∈ U | x - t ∈ Λ}

/-- Maximum open section size `M = max_t |(t + Λ) ∩ U|`. -/
noncomputable def maxOpenSectionSize {d : ℕ} (U : Set (Fin d → ℝ))
    (Λ : AddSubgroup (Fin d → ℝ)) : ℕ :=
  sSup {k : ℕ | ∃ t : Fin d → ℝ, (openSection U Λ t).ncard = k}

end FiniteInputDefs

/-! ### 6. Named External Theorem Hypotheses (Zero Custom Axioms) -/

section ExternalHypotheses

/-- **Schneider (2014), Theorem 7.1.1 (Brunn–Minkowski inequality and equality).**
For `m ≥ 1`, compact convex sets `A, B ⊂ ℝ^m` of positive Lebesgue measure, and `s ∈ (0, 1)`,
`vol((1 - s)A + sB)^{1/m} ≥ (1 - s) vol(A)^{1/m} + s vol(B)^{1/m}`, with equality implying
that `B` is a positive homothet of `A` (`∃ v, r > 0, B = v + r • A`). -/
def SchneiderBrunnMinkowskiEq : Prop :=
  ∀ (m : ℕ), 1 ≤ m →
  ∀ (A B : Set (Fin m → ℝ)),
    Convex ℝ A → IsCompact A → 0 < volume.real A →
    Convex ℝ B → IsCompact B → 0 < volume.real B →
  ∀ (s : ℝ), 0 < s → s < 1 →
    ((1 - s) * (volume.real A) ^ ((1 : ℝ) / m) + s * (volume.real B) ^ ((1 : ℝ) / m) ≤
      (volume.real ((1 - s) • A + s • B)) ^ ((1 : ℝ) / m)) ∧
    ((volume.real ((1 - s) • A + s • B)) ^ ((1 : ℝ) / m) =
      (1 - s) * (volume.real A) ^ ((1 : ℝ) / m) + s * (volume.real B) ^ ((1 : ℝ) / m) →
      ∃ (v : Fin m → ℝ) (r : ℝ), 0 < r ∧ B = v +ᵥ (r • A))

/-- **Henning–Yeo (arXiv:1802.01825, Theorem 7, Section 7.5, p. 99).**
Every finite linear `4`-uniform hypergraph `(V, E)` admits a transversal `X ⊆ V` of size at
most `(|V| + |E|) / 5`. -/
def HenningYeoLinear4Uniform : Prop :=
  ∀ (N : ℕ) (V : Finset (Fin N)) (E : Finset (Finset (Fin N))),
    (∀ e ∈ E, e ⊆ V ∧ e.card = 4) →
    (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 1) →
    ∃ X : Finset (Fin N), X ⊆ V ∧
      (∀ e ∈ E, (X ∩ e).Nonempty) ∧
      5 * X.card ≤ V.card + E.card

/-- Minimum transversal number `τ(E)` of a finite hypergraph `E` on `Fin N`. -/
noncomputable def hypergraphTau {N : ℕ} (E : Finset (Finset (Fin N))) : ℕ :=
  sInf {k : ℕ | ∃ T : Finset (Fin N), T.card ≤ k ∧ ∀ e ∈ E, (T ∩ e).Nonempty}

/-- Edge-intersection graph of a finite hypergraph `E` on `Fin N`. -/
def hypergraphEdgeGraph {N : ℕ} (E : Finset (Finset (Fin N))) : SimpleGraph E where
  Adj e₁ e₂ := e₁ ≠ e₂ ∧ (e₁.1 ∩ e₂.1).Nonempty
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Finset.inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **Stehlík (2006, Graphs and Combinatorics 22, 421–426, Theorem 2).**
Every finite nonempty connected `τ`-critical hypergraph without empty edges or edge containment
satisfies `|E| ≥ 2 τ(E) - 1`. -/
def StehlikTauCritical : Prop :=
  ∀ (N : ℕ) (E : Finset (Finset (Fin N))),
    E.Nonempty →
    (∀ e ∈ E, e.Nonempty) →
    (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ⊆ e₂ → e₁ = e₂) →
    (hypergraphEdgeGraph E).Connected →
    (∀ e ∈ E, hypergraphTau (E.erase e) < hypergraphTau E) →
    2 * hypergraphTau E ≤ E.card + 1

end ExternalHypotheses

end LatticeVolumesIllumination
