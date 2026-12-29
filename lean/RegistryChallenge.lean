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

open MeasureTheory Set
open scoped Pointwise ENNReal Classical

@[expose] public section

namespace LatticeVolumesIllumination

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def IsConvexBody (K : Set E) : Prop :=
  Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty

def IsCentrallySymmetric (K : Set E) : Prop :=
  ∃ o : E, ∀ x : E, (2 : ℝ) • o - x ∈ K ↔ x ∈ K

def Illuminates (K : Set E) (u x : E) : Prop :=
  u ≠ 0 ∧ ∃ s : ℝ, 0 < s ∧ x + s • u ∈ interior K

def IlluminatesSet (K : Set E) (U : Finset E) (X : Set E) : Prop :=
  ∀ x ∈ X, ∃ u ∈ U, Illuminates K u x

noncomputable def minLights (K : Set E) (X : Set E) : ℕ :=
  sInf {n : ℕ | ∃ U : Finset E, U.card ≤ n ∧ IlluminatesSet K U X}

noncomputable def illuminationNumber (K : Set E) : ℕ :=
  minLights K (frontier K)

def AreCompatible (K : Set E) (x y : E) : Prop :=
  x ≠ y ∧ ∃ u : E, Illuminates K u x ∧ Illuminates K u y

def compatGraph (K : Set E) (Z : Finset E) : SimpleGraph Z where
  Adj x y := AreCompatible K x.1 y.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, let ⟨u, hu1, hu2⟩ := h.2; ⟨u, hu2, hu1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def IsCriticalSet (K : Set E) (Z : Finset E) : Prop :=
  ∀ z ∈ Z, minLights K ((Z : Set E) \ {z}) < minLights K (Z : Set E)

noncomputable def affineDim (S : Set E) : ℕ :=
  Module.finrank ℝ (vectorSpan ℝ S)

def IsPolytope (P : Set E) : Prop :=
  ∃ S : Finset E, P = convexHull ℝ (S : Set E)

def IsFace (P F : Set E) : Prop :=
  F ⊆ P ∧ F.Nonempty ∧ ∃ φ : E →ᵃ[ℝ] ℝ, (∀ x ∈ P, 0 ≤ φ x) ∧ F = {x ∈ P | φ x = 0}

def IsTwoFace (P F : Set E) : Prop :=
  IsFace P F ∧ affineDim F = 2

def IsFacet (P F : Set E) : Prop :=
  IsFace P F ∧ F ≠ P ∧ affineDim F + 1 = affineDim P

def HasNoTriangularTwoFace (P : Set E) : Prop :=
  ∀ F : Set E, IsTwoFace P F → 4 ≤ (F.extremePoints ℝ).ncard

def IsVertexGenerated (P : Set E) : Prop :=
  P + P.extremePoints ℝ = (2 : ℝ) • P

def unitCube (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}

def IsParallelotopeFace (F : Set E) : Prop :=
  ∃ e : (Fin (affineDim F) → ℝ) →ᵃ[ℝ] E,
    Function.Injective e ∧ e '' unitCube (affineDim F) = F

def IsParallelogram (F : Set E) : Prop :=
  affineDim F = 2 ∧ IsParallelotopeFace F

end Geometry

section LatticePolytopes

def IsFullDimPolytope {n : ℕ} (P : Set (Fin n → ℝ)) : Prop :=
  IsPolytope P ∧ (interior P).Nonempty

def IsParallelotope {n : ℕ} (P : Set (Fin n → ℝ)) : Prop :=
  ∃ e : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ), e '' unitCube n = P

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

def IsRankRLattice {d : ℕ} (r : ℕ) (Λ : AddSubgroup (Fin d → ℝ)) : Prop :=
  ∃ v : Fin r → (Fin d → ℝ), LinearIndependent ℝ v ∧
    (Λ : Set (Fin d → ℝ)) = (Submodule.span ℤ (Set.range v) : Set (Fin d → ℝ))

def IsFullLattice {n : ℕ} (Λ : AddSubgroup (Fin n → ℝ)) : Prop :=
  IsRankRLattice n Λ

noncomputable def latticeCovolume {n : ℕ} (Λ : AddSubgroup (Fin n → ℝ)) : ℝ :=
  sInf {r : ℝ | ∃ b : Module.Basis (Fin n) ℝ (Fin n → ℝ),
    (Λ : Set (Fin n → ℝ)) = (Submodule.span ℤ (Set.range b) : Set (Fin n → ℝ)) ∧
    r = |Matrix.det (Matrix.of (fun i j => b j i))|}

def IsLatticePolytope {n : ℕ} (Λ : AddSubgroup (Fin n → ℝ)) (P : Set (Fin n → ℝ)) : Prop :=
  IsFullDimPolytope P ∧ IsFullLattice Λ ∧
    ∃ v₀ ∈ P.extremePoints ℝ, ∀ v ∈ P.extremePoints ℝ, v - v₀ ∈ Λ

noncomputable def normalizedLatticeVolume {n : ℕ} (Λ : AddSubgroup (Fin n → ℝ))
    (P : Set (Fin n → ℝ)) : ℝ :=
  volume.real P / latticeCovolume Λ

def IsLatticeAffineEquiv {n : ℕ} (Λ : AddSubgroup (Fin n → ℝ))
    (P Q : Set (Fin n → ℝ)) : Prop :=
  ∃ e : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ),
    e.linear '' (Λ : Set (Fin n → ℝ)) = (integerLattice n : Set (Fin n → ℝ)) ∧
    e '' P = Q

def trapezoid2D : Set (Fin 2 → ℝ) :=
  convexHull ℝ ({![(0 : ℝ), 0], ![2, 0], ![1, 1], ![0, 1]} : Set (Fin 2 → ℝ))

def trapezoidPrism {n : ℕ} (hn : 2 ≤ n) : Set (Fin n → ℝ) :=
  {x | (![x ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩,
          x ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hn⟩] ∈ trapezoid2D) ∧
       ∀ i : Fin n, 2 ≤ i.val → x i ∈ Set.Icc (0 : ℝ) 1}

def zonogonH2D : Set (Fin 2 → ℝ) :=
  segment ℝ ![(0 : ℝ), 0] ![1, 0] +
  segment ℝ ![(0 : ℝ), 0] ![0, 1] +
  segment ℝ ![(0 : ℝ), 0] ![1, 1]

def zonogonHPrism {n : ℕ} (hn : 2 ≤ n) : Set (Fin n → ℝ) :=
  {x | (![x ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩,
          x ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hn⟩] ∈ zonogonH2D) ∧
       ∀ i : Fin n, 2 ≤ i.val → x i ∈ Set.Icc (0 : ℝ) 1}

end LatticePolytopes

section MeasureDefs

variable {E : Type*} [MeasurableSpace E] [Add E]

def measureSupport {F : Type*} [TopologicalSpace F] [MeasurableSpace F] (μ : Measure F) : Set F :=
  {x | ∀ O : Set F, IsOpen O → x ∈ O → 0 < μ O}

noncomputable def translateMeasure (μ : Measure E) (y : E) : Measure E :=
  μ.map (fun t => t + y)

noncomputable def translateEnvelope (μ : Measure E) (Y : Set E) : ℝ :=
  (sInf {r : ℝ≥0∞ | ∃ ν : Measure E,
    (∀ y ∈ Y, translateMeasure μ y ≤ ν) ∧ ν Set.univ = r}).toReal

noncomputable def uniformAtomicMeasure {F : Type*} [MeasurableSpace F] (S : Finset F) :
    Measure F :=
  ((S.card : ℝ≥0∞)⁻¹) • ∑ x ∈ S, Measure.dirac x

noncomputable def uniformLebesgueOn {d : ℕ} (U : Set (Fin d → ℝ)) : Measure (Fin d → ℝ) :=
  (volume U)⁻¹ • volume.restrict U

def IsEquivalentToLebesgueOn {d : ℕ} (μ : Measure (Fin d → ℝ)) (U : Set (Fin d → ℝ)) : Prop :=
  μ ≪ volume.restrict U ∧ volume.restrict U ≪ μ

def IsNormalizedFacetSlack {d : ℕ} (K : Set (Fin d → ℝ)) (g : (Fin d → ℝ) →ᵃ[ℝ] ℝ) : Prop :=
  (∀ x ∈ K, 0 ≤ g x ∧ g x ≤ 1) ∧
  (∃ x ∈ K, g x = 0) ∧
  (∃ x ∈ K, g x = 1) ∧
  IsFacet K {x ∈ K | g x = 0}

def IsNRationalPolytopeOn {d : ℕ} (N : ℕ) (K : Set (Fin d → ℝ)) (Y : Finset (Fin d → ℝ)) : Prop :=
  0 < N ∧ IsFullDimPolytope K ∧
    ∀ g : (Fin d → ℝ) →ᵃ[ℝ] ℝ, IsNormalizedFacetSlack K g →
      ∀ y ∈ Y, ∃ k : ℤ, g y = (k : ℝ) / (N : ℝ)

def diffGroup {G : Type*} [AddCommGroup G] (S : Set G) : AddSubgroup G :=
  AddSubgroup.closure {x | ∃ a ∈ S, ∃ b ∈ S, x = a - b}

def basisFundDomain {d r : ℕ} (b : Module.Basis (Fin d) ℝ (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  {x | ∀ i : Fin d, i.val < r → b.repr x i ∈ Set.Ico (0 : ℝ) 1}

end MeasureDefs

section FiniteInputDefs

def SatisfiesReflection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (F : Finset E) : Prop :=
  ∃ p : E, ∀ f ∈ F, p - f ∈ interior K

def TilesAddGroup {G : Type*} [AddCommGroup G] (S : Finset G) (Γ : AddSubgroup G) : Prop :=
  (∀ s ∈ S, s ∈ Γ) ∧
    ∃ B : Set G, B ⊆ (Γ : Set G) ∧
      ∀ γ ∈ Γ, ∃! sb : G × G, sb.1 ∈ S ∧ sb.2 ∈ B ∧ sb.1 + sb.2 = γ

def IsBalancedTriangles {E : Type*} [AddCommGroup E] (F : Finset E) : Prop :=
  F.card = 6 ∧
    ∃ a₁ a₂ a₃ b₁ b₂ b₃ : E,
      (F : Set E) = {a₁, a₂, a₃, b₁, b₂, b₃} ∧ a₁ + a₂ + a₃ = b₁ + b₂ + b₃

def HasDistinctNonzeroDiffs {E : Type*} [AddCommGroup E] (F : Finset E) : Prop :=
  ∀ f₁ ∈ F, ∀ f₂ ∈ F, ∀ g₁ ∈ F, ∀ g₂ ∈ F,
    f₁ ≠ f₂ → f₁ - f₂ = g₁ - g₂ → f₁ = g₁ ∧ f₂ = g₂

def PreservesShortBalancedRelations {E : Type*} [AddCommGroup E]
    (F : Finset E) (L : ℕ) (c : E → ZMod 6) : Prop :=
  Set.BijOn c (F : Set E) Set.univ ∧
    ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ L → ∀ f g : Fin ℓ → E,
      (∀ i, f i ∈ F) → (∀ i, g i ∈ F) →
      (∑ i, f i = ∑ i, g i) → (∑ i, c (f i) = ∑ i, c (g i))

def overlapGraph {E : Type*} [AddCommGroup E] [DecidableEq E]
    (F Y : Finset E) : SimpleGraph Y where
  Adj y z := y ≠ z ∧ ((F.image (· + y.1)) ∩ (F.image (· + z.1))).Nonempty
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Finset.inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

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

def PassesCrossPairingTest {E : Type*} [AddCommGroup E] [DecidableEq E]
    (a₁ a₂ a₃ b₁ b₂ b₃ : E) (F Y₀ : Finset E) : Prop :=
  ∀ (v : F + Y₀) (p : (crossPairingGraph a₁ a₂ a₃ b₁ b₂ b₃ F Y₀).Walk v v),
    p.IsCycle → ¬ Odd p.length

def PassesSingleCrossTest {E : Type*} [AddCommGroup E] [DecidableEq E]
    (a₁ a₂ a₃ b₁ b₂ b₃ : E) (F Y₀ : Finset E) : Prop :=
  let L := AddSubgroup.closure ({a₁ - a₂, b₁ - b₂, a₃ - b₃} : Set E)
  ∃ y₀ : E, (∀ y ∈ Y₀, y - y₀ ∈ diffGroup (F : Set E)) ∧
    ¬ ∃ n : ℤ,
      (∃ y ∈ Y₀, (y - y₀) - n • (a₃ - a₁) ∈ L) ∧
      (∃ y ∈ Y₀, (y - y₀) - (n • (a₃ - a₁) + (b₁ - a₁)) ∈ L) ∧
      ((∃ y ∈ Y₀, (y - y₀) - (n + 1) • (a₃ - a₁) ∈ L) ∨
       (∃ y ∈ Y₀, (y - y₀) - ((n + 1) • (a₃ - a₁) + (b₁ - a₁)) ∈ L))

def PassesOneOfFifteenTests {E : Type*} [AddCommGroup E] [DecidableEq E]
    (F Y₀ : Finset E) : Prop :=
  ∃ a₁ a₂ a₃ b₁ b₂ b₃ : E,
    F = {a₁, a₂, a₃, b₁, b₂, b₃} ∧ a₁ + a₂ + a₃ = b₁ + b₂ + b₃ ∧
    (PassesCrossPairingTest a₁ a₂ a₃ b₁ b₂ b₃ F Y₀ ∨
     PassesSingleCrossTest a₁ a₂ a₃ b₁ b₂ b₃ F Y₀)

def openSection {d : ℕ} (U : Set (Fin d → ℝ)) (Λ : AddSubgroup (Fin d → ℝ))
    (t : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {x ∈ U | x - t ∈ Λ}

noncomputable def maxOpenSectionSize {d : ℕ} (U : Set (Fin d → ℝ))
    (Λ : AddSubgroup (Fin d → ℝ)) : ℕ :=
  sSup {k : ℕ | ∃ t : Fin d → ℝ, (openSection U Λ t).ncard = k}

end FiniteInputDefs

section ExternalHypotheses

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

def HenningYeoLinear4Uniform : Prop :=
  ∀ (N : ℕ) (V : Finset (Fin N)) (E : Finset (Finset (Fin N))),
    (∀ e ∈ E, e ⊆ V ∧ e.card = 4) →
    (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 1) →
    ∃ X : Finset (Fin N), X ⊆ V ∧
      (∀ e ∈ E, (X ∩ e).Nonempty) ∧
      5 * X.card ≤ V.card + E.card

noncomputable def hypergraphTau {N : ℕ} (E : Finset (Finset (Fin N))) : ℕ :=
  sInf {k : ℕ | ∃ T : Finset (Fin N), T.card ≤ k ∧ ∀ e ∈ E, (T ∩ e).Nonempty}

def hypergraphEdgeGraph {N : ℕ} (E : Finset (Finset (Fin N))) : SimpleGraph E where
  Adj e₁ e₂ := e₁ ≠ e₂ ∧ (e₁.1 ∩ e₂.1).Nonempty
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Finset.inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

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

namespace LatticeVolumesIllumination.Paper

/-- **Theorem 1.1(a):** Every lattice `n`-polytope (`n ≥ 1`) with no triangular `2`-face satisfies
`V(P) ≥ 1`. -/
theorem theorem_1_1_a {n : ℕ} (hn : 1 ≤ n)
    {Λ : AddSubgroup (Fin n → ℝ)} {P : Set (Fin n → ℝ)}
    (hP : IsLatticePolytope Λ P) (hnt : HasNoTriangularTwoFace P) :
    (1 : ℝ) ≤ normalizedLatticeVolume Λ P := by
  sorry

/-- **Theorem 1.1(b):** Every nonparallelotope lattice `n`-polytope (`n ≥ 1`) with no triangular
`2`-face satisfies `V(P) ≥ 3/2`. For `n ≥ 2`, equality `V(P) = 3/2` holds if and only if, up to
lattice coordinates and translation, `P = T × [0, 1]^{n-2}` where
`T = conv{(0,0), (2,0), (1,1), (0,1)}`. -/
theorem theorem_1_1_b {n : ℕ} (hn : 1 ≤ n)
    {Λ : AddSubgroup (Fin n → ℝ)} {P : Set (Fin n → ℝ)}
    (hP : IsLatticePolytope Λ P) (hnt : HasNoTriangularTwoFace P) :
    (¬ IsParallelotope P → (3 : ℝ) / 2 ≤ normalizedLatticeVolume Λ P) ∧
    (∀ hn2 : 2 ≤ n,
      normalizedLatticeVolume Λ P = (3 : ℝ) / 2 ↔
        IsLatticeAffineEquiv Λ P (trapezoidPrism hn2)) := by
  sorry

/-- **Theorem 1.1(c):** Every lattice `n`-polytope (`n ≥ 1`) with no triangular `2`-face and at
least one `2`-face having `≥ 5` vertices satisfies `V(P) > 2`. -/
theorem theorem_1_1_c {n : ℕ} (hn : 1 ≤ n)
    {Λ : AddSubgroup (Fin n → ℝ)} {P : Set (Fin n → ℝ)}
    (hP : IsLatticePolytope Λ P) (hnt : HasNoTriangularTwoFace P)
    (h5 : ∃ F : Set (Fin n → ℝ), IsTwoFace P F ∧ 5 ≤ (F.extremePoints ℝ).ncard) :
    (2 : ℝ) < normalizedLatticeVolume Λ P := by
  sorry

/-- **Theorem 1.1(d):** Every centrally symmetric nonparallelotope lattice `n`-polytope (`n ≥ 1`)
with no triangular `2`-face satisfies `V(P) ≥ 3`, with equality if and only if (`n ≥ 2` and)
up to lattice coordinates and translation, `P = H × [0, 1]^{n-2}` where
`H = [0,(1,0)] + [0,(0,1)] + [0,(1,1)]`. Uses `SchneiderBrunnMinkowskiEq`. -/
theorem theorem_1_1_d (hBM : SchneiderBrunnMinkowskiEq)
    {n : ℕ} (hn : 1 ≤ n)
    {Λ : AddSubgroup (Fin n → ℝ)} {P : Set (Fin n → ℝ)}
    (hP : IsLatticePolytope Λ P) (hnt : HasNoTriangularTwoFace P)
    (hcs : IsCentrallySymmetric P) (hnp : ¬ IsParallelotope P) :
    (3 : ℝ) ≤ normalizedLatticeVolume Λ P ∧
    ∃ hn2 : 2 ≤ n,
      normalizedLatticeVolume Λ P = 3 ↔
        IsLatticeAffineEquiv Λ P (zonogonHPrism hn2) := by
  sorry

/-- **Theorem 1.2(a):** Every centrally symmetric lattice `n`-polytope (`n ≥ 1`) with no
triangular `2`-face and `V(P) ≤ 6` satisfies `I(P) ≤ 2^n`, with equality iff `P` is a
parallelotope. Uses `SchneiderBrunnMinkowskiEq`. -/
theorem theorem_1_2_a (hBM : SchneiderBrunnMinkowskiEq)
    {n : ℕ} (hn : 1 ≤ n)
    {Λ : AddSubgroup (Fin n → ℝ)} {P : Set (Fin n → ℝ)}
    (hP : IsLatticePolytope Λ P) (hcs : IsCentrallySymmetric P)
    (hnt : HasNoTriangularTwoFace P) (hV : normalizedLatticeVolume Λ P ≤ 6) :
    illuminationNumber P ≤ 2 ^ n ∧
    (illuminationNumber P = 2 ^ n ↔ IsParallelotope P) := by
  sorry

/-- **Theorem 1.2(b):** Every centrally symmetric lattice `n`-polytope (`n ≥ 1`) with no
triangular `2`-face, `V(P) ≤ 8`, and every `2`-face a parallelogram or having `≥ 5` vertices
satisfies `I(P) ≤ 2^n`, with equality iff `P` is a parallelotope.
Uses `SchneiderBrunnMinkowskiEq`. -/
theorem theorem_1_2_b (hBM : SchneiderBrunnMinkowskiEq)
    {n : ℕ} (hn : 1 ≤ n)
    {Λ : AddSubgroup (Fin n → ℝ)} {P : Set (Fin n → ℝ)}
    (hP : IsLatticePolytope Λ P) (hcs : IsCentrallySymmetric P)
    (hnt : HasNoTriangularTwoFace P) (hV : normalizedLatticeVolume Λ P ≤ 8)
    (h2f : ∀ F : Set (Fin n → ℝ), IsTwoFace P F →
      IsParallelogram F ∨ 5 ≤ (F.extremePoints ℝ).ncard) :
    illuminationNumber P ≤ 2 ^ n ∧
    (illuminationNumber P = 2 ^ n ↔ IsParallelotope P) := by
  sorry

/-- **Theorem 1.2(b) (vertex-generated specialization):** Every centrally symmetric
vertex-generated (`P + vert(P) = 2P`) lattice `n`-polytope (`n ≥ 1`) with `V(P) ≤ 8` satisfies
`I(P) ≤ 2^n`, with equality iff `P` is a parallelotope. Uses `SchneiderBrunnMinkowskiEq`. -/
theorem theorem_1_2_b_vertex_generated (hBM : SchneiderBrunnMinkowskiEq)
    {n : ℕ} (hn : 1 ≤ n)
    {Λ : AddSubgroup (Fin n → ℝ)} {P : Set (Fin n → ℝ)}
    (hP : IsLatticePolytope Λ P) (hcs : IsCentrallySymmetric P)
    (hvg : IsVertexGenerated P) (hV : normalizedLatticeVolume Λ P ≤ 8) :
    illuminationNumber P ≤ 2 ^ n ∧
    (illuminationNumber P = 2 ^ n ↔ IsParallelotope P) := by
  sorry

/-- **Theorem 1.2(c):** Every centrally symmetric lattice `n`-polytope (`n ≥ 1`) with no
triangular `2`-face, `V(P) ≤ 12`, and every facet centrally symmetric satisfies `I(P) ≤ 2^n`,
with equality iff `P` is a parallelotope. Uses `SchneiderBrunnMinkowskiEq`. -/
theorem theorem_1_2_c (hBM : SchneiderBrunnMinkowskiEq)
    {n : ℕ} (hn : 1 ≤ n)
    {Λ : AddSubgroup (Fin n → ℝ)} {P : Set (Fin n → ℝ)}
    (hP : IsLatticePolytope Λ P) (hcs : IsCentrallySymmetric P)
    (hnt : HasNoTriangularTwoFace P) (hV : normalizedLatticeVolume Λ P ≤ 12)
    (hfac : ∀ F : Set (Fin n → ℝ), IsFacet P F → IsCentrallySymmetric F) :
    illuminationNumber P ≤ 2 ^ n ∧
    (illuminationNumber P = 2 ^ n ↔ IsParallelotope P) := by
  sorry

/-- **Theorem 1.3(a):** Exact Borel fundamental-domain coset-superlevel decomposition for
`V_μ(Y) - V_μ(Q) - c` and `μ(O)` on any discrete rank-`r` lattice coset (`r ≤ d`). -/
theorem theorem_1_3_a {d r : ℕ} (hd : 1 ≤ d) (hr : r ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {Y Q : Finset (Fin d → ℝ)} (hQY : Q ⊆ Y) (hYne : Y.Nonempty)
    (hYbd : (Y : Set (Fin d → ℝ)) ⊆ frontier K)
    {Λ : AddSubgroup (Fin d → ℝ)}
    (b : Module.Basis (Fin d) ℝ (Fin d → ℝ))
    (hΛ : (Λ : Set (Fin d → ℝ)) =
      (Submodule.span ℤ (Set.range (fun i : Fin r => b ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩)) : Set (Fin d → ℝ)))
    (hcoset : ∃ y₀ : Fin d → ℝ, ∀ y ∈ Y, y - y₀ ∈ Λ)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (hμU : μ (interior K) = 1) :
    let D := basisFundDomain (r := r) b
    ∃ (σ : Measure (Fin d → ℝ)), IsProbabilityMeasure σ ∧ σ D = 1 ∧
      ∃ F : (Fin d → ℝ) → ℝ → Finset (Fin d → ℝ),
        (∀ x ∈ D, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
          (F x lam : Set (Fin d → ℝ)) ⊆ openSection (interior K) Λ x) ∧
        (∀ c : ℝ,
          translateEnvelope μ (Y : Set (Fin d → ℝ)) -
            translateEnvelope μ (Q : Set (Fin d → ℝ)) - c =
          ∫ x in D, (∫ lam in Set.Ioo (0 : ℝ) 1,
            (((F x lam + Y).card : ℝ) - ((F x lam + Q).card : ℝ) -
              c * ((F x lam).card : ℝ))) ∂σ) ∧
        (∀ O : Set (Fin d → ℝ), MeasurableSet O → O ⊆ interior K →
          μ.real O =
          ∫ x in D, (∫ lam in Set.Ioo (0 : ℝ) 1,
            ((((F x lam : Set (Fin d → ℝ)) ∩ O).ncard : ℝ))) ∂σ) := by
  sorry

/-- **Theorem 1.3(b):** For an `N`-rational polytope `K` on `Y` (`Q ⊆ Y`, `Y` nonempty in `∂K`)
with `Λ = ⟨Y - Y⟩`, the minimum ratio `c = p / q` (`1 ≤ q ≤ N^d`, `gcd(p, q) = 1`) exists,
`V_μ(Y) - V_μ(Q) ≥ c` holds for every Borel probability `μ` on `int(K)`, and equality is
attained by the uniform atomic probability measure on any minimizing subset `F*`. -/
theorem theorem_1_3_b {d N : ℕ} (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} {Y Q : Finset (Fin d → ℝ)}
    (hNR : IsNRationalPolytopeOn N K Y) (hQY : Q ⊆ Y) (hYne : Y.Nonempty)
    (hYbd : (Y : Set (Fin d → ℝ)) ⊆ frontier K) :
    let Λ := diffGroup (Y : Set (Fin d → ℝ))
    ∃ p q : ℕ, 1 ≤ q ∧ q ≤ N ^ d ∧ Nat.Coprime p q ∧
      let c : ℝ := (p : ℝ) / (q : ℝ)
      (∀ t ∈ interior K, ∀ F : Finset (Fin d → ℝ), F.Nonempty →
        (F : Set (Fin d → ℝ)) ⊆ openSection (interior K) Λ t →
        c ≤ (((F + Y).card : ℝ) - ((F + Q).card : ℝ)) / (F.card : ℝ)) ∧
      (∃ t ∈ interior K, ∃ Fstar : Finset (Fin d → ℝ), Fstar.Nonempty ∧
        (Fstar : Set (Fin d → ℝ)) ⊆ openSection (interior K) Λ t ∧
        (((Fstar + Y).card : ℝ) - ((Fstar + Q).card : ℝ)) / (Fstar.card : ℝ) = c) ∧
      (∀ (μ : Measure (Fin d → ℝ)), IsProbabilityMeasure μ → μ (interior K) = 1 →
        c ≤ translateEnvelope μ (Y : Set (Fin d → ℝ)) -
            translateEnvelope μ (Q : Set (Fin d → ℝ))) ∧
      (∀ t ∈ interior K, ∀ Fstar : Finset (Fin d → ℝ), Fstar.Nonempty →
        (Fstar : Set (Fin d → ℝ)) ⊆ openSection (interior K) Λ t →
        (((Fstar + Y).card : ℝ) - ((Fstar + Q).card : ℝ)) / (Fstar.card : ℝ) = c →
        translateEnvelope (uniformAtomicMeasure Fstar) (Y : Set (Fin d → ℝ)) -
          translateEnvelope (uniformAtomicMeasure Fstar) (Q : Set (Fin d → ℝ)) = c) := by
  sorry

/-- **Theorem 1.3(c):** Under the hypotheses of Theorem 1.3(b) with lowest-terms minimum
`c = p / q` (`1 ≤ q ≤ N^d`, `gcd(p, q) = 1`), the three strictness conditions (i), (ii), (iii)
are equivalent, and whenever (ii) holds on an open set `O ⊆ int(K)`, every Borel probability
`μ` on `int(K)` satisfies the quantitative bound `V_μ(Y) - V_μ(Q) ≥ c + μ(O) / (q N^d)`. -/
theorem theorem_1_3_c {d N p q : ℕ} (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} {Y Q : Finset (Fin d → ℝ)}
    (hNR : IsNRationalPolytopeOn N K Y) (hQY : Q ⊆ Y) (hYne : Y.Nonempty)
    (hYbd : (Y : Set (Fin d → ℝ)) ⊆ frontier K)
    (hq1 : 1 ≤ q) (hqN : q ≤ N ^ d) (hcop : Nat.Coprime p q)
    (hc_lb : ∀ t ∈ interior K, ∀ F : Finset (Fin d → ℝ), F.Nonempty →
      (F : Set (Fin d → ℝ)) ⊆ openSection (interior K) (diffGroup (Y : Set (Fin d → ℝ))) t →
      ((p : ℝ) / (q : ℝ)) ≤ (((F + Y).card : ℝ) - ((F + Q).card : ℝ)) / (F.card : ℝ))
    (hc_att : ∃ t ∈ interior K, ∃ Fstar : Finset (Fin d → ℝ), Fstar.Nonempty ∧
      (Fstar : Set (Fin d → ℝ)) ⊆ openSection (interior K) (diffGroup (Y : Set (Fin d → ℝ))) t ∧
      (((Fstar + Y).card : ℝ) - ((Fstar + Q).card : ℝ)) / (Fstar.card : ℝ) = (p : ℝ) / (q : ℝ)) :
    let Λ := diffGroup (Y : Set (Fin d → ℝ))
    let c : ℝ := (p : ℝ) / (q : ℝ)
    let cond_i : Prop :=
      ∀ (μ : Measure (Fin d → ℝ)), IsProbabilityMeasure μ → μ (interior K) = 1 →
        measureSupport μ = K →
        c < translateEnvelope μ (Y : Set (Fin d → ℝ)) -
            translateEnvelope μ (Q : Set (Fin d → ℝ))
    let cond_ii_on (O : Set (Fin d → ℝ)) : Prop :=
      IsOpen O ∧ O.Nonempty ∧ O ⊆ interior K ∧
      ∀ t ∈ O, ∀ F : Finset (Fin d → ℝ),
        (F : Set (Fin d → ℝ)) ⊆ openSection (interior K) Λ t → t ∈ F →
        c * (F.card : ℝ) < ((F + Y).card : ℝ) - ((F + Q).card : ℝ)
    let cond_ii : Prop := ∃ O : Set (Fin d → ℝ), cond_ii_on O
    let cond_iii : Prop :=
      ∃ t₀ ∈ interior K, openSection (frontier K) Λ t₀ = ∅ ∧
        ∀ F : Finset (Fin d → ℝ),
          (F : Set (Fin d → ℝ)) ⊆ openSection (interior K) Λ t₀ → t₀ ∈ F →
          c * (F.card : ℝ) < ((F + Y).card : ℝ) - ((F + Q).card : ℝ)
    (cond_i ↔ cond_ii) ∧ (cond_ii ↔ cond_iii) ∧
    (∀ O : Set (Fin d → ℝ), cond_ii_on O →
      ∀ (μ : Measure (Fin d → ℝ)), IsProbabilityMeasure μ → μ (interior K) = 1 →
        c + μ.real O / ((q : ℝ) * (N : ℝ) ^ d) ≤
          translateEnvelope μ (Y : Set (Fin d → ℝ)) -
          translateEnvelope μ (Q : Set (Fin d → ℝ))) := by
  sorry

/-- **Theorem 1.3(d):** Under the hypotheses of Theorem 1.3(b) with minimum `c`, strictness
`V_μ(Y) - V_μ(Q) > c` for all Lebesgue-equivalent Borel probabilities `μ` on `int(K)` is
equivalent to strictness for uniform Lebesgue measure `λ_U`, and equivalent to existence of
`t₀ ∈ int(K)` with `(t₀ + Λ) ∩ ∂K = ∅` whose full section `F₀ = (t₀ + Λ) ∩ int(K)` satisfies
`|F₀ + Y| - |F₀ + Q| > c |F₀|`. -/
theorem theorem_1_3_d {d N p q : ℕ} (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} {Y Q : Finset (Fin d → ℝ)}
    (hNR : IsNRationalPolytopeOn N K Y) (hQY : Q ⊆ Y) (hYne : Y.Nonempty)
    (hYbd : (Y : Set (Fin d → ℝ)) ⊆ frontier K)
    (hq1 : 1 ≤ q) (hqN : q ≤ N ^ d) (hcop : Nat.Coprime p q)
    (hc_lb : ∀ t ∈ interior K, ∀ F : Finset (Fin d → ℝ), F.Nonempty →
      (F : Set (Fin d → ℝ)) ⊆ openSection (interior K) (diffGroup (Y : Set (Fin d → ℝ))) t →
      ((p : ℝ) / (q : ℝ)) ≤ (((F + Y).card : ℝ) - ((F + Q).card : ℝ)) / (F.card : ℝ))
    (hc_att : ∃ t ∈ interior K, ∃ Fstar : Finset (Fin d → ℝ), Fstar.Nonempty ∧
      (Fstar : Set (Fin d → ℝ)) ⊆ openSection (interior K) (diffGroup (Y : Set (Fin d → ℝ))) t ∧
      (((Fstar + Y).card : ℝ) - ((Fstar + Q).card : ℝ)) / (Fstar.card : ℝ) = (p : ℝ) / (q : ℝ)) :
    let Λ := diffGroup (Y : Set (Fin d → ℝ))
    let c : ℝ := (p : ℝ) / (q : ℝ)
    ((∀ (μ : Measure (Fin d → ℝ)), IsProbabilityMeasure μ → μ (interior K) = 1 →
        IsEquivalentToLebesgueOn μ (interior K) →
        c < translateEnvelope μ (Y : Set (Fin d → ℝ)) -
            translateEnvelope μ (Q : Set (Fin d → ℝ))) ↔
     (c < translateEnvelope (uniformLebesgueOn (interior K)) (Y : Set (Fin d → ℝ)) -
          translateEnvelope (uniformLebesgueOn (interior K)) (Q : Set (Fin d → ℝ)))) ∧
    ((c < translateEnvelope (uniformLebesgueOn (interior K)) (Y : Set (Fin d → ℝ)) -
          translateEnvelope (uniformLebesgueOn (interior K)) (Q : Set (Fin d → ℝ))) ↔
     (∃ t₀ ∈ interior K, openSection (frontier K) Λ t₀ = ∅ ∧
        ∃ F₀ : Finset (Fin d → ℝ),
          (F₀ : Set (Fin d → ℝ)) = openSection (interior K) Λ t₀ ∧
          c * (F₀.card : ℝ) < ((F₀ + Y).card : ℝ) - ((F₀ + Q).card : ℝ))) := by
  sorry

/-- **Corollary 4.1 (Singleton-coset strictness test):** Under the hypotheses of Theorem 1.3(b)
with `c < |Y| - |Q|`, if `v ∈ ∂K` and `w` satisfies `(v + Λ) ∩ int(K) = ∅`, `w` illuminates `v`,
and every `u ∈ ((v + Λ) ∩ ∂K) \ {v}` admits a facet slack `g_u` vanishing at `u` with
`(g_u)_lin(w) < 0`, then Theorem 1.3(c)(iii) holds at `t₀ = v + ε • w` for all sufficiently
small `ε > 0`. -/
theorem corollary_4_1 {d N : ℕ} (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} {Y Q : Finset (Fin d → ℝ)} {c : ℝ}
    (hNR : IsNRationalPolytopeOn N K Y) (hQY : Q ⊆ Y) (hYne : Y.Nonempty)
    (hYbd : (Y : Set (Fin d → ℝ)) ⊆ frontier K)
    (hc : c < (Y.card : ℝ) - (Q.card : ℝ))
    {v w : Fin d → ℝ} (hv : v ∈ frontier K)
    (hvU : openSection (interior K) (diffGroup (Y : Set (Fin d → ℝ))) v = ∅)
    (hw : Illuminates K w v)
    (hu_slack : ∀ u ∈ openSection (frontier K) (diffGroup (Y : Set (Fin d → ℝ))) v, u ≠ v →
      ∃ g : (Fin d → ℝ) →ᵃ[ℝ] ℝ, IsNormalizedFacetSlack K g ∧ g u = 0 ∧ g.linear w < 0) :
    let Λ := diffGroup (Y : Set (Fin d → ℝ))
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      let t₀ := v + ε • w
      t₀ ∈ interior K ∧ openSection (frontier K) Λ t₀ = ∅ ∧
        ∀ F : Finset (Fin d → ℝ),
          (F : Set (Fin d → ℝ)) ⊆ openSection (interior K) Λ t₀ → t₀ ∈ F →
          c * (F.card : ℝ) < ((F + Y).card : ℝ) - ((F + Q).card : ℝ) := by
  sorry

/-- **Theorem 1.4(a) (collinear):** For any finite collinear `F ⊂ int(K)` and finite `Y ⊂ ∂K`,
`|F + Y| ≥ |F| m(Y)`. -/
theorem theorem_1_4_a_collinear {d : ℕ} (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {Y F : Finset (Fin d → ℝ)}
    (hY : (Y : Set (Fin d → ℝ)) ⊆ frontier K)
    (hF : (F : Set (Fin d → ℝ)) ⊆ interior K)
    (hcol : affineDim (F : Set (Fin d → ℝ)) ≤ 1) :
    F.card * minLights K (Y : Set (Fin d → ℝ)) ≤ (F + Y).card := by
  sorry

/-- **Theorem 1.4(a) (planar `|F| ≤ 6`):** For any finite `F ⊂ int(K)` of affine dimension at
most `2` with `|F| ≤ 6` (no reflection hypothesis) and finite `Y ⊂ ∂K`,
`|F + Y| ≥ |F| m(Y)`. -/
theorem theorem_1_4_a_planar {d : ℕ} (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {Y F : Finset (Fin d → ℝ)}
    (hY : (Y : Set (Fin d → ℝ)) ⊆ frontier K)
    (hF : (F : Set (Fin d → ℝ)) ⊆ interior K)
    (hdim : affineDim (F : Set (Fin d → ℝ)) ≤ 2) (hcard : F.card ≤ 6) :
    F.card * minLights K (Y : Set (Fin d → ℝ)) ≤ (F + Y).card := by
  sorry

/-- **Theorem 1.4(a) (standalone planar hexagon bound):** For any six planar points `F ⊂ ℝ²` and
the six vertices `Z` of a convex hexagon, `|F + Z| ≥ 18`. -/
theorem theorem_1_4_a_hexagon {F Z : Finset (Fin 2 → ℝ)}
    (hF : F.card = 6) (hZ : Z.card = 6)
    (hhex : (Z : Set (Fin 2 → ℝ)) = (convexHull ℝ (Z : Set (Fin 2 → ℝ))).extremePoints ℝ) :
    18 ≤ (F + Z).card := by
  sorry

/-- **Theorem 1.4(b):** For any finite `F ⊂ int(K)` with `|F| ≤ 5` satisfying the reflection
hypothesis in `K`, and any finite `Y ⊂ ∂K`, `|F + Y| ≥ |F| m(Y)`.
Uses `HenningYeoLinear4Uniform`. -/
theorem theorem_1_4_b (hHY : HenningYeoLinear4Uniform)
    {d : ℕ} (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {Y F : Finset (Fin d → ℝ)}
    (hY : (Y : Set (Fin d → ℝ)) ⊆ frontier K)
    (hF : (F : Set (Fin d → ℝ)) ⊆ interior K)
    (hcard : F.card ≤ 5) (hrefl : SatisfiesReflection K F) :
    F.card * minLights K (Y : Set (Fin d → ℝ)) ≤ (F + Y).card := by
  sorry

/-- **Theorem 5.2 (Cyclic tilings outside balanced triangles):** For any six-point set `F` of
affine dimension `4` in `ℝ^d` and `f₆ ∈ F`, either `F` is in the balanced-triangles class or
`S = F - f₆` tiles `Γ = ⟨F - F⟩` via a surjective homomorphism onto `ℤ / 6kℤ` for some `k ≥ 1`. -/
theorem theorem_5_2 {d : ℕ} {F : Finset (Fin d → ℝ)}
    (hcard : F.card = 6) (hdim : affineDim (F : Set (Fin d → ℝ)) = 4)
    {f₆ : Fin d → ℝ} (hf₆ : f₆ ∈ F) :
    IsBalancedTriangles F ∨
    ∃ (k : ℕ) (φ : diffGroup (F : Set (Fin d → ℝ)) →+ ZMod (6 * k)),
      1 ≤ k ∧ Function.Surjective φ ∧
      TilesAddGroup (F.image (· - f₆)) (diffGroup (F : Set (Fin d → ℝ))) ∧
      ∃ B : Set (ZMod (6 * k)),
        ∀ γ ∈ diffGroup (F : Set (Fin d → ℝ)),
          ∃! p : (Fin d → ℝ) × (Fin d → ℝ),
            p.1 ∈ F.image (· - f₆) ∧
            (∃ hγ : p.2 ∈ diffGroup (F : Set (Fin d → ℝ)), φ ⟨p.2, hγ⟩ ∈ B) ∧
            p.1 + p.2 = γ := by
  sorry

/-- **Theorem 5.3 (Non-tiling of balanced triangles):** A balanced-triangles six-point set `F`
in `ℝ^d` (translated so `0 ∈ S = F - f₀`) does not tile `Γ = ⟨F - F⟩` by translations, even
with a nonperiodic complement. -/
theorem theorem_5_3 {d : ℕ} {F : Finset (Fin d → ℝ)}
    (hbal : IsBalancedTriangles F) {f₀ : Fin d → ℝ} (hf₀ : f₀ ∈ F) :
    ¬ TilesAddGroup (F.image (· - f₀)) (diffGroup (F : Set (Fin d → ℝ))) := by
  sorry

/-- **Theorem 1.4(c):** For reflected six-point `F ⊂ int(K)` of affine dimension `5` or affine
dimension `4` outside balanced triangles, `|F + Y| ≥ 6 m(Y)`. -/
theorem theorem_1_4_c {d : ℕ} (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {Y F : Finset (Fin d → ℝ)}
    (hY : (Y : Set (Fin d → ℝ)) ⊆ frontier K)
    (hF : (F : Set (Fin d → ℝ)) ⊆ interior K)
    (hcard : F.card = 6) (hrefl : SatisfiesReflection K F)
    (hdim : affineDim (F : Set (Fin d → ℝ)) = 5 ∨
      (affineDim (F : Set (Fin d → ℝ)) = 4 ∧ ¬ IsBalancedTriangles F)) :
    6 * minLights K (Y : Set (Fin d → ℝ)) ≤ (F + Y).card := by
  sorry

/-- **Theorem 1.4(c) (exact 4D tiling characterization):** A six-point set `F ⊂ ℝ^d` of affine
dimension `4` tiles `⟨F - F⟩` after translating `f₀ ∈ F` to `0` if and only if `F` is not in
the balanced-triangles class. -/
theorem theorem_1_4_c_tiling_iff {d : ℕ} {F : Finset (Fin d → ℝ)}
    (hcard : F.card = 6) (hdim : affineDim (F : Set (Fin d → ℝ)) = 4)
    {f₀ : Fin d → ℝ} (hf₀ : f₀ ∈ F) :
    TilesAddGroup (F.image (· - f₀)) (diffGroup (F : Set (Fin d → ℝ))) ↔
      ¬ IsBalancedTriangles F := by
  sorry

/-- **Theorem 1.4(d)(i) (minimal failure size reduction):** Any failure of `|F + Y| ≥ 6 m(Y)`
for a reflected six-point set `F` with distinct nonzero ordered differences already occurs on
a subfamily `Z ⊆ Y` of at most `41` labels requiring at most `21` lights.
Uses `HenningYeoLinear4Uniform` and `StehlikTauCritical`. -/
theorem theorem_1_4_d_i_reduction
    (hHY : HenningYeoLinear4Uniform) (hSt : StehlikTauCritical)
    {d : ℕ} (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {Y F : Finset (Fin d → ℝ)}
    (hY : (Y : Set (Fin d → ℝ)) ⊆ frontier K)
    (hF : (F : Set (Fin d → ℝ)) ⊆ interior K)
    (hcard : F.card = 6) (hrefl : SatisfiesReflection K F)
    (hdist : HasDistinctNonzeroDiffs F)
    (hfail : (F + Y).card < 6 * minLights K (Y : Set (Fin d → ℝ))) :
    ∃ Z : Finset (Fin d → ℝ), Z ⊆ Y ∧
      (F + Z).card < 6 * minLights K (Z : Set (Fin d → ℝ)) ∧
      Z.card ≤ 41 ∧ minLights K (Z : Set (Fin d → ℝ)) ≤ 21 := by
  sorry

/-- **Theorem 1.4(d)(i) (length-23 short-relation criterion):** For a reflected six-point set
`F ⊂ int(K)` with distinct nonzero ordered differences, if there is a bijection `c : F → ℤ/6ℤ`
preserving all balanced relations of length `≤ 23`, then `|F + Y| ≥ 6 m(Y)`.
Uses `HenningYeoLinear4Uniform` and `StehlikTauCritical`. -/
theorem theorem_1_4_d_i
    (hHY : HenningYeoLinear4Uniform) (hSt : StehlikTauCritical)
    {d : ℕ} (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {Y F : Finset (Fin d → ℝ)}
    (hY : (Y : Set (Fin d → ℝ)) ⊆ frontier K)
    (hF : (F : Set (Fin d → ℝ)) ⊆ interior K)
    (hcard : F.card = 6) (hrefl : SatisfiesReflection K F)
    (hdist : HasDistinctNonzeroDiffs F)
    (hshort : ∃ c : (Fin d → ℝ) → ZMod 6, PreservesShortBalancedRelations F 23 c) :
    6 * minLights K (Y : Set (Fin d → ℝ)) ≤ (F + Y).card := by
  sorry

/-- **Theorem 6.2(a) (Six cross-pairing tests):** For reflected balanced-triangles `F ⊂ int(K)`
of affine dimension `4` and `Y₀ ⊂ ∂K` in a single `⟨F - F⟩`-coset, if the cross-pairing graph
for `(a₁,a₂,a₃; b₁,b₂,b₃)` has no odd cycle (in particular, if the quotient image of `Y₀`
modulo `L = ⟨a₁ - b₁, a₂ - b₂, a₃ - b₃⟩` contains no translate of `{-c₁, -c₂, -c₃}`), then
`|F + Z| ≥ 6 m(Z)` holds hereditarily for every `Z ⊆ Y₀`. -/
theorem theorem_6_2_a {d : ℕ} (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {Y₀ F : Finset (Fin d → ℝ)}
    {a₁ a₂ a₃ b₁ b₂ b₃ : Fin d → ℝ}
    (hY₀ : (Y₀ : Set (Fin d → ℝ)) ⊆ frontier K)
    (hF : (F : Set (Fin d → ℝ)) ⊆ interior K)
    (hcard : F.card = 6) (hdim : affineDim (F : Set (Fin d → ℝ)) = 4)
    (hFeq : F = {a₁, a₂, a₃, b₁, b₂, b₃}) (hbal : a₁ + a₂ + a₃ = b₁ + b₂ + b₃)
    (hrefl : SatisfiesReflection K F)
    (hcoset : ∃ y₀ : Fin d → ℝ, ∀ y ∈ Y₀, y - y₀ ∈ diffGroup (F : Set (Fin d → ℝ))) :
    (PassesCrossPairingTest a₁ a₂ a₃ b₁ b₂ b₃ F Y₀ →
      ∀ Z : Finset (Fin d → ℝ), Z ⊆ Y₀ →
        6 * minLights K (Z : Set (Fin d → ℝ)) ≤ (F + Z).card) ∧
    (let L := AddSubgroup.closure ({a₁ - b₁, a₂ - b₂, a₃ - b₃} : Set (Fin d → ℝ))
     (¬ ∃ q : Fin d → ℝ,
        (∃ y ∈ Y₀, y - (q - a₁) ∈ L) ∧
        (∃ y ∈ Y₀, y - (q - a₂) ∈ L) ∧
        (∃ y ∈ Y₀, y - (q - a₃) ∈ L)) →
      PassesCrossPairingTest a₁ a₂ a₃ b₁ b₂ b₃ F Y₀) := by
  sorry

/-- **Theorem 6.2(b) (Nine single-cross pairing tests):** For reflected balanced-triangles
`F ⊂ int(K)` of affine dimension `4` and `Y₀ ⊂ ∂K` in a single `⟨F - F⟩`-coset, if the
single-cross test for `{a₁, a₂}, {b₁, b₂}, {a₃, b₃}` succeeds on `Y₀`, then
`|F + Z| ≥ 6 m(Z)` holds hereditarily for every `Z ⊆ Y₀`. -/
theorem theorem_6_2_b {d : ℕ} (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {Y₀ F : Finset (Fin d → ℝ)}
    {a₁ a₂ a₃ b₁ b₂ b₃ : Fin d → ℝ}
    (hY₀ : (Y₀ : Set (Fin d → ℝ)) ⊆ frontier K)
    (hF : (F : Set (Fin d → ℝ)) ⊆ interior K)
    (hcard : F.card = 6) (hdim : affineDim (F : Set (Fin d → ℝ)) = 4)
    (hFeq : F = {a₁, a₂, a₃, b₁, b₂, b₃}) (hbal : a₁ + a₂ + a₃ = b₁ + b₂ + b₃)
    (hrefl : SatisfiesReflection K F)
    (htest : PassesSingleCrossTest a₁ a₂ a₃ b₁ b₂ b₃ F Y₀) :
    ∀ Z : Finset (Fin d → ℝ), Z ⊆ Y₀ →
      6 * minLights K (Z : Set (Fin d → ℝ)) ≤ (F + Z).card := by
  sorry

/-- **Theorem 1.4(d)(ii):** If `F ⊂ int(K)` is a reflected balanced-triangles set of affine
dimension `4` and on every connected component `C` of `overlapGraph F Y` at least one of the
fifteen paired-coloring tests succeeds, then `|F + Y| ≥ 6 m(Y)`. -/
theorem theorem_1_4_d_ii {d : ℕ} (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {Y F : Finset (Fin d → ℝ)}
    (hY : (Y : Set (Fin d → ℝ)) ⊆ frontier K)
    (hF : (F : Set (Fin d → ℝ)) ⊆ interior K)
    (hbal : IsBalancedTriangles F) (hdim : affineDim (F : Set (Fin d → ℝ)) = 4)
    (hrefl : SatisfiesReflection K F)
    (hcomp : ∀ c : (overlapGraph F Y).ConnectedComponent,
      PassesOneOfFifteenTests F (Y.filter (fun y => ∃ hy : y ∈ Y, (overlapGraph F Y).connectedComponentMk ⟨y, hy⟩ = c))) :
    6 * minLights K (Y : Set (Fin d → ℝ)) ≤ (F + Y).card := by
  sorry

/-- **Proposition 7.1:** For any convex body `K ⊂ ℝ^d` (`d ≥ 1`), finite `Y ⊂ ∂K`, and reflected
six-point `F ⊂ int(K)`, `|F + Y| ≤ 48 → m(Y) ≤ 8`.
Uses `HenningYeoLinear4Uniform` and `StehlikTauCritical`. -/
theorem proposition_7_1
    (hHY : HenningYeoLinear4Uniform) (hSt : StehlikTauCritical)
    {d : ℕ} (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {Y F : Finset (Fin d → ℝ)}
    (hY : (Y : Set (Fin d → ℝ)) ⊆ frontier K)
    (hF : (F : Set (Fin d → ℝ)) ⊆ interior K)
    (hcard : F.card = 6) (hrefl : SatisfiesReflection K F)
    (h48 : (F + Y).card ≤ 48) :
    minLights K (Y : Set (Fin d → ℝ)) ≤ 8 := by
  sorry

/-- **Proposition 7.2:** For any convex body `K ⊂ ℝ^d` (`d ≥ 1`), nonempty finite `Y ⊂ ∂K`, and
reflected six-point `F ⊂ int(K)` with linear overlaps (`|(F + y) ∩ (F + z)| ≤ 1` for distinct
`y, z ∈ Y`), `3 |F + Y| > 17 m(Y)`. Uses `StehlikTauCritical`. -/
theorem proposition_7_2 (hSt : StehlikTauCritical)
    {d : ℕ} (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {Y F : Finset (Fin d → ℝ)}
    (hYne : Y.Nonempty) (hY : (Y : Set (Fin d → ℝ)) ⊆ frontier K)
    (hF : (F : Set (Fin d → ℝ)) ⊆ interior K)
    (hcard : F.card = 6) (hrefl : SatisfiesReflection K F)
    (hlin : ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z →
      ((F.image (· + y)) ∩ (F.image (· + z))).card ≤ 1) :
    17 * minLights K (Y : Set (Fin d → ℝ)) < 3 * (F + Y).card := by
  sorry

/-- **Theorem 1.5(a):** If `Y ⊂ ∂K` is nonempty finite in a coset of a rank-`r` discrete lattice
`Λ ⊂ ℝ^d` (`r ≤ d`), `M = max_t |(t + Λ) ∩ int(K)| ≤ 6`, and at least one maximal section of
size `M` satisfies the reflection hypothesis in `K`, then `m(Y) ≤ 2^r ≤ 2^d`.
Uses `HenningYeoLinear4Uniform` and `StehlikTauCritical`. -/
theorem theorem_1_5_a
    (hHY : HenningYeoLinear4Uniform) (hSt : StehlikTauCritical)
    {d r : ℕ} (hd : 1 ≤ d) (hr : r ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {Y : Finset (Fin d → ℝ)} (hYne : Y.Nonempty)
    (hY : (Y : Set (Fin d → ℝ)) ⊆ frontier K)
    {Λ : AddSubgroup (Fin d → ℝ)} (hΛ : IsRankRLattice r Λ)
    (hcoset : ∃ y₀ : Fin d → ℝ, ∀ y ∈ Y, y - y₀ ∈ Λ)
    (hM : maxOpenSectionSize (interior K) Λ ≤ 6)
    (hmax_refl : ∃ t : Fin d → ℝ, ∃ F : Finset (Fin d → ℝ),
      (F : Set (Fin d → ℝ)) = openSection (interior K) Λ t ∧
      F.card = maxOpenSectionSize (interior K) Λ ∧
      SatisfiesReflection K F) :
    minLights K (Y : Set (Fin d → ℝ)) ≤ 2 ^ r ∧ 2 ^ r ≤ 2 ^ d := by
  sorry

/-- **Theorem 1.5(b) (centrally symmetric `M ≤ 5`):** For centrally symmetric `K` with `M ≤ 5`,
`V_μ(Y) ≥ m(Y)` holds for every Borel probability `μ` on `int(K)`, and `m(Y) = 2^d` if and only
if `K` is a parallelotope with `vert(K) ⊆ Y`.
Uses `SchneiderBrunnMinkowskiEq` and `HenningYeoLinear4Uniform`. -/
theorem theorem_1_5_b_cs
    (hBM : SchneiderBrunnMinkowskiEq) (hHY : HenningYeoLinear4Uniform)
    {d r : ℕ} (hd : 1 ≤ d) (hr : r ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K) (hcs : IsCentrallySymmetric K)
    {Y : Finset (Fin d → ℝ)} (hYne : Y.Nonempty)
    (hY : (Y : Set (Fin d → ℝ)) ⊆ frontier K)
    {Λ : AddSubgroup (Fin d → ℝ)} (hΛ : IsRankRLattice r Λ)
    (hcoset : ∃ y₀ : Fin d → ℝ, ∀ y ∈ Y, y - y₀ ∈ Λ)
    (hM : maxOpenSectionSize (interior K) Λ ≤ 5) :
    (∀ (μ : Measure (Fin d → ℝ)), IsProbabilityMeasure μ → μ (interior K) = 1 →
      (minLights K (Y : Set (Fin d → ℝ)) : ℝ) ≤
        translateEnvelope μ (Y : Set (Fin d → ℝ))) ∧
    (minLights K (Y : Set (Fin d → ℝ)) = 2 ^ d ↔
      IsParallelotope K ∧ K.extremePoints ℝ ⊆ (Y : Set (Fin d → ℝ))) := by
  sorry

/-- **Theorem 1.5(b) (without central symmetry):** `V_μ(Y) ≥ m(Y)` holds for every Borel
probability `μ` on `int(K)` whenever `M ≤ 3`, or whenever `M ≤ 6` and every open section
`(t + Λ) ∩ int(K)` has affine dimension at most `2`. -/
theorem theorem_1_5_b_nonsym
    {d r : ℕ} (hd : 1 ≤ d) (hr : r ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {Y : Finset (Fin d → ℝ)} (hYne : Y.Nonempty)
    (hY : (Y : Set (Fin d → ℝ)) ⊆ frontier K)
    {Λ : AddSubgroup (Fin d → ℝ)} (hΛ : IsRankRLattice r Λ)
    (hcoset : ∃ y₀ : Fin d → ℝ, ∀ y ∈ Y, y - y₀ ∈ Λ)
    (hM : maxOpenSectionSize (interior K) Λ ≤ 3 ∨
      (maxOpenSectionSize (interior K) Λ ≤ 6 ∧
        ∀ t : Fin d → ℝ, affineDim (openSection (interior K) Λ t) ≤ 2)) :
    ∀ (μ : Measure (Fin d → ℝ)), IsProbabilityMeasure μ → μ (interior K) = 1 →
      (minLights K (Y : Set (Fin d → ℝ)) : ℝ) ≤
        translateEnvelope μ (Y : Set (Fin d → ℝ)) := by
  sorry

/-- **Theorem 1.5(c) (obstructions at `M = 6`):** Suppose `K` is centrally symmetric, `M = 6`,
`m(Y) = 2^d` (forcing `r = d`), and `Z ⊆ Y` is critical with `m(Z) = 2^d`.
Uses `SchneiderBrunnMinkowskiEq`, `HenningYeoLinear4Uniform`, and `StehlikTauCritical`. -/
theorem theorem_1_5_c
    (hBM : SchneiderBrunnMinkowskiEq)
    (hHY : HenningYeoLinear4Uniform) (hSt : StehlikTauCritical)
    {d r : ℕ} (hd : 1 ≤ d) (hr : r ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K) (hcs : IsCentrallySymmetric K)
    {Y Z : Finset (Fin d → ℝ)} (hYne : Y.Nonempty)
    (hY : (Y : Set (Fin d → ℝ)) ⊆ frontier K)
    {Λ : AddSubgroup (Fin d → ℝ)} (hΛ : IsRankRLattice r Λ)
    (hcoset : ∃ y₀ : Fin d → ℝ, ∀ y ∈ Y, y - y₀ ∈ Λ)
    (hM : maxOpenSectionSize (interior K) Λ = 6)
    (hmY : minLights K (Y : Set (Fin d → ℝ)) = 2 ^ d)
    (hZY : Z ⊆ Y) (hmZ : minLights K (Z : Set (Fin d → ℝ)) = 2 ^ d)
    (hcrit : IsCriticalSet K Z) :
    let IsMaxSection (F : Finset (Fin d → ℝ)) : Prop :=
      F.card = 6 ∧ ∃ t : Fin d → ℝ, (F : Set (Fin d → ℝ)) = openSection (interior K) Λ t
    let IsGoodMax (G : Finset (Fin d → ℝ)) : Prop :=
      IsMaxSection G ∧ ∀ B : Finset (Fin d → ℝ), B ⊆ Z →
        6 * minLights K (B : Set (Fin d → ℝ)) ≤ (G + B).card
    let IsCompatComp (C : Finset (Fin d → ℝ)) : Prop :=
      ∃ c : (compatGraph K Z).ConnectedComponent,
        C = Z.filter (fun z => ∃ hz : z ∈ Z, (compatGraph K Z).connectedComponentMk ⟨z, hz⟩ = c)
    let IsNontrivialComp (C : Finset (Fin d → ℝ)) : Prop :=
      IsCompatComp C ∧ 2 ≤ minLights K (C : Set (Fin d → ℝ))
    r = d ∧
    (∀ F C : Finset (Fin d → ℝ), IsMaxSection F → IsNontrivialComp C →
      ¬ (diffGroup (F : Set (Fin d → ℝ)) ≤ diffGroup (C : Set (Fin d → ℝ))) →
      6 * minLights K (C : Set (Fin d → ℝ)) < (F + C).card) ∧
    (∀ F : Finset (Fin d → ℝ), IsMaxSection F →
      (F + Z).card < 6 * minLights K (Z : Set (Fin d → ℝ)) →
      ∃ C : Finset (Fin d → ℝ), IsNontrivialComp C ∧
        (F + C).card < 6 * minLights K (C : Set (Fin d → ℝ)) ∧
        diffGroup (F : Set (Fin d → ℝ)) ≤ diffGroup (C : Set (Fin d → ℝ))) ∧
    (∀ G C : Finset (Fin d → ℝ), IsGoodMax G → IsNontrivialComp C →
      diffGroup (C : Set (Fin d → ℝ)) = diffGroup (G : Set (Fin d → ℝ))) ∧
    (∀ G C : Finset (Fin d → ℝ), IsGoodMax G → IsNontrivialComp C →
      ∀ F : Finset (Fin d → ℝ), IsMaxSection F →
        diffGroup (F : Set (Fin d → ℝ)) ≤ diffGroup (G : Set (Fin d → ℝ)) ∧
        (IsGoodMax F → diffGroup (F : Set (Fin d → ℝ)) = diffGroup (G : Set (Fin d → ℝ)))) ∧
    (¬ (IsParallelotope K ∧ K.extremePoints ℝ ⊆ (Y : Set (Fin d → ℝ))) →
      ∃ F : Finset (Fin d → ℝ), IsMaxSection F ∧
        (F + Z).card < 6 * minLights K (Z : Set (Fin d → ℝ)) ∧
        (affineDim (F : Set (Fin d → ℝ)) = 3 ∨
          (affineDim (F : Set (Fin d → ℝ)) = 4 ∧ IsBalancedTriangles F)) ∧
        ∃ C : Finset (Fin d → ℝ), IsNontrivialComp C ∧
          (∃ k : ℕ, 3 ≤ k ∧ IsRankRLattice k (diffGroup (C : Set (Fin d → ℝ)))) ∧
          ∃ t : Fin d → ℝ,
            (openSection (interior K) (diffGroup (C : Set (Fin d → ℝ))) t).ncard = 6) := by
  sorry

end LatticeVolumesIllumination.Paper
