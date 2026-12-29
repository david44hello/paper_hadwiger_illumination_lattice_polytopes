-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LatticeVolumesIllumination.Sec2.Zonotope
public import LatticeVolumesIllumination.Sec3.VolumesAC
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Int.GCD
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-!
# Section 3.2: Two Transverse Facets (Lemma 3.1) and Theorem 1.1(b)

Proves `theorem_1_1_b_proof`: sharp lower bound `V(P) ≥ 3/2` for nonparallelotope lattice
`n`-polytopes without triangular `2`-faces, and uniqueness of `T × [0, 1]^{n-2}` at `V(P) = 3/2`.
-/

open MeasureTheory Set Finset
open scoped Pointwise Classical

@[expose] public section

namespace LatticeVolumesIllumination.Sec3

private abbrev SpaceB (n : ℕ) := Fin n → ℝ

private lemma affine_eval_b {n : ℕ}
    (e : SpaceB n ≃ᵃ[ℝ] SpaceB n) (x : SpaceB n) :
    e x = e.linear x + e 0 := by
  simpa only [vadd_eq_add, add_zero] using e.map_vadd (0 : SpaceB n) x

private lemma linear_det_ne_zero_b {n : ℕ}
    (L : SpaceB n ≃ₗ[ℝ] SpaceB n) :
    LinearMap.det L.toLinearMap ≠ 0 := by
  have hcomp :
      L.symm.toLinearMap.comp L.toLinearMap =
        (LinearMap.id : SpaceB n →ₗ[ℝ] SpaceB n) := by
    ext x
    simp
  have hmul :
      LinearMap.det L.symm.toLinearMap * LinearMap.det L.toLinearMap = 1 := by
    rw [← LinearMap.det_comp, hcomp, LinearMap.det_id]
  intro h
  rw [h, mul_zero] at hmul
  exact zero_ne_one hmul

private lemma det_columns_b {n : ℕ}
    (L : SpaceB n ≃ₗ[ℝ] SpaceB n) :
    Matrix.det (Matrix.of (fun i j =>
      L (Pi.basisFun ℝ (Fin n) j) i)) =
      LinearMap.det L.toLinearMap := by
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin n))]
  congr 1
  ext i j
  simp [LinearMap.toMatrix_apply]

private lemma integral_det_b {n : ℕ}
    (L : SpaceB n ≃ₗ[ℝ] SpaceB n)
    (hL : ∀ j, L (Pi.basisFun ℝ (Fin n) j) ∈ integerLattice n) :
    ∃ z : ℤ, LinearMap.det L.toLinearMap = (z : ℝ) := by
  have h : ∀ i j : Fin n, ∃ z : ℤ,
      L (Pi.basisFun ℝ (Fin n) j) i = (z : ℝ) :=
    fun i j => hL j i
  choose a ha using h
  refine ⟨Matrix.det (Matrix.of a), ?_⟩
  rw [← det_columns_b]
  change _ = (Int.castRingHom ℝ) (Matrix.det (Matrix.of a))
  rw [RingHom.map_det]
  congr 1
  ext i j
  exact ha i j

private lemma integral_det_lower_b {n : ℕ}
    (L : SpaceB n ≃ₗ[ℝ] SpaceB n)
    (hL : ∀ j, L (Pi.basisFun ℝ (Fin n) j) ∈ integerLattice n) :
    1 ≤ |LinearMap.det L.toLinearMap| := by
  obtain ⟨z, hz⟩ := integral_det_b L hL
  have hnz : z ≠ 0 := by
    intro h
    apply linear_det_ne_zero_b L
    rw [hz, h, Int.cast_zero]
  have hpos : 0 < |z| := abs_pos.mpr hnz
  have hz1 : (1 : ℤ) ≤ |z| := by omega
  rw [hz]
  exact_mod_cast hz1

private lemma integer_span_b (n : ℕ) :
    (integerLattice n : Set (SpaceB n)) =
      (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n))) :
        Set (SpaceB n)) := by
  ext x
  constructor
  · intro hx
    change ∀ i, ∃ k : ℤ, x i = (k : ℝ) at hx
    choose k hk using hx
    have he : x = ∑ i, k i • Pi.basisFun ℝ (Fin n) i := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simpa [Pi.basisFun_apply] using hk j
      · intro i _ hij
        simp [Pi.basisFun_apply, Pi.single_apply, hij, Ne.symm hij]
      · simp
    change x ∈ Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n)))
    rw [he]
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  · intro hx
    change x ∈ (integerLattice n).toIntSubmodule
    refine (Submodule.span_le.mpr ?_) hx
    rintro _ ⟨i, rfl⟩
    change ∀ j, ∃ k : ℤ, Pi.basisFun ℝ (Fin n) i j = (k : ℝ)
    intro j
    by_cases h : j = i
    · exact ⟨1, by simp [h, Pi.basisFun_apply]⟩
    · exact ⟨0, by simp [Pi.basisFun_apply, Pi.single_apply, h, Ne.symm h]⟩

private lemma lattice_coordinates_b {n : ℕ}
    {Λ : AddSubgroup (SpaceB n)} (hΛ : IsFullLattice Λ) :
    ∃ L : SpaceB n ≃ₗ[ℝ] SpaceB n,
      L '' (Λ : Set (SpaceB n)) =
        (integerLattice n : Set (SpaceB n)) := by
  obtain ⟨v, hv, hs⟩ := hΛ
  obtain ⟨b, hbv⟩ : ∃ b : Module.Basis (Fin n) ℝ (SpaceB n), ⇑b = v := by
    exact ⟨_, coe_basisOfLinearIndependentOfCardEqFinrank' v hv (by simp [SpaceB])⟩
  let L := b.equiv (Pi.basisFun ℝ (Fin n)) (Equiv.refl _)
  refine ⟨L, ?_⟩
  have hb : ∀ i, L (v i) = Pi.basisFun ℝ (Fin n) i := by
    intro i
    rw [← hbv]
    simp only [L, Module.Basis.equiv_apply, Equiv.refl_apply]
  let g := L.toLinearMap.restrictScalars ℤ
  rw [hs, integer_span_b]
  change (Submodule.map g (Submodule.span ℤ (Set.range v)) :
    Set (SpaceB n)) = _
  rw [Submodule.map_span, ← Set.range_comp]
  have hg : g ∘ v = Pi.basisFun ℝ (Fin n) := funext hb
  rw [hg]

private lemma covolume_coordinates_b {n : ℕ}
    {Λ : AddSubgroup (SpaceB n)}
    (L : SpaceB n ≃ₗ[ℝ] SpaceB n)
    (hL : L '' (Λ : Set (SpaceB n)) =
      (integerLattice n : Set (SpaceB n))) :
    latticeCovolume Λ = |LinearMap.det L.symm.toLinearMap| := by
  let b := (Pi.basisFun ℝ (Fin n)).map L.symm
  have hs : (Λ : Set (SpaceB n)) =
      (Submodule.span ℤ (Set.range b) : Set (SpaceB n)) := by
    have he : (Λ : Set (SpaceB n)) =
        L.symm '' (integerLattice n : Set (SpaceB n)) := by
      rw [← hL, Set.image_image]
      simp
    let g := L.symm.toLinearMap.restrictScalars ℤ
    rw [he, integer_span_b]
    change (Submodule.map g
      (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n)))) :
      Set (SpaceB n)) = _
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  let S := {r : ℝ | ∃ c : Module.Basis (Fin n) ℝ (SpaceB n),
    (Λ : Set (SpaceB n)) =
      (Submodule.span ℤ (Set.range c) : Set (SpaceB n)) ∧
    r = |Matrix.det (Matrix.of (fun i j => c j i))|}
  have hmem : |LinearMap.det L.symm.toLinearMap| ∈ S := by
    refine ⟨b, hs, ?_⟩
    exact congrArg abs (det_columns_b L.symm).symm
  have hmin : ∀ r ∈ S, |LinearMap.det L.symm.toLinearMap| ≤ r := by
    rintro r ⟨c, hc, rfl⟩
    let G := (Pi.basisFun ℝ (Fin n)).equiv c (Equiv.refl _)
    have hG : ∀ j, G (Pi.basisFun ℝ (Fin n) j) = c j := by
      intro j
      simp only [G, Module.Basis.equiv_apply, Equiv.refl_apply]
    have hInt : ∀ j,
        (G.trans L) (Pi.basisFun ℝ (Fin n) j) ∈ integerLattice n := by
      intro j
      change L (G (Pi.basisFun ℝ (Fin n) j)) ∈
        (integerLattice n : Set (SpaceB n))
      rw [hG, ← hL]
      refine ⟨c j, ?_, rfl⟩
      rw [hc]
      exact Submodule.subset_span (Set.mem_range_self j)
    have hdet := integral_det_lower_b (G.trans L) hInt
    have hcomp :
        L.symm.toLinearMap.comp (G.trans L).toLinearMap = G.toLinearMap := by
      ext x
      simp
    have hcols :
        Matrix.det (Matrix.of (fun i j => c j i)) =
          LinearMap.det G.toLinearMap := by
      simpa only [hG] using det_columns_b G
    rw [hcols]
    calc
      |LinearMap.det L.symm.toLinearMap| =
          |LinearMap.det L.symm.toLinearMap| * 1 := by ring
      _ ≤ |LinearMap.det L.symm.toLinearMap| *
          |LinearMap.det (G.trans L).toLinearMap| :=
        mul_le_mul_of_nonneg_left hdet (abs_nonneg _)
      _ = |LinearMap.det G.toLinearMap| := by
        rw [← abs_mul, ← LinearMap.det_comp, hcomp]
  change sInf S = _
  exact le_antisymm
    (csInf_le ⟨_, hmin⟩ hmem)
    (le_csInf ⟨_, hmem⟩ hmin)

private lemma translate_volume_b {n : ℕ} (a : SpaceB n) (S : Set (SpaceB n)) :
    volume ((fun y => a + y) ⁻¹' S) = volume S := by
  have he : MeasurableEmbedding (fun y : SpaceB n => a + y) :=
    (Homeomorph.addLeft a).toMeasurableEquiv.measurableEmbedding
  have hm : (volume : Measure (SpaceB n)).map (fun y => a + y) = volume := by
    obtain ⟨h⟩ := (inferInstance :
      Measure.IsAddLeftInvariant (volume : Measure (SpaceB n)))
    exact h a
  calc
    volume ((fun y => a + y) ⁻¹' S) =
        ((volume : Measure (SpaceB n)).map (fun y => a + y)) S :=
      (he.map_apply _ _).symm
    _ = volume S := by rw [hm]

private lemma involution_volume_b {n : ℕ}
    (f : SpaceB n →ₗ[ℝ] SpaceB n) (hf : ∀ x, f (f x) = x)
    (S : Set (SpaceB n)) :
    volume (f '' S) = volume S := by
  have he : f.comp f = (LinearMap.id : SpaceB n →ₗ[ℝ] SpaceB n) :=
    LinearMap.ext hf
  have hd : |LinearMap.det f| * |LinearMap.det f| = 1 := by
    rw [← abs_mul, ← LinearMap.det_comp, he, LinearMap.det_id, abs_one]
  have hd' : |LinearMap.det f| = 1 := by
    nlinarith [abs_nonneg (LinearMap.det f)]
  rw [Measure.addHaar_image_linearMap, hd', ENNReal.ofReal_one, one_mul]

private lemma affine_volume_b {n : ℕ}
    (e : SpaceB n ≃ᵃ[ℝ] SpaceB n) (P : Set (SpaceB n)) :
    volume.real (e '' P) =
      |LinearMap.det e.linear.toLinearMap| * volume.real P := by
  have he : e '' P =
      (fun y => -e 0 + y) ⁻¹' (e.linear.toLinearMap '' P) := by
    ext y
    change (∃ x ∈ P, e x = y) ↔ ∃ x ∈ P, e.linear x = -e 0 + y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, by rw [affine_eval_b e x]; abel⟩
    · rintro ⟨x, hx, hxy⟩
      exact ⟨x, hx, by rw [affine_eval_b e x, hxy]; abel⟩
  simp only [Measure.real]
  rw [he, translate_volume_b, Measure.addHaar_image_linearMap,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]

private lemma normalized_image_b {n : ℕ}
    {Λ : AddSubgroup (SpaceB n)} (P : Set (SpaceB n))
    (e : SpaceB n ≃ᵃ[ℝ] SpaceB n)
    (he : e.linear '' (Λ : Set (SpaceB n)) =
      (integerLattice n : Set (SpaceB n))) :
    normalizedLatticeVolume Λ P = volume.real (e '' P) := by
  have hne : |LinearMap.det e.linear.symm.toLinearMap| ≠ 0 :=
    abs_ne_zero.mpr (linear_det_ne_zero_b _)
  have hP : e.symm '' (e '' P) = P := by
    rw [Set.image_image]
    simp
  rw [normalizedLatticeVolume, covolume_coordinates_b e.linear he,
    div_eq_iff hne]
  calc
    volume.real P = volume.real (e.symm '' (e '' P)) :=
      congrArg (fun s : Set (SpaceB n) => volume.real s) hP.symm
    _ = _ := by
      rw [affine_volume_b]
      exact mul_comm _ _

private lemma unit_cube_volume_b (n : ℕ) :
    volume.real (unitCube n) = 1 := by
  have hc : unitCube n = Set.Icc (0 : SpaceB n) 1 := by
    ext x
    constructor
    · intro h
      exact ⟨fun i => (h i).1, fun i => (h i).2⟩
    · intro h i
      exact ⟨h.1 i, h.2 i⟩
  simp [hc, Measure.real, Real.volume_Icc_pi]

private lemma corner_extreme_b {n : ℕ}
    (e : SpaceB n ≃ᵃ[ℝ] SpaceB n) {w : SpaceB n}
    (hw : ∀ i, w i = 0 ∨ w i = 1) :
    e w ∈ (e '' unitCube n).extremePoints ℝ := by
  have hw' : w ∈ unitCube n := by
    intro i
    rcases hw i with h | h <;> simp [h]
  have hmix : ∀ u ∈ unitCube n, ∀ v ∈ unitCube n,
      ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      a • e u + b • e v = e w → e u = e w ∧ e v = e w := by
    intro u hu v hv a b ha hb hab he
    have hlin : a • u + b • v = w := by
      apply e.injective
      rw [← he, affine_eval_b e (a • u + b • v), map_add,
        map_smul, map_smul, affine_eval_b e u, affine_eval_b e v,
        smul_add, smul_add,
        add_add_add_comm (a • e.linear u) (a • e 0),
        ← add_smul, hab, one_smul]
    have hcoord : ∀ i, u i = w i ∧ v i = w i := by
      intro i
      have h := congrFun hlin i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
      obtain ⟨hu0, hu1⟩ := hu i
      obtain ⟨hv0, hv1⟩ := hv i
      rcases hw i with hi | hi
      · rw [hi] at h ⊢
        constructor
        · by_contra hne
          have hp := mul_pos ha (lt_of_le_of_ne hu0 (Ne.symm hne))
          linarith [mul_nonneg hb.le hv0]
        · by_contra hne
          have hp := mul_pos hb (lt_of_le_of_ne hv0 (Ne.symm hne))
          linarith [mul_nonneg ha.le hu0]
      · rw [hi] at h ⊢
        constructor
        · by_contra hne
          have hp := mul_pos ha (sub_pos.mpr (lt_of_le_of_ne hu1 hne))
          nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hv1)]
        · by_contra hne
          have hp := mul_pos hb (sub_pos.mpr (lt_of_le_of_ne hv1 hne))
          nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hu1)]
    exact ⟨congrArg e (funext fun i => (hcoord i).1),
      congrArg e (funext fun i => (hcoord i).2)⟩
  refine ⟨⟨w, hw', rfl⟩, ?_⟩
  first
    | rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ ⟨a, b, ha, hb, hab, he⟩
    | rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ ⟨a, b, ha, hb, hab, he⟩
  have he' : a • e u + b • e v = e w := by
    first | exact he | exact he.symm
  have h := hmix u hu v hv a b ha hb hab he'
  first | exact h | exact h.1 | exact h.1.symm

private lemma parallelotope_integral_b {n : ℕ}
    {Λ : AddSubgroup (SpaceB n)} {P : Set (SpaceB n)}
    (hP : IsLatticePolytope Λ P) (hp : IsParallelotope P) :
    ∃ k : ℤ, normalizedLatticeVolume Λ P = (k : ℝ) := by
  obtain ⟨L, hL⟩ := lattice_coordinates_b hP.2.1
  obtain ⟨e, rfl⟩ := hp
  obtain ⟨v₀, _, hv₀⟩ := hP.2.2
  let G := e.linear.trans L
  have hzero : e 0 ∈ (e '' unitCube n).extremePoints ℝ :=
    corner_extreme_b e (fun _ => Or.inl rfl)
  have hG : ∀ j, G (Pi.basisFun ℝ (Fin n) j) ∈ integerLattice n := by
    intro j
    let u := Pi.basisFun ℝ (Fin n) j
    have hu : e u ∈ (e '' unitCube n).extremePoints ℝ := by
      apply corner_extreme_b
      intro i
      by_cases hi : i = j
      · right
        simp [u, Pi.basisFun_apply, hi]
      · left
        simp [u, Pi.basisFun_apply, Pi.single_apply, hi, Ne.symm hi]
    have hsub : e.linear u ∈ Λ := by
      have h := Λ.sub_mem (hv₀ _ hu) (hv₀ _ hzero)
      have he : e u - v₀ - (e 0 - v₀) = e.linear u := by
        rw [affine_eval_b e u]
        abel
      rwa [he] at h
    change L (e.linear u) ∈ (integerLattice n : Set (SpaceB n))
    rw [← hL]
    exact ⟨_, hsub, rfl⟩
  obtain ⟨z, hz⟩ := integral_det_b G hG
  refine ⟨|z|, ?_⟩
  rw [normalized_image_b _ L.toAffineEquiv hL, Set.image_image]
  change volume.real ((e.trans L.toAffineEquiv) '' unitCube n) = _
  rw [affine_volume_b, unit_cube_volume_b, mul_one]
  change |LinearMap.det G.toLinearMap| = _
  rw [hz, Int.cast_abs]

private lemma parallelotope_ne_b {n : ℕ}
    {Λ : AddSubgroup (SpaceB n)} {P : Set (SpaceB n)}
    (hP : IsLatticePolytope Λ P) (hp : IsParallelotope P) :
    normalizedLatticeVolume Λ P ≠ (3 : ℝ) / 2 := by
  obtain ⟨k, hk⟩ := parallelotope_integral_b hP hp
  intro he
  have h : (k : ℝ) * 2 = 3 := by linarith
  have h' : k * 2 = 3 := by exact_mod_cast h
  omega

private lemma trapezoid_coordinates_b (x y : ℝ) :
    ![x, y] ∈ trapezoid2D ↔
      0 ≤ x ∧ 0 ≤ y ∧ y ≤ 1 ∧ x + y ≤ 2 := by
  let C : Set (SpaceB 2) :=
    {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 ∧ p 0 + p 1 ≤ 2}
  have hc : Convex ℝ C := by
    rintro p ⟨hp0, hp1, hp2, hp3⟩ q ⟨hq0, hq1, hq2, hq3⟩
      a b ha hb hab
    simp only [C, Set.mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨add_nonneg (mul_nonneg ha hp0) (mul_nonneg hb hq0),
      add_nonneg (mul_nonneg ha hp1) (mul_nonneg hb hq1), ?_, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left hp2 ha,
        mul_le_mul_of_nonneg_left hq2 hb]
    · nlinarith [mul_le_mul_of_nonneg_left hp3 ha,
        mul_le_mul_of_nonneg_left hq3 hb]
  have hsub : trapezoid2D ⊆ C := by
    apply convexHull_min _ hc
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num [C]
  constructor
  · intro h
    simpa [C] using hsub h
  · rintro ⟨hx, hy, hy1, hxy⟩
    have h00 : ![(0 : ℝ), 0] ∈ trapezoid2D := by
      apply subset_convexHull ℝ
      simp
    have h20 : ![(2 : ℝ), 0] ∈ trapezoid2D := by
      apply subset_convexHull ℝ
      simp
    have h11 : ![(1 : ℝ), 1] ∈ trapezoid2D := by
      apply subset_convexHull ℝ
      simp
    have h01 : ![(0 : ℝ), 1] ∈ trapezoid2D := by
      apply subset_convexHull ℝ
      simp
    have ht : Convex ℝ trapezoid2D := convex_convexHull ℝ _
    have hl : ![(0 : ℝ), y] ∈ trapezoid2D := by
      rw [show ![(0 : ℝ), y] =
        (1 - y) • ![(0 : ℝ), 0] + y • ![(0 : ℝ), 1] by
          funext i
          fin_cases i <;> simp]
      exact ht h00 h01 (sub_nonneg.mpr hy1) hy (by ring)
    have hr : ![2 - y, y] ∈ trapezoid2D := by
      rw [show ![2 - y, y] =
        (1 - y) • ![(2 : ℝ), 0] + y • ![(1 : ℝ), 1] by
          funext i
          fin_cases i <;> simp <;> ring]
      exact ht h20 h11 (sub_nonneg.mpr hy1) hy (by ring)
    have hd : 0 < 2 - y := by linarith
    have ht0 : 0 ≤ x / (2 - y) := div_nonneg hx hd.le
    have ht1 : x / (2 - y) ≤ 1 := (div_le_one hd).mpr (by linarith)
    rw [show ![x, y] =
      (1 - x / (2 - y)) • ![(0 : ℝ), y] +
        (x / (2 - y)) • ![2 - y, y] by
          funext i
          fin_cases i <;> simp <;> field_simp <;> ring]
    exact ht hl hr (sub_nonneg.mpr ht1) ht0 (by ring)

private lemma clipped_box_volume_b {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    volume.real {x : SpaceB n |
      x ∈ Set.Icc 0 (fun k => if k = i then 2 else 1) ∧
      x i + x j ≤ 2} = (3 : ℝ) / 2 := by
  let b : SpaceB n := fun k => if k = i then 2 else 1
  let A : Set (SpaceB n) := {x | x ∈ Set.Icc 0 b ∧ x i + x j ≤ 2}
  let B : Set (SpaceB n) := {x | x ∈ Set.Icc 0 b ∧ 1 ≤ x i + x j}
  have hb : b i = 2 := by simp [b]
  have hb' : b j = 1 := by simp [b, Ne.symm hij]
  have hbox : volume (Set.Icc (0 : SpaceB n) b) = 2 := by
    rw [Real.volume_Icc_pi, Finset.prod_eq_single i]
    · norm_num [b]
    · intro k _ hk
      simp [b, hk]
    · simp
  have hu : A ∪ B = Set.Icc 0 b := by
    ext x
    change (x ∈ Set.Icc 0 b ∧ x i + x j ≤ 2) ∨
      (x ∈ Set.Icc 0 b ∧ 1 ≤ x i + x j) ↔ _
    constructor
    · rintro (h | h)
      · exact h.1
      · exact h.1
    · intro h
      rcases le_total (x i + x j) 2 with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h, by linarith⟩
  have hreflect (x : SpaceB n) :
      b - x ∈ Set.Icc 0 b ↔ x ∈ Set.Icc 0 b := by
    have h (z : SpaceB n) (hz : z ∈ Set.Icc 0 b) :
        b - z ∈ Set.Icc 0 b :=
      ⟨sub_nonneg.mpr hz.2, sub_le_self _ hz.1⟩
    exact ⟨fun hx => by simpa using h _ hx, h _⟩
  have he : B = -((fun x => b + x) ⁻¹' A) := by
    ext x
    change (x ∈ Set.Icc 0 b ∧ 1 ≤ x i + x j) ↔ b + -x ∈ A
    rw [← sub_eq_add_neg]
    change _ ↔ b - x ∈ Set.Icc 0 b ∧ (b - x) i + (b - x) j ≤ 2
    rw [hreflect, Pi.sub_apply, Pi.sub_apply, hb, hb']
    constructor
    · rintro ⟨hx, h⟩
      exact ⟨hx, by linarith⟩
    · rintro ⟨hx, h⟩
      exact ⟨hx, by linarith⟩
  have hvol : volume B = volume A := by
    let g : SpaceB n →ₗ[ℝ] SpaceB n := -LinearMap.id
    have hg : ∀ x, g (g x) = x := fun x => neg_neg x
    have him : B = g '' ((fun x => b + x) ⁻¹' A) := by
      rw [he]
      ext x
      change b + -x ∈ A ↔ ∃ y, b + y ∈ A ∧ -y = x
      constructor
      · intro hx
        exact ⟨-x, hx, neg_neg x⟩
      · rintro ⟨y, hy, rfl⟩
        rwa [neg_neg]
    rw [him, involution_volume_b g hg, translate_volume_b]
  let lo : SpaceB n := fun k => if k = i then -2 else 0
  let hi : SpaceB n := fun k => if k = i then -1 else 1
  have hstrip : volume (Set.Icc lo hi) = 1 := by
    rw [Real.volume_Icc_pi]
    apply Finset.prod_eq_one
    intro k _
    by_cases hk : k = i <;> norm_num [lo, hi, hk]
  let f : SpaceB n →ₗ[ℝ] SpaceB n :=
    { toFun := fun x k => if k = i then -x i - x j else x k
      map_add' := by
        intro x y
        funext k
        by_cases hk : k = i
        · simp [hk] <;> ring
        · simp [hk]
      map_smul' := by
        intro c x
        funext k
        by_cases hk : k = i
        · simp [hk, mul_sub]
        · simp [hk] }
  have hfi (x : SpaceB n) : f x i = -x i - x j := by
    change (if i = i then -x i - x j else x i) = _
    simp
  have hfk (x : SpaceB n) (k : Fin n) (hk : k ≠ i) : f x k = x k := by
    change (if k = i then -x i - x j else x k) = _
    simp [hk]
  have hf (x : SpaceB n) : f (f x) = x := by
    funext k
    by_cases hk : k = i
    · subst k
      rw [hfi, hfi, hfk x j hij.symm]
      ring
    · rw [hfk _ k hk, hfk _ k hk]
  have hmem (x : SpaceB n) :
      x ∈ A ∩ B ↔ f x ∈ Set.Icc lo hi := by
    constructor
    · intro hx
      have hbox' : x ∈ Set.Icc 0 b := hx.1.1
      have hlow : 1 ≤ x i + x j := hx.2.2
      have hupp : x i + x j ≤ 2 := hx.1.2
      constructor
      · intro k
        by_cases hk : k = i
        · subst k
          rw [hfi]
          simp only [lo, if_true]
          linarith
        · rw [hfk _ k hk]
          simpa [lo, hk] using hbox'.1 k
      · intro k
        by_cases hk : k = i
        · subst k
          rw [hfi]
          simp only [hi, if_true]
          linarith
        · rw [hfk _ k hk]
          simpa [hi, b, hk] using hbox'.2 k
    · intro hx
      have hlow : -2 ≤ -x i - x j := by
        simpa only [lo, if_true, hfi] using hx.1 i
      have hupp : -x i - x j ≤ -1 := by
        simpa only [hi, if_true, hfi] using hx.2 i
      have hj0 : 0 ≤ x j := by
        simpa [lo, hij.symm, hfk x j hij.symm] using hx.1 j
      have hj1 : x j ≤ 1 := by
        simpa [hi, hij.symm, hfk x j hij.symm] using hx.2 j
      have hbox' : x ∈ Set.Icc 0 b := by
        constructor
        · intro k
          by_cases hk : k = i
          · subst k
            change 0 ≤ x i
            linarith
          · simpa [lo, hk, hfk x k hk] using hx.1 k
        · intro k
          by_cases hk : k = i
          · subst k
            rw [hb]
            linarith
          · simpa [hi, b, hk, hfk x k hk] using hx.2 k
      exact ⟨⟨hbox', by linarith⟩, ⟨hbox', by linarith⟩⟩
  have hinter : volume (A ∩ B) = 1 := by
    have him : A ∩ B = f '' Set.Icc lo hi := by
      ext x
      rw [hmem]
      constructor
      · intro hx
        exact ⟨f x, hx, hf x⟩
      · rintro ⟨y, hy, rfl⟩
        rwa [hf]
    rw [him, involution_volume_b f hf, hstrip]
  have hcont : Continuous (fun x : SpaceB n => x i + x j) :=
    (continuous_apply i).add (continuous_apply j)
  have hmB : MeasurableSet B := by
    have hclosed : IsClosed {x : SpaceB n | 1 ≤ x i + x j} :=
      isClosed_le continuous_const hcont
    exact measurableSet_Icc.inter hclosed.measurableSet
  have hadd : volume (A ∪ B) + volume (A ∩ B) = volume A + volume B :=
    measure_union_add_inter A hmB
  rw [hu, hbox, hinter, hvol] at hadd
  have hfin : volume A ≠ ⊤ := by
    have hle : volume A ≤ volume (Set.Icc (0 : SpaceB n) b) :=
      measure_mono (fun _ hx => hx.1)
    rw [hbox] at hle
    exact ne_top_of_le_ne_top (by norm_num) hle
  have hr := congrArg ENNReal.toReal hadd
  rw [ENNReal.toReal_add hfin hfin,
    ENNReal.toReal_add (by norm_num : (2 : ENNReal) ≠ ⊤) ENNReal.one_ne_top] at hr
  norm_num at hr
  change (volume A).toReal = _
  linarith

private lemma trapezoid_prism_volume_b {n : ℕ} (hn : 2 ≤ n) :
    volume.real (trapezoidPrism hn) = (3 : ℝ) / 2 := by
  let i : Fin n := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩
  let j : Fin n := ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hn⟩
  have hij : i ≠ j := by
    intro h
    have := congrArg Fin.val h
    simp [i, j] at this
  let b : SpaceB n := fun k => if k = i then 2 else 1
  have he : trapezoidPrism hn =
      {x : SpaceB n | x ∈ Set.Icc 0 b ∧ x i + x j ≤ 2} := by
    ext x
    change (![x i, x j] ∈ trapezoid2D ∧
      ∀ k : Fin n, 2 ≤ k.val → x k ∈ Set.Icc (0 : ℝ) 1) ↔
      x ∈ Set.Icc 0 b ∧ x i + x j ≤ 2
    rw [trapezoid_coordinates_b]
    constructor
    · rintro ⟨⟨hi, hj, hj', hs⟩, ht⟩
      refine ⟨⟨?_, ?_⟩, hs⟩
      · intro k
        by_cases hk : k = i
        · subst k
          exact hi
        by_cases hk' : k = j
        · subst k
          exact hj
        have h0 : k.val ≠ 0 := fun h => hk (Fin.ext h)
        have h1 : k.val ≠ 1 := fun h => hk' (Fin.ext h)
        exact (ht k (by omega)).1
      · intro k
        by_cases hk : k = i
        · subst k
          simp [b]
          <;> linarith
        by_cases hk' : k = j
        · subst k
          simpa [b, Ne.symm hij] using hj'
        have h0 : k.val ≠ 0 := fun h => hk (Fin.ext h)
        have h1 : k.val ≠ 1 := fun h => hk' (Fin.ext h)
        simpa [b, hk] using (ht k (by omega)).2
    · rintro ⟨⟨hl, hu⟩, hs⟩
      refine ⟨⟨hl i, hl j, ?_, hs⟩, ?_⟩
      · simpa [b, Ne.symm hij] using hu j
      · intro k hk
        have hki : k ≠ i := by
          intro h
          subst k
          simp [i] at hk
        exact ⟨hl k, by simpa [b, hki] using hu k⟩
  rw [he]
  exact clipped_box_volume_b i j hij

private lemma prism_reverse_b {n : ℕ} (hn : 2 ≤ n)
    {Λ : AddSubgroup (SpaceB n)} {P : Set (SpaceB n)}
    (he : IsLatticeAffineEquiv Λ P (trapezoidPrism hn)) :
    normalizedLatticeVolume Λ P = (3 : ℝ) / 2 := by
  obtain ⟨e, hΛ, hP⟩ := he
  rw [normalized_image_b P e hΛ, hP]
  exact trapezoid_prism_volume_b hn

private lemma affine_dim_bound_b {n : ℕ} (F : Set (SpaceB n)) :
    affineDim F ≤ n := by
  unfold affineDim
  simpa [SpaceB] using (vectorSpan ℝ F).finrank_le

private lemma small_noncentral_face_b {n : ℕ} (hn : 1 ≤ n)
    {Λ : AddSubgroup (SpaceB n)} {P : Set (SpaceB n)}
    (hP : IsLatticePolytope Λ P) (hnt : HasNoTriangularTwoFace P)
    (hnp : ¬ IsParallelotope P)
    (hv : normalizedLatticeVolume Λ P ≤ (3 : ℝ) / 2) :
    ∃ R : Set (SpaceB n), IsTwoFace P R ∧
      (R.extremePoints ℝ).ncard = 4 ∧ ¬ IsCentrallySymmetric R := by
  have hnot : ¬ ∀ R, IsTwoFace P R → IsCentrallySymmetric R := by
    intro hcs
    have h3 := (Sec2.lemma_2_1_c hn hP hcs hnp).1
    linarith
  push_neg at hnot
  obtain ⟨R, hR, hcs⟩ := hnot
  have h4 := hnt R hR
  have h5 : ¬ 5 ≤ (R.extremePoints ℝ).ncard := by
    intro h
    have h2 := theorem_1_1_c_proof hn hP hnt ⟨R, hR, h⟩
    linarith
  exact ⟨R, hR, by omega, hcs⟩

private def SmallB (n : ℕ) : Prop :=
  ∀ (Λ : AddSubgroup (SpaceB n)) (P : Set (SpaceB n)),
    IsLatticePolytope Λ P → HasNoTriangularTwoFace P →
    ¬ IsParallelotope P →
    normalizedLatticeVolume Λ P ≤ (3 : ℝ) / 2 →
    ∃ hn : 2 ≤ n, IsLatticeAffineEquiv Λ P (trapezoidPrism hn)

private def TwoTransverseB {n : ℕ} (P : Set (SpaceB n)) : Prop :=
  ∃ x ∈ P.extremePoints ℝ, ∃ y ∈ P.extremePoints ℝ, x ≠ y ∧
    ∃ S : Finset (Set (SpaceB n)), S.card ≤ 2 ∧
      ∀ B, IsFacet P B → B ∉ S → x - y ∈ vectorSpan ℝ B

private def DoubleEdgeB {n : ℕ} (Λ : AddSubgroup (SpaceB n))
    (P A : Set (SpaceB n)) : Prop :=
  IsFace P A ∧ affineDim A = 1 ∧
    ∃ x ∈ A.extremePoints ℝ, ∃ y ∈ A.extremePoints ℝ,
      x ≠ y ∧ ∃ v ∈ Λ, x - y = (2 : ℝ) • v

private def DistinguishedB {n : ℕ} (Λ : AddSubgroup (SpaceB n))
    (P A : Set (SpaceB n)) : Prop :=
  DoubleEdgeB Λ P A ∨
    (IsTwoFace P A ∧ (A.extremePoints ℝ).ncard = 4 ∧
      ¬ IsCentrallySymmetric A ∧ ¬ ∃ E, DoubleEdgeB Λ P E)

private lemma distinguished_exists_b {n : ℕ}
    {Λ : AddSubgroup (SpaceB n)} {P R : Set (SpaceB n)}
    (hR : IsTwoFace P R) (h4 : (R.extremePoints ℝ).ncard = 4)
    (hcs : ¬ IsCentrallySymmetric R) :
    ∃ A, DistinguishedB Λ P A := by
  by_cases h : ∃ E, DoubleEdgeB Λ P E
  · obtain ⟨E, hE⟩ := h
    exact ⟨E, Or.inl hE⟩
  · exact ⟨R, Or.inr ⟨hR, h4, hcs, h⟩⟩

private lemma distinguished_dim_b {n : ℕ}
    {Λ : AddSubgroup (SpaceB n)} {P A : Set (SpaceB n)}
    (hA : DistinguishedB Λ P A) :
    IsFace P A ∧ 1 ≤ affineDim A ∧ affineDim A ≤ 2 := by
  rcases hA with h | h
  · exact ⟨h.1, by rw [h.2.1], by rw [h.2.1]; decide⟩
  · exact ⟨h.1.1, by rw [h.1.2]; decide, by rw [h.1.2]⟩

private def OppositeEdgeB {n : ℕ} (P A B : Set (SpaceB n)) : Prop :=
  ∃ E : Set (SpaceB n), IsFace P E ∧ E ⊆ B ∧ affineDim E = 1 ∧
    vectorSpan ℝ E = vectorSpan ℝ A ∧
    ∀ D, IsFacet P D → A ⊆ D → E ⊆ D → D = B

private lemma affine_difference_b {n : ℕ} (φ : SpaceB n →ᵃ[ℝ] ℝ)
    (x y : SpaceB n) : φ.linear (x - y) = φ x - φ y := by
  have he (p : SpaceB n) : φ p = φ.linear p + φ 0 := by
    first
      | simpa only [vadd_eq_add, add_zero] using φ.map_vadd (0 : SpaceB n) p
      | simpa only [vadd_eq_add, add_zero] using φ.map_vadd p (0 : SpaceB n)
  rw [map_sub, he x, he y]
  ring

private lemma affine_constant_direction_b {n : ℕ}
    {F : Set (SpaceB n)} {φ : SpaceB n →ᵃ[ℝ] ℝ}
    (hz : ∀ p ∈ F, φ p = 0) :
    vectorSpan ℝ F ≤ LinearMap.ker φ.linear := by
  apply Submodule.span_le.mpr
  rintro _ ⟨p, hp, q, hq, rfl⟩
  change φ.linear (p - q) = 0
  rw [affine_difference_b, hz p hp, hz q hq, sub_zero]

private lemma affine_nonnegative_hull_b {n : ℕ}
    {S : Set (SpaceB n)} (φ : SpaceB n →ᵃ[ℝ] ℝ)
    (h : ∀ p ∈ S, 0 ≤ φ p) :
    ∀ p ∈ convexHull ℝ S, 0 ≤ φ p := by
  have hc : Convex ℝ {p | 0 ≤ φ p} := by
    intro p hp q hq a b ha hb hab
    change 0 ≤ φ p at hp
    change 0 ≤ φ q at hq
    change 0 ≤ φ (a • p + b • q)
    have he (z : SpaceB n) : φ z = φ.linear z + φ 0 := by
      first
        | simpa only [vadd_eq_add, add_zero] using φ.map_vadd (0 : SpaceB n) z
        | simpa only [vadd_eq_add, add_zero] using φ.map_vadd z (0 : SpaceB n)
    have he' : φ (a • p + b • q) = a * φ p + b * φ q := by
      rw [he (a • p + b • q), map_add, map_smul, map_smul,
        he p, he q, smul_eq_mul, smul_eq_mul]
      have ht := congrArg (fun t : ℝ => t * φ 0) hab
      linarith
    rw [he']
    exact add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hq)
  exact fun _ hp => convexHull_min (fun p hp => h p hp) hc hp

private lemma generator_affine_domination_b {n : ℕ}
    {P : Set (SpaceB n)} (S : Finset (SpaceB n))
    (hS : P = convexHull ℝ (S : Set (SpaceB n)))
    (f g : SpaceB n →ᵃ[ℝ] ℝ)
    (hf : ∀ p ∈ P, 0 ≤ f p)
    (hz : ∀ p ∈ (S : Set (SpaceB n)), f p = 0 → 0 ≤ g p) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ P, 0 ≤ M * f p + g p := by
  have hsub : (S : Set (SpaceB n)) ⊆ P := by
    rw [hS]
    exact subset_convexHull ℝ _
  let r : SpaceB n → ℝ := fun p => max 0 (-g p / f p)
  let M := ∑ p ∈ S, r p
  have hr (p : SpaceB n) : 0 ≤ r p := le_max_left _ _
  have hM : 0 ≤ M := Finset.sum_nonneg fun p _ => hr p
  refine ⟨M, hM, ?_⟩
  have hgen : ∀ p ∈ (S : Set (SpaceB n)), 0 ≤ M * f p + g p := by
    intro p hp
    have hpP := hsub hp
    rcases (hf p hpP).eq_or_lt with he | hpos
    · rw [← he, mul_zero, zero_add]
      exact hz p hp he.symm
    · have hle : r p ≤ M :=
        Finset.single_le_sum (f := r) (fun q _ => hr q) hp
      have hdiv : -g p / f p ≤ M :=
        (le_max_right _ _).trans hle
      have hh := (div_le_iff₀ hpos).mp hdiv
      linarith
  rw [hS]
  exact affine_nonnegative_hull_b (M • f + g) hgen

private lemma finite_affine_domination_b {n : ℕ}
    {P : Set (SpaceB n)} (hP : IsPolytope P)
    (f g : SpaceB n →ᵃ[ℝ] ℝ)
    (hf : ∀ p ∈ P, 0 ≤ f p)
    (hz : ∀ p ∈ P, f p = 0 → 0 ≤ g p) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ P, 0 ≤ M * f p + g p := by
  obtain ⟨S, hS⟩ := hP
  apply generator_affine_domination_b S hS f g hf
  intro p hp
  apply hz p
  rw [hS]
  exact subset_convexHull ℝ _ hp

private lemma finite_slack_ratio_b {n : ℕ}
    {P : Set (SpaceB n)} (hP : IsPolytope P)
    (f g : SpaceB n →ᵃ[ℝ] ℝ)
    (hf : ∀ p ∈ P, 0 ≤ f p)
    (hg : ∃ p ∈ P, 0 < g p) :
    ∃ t : ℝ, 0 ≤ t ∧
      (∀ p ∈ P, 0 ≤ f p - t * g p) ∧
      ∃ p ∈ P, 0 < g p ∧ f p - t * g p = 0 := by
  obtain ⟨S, hS⟩ := hP
  have hsub : (S : Set (SpaceB n)) ⊆ P := by
    rw [hS]
    exact subset_convexHull ℝ _
  let T := S.filter (fun p => 0 < g p)
  have hne : T.Nonempty := by
    by_contra h
    have hgen : ∀ p ∈ (S : Set (SpaceB n)), 0 ≤ (-g) p := by
      intro p hp
      change 0 ≤ -g p
      apply neg_nonneg.mpr
      by_contra! hpos
      exact h ⟨p, Finset.mem_filter.mpr ⟨hp, hpos⟩⟩
    obtain ⟨p, hp, hpos⟩ := hg
    rw [hS] at hp
    have hh := affine_nonnegative_hull_b (-g) hgen p hp
    change 0 ≤ -g p at hh
    linarith
  obtain ⟨p, hp, hmin⟩ :=
    Finset.exists_min_image T (fun q => f q / g q) hne
  obtain ⟨hpS, hp0⟩ := Finset.mem_filter.mp hp
  have hpP := hsub hpS
  let t := f p / g p
  have ht : 0 ≤ t := div_nonneg (hf p hpP) hp0.le
  refine ⟨t, ht, ?_, p, hpP, hp0, ?_⟩
  · have hgen : ∀ q ∈ (S : Set (SpaceB n)), 0 ≤ f q - t * g q := by
      intro q hq
      by_cases hq0 : 0 < g q
      · have hqt : t ≤ f q / g q :=
          hmin q (Finset.mem_filter.mpr ⟨hq, hq0⟩)
        exact sub_nonneg.mpr ((le_div_iff₀ hq0).mp hqt)
      · exact sub_nonneg.mpr
          ((mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt hq0)).trans
            (hf q (hsub hq)))
    rw [hS]
    exact affine_nonnegative_hull_b (f - t • g) hgen
  · unfold t
    rw [div_mul_cancel₀ _ hp0.ne', sub_self]

private lemma point_separation_b {n : ℕ} {S : Set (SpaceB n)}
    (hc : Convex ℝ S) (hclosed : IsClosed S)
    {x : SpaceB n} (hx : x ∉ S) :
    ∃ (l : SpaceB n →ₗ[ℝ] ℝ) (u : ℝ),
      l x < u ∧ ∀ y ∈ S, u < l y := by
  obtain ⟨f, u, hu, hf⟩ := geometric_hahn_banach_point_closed hc hclosed hx
  exact ⟨f.toLinearMap, u, hu, hf⟩

private noncomputable def offset_linear_b {n : ℕ}
    (l : SpaceB n →ₗ[ℝ] ℝ) (a : SpaceB n) :
    SpaceB n →ᵃ[ℝ] ℝ where
  toFun p := l p - l a
  linear := l
  map_vadd' := by
    intro p q
    simp only [vadd_eq_add, map_add]
    ring

private lemma offset_linear_eval_b {n : ℕ}
    (l : SpaceB n →ₗ[ℝ] ℝ) (a p : SpaceB n) :
    offset_linear_b l a p = l p - l a := rfl

private lemma separating_submodule_b {n : ℕ}
    (K : Submodule ℝ (SpaceB n)) {v : SpaceB n} (hv : v ∉ K) :
    ∃ l : SpaceB n →ₗ[ℝ] ℝ, 0 < l v ∧ K ≤ LinearMap.ker l := by
  obtain ⟨f, u, hvu, hu⟩ :=
    point_separation_b K.convex K.closed_of_finiteDimensional hv
  have hu0 : u < 0 := by
    simpa using hu 0 K.zero_mem
  refine ⟨-f, ?_, ?_⟩
  · change 0 < -f v
    linarith
  · intro w hw
    change -f w = 0
    have hfw : f w = 0 := by
      by_contra hne
      have hh := hu (((u - 1) / f w) • w)
        (K.smul_mem ((u - 1) / f w) hw)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hh
      linarith
    rw [hfw, neg_zero]

private lemma span_from_base_b {n : ℕ}
    {P : Set (SpaceB n)} {K : Submodule ℝ (SpaceB n)}
    (e : SpaceB n) (h : ∀ p ∈ P, p - e ∈ K) :
    vectorSpan ℝ P ≤ K := by
  apply Submodule.span_le.mpr
  rintro _ ⟨p, hp, q, hq, rfl⟩
  change p - q ∈ K
  rw [show p - q = (p - e) - (q - e) by abel]
  exact K.sub_mem (h p hp) (h q hq)

private lemma proper_zero_dim_b {n : ℕ}
    {P : Set (SpaceB n)}
    {x y : SpaceB n} (hx : x ∈ P) (hy : y ∈ P)
    (f : SpaceB n →ᵃ[ℝ] ℝ) (hxy : f y < f x) :
    affineDim {p ∈ P | f p = 0} < affineDim P := by
  let F := {p ∈ P | f p = 0}
  have hs : F ⊆ P := fun _ hp => hp.1
  have hker : vectorSpan ℝ F ≤ LinearMap.ker f.linear :=
    affine_constant_direction_b (fun _ hp => hp.2)
  have hlt : vectorSpan ℝ F < vectorSpan ℝ P := by
    refine lt_of_le_not_ge (vectorSpan_mono ℝ hs) ?_
    intro h
    have hm : x - y ∈ vectorSpan ℝ P := vsub_mem_vectorSpan ℝ hx hy
    have hz := hker (h hm)
    change f.linear (x - y) = 0 at hz
    rw [affine_difference_b] at hz
    linarith
  exact Submodule.finrank_lt_finrank_of_lt hlt

private lemma enlarge_zero_face_b {n : ℕ}
    {P : Set (SpaceB n)} (hP : IsPolytope P)
    {x y : SpaceB n} (hxy : x ≠ y)
    (f : SpaceB n →ᵃ[ℝ] ℝ)
    (hf : ∀ p ∈ P, 0 ≤ f p)
    (hne : {p ∈ P | f p = 0}.Nonempty)
    (hd : affineDim {p ∈ P | f p = 0} + 1 < affineDim P) :
    ∃ g : SpaceB n →ᵃ[ℝ] ℝ,
      (∀ p ∈ P, 0 ≤ g p) ∧
      g x - g y = f x - f y ∧
      {p ∈ P | f p = 0} ⊆ {p ∈ P | g p = 0} ∧
      affineDim {p ∈ P | f p = 0} < affineDim {p ∈ P | g p = 0} := by
  let F := {p ∈ P | f p = 0}
  let U := vectorSpan ℝ F
  let V := Submodule.span ℝ ({x - y} : Set (SpaceB n))
  let K : Submodule ℝ (SpaceB n) := U ⊔ V
  have hv : Module.finrank ℝ V = 1 :=
    finrank_span_singleton (sub_ne_zero.mpr hxy)
  have hk : Module.finrank ℝ K ≤ Module.finrank ℝ U + 1 := by
    have hh := Submodule.finrank_sup_add_finrank_inf_eq U V
    rw [hv] at hh
    exact (Nat.le_add_right _ _).trans hh.le
  obtain ⟨e, he⟩ := hne
  have hex : ∃ q ∈ P, q - e ∉ K := by
    by_contra! h
    have hle := Submodule.finrank_mono (span_from_base_b e h)
    have hle2 : Module.finrank ℝ (vectorSpan ℝ P) ≤ Module.finrank ℝ U + 1 :=
      hle.trans hk
    change Module.finrank ℝ U + 1 < Module.finrank ℝ (vectorSpan ℝ P) at hd
    omega
  obtain ⟨q, hq, hqK⟩ := hex
  obtain ⟨l, hlq, hlK⟩ := separating_submodule_b K hqK
  let ψ := offset_linear_b l e
  have hψ (p : SpaceB n) : ψ p = l (p - e) := by
    rw [map_sub]
    rfl
  have hψF (p : SpaceB n) (hp : p ∈ F) : ψ p = 0 := by
    rw [hψ]
    have hpe : p - e ∈ U := vsub_mem_vectorSpan ℝ hp he
    exact hlK ((show U ≤ K from le_sup_left) hpe)
  have hψxy : ψ x = ψ y := by
    have hm : x - y ∈ V := Submodule.subset_span (Set.mem_singleton _)
    have hz := hlK ((show V ≤ K from le_sup_right) hm)
    change l (x - y) = 0 at hz
    rw [map_sub] at hz
    rw [hψ, hψ, map_sub, map_sub, sub_eq_zero.mp hz]
  obtain ⟨t, _, ht, p, hp, hpψ, hp0⟩ :=
    finite_slack_ratio_b hP f ψ hf ⟨q, hq, by rwa [hψ]⟩
  let g := f - t • ψ
  let G := {z ∈ P | g z = 0}
  have hFG : F ⊆ G := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    change f z - t * ψ z = 0
    rw [hz.2, hψF z hz, mul_zero, sub_zero]
  have hpG : p ∈ G := ⟨hp, hp0⟩
  refine ⟨g, ht, ?_, hFG, ?_⟩
  · change f x - t * ψ x - (f y - t * ψ y) = _
    rw [hψxy]
    ring
  · have hlt : vectorSpan ℝ F < vectorSpan ℝ G := by
      refine lt_of_le_not_ge (vectorSpan_mono ℝ hFG) ?_
      intro h
      have hpe : p - e ∈ vectorSpan ℝ G :=
        vsub_mem_vectorSpan ℝ hpG (hFG he)
      have hz := hlK ((show U ≤ K from le_sup_left) (h hpe))
      change l (p - e) = 0 at hz
      rw [hψ, hz] at hpψ
      exact lt_irrefl _ hpψ
    exact Submodule.finrank_lt_finrank_of_lt hlt

set_option maxHeartbeats 800000 in
private lemma supporting_facet_b {n : ℕ}
    {P : Set (SpaceB n)} (hP : IsPolytope P)
    {x y : SpaceB n} (hx : x ∈ P) (hy : y ∈ P)
    (f : SpaceB n →ᵃ[ℝ] ℝ)
    (hf : ∀ p ∈ P, 0 ≤ f p) (hxy : f y < f x)
    (hne : {p ∈ P | f p = 0}.Nonempty) :
    ∃ D, IsFacet P D ∧ {p ∈ P | f p = 0} ⊆ D ∧
      x ∉ D ∧ x - y ∉ vectorSpan ℝ D := by
  let Z := fun g : SpaceB n →ᵃ[ℝ] ℝ => {p ∈ P | g p = 0}
  suffices aux : ∀ k : ℕ, ∀ g : SpaceB n →ᵃ[ℝ] ℝ,
      (∀ p ∈ P, 0 ≤ g p) → g y < g x → (Z g).Nonempty →
      affineDim P ≤ affineDim (Z g) + k →
      ∃ D, IsFacet P D ∧ Z g ⊆ D ∧
        x ∉ D ∧ x - y ∉ vectorSpan ℝ D by
    exact aux (affineDim P) f hf hxy hne (by omega)
  intro k
  induction k with
  | zero =>
    intro g _ hg _ hk
    have hlt : affineDim (Z g) < affineDim P :=
      proper_zero_dim_b hx hy g hg
    omega
  | succ k ih =>
    intro g hg hgxy hgz hk
    have hlt : affineDim (Z g) < affineDim P :=
      proper_zero_dim_b hx hy g hgxy
    by_cases hd : affineDim (Z g) + 1 = affineDim P
    · have hmiss : x ∉ Z g := by
        intro hm
        have hz : g x = 0 := hm.2
        linarith [hg y hy]
      have hface : IsFace P (Z g) :=
        ⟨fun _ hp => hp.1, hgz, g, hg, rfl⟩
      have hproper : Z g ≠ P := by
        intro he
        exact hmiss (he.symm ▸ hx)
      refine ⟨Z g, ⟨hface, hproper, hd⟩, Set.Subset.rfl, hmiss, ?_⟩
      intro hm
      have hker : vectorSpan ℝ (Z g) ≤ LinearMap.ker g.linear :=
        affine_constant_direction_b (fun _ hp => hp.2)
      have hz := hker hm
      change g.linear (x - y) = 0 at hz
      rw [affine_difference_b] at hz
      linarith
    · have hne' : x ≠ y := by
        intro he
        rw [he] at hgxy
        exact lt_irrefl _ hgxy
      have hd' : affineDim (Z g) + 1 < affineDim P := by omega
      obtain ⟨g', hg', he, hsub, hdim⟩ :=
        enlarge_zero_face_b hP hne' g hg hgz hd'
      change affineDim (Z g) < affineDim (Z g') at hdim
      have hg'xy : g' y < g' x := by linarith
      obtain ⟨D, hD, hsub', hmiss, hdir⟩ :=
        ih g' hg' hg'xy (hgz.mono hsub) (by omega)
      exact ⟨D, hD, hsub.trans hsub', hmiss, hdir⟩

private lemma facet_through_face_b {n : ℕ}
    {P F : Set (SpaceB n)} (hP : IsFullDimPolytope P)
    (hF : IsFace P F) {x : SpaceB n} (hx : x ∈ P) (hxF : x ∉ F) :
    ∃ D, IsFacet P D ∧ F ⊆ D ∧ x ∉ D := by
  obtain ⟨hs, hne, f, hf, he⟩ := hF
  obtain ⟨y, hy⟩ := hne
  have hyP := hs hy
  rw [he] at hxF hy ⊢
  have hfx : 0 < f x := by
    refine lt_of_le_of_ne (hf x hx) ?_
    intro h
    exact hxF ⟨hx, h.symm⟩
  have hxy : f y < f x := by rw [hy.2]; exact hfx
  obtain ⟨D, hD, hsub, hmiss, _⟩ :=
    supporting_facet_b hP.1 hx hyP f hf hxy ⟨y, hy⟩
  exact ⟨D, hD, hsub, hmiss⟩

private lemma convex_remove_extreme_b {n : ℕ}
    {P : Set (SpaceB n)} (hc : Convex ℝ P)
    {x : SpaceB n} (hx : x ∈ P.extremePoints ℝ) :
    Convex ℝ (P \ {x}) := by
  intro u hu v hv a b ha hb hab
  refine ⟨hc hu.1 hv.1 ha hb hab, ?_⟩
  change a • u + b • v ≠ x
  intro he
  rcases ha.eq_or_lt with h0 | ha'
  · have hb1 : b = 1 := by linarith
    have hvx : v = x := by simpa [← h0, hb1] using he
    exact hv.2 hvx
  rcases hb.eq_or_lt with h0 | hb'
  · have ha1 : a = 1 := by linarith
    have hux : u = x := by simpa [← h0, ha1] using he
    exact hu.2 hux
  have hseg : x ∈ openSegment ℝ u v := by
    refine ⟨a, b, ha', hb', hab, ?_⟩
    first | exact he | exact he.symm
  exact hu.2 ((mem_extremePoints_iff_left.mp hx).2 u hu.1 v hv.1 hseg)

private lemma facet_through_vertex_b {n : ℕ}
    {P : Set (SpaceB n)} (hP : IsFullDimPolytope P)
    {x y : SpaceB n} (hx : x ∈ P) (hy : y ∈ P.extremePoints ℝ)
    (hne : y ≠ x) :
    ∃ D, IsFacet P D ∧ y ∈ D ∧ x ∉ D := by
  obtain ⟨S, hS⟩ := hP.1
  let T := (S : Set (SpaceB n)) \ {y}
  have hsub : (S : Set (SpaceB n)) ⊆ P := by
    rw [hS]
    exact subset_convexHull ℝ _
  have hc : Convex ℝ P := by
    rw [hS]
    exact convex_convexHull ℝ _
  have hT : T ⊆ P \ {y} := fun _ hp => ⟨hsub hp.1, hp.2⟩
  have hyT : y ∉ convexHull ℝ T := by
    intro hm
    exact (convexHull_min hT (convex_remove_extreme_b hc hy) hm).2 rfl
  have hfin : T.Finite := S.finite_toSet.subset (fun _ hp => hp.1)
  obtain ⟨l, u, hlu, hu⟩ :=
    point_separation_b (convex_convexHull ℝ T)
      (hfin.isCompact_convexHull ℝ).isClosed hyT
  let f := offset_linear_b l y
  have hfy : f y = 0 := sub_self _
  have hgen (p : SpaceB n) (hp : p ∈ (S : Set (SpaceB n))) :
      0 ≤ f p := by
    by_cases he : p = y
    · rw [he, hfy]
    have hpT : p ∈ T := ⟨hp, he⟩
    have hgt := hu p (subset_convexHull ℝ T hpT)
    exact sub_nonneg.mpr (hlu.trans hgt).le
  have hf (p : SpaceB n) (hp : p ∈ P) : 0 ≤ f p := by
    rw [hS] at hp
    exact affine_nonnegative_hull_b f hgen p hp
  have hpositive : 0 < f x := by
    have hfx := hf x hx
    by_contra! hle
    have hzero := le_antisymm hle hfx
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! he
      exact hne (funext he).symm
    let r : SpaceB n →ₗ[ℝ] ℝ :=
      (x i - y i) • (LinearMap.proj i : SpaceB n →ₗ[ℝ] ℝ)
    let ψ := offset_linear_b r y
    have hψy : ψ y = 0 := sub_self _
    have hψx : 0 < ψ x := by
      change 0 < (x i - y i) * x i - (x i - y i) * y i
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hi)]
    let M := ∑ p ∈ S, max 0 (ψ p / (u - l y))
    have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => le_max_left _ _
    have hb (p : SpaceB n) (hp : p ∈ (S : Set (SpaceB n))) :
        0 ≤ (M • f - ψ) p := by
      change 0 ≤ M * f p - ψ p
      by_cases he : p = y
      · rw [he, hfy, hψy, mul_zero, sub_zero]
      have hpT : p ∈ T := ⟨hp, he⟩
      have hgt := hu p (subset_convexHull ℝ T hpT)
      have hd : 0 < u - l y := sub_pos.mpr hlu
      have hsingle : max 0 (ψ p / (u - l y)) ≤ M :=
        Finset.single_le_sum (f := fun q => max 0 (ψ q / (u - l y)))
          (fun _ _ => le_max_left _ _) hp
      have hdiv := (div_le_iff₀ hd).mp ((le_max_right _ _).trans hsingle)
      have hfp : u - l y ≤ f p := by
        change u - l y ≤ l p - l y
        linarith
      exact sub_nonneg.mpr
        (hdiv.trans (mul_le_mul_of_nonneg_left hfp hM))
    have hx' := hx
    rw [hS] at hx'
    have hh := affine_nonnegative_hull_b (M • f - ψ) hb x hx'
    change 0 ≤ M * f x - ψ x at hh
    rw [hzero, mul_zero] at hh
    linarith
  obtain ⟨D, hD, hsubD, hxD, _⟩ :=
    supporting_facet_b hP.1 hx hy.1 f hf
      (by rw [hfy]; exact hpositive) ⟨y, hy.1, hfy⟩
  exact ⟨D, hD, hsubD ⟨hy.1, hfy⟩, hxD⟩

private lemma facet_blocks_direction_b {n : ℕ}
    {P : Set (SpaceB n)} (hP : IsFullDimPolytope P)
    {x : SpaceB n} (hx : x ∈ P)
    {v : SpaceB n} (hv : v ∈ Sec2.tangentCone P x) (hne : v ≠ 0) :
    ∃ D, IsFacet P D ∧ x ∉ D ∧ v ∉ vectorSpan ℝ D := by
  obtain ⟨t, y, _, hy, he⟩ := hv
  have hxy : x ≠ y := by
    intro h
    apply hne
    rw [he, h, sub_self, smul_zero]
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
    by_contra! h
    exact hxy (funext h)
  let l : SpaceB n →ₗ[ℝ] ℝ :=
    (x i - y i) • (LinearMap.proj i : SpaceB n →ₗ[ℝ] ℝ)
  have hlt : l y < l x := by
    change (x i - y i) * y i < (x i - y i) * x i
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hi)]
  have hc : IsCompact P := by
    obtain ⟨S, hS⟩ := hP.1
    rw [hS]
    exact S.finite_toSet.isCompact_convexHull ℝ
  obtain ⟨a, ha, hmin⟩ :=
    hc.exists_isMinOn ⟨x, hx⟩ l.continuous_of_finiteDimensional.continuousOn
  let f := offset_linear_b l a
  have hf (p : SpaceB n) (hp : p ∈ P) : 0 ≤ f p :=
    sub_nonneg.mpr (hmin hp)
  have hxy' : f y < f x := sub_lt_sub_right hlt _
  have hfa : f a = 0 := sub_self _
  obtain ⟨D, hD, _, hxD, hdir⟩ :=
    supporting_facet_b hP.1 hx hy f hf hxy' ⟨a, ha, hfa⟩
  refine ⟨D, hD, hxD, ?_⟩
  intro hm
  have ht : t ≠ 0 := by
    intro h
    apply hne
    rw [he, h, zero_smul]
  rw [he] at hm
  have hm' := (vectorSpan ℝ D).smul_mem t⁻¹ hm
  rw [smul_smul, inv_mul_cancel₀ ht, one_smul] at hm'
  apply hdir
  rw [← neg_sub]
  exact (vectorSpan ℝ D).neg_mem hm'

private lemma opposite_slack_comparison_b {n : ℕ}
    {P E B : Set (SpaceB n)}
    (hP : IsFullDimPolytope P)
    (hE : IsFace P E) (heB : E ⊆ B)
    {x : SpaceB n} (hx : x ∈ P)
    (huniq : ∀ D, IsFacet P D → E ⊆ D → x ∉ D → D = B)
    (ψ : SpaceB n →ᵃ[ℝ] ℝ)
    (hψ : ∀ p ∈ P, 0 ≤ ψ p)
    (hB : B = {p ∈ P | ψ p = 0}) (hpos : 0 < ψ x)
    (f : SpaceB n →ᵃ[ℝ] ℝ)
    (hf : ∀ p ∈ P, 0 ≤ f p) (hfE : ∀ p ∈ E, f p = 0) :
    ∀ p ∈ P, f x * ψ p ≤ f p * ψ x := by
  obtain ⟨t, _, ht, q, hq, hqpos, hq0⟩ :=
    finite_slack_ratio_b hP.1 f ψ hf ⟨x, hx, hpos⟩
  let F := {p ∈ P | f p - t * ψ p = 0}
  have hF : IsFace P F := by
    refine ⟨fun _ hp => hp.1, ⟨q, hq, hq0⟩, f - t • ψ, ht, rfl⟩
  have hEF : E ⊆ F := by
    intro p hp
    have hpB := heB hp
    rw [hB] at hpB
    exact ⟨hE.1 hp, by rw [hfE p hp, hpB.2, mul_zero, sub_zero]⟩
  have hxF : x ∈ F := by
    by_contra hxF
    obtain ⟨D, hD, hFD, hxD⟩ :=
      facet_through_face_b hP hF hx hxF
    have he := huniq D hD (hEF.trans hFD) hxD
    have hqB : q ∈ B := he ▸ hFD ⟨hq, hq0⟩
    rw [hB] at hqB
    exact hqpos.ne' hqB.2
  have hx0 : f x = t * ψ x := sub_eq_zero.mp hxF.2
  intro p hp
  have hl := mul_le_mul_of_nonneg_right (sub_nonneg.mp (ht p hp)) hpos.le
  rw [hx0]
  nlinarith only [hl]

private lemma finite_extreme_b {n : ℕ}
    {P : Set (SpaceB n)} (hP : IsPolytope P) :
    (P.extremePoints ℝ).Finite := by
  obtain ⟨S, hS⟩ := hP
  apply S.finite_toSet.subset
  intro x hx
  by_contra hnot
  have hc : Convex ℝ P := by
    rw [hS]
    exact convex_convexHull ℝ _
  have hc' : Convex ℝ (P \ {x}) := convex_remove_extreme_b hc hx
  have hsub : (S : Set (SpaceB n)) ⊆ P \ {x} := by
    intro p hp
    refine ⟨?_, ?_⟩
    · rw [hS]
      exact subset_convexHull ℝ _ hp
    · intro he
      change p = x at he
      subst p
      exact hnot hp
  have hx' := hx.1
  rw [hS] at hx'
  exact (convexHull_min hsub hc' hx').2 rfl

private lemma edge_has_other_point_b {n : ℕ}
    {E : Set (SpaceB n)} (hd : affineDim E = 1)
    {u : SpaceB n} (hu : u ∈ E) :
    ∃ v ∈ E, v ≠ u := by
  by_contra! h
  have he : E = {u} :=
    Set.Subset.antisymm (fun p hp => h p hp)
      (Set.singleton_subset_iff.mpr hu)
  rw [he, affineDim, vectorSpan_singleton] at hd
  simp at hd

set_option maxHeartbeats 1200000 in
private lemma opposite_edge_escape_b {n : ℕ} (hn : 3 ≤ n)
    {P A B : Set (SpaceB n)}
    (hP : IsFullDimPolytope P) (hnt : HasNoTriangularTwoFace P)
    (hA : IsFace P A) (hd : affineDim A = 1)
    (hB : IsFacet P B) (hab : A ⊆ B)
    (hop : OppositeEdgeB P A B)
    {x : SpaceB n} (hx : x ∈ P.extremePoints ℝ) (hxb : x ∉ B) :
    ∃ D, IsFacet P D ∧ ¬ A ⊆ D ∧ x ∉ D := by
  by_contra hbad
  have hall (D : Set (SpaceB n)) (hD : IsFacet P D) (hxD : x ∉ D) :
      A ⊆ D := by
    by_contra h
    exact hbad ⟨D, hD, h, hxD⟩
  obtain ⟨E, hE, heB, hdE, hdir, hopp⟩ := hop
  have huniq (D : Set (SpaceB n)) (hD : IsFacet P D)
      (heD : E ⊆ D) (hxD : x ∉ D) : D = B :=
    hopp D hD (hall D hD hxD) heD
  obtain ⟨ψ, hψ, hψB⟩ := hB.1.2.2
  have hxψ : 0 < ψ x := by
    apply lt_of_le_of_ne (hψ x hx.1)
    intro h
    apply hxb
    rw [hψB]
    exact ⟨hx.1, h.symm⟩
  have hcomp := opposite_slack_comparison_b hP hE heB hx.1 huniq
    ψ hψ hψB hxψ
  obtain ⟨φ, hφ, hφE⟩ := hE.2.2
  have hzero (p : SpaceB n) (hp : p ∈ E) : φ p = 0 := by
    rw [hφE] at hp
    exact hp.2
  have hxφ : 0 < φ x := by
    apply lt_of_le_of_ne (hφ x hx.1)
    intro h
    apply hxb
    apply heB
    rw [hφE]
    exact ⟨hx.1, h.symm⟩
  let G : SpaceB n →ᵃ[ℝ] ℝ := ψ x • φ - φ x • ψ
  have hG (p : SpaceB n) : G p = ψ x * φ p - φ x * ψ p := rfl
  have hG0 (p : SpaceB n) (hp : p ∈ P) : 0 ≤ G p := by
    rw [hG]
    have hh := hcomp φ hφ hzero p hp
    linarith
  have hGx : G x = 0 := by rw [hG]; ring
  have hGE (p : SpaceB n) (hp : p ∈ E) : G p = 0 := by
    have hpB := heB hp
    rw [hψB] at hpB
    rw [hG, hzero p hp, hpB.2]
    ring
  have hstrict (y : SpaceB n) (hy : y ∈ P.extremePoints ℝ)
      (hy0 : 0 < φ y) (hylt : φ y < φ x) : 0 < G y := by
    by_contra! hle
    have hGy := le_antisymm hle (hG0 y hy.1)
    have hyrel : ψ x * φ y = φ x * ψ y := by
      rw [hG] at hGy
      exact sub_eq_zero.mp hGy
    have hyψ : 0 < ψ y := by
      by_contra! h
      have h1 := mul_pos hxψ hy0
      have h2 := mul_nonpos_of_nonneg_of_nonpos hxφ.le h
      linarith
    have hyψlt : ψ y < ψ x := by
      apply lt_of_mul_lt_mul_left _ hxφ.le
      rw [← hyrel]
      nlinarith only [mul_lt_mul_of_pos_left hylt hxψ]
    have hyx : y ≠ x := by
      intro he
      subst y
      exact lt_irrefl _ hylt
    obtain ⟨D, hD, hyD, hxD⟩ :=
      facet_through_vertex_b hP hx.1 hy hyx
    obtain ⟨g, hg, hgD⟩ := hD.1.2.2
    have hg0 (p : SpaceB n) (hp : p ∈ D) : g p = 0 := by
      rw [hgD] at hp
      exact hp.2
    have hgx : 0 < g x := by
      apply lt_of_le_of_ne (hg x hx.1)
      intro h
      apply hxD
      rw [hgD]
      exact ⟨hx.1, h.symm⟩
    obtain ⟨e, he⟩ := hE.2.1
    have hge : 0 ≤ g e := hg e (hE.1 he)
    have hconst (p : SpaceB n) (hp : p ∈ E) : g p = g e := by
      have hv : p - e ∈ vectorSpan ℝ E :=
        vsub_mem_vectorSpan ℝ hp he
      rw [hdir] at hv
      have hv' := (vectorSpan_mono ℝ (hall D hD hxD)) hv
      have hk := affine_constant_direction_b hg0 hv'
      change g.linear (p - e) = 0 at hk
      rw [affine_difference_b] at hk
      exact sub_eq_zero.mp hk
    let c : SpaceB n →ᵃ[ℝ] ℝ :=
      { toFun := fun _ => g e
        linear := 0
        map_vadd' := by intro p q; simp [vadd_eq_add] }
    have hz (p : SpaceB n) (hp : p ∈ P) (hp0 : φ p = 0) :
        0 ≤ (g - c) p := by
      have hpE : p ∈ E := by
        rw [hφE]
        exact ⟨hp, hp0⟩
      change 0 ≤ g p - g e
      rw [hconst p hpE, sub_self]
    obtain ⟨M, _, hM⟩ :=
      finite_affine_domination_b hP.1 φ (g - c) hφ hz
    let f : SpaceB n →ᵃ[ℝ] ℝ := M • φ + (g - c)
    have hf (p : SpaceB n) : f p = M * φ p + (g p - g e) := rfl
    have hfE (p : SpaceB n) (hp : p ∈ E) : f p = 0 := by
      rw [hf, hzero p hp, hconst p hp]
      ring
    have hh := hcomp f hM hfE y hy.1
    rw [hf, hf, hg0 y hyD] at hh
    have hm := congrArg (fun r : ℝ => M * r) hyrel
    have h1 := mul_pos hgx hyψ
    have h2 := mul_nonneg hge (sub_nonneg.mpr hyψlt.le)
    nlinarith only [hh, hm, h1, h2]
  let V := (finite_extreme_b hP.1).toFinset
  let r : SpaceB n → ℝ :=
    fun y => max 0 ((φ x - φ y) / G y)
  let M := ∑ y ∈ V, r y
  have hr (y : SpaceB n) : 0 ≤ r y := le_max_left _ _
  have hM : 0 ≤ M := Finset.sum_nonneg fun y _ => hr y
  let H : SpaceB n →ᵃ[ℝ] ℝ := φ + M • G
  have hH (p : SpaceB n) : H p = φ p + M * G p := rfl
  have hHx : H x = φ x := by rw [hH, hGx, mul_zero, add_zero]
  have hH0 (p : SpaceB n) (hp : p ∈ P) : 0 ≤ H p := by
    rw [hH]
    exact add_nonneg (hφ p hp) (mul_nonneg hM (hG0 p hp))
  have hHE : {p ∈ P | H p = 0} = E := by
    ext p
    constructor
    · rintro ⟨hp, hp0⟩
      rw [hφE]
      refine ⟨hp, ?_⟩
      rw [hH] at hp0
      linarith [hφ p hp, mul_nonneg hM (hG0 p hp)]
    · intro hp
      exact ⟨hE.1 hp, by rw [hH, hzero p hp, hGE p hp]; ring⟩
  have hmin (y : SpaceB n) (hy : y ∈ P.extremePoints ℝ)
      (hyH : 0 < H y) : φ x ≤ H y := by
    have hyφ : 0 < φ y := by
      apply lt_of_le_of_ne (hφ y hy.1)
      intro he
      have hyE : y ∈ E := by
        rw [hφE]
        exact ⟨hy.1, he.symm⟩
      rw [hH, hGE y hyE, ← he] at hyH
      linarith
    rw [hH]
    by_cases hlt : φ y < φ x
    · have hpos := hstrict y hy hyφ hlt
      have hyV : y ∈ V := by
        simp [V, hy]
      have hle : r y ≤ M :=
        Finset.single_le_sum (f := r) (fun z _ => hr z) hyV
      have hdiv : (φ x - φ y) / G y ≤ M :=
        (le_max_right _ _).trans hle
      have hh := (div_le_iff₀ hpos).mp hdiv
      linarith
    · exact (le_of_not_gt hlt).trans
        (le_add_of_nonneg_right (mul_nonneg hM (hG0 y hy.1)))
  obtain ⟨e, he⟩ := hE.2.1
  have heH : H e = 0 := by
    rw [hH, hzero e he, hGE e he]
    ring
  obtain ⟨u, hu, _⟩ :=
    Sec2.lemma_2_3_a (by omega : 1 ≤ n) hP hnt H
      ⟨hH0, e, hE.1 he, heH⟩
      ⟨x, hx.1, by rw [hHx]; exact hxφ⟩ hxφ hmin hx hHx
  rw [hHE] at hu
  obtain ⟨v, hv, hvu⟩ := edge_has_other_point_b hdE hu.1
  have htan := hu.2.2.2 v hv
  obtain ⟨D, hD, hxD, hnot⟩ :=
    facet_blocks_direction_b hP hx.1 htan (sub_ne_zero.mpr hvu)
  have hvdir : v - u ∈ vectorSpan ℝ E :=
    vsub_mem_vectorSpan ℝ hv hu.1
  rw [hdir] at hvdir
  exact hnot ((vectorSpan_mono ℝ (hall D hD hxD)) hvdir)

private lemma full_direction_b {n : ℕ} {P : Set (SpaceB n)}
    (hP : IsFullDimPolytope P) :
    vectorSpan ℝ P = ⊤ := by
  obtain ⟨x, hx⟩ := hP.2
  apply top_unique
  intro v _
  have hc : Continuous (fun t : ℝ => x + t • v) := by fun_prop
  have hopen : IsOpen ((fun t : ℝ => x + t • v) ⁻¹' interior P) :=
    isOpen_interior.preimage hc
  have hzero : (0 : ℝ) ∈ (fun t : ℝ => x + t • v) ⁻¹' interior P := by
    simpa using hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 hzero
  have ht : 0 < ε / 2 := by linarith
  have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
    linarith
  have hx' : x + (ε / 2) • v ∈ interior P := hball hmem
  have hv : x + (ε / 2) • v - x ∈ vectorSpan ℝ P :=
    vsub_mem_vectorSpan ℝ (interior_subset hx') (interior_subset hx)
  rw [add_sub_cancel_left] at hv
  have hh := (vectorSpan ℝ P).smul_mem (ε / 2)⁻¹ hv
  rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at hh

private lemma full_dimension_b {n : ℕ} {P : Set (SpaceB n)}
    (hP : IsFullDimPolytope P) : affineDim P = n := by
  rw [affineDim, full_direction_b hP]
  simp [SpaceB]

private lemma face_trace_subset_b {n : ℕ}
    {P B C : Set (SpaceB n)} (S : Finset (SpaceB n))
    (hS : P = convexHull ℝ (S : Set (SpaceB n)))
    (hB : IsFace P B) (hC : IsFace P C)
    (hsub : ∀ p ∈ S, p ∈ B → p ∈ C) : B ⊆ C := by
  obtain ⟨f, hf, heB⟩ := hB.2.2
  obtain ⟨g, hg, heC⟩ := hC.2.2
  have hz (p : SpaceB n) (hp : p ∈ (S : Set (SpaceB n)))
      (hp0 : f p = 0) : 0 ≤ (-g) p := by
    have hpP : p ∈ P := by
      rw [hS]
      exact subset_convexHull ℝ _ hp
    have hpB : p ∈ B := by rw [heB]; exact ⟨hpP, hp0⟩
    have hpC := hsub p hp hpB
    rw [heC] at hpC
    change 0 ≤ -g p
    rw [hpC.2, neg_zero]
  obtain ⟨M, _, hM⟩ := generator_affine_domination_b S hS f (-g) hf hz
  intro p hp
  have hpP := hB.1 hp
  have hh := hM p hpP
  change 0 ≤ M * f p + -g p at hh
  rw [heB] at hp
  rw [hp.2, mul_zero, zero_add] at hh
  rw [heC]
  exact ⟨hpP, le_antisymm (neg_nonneg.mp hh) (hg p hpP)⟩

private lemma finite_facets_b {n : ℕ} {P : Set (SpaceB n)}
    (hP : IsPolytope P) :
    ∃ F : Finset (Set (SpaceB n)), ∀ B, B ∈ F ↔ IsFacet P B := by
  obtain ⟨S, hS⟩ := hP
  let T := {B : Set (SpaceB n) | IsFacet P B}
  let code : T → (↥S → Bool) := fun B x => decide (x.val ∈ B.val)
  have hinj : Function.Injective code := by
    intro B C he
    have hmem (x : SpaceB n) (hx : x ∈ S) :
        x ∈ B.val ↔ x ∈ C.val := by
      have h := congrFun he (⟨x, hx⟩ : ↥S)
      simpa [code] using h
    apply Subtype.ext
    exact Set.Subset.antisymm
      (face_trace_subset_b S hS B.property.1 C.property.1
        (fun x hx => (hmem x hx).mp))
      (face_trace_subset_b S hS C.property.1 B.property.1
        (fun x hx => (hmem x hx).mpr))
  letI : Finite T := Finite.of_injective code hinj
  have ht : T.Finite := Set.toFinite T
  exact ⟨ht.toFinset, fun B => by simp [T]⟩

private lemma facet_direction_kernel_b {n : ℕ}
    {P B : Set (SpaceB n)}
    (hP : IsFullDimPolytope P) (hB : IsFacet P B)
    (f : SpaceB n →ᵃ[ℝ] ℝ) (hf : ∀ p ∈ P, 0 ≤ f p)
    (he : B = {p ∈ P | f p = 0}) :
    vectorSpan ℝ B = LinearMap.ker f.linear := by
  have hle : vectorSpan ℝ B ≤ LinearMap.ker f.linear := by
    apply affine_constant_direction_b
    intro p hp
    rw [he] at hp
    exact hp.2
  obtain ⟨x, hx, hxb⟩ := Set.not_subset.mp
    (show ¬ P ⊆ B from fun h => hB.2.1 (Set.Subset.antisymm hB.1.1 h))
  obtain ⟨y, hy⟩ := hB.1.2.1
  have hfx : 0 < f x := by
    apply lt_of_le_of_ne (hf x hx)
    intro h
    apply hxb
    rw [he]
    exact ⟨hx, h.symm⟩
  have hfy : f y = 0 := by
    rw [he] at hy
    exact hy.2
  have hlt : LinearMap.ker f.linear < vectorSpan ℝ P := by
    rw [full_direction_b hP]
    refine lt_of_le_not_ge le_top ?_
    intro h
    have hh := h (show x - y ∈ (⊤ : Submodule ℝ (SpaceB n)) from trivial)
    change f.linear (x - y) = 0 at hh
    rw [affine_difference_b, hfy, sub_zero] at hh
    exact hfx.ne' hh
  have hd := Submodule.finrank_lt_finrank_of_lt hlt
  have hb := hB.2.2
  unfold affineDim at hb
  rw [← hb] at hd
  exact Submodule.eq_of_le_of_finrank_le hle (Nat.le_of_lt_succ hd)

private lemma facet_not_subset_b {n : ℕ}
    {P B C : Set (SpaceB n)}
    (hB : IsFacet P B) (hC : IsFacet P C) (hne : B ≠ C) :
    ∃ p ∈ B, p ∉ C := by
  by_contra! h
  have hs : B ⊆ C := h
  have hd : affineDim C ≤ affineDim B := by
    have h1 := hB.2.2
    have h2 := hC.2.2
    omega
  have he : vectorSpan ℝ B = vectorSpan ℝ C :=
    Submodule.eq_of_le_of_finrank_le (vectorSpan_mono ℝ hs) hd
  obtain ⟨f, _, hf⟩ := hB.1.2.2
  have hz (p : SpaceB n) (hp : p ∈ B) : f p = 0 := by
    rw [hf] at hp
    exact hp.2
  obtain ⟨y, hy⟩ := hB.1.2.1
  apply hne
  apply Set.Subset.antisymm hs
  intro p hp
  have hm : p - y ∈ vectorSpan ℝ B := by
    rw [he]
    exact vsub_mem_vectorSpan ℝ hp (hs hy)
  have hk := affine_constant_direction_b hz hm
  change f.linear (p - y) = 0 at hk
  rw [affine_difference_b, hz y hy, sub_zero] at hk
  rw [hf]
  exact ⟨hC.1.1 hp, hk⟩

private def FacetSlacksB {n : ℕ} (P : Set (SpaceB n))
    (f : Set (SpaceB n) → SpaceB n →ᵃ[ℝ] ℝ) : Prop :=
  ∀ B, IsFacet P B →
    (∀ p ∈ P, 0 ≤ f B p) ∧ B = {p ∈ P | f B p = 0}

private lemma facet_slack_positive_b {n : ℕ}
    {P : Set (SpaceB n)} {f : Set (SpaceB n) → SpaceB n →ᵃ[ℝ] ℝ}
    (hf : FacetSlacksB P f)
    {B : Set (SpaceB n)} (hB : IsFacet P B)
    {x : SpaceB n} (hx : x ∈ P) (hxb : x ∉ B) :
    0 < f B x := by
  apply lt_of_le_of_ne ((hf B hB).1 x hx)
  intro h
  apply hxb
  rw [(hf B hB).2]
  exact ⟨hx, h.symm⟩

private lemma facet_slack_zero_b {n : ℕ}
    {P : Set (SpaceB n)} {f : Set (SpaceB n) → SpaceB n →ᵃ[ℝ] ℝ}
    (hf : FacetSlacksB P f)
    {B : Set (SpaceB n)} (hB : IsFacet P B)
    {x : SpaceB n} (hx : x ∈ B) : f B x = 0 := by
  rw [(hf B hB).2] at hx
  exact hx.2

private lemma facet_slack_sign_b {n : ℕ}
    {P B : Set (SpaceB n)}
    (hP : IsFullDimPolytope P) (hB : IsFacet P B)
    (f g : SpaceB n →ᵃ[ℝ] ℝ)
    (hf : ∀ p ∈ P, 0 ≤ f p) (he : B = {p ∈ P | f p = 0})
    (hg : ∀ p ∈ P, 0 ≤ g p) (he' : B = {p ∈ P | g p = 0})
    {z : SpaceB n} (hz : g z < 0) : f z < 0 := by
  obtain ⟨x, hx, hxb⟩ := Set.not_subset.mp
    (show ¬ P ⊆ B from fun h => hB.2.1 (Set.Subset.antisymm hB.1.1 h))
  obtain ⟨y, hy⟩ := hB.1.2.1
  have hfx : 0 < f x := by
    apply lt_of_le_of_ne (hf x hx)
    intro h
    apply hxb
    rw [he]
    exact ⟨hx, h.symm⟩
  have hfy : f y = 0 := by
    rw [he] at hy
    exact hy.2
  have hgy : g y = 0 := by
    rw [he'] at hy
    exact hy.2
  let v := z - y - (f z / f x) • (x - y)
  have hv : v ∈ LinearMap.ker f.linear := by
    rw [LinearMap.mem_ker]
    unfold v
    rw [map_sub, map_smul, smul_eq_mul, affine_difference_b,
      affine_difference_b, hfy, sub_zero, sub_zero,
      div_mul_cancel₀ _ hfx.ne', sub_self]
  rw [← facet_direction_kernel_b hP hB f hf he,
    facet_direction_kernel_b hP hB g hg he', LinearMap.mem_ker] at hv
  unfold v at hv
  rw [map_sub, map_smul, smul_eq_mul, affine_difference_b,
    affine_difference_b, hgy, sub_zero, sub_zero] at hv
  by_contra! h
  have hp := mul_nonneg (div_nonneg h hfx.le) (hg x hx)
  linarith

set_option maxHeartbeats 800000 in
private lemma facet_cut_b {n : ℕ}
    {P : Set (SpaceB n)} (hP : IsFullDimPolytope P)
    {f : Set (SpaceB n) → SpaceB n →ᵃ[ℝ] ℝ}
    (hf : FacetSlacksB P f)
    {z : SpaceB n} (hz : z ∉ P) :
    ∃ B, IsFacet P B ∧ f B z < 0 := by
  obtain ⟨S, hS⟩ := hP.1
  have hc : Convex ℝ P := by
    rw [hS]
    exact convex_convexHull ℝ _
  have hk : IsCompact P := by
    rw [hS]
    exact S.finite_toSet.isCompact_convexHull ℝ
  obtain ⟨l, u, hlu, hu⟩ := point_separation_b hc hk.isClosed hz
  obtain ⟨a, ha, hmin⟩ := hk.exists_isMinOn
    (hP.2.mono interior_subset) l.continuous_of_finiteDimensional.continuousOn
  let g := offset_linear_b l a
  have hg (p : SpaceB n) (hp : p ∈ P) : 0 ≤ g p :=
    sub_nonneg.mpr (hmin hp)
  have hga : g a = 0 := sub_self _
  have hgz : g z < 0 := sub_neg.mpr (hlu.trans (hu a ha))
  have haz : a ≠ z := fun h => hz (h ▸ ha)
  let Z := fun q : SpaceB n →ᵃ[ℝ] ℝ => {p ∈ P | q p = 0}
  suffices aux : ∀ k : ℕ, ∀ q : SpaceB n →ᵃ[ℝ] ℝ,
      (∀ p ∈ P, 0 ≤ q p) → q a = 0 → q z < 0 →
      affineDim P ≤ affineDim (Z q) + k →
      ∃ B, IsFacet P B ∧ f B z < 0 by
    exact aux (affineDim P) g hg hga hgz (by omega)
  intro k
  induction k with
  | zero =>
    intro q hq hqa hqz hd
    have hsub : Z q ⊆ P := fun _ hp => hp.1
    have heq : vectorSpan ℝ (Z q) = vectorSpan ℝ P :=
      Submodule.eq_of_le_of_finrank_le (vectorSpan_mono ℝ hsub) (by
        change affineDim P ≤ affineDim (Z q)
        omega)
    have hm : z - a ∈ vectorSpan ℝ (Z q) := by
      rw [heq, full_direction_b hP]
      trivial
    have hh := affine_constant_direction_b
      (F := Z q) (φ := q) (fun _ hp => hp.2) hm
    change q.linear (z - a) = 0 at hh
    rw [affine_difference_b] at hh
    linarith
  | succ k ih =>
    intro q hq hqa hqz hd
    have hsub : Z q ⊆ P := fun _ hp => hp.1
    have hne : (Z q).Nonempty := ⟨a, ha, hqa⟩
    have hlt : affineDim (Z q) < affineDim P := by
      have hs : vectorSpan ℝ (Z q) < vectorSpan ℝ P := by
        refine lt_of_le_not_ge (vectorSpan_mono ℝ hsub) ?_
        intro h
        have hm : z - a ∈ vectorSpan ℝ P := by
          rw [full_direction_b hP]
          trivial
        have hh := affine_constant_direction_b
          (F := Z q) (φ := q) (fun _ hp => hp.2) (h hm)
        change q.linear (z - a) = 0 at hh
        rw [affine_difference_b] at hh
        linarith
      exact Submodule.finrank_lt_finrank_of_lt hs
    by_cases hd' : affineDim (Z q) + 1 = affineDim P
    · have hproper : Z q ≠ P := by
        intro he
        rw [he] at hlt
        exact lt_irrefl _ hlt
      have hB : IsFacet P (Z q) :=
        ⟨⟨hsub, hne, q, hq, rfl⟩, hproper, hd'⟩
      obtain ⟨h1, h2⟩ := hf _ hB
      exact ⟨Z q, hB, facet_slack_sign_b hP hB (f (Z q)) q
        h1 h2 hq rfl hqz⟩
    · obtain ⟨q', hq', he, hs, hdim⟩ :=
        enlarge_zero_face_b hP.1 haz q hq hne (by
          change affineDim (Z q) + 1 < affineDim P
          omega)
      have hqa' : q' a = 0 := (hs ⟨ha, hqa⟩).2
      have hqz' : q' z < 0 := by linarith
      change affineDim (Z q) < affineDim (Z q') at hdim
      exact ih q' hq' hqa' hqz' (by omega)

private lemma facet_membership_b {n : ℕ}
    {P : Set (SpaceB n)} (hP : IsFullDimPolytope P)
    {f : Set (SpaceB n) → SpaceB n →ᵃ[ℝ] ℝ}
    (hf : FacetSlacksB P f) (z : SpaceB n) :
    z ∈ P ↔ ∀ B, IsFacet P B → 0 ≤ f B z := by
  constructor
  · exact fun hz B hB => (hf B hB).1 z hz
  · intro h
    by_contra hz
    obtain ⟨B, hB, hneg⟩ := facet_cut_b hP hf hz
    exact (not_lt_of_ge (h B hB)) hneg

private lemma slack_line_b {n : ℕ} (f : SpaceB n →ᵃ[ℝ] ℝ)
    (x y : SpaceB n) (t : ℝ) :
    f (x + t • (y - x)) = f x + t * (f y - f x) := by
  have hh := affine_difference_b f (x + t • (y - x)) x
  rw [add_sub_cancel_left, map_smul, smul_eq_mul, affine_difference_b] at hh
  linarith

private lemma decreasing_facet_b {n : ℕ}
    {P : Set (SpaceB n)} (hP : IsFullDimPolytope P)
    {f : Set (SpaceB n) → SpaceB n →ᵃ[ℝ] ℝ}
    (hf : FacetSlacksB P f)
    {x z : SpaceB n} (hx : x ∈ P) (hz : z ∈ P) (hne : z ≠ x) :
    ∃ B, IsFacet P B ∧ f B z < f B x := by
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ x i := by
    by_contra! h
    exact hne (funext h)
  let l : SpaceB n →ₗ[ℝ] ℝ :=
    (z i - x i) • (LinearMap.proj i : SpaceB n →ₗ[ℝ] ℝ)
  have hlt : l x < l z := by
    change (z i - x i) * x i < (z i - x i) * z i
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hi)]
  have hc : IsCompact P := by
    obtain ⟨S, hS⟩ := hP.1
    rw [hS]
    exact S.finite_toSet.isCompact_convexHull ℝ
  obtain ⟨w, hw, hmax⟩ := hc.exists_isMaxOn ⟨x, hx⟩
    l.continuous_of_finiteDimensional.continuousOn
  let t := (l w - l x + 1) / (l z - l x)
  have hden := sub_pos.mpr hlt
  have ht : 0 < t := div_pos (by linarith [show l x ≤ l w from hmax hx]) hden
  have hout : x + t • (z - x) ∉ P := by
    intro hm
    have hh : l (x + t • (z - x)) ≤ l w := hmax hm
    rw [map_add, map_smul, smul_eq_mul, map_sub] at hh
    have he : t * (l z - l x) = l w - l x + 1 :=
      div_mul_cancel₀ _ hden.ne'
    linarith
  obtain ⟨B, hB, hneg⟩ := facet_cut_b hP hf hout
  refine ⟨B, hB, ?_⟩
  rw [slack_line_b] at hneg
  by_contra! h
  exact (not_lt_of_ge (add_nonneg ((hf B hB).1 x hx)
    (mul_nonneg ht.le (sub_nonneg.mpr h)))) hneg

private def facetPyramidB {n : ℕ} (B : Set (SpaceB n))
    (x : SpaceB n) : Set (SpaceB n) :=
  {z | x ∉ B ∧ ∃ y ∈ B, ∃ t ∈ Set.Icc (0 : ℝ) 1,
    z = x + t • (y - x)}

private lemma pyramid_subset_b {n : ℕ}
    {P B : Set (SpaceB n)} (hP : IsPolytope P)
    (hB : IsFacet P B) {x : SpaceB n} (hx : x ∈ P) :
    facetPyramidB B x ⊆ P := by
  have hc : Convex ℝ P := by
    obtain ⟨S, hS⟩ := hP
    rw [hS]
    exact convex_convexHull ℝ _
  rintro z ⟨_, y, hy, t, ht, rfl⟩
  have hh := hc hx (hB.1.1 hy) (sub_nonneg.mpr ht.2) ht.1 (by ring)
  convert hh using 1
  module

private lemma pyramid_compact_b {n : ℕ}
    {P B : Set (SpaceB n)} (hP : IsPolytope P)
    (hB : IsFacet P B) (x : SpaceB n) :
    IsCompact (facetPyramidB B x) := by
  by_cases hx : x ∈ B
  · have he : facetPyramidB B x = ∅ := by
      ext z
      simp [facetPyramidB, hx]
    rw [he]
    exact isCompact_empty
  obtain ⟨S, hS⟩ := hP
  have hc : IsCompact P := by
    rw [hS]
    exact S.finite_toSet.isCompact_convexHull ℝ
  obtain ⟨f, _, he⟩ := hB.1.2.2
  have hcont : Continuous f := by
    have heval : ⇑f = fun p => f.linear p + f 0 := by
      funext p
      simpa only [vadd_eq_add, add_zero] using f.map_vadd (0 : SpaceB n) p
    rw [heval]
    exact f.linear.continuous_of_finiteDimensional.add continuous_const
  have hcB : IsCompact B := by
    rw [he]
    exact hc.inter_right (isClosed_eq hcont continuous_const)
  let g : SpaceB n × ℝ → SpaceB n := fun p => x + p.2 • (p.1 - x)
  have hg : Continuous g := by
    unfold g
    fun_prop
  have him : facetPyramidB B x = g '' (B ×ˢ Set.Icc (0 : ℝ) 1) := by
    ext z
    constructor
    · rintro ⟨_, y, hy, t, ht, rfl⟩
      exact ⟨(y, t), ⟨hy, ht⟩, rfl⟩
    · rintro ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
      exact ⟨hx, y, hy, t, ht, rfl⟩
  rw [him]
  exact (hcB.prod isCompact_Icc).image hg

set_option maxHeartbeats 800000 in
private lemma pyramid_cover_point_b {n : ℕ} (hn : 1 ≤ n)
    {P : Set (SpaceB n)} (hP : IsFullDimPolytope P)
    {f : Set (SpaceB n) → SpaceB n →ᵃ[ℝ] ℝ}
    (hf : FacetSlacksB P f)
    (F : Finset (Set (SpaceB n))) (hF : ∀ B, B ∈ F ↔ IsFacet P B)
    {x z : SpaceB n} (hx : x ∈ P) (hz : z ∈ P) :
    ∃ B ∈ F, z ∈ facetPyramidB B x := by
  by_cases hzx : z = x
  · subst z
    have hex : ∃ y ∈ P, y ≠ x := by
      by_contra! h
      have he : P = {x} :=
        Set.Subset.antisymm (fun y hy => h y hy)
          (Set.singleton_subset_iff.mpr hx)
      have hd := full_dimension_b hP
      rw [he, affineDim, vectorSpan_singleton] at hd
      simp at hd
      omega
    obtain ⟨y, hy, hyx⟩ := hex
    obtain ⟨B, hB, hlt⟩ := decreasing_facet_b hP hf hx hy hyx
    have hxb : x ∉ B := by
      intro h
      rw [facet_slack_zero_b hf hB h] at hlt
      exact (not_lt_of_ge ((hf B hB).1 y hy)) hlt
    obtain ⟨b, hb⟩ := hB.1.2.1
    exact ⟨B, (hF B).mpr hB, hxb, b, hb, 0, by simp, by simp⟩
  obtain ⟨C, hC, hlt⟩ := decreasing_facet_b hP hf hx hz hzx
  have hCx : 0 < f C x := lt_of_le_of_lt ((hf C hC).1 z hz) hlt
  let T := F.filter (fun B => 0 < f B x)
  have hCT : C ∈ T := Finset.mem_filter.mpr ⟨(hF C).mpr hC, hCx⟩
  obtain ⟨B, hBT, hmin⟩ := Finset.exists_min_image T
    (fun D => f D z / f D x) ⟨C, hCT⟩
  obtain ⟨hBF, hBx⟩ := Finset.mem_filter.mp hBT
  have hB := (hF B).mp hBF
  let r := f B z / f B x
  have hr0 : 0 ≤ r := div_nonneg ((hf B hB).1 z hz) hBx.le
  have hr1 : r < 1 :=
    lt_of_le_of_lt (hmin C hCT) ((div_lt_one hCx).mpr hlt)
  have hpos : 0 < 1 - r := sub_pos.mpr hr1
  let y := x + (1 - r)⁻¹ • (z - x)
  have heval (D : Set (SpaceB n)) :
      (1 - r) * f D y = f D z - r * f D x := by
    unfold y
    rw [slack_line_b, mul_add, ← mul_assoc,
      mul_inv_cancel₀ hpos.ne', one_mul]
    ring
  have hy : y ∈ P := by
    apply (facet_membership_b hP hf y).mpr
    intro D hD
    apply nonneg_of_mul_nonneg_right _ hpos
    rw [heval]
    apply sub_nonneg.mpr
    rcases ((hf D hD).1 x hx).eq_or_lt with hzero | hDx
    · rw [← hzero, mul_zero]
      exact (hf D hD).1 z hz
    · have hDT : D ∈ T :=
        Finset.mem_filter.mpr ⟨(hF D).mpr hD, hDx⟩
      exact (le_div_iff₀ hDx).mp (hmin D hDT)
  have hyB : y ∈ B := by
    rw [(hf B hB).2]
    refine ⟨hy, ?_⟩
    have hh := heval B
    have hr : r * f B x = f B z := div_mul_cancel₀ _ hBx.ne'
    rw [hr, sub_self] at hh
    exact (mul_eq_zero.mp hh).resolve_left hpos.ne'
  have hxb : x ∉ B := fun h => hBx.ne' (facet_slack_zero_b hf hB h)
  refine ⟨B, hBF, hxb, y, hyB, 1 - r,
    ⟨hpos.le, by linarith⟩, ?_⟩
  unfold y
  rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  abel

private lemma affine_zero_null_b {n : ℕ}
    (g : SpaceB n →ᵃ[ℝ] ℝ) {x w : SpaceB n}
    (hx : g x = 0) (hw : g w ≠ 0) :
    volume {p | g p = 0} = 0 := by
  let K := LinearMap.ker g.linear
  have hproper : K ≠ ⊤ := by
    intro he
    have hm : w - x ∈ K := by rw [he]; trivial
    change g.linear (w - x) = 0 at hm
    rw [affine_difference_b, hx, sub_zero] at hm
    exact hw hm
  have hnull : volume (K : Set (SpaceB n)) = 0 := by
    first
      | exact Measure.addHaar_submodule volume K hproper
      | exact Measure.addHaar_submodule volume hproper
      | exact addHaar_submodule volume K hproper
      | exact addHaar_submodule volume hproper
  have he : {p | g p = 0} =
      (fun p => -x + p) ⁻¹' (K : Set (SpaceB n)) := by
    ext p
    change g p = 0 ↔ g.linear (-x + p) = 0
    rw [show -x + p = p - x by abel, affine_difference_b, hx, sub_zero]
  rw [he, translate_volume_b, hnull]

private lemma pyramid_overlap_null_b {n : ℕ}
    {P B C : Set (SpaceB n)}
    {f : Set (SpaceB n) → SpaceB n →ᵃ[ℝ] ℝ}
    (hf : FacetSlacksB P f)
    (hB : IsFacet P B) (hC : IsFacet P C) (hne : B ≠ C)
    {x : SpaceB n} (hx : x ∈ P) :
    volume (facetPyramidB B x ∩ facetPyramidB C x) = 0 := by
  by_cases hxb : x ∈ B
  · have he : facetPyramidB B x = ∅ := by
      ext p
      simp [facetPyramidB, hxb]
    simp [he]
  by_cases hxc : x ∈ C
  · have he : facetPyramidB C x = ∅ := by
      ext p
      simp [facetPyramidB, hxc]
    simp [he]
  have hBx := facet_slack_positive_b hf hB hx hxb
  have hCx := facet_slack_positive_b hf hC hx hxc
  let g : SpaceB n →ᵃ[ℝ] ℝ := f B x • f C - f C x • f B
  have hg (p : SpaceB n) :
      g p = f B x * f C p - f C x * f B p := rfl
  have hgx : g x = 0 := by rw [hg]; ring
  obtain ⟨w, hw, hwC⟩ := facet_not_subset_b hB hC hne
  have hgw : g w ≠ 0 := by
    rw [hg, facet_slack_zero_b hf hB hw, mul_zero, sub_zero]
    exact (mul_pos hBx (facet_slack_positive_b hf hC (hB.1.1 hw) hwC)).ne'
  apply measure_mono_null _ (affine_zero_null_b g hgx hgw)
  rintro z ⟨⟨_, b, hb, s, hs, hzb⟩, ⟨_, c, hc, t, ht, hzc⟩⟩
  have hgb : 0 ≤ g b := by
    rw [hg, facet_slack_zero_b hf hB hb, mul_zero, sub_zero]
    exact mul_nonneg hBx.le ((hf C hC).1 b (hB.1.1 hb))
  have hgc : g c ≤ 0 := by
    rw [hg, facet_slack_zero_b hf hC hc, mul_zero, zero_sub]
    exact neg_nonpos.mpr (mul_nonneg hCx.le ((hf B hB).1 c (hC.1.1 hc)))
  change g z = 0
  apply le_antisymm
  · rw [hzc, slack_line_b, hgx, sub_zero, zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos ht.1 hgc
  · rw [hzb, slack_line_b, hgx, sub_zero, zero_add]
    exact mul_nonneg hs.1 hgb

private lemma pyramid_sum_b {n : ℕ}
    {P : Set (SpaceB n)} (hP : IsPolytope P)
    {f : Set (SpaceB n) → SpaceB n →ᵃ[ℝ] ℝ}
    (hf : FacetSlacksB P f)
    {x : SpaceB n} (hx : x ∈ P)
    (F : Finset (Set (SpaceB n)))
    (hF : ∀ B ∈ F, IsFacet P B) :
    volume.real {z | ∃ B ∈ F, z ∈ facetPyramidB B x} =
      ∑ B ∈ F, volume.real (facetPyramidB B x) := by
  let U := fun S : Finset (Set (SpaceB n)) =>
    {z | ∃ B ∈ S, z ∈ facetPyramidB B x}
  have he (B : Set (SpaceB n)) (S : Finset (Set (SpaceB n))) :
      U (insert B S) = U S ∪ facetPyramidB B x := by
    ext z
    simp only [U, Set.mem_setOf_eq, Finset.mem_insert, Set.mem_union]
    constructor
    · rintro ⟨D, hD | hD, hz⟩
      · subst D
        exact Or.inr hz
      · exact Or.inl ⟨D, hD, hz⟩
    · rintro (⟨D, hD, hz⟩ | hz)
      · exact ⟨D, Or.inr hD, hz⟩
      · exact ⟨B, Or.inl rfl, hz⟩
  have hempty : U ∅ = ∅ := by ext z; simp [U]
  have hnull (B : Set (SpaceB n)) (hB : IsFacet P B)
      (S : Finset (Set (SpaceB n))) (hBS : B ∉ S)
      (hS : ∀ C ∈ S, IsFacet P C) :
      volume (U S ∩ facetPyramidB B x) = 0 := by
    induction S using Finset.induction_on with
    | empty => simp [hempty]
    | @insert C S hCS ih =>
      have hBC : B ≠ C := fun h => hBS (by simp [h])
      have hBS' : B ∉ S := fun h => hBS (Finset.mem_insert_of_mem h)
      have hC := hS C (Finset.mem_insert_self _ _)
      have hS' : ∀ D ∈ S, IsFacet P D :=
        fun D hD => hS D (Finset.mem_insert_of_mem hD)
      rw [he, Set.union_inter_distrib_right]
      exact measure_union_null (ih hBS' hS')
        (pyramid_overlap_null_b hf hC hB hBC.symm hx)
  have hc : IsCompact P := by
    obtain ⟨S, hS⟩ := hP
    rw [hS]
    exact S.finite_toSet.isCompact_convexHull ℝ
  change volume.real (U F) = _
  induction F using Finset.induction_on with
  | empty => simp [hempty, Measure.real]
  | @insert B S hBS ih =>
    have hB := hF B (Finset.mem_insert_self _ _)
    have hS : ∀ C ∈ S, IsFacet P C :=
      fun C hC => hF C (Finset.mem_insert_of_mem hC)
    have hsub : U S ⊆ P := by
      rintro z ⟨C, hC, hz⟩
      exact pyramid_subset_b hP (hS C hC) hx hz
    have hfin : volume (U S) ≠ ⊤ :=
      ne_top_of_le_ne_top hc.measure_ne_top (measure_mono hsub)
    have hcomp := pyramid_compact_b hP hB x
    have hadd := measure_union_add_inter (μ := volume) (U S)
      hcomp.measurableSet
    rw [hnull B hB S hBS hS, add_zero] at hadd
    rw [he, Finset.sum_insert hBS, ← ih hS]
    simp only [Measure.real]
    rw [hadd, ENNReal.toReal_add hfin hcomp.measure_ne_top, add_comm]

private lemma pyramid_identity_b {n : ℕ} (hn : 1 ≤ n)
    {P : Set (SpaceB n)} (hP : IsFullDimPolytope P)
    {f : Set (SpaceB n) → SpaceB n →ᵃ[ℝ] ℝ}
    (hf : FacetSlacksB P f)
    (F : Finset (Set (SpaceB n))) (hF : ∀ B, B ∈ F ↔ IsFacet P B)
    {x : SpaceB n} (hx : x ∈ P) :
    volume.real P = ∑ B ∈ F, volume.real (facetPyramidB B x) := by
  have he : {z | ∃ B ∈ F, z ∈ facetPyramidB B x} = P := by
    ext z
    constructor
    · rintro ⟨B, hB, hz⟩
      exact pyramid_subset_b hP.1 ((hF B).mp hB) hx hz
    · exact fun hz => pyramid_cover_point_b hn hP hf F hF hx hz
  have hh := pyramid_sum_b hP.1 hf hx F (fun B hB => (hF B).mp hB)
  rwa [he] at hh

private structure ConeDataB {n : ℕ} (Λ : AddSubgroup (SpaceB n))
    (P A : Set (SpaceB n)) where
  I : Finset (Set (SpaceB n))
  J : Finset (Set (SpaceB n))
  memI : ∀ B, B ∈ I ↔ IsFacet P B ∧ A ⊆ B
  memJ : ∀ B, B ∈ J ↔ IsFacet P B ∧ ¬ A ⊆ B
  k : Set (SpaceB n) → SpaceB n → ℕ
  W : Set (SpaceB n) → ℝ
  H : SpaceB n →ᵃ[ℝ] ℝ
  w : ℕ
  zero : ∀ B, IsFacet P B → ∀ x ∈ P.extremePoints ℝ, k B x = 0 ↔ x ∈ B
  direction : ∀ B, IsFacet P B → ∀ x ∈ P.extremePoints ℝ,
    ∀ y ∈ P.extremePoints ℝ,
      k B x = k B y ↔ x - y ∈ vectorSpan ℝ B
  minH : (∀ y ∈ P, 0 ≤ H y) ∧ (∃ y ∈ P, H y = 0)
  posH : ∃ y ∈ P, 0 < H y
  faceH : {y ∈ P | H y = 0} = A
  height : ∀ x ∈ P.extremePoints ℝ, H x = ((∑ B ∈ I, k B x : ℕ) : ℝ)
  bound : ∀ x ∈ P.extremePoints ℝ, (∑ B ∈ I, k B x) ≤ w
  cone : ∀ x ∈ P.extremePoints ℝ,
    (n : ℝ) * normalizedLatticeVolume Λ P =
      (∑ B ∈ I, W B * (k B x : ℝ)) +
      (∑ B ∈ J, W B * (k B x : ℝ))
  model : ∀ B, IsFacet P B →
    ∃ (Γ : AddSubgroup (SpaceB (n - 1))) (Q : Set (SpaceB (n - 1))),
      IsLatticePolytope Γ Q ∧ HasNoTriangularTwoFace Q ∧
      W B = normalizedLatticeVolume Γ Q ∧
      (A ⊆ B →
        (IsParallelotope Q → 2 ≤ W B) ∧
        (∀ hm : 2 ≤ n - 1,
          IsLatticeAffineEquiv Γ Q (trapezoidPrism hm) →
          affineDim A = 1 ∧ OppositeEdgeB P A B))

private structure FacetDatumB {n : ℕ} (Λ : AddSubgroup (SpaceB n))
    (P A B : Set (SpaceB n)) (f : SpaceB n →ᵃ[ℝ] ℝ)
    (k : SpaceB n → ℕ) (W : ℝ) : Prop where
  nonneg : ∀ p ∈ P, 0 ≤ f p
  face : B = {p ∈ P | f p = 0}
  integral : ∀ x ∈ P.extremePoints ℝ, f x = (k x : ℝ)
  pyramid : ∀ x ∈ P.extremePoints ℝ,
    (n : ℝ) * normalizedLatticeVolume Λ (facetPyramidB B x) = W * (k x : ℝ)
  model :
    ∃ (Γ : AddSubgroup (SpaceB (n - 1))) (Q : Set (SpaceB (n - 1))),
      IsLatticePolytope Γ Q ∧ HasNoTriangularTwoFace Q ∧
      W = normalizedLatticeVolume Γ Q ∧
      (A ⊆ B →
        (IsParallelotope Q → 2 ≤ W) ∧
        (∀ hm : 2 ≤ n - 1,
          IsLatticeAffineEquiv Γ Q (trapezoidPrism hm) →
          affineDim A = 1 ∧ OppositeEdgeB P A B))

private lemma aff_eval_b {m k : ℕ}
    (g : SpaceB m →ᵃ[ℝ] SpaceB k) (x : SpaceB m) :
    g x = g.linear x + g 0 := by
  have h := g.map_vadd (0 : SpaceB m) x
  simpa only [vadd_eq_add, add_zero] using h

private lemma aff_eval_real_b {m : ℕ}
    (g : SpaceB m →ᵃ[ℝ] ℝ) (x : SpaceB m) :
    g x = g.linear x + g 0 := by
  have h := g.map_vadd (0 : SpaceB m) x
  simpa only [vadd_eq_add, add_zero] using h

private lemma aff_diff_b {m k : ℕ}
    (g : SpaceB m →ᵃ[ℝ] SpaceB k) (x y : SpaceB m) :
    g x - g y = g.linear (x - y) := by
  rw [aff_eval_b g x, aff_eval_b g y, map_sub]
  abel

private lemma aff_comb_b {m k : ℕ}
    (g : SpaceB m →ᵃ[ℝ] SpaceB k) (x y : SpaceB m) {a b : ℝ} (hab : a + b = 1) :
    g (a • x + b • y) = a • g x + b • g y := by
  rw [aff_eval_b g (a • x + b • y), aff_eval_b g x, aff_eval_b g y,
    map_add, map_smul, map_smul, smul_add, smul_add]
  have h0 : a • g 0 + b • g 0 = g 0 := by rw [← add_smul, hab, one_smul]
  calc a • g.linear x + b • g.linear y + g 0
      = a • g.linear x + b • g.linear y + (a • g 0 + b • g 0) := by rw [h0]
    _ = a • g.linear x + a • g 0 + (b • g.linear y + b • g 0) := by abel

private lemma aff_comb_real_b {m : ℕ}
    (g : SpaceB m →ᵃ[ℝ] ℝ) (x y : SpaceB m) {a b : ℝ} (hab : a + b = 1) :
    g (a • x + b • y) = a * g x + b * g y := by
  rw [aff_eval_real_b g (a • x + b • y), aff_eval_real_b g x, aff_eval_real_b g y,
    map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  linear_combination -(g 0) * hab

private lemma vectorSpan_aff_image_b {m k : ℕ}
    (g : SpaceB m →ᵃ[ℝ] SpaceB k) (S : Set (SpaceB m)) :
    vectorSpan ℝ (g '' S) = Submodule.map g.linear (vectorSpan ℝ S) := by
  rw [vectorSpan_def, vectorSpan_def, Submodule.map_span]
  congr 1
  ext z
  simp only [Set.mem_vsub, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x - y, ⟨x, hx, y, hy, rfl⟩, (aff_diff_b g x y).symm⟩
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨g x, ⟨x, hx, rfl⟩, g y, ⟨y, hy, rfl⟩, aff_diff_b g x y⟩

private lemma finrank_map_left_inv_b {m k : ℕ}
    (S : Submodule ℝ (SpaceB m))
    (L : SpaceB m →ₗ[ℝ] SpaceB k) (R : SpaceB k →ₗ[ℝ] SpaceB m)
    (hLR : ∀ x ∈ S, R (L x) = x) :
    Module.finrank ℝ (Submodule.map L S) = Module.finrank ℝ S := by
  let e : S ≃ₗ[ℝ] Submodule.map L S :=
    { toFun := fun x => ⟨L x.1, Submodule.mem_map_of_mem x.2⟩
      invFun := fun y =>
        ⟨R y.1, by
          obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.mp y.2
          rw [← hxy, hLR x hx]
          exact hx⟩
      map_add' := fun a b => Subtype.ext (map_add L a.1 b.1)
      map_smul' := fun c a => Subtype.ext (map_smul L c a.1)
      left_inv := fun x => Subtype.ext (hLR x.1 x.2)
      right_inv := fun y => Subtype.ext (by
        obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.mp y.2
        change L (R y.1) = y.1
        rw [← hxy, hLR x hx]) }
  exact e.finrank_eq.symm

private lemma cube_face_structure_b {m : ℕ} {C : Set (SpaceB m)}
    (hC : IsFace (unitCube m) C) :
    IsCentrallySymmetric C ∧
    (affineDim C = 1 → ∀ p ∈ C.extremePoints ℝ, ∀ q ∈ C.extremePoints ℝ,
      p ≠ q → ∃ j : Fin m, p - q = Pi.single j (1 : ℝ) ∨ p - q = -Pi.single j (1 : ℝ)) := by
  obtain ⟨hsub, hne, ψ, hψ0, hψeq⟩ := hC
  let d : Fin m → ℝ := fun i => ψ.linear (Pi.single i (1 : ℝ))
  have hlin_eval (x : SpaceB m) :
      ψ.linear x = ∑ i : Fin m, x i * d i := by
    have hx : x = ∑ i : Fin m, x i • (Pi.single i (1 : ℝ) : SpaceB m) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
  have hψ_diff (x y : SpaceB m) :
      ψ x - ψ y = ∑ i : Fin m, (x i - y i) * d i := by
    rw [← affine_difference_b, hlin_eval]
    rfl
  have hpos_zero (i : Fin m) (hi : 0 < d i) (z : SpaceB m) (hz : z ∈ C) : z i = 0 := by
    have hzCube : z ∈ unitCube m := hsub hz
    have hψz : ψ z = 0 := by rw [hψeq] at hz; exact hz.2
    let z' : SpaceB m := z - (z i) • Pi.single i (1 : ℝ)
    have hz' : z' ∈ unitCube m := by
      intro k
      by_cases hk : k = i
      · subst hk; simp [z']
      · simp [z', Pi.single_apply, hk, hzCube k]
    have h0 : 0 ≤ ψ z' := hψ0 z' hz'
    have hdif : ψ z' - ψ z = -(z i) * d i := by
      rw [hψ_diff]
      have : ∀ k : Fin m, (z' k - z k) * d k =
          if k = i then -(z i) * d i else 0 := by
        intro k
        by_cases hk : k = i
        · subst hk; simp [z']
        · simp [z', Pi.single_apply, hk]
      simp [this]
    have hzi0 : 0 ≤ z i := (hzCube i).1
    nlinarith
  have hneg_one (i : Fin m) (hi : d i < 0) (z : SpaceB m) (hz : z ∈ C) : z i = 1 := by
    have hzCube : z ∈ unitCube m := hsub hz
    have hψz : ψ z = 0 := by rw [hψeq] at hz; exact hz.2
    let z' : SpaceB m := z + (1 - z i) • Pi.single i (1 : ℝ)
    have hz' : z' ∈ unitCube m := by
      intro k
      by_cases hk : k = i
      · subst hk; simp [z']
      · simp [z', Pi.single_apply, hk, hzCube k]
    have h0 : 0 ≤ ψ z' := hψ0 z' hz'
    have hdif : ψ z' - ψ z = (1 - z i) * d i := by
      rw [hψ_diff]
      have : ∀ k : Fin m, (z' k - z k) * d k =
          if k = i then (1 - z i) * d i else 0 := by
        intro k
        by_cases hk : k = i
        · subst hk; simp [z']
        · simp [z', Pi.single_apply, hk]
      simp [this]
    have hzi1 : z i ≤ 1 := (hzCube i).2
    nlinarith
  constructor
  · let c : SpaceB m := fun i =>
      if 0 < d i then 0 else if d i < 0 then 1 else (1 / 2 : ℝ)
    refine ⟨c, fun z => ?_⟩
    have hstep (w : SpaceB m) (hw : w ∈ C) : (2 : ℝ) • c - w ∈ C := by
      have hwCube : w ∈ unitCube m := hsub hw
      have hψw : ψ w = 0 := by rw [hψeq] at hw; exact hw.2
      rw [hψeq]
      refine ⟨?_, ?_⟩
      · intro i
        change 2 * c i - w i ∈ Set.Icc (0 : ℝ) 1
        by_cases h1 : 0 < d i
        · rw [hpos_zero i h1 w hw]; simp [c, h1]
        · by_cases h2 : d i < 0
          · rw [hneg_one i h2 w hw]; simp [c, h1, h2]; norm_num
          · simp only [c, h1, h2, ↓reduceIte]
            have := hwCube i
            constructor <;> linarith [this.1, this.2]
      · have hdif : ψ ((2 : ℝ) • c - w) - ψ w = 0 := by
          rw [hψ_diff]
          apply Finset.sum_eq_zero
          intro i _
          change (2 * c i - w i - w i) * d i = 0
          by_cases h1 : 0 < d i
          · rw [hpos_zero i h1 w hw]; simp [c, h1]
          · by_cases h2 : d i < 0
            · rw [hneg_one i h2 w hw]; simp only [c, h1, h2, ↓reduceIte]; ring
            · have hdi0 : d i = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
              simp [hdi0]
        linarith
    constructor
    · intro h
      have h2 := hstep _ h
      have heq : (2 : ℝ) • c - ((2 : ℝ) • c - z) = z := by abel
      rwa [heq] at h2
    · exact hstep z
  · intro hdim p hp q hq hpq
    have hbin (x : SpaceB m) (hx : x ∈ C.extremePoints ℝ) (i : Fin m) :
        x i = 0 ∨ x i = 1 := by
      have hxCube := hsub hx.1
      by_contra h
      push_neg at h
      have h0 : 0 < x i := lt_of_le_of_ne (hxCube i).1 (Ne.symm h.1)
      have h1 : x i < 1 := lt_of_le_of_ne (hxCube i).2 h.2
      have hdi0 : d i = 0 := by
        by_contra hne'
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · exact h.2 (hneg_one i hlt x hx.1)
        · exact h.1 (hpos_zero i hgt x hx.1)
      let ε : ℝ := min (x i) (1 - x i) / 2
      have hε : 0 < ε := by positivity
      have hε_le1 : ε ≤ 1 - x i := by
        have := min_le_right (x i) (1 - x i); dsimp [ε]; linarith
      have hε_le0 : ε ≤ x i := by
        have := min_le_left (x i) (1 - x i); dsimp [ε]; linarith
      let u : SpaceB m := x + ε • Pi.single i (1 : ℝ)
      let v : SpaceB m := x - ε • Pi.single i (1 : ℝ)
      have huC : u ∈ C := by
        rw [hψeq]; refine ⟨?_, ?_⟩
        · intro k
          by_cases hk : k = i
          · subst hk; simp only [u, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
              smul_eq_mul, mul_one, Set.mem_Icc]
            constructor <;> linarith
          · simp [u, Pi.single_apply, hk, hxCube k]
        · have hψx : ψ x = 0 := by rw [hψeq] at hx; exact hx.1.2
          have hdif : ψ u - ψ x = 0 := by
            rw [hψ_diff]
            apply Finset.sum_eq_zero; intro k _
            by_cases hk : k = i
            · subst hk; simp [hdi0]
            · simp [u, Pi.single_apply, hk]
          linarith
      have hvC : v ∈ C := by
        rw [hψeq]; refine ⟨?_, ?_⟩
        · intro k
          by_cases hk : k = i
          · subst hk; simp only [v, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same,
              smul_eq_mul, mul_one, Set.mem_Icc]
            constructor <;> linarith
          · simp [v, Pi.single_apply, hk, hxCube k]
        · have hψx : ψ x = 0 := by rw [hψeq] at hx; exact hx.1.2
          have hdif : ψ v - ψ x = 0 := by
            rw [hψ_diff]
            apply Finset.sum_eq_zero; intro k _
            by_cases hk : k = i
            · subst hk; simp [hdi0]
            · simp [v, Pi.single_apply, hk]
          linarith
      have hmid : x ∈ openSegment ℝ u v := by
        refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
        ext k; simp only [u, v, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hxu : u = x := hx.2 huC hvC hmid
      have h0' : ε = 0 := by
        have := congrFun hxu i
        simp [u] at this
        exact this
      exact hε.ne' h0'
    let S : Finset (Fin m) := Finset.univ.filter fun i => d i = 0
    have hcard : S.card ≤ 1 := by
      by_contra hbig
      have h2 : 1 < S.card := by omega
      obtain ⟨j₁, hj₁, j₂, hj₂, hj12⟩ := Finset.one_lt_card.mp h2
      obtain ⟨z₀, hz₀⟩ := hne
      have hψz₀ : ψ z₀ = 0 := by rw [hψeq] at hz₀; exact hz₀.2
      let w₀ : SpaceB m := fun i => if i ∈ S then 0 else z₀ i
      let w₁ : SpaceB m := w₀ + Pi.single j₁ (1 : ℝ)
      let w₂ : SpaceB m := w₀ + Pi.single j₂ (1 : ℝ)
      have hmemC (w : SpaceB m) (hwCube : w ∈ unitCube m)
          (hfix : ∀ i, i ∉ S → w i = z₀ i) : w ∈ C := by
        rw [hψeq]; refine ⟨hwCube, ?_⟩
        have hdif : ψ w - ψ z₀ = 0 := by
          rw [hψ_diff]
          apply Finset.sum_eq_zero; intro i _
          by_cases hi : i ∈ S
          · have hdi0 : d i = 0 := (Finset.mem_filter.mp hi).2
            simp [hdi0]
          · rw [hfix i hi, sub_self, zero_mul]
        linarith
      have hw₀ : w₀ ∈ C := hmemC w₀ (fun i => by
        by_cases hi : i ∈ S
        · simp [w₀, hi]
        · simp [w₀, hi, hsub hz₀ i]) (fun i hi => by simp [w₀, hi])
      have hw₁ : w₁ ∈ C := hmemC w₁ (fun i => by
        by_cases hji : i = j₁
        · subst hji; simp [w₁, w₀, hj₁]
        · by_cases hi : i ∈ S
          · simp [w₁, w₀, hi, Pi.single_apply, hji]
          · simp [w₁, w₀, hi, Pi.single_apply, hji, hsub hz₀ i])
        (fun i hi => by
          have hji : i ≠ j₁ := fun h => hi (h ▸ hj₁)
          simp [w₁, w₀, hi, Pi.single_apply, hji])
      have hw₂ : w₂ ∈ C := hmemC w₂ (fun i => by
        by_cases hji : i = j₂
        · subst hji; simp [w₂, w₀, hj₂]
        · by_cases hi : i ∈ S
          · simp [w₂, w₀, hi, Pi.single_apply, hji]
          · simp [w₂, w₀, hi, Pi.single_apply, hji, hsub hz₀ i])
        (fun i hi => by
          have hji : i ≠ j₂ := fun h => hi (h ▸ hj₂)
          simp [w₂, w₀, hi, Pi.single_apply, hji])
      let e1 : SpaceB m := Pi.single j₁ (1 : ℝ)
      let e2 : SpaceB m := Pi.single j₂ (1 : ℝ)
      have he1 : e1 ∈ vectorSpan ℝ C := by
        have : e1 = w₁ - w₀ := by ext i; simp [e1, w₁]
        rw [this]; exact vsub_mem_vectorSpan ℝ hw₁ hw₀
      have he2 : e2 ∈ vectorSpan ℝ C := by
        have : e2 = w₂ - w₀ := by ext i; simp [e2, w₂]
        rw [this]; exact vsub_mem_vectorSpan ℝ hw₂ hw₀
      let v : Fin 2 → vectorSpan ℝ C := ![⟨e1, he1⟩, ⟨e2, he2⟩]
      have hli : LinearIndependent ℝ v := by
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        have hv : g 0 • e1 + g 1 • e2 = 0 := by
          have := congrArg Subtype.val hg
          simpa [v, Fin.sum_univ_two] using this
        fin_cases i
        · have := congrFun hv j₁
          simp [e1, e2, Pi.single_apply, hj12] at this
          exact this
        · have := congrFun hv j₂
          simp [e1, e2, Pi.single_apply, hj12.symm] at this
          exact this
      have h2le : 2 ≤ affineDim C := by
        unfold affineDim
        simpa using hli.fintype_card_le_finrank
      omega
    have hdiff : ∃ j : Fin m, p j ≠ q j := by
      by_contra! h; exact hpq (funext h)
    obtain ⟨j, hj⟩ := hdiff
    have hjS : j ∈ S := by
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hne'
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · exact hj ((hneg_one j hlt p hp.1).trans (hneg_one j hlt q hq.1).symm)
      · exact hj ((hpos_zero j hgt p hp.1).trans (hpos_zero j hgt q hq.1).symm)
    have hother : ∀ i : Fin m, i ≠ j → p i = q i := by
      intro i hij
      have hiS : i ∉ S := by
        intro hiS
        have h2 : 1 < S.card := Finset.one_lt_card.mpr ⟨i, hiS, j, hjS, hij⟩
        omega
      have hdi : d i ≠ 0 := by
        intro h0; exact hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
      rcases lt_or_gt_of_ne hdi with hlt | hgt
      · exact (hneg_one i hlt p hp.1).trans (hneg_one i hlt q hq.1).symm
      · exact (hpos_zero i hgt p hp.1).trans (hpos_zero i hgt q hq.1).symm
    refine ⟨j, ?_⟩
    rcases hbin p hp j with hp0 | hp1 <;> rcases hbin q hq j with hq0 | hq1
    · exact (hj (hp0.trans hq0.symm)).elim
    · right; ext i
      by_cases hi : i = j
      · subst hi; simp [hp0, hq1]
      · simp [hother i hi, Pi.single_apply, hi]
    · left; ext i
      by_cases hi : i = j
      · subst hi; simp [hp1, hq0]
      · simp [hother i hi, Pi.single_apply, hi]
    · exact (hj (hp1.trans hq1.symm)).elim

private lemma even_column_det_b {m : ℕ}
    (G : SpaceB m ≃ₗ[ℝ] SpaceB m)
    (hG : ∀ i, G (Pi.basisFun ℝ (Fin m) i) ∈ integerLattice m)
    (j : Fin m) (w : SpaceB m) (hw : w ∈ integerLattice m)
    (hj : G (Pi.basisFun ℝ (Fin m) j) = (2 : ℝ) • w ∨
      G (Pi.basisFun ℝ (Fin m) j) = -(2 : ℝ) • w) :
    (2 : ℝ) ≤ |LinearMap.det G.toLinearMap| := by
  let scale : SpaceB m →ₗ[ℝ] SpaceB m :=
    LinearMap.pi fun i =>
      if i = j then ((1 / 2 : ℝ) • LinearMap.proj i) else LinearMap.proj i
  let G' : SpaceB m →ₗ[ℝ] SpaceB m := G.toLinearMap.comp scale
  have hscale_det : LinearMap.det scale = (1 / 2 : ℝ) := by
    let b := Pi.basisFun ℝ (Fin m)
    rw [← LinearMap.det_toMatrix b]
    have hdiag : LinearMap.toMatrix b b scale =
        Matrix.diagonal (fun i : Fin m => if i = j then (1 / 2 : ℝ) else 1) := by
      ext r c
      rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
      simp only [b, Pi.basisFun_repr, scale, LinearMap.pi_apply]
      by_cases hrc : r = c
      · subst hrc; by_cases hrj : r = j <;> simp [Pi.basisFun_apply, hrj]
      · by_cases hrj : r = j <;> simp [Pi.basisFun_apply, Pi.single_apply, hrc, hrj]
    rw [hdiag, Matrix.det_diagonal, Finset.prod_ite_eq']
    simp
  have hG'_det : LinearMap.det G' = LinearMap.det G.toLinearMap * (1 / 2 : ℝ) := by
    rw [show G' = G.toLinearMap.comp scale from rfl, LinearMap.det_comp, hscale_det]
  have hG'_int : ∀ i, G' (Pi.basisFun ℝ (Fin m) i) ∈ integerLattice m := by
    intro i
    by_cases hi : i = j
    · subst hi
      have hsc : scale (Pi.basisFun ℝ (Fin m) i) =
          (1 / 2 : ℝ) • Pi.basisFun ℝ (Fin m) i := by
        ext k
        by_cases hk : k = i
        · subst hk; simp [scale, Pi.basisFun_apply]
        · simp [scale, Pi.basisFun_apply, Pi.single_apply, hk]
      change G (scale (Pi.basisFun ℝ (Fin m) i)) ∈ integerLattice m
      rw [hsc, map_smul]
      rcases hj with hpos | hneg
      · rw [hpos, smul_smul]; norm_num; exact hw
      · rw [hneg, smul_smul]; norm_num; exact hw
    · have hsc : scale (Pi.basisFun ℝ (Fin m) i) = Pi.basisFun ℝ (Fin m) i := by
        ext k
        by_cases hk : k = j
        · subst hk; simp [scale, Pi.basisFun_apply, Pi.single_apply, hi, Ne.symm hi]
        · simp [scale, hk]
      change G (scale (Pi.basisFun ℝ (Fin m) i)) ∈ integerLattice m
      rw [hsc]
      exact hG i
  choose k hk using fun i r => hG'_int i r
  let M : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun r c => k c r
  have hmat : LinearMap.toMatrix (Pi.basisFun ℝ (Fin m)) (Pi.basisFun ℝ (Fin m)) G' =
      M.map (Int.castRingHom ℝ) := by
    ext r c
    rw [LinearMap.toMatrix_apply, Matrix.map_apply]
    change G' (Pi.basisFun ℝ (Fin m) c) r = (k c r : ℝ)
    exact hk c r
  have hdet_int : LinearMap.det G' = ((M.det : ℤ) : ℝ) := by
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin m)), hmat]
    exact (RingHom.map_det (Int.castRingHom ℝ) M).symm
  have hGdet : LinearMap.det G.toLinearMap = ((2 * M.det : ℤ) : ℝ) := by
    rw [Int.cast_mul, Int.cast_ofNat]
    linarith [hG'_det, hdet_int]
  have hne : LinearMap.det G.toLinearMap ≠ 0 := linear_det_ne_zero_b G
  have hMne : M.det ≠ 0 := by
    intro h0; apply hne; rw [hGdet, h0, mul_zero, Int.cast_zero]
  have h1le : (1 : ℤ) ≤ |M.det| := Int.one_le_abs hMne
  have h2le : (2 : ℤ) ≤ |2 * M.det| := by
    rw [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)]; omega
  rw [hGdet, ← Int.cast_abs]
  exact_mod_cast h2le

private lemma facet_datum_exists_b {n : ℕ} (hn : 3 ≤ n)
    {Λ : AddSubgroup (SpaceB n)} {P A B : Set (SpaceB n)}
    (hP : IsLatticePolytope Λ P) (hnt : HasNoTriangularTwoFace P)
    (hA : DistinguishedB Λ P A) (hB : IsFacet P B) :
    ∃ (f : SpaceB n →ᵃ[ℝ] ℝ) (k : SpaceB n → ℕ) (W : ℝ),
      FacetDatumB Λ P A B f k W := by
  obtain ⟨f, W, Γ, fc, rc, hf0, hB_eq, hint, hpyr_hull, hrc, hfc_lat, hrc_lat,
    hQ, hntQ, hW_eq⟩ := lattice_facet_datum_export (by omega : 2 ≤ n) hP hnt hB
  let k : SpaceB n → ℕ := fun x =>
    if hx : x ∈ P.extremePoints ℝ then (hint x hx).choose else 0
  have hk (x : SpaceB n) (hx : x ∈ P.extremePoints ℝ) : f x = (k x : ℝ) := by
    simp only [k, dif_pos hx]
    exact (hint x hx).choose_spec
  have hconvB : Convex ℝ B := by
    rw [hB_eq]
    have hcP : Convex ℝ P := by
      obtain ⟨S, hS⟩ := hP.1.1; rw [hS]; exact convex_convexHull ℝ _
    rintro u ⟨huP, huf⟩ v ⟨hvP, hvf⟩ a b ha hb hab
    refine ⟨hcP huP hvP ha hb hab, ?_⟩
    rw [aff_comb_real_b f u v hab, huf, hvf]; ring
  have hpyr (x : SpaceB n) (hx : x ∈ P.extremePoints ℝ) :
      (n : ℝ) * normalizedLatticeVolume Λ (facetPyramidB B x) = W * (k x : ℝ) := by
    by_cases hxB : x ∈ B
    · have hf0x : f x = 0 := by rw [hB_eq] at hxB; exact hxB.2
      have hk0 : (k x : ℝ) = 0 := by rw [← hk x hx, hf0x]
      have hemp : facetPyramidB B x = ∅ := by
        ext z; simp [facetPyramidB, hxB]
      rw [hemp, hk0, mul_zero]
      unfold normalizedLatticeVolume Measure.real
      simp
    · have heq : facetPyramidB B x = convexHull ℝ (insert x B) := by
        apply Set.Subset.antisymm
        · rintro z ⟨_, y, hy, t, ht, rfl⟩
          have hx' : x ∈ convexHull ℝ (insert x B) :=
            subset_convexHull ℝ _ (Set.mem_insert _ _)
          have hy' : y ∈ convexHull ℝ (insert x B) :=
            subset_convexHull ℝ _ (Set.mem_insert_of_mem _ hy)
          have hmem := (convex_convexHull ℝ _) hx' hy'
            (sub_nonneg.mpr ht.2) ht.1 (by ring)
          convert hmem using 1; module
        · apply convexHull_min
          · intro z hz
            rcases hz with rfl | hzB
            · obtain ⟨y, hy⟩ := hB.1.2.1
              exact ⟨hxB, y, hy, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩
            · exact ⟨hxB, z, hzB, 1, ⟨zero_le_one, le_rfl⟩, by simp⟩
          · rintro u ⟨_, y₁, hy₁, s, hs, rfl⟩ v ⟨_, y₂, hy₂, t, ht, rfl⟩ a b ha hb hab
            refine ⟨hxB, ?_⟩
            let r := a * s + b * t
            have hr0 : 0 ≤ r := add_nonneg (mul_nonneg ha hs.1) (mul_nonneg hb ht.1)
            have hr1 : r ≤ 1 := by
              unfold r; nlinarith [mul_le_mul_of_nonneg_left hs.2 ha,
                mul_le_mul_of_nonneg_left ht.2 hb]
            rcases hr0.eq_or_lt with hr_eq | hr_pos
            · have has : a * s = 0 := by
                have := mul_nonneg hb ht.1; have := mul_nonneg ha hs.1; unfold r at hr_eq; linarith
              have hbt : b * t = 0 := by unfold r at hr_eq; linarith
              obtain ⟨y₀, hy₀⟩ := hB.1.2.1
              refine ⟨y₀, hy₀, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
              have hsum : a • (x + s • (y₁ - x)) + b • (x + t • (y₂ - x)) =
                  (a + b) • x + (a * s) • (y₁ - x) + (b * t) • (y₂ - x) := by module
              rw [hsum, hab, has, hbt]; simp
            · have hsum_w : a * s / r + b * t / r = 1 := by
                rw [← add_div]; exact div_self hr_pos.ne'
              let y' := (a * s / r) • y₁ + (b * t / r) • y₂
              have hy' : y' ∈ B := hconvB hy₁ hy₂
                (div_nonneg (mul_nonneg ha hs.1) hr0)
                (div_nonneg (mul_nonneg hb ht.1) hr0) hsum_w
              refine ⟨y', hy', r, ⟨hr0, hr1⟩, ?_⟩
              have hc1 : r * (a * s / r) = a * s := mul_div_cancel₀ _ hr_pos.ne'
              have hc2 : r * (b * t / r) = b * t := mul_div_cancel₀ _ hr_pos.ne'
              have hcomb : a • (x + s • (y₁ - x)) + b • (x + t • (y₂ - x)) =
                  (a + b) • x + (a * s) • y₁ + (b * t) • y₂ - (a * s + b * t) • x := by module
              rw [hcomb, hab, one_smul]
              change x + (a * s) • y₁ + (b * t) • y₂ - r • x =
                x + r • ((a * s / r) • y₁ + (b * t / r) • y₂ - x)
              rw [smul_sub, smul_add, smul_smul, smul_smul, hc1, hc2]
              abel
      rw [heq, ← hpyr_hull x hx.1, hk x hx, mul_comm]
  have hface_push (F : Set (SpaceB n)) (hFP : IsFace P F) (hFB : F ⊆ B) :
      IsFace (fc '' B) (fc '' F) := by
    obtain ⟨_, hneF, ψ, hψ0, hψeq⟩ := hFP
    refine ⟨Set.image_mono hFB, hneF.image fc, ψ.comp rc, ?_, ?_⟩
    · rintro _ ⟨x, hxB, rfl⟩
      change 0 ≤ ψ (rc (fc x))
      rw [hrc x hxB]
      exact hψ0 x (hB.1.1 hxB)
    · ext y
      constructor
      · rintro ⟨x, hxF, rfl⟩
        refine ⟨⟨x, hFB hxF, rfl⟩, ?_⟩
        change ψ (rc (fc x)) = 0
        rw [hrc x (hFB hxF)]
        rw [hψeq] at hxF; exact hxF.2
      · rintro ⟨⟨x, hxB, rfl⟩, h0⟩
        change ψ (rc (fc x)) = 0 at h0
        rw [hrc x hxB] at h0
        exact ⟨x, by rw [hψeq]; exact ⟨hB.1.1 hxB, h0⟩, rfl⟩
  have hface_pull (G : Set (SpaceB (n - 1))) (hG : IsFace (fc '' B) G) :
      IsFace P (rc '' G) ∧ rc '' G ⊆ B := by
    have hGB : rc '' G ⊆ B := by
      rintro _ ⟨y, hyG, rfl⟩
      obtain ⟨x, hxB, rfl⟩ := hG.1 hyG
      rwa [hrc x hxB]
    obtain ⟨hGsub, hneG, ψ, hψ0, hψeq⟩ := hG
    let φ0 : SpaceB n →ᵃ[ℝ] ℝ := ψ.comp fc
    obtain ⟨S, hS⟩ := hP.1.1
    let M : ℝ := ∑ s ∈ S, |φ0 s| / (if f s = 0 then 1 else f s)
    have hM_nn (s : SpaceB n) (hs : s ∈ S) : 0 ≤ φ0 s + M * f s := by
      have hsP : s ∈ P := by rw [hS]; exact subset_convexHull ℝ _ hs
      have hfs := hf0 s hsP
      by_cases h0 : f s = 0
      · have hsB : s ∈ B := by rw [hB_eq]; exact ⟨hsP, h0⟩
        have hφs : 0 ≤ φ0 s := hψ0 (fc s) ⟨s, hsB, rfl⟩
        rw [h0, mul_zero, add_zero]; exact hφs
      · have hfs_pos : 0 < f s := lt_of_le_of_ne hfs (Ne.symm h0)
        have hle : |φ0 s| / f s ≤ M := by
          have hterm := Finset.single_le_sum
            (f := fun t => |φ0 t| / (if f t = 0 then 1 else f t))
            (fun t _ => by
              split_ifs with ht
              · exact div_nonneg (abs_nonneg _) zero_le_one
              · exact div_nonneg (abs_nonneg _) (hf0 t (by rw [hS]; exact subset_convexHull ℝ _ ‹_›)))
            hs
          simpa [h0] using hterm
        have hmul := mul_le_mul_of_nonneg_right hle hfs_pos.le
        rw [div_mul_cancel₀ _ h0] at hmul
        linarith [neg_abs_le (φ0 s)]
    let χ : SpaceB n →ᵃ[ℝ] ℝ := φ0 + (M + 1) • f
    have hχ0 : ∀ x ∈ P, 0 ≤ χ x := by
      intro x hx
      rw [hS] at hx
      refine affine_nonnegative_hull_b (S := S) χ ?_ x hx
      intro s hs
      change 0 ≤ φ0 s + (M + 1) * f s
      have hfs := hf0 s (by rw [hS]; exact subset_convexHull ℝ _ hs)
      linarith [hM_nn s hs]
    refine ⟨⟨hGB.trans hB.1.1, hneG.image rc, χ, hχ0, ?_⟩, hGB⟩
    ext x
    constructor
    · rintro ⟨y, hyG, rfl⟩
      obtain ⟨x0, hx0B, rfl⟩ := hGsub hyG
      rw [hrc x0 hx0B]
      refine ⟨hB.1.1 hx0B, ?_⟩
      change ψ (fc x0) + (M + 1) * f x0 = 0
      have hψx : ψ (fc x0) = 0 := by rw [hψeq] at hyG; exact hyG.2
      have hfx0 : f x0 = 0 := by rw [hB_eq] at hx0B; exact hx0B.2
      rw [hψx, hfx0]; ring
    · rintro ⟨hxP, hχx⟩
      change φ0 x + (M + 1) * f x = 0 at hχx
      have hfx0 : 0 ≤ f x := hf0 x hxP
      have hM_bound : 0 ≤ φ0 x + M * f x := by
        rw [hS] at hxP
        exact affine_nonnegative_hull_b (S := S) (φ0 + M • f) (fun s hs => hM_nn s hs) x hxP
      have hfx : f x = 0 := by nlinarith
      have hxB : x ∈ B := by rw [hB_eq]; exact ⟨hxP, hfx⟩
      have hψx : ψ (fc x) = 0 := by
        change φ0 x = 0
        rw [hfx, mul_zero, add_zero] at hχx
        exact hχx
      have hfcG : fc x ∈ G := by rw [hψeq]; exact ⟨⟨x, hxB, rfl⟩, hψx⟩
      exact ⟨fc x, hfcG, hrc x hxB⟩
  refine ⟨f, k, W, hf0, hB_eq, hk, hpyr, Γ, fc '' B, hQ, hntQ, hW_eq, ?_⟩
  intro hAB
  constructor
  · intro hpar
    obtain ⟨e, he⟩ := hpar
    have hA' : IsFace (fc '' B) (fc '' A) :=
      hface_push A (distinguished_dim_b hA).1 hAB
    let C := e.symm '' (fc '' A)
    have hC_face : IsFace (unitCube (n - 1)) C := by
      obtain ⟨hsub, hne, ψ, hψ0, hψeq⟩ := hA'
      refine ⟨?_, hne.image e.symm, ψ.comp e.toAffineMap, ?_, ?_⟩
      · rintro _ ⟨y, hy, rfl⟩
        have hyQ : y ∈ e '' unitCube (n - 1) := he ▸ hsub hy
        obtain ⟨z, hz, rfl⟩ := hyQ
        simpa using hz
      · intro z hz; exact hψ0 (e z) (he ▸ ⟨z, hz, rfl⟩)
      · ext z; constructor
        · rintro ⟨y, hy, rfl⟩
          have hyQ : y ∈ e '' unitCube (n - 1) := he ▸ hsub hy
          obtain ⟨z0, hz0, rfl⟩ := hyQ
          simp only [AffineEquiv.symm_apply_apply]
          refine ⟨hz0, ?_⟩
          rw [hψeq] at hy; exact hy.2
        · rintro ⟨hz, hψz⟩
          have hez : e z ∈ fc '' A := by
            rw [hψeq]; exact ⟨he ▸ ⟨z, hz, rfl⟩, hψz⟩
          exact ⟨e z, hez, e.symm_apply_apply z⟩
    obtain ⟨hC_cs, hC_edge⟩ := cube_face_structure_b hC_face
    rcases hA with hDE | ⟨_, _, hncs, _⟩
    · obtain ⟨_, hdimA, x, hx, y, hy, hxy, v, hvΛ, hdiff⟩ := hDE
      have hdimC : affineDim C = 1 := by
        have h1 : affineDim (fc '' A) = affineDim A := by
          unfold affineDim
          rw [vectorSpan_aff_image_b fc A]
          apply finrank_map_left_inv_b (vectorSpan ℝ A) fc.linear rc.linear
          intro t ht
          induction ht using Submodule.span_induction with
          | mem z hz =>
            obtain ⟨p, hp, q, hq, rfl⟩ := hz
            change rc.linear (fc.linear (p - q)) = p - q
            rw [← aff_diff_b fc p q, ← aff_diff_b rc (fc p) (fc q),
              hrc p (hAB hp), hrc q (hAB hq)]
          | zero => simp
          | add a b _ _ ha hb => simp [map_add, ha, hb]
          | smul c a _ ha => simp [map_smul, ha]
        have h2 : affineDim C = affineDim (fc '' A) := by
          unfold affineDim C
          change Module.finrank ℝ (vectorSpan ℝ (e.symm.toAffineMap '' (fc '' A))) = _
          rw [vectorSpan_aff_image_b e.symm.toAffineMap (fc '' A)]
          exact finrank_map_left_inv_b _ e.symm.linear.toLinearMap e.linear.toLinearMap
            (fun t _ => e.linear.apply_symm_apply t)
        rw [h2, h1, hdimA]
      have hpx : e.symm (fc x) ∈ C.extremePoints ℝ := by
        refine ⟨⟨fc x, ⟨x, hx.1, rfl⟩, rfl⟩, ?_⟩
        rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩ _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩ ⟨a, b, ha, hb, hab, hcomb⟩
        have hrc_c : a • u + b • w = x := by
          have h1 := congrArg (rc.comp e.toAffineMap) hcomb
          rw [aff_comb_b (rc.comp e.toAffineMap) _ _ hab] at h1
          simp only [AffineMap.comp_apply, AffineEquiv.coe_toAffineMap,
            AffineEquiv.apply_symm_apply, hrc u (hAB hu), hrc w (hAB hw),
            hrc x (hAB hx.1)] at h1
          exact h1
        have hux : u = x := hx.2 hu hw ⟨a, b, ha, hb, hab, hrc_c⟩
        rw [hux]
      have hqy : e.symm (fc y) ∈ C.extremePoints ℝ := by
        refine ⟨⟨fc y, ⟨y, hy.1, rfl⟩, rfl⟩, ?_⟩
        rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩ _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩ ⟨a, b, ha, hb, hab, hcomb⟩
        have hrc_c : a • u + b • w = y := by
          have h1 := congrArg (rc.comp e.toAffineMap) hcomb
          rw [aff_comb_b (rc.comp e.toAffineMap) _ _ hab] at h1
          simp only [AffineMap.comp_apply, AffineEquiv.coe_toAffineMap,
            AffineEquiv.apply_symm_apply, hrc u (hAB hu), hrc w (hAB hw),
            hrc y (hAB hy.1)] at h1
          exact h1
        have huy : u = y := hy.2 hu hw ⟨a, b, ha, hb, hab, hrc_c⟩
        rw [huy]
      have hpq_ne : e.symm (fc x) ≠ e.symm (fc y) := by
        intro h
        have h1 := congrArg (fun z => rc (e z)) h
        simp only [AffineEquiv.apply_symm_apply, hrc x (hAB hx.1), hrc y (hAB hy.1)] at h1
        exact hxy h1
      obtain ⟨j, hj⟩ := hC_edge hdimC _ hpx _ hqy hpq_ne
      obtain ⟨L, hL⟩ := lattice_coordinates_b hQ.2.1
      obtain ⟨v₀, _, hv₀⟩ := hQ.2.2
      let G := e.linear.trans L
      have hzero : e 0 ∈ (e '' unitCube (n - 1)).extremePoints ℝ :=
        corner_extreme_b e (fun _ => Or.inl rfl)
      have hG : ∀ i, G (Pi.basisFun ℝ (Fin (n - 1)) i) ∈ integerLattice (n - 1) := by
        intro i
        let u := Pi.basisFun ℝ (Fin (n - 1)) i
        have hu : e u ∈ (e '' unitCube (n - 1)).extremePoints ℝ := by
          apply corner_extreme_b
          intro r; by_cases hr : r = i
          · right; simp [u, Pi.basisFun_apply, hr]
          · left; simp [u, Pi.basisFun_apply, Pi.single_apply, hr, Ne.symm hr]
        have hsub : e.linear u ∈ Γ := by
          have h := Γ.sub_mem (hv₀ _ (he ▸ hu)) (hv₀ _ (he ▸ hzero))
          have h1 : e u - v₀ - (e 0 - v₀) = e.linear u := by rw [affine_eval_b e u]; abel
          rwa [h1] at h
        change L (e.linear u) ∈ (integerLattice (n - 1) : Set (SpaceB (n - 1)))
        rw [← hL]; exact ⟨_, hsub, rfl⟩
      have hcol_j : G (Pi.basisFun ℝ (Fin (n - 1)) j) = (2 : ℝ) • L (fc.linear v) ∨
          G (Pi.basisFun ℝ (Fin (n - 1)) j) = -(2 : ℝ) • L (fc.linear v) := by
        have hfe : e.linear (e.symm (fc x) - e.symm (fc y)) = (2 : ℝ) • fc.linear v := by
          change e.toAffineMap.linear (e.symm (fc x) - e.symm (fc y)) = _
          rw [← aff_diff_b e.toAffineMap, AffineEquiv.coe_toAffineMap,
            AffineEquiv.apply_symm_apply, AffineEquiv.apply_symm_apply,
            aff_diff_b fc x y, hdiff, map_smul]
        have hb_eq : Pi.basisFun ℝ (Fin (n - 1)) j = Pi.single j (1 : ℝ) := by
          ext r; simp [Pi.basisFun_apply]
        rw [hb_eq]
        rcases hj with hpos | hneg
        · left; change L (e.linear (Pi.single j 1)) = _
          rw [← hpos, hfe, map_smul]
        · right; change L (e.linear (Pi.single j 1)) = _
          have : Pi.single j (1 : ℝ) = -(e.symm (fc x) - e.symm (fc y)) := by
            rw [hneg, neg_neg]
          rw [this, map_neg, map_neg, hfe, map_smul, neg_smul]
      have hw_int : L (fc.linear v) ∈ integerLattice (n - 1) := by
        change L (fc.linear v) ∈ (integerLattice (n - 1) : Set (SpaceB (n - 1)))
        rw [← hL]; exact ⟨fc.linear v, hfc_lat v hvΛ, rfl⟩
      have h2det := even_column_det_b G hG j (L (fc.linear v)) hw_int hcol_j
      rw [hW_eq, ← he, normalized_image_b _ L.toAffineEquiv hL, Set.image_image]
      change 2 ≤ volume.real ((e.trans L.toAffineEquiv) '' unitCube (n - 1))
      rw [affine_volume_b, unit_cube_volume_b, mul_one]
      exact h2det
    · exfalso
      apply hncs
      obtain ⟨c, hc⟩ := hC_cs
      refine ⟨rc (e c), fun x => ?_⟩
      have hstep (u : SpaceB n) (hu : u ∈ A) : (2 : ℝ) • rc (e c) - u ∈ A := by
        have h1 : e.symm (fc u) ∈ C := ⟨fc u, ⟨u, hu, rfl⟩, rfl⟩
        have h2 : (2 : ℝ) • c - e.symm (fc u) ∈ C := (hc _).2 h1
        obtain ⟨_, ⟨w, hwA, rfl⟩, hweq⟩ := h2
        let g : SpaceB (n - 1) →ᵃ[ℝ] SpaceB n := rc.comp e.toAffineMap
        have hrc_eq : g ((2 : ℝ) • c - e.symm (fc u)) = (2 : ℝ) • rc (e c) - u := by
          rw [aff_eval_b g, map_sub, map_smul]
          have hgc : g.linear c = rc (e c) - g 0 := eq_sub_of_add_eq (aff_eval_b g c).symm
          have hgu' : g (e.symm (fc u)) = u := by
            change rc (e (e.symm (fc u))) = u
            rw [AffineEquiv.apply_symm_apply, hrc u (hAB hu)]
          have hgu : g.linear (e.symm (fc u)) = u - g 0 := by
            have := aff_eval_b g (e.symm (fc u))
            rw [hgu'] at this
            exact eq_sub_of_add_eq this.symm
          rw [hgc, hgu]
          module
        have hweq' : g ((2 : ℝ) • c - e.symm (fc u)) = w := by
          change rc (e ((2 : ℝ) • c - e.symm (fc u))) = w
          rw [← hweq, AffineEquiv.apply_symm_apply, hrc w (hAB hwA)]
        rw [← hrc_eq, hweq']
        exact hwA
      constructor
      · intro h
        have h2 := hstep _ h
        have : (2 : ℝ) • rc (e c) - ((2 : ℝ) • rc (e c) - x) = x := by abel
        rwa [this] at h2
      · exact hstep x
  · intro hm htrap
    obtain ⟨φ, hφ_lat, hφ_img⟩ := htrap
    have h0lt : 0 < n - 1 := by omega
    have h1lt : 1 < n - 1 := by omega
    let i0 : Fin (n - 1) := ⟨0, h0lt⟩
    let i1 : Fin (n - 1) := ⟨1, h1lt⟩
    have hi01 : i0 ≠ i1 := by
      intro h; have hv := congrArg Fin.val h; dsimp [i0, i1] at hv; omega
    have hne0_of_ge2 : ∀ i : Fin (n - 1), 2 ≤ i.val → i ≠ i0 := fun i hi h => by
      have hv := congrArg Fin.val h; change i.val = 0 at hv; omega
    have hne1_of_ge2 : ∀ i : Fin (n - 1), 2 ≤ i.val → i ≠ i1 := fun i hi h => by
      have hv := congrArg Fin.val h; change i.val = 1 at hv; omega
    -- Step 1: Show hA must be DoubleEdgeB
    have hDE : DoubleEdgeB Λ P A := by
      rcases hA with hDE | ⟨_, _, _, hnoDE⟩
      · exact hDE
      · exfalso; apply hnoDE
        let E0'' : Set (SpaceB (n - 1)) :=
          {z ∈ trapezoidPrism hm | z i1 = 0 ∧ ∀ i : Fin (n - 1), 2 ≤ i.val → z i = 0}
        let S2_0 := Finset.univ.filter (fun i : Fin (n - 1) => 2 ≤ i.val)
        let ψ0 : SpaceB (n - 1) →ᵃ[ℝ] ℝ :=
          (LinearMap.proj i1 + ∑ i ∈ S2_0, (LinearMap.proj i : SpaceB (n - 1) →ₗ[ℝ] ℝ)).toAffineMap
        have hψ0_eval (z : SpaceB (n - 1)) :
            ψ0 z = z i1 + ∑ i ∈ S2_0, z i := by
          change (LinearMap.proj i1 z) + (∑ i ∈ S2_0, (LinearMap.proj i : SpaceB (n - 1) →ₗ[ℝ] ℝ)) z = _
          simp [LinearMap.sum_apply]
        have hE0''_face : IsFace (trapezoidPrism hm) E0'' := by
          have h0mem : (0 : SpaceB (n - 1)) ∈ E0'' := by
            refine ⟨⟨?_, fun i _ => by simp⟩, rfl, fun _ _ => rfl⟩
            rw [trapezoid_coordinates_b]; norm_num
          refine ⟨fun _ h => h.1, ⟨0, h0mem⟩, ψ0, ?_, ?_⟩
          · intro z hz
            rw [hψ0_eval]
            have hz1 : 0 ≤ z i1 := ((trapezoid_coordinates_b _ _).mp hz.1).2.1
            have hsum : 0 ≤ ∑ i ∈ S2_0, z i :=
              Finset.sum_nonneg fun i hi => (hz.2 i (Finset.mem_filter.mp hi).2).1
            linarith
          · ext z; constructor
            · rintro ⟨hz, hz1, hzrest⟩
              refine ⟨hz, ?_⟩
              rw [hψ0_eval, hz1, zero_add]
              exact Finset.sum_eq_zero fun i hi => hzrest i (Finset.mem_filter.mp hi).2
            · rintro ⟨hz, h0⟩
              rw [hψ0_eval] at h0
              have hz1 : 0 ≤ z i1 := ((trapezoid_coordinates_b _ _).mp hz.1).2.1
              have hsum : 0 ≤ ∑ i ∈ S2_0, z i :=
                Finset.sum_nonneg fun i hi => (hz.2 i (Finset.mem_filter.mp hi).2).1
              have hz1_0 : z i1 = 0 := by linarith
              have hsum_0 : ∑ i ∈ S2_0, z i = 0 := by linarith
              refine ⟨hz, hz1_0, fun i hi => ?_⟩
              exact (Finset.sum_eq_zero_iff_of_nonneg (fun j hj => (hz.2 j (Finset.mem_filter.mp hj).2).1)).mp
                hsum_0 i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
        let E0' := φ.symm '' E0''
        have hE0'_face : IsFace (fc '' B) E0' := by
          obtain ⟨hsub, hne, ψ, hψ0, hψeq⟩ := hE0''_face
          refine ⟨?_, hne.image φ.symm, ψ.comp φ.toAffineMap, ?_, ?_⟩
          · rintro _ ⟨z, hz, rfl⟩
            have hz' : z ∈ φ '' (fc '' B) := hφ_img.symm ▸ hsub hz
            obtain ⟨y, hy, rfl⟩ := hz'; simpa using hy
          · intro y hy; exact hψ0 (φ y) (hφ_img ▸ ⟨y, hy, rfl⟩)
          · ext y; constructor
            · rintro ⟨z, hz, rfl⟩
              have hz' : z ∈ φ '' (fc '' B) := hφ_img.symm ▸ hsub hz
              obtain ⟨y0, hy0, rfl⟩ := hz'
              simp only [AffineEquiv.symm_apply_apply]
              refine ⟨hy0, ?_⟩; rw [hψeq] at hz; exact hz.2
            · rintro ⟨hy, hψy⟩
              have : φ y ∈ E0'' := by rw [hψeq]; exact ⟨hφ_img ▸ ⟨y, hy, rfl⟩, hψy⟩
              exact ⟨φ y, this, φ.symm_apply_apply y⟩
        obtain ⟨hE0_face, _⟩ := hface_pull E0' hE0'_face
        let e0 : SpaceB (n - 1) := Pi.single i0 (1 : ℝ)
        let p0 : SpaceB (n - 1) := 0
        let p2 : SpaceB (n - 1) := (2 : ℝ) • e0
        have hp0 : p0 ∈ E0'' := ⟨⟨by rw [trapezoid_coordinates_b]; norm_num, fun _ _ => by simp [p0]⟩, rfl, fun _ _ => rfl⟩
        have hp2 : p2 ∈ E0'' := by
          refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
          · rw [trapezoid_coordinates_b]
            change 0 ≤ p2 i0 ∧ 0 ≤ p2 i1 ∧ p2 i1 ≤ 1 ∧ p2 i0 + p2 i1 ≤ 2
            simp only [p2, e0, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
              Pi.single_eq_of_ne hi01.symm, mul_zero]
            norm_num
          · intro i hi
            simp [p2, e0, Pi.single_apply, hne0_of_ge2 i hi]
          · simp [p2, e0, Pi.single_apply, hi01.symm]
          · intro i hi
            simp [p2, e0, Pi.single_apply, hne0_of_ge2 i hi]
        have hE0''_dim : affineDim E0'' = 1 := by
          unfold affineDim
          have hspan : vectorSpan ℝ E0'' = Submodule.span ℝ ({e0} : Set (SpaceB (n - 1))) := by
            apply le_antisymm
            · rw [vectorSpan_def, Submodule.span_le]
              rintro _ ⟨a, ha, b, hb, rfl⟩
              have hdiff_eq : a - b = (a i0 - b i0) • e0 := by
                ext i
                by_cases h0 : i = i0
                · subst h0; simp [e0]
                · by_cases h1 : i = i1
                  · subst h1; simp [e0, Pi.single_apply, hi01.symm, ha.2.1, hb.2.1]
                  · have h2 : 2 ≤ i.val := by
                      have h0' : i.val ≠ 0 := fun h => h0 (Fin.ext h)
                      have h1' : i.val ≠ 1 := fun h => h1 (Fin.ext h)
                      omega
                    simp [e0, Pi.single_apply, h0, ha.2.2 i h2, hb.2.2 i h2]
              change a - b ∈ Submodule.span ℝ ({e0} : Set (SpaceB (n - 1)))
              rw [hdiff_eq]
              exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
            · rw [Submodule.span_le, Set.singleton_subset_iff]
              have : e0 = (1 / 2 : ℝ) • (p2 - p0) := by
                ext i; simp [p2, p0, e0]
              rw [this]
              exact Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ hp2 hp0)
          rw [hspan]
          exact finrank_span_singleton (by intro h; have := congrFun h i0; simp [e0] at this)
        have hE0_dim : affineDim (rc '' E0') = 1 := by
          have h1 : affineDim (rc '' E0') = affineDim E0' := by
            unfold affineDim
            rw [vectorSpan_aff_image_b rc E0']
            apply finrank_map_left_inv_b (vectorSpan ℝ E0') rc.linear fc.linear
            intro t ht
            induction ht using Submodule.span_induction with
            | mem z hz =>
              obtain ⟨a, ha, b, hb, rfl⟩ := hz
              obtain ⟨xa, hxa, rfl⟩ := hE0'_face.1 ha
              obtain ⟨xb, hxb, rfl⟩ := hE0'_face.1 hb
              change fc.linear (rc.linear (fc xa - fc xb)) = fc xa - fc xb
              rw [← aff_diff_b rc (fc xa) (fc xb), hrc xa hxa, hrc xb hxb,
                ← aff_diff_b fc xa xb]
            | zero => simp
            | add a b _ _ ha hb => simp [map_add, ha, hb]
            | smul c a _ ha => simp [map_smul, ha]
          have h2 : affineDim E0' = affineDim E0'' := by
            unfold affineDim E0'
            change Module.finrank ℝ (vectorSpan ℝ (φ.symm.toAffineMap '' E0'')) = _
            rw [vectorSpan_aff_image_b φ.symm.toAffineMap E0'']
            exact finrank_map_left_inv_b _ φ.symm.linear.toLinearMap φ.linear.toLinearMap
              (fun t _ => φ.linear.apply_symm_apply t)
          rw [h1, h2, hE0''_dim]
        have hp0_ext : p0 ∈ E0''.extremePoints ℝ := by
          refine ⟨hp0, ?_⟩
          rintro u hu v hv ⟨a, b, ha, hb, hab, hcomb⟩
          have hu0 : 0 ≤ u i0 := ((trapezoid_coordinates_b _ _).mp hu.1.1).1
          have hv0 : 0 ≤ v i0 := ((trapezoid_coordinates_b _ _).mp hv.1.1).1
          have h0 : a * u i0 + b * v i0 = 0 := by
            have := congrFun hcomb i0; simpa [p0] using this
          have hui0 : u i0 = 0 := by nlinarith
          ext i; by_cases h0' : i = i0
          · subst h0'; exact hui0
          · by_cases h1' : i = i1
            · subst h1'; exact hu.2.1
            · have h2 : 2 ≤ i.val := by
                have : i.val ≠ 0 := fun h => h0' (Fin.ext h)
                have : i.val ≠ 1 := fun h => h1' (Fin.ext h); omega
              exact hu.2.2 i h2
        have hp2_ext : p2 ∈ E0''.extremePoints ℝ := by
          refine ⟨hp2, ?_⟩
          rintro u hu v hv ⟨a, b, ha, hb, hab, hcomb⟩
          have hu0 : u i0 ≤ 2 := by
            have := ((trapezoid_coordinates_b _ _).mp hu.1.1).2.2.2
            rw [hu.2.1, add_zero] at this; exact this
          have hv0 : v i0 ≤ 2 := by
            have := ((trapezoid_coordinates_b _ _).mp hv.1.1).2.2.2
            rw [hv.2.1, add_zero] at this; exact this
          have h2eq : a * u i0 + b * v i0 = 2 := by
            have := congrFun hcomb i0; simpa [p2, e0] using this
          have hui0 : u i0 = 2 := by nlinarith
          ext i; by_cases h0' : i = i0
          · subst h0'; simp [p2, e0, hui0]
          · by_cases h1' : i = i1
            · subst h1'; simp [p2, e0, Pi.single_apply, hi01.symm, hu.2.1]
            · have h2 : 2 ≤ i.val := by
                have : i.val ≠ 0 := fun h => h0' (Fin.ext h)
                have : i.val ≠ 1 := fun h => h1' (Fin.ext h); omega
              simp [p2, e0, Pi.single_apply, h0', hu.2.2 i h2]
        have hmap_ext (z : SpaceB (n - 1)) (hz : z ∈ E0''.extremePoints ℝ) :
            rc (φ.symm z) ∈ (rc '' E0').extremePoints ℝ := by
          refine ⟨⟨φ.symm z, ⟨z, hz.1, rfl⟩, rfl⟩, ?_⟩
          rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩ _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩ ⟨a, b, ha, hb, hab, hcomb⟩
          obtain ⟨xu, hxu, hxu_eq⟩ := hE0'_face.1 ⟨u, hu, rfl⟩
          obtain ⟨xw, hxw, hxw_eq⟩ := hE0'_face.1 ⟨w, hw, rfl⟩
          obtain ⟨xz, hxz, hxz_eq⟩ := hE0'_face.1 ⟨z, hz.1, rfl⟩
          have hback : a • u + b • w = z := by
            have h1 := congrArg (φ.toAffineMap.comp fc) hcomb
            rw [aff_comb_b (φ.toAffineMap.comp fc) _ _ hab] at h1
            simp only [AffineMap.comp_apply, AffineEquiv.coe_toAffineMap] at h1
            rw [← hxu_eq, hrc xu hxu, hxu_eq, AffineEquiv.apply_symm_apply,
              ← hxw_eq, hrc xw hxw, hxw_eq, AffineEquiv.apply_symm_apply,
              ← hxz_eq, hrc xz hxz, hxz_eq, AffineEquiv.apply_symm_apply] at h1
            exact h1
          have huz : u = z := hz.2 hu hw ⟨a, b, ha, hb, hab, hback⟩
          rw [huz]
        have he0_int : e0 ∈ (integerLattice (n - 1) : Set (SpaceB (n - 1))) := by
          intro i; by_cases hi : i = i0
          · subst hi; exact ⟨1, by simp [e0]⟩
          · exact ⟨0, by simp [e0, Pi.single_apply, hi]⟩
        have he0_Γ : φ.symm.linear e0 ∈ Γ := by
          rw [← hφ_lat] at he0_int
          obtain ⟨w, hw, hweq⟩ := he0_int
          have : φ.symm.linear e0 = w := by
            rw [← hweq]; exact φ.linear.symm_apply_apply w
          rwa [this]
        have hdiff_E0 : rc (φ.symm p2) - rc (φ.symm p0) =
            (2 : ℝ) • rc.linear (φ.symm.linear e0) := by
          rw [aff_diff_b rc,
            show φ.symm p2 - φ.symm p0 = φ.symm.toAffineMap p2 - φ.symm.toAffineMap p0 from rfl,
            aff_diff_b φ.symm.toAffineMap,
            show p2 - p0 = (2 : ℝ) • e0 by ext i; simp [p2, p0, e0],
            map_smul, map_smul]
          rfl
        have hne_pts : rc (φ.symm p2) ≠ rc (φ.symm p0) := by
          intro h
          obtain ⟨x2, hx2, hx2_eq⟩ := hE0'_face.1 ⟨p2, hp2, rfl⟩
          obtain ⟨x0, hx0, hx0_eq⟩ := hE0'_face.1 ⟨p0, hp0, rfl⟩
          rw [← hx2_eq, hrc x2 hx2, ← hx0_eq, hrc x0 hx0] at h
          have h2' : p2 = p0 := by
            have := congrArg (fun x => φ (fc x)) h
            rw [hx2_eq, hx0_eq, AffineEquiv.apply_symm_apply, AffineEquiv.apply_symm_apply] at this
            exact this
          have := congrFun h2' i0
          simp [p2, p0, e0] at this
        exact ⟨rc '' E0', hE0_face, hE0_dim, rc (φ.symm p2), hmap_ext p2 hp2_ext,
          rc (φ.symm p0), hmap_ext p0 hp0_ext, hne_pts,
          rc.linear (φ.symm.linear e0), hrc_lat _ he0_Γ, hdiff_E0⟩
    -- Step 2: Now hDE : DoubleEdgeB Λ P A; construct antipodal opposite edge E
    obtain ⟨hAF, hdimA, x, hx, y, hy, hxy, v, hvΛ, hdiff⟩ := hDE
    refine ⟨hdimA, ?_⟩
    let p : SpaceB (n - 1) := φ (fc x)
    let q : SpaceB (n - 1) := φ (fc y)
    have hp_mem : p ∈ trapezoidPrism hm := hφ_img ▸ ⟨fc x, ⟨x, hAB hx.1, rfl⟩, rfl⟩
    have hq_mem : q ∈ trapezoidPrism hm := hφ_img ▸ ⟨fc y, ⟨y, hAB hy.1, rfl⟩, rfl⟩
    have hpq_ne : p ≠ q := by
      intro h
      have h1 := congrArg (fun z => rc (φ.symm z)) h
      simp only [p, q, AffineEquiv.symm_apply_apply, hrc x (hAB hx.1), hrc y (hAB hy.1)] at h1
      exact hxy h1
    have hw_int : φ.linear (fc.linear v) ∈ integerLattice (n - 1) := by
      change φ.linear (fc.linear v) ∈ (integerLattice (n - 1) : Set (SpaceB (n - 1)))
      rw [← hφ_lat]; exact ⟨fc.linear v, hfc_lat v hvΛ, rfl⟩
    have hpq_diff : p - q = (2 : ℝ) • φ.linear (fc.linear v) := by
      change φ.toAffineMap (fc x) - φ.toAffineMap (fc y) = _
      rw [aff_diff_b φ.toAffineMap, aff_diff_b fc x y, hdiff, map_smul, map_smul]
      rfl
    have hpq_coord (i : Fin (n - 1)) : ∃ c : ℤ, p i - q i = 2 * (c : ℝ) := by
      obtain ⟨c, hc⟩ := hw_int i
      refine ⟨c, ?_⟩
      have := congrFun hpq_diff i
      simpa [hc] using this
    have hpq_rest (i : Fin (n - 1)) (hi : 2 ≤ i.val) : p i = q i := by
      obtain ⟨c, hc⟩ := hpq_coord i
      have hpI := hp_mem.2 i hi; have hqI := hq_mem.2 i hi
      have hc0 : c = 0 := by
        have hlt1 : (c : ℝ) < 1 := by linarith [hpI.1, hpI.2, hqI.1, hqI.2]
        have hgt1 : (-1 : ℝ) < (c : ℝ) := by linarith [hpI.1, hpI.2, hqI.1, hqI.2]
        have h1 : c < 1 := by exact_mod_cast hlt1
        have h2 : -1 < c := by exact_mod_cast hgt1
        omega
      rw [hc0, Int.cast_zero, mul_zero] at hc; linarith
    have hpq_1 : p i1 = q i1 := by
      obtain ⟨c, hc⟩ := hpq_coord i1
      have hpT := (trapezoid_coordinates_b _ _).mp hp_mem.1
      have hqT := (trapezoid_coordinates_b _ _).mp hq_mem.1
      have hc0 : c = 0 := by
        have hlt1 : (c : ℝ) < 1 := by linarith [hpT.2.1, hpT.2.2.1, hqT.2.1, hqT.2.2.1]
        have hgt1 : (-1 : ℝ) < (c : ℝ) := by linarith [hpT.2.1, hpT.2.2.1, hqT.2.1, hqT.2.2.1]
        have h1 : c < 1 := by exact_mod_cast hlt1
        have h2 : -1 < c := by exact_mod_cast hgt1
        omega
      rw [hc0, Int.cast_zero, mul_zero] at hc; linarith
    have hp0_q0 : (p i0 = 2 ∧ q i0 = 0 ∨ p i0 = 0 ∧ q i0 = 2) ∧ p i1 = 0 := by
      obtain ⟨c, hc⟩ := hpq_coord i0
      have hne0 : p i0 ≠ q i0 := by
        intro h0; apply hpq_ne; ext i
        by_cases h0' : i = i0
        · subst h0'; exact h0
        · by_cases h1' : i = i1
          · subst h1'; exact hpq_1
          · have h2 : 2 ≤ i.val := by
              have : i.val ≠ 0 := fun h => h0' (Fin.ext h)
              have : i.val ≠ 1 := fun h => h1' (Fin.ext h); omega
            exact hpq_rest i h2
      have hc_ne : c ≠ 0 := by
        intro h0; apply hne0; rw [h0, Int.cast_zero, mul_zero] at hc; linarith
      have hpT := (trapezoid_coordinates_b _ _).mp hp_mem.1
      have hqT := (trapezoid_coordinates_b _ _).mp hq_mem.1
      have hc_bound : c = 1 ∨ c = -1 := by
        have hle : (c : ℝ) ≤ 1 := by linarith [hpT.1, hpT.2.1, hpT.2.2.2, hqT.1, hqT.2.1, hqT.2.2.2]
        have hge : (-1 : ℝ) ≤ (c : ℝ) := by linarith [hpT.1, hpT.2.1, hpT.2.2.2, hqT.1, hqT.2.1, hqT.2.2.2]
        have h1 : c ≤ 1 := by exact_mod_cast hle
        have h2 : -1 ≤ c := by exact_mod_cast hge
        omega
      rcases hc_bound with rfl | rfl
      · norm_num at hc
        refine ⟨Or.inl ⟨by linarith [hpT.1, hpT.2.1, hpT.2.2.2, hqT.1],
          by linarith [hpT.1, hpT.2.1, hpT.2.2.2, hqT.1]⟩,
          by linarith [hpT.1, hpT.2.1, hpT.2.2.2, hqT.1]⟩
      · norm_num at hc
        refine ⟨Or.inr ⟨by linarith [hpT.1, hqT.1, hqT.2.1, hqT.2.2.2],
          by linarith [hpT.1, hqT.1, hqT.2.1, hqT.2.2.2]⟩,
          by linarith [hpT.1, hqT.1, hqT.2.1, hqT.2.2.2, hpq_1]⟩
    have hp_bin (i : Fin (n - 1)) (hi : 2 ≤ i.val) : p i = 0 ∨ p i = 1 := by
      have hp_ext : p ∈ (trapezoidPrism hm).extremePoints ℝ := by
        refine ⟨hp_mem, ?_⟩
        rintro u hu v hv ⟨a, b, ha, hb, hab, hcomb⟩
        have huQ : φ.symm u ∈ fc '' B := by
          have : u ∈ φ '' (fc '' B) := hφ_img.symm ▸ hu
          obtain ⟨w, hw, rfl⟩ := this; simpa using hw
        have hvQ : φ.symm v ∈ fc '' B := by
          have : v ∈ φ '' (fc '' B) := hφ_img.symm ▸ hv
          obtain ⟨w, hw, rfl⟩ := this; simpa using hw
        obtain ⟨xu, hxu, hxu_eq⟩ := huQ
        obtain ⟨xv, hxv, hxv_eq⟩ := hvQ
        have hxB : x ∈ B.extremePoints ℝ := by
          refine ⟨hAB hx.1, ?_⟩
          rintro s hs t ht hst
          have hxP : x ∈ P.extremePoints ℝ := by
            refine ⟨hAF.1 hx.1, ?_⟩
            rintro s' hs' t' ht' ⟨a', b', ha', hb', hab', hcomb'⟩
            obtain ⟨_, _, ψA, hψA0, hψAeq⟩ := hAF
            have hψx : ψA x = 0 := by rw [hψAeq] at hx; exact hx.1.2
            have hlin := aff_comb_real_b ψA s' t' hab'
            rw [hcomb', hψx] at hlin
            have hs0 : ψA s' = 0 := by nlinarith [hψA0 s' hs', hψA0 t' ht']
            have ht0 : ψA t' = 0 := by nlinarith [hψA0 s' hs', hψA0 t' ht']
            exact hx.2 (by rw [hψAeq]; exact ⟨hs', hs0⟩) (by rw [hψAeq]; exact ⟨ht', ht0⟩)
              ⟨a', b', ha', hb', hab', hcomb'⟩
          exact hxP.2 (hB.1.1 hs) (hB.1.1 ht) hst
        have hcomb_x : a • xu + b • xv = x := by
          have h1 := congrArg (rc.comp φ.symm.toAffineMap) hcomb
          rw [aff_comb_b (rc.comp φ.symm.toAffineMap) u v hab] at h1
          simp only [AffineMap.comp_apply, AffineEquiv.coe_toAffineMap, p,
            AffineEquiv.symm_apply_apply, hrc x (hAB hx.1)] at h1
          rw [← hxu_eq, hrc xu hxu, ← hxv_eq, hrc xv hxv] at h1
          exact h1
        have heq : xu = x := hxB.2 hxu hxv ⟨a, b, ha, hb, hab, hcomb_x⟩
        have hu_p : u = p := by
          have := congrArg (fun z => φ (fc z)) heq
          rw [hxu_eq, AffineEquiv.apply_symm_apply] at this; exact this
        exact hu_p
      by_contra h
      push_neg at h
      have h0 : 0 < p i := lt_of_le_of_ne (hp_mem.2 i hi).1 (Ne.symm h.1)
      have h1 : p i < 1 := lt_of_le_of_ne (hp_mem.2 i hi).2 h.2
      let ε : ℝ := min (p i) (1 - p i) / 2
      have hε : 0 < ε := by positivity
      have hε_le1 : ε ≤ 1 - p i := by
        have := min_le_right (p i) (1 - p i); dsimp [ε]; linarith
      have hε_le0 : ε ≤ p i := by
        have := min_le_left (p i) (1 - p i); dsimp [ε]; linarith
      let u := p + ε • Pi.single i (1 : ℝ)
      let w := p - ε • Pi.single i (1 : ℝ)
      have hne0 : i ≠ i0 := hne0_of_ge2 i hi
      have hne1 : i ≠ i1 := hne1_of_ge2 i hi
      have huT : u ∈ trapezoidPrism hm := by
        refine ⟨?_, ?_⟩
        · have : ![u i0, u i1] = ![p i0, p i1] := by
            simp [u, Pi.single_apply, hne0.symm, hne1.symm]
          rw [this]; exact hp_mem.1
        · intro k hk; by_cases hki : k = i
          · subst hki; simp only [u, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
              smul_eq_mul, mul_one, Set.mem_Icc]
            constructor <;> linarith
          · simp [u, Pi.single_apply, hki, hp_mem.2 k hk]
      have hwT : w ∈ trapezoidPrism hm := by
        refine ⟨?_, ?_⟩
        · have : ![w i0, w i1] = ![p i0, p i1] := by
            simp [w, Pi.single_apply, hne0.symm, hne1.symm]
          rw [this]; exact hp_mem.1
        · intro k hk; by_cases hki : k = i
          · subst hki; simp only [w, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same,
              smul_eq_mul, mul_one, Set.mem_Icc]
            constructor <;> linarith
          · simp [w, Pi.single_apply, hki, hp_mem.2 k hk]
      have hmid : p ∈ openSegment ℝ u w := by
        refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
        ext k; simp only [u, w, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hup : u = p := hp_ext.2 huT hwT hmid
      have := congrFun hup i
      simp [u] at this; linarith
    -- Define antipodal opposite edge E''
    let E'' : Set (SpaceB (n - 1)) :=
      {z ∈ trapezoidPrism hm | z i1 = 1 ∧ ∀ i : Fin (n - 1), 2 ≤ i.val → z i = 1 - p i}
    let u0 : SpaceB (n - 1) := fun i =>
      if i = i0 then 0 else if i = i1 then 1 else 1 - p i
    let u1 : SpaceB (n - 1) := fun i =>
      if i = i0 then 1 else if i = i1 then 1 else 1 - p i
    have hu0_mem : u0 ∈ E'' := by
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · rw [trapezoid_coordinates_b]
        change 0 ≤ u0 i0 ∧ 0 ≤ u0 i1 ∧ u0 i1 ≤ 1 ∧ u0 i0 + u0 i1 ≤ 2
        simp [u0, hi01.symm]
      · intro i hi
        simp only [u0, hne0_of_ge2 i hi, hne1_of_ge2 i hi, ↓reduceIte, Set.mem_Icc]
        have := hp_mem.2 i hi; constructor <;> linarith [this.1, this.2]
      · simp [u0, hi01.symm]
      · intro i hi; simp [u0, hne0_of_ge2 i hi, hne1_of_ge2 i hi]
    have hu1_mem : u1 ∈ E'' := by
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · rw [trapezoid_coordinates_b]
        change 0 ≤ u1 i0 ∧ 0 ≤ u1 i1 ∧ u1 i1 ≤ 1 ∧ u1 i0 + u1 i1 ≤ 2
        simp [u1, hi01.symm]; norm_num
      · intro i hi
        simp only [u1, hne0_of_ge2 i hi, hne1_of_ge2 i hi, ↓reduceIte, Set.mem_Icc]
        have := hp_mem.2 i hi; constructor <;> linarith [this.1, this.2]
      · simp [u1, hi01.symm]
      · intro i hi; simp [u1, hne0_of_ge2 i hi, hne1_of_ge2 i hi]
    let S2 := Finset.univ.filter (fun i : Fin (n - 1) => 2 ≤ i.val)
    let termE (i : Fin (n - 1)) : SpaceB (n - 1) →ᵃ[ℝ] ℝ :=
      if p i = 0 then AffineMap.const ℝ _ (1 : ℝ) - (LinearMap.proj i).toAffineMap
      else (LinearMap.proj i).toAffineMap
    let ψE : SpaceB (n - 1) →ᵃ[ℝ] ℝ :=
      (AffineMap.const ℝ _ (1 : ℝ) - (LinearMap.proj i1).toAffineMap) + ∑ i ∈ S2, termE i
    have hψE_eval (z : SpaceB (n - 1)) :
        ψE z = (1 - z i1) + ∑ i ∈ S2, (if p i = 0 then 1 - z i else z i) := by
      let ev : (SpaceB (n - 1) →ᵃ[ℝ] ℝ) →+ ℝ :=
        { toFun := fun g => g z
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      change (1 - z i1) + ev (∑ i ∈ S2, termE i) = _
      rw [map_sum]
      congr 1
      apply Finset.sum_congr rfl; intro i _
      change termE i z = _
      by_cases hpi : p i = 0 <;> simp [termE, hpi]
    have hE''_face : IsFace (trapezoidPrism hm) E'' := by
      refine ⟨fun _ h => h.1, ⟨u0, hu0_mem⟩, ψE, ?_, ?_⟩
      · intro z hz; rw [hψE_eval]
        have hz1 : z i1 ≤ 1 := ((trapezoid_coordinates_b _ _).mp hz.1).2.2.1
        have hsum : 0 ≤ ∑ i ∈ S2, (if p i = 0 then 1 - z i else z i) := by
          apply Finset.sum_nonneg; intro i hi
          have hzi := hz.2 i (Finset.mem_filter.mp hi).2
          split_ifs <;> linarith [hzi.1, hzi.2]
        linarith
      · ext z; constructor
        · rintro ⟨hz, hz1, hzrest⟩
          refine ⟨hz, ?_⟩
          rw [hψE_eval, hz1, sub_self, zero_add]
          apply Finset.sum_eq_zero; intro i hi
          have hi2 : 2 ≤ i.val := (Finset.mem_filter.mp hi).2
          rw [hzrest i hi2]
          rcases hp_bin i hi2 with hpi0 | hpi1
          · simp [hpi0]
          · simp [hpi1]
        · rintro ⟨hz, h0⟩
          rw [hψE_eval] at h0
          have hz1 : z i1 ≤ 1 := ((trapezoid_coordinates_b _ _).mp hz.1).2.2.1
          have hterm_nn : ∀ i ∈ S2, 0 ≤ (if p i = 0 then 1 - z i else z i) := by
            intro i hi; have hzi := hz.2 i (Finset.mem_filter.mp hi).2
            split_ifs <;> linarith [hzi.1, hzi.2]
          have hsum_nn := Finset.sum_nonneg hterm_nn
          have hz1_eq : z i1 = 1 := by linarith
          have hsum_0 : ∑ i ∈ S2, (if p i = 0 then 1 - z i else z i) = 0 := by linarith
          refine ⟨hz, hz1_eq, fun i hi => ?_⟩
          have hti := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_0 i
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
          rcases hp_bin i hi with hpi0 | hpi1
          · simp [hpi0] at hti; linarith
          · simp [hpi1] at hti; linarith
    let E' := φ.symm '' E''
    have hE'_face : IsFace (fc '' B) E' := by
      obtain ⟨hsub, hne, ψ, hψ0, hψeq⟩ := hE''_face
      refine ⟨?_, hne.image φ.symm, ψ.comp φ.toAffineMap, ?_, ?_⟩
      · rintro _ ⟨z, hz, rfl⟩
        have hz' : z ∈ φ '' (fc '' B) := hφ_img.symm ▸ hsub hz
        obtain ⟨w, hw, rfl⟩ := hz'; simpa using hw
      · intro w hw; exact hψ0 (φ w) (hφ_img ▸ ⟨w, hw, rfl⟩)
      · ext w; constructor
        · rintro ⟨z, hz, rfl⟩
          have hz' : z ∈ φ '' (fc '' B) := hφ_img.symm ▸ hsub hz
          obtain ⟨w0, hw0, rfl⟩ := hz'
          simp only [AffineEquiv.symm_apply_apply]
          refine ⟨hw0, ?_⟩; rw [hψeq] at hz; exact hz.2
        · rintro ⟨hw, hψw⟩
          have : φ w ∈ E'' := by rw [hψeq]; exact ⟨hφ_img ▸ ⟨w, hw, rfl⟩, hψw⟩
          exact ⟨φ w, this, φ.symm_apply_apply w⟩
    obtain ⟨hE_face, hEB⟩ := hface_pull E' hE'_face
    let e0 : SpaceB (n - 1) := Pi.single i0 (1 : ℝ)
    have hE''_span : vectorSpan ℝ E'' = Submodule.span ℝ ({e0} : Set (SpaceB (n - 1))) := by
      apply le_antisymm
      · rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨a, ha, b, hb, rfl⟩
        have hdiff_eq : a - b = (a i0 - b i0) • e0 := by
          ext i
          by_cases h0' : i = i0
          · subst h0'; simp [e0]
          · by_cases h1' : i = i1
            · subst h1'; simp [e0, Pi.single_apply, hi01.symm, ha.2.1, hb.2.1]
            · have h2 : 2 ≤ i.val := by
                have : i.val ≠ 0 := fun h => h0' (Fin.ext h)
                have : i.val ≠ 1 := fun h => h1' (Fin.ext h); omega
              simp [e0, Pi.single_apply, h0', ha.2.2 i h2, hb.2.2 i h2]
        change a - b ∈ Submodule.span ℝ ({e0} : Set (SpaceB (n - 1)))
        rw [hdiff_eq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        have : e0 = u1 - u0 := by
          ext i; by_cases h0' : i = i0
          · subst h0'; simp [e0, u1, u0]
          · by_cases h1' : i = i1
            · subst h1'; simp [e0, u1, u0, Pi.single_apply, hi01.symm]
            · simp [e0, u1, u0, Pi.single_apply, h0', h1']
        rw [this]
        exact vsub_mem_vectorSpan ℝ hu1_mem hu0_mem
    have hE_span_eq : vectorSpan ℝ (rc '' E') = vectorSpan ℝ A := by
      have hdir_E : vectorSpan ℝ (rc '' E') =
          Submodule.span ℝ ({rc.linear (φ.symm.linear e0)} : Set (SpaceB n)) := by
        change vectorSpan ℝ (rc '' (φ.symm.toAffineMap '' E'')) = _
        rw [vectorSpan_aff_image_b rc (φ.symm.toAffineMap '' E''),
          vectorSpan_aff_image_b φ.symm.toAffineMap E'', hE''_span, Submodule.map_span,
          Submodule.map_span, Set.image_singleton, Set.image_singleton]
        rfl
      have hdir_xy : x - y = (p i0 - q i0) • rc.linear (φ.symm.linear e0) := by
        have hpq_e0 : p - q = (p i0 - q i0) • e0 := by
          ext i; by_cases h0' : i = i0
          · subst h0'; simp [e0]
          · by_cases h1' : i = i1
            · subst h1'; simp [e0, Pi.single_apply, hi01.symm, hpq_1]
            · have h2 : 2 ≤ i.val := by
                have : i.val ≠ 0 := fun h => h0' (Fin.ext h)
                have : i.val ≠ 1 := fun h => h1' (Fin.ext h); omega
              simp [e0, Pi.single_apply, h0', hpq_rest i h2]
        have h1 : x - y = rc.linear (φ.symm.linear (p - q)) := by
          have ha : rc (φ.symm p) = x := by simp [p, hrc x (hAB hx.1)]
          have hb : rc (φ.symm q) = y := by simp [q, hrc y (hAB hy.1)]
          rw [← ha, ← hb, aff_diff_b rc,
            show φ.symm p - φ.symm q = φ.symm.toAffineMap p - φ.symm.toAffineMap q from rfl,
            aff_diff_b φ.symm.toAffineMap]
          rfl
        rw [h1, hpq_e0, map_smul, map_smul]
      have hspan_le : vectorSpan ℝ (rc '' E') ≤ vectorSpan ℝ A := by
        rw [hdir_E, Submodule.span_le, Set.singleton_subset_iff]
        have hpq0_ne : p i0 - q i0 ≠ 0 := by
          rcases hp0_q0.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
        have : rc.linear (φ.symm.linear e0) = (p i0 - q i0)⁻¹ • (x - y) := by
          rw [hdir_xy, smul_smul, inv_mul_cancel₀ hpq0_ne, one_smul]
        rw [this]
        exact Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ hx.1 hy.1)
      have hE_fin : Module.finrank ℝ (vectorSpan ℝ (rc '' E')) = 1 := by
        rw [hdir_E]
        apply finrank_span_singleton
        intro h0
        rw [h0, smul_zero] at hdir_xy
        exact hxy (sub_eq_zero.mp hdir_xy)
      have hA_fin : Module.finrank ℝ (vectorSpan ℝ A) = 1 := hdimA
      exact Submodule.eq_of_le_of_finrank_le hspan_le (by omega)
    refine ⟨rc '' E', hE_face, hEB, by unfold affineDim; rw [hE_span_eq]; exact hdimA,
      hE_span_eq, ?_⟩
    -- Step 3: Midpoint c = (1/4)(p + q + u0 + u1) ∈ interior(trapezoidPrism hm) forces B ⊆ D hence D = B
    intro D hD hAD hED
    obtain ⟨_, _, ψD, hψD0, hψDeq⟩ := hD.1
    let gD : SpaceB (n - 1) →ᵃ[ℝ] ℝ := (ψD.comp rc).comp φ.symm.toAffineMap
    have hgD_nn : ∀ z ∈ trapezoidPrism hm, 0 ≤ gD z := by
      intro z hz
      have hzQ : φ.symm z ∈ fc '' B := by
        have : z ∈ φ '' (fc '' B) := hφ_img.symm ▸ hz
        obtain ⟨w, hw, rfl⟩ := this; simpa using hw
      obtain ⟨xw, hxw, hxw_eq⟩ := hzQ
      change 0 ≤ ψD (rc (φ.symm z))
      rw [← hxw_eq, hrc xw hxw]
      exact hψD0 xw (hB.1.1 hxw)
    have hgD_zero_pt (z : SpaceB (n - 1)) (hz : rc (φ.symm z) ∈ D) : gD z = 0 := by
      rw [hψDeq] at hz; exact hz.2
    have hgp : gD p = 0 := hgD_zero_pt p (by simp [p, hrc x (hAB hx.1)]; exact hAD hx.1)
    have hgq : gD q = 0 := hgD_zero_pt q (by simp [q, hrc y (hAB hy.1)]; exact hAD hy.1)
    have hgu0 : gD u0 = 0 := hgD_zero_pt u0 (hED ⟨φ.symm u0, ⟨u0, hu0_mem, rfl⟩, rfl⟩)
    have hgu1 : gD u1 = 0 := hgD_zero_pt u1 (hED ⟨φ.symm u1, ⟨u1, hu1_mem, rfl⟩, rfl⟩)
    let c : SpaceB (n - 1) := (1 / 4 : ℝ) • p + (1 / 4 : ℝ) • q + (1 / 4 : ℝ) • u0 + (1 / 4 : ℝ) • u1
    have hgc : gD c = 0 := by
      rw [aff_eval_real_b gD c]
      simp only [c, map_add, map_smul, smul_eq_mul]
      have hp' := aff_eval_real_b gD p
      have hq' := aff_eval_real_b gD q
      have hu0' := aff_eval_real_b gD u0
      have hu1' := aff_eval_real_b gD u1
      linarith
    have hc_coord : c i0 = 3 / 4 ∧ c i1 = 1 / 2 ∧ ∀ i : Fin (n - 1), 2 ≤ i.val → c i = 1 / 2 := by
      refine ⟨?_, ?_, ?_⟩
      · simp only [c, Pi.add_apply, Pi.smul_apply, smul_eq_mul, u0, u1, ↓reduceIte]
        rcases hp0_q0.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      · simp only [c, Pi.add_apply, Pi.smul_apply, smul_eq_mul, u0, u1, hi01.symm, ↓reduceIte]
        have hp1 : p i1 = 0 := hp0_q0.2
        have hq1 : q i1 = 0 := by linarith [hpq_1]
        linarith
      · intro i hi
        simp only [c, Pi.add_apply, Pi.smul_apply, smul_eq_mul, u0, u1,
          hne0_of_ge2 i hi, hne1_of_ge2 i hi, ↓reduceIte]
        rw [← hpq_rest i hi]; ring
    have hc_step (w : SpaceB (n - 1)) : gD.linear w = 0 := by
      let M : ℝ := ∑ i : Fin (n - 1), |w i| + 1
      have hM : 0 < M := by
        have : 0 ≤ ∑ i : Fin (n - 1), |w i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        linarith
      let ε : ℝ := 1 / (8 * M)
      have hε : 0 < ε := by positivity
      have hεw (i : Fin (n - 1)) : |ε * w i| ≤ 1 / 8 := by
        rw [abs_mul, abs_of_pos hε]
        have hwi : |w i| ≤ M := by
          have : |w i| ≤ ∑ k : Fin (n - 1), |w k| :=
            Finset.single_le_sum (f := fun k => |w k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
          linarith
        calc ε * |w i| ≤ ε * M := mul_le_mul_of_nonneg_left hwi hε.le
          _ = 1 / 8 := by unfold ε; field_simp [hM.ne']
      have hmem_pm (s : ℝ) (hs : |s| ≤ 1) : c + (s * ε) • w ∈ trapezoidPrism hm := by
        have hsw (i : Fin (n - 1)) : |s * ε * w i| ≤ 1 / 8 := by
          rw [mul_assoc, abs_mul]
          calc |s| * |ε * w i| ≤ 1 * (1 / 8) :=
            mul_le_mul hs (hεw i) (abs_nonneg _) zero_le_one
            _ = 1 / 8 := one_mul _
        refine ⟨?_, ?_⟩
        · rw [trapezoid_coordinates_b]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have h0b := abs_le.mp (hsw i0)
          have h1b := abs_le.mp (hsw i1)
          rw [hc_coord.1, hc_coord.2.1]
          refine ⟨by linarith, by linarith, by linarith, by linarith⟩
        · intro i hi
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Set.mem_Icc]
          have hib := abs_le.mp (hsw i)
          rw [hc_coord.2.2 i hi]
          exact ⟨by linarith, by linarith⟩
      have hp' := hgD_nn (c + (1 * ε) • w) (hmem_pm 1 (by norm_num))
      have hm' := hgD_nn (c + (-1 * ε) • w) (hmem_pm (-1) (by norm_num))
      have hval (s : ℝ) : gD (c + (s * ε) • w) = s * ε * gD.linear w := by
        rw [aff_eval_real_b gD (c + (s * ε) • w), map_add, map_smul, smul_eq_mul]
        have := aff_eval_real_b gD c
        linarith
      rw [hval 1, one_mul] at hp'
      rw [hval (-1)] at hm'
      have : ε * gD.linear w = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hε.ne'
    have hBD : B ⊆ D := by
      intro w hwB
      rw [hψDeq]; refine ⟨hB.1.1 hwB, ?_⟩
      have h0 : gD (φ (fc w)) = 0 := by
        have hdif := affine_difference_b gD (φ (fc w)) c
        rw [hc_step] at hdif
        linarith
      change ψD (rc (φ.symm (φ (fc w)))) = 0 at h0
      rwa [AffineEquiv.symm_apply_apply, hrc w hwB] at h0
    by_contra hneDB
    obtain ⟨w, hwB, hwD⟩ := facet_not_subset_b hB hD (Ne.symm hneDB)
    exact hwD (hBD hwB)

private lemma affine_sum_eval_b {n : ℕ} {ι : Type*}
    (S : Finset ι) (f : ι → SpaceB n →ᵃ[ℝ] ℝ) (x : SpaceB n) :
    (∑ i ∈ S, f i) x = ∑ i ∈ S, f i x := by
  let ev : (SpaceB n →ᵃ[ℝ] ℝ) →+ ℝ :=
    { toFun := fun g => g x
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact map_sum ev f S

set_option maxHeartbeats 1200000 in
private lemma cone_data_exists_b {n : ℕ} (hn : 3 ≤ n)
    {Λ : AddSubgroup (SpaceB n)} {P A : Set (SpaceB n)}
    (hP : IsLatticePolytope Λ P) (hnt : HasNoTriangularTwoFace P)
    (hA : DistinguishedB Λ P A) :
    Nonempty (ConeDataB Λ P A) := by
  obtain ⟨F, hF⟩ := finite_facets_b hP.1.1
  have hall : ∀ B : Set (SpaceB n),
      ∃ (f : SpaceB n →ᵃ[ℝ] ℝ) (k : SpaceB n → ℕ) (W : ℝ),
        IsFacet P B → FacetDatumB Λ P A B f k W := by
    intro B
    by_cases hB : IsFacet P B
    · obtain ⟨f, k, W, hd⟩ := facet_datum_exists_b hn hP hnt hA hB
      exact ⟨f, k, W, fun _ => hd⟩
    · exact ⟨0, fun _ => 0, 0, fun h => (hB h).elim⟩
  choose f k W hdata using hall
  have hf : FacetSlacksB P f :=
    fun B hB => ⟨(hdata B hB).nonneg, (hdata B hB).face⟩
  let I := F.filter (fun B => A ⊆ B)
  let J := F.filter (fun B => ¬ A ⊆ B)
  have hI (B : Set (SpaceB n)) : B ∈ I ↔ IsFacet P B ∧ A ⊆ B := by
    simp only [I, Finset.mem_filter, hF]
  have hJ (B : Set (SpaceB n)) : B ∈ J ↔ IsFacet P B ∧ ¬ A ⊆ B := by
    simp only [J, Finset.mem_filter, hF]
  let H : SpaceB n →ᵃ[ℝ] ℝ := ∑ B ∈ I, f B
  have hHeval (x : SpaceB n) : H x = ∑ B ∈ I, f B x :=
    affine_sum_eval_b I f x
  have hnonneg (x : SpaceB n) (hx : x ∈ P) (B : Set (SpaceB n))
      (hB : B ∈ I) : 0 ≤ f B x :=
    (hf B ((hI B).mp hB).1).1 x hx
  have hHnonneg (x : SpaceB n) (hx : x ∈ P) : 0 ≤ H x := by
    rw [hHeval]
    exact Finset.sum_nonneg (hnonneg x hx)
  obtain ⟨hAf, _, hdA⟩ := distinguished_dim_b hA
  have hAzero (x : SpaceB n) (hx : x ∈ A) : H x = 0 := by
    rw [hHeval]
    apply Finset.sum_eq_zero
    intro B hB
    obtain ⟨hBf, hab⟩ := (hI B).mp hB
    exact facet_slack_zero_b hf hBf (hab hx)
  have hface : {x ∈ P | H x = 0} = A := by
    ext x
    constructor
    · rintro ⟨hx, hx0⟩
      by_contra hxA
      obtain ⟨B, hB, hab, hxb⟩ := facet_through_face_b hP.1 hAf hx hxA
      have hBI := (hI B).mpr ⟨hB, hab⟩
      have hp := facet_slack_positive_b hf hB hx hxb
      have hle : f B x ≤ ∑ C ∈ I, f C x :=
        Finset.single_le_sum (f := fun C => f C x) (hnonneg x hx) hBI
      rw [← hHeval, hx0] at hle
      exact (not_lt_of_ge hle) hp
    · exact fun hx => ⟨hAf.1 hx, hAzero x hx⟩
  have hpos : ∃ x ∈ P, 0 < H x := by
    by_contra! h
    have he : P = A := by
      apply Set.Subset.antisymm _ hAf.1
      intro x hx
      rw [← hface]
      exact ⟨hx, le_antisymm (h x hx) (hHnonneg x hx)⟩
    have hd := full_dimension_b hP.1
    rw [he] at hd
    omega
  have hheight (x : SpaceB n) (hx : x ∈ P.extremePoints ℝ) :
      H x = ((∑ B ∈ I, k B x : ℕ) : ℝ) := by
    rw [hHeval, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro B hB
    exact (hdata B ((hI B).mp hB).1).integral x hx
  let V := (finite_extreme_b hP.1.1).toFinset
  let w := ∑ x ∈ V, ∑ B ∈ I, k B x
  have hbound (x : SpaceB n) (hx : x ∈ P.extremePoints ℝ) :
      (∑ B ∈ I, k B x) ≤ w := by
    have hxV : x ∈ V := by simp [V, hx]
    exact Finset.single_le_sum (f := fun y => ∑ B ∈ I, k B y)
      (fun _ _ => Nat.zero_le _) hxV
  have hzero (B : Set (SpaceB n)) (hB : IsFacet P B)
      (x : SpaceB n) (hx : x ∈ P.extremePoints ℝ) :
      k B x = 0 ↔ x ∈ B := by
    have hi := (hdata B hB).integral x hx
    have hBeq : x ∈ B ↔ x ∈ P ∧ f B x = 0 :=
      Set.ext_iff.mp (hf B hB).2 x
    rw [hBeq]
    constructor
    · intro h0
      exact ⟨hx.1, by rw [hi, h0, Nat.cast_zero]⟩
    · intro hmem
      have h0 : f B x = 0 := hmem.2
      rw [hi] at h0
      exact_mod_cast h0
  have hdir (B : Set (SpaceB n)) (hB : IsFacet P B)
      (x : SpaceB n) (hx : x ∈ P.extremePoints ℝ)
      (y : SpaceB n) (hy : y ∈ P.extremePoints ℝ) :
      k B x = k B y ↔ x - y ∈ vectorSpan ℝ B := by
    obtain ⟨hnn, he⟩ := hf B hB
    rw [facet_direction_kernel_b hP.1 hB (f B) hnn he,
      LinearMap.mem_ker, affine_difference_b,
      (hdata B hB).integral x hx, (hdata B hB).integral y hy,
      sub_eq_zero]
    exact_mod_cast Iff.rfl
  have hcone (x : SpaceB n) (hx : x ∈ P.extremePoints ℝ) :
      (n : ℝ) * normalizedLatticeVolume Λ P =
        (∑ B ∈ I, W B * (k B x : ℝ)) +
        (∑ B ∈ J, W B * (k B x : ℝ)) := by
    have hpyr := pyramid_identity_b (by omega : 1 ≤ n) hP.1 hf F hF hx.1
    have hsum : (n : ℝ) * normalizedLatticeVolume Λ P =
        ∑ B ∈ F, W B * (k B x : ℝ) := by
      unfold normalizedLatticeVolume
      rw [hpyr, Finset.sum_div, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro B hB
      exact (hdata B ((hF B).mp hB)).pyramid x hx
    rw [hsum]
    unfold I J
    exact (Finset.sum_filter_add_sum_filter_not F
      (fun B => A ⊆ B) (fun B => W B * (k B x : ℝ))).symm
  obtain ⟨a, ha⟩ := hAf.2.1
  exact ⟨{
    I := I
    J := J
    memI := hI
    memJ := hJ
    k := k
    W := W
    H := H
    w := w
    zero := hzero
    direction := hdir
    minH := ⟨hHnonneg, a, hAf.1 ha, hAzero a ha⟩
    posH := hpos
    faceH := hface
    height := hheight
    bound := hbound
    cone := hcone
    model := fun B hB => (hdata B hB).model
  }⟩

private lemma inside_weight_b {n : ℕ} (hn : 3 ≤ n)
    {Λ : AddSubgroup (SpaceB n)} {P A : Set (SpaceB n)}
    (ih : SmallB (n - 1)) (D : ConeDataB Λ P A)
    {B : Set (SpaceB n)} (hB : B ∈ D.I) :
    (3 : ℝ) / 2 ≤ D.W B ∧
      (D.W B = (3 : ℝ) / 2 → affineDim A = 1 ∧ OppositeEdgeB P A B) := by
  obtain ⟨hf, hab⟩ := (D.memI B).mp hB
  obtain ⟨Γ, Q, hQ, hntQ, hw, ht⟩ := D.model B hf
  obtain ⟨hp, he⟩ := ht hab
  by_cases hpar : IsParallelotope Q
  · have h2 := hp hpar
    exact ⟨by linarith, fun h => by linarith⟩
  by_cases hsmall : D.W B ≤ (3 : ℝ) / 2
  · have hq : normalizedLatticeVolume Γ Q ≤ (3 : ℝ) / 2 := by
      rwa [← hw]
    obtain ⟨hm, heq⟩ := ih Γ Q hQ hntQ hpar hq
    have hv := prism_reverse_b hm heq
    exact ⟨by linarith, fun _ => he hm heq⟩
  · exact ⟨le_of_not_ge hsmall, fun h => (hsmall h.le).elim⟩

private lemma outside_weight_b {n : ℕ} (hn : 3 ≤ n)
    {Λ : AddSubgroup (SpaceB n)} {P A : Set (SpaceB n)}
    (D : ConeDataB Λ P A)
    {B : Set (SpaceB n)} (hB : B ∈ D.J) :
    1 ≤ D.W B := by
  obtain ⟨Γ, Q, hQ, hntQ, hw, _⟩ :=
    D.model B ((D.memJ B).mp hB).1
  rw [hw]
  exact theorem_1_1_a_proof (by omega) hQ hntQ

private lemma cone_budget_b {n : ℕ} (hn : 3 ≤ n)
    {Λ : AddSubgroup (SpaceB n)} {P A : Set (SpaceB n)}
    (ih : SmallB (n - 1)) (D : ConeDataB Λ P A)
    (hv : normalizedLatticeVolume Λ P ≤ (3 : ℝ) / 2)
    {x : SpaceB n} (hx : x ∈ P.extremePoints ℝ) :
    3 * (∑ B ∈ D.I, D.k B x) + 2 * (∑ B ∈ D.J, D.k B x) ≤ 3 * n ∧
    (3 * n ≤ 3 * (∑ B ∈ D.I, D.k B x) + 2 * (∑ B ∈ D.J, D.k B x) →
      ∀ B ∈ D.I, D.k B x ≠ 0 → D.W B = (3 : ℝ) / 2) := by
  have hI : ∀ B ∈ D.I,
      (3 : ℝ) / 2 * (D.k B x : ℝ) ≤ D.W B * (D.k B x : ℝ) := by
    intro B hB
    exact mul_le_mul_of_nonneg_right
      (inside_weight_b hn ih D hB).1 (Nat.cast_nonneg _)
  have hJ : (∑ B ∈ D.J, (D.k B x : ℝ)) ≤
      ∑ B ∈ D.J, D.W B * (D.k B x : ℝ) := by
    apply Finset.sum_le_sum
    intro B hB
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (outside_weight_b hn D hB) (Nat.cast_nonneg (α := ℝ) (D.k B x))
  have hsumI := Finset.sum_le_sum hI
  rw [← Finset.mul_sum] at hsumI
  have hcone := D.cone x hx
  have hvn := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) n)
  constructor
  · have h :
        3 * (∑ B ∈ D.I, (D.k B x : ℝ)) +
        2 * (∑ B ∈ D.J, (D.k B x : ℝ)) ≤ 3 * (n : ℝ) := by
      linarith only [hsumI, hJ, hcone, hvn]
    exact_mod_cast h
  · intro h B hB hk
    have h' : 3 * (n : ℝ) ≤
        3 * (∑ C ∈ D.I, (D.k C x : ℝ)) +
        2 * (∑ C ∈ D.J, (D.k C x : ℝ)) := by
      exact_mod_cast h
    by_contra hne
    have hlt : (3 : ℝ) / 2 < D.W B :=
      lt_of_le_of_ne (inside_weight_b hn ih D hB).1 (Ne.symm hne)
    have hk' : 0 < (D.k B x : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
    have hstrict :
        (∑ C ∈ D.I, (3 : ℝ) / 2 * (D.k C x : ℝ)) <
          ∑ C ∈ D.I, D.W C * (D.k C x : ℝ) :=
      Finset.sum_lt_sum hI ⟨B, hB, mul_lt_mul_of_pos_right hlt hk'⟩
    rw [← Finset.mul_sum] at hstrict
    linarith only [hstrict, hJ, hcone, hvn, h']

private lemma descent_budget_b {n : ℕ} (hn : 3 ≤ n)
    {Λ : AddSubgroup (SpaceB n)} {P A : Set (SpaceB n)}
    (hP : IsLatticePolytope Λ P) (hnt : HasNoTriangularTwoFace P)
    (hA : DistinguishedB Λ P A)
    (ih : SmallB (n - 1)) (D : ConeDataB Λ P A)
    (hv : normalizedLatticeVolume Λ P ≤ (3 : ℝ) / 2) :
    ∃ L : Set (SpaceB n), IsFace P L ∧
      vectorSpan ℝ L ≤ vectorSpan ℝ A ∧ affineDim L ≤ 2 ∧
      ∀ x ∈ P.extremePoints ℝ, x ∈ L →
        2 * (∑ B ∈ D.J, D.k B x) < 3 * affineDim L := by
  have hint : ∀ x ∈ P.extremePoints ℝ, ∃ k : ℕ, k ≤ D.w ∧ D.H x = (k : ℝ) :=
    fun x hx => ⟨_, D.bound x hx, D.height x hx⟩
  obtain ⟨L, h, hL, _, hH, hsize, hdir⟩ :=
    Sec2.lemma_2_3_b_int (by omega : 1 ≤ n) hP.1 hnt
      D.H D.minH D.posH D.w hint
  rw [D.faceH] at hdir
  have hdim : affineDim L ≤ affineDim A :=
    Submodule.finrank_mono hdir
  obtain ⟨hAf, _, hA2⟩ := distinguished_dim_b hA
  refine ⟨L, hL, hdir, hdim.trans hA2, ?_⟩
  intro x hx hxL
  have hh : (∑ B ∈ D.I, D.k B x) = h := by
    have he : ((∑ B ∈ D.I, D.k B x : ℕ) : ℝ) = (h : ℝ) :=
      (D.height x hx).symm.trans (hH x hxL)
    exact_mod_cast he
  obtain ⟨hbound, heq⟩ := cone_budget_b hn ih D hv hx
  by_contra! hbad
  have hcap : 3 * n ≤
      3 * (∑ B ∈ D.I, D.k B x) + 2 * (∑ B ∈ D.J, D.k B x) := by omega
  have hpos : 0 < (∑ B ∈ D.I, D.k B x) := by omega
  have hex : ∃ B ∈ D.I, D.k B x ≠ 0 := by
    by_contra! hall
    have hz := Finset.sum_eq_zero hall
    omega
  obtain ⟨B, hB, hk⟩ := hex
  obtain ⟨hd, hop⟩ := (inside_weight_b hn ih D hB).2 (heq hcap B hB hk)
  have hJzero : (∑ C ∈ D.J, D.k C x) = 0 := by omega
  obtain ⟨hBf, hab⟩ := (D.memI B).mp hB
  have hxb : x ∉ B := fun hmem => hk ((D.zero B hBf x hx).mpr hmem)
  obtain ⟨C, hCf, hac, hxc⟩ :=
    opposite_edge_escape_b hn hP.1 hnt hAf hd hBf hab hop hx hxb
  have hC : C ∈ D.J := (D.memJ C).mpr ⟨hCf, hac⟩
  have hkC : D.k C x ≠ 0 := fun hz => hxc ((D.zero C hCf x hx).mp hz)
  have hle : D.k C x ≤ ∑ F ∈ D.J, D.k F x :=
    Finset.single_le_sum (f := fun F => D.k F x)
      (fun _ _ => Nat.zero_le _) hC
  omega

private def jumpB (a b : ℕ) : ℕ := if a ≠ b then 1 else 0

private lemma jump_le_b (a b : ℕ) : jumpB a b ≤ a + b := by
  unfold jumpB
  split <;> omega

set_option maxHeartbeats 800000 in
private lemma four_jump_b (a b c d : ℕ)
    (habc : a = 0 → b = 0 → c = 0 → d = 0)
    (habd : a = 0 → b = 0 → d = 0 → c = 0)
    (hacd : a = 0 → c = 0 → d = 0 → b = 0)
    (hbcd : b = 0 → c = 0 → d = 0 → a = 0) :
    jumpB a b + jumpB a c + jumpB a d +
      jumpB b c + jumpB b d + jumpB c d ≤ 2 * (a + b + c + d) := by
  by_cases h : 3 ≤ a + b + c + d
  · have hj (u v : ℕ) : jumpB u v ≤ 1 := by
      unfold jumpB
      split <;> omega
    have h1 := hj a b
    have h2 := hj a c
    have h3 := hj a d
    have h4 := hj b c
    have h5 := hj b d
    have h6 := hj c d
    omega
  · have hcases :
        (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨
        (a = 1 ∧ b = 1 ∧ c = 0 ∧ d = 0) ∨
        (a = 1 ∧ b = 0 ∧ c = 1 ∧ d = 0) ∨
        (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1) ∨
        (a = 0 ∧ b = 1 ∧ c = 1 ∧ d = 0) ∨
        (a = 0 ∧ b = 1 ∧ c = 0 ∧ d = 1) ∨
        (a = 0 ∧ b = 0 ∧ c = 1 ∧ d = 1) := by
      omega
    rcases hcases with
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ <;> norm_num [jumpB]

private lemma four_points_b {α : Type*} {S : Set α} (h : 4 ≤ S.ncard) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have fresh (t : Finset α) (ht : t.card < 4) : ∃ x ∈ S, x ∉ t := by
    by_contra! hsub
    have hle : S.ncard ≤ (t : Set α).ncard :=
      Set.ncard_le_ncard (fun x hx => hsub x hx) t.finite_toSet
    rw [Set.ncard_coe_finset] at hle
    omega
  obtain ⟨a, ha, _⟩ := fresh ∅ (by simp)
  obtain ⟨b, hb, hb'⟩ := fresh {a} (by simp)
  have hba : b ≠ a := by simpa using hb'
  obtain ⟨c, hc, hc'⟩ := fresh {b, a} (by simp [hba])
  have hcb : c ≠ b := fun h' => hc' (by simp [h'])
  have hca : c ≠ a := fun h' => hc' (by simp [h'])
  obtain ⟨d, hd, hd'⟩ := fresh {c, b, a} (by simp [hcb, hca, hba])
  have hdc : d ≠ c := fun h' => hd' (by simp [h'])
  have hdb : d ≠ b := fun h' => hd' (by simp [h'])
  have hda : d ≠ a := fun h' => hd' (by simp [h'])
  exact ⟨a, ha, b, hb, c, hc, d, hd,
    hba.symm, hca.symm, hda.symm, hcb.symm, hdb.symm, hdc.symm⟩

private lemma affine_map_eval_b {n : ℕ} (φ : SpaceB n →ᵃ[ℝ] ℝ)
    (x : SpaceB n) : φ x = φ.linear x + φ 0 := by
  first
    | simpa only [vadd_eq_add, add_zero] using φ.map_vadd (0 : SpaceB n) x
    | simpa only [vadd_eq_add, add_zero] using φ.map_vadd x (0 : SpaceB n)

private lemma affine_map_sub_b {n : ℕ} (φ : SpaceB n →ᵃ[ℝ] ℝ)
    (x y : SpaceB n) : φ.linear (x - y) = φ x - φ y := by
  rw [map_sub, affine_map_eval_b φ x, affine_map_eval_b φ y]
  ring

private lemma affine_map_mix_b {n : ℕ} (φ : SpaceB n →ᵃ[ℝ] ℝ)
    (x y : SpaceB n) {a b : ℝ} (hab : a + b = 1) :
    φ (a • x + b • y) = a * φ x + b * φ y := by
  rw [affine_map_eval_b φ (a • x + b • y), map_add, map_smul,
    map_smul, affine_map_eval_b φ x, affine_map_eval_b φ y,
    smul_eq_mul, smul_eq_mul]
  have h := congrArg (fun t : ℝ => t * φ 0) hab
  linarith

private lemma extreme_mix_left_b {n : ℕ} {S : Set (SpaceB n)}
    {x u v : SpaceB n} (hx : x ∈ S.extremePoints ℝ)
    (hu : u ∈ S) (hv : v ∈ S)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (he : a • u + b • v = x) : u = x := by
  have hs : x ∈ openSegment ℝ u v := by
    refine ⟨a, b, ha, hb, hab, ?_⟩
    first | exact he | exact he.symm
  rw [mem_extremePoints_iff_left] at hx
  obtain ⟨_, h⟩ := hx
  first
    | exact @h u hu v hv hs
    | exact (@h u hu v hv hs).symm
    | exact @h u v hu hv hs
    | exact (@h u v hu hv hs).symm

private lemma extreme_of_mix_b {n : ℕ} {S : Set (SpaceB n)}
    {x : SpaceB n} (hx : x ∈ S)
    (h : ∀ u ∈ S, ∀ v ∈ S, ∀ a b : ℝ,
      0 < a → 0 < b → a + b = 1 → a • u + b • v = x → u = x) :
    x ∈ S.extremePoints ℝ := by
  rw [mem_extremePoints_iff_left]
  refine ⟨hx, ?_⟩
  rintro u p q r ⟨a, b, ha, hb, hab, he⟩
  first
    | exact h u p q r a b ha hb hab he
    | exact (h u p q r a b ha hb hab he).symm
    | exact h u q p r a b ha hb hab he
    | exact (h u q p r a b ha hb hab he).symm
    | exact h u p q r a b ha hb hab he.symm
    | exact (h u p q r a b ha hb hab he.symm).symm
    | exact h u q p r a b ha hb hab he.symm
    | exact (h u q p r a b ha hb hab he.symm).symm

private lemma face_extreme_subset_b {n : ℕ} {P F : Set (SpaceB n)}
    (hF : IsFace P F) : F.extremePoints ℝ ⊆ P.extremePoints ℝ := by
  intro x hx
  obtain ⟨hs, _, φ, hφ, he⟩ := hF
  apply extreme_of_mix_b (hs hx.1)
  intro u hu v hv a b ha hb hab huv
  have hx0 : φ x = 0 := by
    have hmem := hx.1
    rw [he] at hmem
    exact hmem.2
  have hz : a * φ u + b * φ v = 0 := by
    rw [← affine_map_mix_b φ u v hab, huv, hx0]
  have hu0 : φ u = 0 := by
    by_contra hne
    have hp := mul_pos ha (lt_of_le_of_ne (hφ u hu) (Ne.symm hne))
    linarith [mul_nonneg hb.le (hφ v hv)]
  have hv0 : φ v = 0 := by
    by_contra hne
    have hp := mul_pos hb (lt_of_le_of_ne (hφ v hv) (Ne.symm hne))
    linarith [mul_nonneg ha.le (hφ u hu)]
  have huF : u ∈ F := by
    rw [he]
    exact ⟨hu, hu0⟩
  have hvF : v ∈ F := by
    rw [he]
    exact ⟨hv, hv0⟩
  exact extreme_mix_left_b hx huF hvF ha hb hab huv

private lemma face_compact_b {n : ℕ} {P F : Set (SpaceB n)}
    (hP : IsPolytope P) (hF : IsFace P F) : IsCompact F := by
  obtain ⟨S, hS⟩ := hP
  have hc : IsCompact P := by
    rw [hS]
    exact S.finite_toSet.isCompact_convexHull ℝ
  obtain ⟨φ, _, he⟩ := hF.2.2
  have hcont : Continuous φ := by
    have heval : ⇑φ = fun x => φ.linear x + φ 0 :=
      funext (affine_map_eval_b φ)
    rw [heval]
    exact φ.linear.continuous_of_finiteDimensional.add continuous_const
  have hclosed : IsClosed {x | φ x = 0} :=
    isClosed_eq hcont continuous_const
  rw [he]
  exact hc.inter_right hclosed

set_option maxHeartbeats 800000 in
private lemma farthest_extreme_b {n : ℕ} {S : Set (SpaceB n)}
    (hc : IsCompact S) (hne : S.Nonempty) (c : SpaceB n) :
    ∃ x ∈ S.extremePoints ℝ, x = c → S ⊆ {c} := by
  let f : SpaceB n → ℝ := fun y => ∑ i, (y i - c i) ^ 2
  have hf : Continuous f := by
    unfold f
    fun_prop
  obtain ⟨x, hx, hmax⟩ := hc.exists_isMaxOn hne hf.continuousOn
  have hmax' (y : SpaceB n) (hy : y ∈ S) : f y ≤ f x := hmax hy
  refine ⟨x, extreme_of_mix_b hx ?_, ?_⟩
  · intro u hu v hv a b ha hb hab he
    have huv : u = v := by
      by_contra hne'
      have hex : ∃ i, u i ≠ v i := by
        by_contra! hall
        exact hne' (funext hall)
      obtain ⟨i, hi⟩ := hex
      have hid (k : Fin n) :
          a * (u k - c k) ^ 2 + b * (v k - c k) ^ 2 =
            (x k - c k) ^ 2 + a * b * (u k - v k) ^ 2 := by
        have hk := congrFun he k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
        rw [← hk, show b = 1 - a by linarith]
        ring
      have hlt : f x < a * f u + b * f v := by
        unfold f
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_lt_sum ?_ ⟨i, Finset.mem_univ _, ?_⟩
        · intro k _
          rw [hid]
          exact le_add_of_nonneg_right
            (mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg _))
        · rw [hid]
          exact lt_add_of_pos_right _
            (mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hi)))
      have hle : a * f u + b * f v ≤ f x := by
        calc
          _ ≤ a * f x + b * f x :=
            add_le_add (mul_le_mul_of_nonneg_left (hmax' u hu) ha.le)
              (mul_le_mul_of_nonneg_left (hmax' v hv) hb.le)
          _ = f x := by rw [← add_mul, hab, one_mul]
      exact (not_lt_of_ge hle) hlt
    subst v
    rwa [← add_smul, hab, one_smul] at he
  · intro hxc z hz
    have hle := hmax' z hz
    rw [hxc, show f c = 0 by simp [f]] at hle
    change z = c
    funext i
    have hsingle : (z i - c i) ^ 2 ≤ f z :=
      Finset.single_le_sum (f := fun j => (z j - c j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have hzero := le_antisymm (hsingle.trans hle) (sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hzero)

private lemma three_extreme_not_collinear_b {n : ℕ}
    {S : Set (SpaceB n)} {x y z : SpaceB n}
    (hx : x ∈ S.extremePoints ℝ) (hy : y ∈ S.extremePoints ℝ)
    (hz : z ∈ S.extremePoints ℝ)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    z - x ∉ Submodule.span ℝ ({y - x} : Set (SpaceB n)) := by
  intro h
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp h
  have he : z = (1 - t) • x + t • y := by
    calc
      z = (z - x) + x := by abel
      _ = t • (y - x) + x := by rw [ht]
      _ = _ := by module
  rcases lt_trichotomy t 0 with hneg | hzero | hpos
  · have hd : 0 < 1 - t := by linarith
    have ha : 0 < (1 - t)⁻¹ := inv_pos.mpr hd
    have hb : 0 < (1 - t)⁻¹ * (-t) := mul_pos ha (neg_pos.mpr hneg)
    have hab : (1 - t)⁻¹ + (1 - t)⁻¹ * (-t) = 1 := by
      calc
        _ = (1 - t)⁻¹ * (1 - t) := by ring
        _ = 1 := inv_mul_cancel₀ hd.ne'
    have hm : (1 - t)⁻¹ • z + ((1 - t)⁻¹ * (-t)) • y = x := by
      rw [he, smul_add, smul_smul, inv_mul_cancel₀ hd.ne', one_smul,
        smul_smul, mul_neg, neg_smul]
      abel
    exact hxz (extreme_mix_left_b hx hz.1 hy.1 ha hb hab hm).symm
  · rw [hzero] at he
    exact hxz (by simpa using he.symm)
  · rcases lt_trichotomy t 1 with hlt | hone | hgt
    · exact hxz (extreme_mix_left_b hz hx.1 hy.1
        (sub_pos.mpr hlt) hpos (by ring) he.symm)
    · rw [hone] at he
      exact hyz (by simpa using he.symm)
    · have ha : 0 < t⁻¹ := inv_pos.mpr hpos
      have hb : 0 < t⁻¹ * (t - 1) := mul_pos ha (sub_pos.mpr hgt)
      have hab : t⁻¹ + t⁻¹ * (t - 1) = 1 := by
        calc
          _ = t⁻¹ * t := by ring
          _ = 1 := inv_mul_cancel₀ hpos.ne'
      have hm : t⁻¹ • z + (t⁻¹ * (t - 1)) • x = y := by
        rw [he, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hpos.ne',
          one_smul, show t - 1 = -(1 - t) by ring, mul_neg, neg_smul]
        abel
      exact hyz (extreme_mix_left_b hy hz.1 hx.1 ha hb hab hm).symm

private lemma three_extreme_face_subset_b {n : ℕ}
    {P L B : Set (SpaceB n)} (hL : IsFace P L) (hd : affineDim L = 2)
    {x y z : SpaceB n} (hx : x ∈ L.extremePoints ℝ)
    (hy : y ∈ L.extremePoints ℝ) (hz : z ∈ L.extremePoints ℝ)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hB : IsFace P B) (hxb : x ∈ B) (hyb : y ∈ B) (hzb : z ∈ B) :
    L ⊆ B := by
  obtain ⟨φ, _, he⟩ := hB.2.2
  have hzero (p : SpaceB n) (hp : p ∈ B) : φ p = 0 := by
    rw [he] at hp
    exact hp.2
  let K := vectorSpan ℝ L ⊓ LinearMap.ker φ.linear
  have hmem (p : SpaceB n) (hp : p ∈ L) (hpb : p ∈ B) :
      p - x ∈ K := by
    refine ⟨vsub_mem_vectorSpan ℝ hp hx.1, ?_⟩
    change φ.linear (p - x) = 0
    rw [affine_map_sub_b, hzero p hpb, hzero x hxb, sub_zero]
  have hline : Submodule.span ℝ ({y - x} : Set (SpaceB n)) ≤ K := by
    apply Submodule.span_le.mpr
    intro v hv
    rw [Set.mem_singleton_iff] at hv
    subst v
    exact hmem y hy.1 hyb
  have hdim : Module.finrank ℝ
      (Submodule.span ℝ ({y - x} : Set (SpaceB n))) = 1 := by
    exact finrank_span_singleton (sub_ne_zero.mpr hxy.symm)
  have hge : vectorSpan ℝ L ≤ K := by
    by_contra hnot
    have hlt : K < vectorSpan ℝ L := lt_of_le_not_ge inf_le_left hnot
    have hstrict := Submodule.finrank_lt_finrank_of_lt hlt
    change Module.finrank ℝ (vectorSpan ℝ L) = 2 at hd
    have hK : Module.finrank ℝ K < 2 := lt_of_lt_of_eq hstrict hd
    have hK' : Module.finrank ℝ K ≤ 1 := Nat.le_of_lt_succ hK
    have heq : Submodule.span ℝ ({y - x} : Set (SpaceB n)) = K :=
      Submodule.eq_of_le_of_finrank_le hline (hK'.trans hdim.ge)
    have hz' := hmem z hz.1 hzb
    rw [← heq] at hz'
    exact three_extreme_not_collinear_b hx hy hz hxy hxz hyz hz'
  intro p hp
  have hpx : p - x ∈ K := hge (vsub_mem_vectorSpan ℝ hp hx.1)
  have hker : p - x ∈ LinearMap.ker φ.linear := hpx.2
  rw [LinearMap.mem_ker, affine_map_sub_b, hzero x hxb, sub_zero] at hker
  rw [he]
  exact ⟨hL.1 hp, hker⟩

private lemma small_face_vertices_b {n : ℕ}
    {P L : Set (SpaceB n)}
    (hP : IsFullDimPolytope P) (hL : IsFace P L)
    (hd : affineDim L ≤ 2) :
    L.extremePoints ℝ ⊆ P.extremePoints ℝ ∧
    (L.extremePoints ℝ).Nonempty ∧
    (affineDim L = 1 →
      ∃ x ∈ L.extremePoints ℝ, ∃ y ∈ L.extremePoints ℝ, x ≠ y) ∧
    (affineDim L = 2 →
      ∀ x ∈ L.extremePoints ℝ, ∀ y ∈ L.extremePoints ℝ,
      ∀ z ∈ L.extremePoints ℝ, x ≠ y → x ≠ z → y ≠ z →
      ∀ B, IsFacet P B → x ∈ B → y ∈ B → z ∈ B → L ⊆ B) := by
  have hc := face_compact_b hP.1 hL
  have hne := hL.2.1
  obtain ⟨x, hx, _⟩ := farthest_extreme_b hc hne 0
  refine ⟨face_extreme_subset_b hL, ⟨x, hx⟩, ?_, ?_⟩
  · intro hd1
    obtain ⟨y, hy, hsingle⟩ := farthest_extreme_b hc hne x
    refine ⟨x, hx, y, hy, ?_⟩
    intro hxy
    have he : L = {x} :=
      Set.Subset.antisymm (hsingle hxy.symm) (Set.singleton_subset_iff.mpr hx.1)
    rw [he, affineDim, vectorSpan_singleton] at hd1
    simp at hd1
  · intro hd2 a ha b hb c hc' hab hac hbc B hB haB hbB hcB
    exact three_extreme_face_subset_b hL hd2 ha hb hc' hab hac hbc
      hB.1 haB hbB hcB

private lemma three_jumps_b {n : ℕ}
    {Λ : AddSubgroup (SpaceB n)} {P A L : Set (SpaceB n)}
    (D : ConeDataB Λ P A) (ht : ¬ TwoTransverseB P)
    (hdir : vectorSpan ℝ L ≤ vectorSpan ℝ A)
    {x y : SpaceB n} (hx : x ∈ P.extremePoints ℝ)
    (hy : y ∈ P.extremePoints ℝ) (hxL : x ∈ L) (hyL : y ∈ L)
    (hne : x ≠ y) :
    3 ≤ ∑ B ∈ D.J, jumpB (D.k B x) (D.k B y) := by
  by_contra! h
  let S := D.J.filter (fun B => D.k B x ≠ D.k B y)
  have hcard : S.card = ∑ B ∈ D.J, jumpB (D.k B x) (D.k B y) := by
    unfold S jumpB
    rw [← Finset.sum_filter]
    simp
  refine ht ⟨x, hx, y, hy, hne, S, by omega, ?_⟩
  intro B hB hBS
  by_cases hab : A ⊆ B
  · have hxy : x - y ∈ vectorSpan ℝ L := by
      exact vsub_mem_vectorSpan ℝ hxL hyL
    exact (vectorSpan_mono ℝ hab) (hdir hxy)
  · have hBJ := (D.memJ B).mpr ⟨hB, hab⟩
    apply (D.direction B hB x hx y hy).mp
    by_contra hne'
    exact hBS (Finset.mem_filter.mpr ⟨hBJ, hne'⟩)

private lemma four_vertex_budget_b {ι : Type*} (S : Finset ι)
    (a b c d : ι → ℕ)
    (ha : (∑ i ∈ S, a i) ≤ 2) (hb : (∑ i ∈ S, b i) ≤ 2)
    (hc : (∑ i ∈ S, c i) ≤ 2) (hd : (∑ i ∈ S, d i) ≤ 2)
    (hzero : ∀ i ∈ S,
      (a i = 0 → b i = 0 → c i = 0 → d i = 0) ∧
      (a i = 0 → b i = 0 → d i = 0 → c i = 0) ∧
      (a i = 0 → c i = 0 → d i = 0 → b i = 0) ∧
      (b i = 0 → c i = 0 → d i = 0 → a i = 0))
    (hab : 3 ≤ ∑ i ∈ S, jumpB (a i) (b i))
    (hac : 3 ≤ ∑ i ∈ S, jumpB (a i) (c i))
    (had : 3 ≤ ∑ i ∈ S, jumpB (a i) (d i))
    (hbc : 3 ≤ ∑ i ∈ S, jumpB (b i) (c i))
    (hbd : 3 ≤ ∑ i ∈ S, jumpB (b i) (d i))
    (hcd : 3 ≤ ∑ i ∈ S, jumpB (c i) (d i)) : False := by
  have hsum :
      (∑ i ∈ S, (jumpB (a i) (b i) + jumpB (a i) (c i) +
        jumpB (a i) (d i) + jumpB (b i) (c i) +
        jumpB (b i) (d i) + jumpB (c i) (d i))) ≤
      ∑ i ∈ S, 2 * (a i + b i + c i + d i) := by
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨h1, h2, h3, h4⟩ := hzero i hi
    exact four_jump_b _ _ _ _ h1 h2 h3 h4
  rw [← Finset.mul_sum] at hsum
  simp only [Finset.sum_add_distrib] at hsum
  omega

set_option maxHeartbeats 800000 in
private lemma transverse_exists_b {n : ℕ} (hn : 3 ≤ n)
    {Λ : AddSubgroup (SpaceB n)} {P A : Set (SpaceB n)}
    (hP : IsLatticePolytope Λ P) (hnt : HasNoTriangularTwoFace P)
    (hA : DistinguishedB Λ P A)
    (ih : SmallB (n - 1))
    (hv : normalizedLatticeVolume Λ P ≤ (3 : ℝ) / 2) :
    TwoTransverseB P := by
  obtain ⟨D⟩ := cone_data_exists_b hn hP hnt hA
  obtain ⟨L, hL, hdir, hdim, hbudget⟩ :=
    descent_budget_b hn hP hnt hA ih D hv
  obtain ⟨hsub, hne, hedge, hthree⟩ :=
    small_face_vertices_b hP.1 hL hdim
  by_contra ht
  have hcost (x : SpaceB n) (hx : x ∈ L.extremePoints ℝ) :
      2 * (∑ B ∈ D.J, D.k B x) < 3 * affineDim L :=
    hbudget x (hsub hx) hx.1
  have hj (x : SpaceB n) (hx : x ∈ L.extremePoints ℝ)
      (y : SpaceB n) (hy : y ∈ L.extremePoints ℝ) (hxy : x ≠ y) :
      3 ≤ ∑ B ∈ D.J, jumpB (D.k B x) (D.k B y) :=
    three_jumps_b D ht hdir (hsub hx) (hsub hy) hx.1 hy.1 hxy
  by_cases hd0 : affineDim L = 0
  · obtain ⟨x, hx⟩ := hne
    have h := hcost x hx
    omega
  by_cases hd1 : affineDim L = 1
  · obtain ⟨x, hx, y, hy, hxy⟩ := hedge hd1
    have hx' := hcost x hx
    have hy' := hcost y hy
    have hxy' := hj x hx y hy hxy
    have hle :
        (∑ B ∈ D.J, jumpB (D.k B x) (D.k B y)) ≤
        ∑ B ∈ D.J, (D.k B x + D.k B y) :=
      Finset.sum_le_sum fun _ _ => jump_le_b _ _
    rw [Finset.sum_add_distrib] at hle
    omega
  have hd2 : affineDim L = 2 := by omega
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hac, had, hbc, hbd, hcd⟩ :=
    four_points_b (hnt L ⟨hL, hd2⟩)
  have hcost' (x : SpaceB n) (hx : x ∈ L.extremePoints ℝ) :
      (∑ B ∈ D.J, D.k B x) ≤ 2 := by
    have h := hcost x hx
    omega
  have hz (B : Set (SpaceB n)) (hB : B ∈ D.J)
      (x : SpaceB n) (hx : x ∈ L.extremePoints ℝ)
      (y : SpaceB n) (hy : y ∈ L.extremePoints ℝ)
      (z : SpaceB n) (hz : z ∈ L.extremePoints ℝ)
      (w : SpaceB n) (hw : w ∈ L.extremePoints ℝ)
      (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
      D.k B x = 0 → D.k B y = 0 → D.k B z = 0 → D.k B w = 0 := by
    intro h1 h2 h3
    have hf := ((D.memJ B).mp hB).1
    have hLB := hthree hd2 x hx y hy z hz hxy hxz hyz B hf
      ((D.zero B hf x (hsub hx)).mp h1)
      ((D.zero B hf y (hsub hy)).mp h2)
      ((D.zero B hf z (hsub hz)).mp h3)
    exact (D.zero B hf w (hsub hw)).mpr (hLB hw.1)
  refine four_vertex_budget_b D.J
    (fun B => D.k B a) (fun B => D.k B b)
    (fun B => D.k B c) (fun B => D.k B d)
    (hcost' a ha) (hcost' b hb) (hcost' c hc) (hcost' d hd)
    ?_ (hj a ha b hb hab) (hj a ha c hc hac) (hj a ha d hd had)
    (hj b hb c hc hbc) (hj b hb d hd hbd) (hj c hc d hd hcd)
  intro B hB
  exact ⟨hz B hB a ha b hb c hc d hd hab hac hbc,
    hz B hB a ha b hb d hd c hc hab had hbd,
    hz B hB a ha c hc d hd b hb hac had hcd,
    hz B hB b hb c hc d hd a ha hbc hbd hcd⟩

private lemma polytope_convex_b {n : ℕ} {P : Set (SpaceB n)}
    (hP : IsPolytope P) : Convex ℝ P := by
  obtain ⟨S, rfl⟩ := hP
  exact convex_convexHull ℝ _

private lemma polytope_compact_b {n : ℕ} {P : Set (SpaceB n)}
    (hP : IsPolytope P) : IsCompact P := by
  obtain ⟨S, rfl⟩ := hP
  exact S.finite_toSet.isCompact_convexHull ℝ

private lemma polytope_hull_extreme_b {n : ℕ} {P : Set (SpaceB n)}
    (hP : IsPolytope P) :
    P = convexHull ℝ (P.extremePoints ℝ) := by
  apply Set.Subset.antisymm
  · intro x hx
    by_contra hnot
    obtain ⟨l, u, hlu, hu⟩ :=
      point_separation_b (convex_convexHull ℝ (P.extremePoints ℝ))
        ((finite_extreme_b hP).isCompact_convexHull ℝ).isClosed hnot
    obtain ⟨a, ha, hmin⟩ :=
      (polytope_compact_b hP).exists_isMinOn ⟨x, hx⟩
        l.continuous_of_finiteDimensional.continuousOn
    let f := offset_linear_b l a
    let F := {p ∈ P | f p = 0}
    have hF : IsFace P F := by
      refine ⟨fun _ hp => hp.1, ⟨a, ha, sub_self _⟩, f, ?_, rfl⟩
      exact fun _ hp => sub_nonneg.mpr (hmin hp)
    obtain ⟨y, hy, _⟩ :=
      farthest_extreme_b (face_compact_b hP hF) hF.2.1 0
    have hyP := face_extreme_subset_b hF hy
    have hyu := hu y (subset_convexHull ℝ _ hyP)
    have hya : l y = l a := sub_eq_zero.mp hy.1.2
    have hax : l a ≤ l x := hmin hx
    linarith
  · exact convexHull_min (fun _ hp => hp.1) (polytope_convex_b hP)

private lemma face_eq_of_dim_b {n : ℕ} {P F : Set (SpaceB n)}
    (hF : IsFace P F) (hd : affineDim P ≤ affineDim F) :
    F = P := by
  obtain ⟨hs, ⟨y, hy⟩, f, hf, he⟩ := hF
  apply Set.Subset.antisymm hs
  intro x hx
  have hspan : vectorSpan ℝ F = vectorSpan ℝ P :=
    Submodule.eq_of_le_of_finrank_le (vectorSpan_mono ℝ hs) hd
  have hyP := hs hy
  have hxy : x - y ∈ vectorSpan ℝ F := by
    rw [hspan]
    exact vsub_mem_vectorSpan ℝ hx hyP
  have hz (p : SpaceB n) (hp : p ∈ F) : f p = 0 := by
    rw [he] at hp
    exact hp.2
  have hk := affine_constant_direction_b hz hxy
  change f.linear (x - y) = 0 at hk
  rw [affine_difference_b, hz y hy, sub_zero] at hk
  rw [he]
  exact ⟨hx, hk⟩

private lemma four_extreme_hull_b {n : ℕ} {P : Set (SpaceB n)}
    (hP : IsPolytope P) (h4 : (P.extremePoints ℝ).ncard = 4)
    {a b c d : SpaceB n}
    (ha : a ∈ P.extremePoints ℝ) (hb : b ∈ P.extremePoints ℝ)
    (hc : c ∈ P.extremePoints ℝ) (hd : d ∈ P.extremePoints ℝ)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    P = convexHull ℝ ({a, b, c, d} : Set (SpaceB n)) := by
  have he : P.extremePoints ℝ = ({a, b, c, d} : Set (SpaceB n)) := by
    ext x
    constructor
    · intro hx
      by_contra hnot
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
      obtain ⟨hxa, hxb, hxc, hxd⟩ := hnot
      let T : Finset (SpaceB n) := {x, a, b, c, d}
      have hsub : (T : Set (SpaceB n)) ⊆ P.extremePoints ℝ := by
        intro z hz
        simp only [T, Finset.mem_coe, Finset.mem_insert,
          Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl
        · exact hx
        · exact ha
        · exact hb
        · exact hc
        · exact hd
      have hle := Set.ncard_le_ncard hsub (finite_extreme_b hP)
      have hcard : T.card = 5 := by
        simp [T, hxa, hxb, hxc, hxd, hab, hac, had, hbc, hbd, hcd]
      rw [Set.ncard_coe_finset, hcard, h4] at hle
      omega
    · intro hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc
      · exact hd
  calc
    P = convexHull ℝ (P.extremePoints ℝ) := polytope_hull_extreme_b hP
    _ = _ := by rw [he]

private lemma weighted_three_b {n : ℕ} {S : Set (SpaceB n)}
    (hc : Convex ℝ S) {x y z p : SpaceB n}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    {a b c : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc' : 0 ≤ c)
    (he : a • x + b • y + c • z = (a + b + c) • p) :
    p ∈ S := by
  have hab : 0 < a + b := by linarith
  have habc : 0 < a + b + c := by linarith
  have hxy : (a + b)⁻¹ • (a • x + b • y) ∈ S := by
    rw [smul_add, smul_smul, smul_smul]
    exact hc hx hy (mul_nonneg (inv_pos.mpr hab).le ha.le)
      (mul_nonneg (inv_pos.mpr hab).le hb)
      (by rw [← mul_add, inv_mul_cancel₀ hab.ne'])
  have hp := hc hxy hz
    (mul_nonneg (inv_pos.mpr habc).le hab.le)
    (mul_nonneg (inv_pos.mpr habc).le hc')
    (by rw [← mul_add, inv_mul_cancel₀ habc.ne'])
  rw [smul_smul, mul_assoc, mul_inv_cancel₀ hab.ne', mul_one,
    ← smul_smul, ← smul_add, he, smul_smul,
    inv_mul_cancel₀ habc.ne', one_smul] at hp
  exact hp

private lemma positive_combo_three_b {n : ℕ} {S : Set (SpaceB n)}
    (hc : Convex ℝ S) {x y z : SpaceB n}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc' : 0 ≤ c)
    (hs : a + b + c = 1) :
    a • x + b • y + c • z ∈ S := by
  rcases ha.eq_or_lt with ha0 | ha'
  · have hbc : b + c = 1 := by linarith
    rw [← ha0, zero_smul, zero_add]
    exact hc hy hz hb hc' hbc
  · exact weighted_three_b hc hx hy hz ha' hb hc'
      (by rw [hs, one_smul])

private lemma diagonal_interior_b {n : ℕ} {P : Set (SpaceB n)}
    (hP : Convex ℝ P) {a b c d : SpaceB n}
    (ha : a ∈ P.extremePoints ℝ) (hb : b ∈ P.extremePoints ℝ)
    (hc : c ∈ P.extremePoints ℝ) (hd : d ∈ P.extremePoints ℝ)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d)
    {s t : ℝ} (ht : t < 0)
    (he : d - a = s • (b - a) + t • (c - a)) :
    0 < s ∧ s < 1 - t := by
  have hd' : d = s • (b - a) + t • (c - a) + a := by
    rw [← he, sub_add_cancel]
  constructor
  · by_contra! hs
    have hm : a ∈ P \ {a} := by
      apply weighted_three_b (convex_remove_extreme_b hP ha)
        (show d ∈ P \ {a} from ⟨hd.1, had.symm⟩)
        (show b ∈ P \ {a} from ⟨hb.1, hab.symm⟩)
        (show c ∈ P \ {a} from ⟨hc.1, hac.symm⟩)
        (show (0 : ℝ) < 1 by norm_num) (neg_nonneg.mpr hs)
        (neg_nonneg.mpr ht.le)
      rw [hd']
      module
    exact hm.2 rfl
  · by_contra! hs
    have hm : b ∈ P \ {b} := by
      apply weighted_three_b (convex_remove_extreme_b hP hb)
        (show d ∈ P \ {b} from ⟨hd.1, hbd.symm⟩)
        (show a ∈ P \ {b} from ⟨ha.1, hab⟩)
        (show c ∈ P \ {b} from ⟨hc.1, hbc.symm⟩)
        (show (0 : ℝ) < 1 by norm_num)
        (show 0 ≤ s + t - 1 by linarith) (neg_nonneg.mpr ht.le)
      rw [hd']
      module
    exact hm.2 rfl

private lemma plane_pair_chart_b (o u v : SpaceB 2)
    (hu : u ≠ 0)
    (hv : v ∉ Submodule.span ℝ ({u} : Set (SpaceB 2))) :
    ∃ e : SpaceB 2 ≃ᵃ[ℝ] SpaceB 2,
      ∀ x, e x = x 0 • u + x 1 • v + o := by
  let f : SpaceB 2 →ₗ[ℝ] SpaceB 2 :=
    { toFun := fun x => x 0 • u + x 1 • v
      map_add' := by
        intro x y
        simp only [Pi.add_apply, add_smul]
        abel
      map_smul' := by
        intro c x
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          smul_add, smul_smul] }
  have hz (x : SpaceB 2) (hx : f x = 0) : x = 0 := by
    change x 0 • u + x 1 • v = 0 at hx
    have hx1 : x 1 = 0 := by
      by_contra hn
      apply hv
      apply Submodule.mem_span_singleton.mpr
      refine ⟨(x 1)⁻¹ * (-x 0), ?_⟩
      have hh : (-x 0) • u = x 1 • v := by
        rw [neg_smul]
        calc
          -(x 0 • u) = -(x 0 • u) + (x 0 • u + x 1 • v) := by
            rw [hx, add_zero]
          _ = x 1 • v := by abel
      rw [← smul_smul, hh, smul_smul, inv_mul_cancel₀ hn, one_smul]
    rw [hx1, zero_smul, add_zero] at hx
    have hx0 : x 0 = 0 := (smul_eq_zero.mp hx).resolve_right hu
    funext i
    fin_cases i
    · exact hx0
    · exact hx1
  have hinj : Function.Injective f := by
    intro x y he
    apply sub_eq_zero.mp
    apply hz
    rw [map_sub, he, sub_self]
  have hsurj : Function.Surjective f := by
    first
      | exact (LinearMap.injective_iff_surjective).mp hinj
      | exact (LinearMap.injective_iff_surjective f).mp hinj
  let L := LinearEquiv.ofBijective f ⟨hinj, hsurj⟩
  let e : SpaceB 2 ≃ᵃ[ℝ] SpaceB 2 :=
    { toFun := fun x => L x + o
      invFun := fun y => L.symm (y - o)
      left_inv := by
        intro x
        simp
      right_inv := by
        intro y
        simp
      linear := L
      map_vadd' := by
        intro x y
        change L (y + x) + o = L y + (L x + o)
        rw [map_add, add_assoc] }
  exact ⟨e, fun _ => rfl⟩

private lemma plane_diagonal_b {P : Set (SpaceB 2)}
    (hP : IsPolytope P) (h4 : (P.extremePoints ℝ).ncard = 4) :
    ∃ a ∈ P.extremePoints ℝ, ∃ b ∈ P.extremePoints ℝ,
    ∃ c ∈ P.extremePoints ℝ, ∃ d ∈ P.extremePoints ℝ,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      ∃ s t : ℝ, t < 0 ∧
        d - a = s • (b - a) + t • (c - a) := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hac, had, hbc, hbd, hcd⟩ :=
    four_points_b h4.ge
  obtain ⟨e, he⟩ := plane_pair_chart_b a (b - a) (c - a)
    (sub_ne_zero.mpr hab.symm)
    (three_extreme_not_collinear_b ha hb hc hab hac hbc)
  let s := e.symm d 0
  let t := e.symm d 1
  have hd' : d = s • (b - a) + t • (c - a) + a := by
    exact (e.apply_symm_apply d).symm.trans (he (e.symm d))
  by_cases ht : t < 0
  · refine ⟨a, ha, b, hb, c, hc, d, hd, hab, hac, had, hbc, hbd, hcd,
      s, t, ht, ?_⟩
    exact sub_eq_iff_eq_add.mpr hd'
  by_cases hs : s < 0
  · refine ⟨a, ha, c, hc, b, hb, d, hd, hac, hab, had, hbc.symm, hcd, hbd,
      t, s, hs, ?_⟩
    rw [add_comm]
    exact sub_eq_iff_eq_add.mpr hd'
  have hsum : 1 - s - t < 0 := by
    by_contra! hsum
    have hm := positive_combo_three_b
      (convex_remove_extreme_b (polytope_convex_b hP) hd)
      (show a ∈ P \ {d} from ⟨ha.1, had⟩)
      (show b ∈ P \ {d} from ⟨hb.1, hbd⟩)
      (show c ∈ P \ {d} from ⟨hc.1, hcd⟩)
      hsum (le_of_not_gt hs) (le_of_not_gt ht) (by ring)
    apply hm.2
    change (1 - s - t) • a + s • b + t • c = d
    rw [hd']
    module
  refine ⟨b, hb, c, hc, a, ha, d, hd, hbc, hab.symm, hbd, hac.symm, hcd,
    had, t, 1 - s - t, hsum, ?_⟩
  rw [hd']
  module

private lemma parallelogram_central_b {n : ℕ} {P : Set (SpaceB n)}
    (hP : IsPolytope P) (h4 : (P.extremePoints ℝ).ncard = 4)
    {a b c d : SpaceB n}
    (ha : a ∈ P.extremePoints ℝ) (hb : b ∈ P.extremePoints ℝ)
    (hc : c ∈ P.extremePoints ℝ) (hd : d ∈ P.extremePoints ℝ)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (he : a + b = c + d) :
    IsCentrallySymmetric P := by
  have hh := four_extreme_hull_b hP h4 ha hb hc hd hab hac had hbc hbd hcd
  have hconv := polytope_convex_b hP
  let S := {x : SpaceB n | a + b - x ∈ P}
  have hs : Convex ℝ S := by
    intro x hx y hy r t hr ht hrt
    change a + b - x ∈ P at hx
    change a + b - y ∈ P at hy
    change a + b - (r • x + t • y) ∈ P
    have hmix := hconv hx hy hr ht hrt
    have heq : r • (a + b - x) + t • (a + b - y) =
        a + b - (r • x + t • y) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hrt, one_smul]
    rwa [heq] at hmix
  have hgen : ({a, b, c, d} : Set (SpaceB n)) ⊆ S := by
    intro x hx
    change a + b - x ∈ P
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · simpa using hb.1
    · simpa using ha.1
    · rw [he]
      simpa using hd.1
    · rw [he]
      simpa using hc.1
  have hmap (x : SpaceB n) (hx : x ∈ P) : a + b - x ∈ P := by
    rw [hh] at hx
    exact convexHull_min hgen hs hx
  refine ⟨(2 : ℝ)⁻¹ • (a + b), ?_⟩
  intro x
  rw [smul_smul, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]
  exact ⟨fun hx => by simpa using hmap _ hx, hmap x⟩

private lemma planar_scaled_integrality_b
    (G : SpaceB 2 ≃ₗ[ℝ] SpaceB 2)
    (hG : ∀ j, G (Pi.basisFun ℝ (Fin 2) j) ∈ integerLattice 2)
    {s t : ℝ}
    (hw : s • G (Pi.basisFun ℝ (Fin 2) 0) +
      t • G (Pi.basisFun ℝ (Fin 2) 1) ∈ integerLattice 2) :
    ∃ S T : ℤ,
      |LinearMap.det G.toLinearMap| * s = (S : ℝ) ∧
      |LinearMap.det G.toLinearMap| * t = (T : ℝ) := by
  let u := G (Pi.basisFun ℝ (Fin 2) 0)
  let v := G (Pi.basisFun ℝ (Fin 2) 1)
  let w := s • u + t • v
  obtain ⟨a, ha⟩ : ∃ a : ℤ, u 0 = (a : ℝ) := hG 0 0
  obtain ⟨b, hb⟩ : ∃ b : ℤ, u 1 = (b : ℝ) := hG 0 1
  obtain ⟨c, hc⟩ : ∃ c : ℤ, v 0 = (c : ℝ) := hG 1 0
  obtain ⟨d, hd⟩ : ∃ d : ℤ, v 1 = (d : ℝ) := hG 1 1
  obtain ⟨p, hp⟩ : ∃ p : ℤ, w 0 = (p : ℝ) := hw 0
  obtain ⟨q, hq⟩ : ∃ q : ℤ, w 1 = (q : ℝ) := hw 1
  have hdG : LinearMap.det G.toLinearMap = u 0 * v 1 - v 0 * u 1 := by
    rw [← det_columns_b, Matrix.det_fin_two]
    rfl
  have hp' : (p : ℝ) = s * u 0 + t * v 0 := hp.symm
  have hq' : (q : ℝ) = s * u 1 + t * v 1 := hq.symm
  have hs : LinearMap.det G.toLinearMap * s =
      ((p * d - c * q : ℤ) : ℝ) := by
    rw [hdG]
    push_cast
    rw [hp', hq', ← hd, ← hc]
    ring
  have ht : LinearMap.det G.toLinearMap * t =
      ((a * q - p * b : ℤ) : ℝ) := by
    rw [hdG]
    push_cast
    rw [hp', hq', ← ha, ← hb]
    ring
  rcases le_total 0 (LinearMap.det G.toLinearMap) with h | h
  · exact ⟨_, _, by rwa [abs_of_nonneg h], by rwa [abs_of_nonneg h]⟩
  · refine ⟨-(p * d - c * q), -(a * q - p * b), ?_, ?_⟩
    · rw [abs_of_nonpos h, neg_mul, hs, Int.cast_neg]
    · rw [abs_of_nonpos h, neg_mul, ht, Int.cast_neg]

private lemma planar_unimodular_b
    (G : SpaceB 2 ≃ₗ[ℝ] SpaceB 2)
    (hG : ∀ j, G (Pi.basisFun ℝ (Fin 2) j) ∈ integerLattice 2)
    (hd : |LinearMap.det G.toLinearMap| = 1) :
    G '' (integerLattice 2 : Set (SpaceB 2)) =
      (integerLattice 2 : Set (SpaceB 2)) := by
  have hdecomp (x : SpaceB 2) :
      x = x 0 • Pi.basisFun ℝ (Fin 2) 0 +
        x 1 • Pi.basisFun ℝ (Fin 2) 1 := by
    funext i
    fin_cases i <;> simp [Pi.basisFun_apply, Pi.single_apply]
  have hg (x : SpaceB 2) :
      G x = x 0 • G (Pi.basisFun ℝ (Fin 2) 0) +
        x 1 • G (Pi.basisFun ℝ (Fin 2) 1) := by
    calc
      G x = G (x 0 • Pi.basisFun ℝ (Fin 2) 0 +
          x 1 • Pi.basisFun ℝ (Fin 2) 1) := congrArg G (hdecomp x)
      _ = _ := by rw [map_add, map_smul, map_smul]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨a, ha⟩ := hx 0
    obtain ⟨b, hb⟩ := hx 1
    rw [hg, ha, hb]
    have h0 := (integerLattice 2).zsmul_mem (hG 0) a
    have h1 := (integerLattice 2).zsmul_mem (hG 1) b
    rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
    exact (integerLattice 2).add_mem h0 h1
  · intro hy
    let x := G.symm y
    have hxy : G x = y := G.apply_symm_apply y
    have hm : x 0 • G (Pi.basisFun ℝ (Fin 2) 0) +
        x 1 • G (Pi.basisFun ℝ (Fin 2) 1) ∈ integerLattice 2 := by
      rw [← hg, hxy]
      exact hy
    obtain ⟨a, b, ha, hb⟩ := planar_scaled_integrality_b G hG hm
    rw [hd, one_mul] at ha hb
    refine ⟨x, ?_, hxy⟩
    intro i
    fin_cases i
    · exact ⟨a, ha⟩
    · exact ⟨b, hb⟩

private lemma diagonal_arithmetic_b
    {D s t : ℝ} (hD : 1 ≤ D) (ht : t < 0)
    (hs : 0 < s) (hs' : s < 1 - t)
    (hvol : D * (1 - t) ≤ 3)
    (hint : ∃ k : ℤ, D = (k : ℝ))
    (hcoeff : ∃ S T : ℤ, D * s = (S : ℝ) ∧ D * t = (T : ℝ)) :
    (D = 1 ∧ s = 1 ∧ t = -1) ∨
    (D = 1 ∧ s = 1 ∧ t = -2) ∨
    (D = 1 ∧ s = 2 ∧ t = -2) ∨
    (D = 2 ∧ s = 1 / 2 ∧ t = -(1 / 2)) ∨
    (D = 2 ∧ s = 1 ∧ t = -(1 / 2)) := by
  obtain ⟨k, hk⟩ := hint
  obtain ⟨S, T, hS, hT⟩ := hcoeff
  have hD0 : 0 < D := by linarith
  have hk' : (1 : ℤ) ≤ k := by
    exact_mod_cast (show (1 : ℝ) ≤ (k : ℝ) by linarith)
  have hT' : T < 0 := by
    exact_mod_cast (show (T : ℝ) < 0 by
      rw [← hT]
      exact mul_neg_of_pos_of_neg hD0 ht)
  have hS' : 0 < S := by
    exact_mod_cast (show (0 : ℝ) < (S : ℝ) by
      rw [← hS]
      exact mul_pos hD0 hs)
  have hsum : k - T ≤ 3 := by
    have hh : (k : ℝ) - T ≤ 3 := by nlinarith
    exact_mod_cast hh
  have hlt : S < k - T := by
    have hh := mul_lt_mul_of_pos_left hs' hD0
    have hh' : (S : ℝ) < (k : ℝ) - T := by nlinarith
    exact_mod_cast hh'
  have hcases :
      (k = 1 ∧ S = 1 ∧ T = -1) ∨
      (k = 1 ∧ S = 1 ∧ T = -2) ∨
      (k = 1 ∧ S = 2 ∧ T = -2) ∨
      (k = 2 ∧ S = 1 ∧ T = -1) ∨
      (k = 2 ∧ S = 2 ∧ T = -1) := by omega
  rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · left
    norm_num at hk hS hT
    rw [hk] at hS hT
    exact ⟨hk, by linarith, by linarith⟩
  · right; left
    norm_num at hk hS hT
    rw [hk] at hS hT
    exact ⟨hk, by linarith, by linarith⟩
  · right; right; left
    norm_num at hk hS hT
    rw [hk] at hS hT
    exact ⟨hk, by linarith, by linarith⟩
  · right; right; right; left
    norm_num at hk hS hT
    rw [hk] at hS hT
    exact ⟨hk, by linarith, by linarith⟩
  · right; right; right; right
    norm_num at hk hS hT
    rw [hk] at hS hT
    exact ⟨hk, by linarith, by linarith⟩

private def unit_triangle_b : Set (SpaceB 2) :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1}

private lemma unit_triangle_measurable_b :
    MeasurableSet unit_triangle_b := by
  have h0 : IsClosed {x : SpaceB 2 | 0 ≤ x 0} :=
    isClosed_le continuous_const (continuous_apply 0)
  have h1 : IsClosed {x : SpaceB 2 | 0 ≤ x 1} :=
    isClosed_le continuous_const (continuous_apply 1)
  have hs : IsClosed {x : SpaceB 2 | x 0 + x 1 ≤ 1} :=
    isClosed_le ((continuous_apply 0).add (continuous_apply 1)) continuous_const
  exact (h0.inter (h1.inter hs)).measurableSet

private lemma unit_triangle_finite_b :
    volume unit_triangle_b ≠ ⊤ := by
  have hs : unit_triangle_b ⊆ Set.Icc (0 : SpaceB 2) 1 := by
    rintro x ⟨h0, h1, hs⟩
    constructor
    · intro i
      fin_cases i
      · exact h0
      · exact h1
    · intro i
      fin_cases i
      · change x 0 ≤ 1
        linarith
      · change x 1 ≤ 1
        linarith
  exact ne_top_of_le_ne_top isCompact_Icc.measure_ne_top (measure_mono hs)

private lemma unit_triangle_lower_b :
    1 ≤ 2 * volume.real unit_triangle_b := by
  let g : SpaceB 2 →ₗ[ℝ] SpaceB 2 := -LinearMap.id
  let R := g '' ((fun y : SpaceB 2 => 1 + y) ⁻¹' unit_triangle_b)
  have hg : ∀ x, g (g x) = x := fun x => neg_neg x
  have hr : volume R = volume unit_triangle_b := by
    unfold R
    rw [involution_volume_b g hg, translate_volume_b]
  have hsub : unitCube 2 ⊆ unit_triangle_b ∪ R := by
    intro x hx
    obtain ⟨h0, h0'⟩ := hx 0
    obtain ⟨h1, h1'⟩ := hx 1
    rcases le_total (x 0 + x 1) 1 with hs | hs
    · exact Or.inl ⟨h0, h1, hs⟩
    · right
      refine ⟨-x, ?_, neg_neg x⟩
      change 1 + -x ∈ unit_triangle_b
      simp only [unit_triangle_b, Set.mem_setOf_eq, Pi.add_apply,
        Pi.one_apply, Pi.neg_apply]
      exact ⟨by linarith, by linarith, by linarith⟩
  have hle := (measure_mono (μ := volume) hsub).trans
    (measure_union_le unit_triangle_b R)
  rw [hr] at hle
  have hfin := unit_triangle_finite_b
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin, hfin⟩) hle
  rw [ENNReal.toReal_add hfin hfin] at hreal
  change volume.real (unitCube 2) ≤
    volume.real unit_triangle_b + volume.real unit_triangle_b at hreal
  rw [unit_cube_volume_b] at hreal
  linarith

private noncomputable def triangle_map_b (s t : ℝ) :
    SpaceB 2 →ₗ[ℝ] SpaceB 2 where
  toFun x := ![x 0 + s * x 1, t * x 1]
  map_add' := by
    intro x y
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' := by
    intro c x
    funext i
    fin_cases i <;> simp <;> ring

private lemma triangle_map_det_b (s t : ℝ) :
    LinearMap.det (triangle_map_b s t) = t := by
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2)), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, triangle_map_b, Pi.basisFun_apply,
    Pi.single_apply]

private lemma triangle_overlap_null_b (s t : ℝ) (ht : t < 0) :
    volume (triangle_map_b s t '' unit_triangle_b ∩ unit_triangle_b) = 0 := by
  have hsub : triangle_map_b s t '' unit_triangle_b ∩ unit_triangle_b ⊆
      Set.Icc (0 : SpaceB 2) ![1, 0] := by
    rintro x ⟨⟨y, hy, rfl⟩, hx⟩
    obtain ⟨hx0, hx1, hsum⟩ := hx
    have hneg : triangle_map_b s t y 1 ≤ 0 := by
      change t * y 1 ≤ 0
      exact mul_nonpos_of_nonpos_of_nonneg ht.le hy.2.1
    constructor
    · intro i
      fin_cases i
      · exact hx0
      · exact hx1
    · intro i
      fin_cases i
      · change triangle_map_b s t y 0 ≤ 1
        linarith
      · exact hneg
  apply measure_mono_null hsub
  rw [Real.volume_Icc_pi, Fin.prod_univ_two]
  norm_num

private lemma affine_image_compact_b {n : ℕ}
    (e : SpaceB n ≃ᵃ[ℝ] SpaceB n)
    {P : Set (SpaceB n)} (hc : IsCompact P) :
    IsCompact (e '' P) := by
  have he : ⇑e = fun x => e.linear x + e 0 :=
    funext (affine_eval_b e)
  have hcont : Continuous e := by
    rw [he]
    exact e.linear.toLinearMap.continuous_of_finiteDimensional.add continuous_const
  exact hc.image hcont

set_option maxHeartbeats 800000 in
private lemma planar_diagonal_volume_b
    {P : Set (SpaceB 2)} (hP : IsPolytope P)
    {a b c d : SpaceB 2}
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P)
    (e : SpaceB 2 ≃ᵃ[ℝ] SpaceB 2)
    (he : ∀ x, e x = x 0 • (b - a) + x 1 • (c - a) + a)
    {s t : ℝ} (ht : t < 0)
    (hrel : d - a = s • (b - a) + t • (c - a)) :
    1 - t ≤ 2 * volume.real (e.symm '' P) := by
  let Q := e.symm '' P
  let U := unit_triangle_b
  let V := triangle_map_b s t '' U
  have hcP := polytope_convex_b hP
  have hU : U ⊆ Q := by
    intro x hx
    obtain ⟨hx0, hx1, hxsum⟩ := hx
    have hm := positive_combo_three_b hcP ha hb hc
      (show 0 ≤ 1 - x 0 - x 1 by linarith) hx0 hx1 (by ring)
    refine ⟨e x, ?_, e.symm_apply_apply x⟩
    rw [he]
    convert hm using 1
    module
  have hV : V ⊆ Q := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hx0, hx1, hxsum⟩ := hx
    have hm := positive_combo_three_b hcP ha hb hd
      (show 0 ≤ 1 - x 0 - x 1 by linarith) hx0 hx1 (by ring)
    refine ⟨e (triangle_map_b s t x), ?_, e.symm_apply_apply _⟩
    have hd' : d = s • (b - a) + t • (c - a) + a :=
      sub_eq_iff_eq_add.mp hrel
    rw [he]
    change (x 0 + s * x 1) • (b - a) + (t * x 1) • (c - a) + a ∈ P
    rw [hd'] at hm
    convert hm using 1
    module
  have hfinQ : volume Q ≠ ⊤ :=
    (affine_image_compact_b e.symm (polytope_compact_b hP)).measure_ne_top
  have hfinV : volume V ≠ ⊤ :=
    ne_top_of_le_ne_top hfinQ (measure_mono hV)
  have hfinU : volume U ≠ ⊤ := unit_triangle_finite_b
  have hinter : volume (V ∩ U) = 0 := triangle_overlap_null_b s t ht
  have hadd : volume (V ∪ U) + volume (V ∩ U) = volume V + volume U :=
    measure_union_add_inter V unit_triangle_measurable_b
  rw [hinter, add_zero] at hadd
  have hle : volume V + volume U ≤ volume Q := by
    rw [← hadd]
    exact measure_mono (Set.union_subset hV hU)
  have hreal := ENNReal.toReal_mono hfinQ hle
  rw [ENNReal.toReal_add hfinV hfinU] at hreal
  change volume.real V + volume.real U ≤ volume.real Q at hreal
  have hvol : volume.real V = -t * volume.real U := by
    change (volume (triangle_map_b s t '' U)).toReal = _
    rw [Measure.addHaar_image_linearMap, triangle_map_det_b,
      abs_of_neg ht, ENNReal.toReal_mul, ENNReal.toReal_ofReal (neg_nonneg.mpr ht.le)]
    rfl
  have hlow : 1 ≤ 2 * volume.real U := unit_triangle_lower_b
  have hmul := mul_le_mul_of_nonneg_left hlow (show 0 ≤ 1 - t by linarith)
  change 1 - t ≤ 2 * volume.real Q
  rw [hvol] at hreal
  nlinarith only [hmul, hreal]

private lemma planar_prism_eq_b :
    trapezoidPrism (n := 2) (by decide) = trapezoid2D := by
  ext x
  change (![x 0, x 1] ∈ trapezoid2D ∧
    ∀ i : Fin 2, 2 ≤ i.val → x i ∈ Set.Icc (0 : ℝ) 1) ↔ x ∈ trapezoid2D
  have he : ![x 0, x 1] = x := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact ⟨fun h => h.1, fun h => ⟨h, fun i hi => by omega⟩⟩

private lemma planar_long_chart_b {a b c d : SpaceB 2}
    (he : b - d = (2 : ℝ) • (c - a))
    (e : SpaceB 2 ≃ᵃ[ℝ] SpaceB 2)
    (heval : ∀ x, e x = x 0 • (c - a) + x 1 • (a - d) + d) :
    e '' trapezoid2D = convexHull ℝ ({d, b, c, a} : Set (SpaceB 2)) := by
  have h00 : e ![(0 : ℝ), 0] = d := by simp [heval]
  have h20 : e ![(2 : ℝ), 0] = b := by
    rw [heval]
    change (2 : ℝ) • (c - a) + (0 : ℝ) • (a - d) + d = b
    rw [zero_smul, add_zero, ← he, sub_add_cancel]
  have h11 : e ![(1 : ℝ), 1] = c := by
    rw [heval]
    change (1 : ℝ) • (c - a) + (1 : ℝ) • (a - d) + d = c
    rw [one_smul, one_smul]
    abel
  have h01 : e ![(0 : ℝ), 1] = a := by
    rw [heval]
    change (0 : ℝ) • (c - a) + (1 : ℝ) • (a - d) + d = a
    rw [zero_smul, zero_add, one_smul, sub_add_cancel]
  unfold trapezoid2D
  change e.toAffineMap '' convexHull ℝ _ = _
  rw [AffineMap.image_convexHull]
  have him : e.toAffineMap ''
      ({![(0 : ℝ), 0], ![2, 0], ![1, 1], ![0, 1]} : Set (SpaceB 2)) =
      ({d, b, c, a} : Set (SpaceB 2)) := by
    change e '' _ = _
    simp only [Set.image_insert_eq, Set.image_singleton, h00, h20, h11, h01]
  rw [him]

set_option maxHeartbeats 800000 in
private lemma planar_long_edge_b
    {Λ : AddSubgroup (SpaceB 2)} {P : Set (SpaceB 2)}
    (hP : IsLatticePolytope Λ P)
    (h4 : (P.extremePoints ℝ).ncard = 4)
    (hv : normalizedLatticeVolume Λ P ≤ (3 : ℝ) / 2)
    {a b c d : SpaceB 2}
    (ha : a ∈ P.extremePoints ℝ) (hb : b ∈ P.extremePoints ℝ)
    (hc : c ∈ P.extremePoints ℝ) (hd : d ∈ P.extremePoints ℝ)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (he : b - d = (2 : ℝ) • (c - a)) :
    IsLatticeAffineEquiv Λ P (trapezoidPrism (n := 2) (by decide)) := by
  have hca : c - a ≠ 0 := sub_ne_zero.mpr hac.symm
  have hind : a - d ∉ Submodule.span ℝ ({c - a} : Set (SpaceB 2)) := by
    intro hm
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hm
    apply three_extreme_not_collinear_b hd hb ha hbd.symm had.symm hab.symm
    apply Submodule.mem_span_singleton.mpr
    refine ⟨r / 2, ?_⟩
    rw [he, smul_smul, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact hr
  obtain ⟨e, heval⟩ := plane_pair_chart_b d (c - a) (a - d) hca hind
  have him : e '' trapezoidPrism (n := 2) (by decide) = P := by
    rw [planar_prism_eq_b, planar_long_chart_b he e heval]
    exact (four_extreme_hull_b hP.1.1 h4 hd hb hc ha
      hbd.symm hcd.symm had.symm hbc hab.symm hac.symm).symm
  obtain ⟨L, hL⟩ := lattice_coordinates_b hP.2.1
  let G := e.linear.trans L
  have hdiff (x : SpaceB 2) (hx : x ∈ P.extremePoints ℝ)
      (y : SpaceB 2) (hy : y ∈ P.extremePoints ℝ) :
      L (x - y) ∈ integerLattice 2 := by
    obtain ⟨v, _, hv'⟩ := hP.2.2
    have hh := Λ.sub_mem (hv' x hx) (hv' y hy)
    rw [show x - v - (y - v) = x - y by abel] at hh
    change L (x - y) ∈ (integerLattice 2 : Set (SpaceB 2))
    rw [← hL]
    exact ⟨_, hh, rfl⟩
  have hlin (x : SpaceB 2) :
      e.linear x = x 0 • (c - a) + x 1 • (a - d) := by
    have h0 : e 0 = d := by simp [heval]
    have hh := affine_eval_b e x
    rw [heval x, h0] at hh
    exact (add_right_cancel hh).symm
  have hG : ∀ j, G (Pi.basisFun ℝ (Fin 2) j) ∈ integerLattice 2 := by
    intro j
    fin_cases j
    · change L (e.linear (Pi.basisFun ℝ (Fin 2) 0)) ∈ integerLattice 2
      have he0 : e.linear (Pi.basisFun ℝ (Fin 2) 0) = c - a := by
        simp [hlin, Pi.basisFun_apply, Pi.single_apply]
      rw [he0]
      exact hdiff c hc a ha
    · change L (e.linear (Pi.basisFun ℝ (Fin 2) 1)) ∈ integerLattice 2
      have he1 : e.linear (Pi.basisFun ℝ (Fin 2) 1) = a - d := by
        simp [hlin, Pi.basisFun_apply, Pi.single_apply]
      rw [he1]
      exact hdiff a ha d hd
  have hvol : normalizedLatticeVolume Λ P =
      |LinearMap.det G.toLinearMap| * ((3 : ℝ) / 2) := by
    rw [normalized_image_b _ L.toAffineEquiv hL, ← him, Set.image_image]
    change volume.real ((e.trans L.toAffineEquiv) ''
      trapezoidPrism (n := 2) (by decide)) = _
    rw [affine_volume_b, trapezoid_prism_volume_b]
    rfl
  have hdet : |LinearMap.det G.toLinearMap| = 1 := by
    have hlow := integral_det_lower_b G hG
    linarith
  have huni := planar_unimodular_b G hG hdet
  have heL : e.linear '' (integerLattice 2 : Set (SpaceB 2)) =
      (Λ : Set (SpaceB 2)) := by
    have hh : L '' (e.linear '' (integerLattice 2 : Set (SpaceB 2))) =
        L '' (Λ : Set (SpaceB 2)) := by
      rw [Set.image_image, hL]
      exact huni
    have hh' := congrArg (fun S : Set (SpaceB 2) => L.symm '' S) hh
    simpa only [Set.image_image, LinearEquiv.symm_apply_apply, Set.image_id'] using hh'
  refine ⟨e.symm, ?_, ?_⟩
  · change e.linear.symm '' (Λ : Set (SpaceB 2)) = _
    rw [← heL, Set.image_image]
    simp
  · rw [← him, Set.image_image]
    simp

set_option maxHeartbeats 1200000 in
private lemma planar_classification_b
    {Λ : AddSubgroup (SpaceB 2)} {P R : Set (SpaceB 2)}
    (hP : IsLatticePolytope Λ P) (hR : IsTwoFace P R)
    (h4 : (R.extremePoints ℝ).ncard = 4)
    (hcs : ¬ IsCentrallySymmetric R)
    (hv : normalizedLatticeVolume Λ P ≤ (3 : ℝ) / 2) :
    IsLatticeAffineEquiv Λ P (trapezoidPrism (n := 2) (by decide)) := by
  have heq : R = P :=
    face_eq_of_dim_b hR.1 ((affine_dim_bound_b P).trans hR.2.ge)
  subst R
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hac, had, hbc, hbd, hcd,
    s, t, ht, hrel⟩ := plane_diagonal_b hP.1.1 h4
  obtain ⟨hs, hs'⟩ := diagonal_interior_b (polytope_convex_b hP.1.1)
    ha hb hc hd hab hac had hbc hbd ht hrel
  obtain ⟨e, he⟩ := plane_pair_chart_b a (b - a) (c - a)
    (sub_ne_zero.mpr hab.symm)
    (three_extreme_not_collinear_b ha hb hc hab hac hbc)
  obtain ⟨L, hL⟩ := lattice_coordinates_b hP.2.1
  let G := e.linear.trans L
  let D := |LinearMap.det G.toLinearMap|
  have hdiff (x : SpaceB 2) (hx : x ∈ P.extremePoints ℝ)
      (y : SpaceB 2) (hy : y ∈ P.extremePoints ℝ) :
      L (x - y) ∈ integerLattice 2 := by
    obtain ⟨v, _, hcos⟩ := hP.2.2
    have hm := Λ.sub_mem (hcos x hx) (hcos y hy)
    rw [show x - v - (y - v) = x - y by abel] at hm
    change L (x - y) ∈ (integerLattice 2 : Set (SpaceB 2))
    rw [← hL]
    exact ⟨_, hm, rfl⟩
  have hlin (x : SpaceB 2) :
      e.linear x = x 0 • (b - a) + x 1 • (c - a) := by
    have h0 : e 0 = a := by simp [he]
    have hh := affine_eval_b e x
    rw [he x, h0] at hh
    exact (add_right_cancel hh).symm
  have hG0 : G (Pi.basisFun ℝ (Fin 2) 0) = L (b - a) := by
    change L (e.linear _) = _
    simp [hlin, Pi.basisFun_apply, Pi.single_apply]
  have hG1 : G (Pi.basisFun ℝ (Fin 2) 1) = L (c - a) := by
    change L (e.linear _) = _
    simp [hlin, Pi.basisFun_apply, Pi.single_apply]
  have hG : ∀ j, G (Pi.basisFun ℝ (Fin 2) j) ∈ integerLattice 2 := by
    intro j
    fin_cases j
    · change G (Pi.basisFun ℝ (Fin 2) 0) ∈ integerLattice 2
      rw [hG0]
      exact hdiff b hb a ha
    · change G (Pi.basisFun ℝ (Fin 2) 1) ∈ integerLattice 2
      rw [hG1]
      exact hdiff c hc a ha
  have hw : s • G (Pi.basisFun ℝ (Fin 2) 0) +
      t • G (Pi.basisFun ℝ (Fin 2) 1) ∈ integerLattice 2 := by
    rw [hG0, hG1, ← map_smul, ← map_smul, ← map_add, ← hrel]
    exact hdiff d hd a ha
  have hD : 1 ≤ D := integral_det_lower_b G hG
  have hint : ∃ k : ℤ, D = (k : ℝ) := by
    obtain ⟨z, hz⟩ := integral_det_b G hG
    exact ⟨|z|, by unfold D; rw [hz, Int.cast_abs]⟩
  have hvolume : normalizedLatticeVolume Λ P =
      D * volume.real (e.symm '' P) := by
    have him : (e.trans L.toAffineEquiv) '' (e.symm '' P) =
        L.toAffineEquiv '' P := by
      rw [Set.image_image]
      simp
    rw [normalized_image_b _ L.toAffineEquiv hL, ← him, affine_volume_b]
    rfl
  have harea := planar_diagonal_volume_b hP.1.1 ha.1 hb.1 hc.1 hd.1
    e he ht hrel
  have hbound : D * (1 - t) ≤ 3 := by
    have hm := mul_le_mul_of_nonneg_left harea (show 0 ≤ D by linarith)
    nlinarith only [hm, hvolume, hv]
  have hcases := diagonal_arithmetic_b hD ht hs hs' hbound hint
    (planar_scaled_integrality_b G hG hw)
  rcases hcases with ⟨_, hs1, ht1⟩ | ⟨_, hs1, ht2⟩ |
    ⟨_, hs2, ht2⟩ | ⟨_, hs1, ht1⟩ | ⟨_, hs1, ht1⟩
  · exfalso
    apply hcs
    apply parallelogram_central_b hP.1.1 h4 ha hb hc hd hab hac had hbc hbd hcd
    rw [hs1, ht1, one_smul, neg_smul, one_smul] at hrel
    calc
      a + b = c + ((b - a) + -(c - a) + a) := by abel
      _ = c + d := by rw [← hrel, sub_add_cancel]
  · apply planar_long_edge_b hP h4 hv ha hb hc hd hab hac had hbc hbd hcd
    rw [hs1, ht2] at hrel
    rw [show b - d = (b - a) - (d - a) by abel, hrel]
    module
  · apply planar_long_edge_b hP h4 hv hb ha hc hd hab.symm hbc hbd hac had hcd
    rw [hs2, ht2] at hrel
    rw [show a - d = -(d - a) by abel, hrel]
    module
  · apply planar_long_edge_b hP h4 hv ha hb hd hc hab had hac hbd hbc hcd.symm
    rw [hs1, ht1] at hrel
    rw [hrel]
    module
  · apply planar_long_edge_b hP h4 hv hb ha hd hc hab.symm hbd hbc had hac hcd.symm
    rw [hs1, ht1] at hrel
    rw [show d - b = (d - a) - (b - a) by abel, hrel]
    module

/-! ### Transverse Projection (`transverse_projection_b`) -/

private lemma tp_bezout_b {ι : Type*} [DecidableEq ι] (c : ι → ℤ) (F : Finset ι) :
    ∃ a : ι → ℤ, ∑ i ∈ F, a i * c i = ((F.gcd (fun i => (c i).natAbs) : ℕ) : ℤ) := by
  induction F using Finset.induction with
  | empty =>
    exact ⟨fun _ => 0, by simp⟩
  | @insert x s hx ih =>
    obtain ⟨a, ha⟩ := ih
    let d : ℕ := s.gcd (fun i => (c i).natAbs)
    have hg := Int.gcd_eq_gcd_ab (c x) (d : ℤ)
    have hgcd_eq : (Int.gcd (c x) (d : ℤ) : ℤ) =
        (((insert x s).gcd (fun i => (c i).natAbs) : ℕ) : ℤ) := by
      congr 1
      rw [Finset.gcd_insert]
      change Nat.gcd (c x).natAbs (d : ℤ).natAbs = Nat.gcd (c x).natAbs d
      simp [d]
    let p : ℤ := Int.gcdA (c x) (d : ℤ)
    let q : ℤ := Int.gcdB (c x) (d : ℤ)
    refine ⟨fun i => if i = x then p else q * a i, ?_⟩
    rw [Finset.sum_insert hx]
    dsimp only
    rw [if_pos rfl]
    have hsum : ∑ i ∈ s, (if i = x then p else q * a i) * c i = q * (d : ℤ) := by
      calc ∑ i ∈ s, (if i = x then p else q * a i) * c i
          = ∑ i ∈ s, q * (a i * c i) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hix : i ≠ x := fun h => hx (h ▸ hi)
            simp [hix, mul_assoc]
        _ = q * ∑ i ∈ s, a i * c i := (Finset.mul_sum _ _ _).symm
        _ = q * (d : ℤ) := by rw [ha]
    rw [hsum, ← hgcd_eq, hg]
    ring

private noncomputable def tp_rowDet_b {k : ℕ} (v : Fin k → SpaceB k) : ℝ :=
  (Matrix.of v).det

private lemma tp_rowDet_sum_b {k : ℕ} (v : Fin k → SpaceB k)
    (a : Fin k → Fin k → ℝ) :
    tp_rowDet_b (fun i => ∑ j, a i j • v j) = tp_rowDet_b a * tp_rowDet_b v := by
  have he : Matrix.of (fun i => ∑ j, a i j • v j) = Matrix.of a * Matrix.of v := by
    ext i j
    simp [Matrix.mul_apply, Finset.sum_apply]
  unfold tp_rowDet_b
  rw [he, Matrix.det_mul]

private lemma tp_rowDet_replace_b {k : ℕ} (v : Fin k → SpaceB k)
    (i : Fin k) (a : Fin k → ℝ) :
    tp_rowDet_b (Function.update v i (∑ j, a j • v j)) = a i * tp_rowDet_b v :=
  Matrix.det_updateRow_sum (Matrix.of v) i a

private lemma tp_rowDet_basis_ne_b {k : ℕ} (b : Module.Basis (Fin k) ℝ (SpaceB k)) :
    tp_rowDet_b b ≠ 0 := by
  let a := fun i : Fin k => b.equivFun (Pi.single i (1 : ℝ))
  have he : (fun i => ∑ j, a i j • b j) = (fun i : Fin k => Pi.single i (1 : ℝ)) := by
    funext i
    exact b.sum_repr _
  have h := tp_rowDet_sum_b (⇑b) a
  rw [he] at h
  have hid : Matrix.of (fun i : Fin k => Pi.single i (1 : ℝ)) =
      (1 : Matrix (Fin k) (Fin k) ℝ) := by
    ext i j
    simp [Pi.single_apply, Matrix.one_apply, eq_comm]
  unfold tp_rowDet_b at h
  rw [hid, Matrix.det_one] at h
  intro hz
  unfold tp_rowDet_b at hz
  rw [hz, mul_zero] at h
  exact one_ne_zero h

private lemma tp_basis_from_det_b {k : ℕ} (v : Fin k → SpaceB k)
    (hv : tp_rowDet_b v ≠ 0) :
    ∃ b : Module.Basis (Fin k) ℝ (SpaceB k), ⇑b = v := by
  have hind : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have h := tp_rowDet_replace_b v i a
    have h0 := tp_rowDet_replace_b v i 0
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_mul] at h0
    rw [ha, h0] at h
    exact (mul_eq_zero.mp h.symm).resolve_right hv
  have hc : Fintype.card (Fin k) = Module.finrank ℝ (SpaceB k) := by simp [SpaceB]
  exact ⟨basisOfLinearIndependentOfCardEqFinrank' v hind hc,
    coe_basisOfLinearIndependentOfCardEqFinrank' v hind hc⟩

private lemma tp_replace_basis_b {k : ℕ} (b : Module.Basis (Fin k) ℝ (SpaceB k))
    (i : Fin k) (z : SpaceB k) (hz : b.equivFun z i ≠ 0) :
    ∃ b' : Module.Basis (Fin k) ℝ (SpaceB k),
      ⇑b' = Function.update (⇑b) i z ∧
      tp_rowDet_b b' = b.equivFun z i * tp_rowDet_b b := by
  have he := tp_rowDet_replace_b (⇑b) i (b.equivFun z)
  have hrep : ∑ j, b.equivFun z j • b j = z := b.sum_repr z
  rw [hrep] at he
  obtain ⟨b', hb'⟩ := tp_basis_from_det_b (Function.update (⇑b) i z)
    (by rw [he]; exact mul_ne_zero hz (tp_rowDet_basis_ne_b b))
  exact ⟨b', hb', by rw [hb', he]⟩

private lemma tp_int_smul_mem_b {k : ℕ} {x : SpaceB k}
    (hx : x ∈ integerLattice k) (z : ℤ) :
    (z : ℝ) • x ∈ integerLattice k := fun i => by
  obtain ⟨a, ha⟩ := hx i
  exact ⟨z * a, by simp [ha]⟩

private lemma tp_rowDet_int_b {k : ℕ} (v : Fin k → SpaceB k)
    (hv : ∀ i, v i ∈ integerLattice k) :
    ∃ z : ℤ, tp_rowDet_b v = (z : ℝ) := by
  choose a ha using fun i j => hv i j
  refine ⟨(Matrix.of a).det, ?_⟩
  unfold tp_rowDet_b
  change (Matrix.of v).det = (Int.castRingHom ℝ) (Matrix.of a).det
  rw [RingHom.map_det]
  congr 1
  ext i j
  exact ha i j

private lemma tp_primitive_basis_b {m : ℕ} {u : SpaceB (m + 1)}
    (hu : u ∈ integerLattice (m + 1)) (hune : u ≠ 0) :
    ∃ (g : ℕ) (M : SpaceB (m + 1) ≃ₗ[ℝ] SpaceB (m + 1)),
      1 ≤ g ∧
      M '' (integerLattice (m + 1) : Set (SpaceB (m + 1))) =
        (integerLattice (m + 1) : Set (SpaceB (m + 1))) ∧
      M u = (g : ℝ) • Pi.single (0 : Fin (m + 1)) (1 : ℝ) := by
  choose c hc using fun i => hu i
  let g : ℕ := Finset.univ.gcd (fun i => (c i).natAbs)
  have hne_c : ∃ j₀ : Fin (m + 1), c j₀ ≠ 0 := by
    by_contra! h
    apply hune
    funext i
    rw [hc i, h i, Int.cast_zero]; rfl
  obtain ⟨j₀, hj₀⟩ := hne_c
  have hg_pos : 0 < g := by
    apply Nat.pos_of_ne_zero
    intro hg0
    have hdvd : g ∣ (c j₀).natAbs :=
      Finset.gcd_dvd (f := fun i => (c i).natAbs) (Finset.mem_univ j₀)
    rw [hg0, zero_dvd_iff] at hdvd
    exact hj₀ (Int.natAbs_eq_zero.mp hdvd)
  have hdvd_c : ∀ i : Fin (m + 1), (g : ℤ) ∣ c i := by
    intro i
    have hnat : g ∣ (c i).natAbs :=
      Finset.gcd_dvd (f := fun j => (c j).natAbs) (Finset.mem_univ i)
    exact Int.natCast_dvd.mpr hnat
  let c' : Fin (m + 1) → ℤ := fun i => c i / (g : ℤ)
  have hc'_mul : ∀ i, (g : ℤ) * c' i = c i := fun i => Int.mul_ediv_cancel' (hdvd_c i)
  have hgcd1 : Finset.univ.gcd (fun i => (c' i).natAbs) = 1 := by
    let d := Finset.univ.gcd (fun i => (c' i).natAbs)
    have hgd : g * d ∣ g := by
      apply Finset.dvd_gcd
      intro i _
      have hd_i : d ∣ (c' i).natAbs :=
        Finset.gcd_dvd (f := fun j => (c' j).natAbs) (Finset.mem_univ i)
      have hmul_abs : (c i).natAbs = g * (c' i).natAbs := by
        rw [← hc'_mul i, Int.natAbs_mul, Int.natAbs_natCast]
      rw [hmul_abs]
      exact Nat.mul_dvd_mul_left g hd_i
    have hd1 : d ∣ 1 := (Nat.mul_dvd_mul_iff_left hg_pos).mp (by simpa [mul_one] using hgd)
    exact Nat.dvd_one.mp hd1
  let e₀ : SpaceB (m + 1) := fun i => (c' i : ℝ)
  have he₀_mem : e₀ ∈ integerLattice (m + 1) := fun i => ⟨c' i, rfl⟩
  have hu_eq : u = (g : ℝ) • e₀ := by
    funext i
    rw [hc i, ← hc'_mul i]
    simp [e₀]
  have he₀_prim : ∀ t : ℝ, t • e₀ ∈ integerLattice (m + 1) → ∃ z : ℤ, t = z := by
    intro t ht
    obtain ⟨a, ha⟩ := tp_bezout_b c' Finset.univ
    rw [hgcd1] at ha
    choose k hk using fun i => ht i
    refine ⟨∑ i : Fin (m + 1), a i * k i, ?_⟩
    have hsum1 : (∑ i : Fin (m + 1), (a i : ℝ) * (c' i : ℝ)) = 1 := by
      exact_mod_cast ha
    calc t = t * 1 := (mul_one t).symm
      _ = t * ∑ i, (a i : ℝ) * (c' i : ℝ) := by rw [hsum1]
      _ = ∑ i, (a i : ℝ) * (t * (c' i : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i, (a i : ℝ) * (k i : ℝ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hki := hk i
          simp only [Pi.smul_apply, smul_eq_mul, e₀] at hki
          rw [hki]
      _ = ((∑ i, a i * k i : ℤ) : ℝ) := by push_cast; rfl
  let P_det : ℕ → Prop := fun k =>
    0 < k ∧ ∃ b : Module.Basis (Fin (m + 1)) ℝ (SpaceB (m + 1)),
      b 0 = e₀ ∧ (∀ i, b i ∈ integerLattice (m + 1)) ∧ |tp_rowDet_b b| = (k : ℝ)
  have hP_ne : ∃ k, P_det k := by
    let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 j₀
    let v_perm : Fin (m + 1) → SpaceB (m + 1) := fun i => Pi.single (σ i) (1 : ℝ)
    have hv_perm_det : |tp_rowDet_b v_perm| = 1 := by
      have hm : Matrix.of v_perm = Matrix.submatrix (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) σ id := by
        ext i j
        simp [v_perm, Pi.single_apply, Matrix.one_apply, eq_comm]
      unfold tp_rowDet_b
      rw [hm, Matrix.det_permute, Matrix.det_one, mul_one]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    have hv_perm_ne : tp_rowDet_b v_perm ≠ 0 := by
      intro h; rw [h, abs_zero] at hv_perm_det; exact zero_ne_one hv_perm_det
    have he₀_exp : e₀ = ∑ j, e₀ (σ j) • v_perm j := by
      funext i
      rw [Finset.sum_apply, Finset.sum_eq_single (σ.symm i)]
      · simp [v_perm]
      · intro j _ hj
        have hne' : σ j ≠ i := fun h => hj (σ.symm_apply_eq.mpr h.symm).symm
        simp [v_perm, Pi.single_apply, hne'.symm]
      · simp
    let v₀ : Fin (m + 1) → SpaceB (m + 1) := Function.update v_perm 0 e₀
    have hv₀_det : tp_rowDet_b v₀ = e₀ j₀ * tp_rowDet_b v_perm := by
      have := tp_rowDet_replace_b v_perm 0 (fun j => e₀ (σ j))
      rw [← he₀_exp] at this
      simpa [v₀, σ] using this
    have hc'j₀ : c' j₀ ≠ 0 := by
      intro h
      have := hc'_mul j₀
      rw [h, mul_zero] at this
      exact hj₀ this.symm
    have he₀j₀_ne : e₀ j₀ ≠ 0 := by
      change (c' j₀ : ℝ) ≠ 0
      exact_mod_cast hc'j₀
    obtain ⟨b₀, hb₀⟩ := tp_basis_from_det_b v₀ (by rw [hv₀_det]; exact mul_ne_zero he₀j₀_ne hv_perm_ne)
    refine ⟨(c' j₀).natAbs, Int.natAbs_pos.mpr hc'j₀, b₀, ?_, ?_, ?_⟩
    · rw [hb₀]; simp [v₀]
    · intro i
      rw [hb₀]
      by_cases hi : i = 0
      · subst hi; simpa [v₀] using he₀_mem
      · simp only [v₀, Function.update_of_ne hi, v_perm]
        intro j
        by_cases hj : j = σ i
        · exact ⟨1, by simp [hj]⟩
        · exact ⟨0, by simp [Pi.single_apply, hj]⟩
    · rw [hb₀, hv₀_det, abs_mul, hv_perm_det, mul_one]
      change |(c' j₀ : ℝ)| = ((c' j₀).natAbs : ℝ)
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  let k_min := Nat.find hP_ne
  obtain ⟨hk_pos, b, hb0, hb_int, hb_det⟩ := Nat.find_spec hP_ne
  have hb_coords : ∀ x ∈ integerLattice (m + 1), ∀ i : Fin (m + 1), ∃ z : ℤ, b.equivFun x i = z := by
    intro x hx
    have hnz : ∀ i : Fin (m + 1), i ≠ 0 → ∃ z : ℤ, b.equivFun x i = z := by
      intro i hi
      let r : ℝ := b.equivFun x i - (⌊b.equivFun x i⌋ : ℝ)
      have hr0 : 0 ≤ r := sub_nonneg.mpr (Int.floor_le _)
      have hr1 : r < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)
      by_cases hr : r = 0
      · exact ⟨⌊b.equivFun x i⌋, by linarith⟩
      · exfalso
        have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
        let z_vec : SpaceB (m + 1) := x - (⌊b.equivFun x i⌋ : ℝ) • b i
        have hz_mem : z_vec ∈ integerLattice (m + 1) :=
          (integerLattice (m + 1)).sub_mem hx (tp_int_smul_mem_b (hb_int i) ⌊b.equivFun x i⌋)
        have hz_coord : b.equivFun z_vec i = r := by
          simp only [z_vec, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          have hbi : b.equivFun (b i) i = 1 := by simp [Module.Basis.equivFun_apply]
          rw [hbi, mul_one]
        obtain ⟨b', hb'eq, hb'det⟩ := tp_replace_basis_b b i z_vec (by rw [hz_coord]; exact hr_pos.ne')
        have hb'_int : ∀ j, b' j ∈ integerLattice (m + 1) := by
          intro j
          rw [hb'eq]
          by_cases hji : j = i
          · subst hji; simpa using hz_mem
          · simpa [Function.update_of_ne hji] using hb_int j
        obtain ⟨zd, hzd⟩ := tp_rowDet_int_b (⇑b') hb'_int
        have hb'_ne : tp_rowDet_b b' ≠ 0 := tp_rowDet_basis_ne_b b'
        have hzd_ne : zd ≠ 0 := by intro h; apply hb'_ne; rw [hzd, h, Int.cast_zero]
        have hdet_lt : ((zd.natAbs : ℕ) : ℝ) < (k_min : ℝ) := by
          have habs : ((zd.natAbs : ℕ) : ℝ) = |tp_rowDet_b b'| := by
            rw [hzd, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
          rw [habs, hb'det, hz_coord, abs_mul, abs_of_pos hr_pos, hb_det]
          have hk_pos' : (0 : ℝ) < (k_min : ℝ) := by exact_mod_cast hk_pos
          nlinarith
        have hlt_nat : zd.natAbs < k_min := by exact_mod_cast hdet_lt
        apply Nat.find_min hP_ne hlt_nat
        refine ⟨Int.natAbs_pos.mpr hzd_ne, b', ?_, hb'_int, ?_⟩
        · rw [hb'eq, Function.update_of_ne hi.symm, hb0]
        · rw [hzd, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    choose z_nz hz_nz using hnz
    have h0 : ∃ z : ℤ, b.equivFun x 0 = z := by
      let w : SpaceB (m + 1) := x - ∑ j ∈ Finset.univ.erase (0 : Fin (m + 1)),
        (if h : j ≠ 0 then (z_nz j h : ℝ) else 0) • b j
      have hw_mem : w ∈ integerLattice (m + 1) := by
        apply (integerLattice (m + 1)).sub_mem hx
        apply AddSubgroup.sum_mem
        intro j hj
        have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
        simp only [dif_pos hj0]
        exact tp_int_smul_mem_b (hb_int j) (z_nz j hj0)
      have hw_eq : w = b.equivFun x 0 • e₀ := by
        have hx_exp : x = b.equivFun x 0 • b 0 +
            ∑ j ∈ Finset.univ.erase (0 : Fin (m + 1)), b.equivFun x j • b j :=
          (b.sum_repr x).symm.trans
            (Finset.add_sum_erase Finset.univ (fun j => b.equivFun x j • b j) (Finset.mem_univ 0)).symm
        have hsum_eq : ∑ j ∈ Finset.univ.erase (0 : Fin (m + 1)),
            (if h : j ≠ 0 then (z_nz j h : ℝ) else 0) • b j =
            ∑ j ∈ Finset.univ.erase (0 : Fin (m + 1)), b.equivFun x j • b j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
          rw [dif_pos hj0, ← hz_nz j hj0]
        have h1 : x - ∑ j ∈ Finset.univ.erase (0 : Fin (m + 1)), b.equivFun x j • b j =
            b.equivFun x 0 • b 0 := by
          calc x - ∑ j ∈ Finset.univ.erase (0 : Fin (m + 1)), b.equivFun x j • b j
              = (b.equivFun x 0 • b 0 +
                  ∑ j ∈ Finset.univ.erase (0 : Fin (m + 1)), b.equivFun x j • b j) -
                ∑ j ∈ Finset.univ.erase (0 : Fin (m + 1)), b.equivFun x j • b j :=
                  congrArg (· - _) hx_exp
            _ = b.equivFun x 0 • b 0 := add_sub_cancel_right _ _
        change x - ∑ j ∈ Finset.univ.erase (0 : Fin (m + 1)),
            (if h : j ≠ 0 then (z_nz j h : ℝ) else 0) • b j = _
        rw [hsum_eq, h1, hb0]
      rw [hw_eq] at hw_mem
      exact he₀_prim (b.equivFun x 0) hw_mem
    intro i
    by_cases hi : i = 0
    · subst hi; exact h0
    · exact ⟨z_nz i hi, hz_nz i hi⟩
  let M : SpaceB (m + 1) ≃ₗ[ℝ] SpaceB (m + 1) :=
    b.equiv (Pi.basisFun ℝ (Fin (m + 1))) (Equiv.refl _)
  have hM_eq : ∀ x, M x = b.equivFun x := by
    intro x
    ext i
    simp [M, Module.Basis.equiv_apply]
  refine ⟨g, M, hg_pos, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hM_eq]
      exact hb_coords x hx
    · intro hy
      refine ⟨M.symm y, ?_, M.apply_symm_apply y⟩
      have hsymm : M.symm y = ∑ i, y i • b i := by
        have h1 : y = ∑ i, y i • Pi.basisFun ℝ (Fin (m + 1)) i := by
          funext j; simp [Finset.sum_apply, Pi.basisFun_apply, Pi.single_apply]
        conv_lhs => rw [h1]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul]
        simp [M]
      rw [hsymm]
      apply AddSubgroup.sum_mem
      intro i _
      obtain ⟨ki, hki⟩ := hy i
      rw [hki]
      exact tp_int_smul_mem_b (hb_int i) ki
  · rw [hu_eq, map_smul, ← hb0]
    congr 1
    funext i
    simp [M, Module.Basis.equiv_apply, Equiv.refl_apply, Pi.basisFun_apply, Pi.single_apply, eq_comm]

private lemma tp_trans_linear_image_b {k : ℕ}
    (e₁ e₂ : SpaceB k ≃ᵃ[ℝ] SpaceB k) (S : Set (SpaceB k)) :
    (e₁.trans e₂).linear '' S = e₂.linear '' (e₁.linear '' S) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨e₁.linear x, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩

private lemma tp_cons_succ_b {m : ℕ} (z : ℝ) (q : SpaceB m) (j : Fin m) :
    (Fin.cons z q : SpaceB (m + 1)) ⟨j.val + 1, by omega⟩ = q j :=
  Fin.cons_succ (α := fun _ => ℝ) z q j

private lemma tp_affine_preserves_face_b {n : ℕ}
    (Φ : SpaceB n ≃ᵃ[ℝ] SpaceB n) {P F : Set (SpaceB n)} :
    IsFace (Φ '' P) (Φ '' F) ↔ IsFace P F := by
  constructor
  · rintro ⟨hsub, hne, φ, hφ, he⟩
    refine ⟨fun x hx => ?_, ?_, φ.comp Φ.toAffineMap, fun x hx => hφ _ ⟨x, hx, rfl⟩, ?_⟩
    · obtain ⟨y, hy, hyx⟩ := hsub ⟨x, hx, rfl⟩
      rwa [← Φ.injective hyx]
    · obtain ⟨_, x, hx, rfl⟩ := hne
      exact ⟨x, hx⟩
    · ext x
      constructor
      · intro hx
        have h1 : Φ x ∈ Φ '' F := ⟨x, hx, rfl⟩
        rw [he] at h1
        obtain ⟨y, hy, hyx⟩ := h1.1
        exact ⟨Φ.injective hyx ▸ hy, h1.2⟩
      · rintro ⟨hx, h0⟩
        have h1 : Φ x ∈ Φ '' F := by rw [he]; exact ⟨⟨x, hx, rfl⟩, h0⟩
        obtain ⟨y, hy, hyx⟩ := h1
        rwa [← Φ.injective hyx]
  · rintro ⟨hsub, hne, φ, hφ, he⟩
    refine ⟨Set.image_mono hsub, hne.image _, φ.comp Φ.symm.toAffineMap, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      simpa using hφ x hx
    · ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [he] at hx
        exact ⟨⟨x, hx.1, rfl⟩, by simpa using hx.2⟩
      · rintro ⟨⟨x, hx, rfl⟩, h0⟩
        refine ⟨x, ?_, rfl⟩
        rw [he]
        exact ⟨hx, by simpa using h0⟩

private lemma tp_affine_dim_image_b {n : ℕ}
    (Φ : SpaceB n ≃ᵃ[ℝ] SpaceB n) (S : Set (SpaceB n)) :
    affineDim (Φ '' S) = affineDim S := by
  unfold affineDim
  change Module.finrank ℝ (vectorSpan ℝ (Φ.toAffineMap '' S)) = _
  rw [vectorSpan_aff_image_b]
  exact finrank_map_left_inv_b (vectorSpan ℝ S) Φ.linear.toLinearMap Φ.linear.symm.toLinearMap
    (fun x _ => Φ.linear.symm_apply_apply x)

private lemma tp_affine_extreme_image_b {n : ℕ}
    (Φ : SpaceB n ≃ᵃ[ℝ] SpaceB n) (S : Set (SpaceB n)) :
    (Φ '' S).extremePoints ℝ = Φ '' (S.extremePoints ℝ) := by
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := hy.1
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    intro a ha b hb hab
    have h1 : Φ x ∈ openSegment ℝ (Φ a) (Φ b) := by
      obtain ⟨s, t, hs, ht, hst, hcomb⟩ := hab
      refine ⟨s, t, hs, ht, hst, ?_⟩
      change s • Φ.toAffineMap a + t • Φ.toAffineMap b = Φ.toAffineMap x
      rw [← aff_comb_b Φ.toAffineMap a b hst, hcomb]
    exact Φ.injective (hy.2 ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ h1)
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    have h1 : x ∈ openSegment ℝ a b := by
      obtain ⟨s, t, hs, ht, hst, hcomb⟩ := hab
      refine ⟨s, t, hs, ht, hst, Φ.injective ?_⟩
      change Φ.toAffineMap (s • a + t • b) = Φ.toAffineMap x
      rw [aff_comb_b Φ.toAffineMap a b hst]
      exact hcomb
    exact congrArg Φ (hx.2 ha hb h1)

private lemma tp_affine_facet_image_b {n : ℕ}
    (Φ : SpaceB n ≃ᵃ[ℝ] SpaceB n) {P B : Set (SpaceB n)} :
    IsFacet (Φ '' P) (Φ '' B) ↔ IsFacet P B := by
  unfold IsFacet
  rw [tp_affine_preserves_face_b, tp_affine_dim_image_b, tp_affine_dim_image_b]
  have hne : Φ '' B ≠ Φ '' P ↔ B ≠ P :=
    not_congr ⟨fun h => by
      have := congrArg (Φ.symm '' ·) h
      simpa [Set.image_image] using this, fun h => by rw [h]⟩
  rw [hne]

private lemma tp_affine_image_props_b {n : ℕ}
    {Λ : AddSubgroup (SpaceB n)} {P : Set (SpaceB n)}
    (Φ : SpaceB n ≃ᵃ[ℝ] SpaceB n)
    (hΦΛ : Φ.linear '' (Λ : Set (SpaceB n)) = (integerLattice n : Set (SpaceB n)))
    (hP : IsLatticePolytope Λ P) (hnt : HasNoTriangularTwoFace P)
    (hnp : ¬ IsParallelotope P) :
    IsLatticePolytope (integerLattice n) (Φ '' P) ∧
    HasNoTriangularTwoFace (Φ '' P) ∧
    ¬ IsParallelotope (Φ '' P) ∧
    normalizedLatticeVolume Λ P = volume.real (Φ '' P) ∧
    (∀ T : Set (SpaceB n),
      IsLatticeAffineEquiv (integerLattice n) (Φ '' P) T →
      IsLatticeAffineEquiv Λ P T) := by
  have hfull : IsFullDimPolytope (Φ '' P) := by
    refine ⟨?_, ?_⟩
    · obtain ⟨S, hS⟩ := hP.1.1
      refine ⟨S.image Φ, ?_⟩
      rw [Finset.coe_image, hS]
      exact Φ.toAffineMap.image_convexHull _
    · obtain ⟨x, hx⟩ := hP.1.2
      have hcont : Continuous Φ.symm := by
        have : ⇑Φ.symm = fun p => Φ.symm.linear p + Φ.symm 0 := funext (affine_eval_b Φ.symm)
        rw [this]
        exact Φ.symm.linear.continuous_of_finiteDimensional.add continuous_const
      have hopen : IsOpen (Φ '' interior P) := by
        have heq : Φ '' interior P = Φ.symm ⁻¹' interior P := by
          ext y; simp [Set.mem_image, Φ.eq_symm_apply]
        rw [heq]
        exact isOpen_interior.preimage hcont
      exact ⟨Φ x, interior_maximal (Set.image_mono interior_subset) hopen ⟨x, hx, rfl⟩⟩
  have hlat : IsFullLattice (integerLattice n) :=
    ⟨Pi.basisFun ℝ (Fin n), (Pi.basisFun ℝ (Fin n)).linearIndependent, integer_span_b n⟩
  have hvtx : ∃ v₀ ∈ (Φ '' P).extremePoints ℝ,
      ∀ v ∈ (Φ '' P).extremePoints ℝ, v - v₀ ∈ integerLattice n := by
    obtain ⟨v₀, hv₀, hv⟩ := hP.2.2
    refine ⟨Φ v₀, ?_, ?_⟩
    · rw [tp_affine_extreme_image_b]; exact ⟨v₀, hv₀, rfl⟩
    · intro w hw
      rw [tp_affine_extreme_image_b] at hw
      obtain ⟨u, hu, rfl⟩ := hw
      have hsub : Φ u - Φ v₀ = Φ.linear (u - v₀) := aff_diff_b Φ.toAffineMap u v₀
      rw [hsub]
      change Φ.linear (u - v₀) ∈ (integerLattice n : Set (SpaceB n))
      rw [← hΦΛ]
      exact ⟨u - v₀, hv u hu, rfl⟩
  have hnt' : HasNoTriangularTwoFace (Φ '' P) := by
    intro F hF
    let F₀ := Φ.symm '' F
    have hF_eq : F = Φ '' F₀ := by
      ext y
      exact ⟨fun hy => ⟨Φ.symm y, ⟨y, hy, rfl⟩, Φ.apply_symm_apply y⟩,
        by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz⟩
    have hF₀ : IsTwoFace P F₀ := by
      refine ⟨(tp_affine_preserves_face_b Φ).mp (hF_eq ▸ hF.1), ?_⟩
      have := tp_affine_dim_image_b Φ F₀
      rw [← hF_eq, hF.2] at this
      exact this.symm
    have hcard : (F.extremePoints ℝ).ncard = (F₀.extremePoints ℝ).ncard := by
      rw [hF_eq, tp_affine_extreme_image_b]
      exact Set.ncard_image_of_injective _ Φ.injective
    rw [hcard]
    exact hnt F₀ hF₀
  have hnp' : ¬ IsParallelotope (Φ '' P) := by
    rintro ⟨e, he⟩
    apply hnp
    refine ⟨e.trans Φ.symm, ?_⟩
    rw [AffineEquiv.coe_trans, Set.image_comp, he, Set.image_image]
    simp
  refine ⟨⟨hfull, hlat, hvtx⟩, hnt', hnp', normalized_image_b P Φ hΦΛ, ?_⟩
  rintro T ⟨ψ, hψΛ, hψP⟩
  refine ⟨Φ.trans ψ, ?_, ?_⟩
  · rw [tp_trans_linear_image_b, hΦΛ, hψΛ]
  · rw [AffineEquiv.coe_trans, Set.image_comp, hψP]

private lemma tp_integer_covolume_b (m : ℕ) :
    normalizedLatticeVolume (integerLattice m) = fun Q => volume.real Q := by
  funext Q
  have h := normalized_image_b (Λ := integerLattice m) Q (AffineEquiv.refl ℝ (SpaceB m))
    (by change (fun x => x) '' _ = _; simp)
  simpa using h

private lemma tp_sandwich_b {m : ℕ}
    {P : Set (SpaceB (m + 1))}
    (hP : IsLatticePolytope (integerLattice (m + 1)) P)
    (hnt : HasNoTriangularTwoFace P)
    (h0 : (0 : SpaceB (m + 1)) ∈ P.extremePoints ℝ)
    {S : Finset (Set (SpaceB (m + 1)))} (hScard : S.card ≤ 2)
    (hS : ∀ B, IsFacet P B → B ∉ S →
      Pi.single (0 : Fin (m + 1)) (1 : ℝ) ∈ vectorSpan ℝ B) :
    ∃ (ℓ u : SpaceB m →ᵃ[ℝ] ℝ),
      let Q : Set (SpaceB m) := Fin.tail '' P
      (∀ p : SpaceB (m + 1), p ∈ P ↔ Fin.tail p ∈ Q ∧ ℓ (Fin.tail p) ≤ p 0 ∧ p 0 ≤ u (Fin.tail p)) ∧
      IsLatticePolytope (integerLattice m) Q ∧
      HasNoTriangularTwoFace Q ∧
      (∀ q ∈ Q.extremePoints ℝ, (∃ k : ℤ, ℓ q = k) ∧ (∃ k : ℤ, u q = k)) ∧
      (∃ q ∈ Q, ℓ q < u q) := by
  let e₀ : SpaceB (m + 1) := Pi.single (0 : Fin (m + 1)) (1 : ℝ)
  have he₀_ne : e₀ ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [e₀] at this
  have hvert_int : ∀ x ∈ P.extremePoints ℝ, x ∈ integerLattice (m + 1) := by
    obtain ⟨v₀, hv₀, hv⟩ := hP.2.2
    intro x hx
    have h1 := (integerLattice (m + 1)).sub_mem (hv x hx) (hv 0 h0)
    simpa only [sub_sub_sub_cancel_right, sub_zero] using h1
  let f : Set (SpaceB (m + 1)) → SpaceB (m + 1) →ᵃ[ℝ] ℝ :=
    fun B => if h : IsFacet P B then Classical.choose h.1.2.2 else 0
  have hf : FacetSlacksB P f := by
    intro B hB
    simp only [f, dif_pos hB]
    exact Classical.choose_spec hB.1.2.2
  obtain ⟨p₀, hp₀⟩ := hP.1.2
  have hopen_line : IsOpen ((fun t : ℝ => p₀ + t • e₀) ⁻¹' interior P) :=
    isOpen_interior.preimage (by fun_prop)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen_line 0 (by simpa using hp₀)
  have hε2 : 0 < ε / 2 := by linarith
  have hp_plus : p₀ + (ε / 2) • e₀ ∈ P :=
    interior_subset (hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε2]; linarith))
  have hp_minus : p₀ - (ε / 2) • e₀ ∈ P := by
    have := hball (show -(ε / 2) ∈ Metric.ball (0 : ℝ) ε by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hε2]; linarith)
    simpa [neg_smul, ← sub_eq_add_neg] using interior_subset this
  have hne_plus : p₀ + (ε / 2) • e₀ ≠ p₀ := by
    intro h; exact he₀_ne ((smul_eq_zero.mp (add_eq_left.mp h)).resolve_left hε2.ne')
  have hne_minus : p₀ - (ε / 2) • e₀ ≠ p₀ := by
    intro h; exact he₀_ne ((smul_eq_zero.mp (sub_eq_self.mp h)).resolve_left hε2.ne')
  obtain ⟨B_up, hB_up, hlt_up⟩ := decreasing_facet_b hP.1 hf (interior_subset hp₀) hp_plus hne_plus
  obtain ⟨B_dn, hB_dn, hlt_dn⟩ := decreasing_facet_b hP.1 hf (interior_subset hp₀) hp_minus hne_minus
  have hup_neg : (f B_up).linear e₀ < 0 := by
    have hd := affine_difference_b (f B_up) (p₀ + (ε / 2) • e₀) p₀
    rw [add_sub_cancel_left, map_smul, smul_eq_mul] at hd
    nlinarith
  have hdn_pos : 0 < (f B_dn).linear e₀ := by
    have hd := affine_difference_b (f B_dn) (p₀ - (ε / 2) • e₀) p₀
    rw [sub_sub_cancel_left, map_neg, map_smul, smul_eq_mul] at hd
    nlinarith
  have hB_ne : B_dn ≠ B_up := by
    intro h; rw [h] at hdn_pos; linarith
  have hB_up_S : B_up ∈ S := by
    by_contra hnot
    have hk := hS B_up hB_up hnot
    rw [facet_direction_kernel_b hP.1 hB_up (f B_up) (hf B_up hB_up).1 (hf B_up hB_up).2] at hk
    exact hup_neg.ne hk
  have hB_dn_S : B_dn ∈ S := by
    by_contra hnot
    have hk := hS B_dn hB_dn hnot
    rw [facet_direction_kernel_b hP.1 hB_dn (f B_dn) (hf B_dn hB_dn).1 (hf B_dn hB_dn).2] at hk
    exact hdn_pos.ne' hk
  have hS_eq : S = {B_dn, B_up} := by
    have hsub : ({B_dn, B_up} : Finset _) ⊆ S := by
      intro B hB
      simp only [Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with rfl | rfl <;> assumption
    have hc2 : ({B_dn, B_up} : Finset _).card = 2 := Finset.card_pair hB_ne
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hother_zero : ∀ B, IsFacet P B → B ≠ B_dn → B ≠ B_up → (f B).linear e₀ = 0 := by
    intro B hB h1 h2
    have hnot : B ∉ S := by rw [hS_eq]; simp [h1, h2]
    have hk := hS B hB hnot
    rw [facet_direction_kernel_b hP.1 hB (f B) (hf B hB).1 (hf B hB).2] at hk
    exact hk
  let lift0 : SpaceB m →ₗ[ℝ] SpaceB (m + 1) :=
    { toFun := fun q => Fin.cons (0 : ℝ) q
      map_add' := fun x y => by funext i; refine Fin.cases ?_ ?_ i <;> simp
      map_smul' := fun c x => by funext i; refine Fin.cases ?_ ?_ i <;> simp }
  have hdecomp : ∀ p : SpaceB (m + 1), p = lift0 (Fin.tail p) + p 0 • e₀ := by
    intro p
    funext i
    refine Fin.cases ?_ ?_ i
    · simp [lift0, e₀]
    · intro j; simp [lift0, e₀, Fin.tail]
  have hf_decomp : ∀ (φ : SpaceB (m + 1) →ᵃ[ℝ] ℝ) (p : SpaceB (m + 1)),
      φ p = φ (lift0 (Fin.tail p)) + p 0 * φ.linear e₀ := by
    intro φ p
    have hd := affine_difference_b φ p (lift0 (Fin.tail p))
    have hsub : p - lift0 (Fin.tail p) = p 0 • e₀ := by
      calc p - lift0 (Fin.tail p)
          = (lift0 (Fin.tail p) + p 0 • e₀) - lift0 (Fin.tail p) := congrArg (· - _) (hdecomp p)
        _ = p 0 • e₀ := add_sub_cancel_left _ _
    rw [hsub, map_smul, smul_eq_mul] at hd
    linarith
  let c_dn : ℝ := (f B_dn).linear e₀
  let c_up : ℝ := -(f B_up).linear e₀
  have hc_dn : 0 < c_dn := hdn_pos
  have hc_up : 0 < c_up := neg_pos.mpr hup_neg
  let ℓ : SpaceB m →ᵃ[ℝ] ℝ := (-c_dn⁻¹) • ((f B_dn).comp lift0.toAffineMap)
  let u : SpaceB m →ᵃ[ℝ] ℝ := (c_up⁻¹) • ((f B_up).comp lift0.toAffineMap)
  have hdn_eval : ∀ p : SpaceB (m + 1),
      f B_dn p = c_dn * (p 0 - ℓ (Fin.tail p)) := by
    intro p
    rw [hf_decomp]
    change f B_dn (lift0 (Fin.tail p)) + p 0 * c_dn =
      c_dn * (p 0 - (-c_dn⁻¹) * f B_dn (lift0 (Fin.tail p)))
    field_simp [hc_dn.ne']
    ring
  have hup_eval : ∀ p : SpaceB (m + 1),
      f B_up p = c_up * (u (Fin.tail p) - p 0) := by
    intro p
    rw [hf_decomp]
    have hfu : (f B_up).linear e₀ = -c_up := by simp [c_up]
    rw [hfu]
    change f B_up (lift0 (Fin.tail p)) + p 0 * (-c_up) =
      c_up * (c_up⁻¹ * f B_up (lift0 (Fin.tail p)) - p 0)
    field_simp [hc_up.ne']
    ring
  let Q : Set (SpaceB m) := Fin.tail '' P
  have hmem : ∀ p : SpaceB (m + 1),
      p ∈ P ↔ Fin.tail p ∈ Q ∧ ℓ (Fin.tail p) ≤ p 0 ∧ p 0 ≤ u (Fin.tail p) := by
    intro p
    constructor
    · intro hp
      refine ⟨⟨p, hp, rfl⟩, ?_, ?_⟩
      · have h1 := (hf B_dn hB_dn).1 p hp
        rw [hdn_eval] at h1
        nlinarith
      · have h2 := (hf B_up hB_up).1 p hp
        rw [hup_eval] at h2
        nlinarith
    · rintro ⟨⟨p', hp', htail⟩, hlo, hhi⟩
      rw [facet_membership_b hP.1 hf]
      intro B hB
      by_cases h1 : B = B_dn
      · subst h1; rw [hdn_eval]; nlinarith
      by_cases h2 : B = B_up
      · subst h2; rw [hup_eval]; nlinarith
      rw [hf_decomp, hother_zero B hB h1 h2, mul_zero, add_zero, ← htail]
      have hp'B := (hf B hB).1 p' hp'
      rw [hf_decomp, hother_zero B hB h1 h2, mul_zero, add_zero] at hp'B
      exact hp'B
  let tailLin : SpaceB (m + 1) →ₗ[ℝ] SpaceB m :=
    { toFun := Fin.tail
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let σ_dn : SpaceB m →ᵃ[ℝ] SpaceB (m + 1) :=
    { toFun := fun q => Fin.cons (ℓ q) q
      linear :=
        { toFun := fun q => Fin.cons (ℓ.linear q) q
          map_add' := fun x y => by funext i; refine Fin.cases ?_ ?_ i <;> simp
          map_smul' := fun c x => by funext i; refine Fin.cases ?_ ?_ i <;> simp }
      map_vadd' := fun q v => by
        funext i
        refine Fin.cases ?_ ?_ i
        · simp only [Fin.cons_zero, vadd_eq_add, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
          rw [aff_eval_real_b ℓ (v + q), aff_eval_real_b ℓ q, map_add]; ring
        · intro j; simp [vadd_eq_add] }
  let σ_up : SpaceB m →ᵃ[ℝ] SpaceB (m + 1) :=
    { toFun := fun q => Fin.cons (u q) q
      linear :=
        { toFun := fun q => Fin.cons (u.linear q) q
          map_add' := fun x y => by funext i; refine Fin.cases ?_ ?_ i <;> simp
          map_smul' := fun c x => by funext i; refine Fin.cases ?_ ?_ i <;> simp }
      map_vadd' := fun q v => by
        funext i
        refine Fin.cases ?_ ?_ i
        · simp only [Fin.cons_zero, vadd_eq_add, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
          rw [aff_eval_real_b u (v + q), aff_eval_real_b u q, map_add]; ring
        · intro j; simp [vadd_eq_add] }
  have hσ_dn_tail : ∀ q, Fin.tail (σ_dn q) = q := fun q => by funext i; simp [σ_dn, Fin.tail]
  have hσ_up_tail : ∀ q, Fin.tail (σ_up q) = q := fun q => by funext i; simp [σ_up, Fin.tail]
  have hσ_dn_img : σ_dn '' Q = B_dn := by
    ext p
    rw [(hf B_dn hB_dn).2]
    simp only [Set.mem_setOf_eq]
    rw [hdn_eval, hmem]
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hlu : ℓ q ≤ u q := by
        obtain ⟨p', hp', rfl⟩ := hq
        have := (hmem p').mp hp'
        linarith
      refine ⟨⟨by rwa [hσ_dn_tail], by simp [σ_dn, hσ_dn_tail], by simpa [σ_dn, hσ_dn_tail] using hlu⟩,
        by simp [σ_dn, hσ_dn_tail]⟩
    · rintro ⟨⟨hq, _, _⟩, hzero⟩
      have hp0 : p 0 = ℓ (Fin.tail p) := by
        have := (mul_eq_zero.mp hzero).resolve_left hc_dn.ne'
        linarith
      refine ⟨Fin.tail p, hq, ?_⟩
      funext i
      refine Fin.cases ?_ ?_ i
      · simp [σ_dn, hp0]
      · intro j; simp [σ_dn, Fin.tail]
  have hσ_up_img : σ_up '' Q = B_up := by
    ext p
    rw [(hf B_up hB_up).2]
    simp only [Set.mem_setOf_eq]
    rw [hup_eval, hmem]
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hlu : ℓ q ≤ u q := by
        obtain ⟨p', hp', rfl⟩ := hq
        have := (hmem p').mp hp'
        linarith
      refine ⟨⟨by rwa [hσ_up_tail], by simpa [σ_up, hσ_up_tail] using hlu, by simp [σ_up, hσ_up_tail]⟩,
        by simp [σ_up, hσ_up_tail]⟩
    · rintro ⟨⟨hq, _, _⟩, hzero⟩
      have hp0 : p 0 = u (Fin.tail p) := by
        have := (mul_eq_zero.mp hzero).resolve_left hc_up.ne'
        linarith
      refine ⟨Fin.tail p, hq, ?_⟩
      funext i
      refine Fin.cases ?_ ?_ i
      · simp [σ_up, hp0]
      · intro j; simp [σ_up, Fin.tail]
  have hQ_poly : IsPolytope Q := by
    obtain ⟨T, hT⟩ := hP.1.1
    refine ⟨T.image Fin.tail, ?_⟩
    rw [Finset.coe_image]
    change tailLin.toAffineMap '' P = _
    rw [hT]
    exact tailLin.toAffineMap.image_convexHull _
  have hQ_int : (interior Q).Nonempty := by
    obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp isOpen_interior p₀ hp₀
    refine ⟨Fin.tail p₀, interior_maximal ?_ Metric.isOpen_ball (Metric.mem_ball_self hδ)⟩
    intro q hq
    let p : SpaceB (m + 1) := Fin.cons (p₀ 0) q
    have hp_ball : p ∈ Metric.ball p₀ δ := by
      rw [Metric.mem_ball, dist_pi_lt_iff hδ] at hq ⊢
      intro i
      refine Fin.cases ?_ ?_ i
      · simpa [p] using hδ
      · intro j; exact hq j
    exact ⟨p, interior_subset (hBδ hp_ball), by funext j; simp [p, Fin.tail]⟩
  have hσ_ext : ∀ (σ : SpaceB m →ᵃ[ℝ] SpaceB (m + 1)) (B : Set (SpaceB (m + 1))),
      (∀ q, Fin.tail (σ q) = q) → σ '' Q = B → IsFace P B →
      ∀ q ∈ Q.extremePoints ℝ, σ q ∈ P.extremePoints ℝ := by
    intro σ B htail himg hB q hq
    apply face_extreme_subset_b hB
    rw [← himg]
    refine ⟨⟨q, hq.1, rfl⟩, ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ ⟨s, t, hs, ht, hst, hcomb⟩
    have hq_seg : q ∈ openSegment ℝ a b := by
      refine ⟨s, t, hs, ht, hst, ?_⟩
      have h1 := congrArg Fin.tail hcomb
      rw [← aff_comb_b σ a b hst, htail, htail] at h1
      exact h1
    exact congrArg σ (hq.2 ha hb hq_seg)
  have hQ_vtx_int : ∀ q ∈ Q.extremePoints ℝ,
      q ∈ integerLattice m ∧ (∃ k : ℤ, ℓ q = k) ∧ (∃ k : ℤ, u q = k) := by
    intro q hq
    have hdn_v := hvert_int (σ_dn q) (hσ_ext σ_dn B_dn hσ_dn_tail hσ_dn_img hB_dn.1 q hq)
    have hup_v := hvert_int (σ_up q) (hσ_ext σ_up B_up hσ_up_tail hσ_up_img hB_up.1 q hq)
    refine ⟨fun i => ?_, ?_, ?_⟩
    · simpa [σ_dn] using hdn_v i.succ
    · simpa [σ_dn] using hdn_v 0
    · simpa [σ_up] using hup_v 0
  have hQ_lat : IsLatticePolytope (integerLattice m) Q := by
    refine ⟨⟨hQ_poly, hQ_int⟩,
      ⟨Pi.basisFun ℝ (Fin m), (Pi.basisFun ℝ (Fin m)).linearIndependent, integer_span_b m⟩, ?_⟩
    obtain ⟨q₀, hq₀, _⟩ := farthest_extreme_b (polytope_compact_b hQ_poly)
      ⟨Fin.tail p₀, p₀, interior_subset hp₀, rfl⟩ 0
    exact ⟨q₀, hq₀, fun q hq => (integerLattice m).sub_mem (hQ_vtx_int q hq).1 (hQ_vtx_int q₀ hq₀).1⟩
  have hQ_nt : HasNoTriangularTwoFace Q := by
    intro F hF
    obtain ⟨hFsub, hFne, φ, hφ0, hFeq⟩ := hF.1
    let ψ : SpaceB (m + 1) →ᵃ[ℝ] ℝ :=
      φ.comp tailLin.toAffineMap + (f B_dn)
    have hψ0 : ∀ p ∈ P, 0 ≤ ψ p := by
      intro p hp
      exact add_nonneg (hφ0 (Fin.tail p) ⟨p, hp, rfl⟩) ((hf B_dn hB_dn).1 p hp)
    have hψeq : σ_dn '' F = {p ∈ P | ψ p = 0} := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        have hqF := hq
        rw [hFeq] at hqF
        have hpB : σ_dn q ∈ B_dn := hσ_dn_img ▸ ⟨q, hqF.1, rfl⟩
        refine ⟨hB_dn.1.1 hpB, ?_⟩
        change φ (Fin.tail (σ_dn q)) + f B_dn (σ_dn q) = 0
        rw [hσ_dn_tail, hqF.2, facet_slack_zero_b hf hB_dn hpB, add_zero]
      · rintro ⟨hp, hp0⟩
        have h1 : 0 ≤ φ (Fin.tail p) := hφ0 (Fin.tail p) ⟨p, hp, rfl⟩
        have h2 : 0 ≤ f B_dn p := (hf B_dn hB_dn).1 p hp
        change φ (Fin.tail p) + f B_dn p = 0 at hp0
        have hφp : φ (Fin.tail p) = 0 := by linarith
        have hfp : f B_dn p = 0 := by linarith
        have hpB : p ∈ B_dn := by rw [(hf B_dn hB_dn).2]; exact ⟨hp, hfp⟩
        rw [← hσ_dn_img] at hpB
        obtain ⟨q, hq, rfl⟩ := hpB
        rw [hσ_dn_tail] at hφp
        exact ⟨q, by rw [hFeq]; exact ⟨hq, hφp⟩, rfl⟩
    have hσF_face : IsFace P (σ_dn '' F) := by
      refine ⟨?_, hFne.image _, ψ, hψ0, hψeq⟩
      rw [hψeq]; exact fun _ hp => hp.1
    have hσF_dim : affineDim (σ_dn '' F) = 2 := by
      unfold affineDim
      rw [vectorSpan_aff_image_b,
        finrank_map_left_inv_b (vectorSpan ℝ F) σ_dn.linear tailLin (fun q _ => by
          funext i; exact tp_cons_succ_b (ℓ.linear q) q i)]
      exact hF.2
    have hσ_inj : Function.Injective σ_dn := fun a b h => by
      have := congrArg Fin.tail h; rwa [hσ_dn_tail, hσ_dn_tail] at this
    have hσF_ext : (σ_dn '' F).extremePoints ℝ = σ_dn '' (F.extremePoints ℝ) := by
      ext y
      constructor
      · intro hy
        obtain ⟨q, hq, rfl⟩ := hy.1
        refine ⟨q, ⟨hq, ?_⟩, rfl⟩
        intro a ha b hb ⟨s, t, hs, ht, hst, hcomb⟩
        have := hy.2 ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
          ⟨s, t, hs, ht, hst, by rw [← aff_comb_b σ_dn a b hst, hcomb]⟩
        exact hσ_inj this
      · rintro ⟨q, hq, rfl⟩
        refine ⟨⟨q, hq.1, rfl⟩, ?_⟩
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ ⟨s, t, hs, ht, hst, hcomb⟩
        have hq_seg : q ∈ openSegment ℝ a b := by
          refine ⟨s, t, hs, ht, hst, ?_⟩
          have h1 := congrArg Fin.tail hcomb
          rw [← aff_comb_b σ_dn a b hst, hσ_dn_tail, hσ_dn_tail] at h1
          exact h1
        exact congrArg σ_dn (hq.2 ha hb hq_seg)
    have h4 := hnt (σ_dn '' F) ⟨hσF_face, hσF_dim⟩
    rwa [hσF_ext, Set.ncard_image_of_injective _ hσ_inj] at h4
  have hpos_ex : ∃ q ∈ Q, ℓ q < u q := by
    refine ⟨Fin.tail p₀, ⟨p₀, interior_subset hp₀, rfl⟩, ?_⟩
    have h1 := ((hmem (p₀ - (ε / 2) • e₀)).mp hp_minus).2.1
    have h2 := ((hmem (p₀ + (ε / 2) • e₀)).mp hp_plus).2.2
    have ht1 : Fin.tail (p₀ - (ε / 2) • e₀) = Fin.tail p₀ := by
      funext i; simp [Fin.tail, e₀]
    have ht2 : Fin.tail (p₀ + (ε / 2) • e₀) = Fin.tail p₀ := by
      funext i; simp [Fin.tail, e₀]
    rw [ht1] at h1
    rw [ht2] at h2
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e₀, Pi.single_eq_same,
      mul_one] at h1 h2
    linarith
  exact ⟨ℓ, u, hmem, hQ_lat, hQ_nt, fun q hq => (hQ_vtx_int q hq).2, hpos_ex⟩

set_option maxHeartbeats 1200000 in
private lemma tp_height_ge_one_b {m : ℕ}
    {P : Set (SpaceB (m + 1))} {Q : Set (SpaceB m)} {ℓ u : SpaceB m →ᵃ[ℝ] ℝ}
    (hnt : HasNoTriangularTwoFace P)
    (hQ : IsFullDimPolytope Q)
    (hmem : ∀ p : SpaceB (m + 1), p ∈ P ↔ Fin.tail p ∈ Q ∧ ℓ (Fin.tail p) ≤ p 0 ∧ p 0 ≤ u (Fin.tail p))
    (hlu : ∀ q ∈ Q, ℓ q ≤ u q)
    (hvtx : ∀ q ∈ Q.extremePoints ℝ, (∃ k : ℤ, ℓ q = k) ∧ (∃ k : ℤ, u q = k))
    (hpos : ∃ q ∈ Q, ℓ q < u q) :
    ∀ q ∈ Q, (1 : ℝ) ≤ u q - ℓ q := by
  let h : SpaceB m →ᵃ[ℝ] ℝ := u - ℓ
  have hh_eval : ∀ q, h q = u q - ℓ q := fun _ => rfl
  have hh_nonneg : ∀ q ∈ Q, 0 ≤ h q := fun q hq => sub_nonneg.mpr (hlu q hq)
  let V : Finset (SpaceB m) := (finite_extreme_b hQ.1).toFinset
  have hV_eq : (V : Set (SpaceB m)) = Q.extremePoints ℝ := by simp [V]
  have hQ_hull : Q = convexHull ℝ (V : Set (SpaceB m)) := by
    rw [hV_eq]; exact polytope_hull_extreme_b hQ.1
  have hV_pos : ∀ q₀ ∈ Q.extremePoints ℝ, 0 < h q₀ := by
    intro q₀ hq₀
    by_contra hle
    have hq₀0 : h q₀ = 0 := le_antisymm (not_lt.mp hle) (hh_nonneg q₀ hq₀.1)
    let T : Finset (SpaceB m) := V.erase q₀
    have hT_pos_ex : ∃ v ∈ T, 0 < h v := by
      by_contra! hall
      obtain ⟨qp, hqp, hqp_pos⟩ := hpos
      have hnonpos : ∀ q ∈ Q, 0 ≤ (-h) q := by
        rw [hQ_hull]
        apply affine_nonnegative_hull_b (-h)
        intro v hv
        change 0 ≤ -h v
        by_cases hv0 : v = q₀
        · rw [hv0, hq₀0, neg_zero]
        · have hvT : v ∈ T := Finset.mem_erase.mpr ⟨hv0, hv⟩
          linarith [hall v hvT]
      have := hnonpos qp hqp
      change 0 ≤ -(u qp - ℓ qp) at this
      linarith
    have hT_ne : T.Nonempty := let ⟨v, hv, _⟩ := hT_pos_ex; ⟨v, hv⟩
    have hq₀_not_hull : q₀ ∉ convexHull ℝ (T : Set (SpaceB m)) := by
      intro hm
      have hsub : (T : Set (SpaceB m)) ⊆ Q \ {q₀} := by
        intro v hv
        have hv' := Finset.mem_erase.mp hv
        have hvE : v ∈ Q.extremePoints ℝ := by rw [← hV_eq]; exact hv'.2
        exact ⟨hvE.1, hv'.1⟩
      exact (convexHull_min hsub (convex_remove_extreme_b (polytope_convex_b hQ.1) hq₀) hm).2 rfl
    obtain ⟨l, u_sep, hlu_sep, hu_sep⟩ :=
      point_separation_b (convex_convexHull ℝ (T : Set (SpaceB m)))
        (T.finite_toSet.isCompact_convexHull ℝ).isClosed hq₀_not_hull
    let g := offset_linear_b l q₀
    have hg0 : g q₀ = 0 := sub_self _
    have hg_pos : ∀ v ∈ T, 0 < g v := by
      intro v hv
      have hgt := hu_sep v (subset_convexHull ℝ _ hv)
      change 0 < l v - l q₀
      linarith
    obtain ⟨v₁, hv₁T, hv₁_max⟩ := Finset.exists_max_image T (fun v => h v / g v) hT_ne
    let M : ℝ := h v₁ / g v₁
    have hM_pos : 0 < M := by
      obtain ⟨vp, hvpT, hvp_pos⟩ := hT_pos_ex
      exact lt_of_lt_of_le (div_pos hvp_pos (hg_pos vp hvpT)) (hv₁_max vp hvpT)
    let φ : SpaceB m →ᵃ[ℝ] ℝ := M • g - h
    have hφ_eval : ∀ q, φ q = M * g q - h q := fun _ => rfl
    have hφ0 : ∀ q ∈ Q, 0 ≤ φ q := by
      rw [hQ_hull]
      apply affine_nonnegative_hull_b φ
      intro v hv
      rw [hφ_eval]
      by_cases hv0 : v = q₀
      · rw [hv0, hg0, hq₀0]; ring_nf; exact le_rfl
      · have hvT : v ∈ T := Finset.mem_erase.mpr ⟨hv0, hv⟩
        have hle' : h v / g v ≤ M := hv₁_max v hvT
        have := (div_le_iff₀ (hg_pos v hvT)).mp hle'
        linarith
    have hφ_q₀ : φ q₀ = 0 := by rw [hφ_eval, hg0, hq₀0]; ring
    have hφ_v₁ : φ v₁ = 0 := by
      rw [hφ_eval]
      have := div_mul_cancel₀ (h v₁) (hg_pos v₁ hv₁T).ne'
      linarith
    let U : Finset (SpaceB m) := T.filter (fun v => φ v = 0)
    have hU_ne : U.Nonempty := ⟨v₁, Finset.mem_filter.mpr ⟨hv₁T, hφ_v₁⟩⟩
    have hU_hpos : ∀ v ∈ U, 0 < h v := by
      intro v hv
      have hv' := Finset.mem_filter.mp hv
      have hφv : M * g v - h v = 0 := hv'.2
      have hgv := hg_pos v hv'.1
      nlinarith
    let ray : SpaceB m → SpaceB m := fun v => (g v)⁻¹ • (v - q₀)
    have hray_inj : ∀ a ∈ U, ∀ b ∈ U, ray a = ray b → a = b := by
      intro a ha b hb hrab
      have haT := (Finset.mem_filter.mp ha).1
      have hbT := (Finset.mem_filter.mp hb).1
      have hga := hg_pos a haT
      have hgb := hg_pos b hbT
      have haE : a ∈ Q.extremePoints ℝ := by rw [← hV_eq]; exact (Finset.mem_erase.mp haT).2
      have hbE : b ∈ Q.extremePoints ℝ := by rw [← hV_eq]; exact (Finset.mem_erase.mp hbT).2
      have ha0 : a ≠ q₀ := (Finset.mem_erase.mp haT).1
      have hb0 : b ≠ q₀ := (Finset.mem_erase.mp hbT).1
      have hrel : a - q₀ = (g a / g b) • (b - q₀) := by
        have h1 := congrArg (fun w => g a • w) hrab
        simp only [ray, smul_smul, mul_inv_cancel₀ hga.ne', one_smul] at h1
        rw [h1, div_eq_mul_inv]
      rcases lt_trichotomy (g a) (g b) with hlt | heq | hgt
      · exfalso
        let r := g a / g b
        have hr0 : 0 < r := div_pos hga hgb
        have hr1 : r < 1 := (div_lt_one hgb).mpr hlt
        have hseg : a ∈ openSegment ℝ q₀ b := by
          refine ⟨1 - r, r, sub_pos.mpr hr1, hr0, by ring, ?_⟩
          have : (1 - r) • q₀ + r • b - q₀ = r • (b - q₀) := by module
          rw [← sub_eq_zero]
          calc (1 - r) • q₀ + r • b - a = ((1 - r) • q₀ + r • b - q₀) - (a - q₀) := by abel
            _ = 0 := by rw [this, hrel, sub_self]
        exact ha0 (haE.2 hq₀.1 hbE.1 hseg).symm
      · rw [heq, div_self hgb.ne', one_smul] at hrel
        exact sub_left_inj.mp hrel
      · exfalso
        let r := g b / g a
        have hr0 : 0 < r := div_pos hgb hga
        have hr1 : r < 1 := (div_lt_one hga).mpr hgt
        have hrel' : b - q₀ = r • (a - q₀) := by
          rw [hrel, smul_smul]
          have : r * (g a / g b) = 1 := by unfold r; field_simp [hga.ne', hgb.ne']
          rw [this, one_smul]
        have hseg : b ∈ openSegment ℝ q₀ a := by
          refine ⟨1 - r, r, sub_pos.mpr hr1, hr0, by ring, ?_⟩
          have : (1 - r) • q₀ + r • a - q₀ = r • (a - q₀) := by module
          rw [← sub_eq_zero]
          calc (1 - r) • q₀ + r • a - b = ((1 - r) • q₀ + r • a - q₀) - (b - q₀) := by abel
            _ = 0 := by rw [this, hrel', sub_self]
        exact hb0 (hbE.2 hq₀.1 haE.1 hseg).symm
    let R_fin : Finset (SpaceB m) := U.image ray
    let K : Set (SpaceB m) := convexHull ℝ (R_fin : Set (SpaceB m))
    have hK_poly : IsPolytope K := ⟨R_fin, rfl⟩
    obtain ⟨w_star, hw_star, _⟩ :=
      farthest_extreme_b (polytope_compact_b hK_poly)
        ⟨ray v₁, subset_convexHull ℝ _ (Finset.mem_image_of_mem ray (Finset.mem_filter.mpr ⟨hv₁T, hφ_v₁⟩))⟩ 0
    have hw_star_mem : w_star ∈ R_fin := by
      by_contra hnot
      have hsub : (R_fin : Set (SpaceB m)) ⊆ K \ {w_star} := by
        intro w hw
        exact ⟨subset_convexHull ℝ _ hw, fun he => hnot (he ▸ hw)⟩
      exact (convexHull_min hsub (convex_remove_extreme_b (polytope_convex_b hK_poly) hw_star) hw_star.1).2 rfl
    obtain ⟨v_star, hv_star_U, hv_star_ray⟩ := Finset.mem_image.mp hw_star_mem
    have hv_star_T : v_star ∈ T := (Finset.mem_filter.mp hv_star_U).1
    have hv_star_E : v_star ∈ Q.extremePoints ℝ := by
      rw [← hV_eq]; exact (Finset.mem_erase.mp hv_star_T).2
    have hv_star_ne : v_star ≠ q₀ := (Finset.mem_erase.mp hv_star_T).1
    have hv_star_hpos : 0 < h v_star := hU_hpos v_star hv_star_U
    have hedge_func : ∃ ψ_E : SpaceB m →ᵃ[ℝ] ℝ,
        (∀ q ∈ Q, 0 ≤ ψ_E q) ∧ ψ_E q₀ = 0 ∧ ψ_E v_star = 0 ∧
        ∀ v ∈ V, v ≠ q₀ → v ≠ v_star → 0 < ψ_E v := by
      by_cases hRest : (R_fin.erase w_star).Nonempty
      · have hw_not_hull : w_star ∉ convexHull ℝ ((R_fin.erase w_star : Finset (SpaceB m)) : Set (SpaceB m)) := by
          intro hm
          have hsub : ((R_fin.erase w_star : Finset (SpaceB m)) : Set (SpaceB m)) ⊆ K \ {w_star} := by
            intro w hw
            have hw' := Finset.mem_erase.mp hw
            exact ⟨subset_convexHull ℝ _ hw'.2, hw'.1⟩
          exact (convexHull_min hsub (convex_remove_extreme_b (polytope_convex_b hK_poly) hw_star) hm).2 rfl
        obtain ⟨L₀, c₀, hL₀_lt, hL₀_gt⟩ :=
          point_separation_b (convex_convexHull ℝ _)
            ((R_fin.erase w_star).finite_toSet.isCompact_convexHull ℝ).isClosed hw_not_hull
        let L : SpaceB m →ₗ[ℝ] ℝ := L₀ - (L₀ w_star) • g.linear
        let η : SpaceB m →ᵃ[ℝ] ℝ := offset_linear_b L q₀
        have hη_eval : ∀ q, η q = L (q - q₀) := fun q => by
          change L q - L q₀ = L (q - q₀); rw [map_sub]
        have hη_ray : ∀ v ∈ U, η v = g v * (L₀ (ray v) - L₀ w_star) := by
          intro v hv
          have hgv := hg_pos v (Finset.mem_filter.mp hv).1
          have hgv_lin : g.linear (v - q₀) = g v := by
            rw [affine_difference_b, hg0, sub_zero]
          have hsub : v - q₀ = g v • ray v := by
            simp only [ray, smul_smul, mul_inv_cancel₀ hgv.ne', one_smul]
          rw [hη_eval]
          change L₀ (v - q₀) - L₀ w_star * g.linear (v - q₀) = _
          rw [hgv_lin, hsub, map_smul, smul_eq_mul]
          ring
        have hη_q₀ : η q₀ = 0 := by rw [hη_eval, sub_self, map_zero]
        have hη_vstar : η v_star = 0 := by rw [hη_ray v_star hv_star_U, hv_star_ray, sub_self, mul_zero]
        have hη_Upos : ∀ v ∈ U, v ≠ v_star → 0 < η v := by
          intro v hv hvv
          rw [hη_ray v hv]
          have hne_ray : ray v ≠ w_star := by
            intro h; exact hvv (hray_inj v hv v_star hv_star_U (h.trans hv_star_ray.symm))
          have hmem_er : ray v ∈ R_fin.erase w_star :=
            Finset.mem_erase.mpr ⟨hne_ray, Finset.mem_image_of_mem ray hv⟩
          have hgt := hL₀_gt (ray v) (subset_convexHull ℝ _ hmem_er)
          exact mul_pos (hg_pos v (Finset.mem_filter.mp hv).1) (by linarith)
        have hdom_hyp : ∀ v ∈ (V : Set (SpaceB m)), φ v = 0 → 0 ≤ η v := by
          intro v hv hφv
          by_cases hv0 : v = q₀
          · rw [hv0, hη_q₀]
          · have hvU : v ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hv0, hv⟩, hφv⟩
            by_cases hvv : v = v_star
            · rw [hvv, hη_vstar]
            · exact (hη_Upos v hvU hvv).le
        obtain ⟨C, _, hC⟩ := generator_affine_domination_b V hQ_hull φ η hφ0 hdom_hyp
        let ψ_E : SpaceB m →ᵃ[ℝ] ℝ := (C + 1) • φ + η
        refine ⟨ψ_E, ?_, ?_, ?_, ?_⟩
        · intro q hq
          have h1 := hC q hq
          have h2 := hφ0 q hq
          change 0 ≤ (C + 1) * φ q + η q
          change 0 ≤ C * φ q + η q at h1
          linarith
        · change (C + 1) * φ q₀ + η q₀ = 0
          rw [hφ_q₀, hη_q₀]; ring
        · change (C + 1) * φ v_star + η v_star = 0
          rw [(Finset.mem_filter.mp hv_star_U).2, hη_vstar]; ring
        · intro v hv hv0 hvv
          have h1 := hC v (by rw [hQ_hull]; exact subset_convexHull ℝ _ hv)
          have h2 := hφ0 v (by rw [hQ_hull]; exact subset_convexHull ℝ _ hv)
          change 0 < (C + 1) * φ v + η v
          change 0 ≤ C * φ v + η v at h1
          rcases h2.eq_or_lt with hφv0 | hφv_pos
          · have hvU : v ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hv0, hv⟩, hφv0.symm⟩
            rw [← hφv0, mul_zero, zero_add]
            exact hη_Upos v hvU hvv
          · linarith
      · refine ⟨φ, hφ0, hφ_q₀, (Finset.mem_filter.mp hv_star_U).2, ?_⟩
        intro v hv hv0 hvv
        have h2 := hφ0 v (by rw [hQ_hull]; exact subset_convexHull ℝ _ hv)
        rcases h2.eq_or_lt with hφv0 | hφv_pos
        · exfalso
          have hvU : v ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hv0, hv⟩, hφv0.symm⟩
          have hne_ray : ray v ≠ w_star := by
            intro h; exact hvv (hray_inj v hvU v_star hv_star_U (h.trans hv_star_ray.symm))
          exact hRest ⟨ray v, Finset.mem_erase.mpr ⟨hne_ray, Finset.mem_image_of_mem ray hvU⟩⟩
        · exact hφv_pos
    obtain ⟨ψ_E, hψ_nonneg, hψ_q₀, hψ_vstar, hψ_strict⟩ := hedge_func
    let E : Set (SpaceB m) := {q ∈ Q | ψ_E q = 0}
    have hE_eq : E = convexHull ℝ ({q₀, v_star} : Set (SpaceB m)) := by
      ext q
      constructor
      · rintro ⟨hqQ, hψq⟩
        rw [hQ_hull, Finset.convexHull_eq] at hqQ
        obtain ⟨w, hw0, hw1, hcm⟩ := hqQ
        have hsum_zero : ∑ v ∈ V, w v * ψ_E v = 0 := by
          have h1 : ψ_E (V.centerMass w id) = ∑ v ∈ V, w v * ψ_E v := by
            rw [Finset.centerMass_eq_of_sum_1 _ _ hw1, aff_eval_real_b ψ_E, map_sum]
            simp only [id_eq]
            have hlin : ∑ v ∈ V, ψ_E.linear (w v • v) + ψ_E 0 =
                ∑ v ∈ V, (w v * ψ_E.linear v + w v * ψ_E 0) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul]
              congr 1
              refine Finset.sum_congr rfl fun v _ => by rw [map_smul, smul_eq_mul]
            rw [hlin]
            refine Finset.sum_congr rfl fun v _ => by rw [aff_eval_real_b ψ_E v]; ring
          rw [← h1, hcm, hψq]
        have hw_supp : ∀ v ∈ V, v ≠ q₀ → v ≠ v_star → w v = 0 := by
          intro v hv hv0 hvv
          have hnonneg_term : ∀ x ∈ V, 0 ≤ w x * ψ_E x := fun x hx =>
            mul_nonneg (hw0 x hx) (hψ_nonneg x (by rw [hQ_hull]; exact subset_convexHull ℝ _ hx))
          have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg_term).mp hsum_zero v hv
          exact (mul_eq_zero.mp hterm).resolve_right (hψ_strict v hv hv0 hvv).ne'
        have hq₀V : q₀ ∈ V := by rw [← Finset.mem_coe, hV_eq]; exact hq₀
        have hvstarV : v_star ∈ V := by rw [← Finset.mem_coe, hV_eq]; exact hv_star_E
        have hpair_sub : ({q₀, v_star} : Finset (SpaceB m)) ⊆ V := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hsum_w : w q₀ + w v_star = 1 := by
          rw [← hw1, ← Finset.sum_subset hpair_sub (fun x hx hnot => by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            exact hw_supp x hx hnot.1 hnot.2)]
          rw [Finset.sum_pair hv_star_ne.symm]
        have hq_comb : q = w q₀ • q₀ + w v_star • v_star := by
          rw [← hcm, Finset.centerMass_eq_of_sum_1 _ _ hw1]
          rw [← Finset.sum_subset hpair_sub (fun x hx hnot => by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            simp [hw_supp x hx hnot.1 hnot.2])]
          rw [Finset.sum_pair hv_star_ne.symm]
          rfl
        rw [hq_comb]
        exact (convex_convexHull ℝ _)
          (subset_convexHull ℝ _ (Set.mem_insert q₀ _))
          (subset_convexHull ℝ _ (Set.mem_insert_of_mem q₀ (Set.mem_singleton v_star)))
          (hw0 q₀ hq₀V) (hw0 v_star hvstarV) hsum_w
      · intro hq
        have hsub : ({q₀, v_star} : Set (SpaceB m)) ⊆ E := by
          rintro x (rfl | rfl)
          · exact ⟨hq₀.1, hψ_q₀⟩
          · exact ⟨hv_star_E.1, hψ_vstar⟩
        have hE_conv : Convex ℝ E := by
          rintro x ⟨hxQ, hx0⟩ y ⟨hyQ, hy0⟩ s t hs ht hst
          refine ⟨polytope_convex_b hQ.1 hxQ hyQ hs ht hst, ?_⟩
          rw [aff_comb_real_b ψ_E x y hst, hx0, hy0]; ring
        exact convexHull_min hsub hE_conv hq
    let a : SpaceB (m + 1) := Fin.cons (ℓ q₀) q₀
    let b : SpaceB (m + 1) := Fin.cons (ℓ v_star) v_star
    let c : SpaceB (m + 1) := Fin.cons (u v_star) v_star
    let tailLin : SpaceB (m + 1) →ₗ[ℝ] SpaceB m :=
      { toFun := Fin.tail, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let Ψ : SpaceB (m + 1) →ᵃ[ℝ] ℝ := ψ_E.comp tailLin.toAffineMap
    let Tri : Set (SpaceB (m + 1)) := {p ∈ P | Ψ p = 0}
    have hTri_a : a ∈ Tri := by
      refine ⟨(hmem a).mpr ?_, ?_⟩
      · have hta : Fin.tail a = q₀ := by funext i; simp [a, Fin.tail]
        rw [hta]; exact ⟨hq₀.1, by simp [a], by simpa [a] using hlu q₀ hq₀.1⟩
      · change ψ_E (Fin.tail a) = 0
        have hta : Fin.tail a = q₀ := by funext i; simp [a, Fin.tail]
        rw [hta, hψ_q₀]
    have hTri_b : b ∈ Tri := by
      refine ⟨(hmem b).mpr ?_, ?_⟩
      · have htb : Fin.tail b = v_star := by funext i; simp [b, Fin.tail]
        rw [htb]; exact ⟨hv_star_E.1, by simp [b], by simpa [b] using hlu v_star hv_star_E.1⟩
      · change ψ_E (Fin.tail b) = 0
        have htb : Fin.tail b = v_star := by funext i; simp [b, Fin.tail]
        rw [htb, hψ_vstar]
    have hTri_c : c ∈ Tri := by
      refine ⟨(hmem c).mpr ?_, ?_⟩
      · have htc : Fin.tail c = v_star := by funext i; simp [c, Fin.tail]
        rw [htc]; exact ⟨hv_star_E.1, by simpa [c] using hlu v_star hv_star_E.1, by simp [c]⟩
      · change ψ_E (Fin.tail c) = 0
        have htc : Fin.tail c = v_star := by funext i; simp [c, Fin.tail]
        rw [htc, hψ_vstar]
    have hTri_face : IsFace P Tri :=
      ⟨fun _ hp => hp.1, ⟨a, hTri_a⟩, Ψ, fun p hp => hψ_nonneg (Fin.tail p) ((hmem p).mp hp).1, rfl⟩
    have hTri_hull : Tri = convexHull ℝ ({a, b, c} : Set (SpaceB (m + 1))) := by
      apply Set.Subset.antisymm
      · rintro p ⟨hpP, hΨp⟩
        obtain ⟨hqQ, hlo, hhi⟩ := (hmem p).mp hpP
        have hqE : Fin.tail p ∈ E := ⟨hqQ, hΨp⟩
        rw [hE_eq, convexHull_pair] at hqE
        obtain ⟨s, t, hs, ht, hst, hcomb⟩ := hqE
        have hq_eq : Fin.tail p = s • q₀ + t • v_star := hcomb.symm
        have hℓq : ℓ (Fin.tail p) = s * ℓ q₀ + t * ℓ v_star := by
          rw [hq_eq, aff_comb_real_b ℓ q₀ v_star hst]
        have huq : u (Fin.tail p) = s * u q₀ + t * u v_star := by
          rw [hq_eq, aff_comb_real_b u q₀ v_star hst]
        have huq₀ : u q₀ = ℓ q₀ := sub_eq_zero.mp hq₀0
        rw [huq₀] at huq
        by_cases ht0 : t = 0
        · have hs1 : s = 1 := by linarith
          have htail_eq : Fin.tail p = q₀ := by rw [hq_eq, hs1, ht0]; simp
          have hp0_eq : p 0 = ℓ q₀ := by
            rw [htail_eq] at hlo hhi; linarith
          have hpa : p = a := by
            funext i; refine Fin.cases ?_ ?_ i
            · simp [a, hp0_eq]
            · intro j; simpa [a, Fin.tail] using congrFun htail_eq j
          rw [hpa]
          exact subset_convexHull ℝ _ (Set.mem_insert a _)
        · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
          have hden_pos : 0 < t * h v_star := mul_pos ht_pos hv_star_hpos
          let α : ℝ := (p 0 - ℓ (Fin.tail p)) / (t * h v_star)
          have hα0 : 0 ≤ α := div_nonneg (by linarith) hden_pos.le
          have hα1 : α ≤ 1 := (div_le_one hden_pos).mpr (by
            have : u (Fin.tail p) - ℓ (Fin.tail p) = t * h v_star := by
              rw [huq, hℓq, hh_eval]; ring
            linarith)
          have hbc : (1 - α) • b + α • c ∈ convexHull ℝ ({a, b, c} : Set (SpaceB (m + 1))) :=
            (convex_convexHull ℝ _)
              (subset_convexHull ℝ _ (Set.mem_insert_of_mem a (Set.mem_insert b _)))
              (subset_convexHull ℝ _ (Set.mem_insert_of_mem a (Set.mem_insert_of_mem b (Set.mem_singleton c))))
              (sub_nonneg.mpr hα1) hα0 (by ring)
          have hp_eq : p = s • a + t • ((1 - α) • b + α • c) := by
            funext i
            refine Fin.cases ?_ ?_ i
            · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, b, c, Fin.cons_zero]
              have hα_mul : t * α * (u v_star - ℓ v_star) = p 0 - ℓ (Fin.tail p) := by
                have := mul_div_cancel₀ (p 0 - ℓ (Fin.tail p)) hden_pos.ne'
                rw [hh_eval] at this
                unfold α
                rw [hh_eval]
                linarith [this]
              linarith [hℓq, hα_mul]
            · intro j
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, b, c, Fin.cons_succ]
              have hj := congrFun hq_eq j
              simp only [Fin.tail, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj
              rw [hj]; ring
          rw [hp_eq]
          exact (convex_convexHull ℝ _)
            (subset_convexHull ℝ _ (Set.mem_insert a _)) hbc hs ht hst
      · have hP_conv : Convex ℝ P := by
          rintro x hx y hy s t hs ht hst
          obtain ⟨hxQ, hxlo, hxhi⟩ := (hmem x).mp hx
          obtain ⟨hyQ, hylo, hyhi⟩ := (hmem y).mp hy
          have htail_comb : Fin.tail (s • x + t • y) = s • Fin.tail x + t • Fin.tail y := by
            funext i; rfl
          rw [hmem, htail_comb]
          refine ⟨polytope_convex_b hQ.1 hxQ hyQ hs ht hst, ?_, ?_⟩
          · rw [aff_comb_real_b ℓ _ _ hst]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            nlinarith
          · rw [aff_comb_real_b u _ _ hst]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            nlinarith
        have hTri_conv : Convex ℝ Tri := by
          rintro x ⟨hxP, hx0⟩ y ⟨hyP, hy0⟩ s t hs ht hst
          refine ⟨hP_conv hxP hyP hs ht hst, ?_⟩
          rw [aff_comb_real_b Ψ x y hst, hx0, hy0]; ring
        exact convexHull_min (by rintro x (rfl | rfl | rfl) <;> assumption) hTri_conv
    have hTri_dim : affineDim Tri = 2 := by
      let v1 : SpaceB (m + 1) := b - a
      let v2 : SpaceB (m + 1) := c - b
      have hspan : vectorSpan ℝ Tri = Submodule.span ℝ ({v1, v2} : Set (SpaceB (m + 1))) := by
        apply le_antisymm
        · have hmem_Tri : ∀ z ∈ Tri, z - a ∈ Submodule.span ℝ ({v1, v2} : Set (SpaceB (m + 1))) := by
            intro z hz
            rw [hTri_hull] at hz
            have hconv : Convex ℝ {x : SpaceB (m + 1) | x - a ∈ Submodule.span ℝ ({v1, v2} : Set (SpaceB (m + 1)))} := by
              intro x hx y hy s t _ _ hst
              simp only [Set.mem_setOf_eq] at hx hy ⊢
              have he : (s • x + t • y) - a = s • (x - a) + t • (y - a) := by
                calc (s • x + t • y) - a = (s • x + t • y) - (s + t) • a := by rw [hst, one_smul]
                  _ = s • (x - a) + t • (y - a) := by module
              rw [he]
              exact Submodule.add_mem _ (Submodule.smul_mem _ s hx) (Submodule.smul_mem _ t hy)
            refine convexHull_min ?_ hconv hz
            rintro w (rfl | rfl | rfl)
            · simp only [Set.mem_setOf_eq, sub_self, Submodule.zero_mem]
            · exact Submodule.subset_span (Set.mem_insert v1 _)
            · simp only [Set.mem_setOf_eq]
              rw [show c - a = v1 + v2 by simp [v1, v2]]
              exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert v1 _))
                (Submodule.subset_span (Set.mem_insert_of_mem v1 (Set.mem_singleton v2)))
          rw [vectorSpan_def, Submodule.span_le]
          rintro _ ⟨x, hx, y, hy, rfl⟩
          change x - y ∈ Submodule.span ℝ ({v1, v2} : Set (SpaceB (m + 1)))
          rw [show x - y = (x - a) - (y - a) by abel]
          exact Submodule.sub_mem _ (hmem_Tri x hx) (hmem_Tri y hy)
        · rw [Submodule.span_le]
          rintro _ (rfl | rfl)
          · exact vsub_mem_vectorSpan ℝ hTri_b hTri_a
          · exact vsub_mem_vectorSpan ℝ hTri_c hTri_b
      have hind : LinearIndependent ℝ ![v1, v2] := by
        rw [Fintype.linearIndependent_iff]
        intro w hw
        have hsum : w 0 • v1 + w 1 • v2 = 0 := by simpa [Fin.sum_univ_two] using hw
        have htail_eq : w 0 • (v_star - q₀) = 0 := by
          funext j
          have := congrFun hsum j.succ
          simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul,
            v1, v2, a, b, c, Fin.cons_succ] at this
          simpa [sub_self, mul_zero, add_zero] using this
        have hw0 : w 0 = 0 := (smul_eq_zero.mp htail_eq).resolve_right (sub_ne_zero.mpr hv_star_ne)
        have h0_eq := congrFun hsum 0
        simp only [hw0, zero_smul, zero_add, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply,
          smul_eq_mul, v2, b, c, Fin.cons_zero] at h0_eq
        have hne_diff : u v_star - ℓ v_star ≠ 0 := hv_star_hpos.ne'
        have hw1 : w 1 = 0 := (mul_eq_zero.mp h0_eq).resolve_right hne_diff
        intro i; fin_cases i <;> assumption
      unfold affineDim
      rw [hspan]
      have hrange : Set.range ![v1, v2] = ({v1, v2} : Set (SpaceB (m + 1))) := by
        ext x; simp [Fin.exists_fin_two]; tauto
      rw [← hrange, finrank_span_eq_card hind]
      simp
    have hTri_ext_sub : Tri.extremePoints ℝ ⊆ ({a, b, c} : Set (SpaceB (m + 1))) := by
      intro x hx
      by_contra hnot
      have hsub : ({a, b, c} : Set (SpaceB (m + 1))) ⊆ Tri \ {x} := by
        rintro z hz
        refine ⟨?_, fun hzx => hnot (hzx ▸ hz)⟩
        rcases hz with rfl | rfl | rfl <;> assumption
      have hTri_conv : Convex ℝ Tri := by rw [hTri_hull]; exact convex_convexHull ℝ _
      have hx' := hx.1
      rw [hTri_hull] at hx'
      exact (convexHull_min hsub (convex_remove_extreme_b hTri_conv hx) hx').2 rfl
    have hcard_le : (Tri.extremePoints ℝ).ncard ≤ 3 := by
      calc (Tri.extremePoints ℝ).ncard
          ≤ ({a, b, c} : Set (SpaceB (m + 1))).ncard :=
            Set.ncard_le_ncard hTri_ext_sub (by simp)
        _ ≤ 3 := by
            calc ({a, b, c} : Set (SpaceB (m + 1))).ncard
                ≤ ({b, c} : Set (SpaceB (m + 1))).ncard + 1 := Set.ncard_insert_le _ _
              _ ≤ (({c} : Set (SpaceB (m + 1))).ncard + 1) + 1 := by
                  linarith [Set.ncard_insert_le b ({c} : Set (SpaceB (m + 1)))]
              _ = 3 := by simp
    have h4 := hnt Tri ⟨hTri_face, hTri_dim⟩
    omega
  intro q hq
  rw [hQ_hull] at hq
  let g1 : SpaceB m →ᵃ[ℝ] ℝ := h - AffineMap.const ℝ (SpaceB m) 1
  have hg1 : ∀ v ∈ (V : Set (SpaceB m)), 0 ≤ g1 v := by
    intro v hv
    rw [hV_eq] at hv
    obtain ⟨⟨kℓ, hkℓ⟩, ⟨ku, hku⟩⟩ := hvtx v hv
    have hv_pos : 0 < u v - ℓ v := hV_pos v hv
    change 0 ≤ u v - ℓ v - 1
    rw [hku, hkℓ] at hv_pos ⊢
    have hlt : kℓ < ku := by
      have : (0 : ℝ) < (ku : ℝ) - (kℓ : ℝ) := hv_pos
      exact_mod_cast (sub_pos.mp this)
    have hge : (1 : ℤ) ≤ ku - kℓ := by omega
    have hge' : (1 : ℝ) ≤ ((ku - kℓ : ℤ) : ℝ) := by exact_mod_cast hge
    push_cast at hge'
    linarith
  have := affine_nonnegative_hull_b g1 hg1 q hq
  change 0 ≤ u q - ℓ q - 1 at this
  linarith

private lemma tp_volume_fubini_b {m : ℕ}
    {P : Set (SpaceB (m + 1))} {Q : Set (SpaceB m)} {ℓ u : SpaceB m →ᵃ[ℝ] ℝ}
    (hP : IsPolytope P) (hQ : IsFullDimPolytope Q)
    (hmem : ∀ p : SpaceB (m + 1), p ∈ P ↔ Fin.tail p ∈ Q ∧ ℓ (Fin.tail p) ≤ p 0 ∧ p 0 ≤ u (Fin.tail p))
    (hge1 : ∀ q ∈ Q, (1 : ℝ) ≤ u q - ℓ q) :
    volume.real P = ∫ q in Q, (u q - ℓ q) ∂volume ∧
    volume.real Q ≤ volume.real P ∧
    (volume.real Q = volume.real P → ∀ q : SpaceB m, u q - ℓ q = 1) := by
  have hℓ_cont : Continuous ℓ := by
    have : ⇑ℓ = fun q => ℓ.linear q + ℓ 0 := funext (aff_eval_real_b ℓ)
    rw [this]; exact ℓ.linear.continuous_of_finiteDimensional.add continuous_const
  have hu_cont : Continuous u := by
    have : ⇑u = fun q => u.linear q + u 0 := funext (aff_eval_real_b u)
    rw [this]; exact u.linear.continuous_of_finiteDimensional.add continuous_const
  have hh_cont : Continuous (fun q => u q - ℓ q) := hu_cont.sub hℓ_cont
  have hQ_comp : IsCompact Q := polytope_compact_b hQ.1
  have hQ_meas : MeasurableSet Q := hQ_comp.isClosed.measurableSet
  have hQ_fin : volume Q < ⊤ := hQ_comp.measure_lt_top
  have hP_meas : MeasurableSet P := (polytope_compact_b hP).isClosed.measurableSet
  let e_split : SpaceB (m + 1) ≃ᵐ ℝ × SpaceB m :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  have he_mp : MeasurePreserving e_split volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  let P_prod : Set (ℝ × SpaceB m) := e_split.symm ⁻¹' P
  have hP_prod_meas : MeasurableSet P_prod := hP_meas.preimage e_split.symm.measurable
  have hP_prod_mem : ∀ zq : ℝ × SpaceB m, zq ∈ P_prod ↔ zq.2 ∈ Q ∧ ℓ zq.2 ≤ zq.1 ∧ zq.1 ≤ u zq.2 := by
    intro ⟨z, q⟩
    change e_split.symm (z, q) ∈ P ↔ _
    rw [hmem]
    have h0 : e_split.symm (z, q) 0 = z := by
      simp [e_split, MeasurableEquiv.piFinSuccAbove]
    have ht : Fin.tail (e_split.symm (z, q)) = q := by
      funext i
      simp [e_split, MeasurableEquiv.piFinSuccAbove, Fin.tail]
    rw [h0, ht]
  have hvol_P : volume P = ∫⁻ q in Q, ENNReal.ofReal (u q - ℓ q) ∂volume := by
    have h1 : volume P = (volume.prod volume) P_prod := by
      rw [← he_mp.measure_preimage hP_prod_meas.nullMeasurableSet]
      congr 1
      ext p; simp [P_prod]
    rw [h1, Measure.prod_apply_symm hP_prod_meas]
    rw [← lintegral_indicator hQ_meas]
    refine lintegral_congr fun q => ?_
    by_cases hq : q ∈ Q
    · rw [Set.indicator_of_mem hq]
      have hslice : (fun z : ℝ => (z, q)) ⁻¹' P_prod = Set.Icc (ℓ q) (u q) := by
        ext z
        exact (hP_prod_mem (z, q)).trans (by simp [hq])
      rw [hslice, Real.volume_Icc]
    · rw [Set.indicator_of_notMem hq]
      have hslice : (fun z : ℝ => (z, q)) ⁻¹' P_prod = ∅ := by
        ext z
        exact (hP_prod_mem (z, q)).trans (by simp [hq])
      rw [hslice, measure_empty]
  have hint : IntegrableOn (fun q => u q - ℓ q) Q volume :=
    hh_cont.continuousOn.integrableOn_compact hQ_comp
  have hvol_real : volume.real P = ∫ q in Q, (u q - ℓ q) ∂volume := by
    rw [Measure.real, hvol_P]
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_restrict_of_forall_mem hQ_meas (fun q hq =>
        show (0 : ℝ) ≤ u q - ℓ q by linarith [hge1 q hq]))
      hh_cont.aestronglyMeasurable]
  have hle : volume.real Q ≤ volume.real P := by
    rw [hvol_real]
    have h1 : volume.real Q = ∫ _ in Q, (1 : ℝ) ∂volume := by
      simp [Measure.real]
    rw [h1]
    exact setIntegral_mono_on (integrableOn_const hQ_fin.ne) hint hQ_meas hge1
  refine ⟨hvol_real, hle, ?_⟩
  intro heq
  have hint_zero : ∫ q in Q, ((u q - ℓ q) - 1) ∂volume = 0 := by
    rw [integral_sub hint (integrableOn_const hQ_fin.ne)]
    simp only [integral_const, MeasurableSet.univ, Measure.restrict_apply, Set.univ_inter,
      smul_eq_mul, mul_one, Measure.real]
    change (∫ a in Q, (u a - ℓ a) ∂volume) - volume.real Q = 0
    linarith
  have hinter_eq : ∀ q ∈ interior Q, u q - ℓ q = 1 := by
    intro q hq
    by_contra hne
    have hpos_q : 0 < (u q - ℓ q) - 1 :=
      lt_of_le_of_ne (sub_nonneg.mpr (hge1 q (interior_subset hq))) (fun h => hne (by linarith))
    have hopen1 : IsOpen (interior Q ∩ {y | (u q - ℓ q - 1) / 2 < u y - ℓ y - 1}) :=
      isOpen_interior.inter (isOpen_lt continuous_const (hh_cont.sub continuous_const))
    have hq_in : q ∈ interior Q ∩ {y | (u q - ℓ q - 1) / 2 < u y - ℓ y - 1} :=
      ⟨hq, show (u q - ℓ q - 1) / 2 < u q - ℓ q - 1 by linarith⟩
    obtain ⟨δ, hδ, hB⟩ := Metric.isOpen_iff.mp hopen1 q hq_in
    have hB_sub_Q : Metric.ball q δ ⊆ Q := fun y hy => interior_subset (hB hy).1
    have hB_vol_pos : 0 < volume.real (Metric.ball q δ) := by
      have hpos_m : 0 < volume (Metric.ball q δ) := Metric.measure_ball_pos volume q hδ
      have hfin_m : volume (Metric.ball q δ) ≠ ⊤ :=
        ne_top_of_le_ne_top hQ_fin.ne (measure_mono hB_sub_Q)
      exact ENNReal.toReal_pos hpos_m.ne' hfin_m
    have hint_ge : ((u q - ℓ q - 1) / 2) * volume.real (Metric.ball q δ) ≤
        ∫ y in Q, ((u y - ℓ y) - 1) ∂volume := by
      calc ((u q - ℓ q - 1) / 2) * volume.real (Metric.ball q δ)
          = ∫ _ in Metric.ball q δ, ((u q - ℓ q - 1) / 2) ∂volume := by
            simp [Measure.real, mul_comm]
        _ ≤ ∫ y in Metric.ball q δ, ((u y - ℓ y) - 1) ∂volume :=
            setIntegral_mono_on
              (integrableOn_const (ne_top_of_le_ne_top hQ_fin.ne (measure_mono hB_sub_Q)))
              (hint.sub (integrableOn_const hQ_fin.ne) |>.mono_set hB_sub_Q)
              Metric.isOpen_ball.measurableSet
              (fun y hy => (hB hy).2.le)
        _ ≤ ∫ y in Q, ((u y - ℓ y) - 1) ∂volume :=
            setIntegral_mono_set
              (hint.sub (integrableOn_const hQ_fin.ne))
              (ae_restrict_of_forall_mem hQ_meas (fun y hy => sub_nonneg.mpr (hge1 y hy)))
              (Filter.Eventually.of_forall hB_sub_Q)
    have hprod_pos : 0 < ((u q - ℓ q - 1) / 2) * volume.real (Metric.ball q δ) :=
      mul_pos (by linarith) hB_vol_pos
    linarith
  obtain ⟨q₀, hq₀⟩ := hQ.2
  intro q
  have hopen_line : IsOpen ((fun t : ℝ => q₀ + t • (q - q₀)) ⁻¹' interior Q) :=
    isOpen_interior.preimage (by fun_prop)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen_line 0 (by simpa using hq₀)
  have ht_pos : 0 < ε / 2 := by linarith
  have hqt : q₀ + (ε / 2) • (q - q₀) ∈ interior Q :=
    hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]; linarith)
  have h1 := hinter_eq q₀ hq₀
  have h2 := hinter_eq _ hqt
  have hlin : (u - ℓ).linear (q - q₀) = 0 := by
    have hd := affine_difference_b (u - ℓ) (q₀ + (ε / 2) • (q - q₀)) q₀
    rw [add_sub_cancel_left, map_smul, smul_eq_mul] at hd
    change (ε / 2) * (u - ℓ).linear (q - q₀) = (u (q₀ + (ε / 2) • (q - q₀)) - ℓ (q₀ + (ε / 2) • (q - q₀))) - (u q₀ - ℓ q₀) at hd
    rw [h1, h2, sub_self] at hd
    exact (mul_eq_zero.mp hd).resolve_left ht_pos.ne'
  have hd := affine_difference_b (u - ℓ) q q₀
  rw [hlin] at hd
  change (0 : ℝ) = (u q - ℓ q) - (u q₀ - ℓ q₀) at hd
  linarith

private lemma tp_shear_equiv_b {m : ℕ}
    (ψ : SpaceB m ≃ᵃ[ℝ] SpaceB m)
    (hψΛ : ψ.linear '' (integerLattice m : Set (SpaceB m)) = (integerLattice m : Set (SpaceB m)))
    (ℓ : SpaceB m →ᵃ[ℝ] ℝ)
    (hℓ_int : ∀ x ∈ integerLattice m, ∃ k : ℤ, ℓ.linear x = k) :
    ∃ Ψ : SpaceB (m + 1) ≃ᵃ[ℝ] SpaceB (m + 1),
      (∀ p, Ψ p = Fin.cons (p 0 - ℓ (Fin.tail p)) (ψ (Fin.tail p))) ∧
      Ψ.linear '' (integerLattice (m + 1) : Set (SpaceB (m + 1))) =
        (integerLattice (m + 1) : Set (SpaceB (m + 1))) := by
  let L : SpaceB (m + 1) ≃ₗ[ℝ] SpaceB (m + 1) :=
    { toFun := fun p => Fin.cons (p 0 - ℓ.linear (Fin.tail p)) (ψ.linear (Fin.tail p))
      invFun := fun p => Fin.cons (p 0 + ℓ.linear (ψ.linear.symm (Fin.tail p))) (ψ.linear.symm (Fin.tail p))
      map_add' := fun x y => by
        funext i; refine Fin.cases ?_ ?_ i
        · have ht : Fin.tail (x + y) = Fin.tail x + Fin.tail y := rfl
          simp only [Fin.cons_zero, Pi.add_apply, ht, map_add]; ring
        · intro j; change ψ.linear (Fin.tail x + Fin.tail y) j = _; simp [map_add]
      map_smul' := fun c x => by
        funext i; refine Fin.cases ?_ ?_ i
        · have ht : Fin.tail (c • x) = c • Fin.tail x := rfl
          simp only [Fin.cons_zero, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ht, map_smul]; ring
        · intro j; change ψ.linear (c • Fin.tail x) j = _; simp [map_smul]
      left_inv := fun p => by
        funext i; refine Fin.cases ?_ ?_ i
        · simp [Fin.tail_cons]
        · intro j; simp [Fin.tail_cons, Fin.tail]
      right_inv := fun p => by
        funext i; refine Fin.cases ?_ ?_ i
        · simp [Fin.tail_cons]
        · intro j; simp [Fin.tail_cons, Fin.tail] }
  let c₀ : SpaceB (m + 1) := Fin.cons (-ℓ 0) (ψ 0)
  let Ψ : SpaceB (m + 1) ≃ᵃ[ℝ] SpaceB (m + 1) :=
    L.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ c₀)
  refine ⟨Ψ, ?_, ?_⟩
  · intro p
    funext i
    refine Fin.cases ?_ ?_ i
    · change (p 0 - ℓ.linear (Fin.tail p)) + (-ℓ 0) = p 0 - ℓ (Fin.tail p)
      rw [aff_eval_real_b ℓ (Fin.tail p)]; ring
    · intro j
      change ψ.linear (Fin.tail p) j + ψ 0 j = ψ (Fin.tail p) j
      have := congrFun (affine_eval_b ψ (Fin.tail p)) j
      exact this.symm
  · have hlin_eq : Ψ.linear = L := by ext p i; rfl
    rw [hlin_eq]
    have hψ_symm : ∀ y ∈ integerLattice m, ψ.linear.symm y ∈ integerLattice m := by
      intro y hy
      have hy' : y ∈ (integerLattice m : Set (SpaceB m)) := hy
      rw [← hψΛ] at hy'
      obtain ⟨x, hx, rfl⟩ := hy'
      simpa using hx
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩ i
      refine Fin.cases ?_ ?_ i
      · obtain ⟨k0, hk0⟩ := hx 0
        have htx : Fin.tail x ∈ integerLattice m := fun j => hx j.succ
        obtain ⟨kℓ, hkℓ⟩ := hℓ_int (Fin.tail x) htx
        exact ⟨k0 - kℓ, by change x 0 - ℓ.linear (Fin.tail x) = _; rw [hk0, hkℓ]; push_cast; rfl⟩
      · intro j
        have htx : Fin.tail x ∈ integerLattice m := fun r => hx r.succ
        have hmem : ψ.linear (Fin.tail x) ∈ (integerLattice m : Set (SpaceB m)) := by
          rw [← hψΛ]; exact ⟨Fin.tail x, htx, rfl⟩
        exact hmem j
    · intro hy
      refine ⟨L.symm y, ?_, L.apply_symm_apply y⟩
      intro i
      refine Fin.cases ?_ ?_ i
      · obtain ⟨k0, hk0⟩ := hy 0
        have hty : Fin.tail y ∈ integerLattice m := fun j => hy j.succ
        have hsy := hψ_symm (Fin.tail y) hty
        obtain ⟨kℓ, hkℓ⟩ := hℓ_int (ψ.linear.symm (Fin.tail y)) hsy
        exact ⟨k0 + kℓ, by change y 0 + ℓ.linear (ψ.linear.symm (Fin.tail y)) = _; rw [hk0, hkℓ]; push_cast; rfl⟩
      · intro j
        have hty : Fin.tail y ∈ integerLattice m := fun r => hy r.succ
        exact hψ_symm (Fin.tail y) hty j

private lemma tp_perm_equiv_b {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    ∃ Φ : SpaceB k ≃ᵃ[ℝ] SpaceB k,
      (∀ p i, Φ p i = p (σ i)) ∧
      Φ.linear '' (integerLattice k : Set (SpaceB k)) = (integerLattice k : Set (SpaceB k)) := by
  let L : SpaceB k ≃ₗ[ℝ] SpaceB k :=
    { toFun := fun p i => p (σ i)
      invFun := fun p i => p (σ.symm i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun p => by funext i; simp
      right_inv := fun p => by funext i; simp }
  refine ⟨L.toAffineEquiv, fun _ _ => rfl, ?_⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    exact hx (σ i)
  · intro hy
    exact ⟨L.symm y, fun i => hy (σ.symm i), L.apply_symm_apply y⟩

private lemma tp_trapezoid_vertex_extreme_b {m : ℕ} (hm : 2 ≤ m) :
    (0 : SpaceB m) ∈ (trapezoidPrism hm).extremePoints ℝ ∧
    (Pi.single ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hm⟩ (1 : ℝ) : SpaceB m) ∈
      (trapezoidPrism hm).extremePoints ℝ ∧
    ((Pi.single ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hm⟩ (1 : ℝ) : SpaceB m) +
      Pi.single ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hm⟩ (1 : ℝ)) ∈
      (trapezoidPrism hm).extremePoints ℝ ∧
    ∀ k : Fin m, 2 ≤ k.val →
      (Pi.single k (1 : ℝ) : SpaceB m) ∈ (trapezoidPrism hm).extremePoints ℝ := by
  let i0 : Fin m := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hm⟩
  let i1 : Fin m := ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hm⟩
  have h01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; simp [i0, i1] at this
  have hmem_iff : ∀ x : SpaceB m, x ∈ trapezoidPrism hm ↔
      0 ≤ x i0 ∧ 0 ≤ x i1 ∧ x i1 ≤ 1 ∧ x i0 + x i1 ≤ 2 ∧
      ∀ k : Fin m, 2 ≤ k.val → 0 ≤ x k ∧ x k ≤ 1 := by
    intro x
    change (![x i0, x i1] ∈ trapezoid2D ∧ _) ↔ _
    rw [trapezoid_coordinates_b]
    tauto
  have hcoord_ext : ∀ x : SpaceB m, x ∈ trapezoidPrism hm →
      (∀ a ∈ trapezoidPrism hm, ∀ b ∈ trapezoidPrism hm, ∀ s t : ℝ,
        0 < s → 0 < t → s + t = 1 → s • a + t • b = x → a = x) →
      x ∈ (trapezoidPrism hm).extremePoints ℝ := by
    intro x hx hmix
    refine ⟨hx, ?_⟩
    intro a ha b hb ⟨s, t, hs, ht, hst, hcomb⟩
    exact hmix a ha b hb s t hs ht hst hcomb
  have hzero_le : ∀ {s t r1 r2 : ℝ}, 0 < s → 0 < t → 0 ≤ r1 → 0 ≤ r2 → s * r1 + t * r2 = 0 → r1 = 0 := by
    intro s t r1 r2 hs ht hr1 hr2 heq
    by_contra hne
    have h1 := mul_pos hs (lt_of_le_of_ne hr1 (Ne.symm hne))
    have h2 := mul_nonneg ht.le hr2
    linarith
  have hone_ge : ∀ {s t r1 r2 : ℝ}, 0 < s → 0 < t → s + t = 1 → r1 ≤ 1 → r2 ≤ 1 → s * r1 + t * r2 = 1 → r1 = 1 := by
    intro s t r1 r2 hs ht hst hr1 hr2 heq
    have h := hzero_le hs ht (sub_nonneg.mpr hr1) (sub_nonneg.mpr hr2) (by linarith)
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply hcoord_ext 0 ((hmem_iff 0).mpr (by simp))
    intro a ha b hb s t hs ht _ hcomb
    have ha' := (hmem_iff a).mp ha
    have hb' := (hmem_iff b).mp hb
    funext k
    have hk := congrFun hcomb k
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hk
    by_cases hk0 : k = i0
    · subst hk0; exact hzero_le hs ht ha'.1 hb'.1 hk
    by_cases hk1 : k = i1
    · subst hk1; exact hzero_le hs ht ha'.2.1 hb'.2.1 hk
    have hk2 : 2 ≤ k.val := by
      have : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
      have : k.val ≠ 1 := fun h => hk1 (Fin.ext h)
      omega
    exact hzero_le hs ht (ha'.2.2.2.2 k hk2).1 (hb'.2.2.2.2 k hk2).1 hk
  · let v1 : SpaceB m := Pi.single i1 (1 : ℝ)
    have hv1_mem : v1 ∈ trapezoidPrism hm := (hmem_iff v1).mpr <| by
      refine ⟨by simp [v1, h01], by simp [v1], by simp [v1], by simp [v1, h01], fun k hk => ?_⟩
      have hki1 : k ≠ i1 := fun h => by subst h; simp [i1] at hk
      simp [v1, Pi.single_apply, hki1]
    apply hcoord_ext v1 hv1_mem
    intro a ha b hb s t hs ht hst hcomb
    have ha' := (hmem_iff a).mp ha
    have hb' := (hmem_iff b).mp hb
    funext k
    have hk := congrFun hcomb k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
    by_cases hk0 : k = i0
    · subst hk0
      have hv : v1 i0 = 0 := by simp [v1, h01]
      rw [hv] at hk ⊢
      exact hzero_le hs ht ha'.1 hb'.1 hk
    by_cases hk1 : k = i1
    · subst hk1
      have hv : v1 i1 = 1 := by simp [v1]
      rw [hv] at hk ⊢
      exact hone_ge hs ht hst ha'.2.2.1 hb'.2.2.1 hk
    have hk2 : 2 ≤ k.val := by
      have : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
      have : k.val ≠ 1 := fun h => hk1 (Fin.ext h)
      omega
    have hv : v1 k = 0 := by simp [v1, Pi.single_apply, hk1]
    rw [hv] at hk ⊢
    exact hzero_le hs ht (ha'.2.2.2.2 k hk2).1 (hb'.2.2.2.2 k hk2).1 hk
  · let v2 : SpaceB m := Pi.single i0 (1 : ℝ) + Pi.single i1 (1 : ℝ)
    have hv2_mem : v2 ∈ trapezoidPrism hm := (hmem_iff v2).mpr <| by
      refine ⟨by simp [v2, h01], by simp [v2, h01.symm], by simp [v2, h01.symm],
        by simp [v2, h01, h01.symm]; norm_num, fun k hk => ?_⟩
      have hki0 : k ≠ i0 := fun h => by subst h; simp [i0] at hk
      have hki1 : k ≠ i1 := fun h => by subst h; simp [i1] at hk
      simp [v2, Pi.single_apply, hki0, hki1]
    apply hcoord_ext v2 hv2_mem
    intro a ha b hb s t hs ht hst hcomb
    have ha' := (hmem_iff a).mp ha
    have hb' := (hmem_iff b).mp hb
    have ha1 : a i1 = 1 := by
      have hk := congrFun hcomb i1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v2, Pi.single_apply, h01.symm,
        ite_false, ite_true, zero_add] at hk
      exact hone_ge hs ht hst ha'.2.2.1 hb'.2.2.1 hk
    have ha0 : a i0 = 1 := by
      have hk0 := congrFun hcomb i0
      have hk1 := congrFun hcomb i1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v2, Pi.single_apply, h01, h01.symm,
        ite_false, ite_true, add_zero, zero_add] at hk0 hk1
      have hsum := hzero_le hs ht (show 0 ≤ 2 - (a i0 + a i1) by linarith [ha'.2.2.2.1])
        (show 0 ≤ 2 - (b i0 + b i1) by linarith [hb'.2.2.2.1])
        (by linarith)
      linarith
    funext k
    by_cases hk0 : k = i0
    · subst hk0; simp [v2, h01, ha0]
    by_cases hk1 : k = i1
    · subst hk1; simp [v2, h01.symm, ha1]
    have hk2 : 2 ≤ k.val := by
      have : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
      have : k.val ≠ 1 := fun h => hk1 (Fin.ext h)
      omega
    have hk := congrFun hcomb k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v2, Pi.single_apply, hk0, hk1,
      ite_false, add_zero] at hk ⊢
    exact hzero_le hs ht (ha'.2.2.2.2 k hk2).1 (hb'.2.2.2.2 k hk2).1 hk
  · intro k hk
    let wk : SpaceB m := Pi.single k (1 : ℝ)
    have hki0 : k ≠ i0 := fun h => by subst h; simp [i0] at hk
    have hki1 : k ≠ i1 := fun h => by subst h; simp [i1] at hk
    have hwk_mem : wk ∈ trapezoidPrism hm := (hmem_iff wk).mpr <| by
      refine ⟨by simp [wk, hki0.symm], by simp [wk, hki1.symm], by simp [wk, hki1.symm],
        by simp [wk, hki0.symm, hki1.symm], fun r hr => ?_⟩
      by_cases hrk : r = k <;> simp [wk, Pi.single_apply, hrk]
    apply hcoord_ext wk hwk_mem
    intro a ha b hb s t hs ht hst hcomb
    have ha' := (hmem_iff a).mp ha
    have hb' := (hmem_iff b).mp hb
    funext r
    have hr := congrFun hcomb r
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hr
    by_cases hrk : r = k
    · subst hrk
      have hw : wk r = 1 := by simp [wk]
      rw [hw] at hr ⊢
      exact hone_ge hs ht hst (ha'.2.2.2.2 r hk).2 (hb'.2.2.2.2 r hk).2 hr
    by_cases hr0 : r = i0
    · subst hr0
      have hw : wk i0 = 0 := by simp [wk, hki0.symm]
      rw [hw] at hr ⊢
      exact hzero_le hs ht ha'.1 hb'.1 hr
    by_cases hr1 : r = i1
    · subst hr1
      have hw : wk i1 = 0 := by simp [wk, hki1.symm]
      rw [hw] at hr ⊢
      exact hzero_le hs ht ha'.2.1 hb'.2.1 hr
    have hr2 : 2 ≤ r.val := by
      have : r.val ≠ 0 := fun h => hr0 (Fin.ext h)
      have : r.val ≠ 1 := fun h => hr1 (Fin.ext h)
      omega
    have hw : wk r = 0 := by simp [wk, Pi.single_apply, hrk]
    rw [hw] at hr ⊢
    exact hzero_le hs ht (ha'.2.2.2.2 r hr2).1 (hb'.2.2.2.2 r hr2).1 hr

private lemma tp_trapezoid_rigidity_b {m : ℕ} (hm : 2 ≤ m)
    {P : Set (SpaceB (m + 1))} {Q : Set (SpaceB m)} {ℓ u : SpaceB m →ᵃ[ℝ] ℝ}
    (hmem : ∀ p : SpaceB (m + 1), p ∈ P ↔ Fin.tail p ∈ Q ∧ ℓ (Fin.tail p) ≤ p 0 ∧ p 0 ≤ u (Fin.tail p))
    (hvtx : ∀ q ∈ Q.extremePoints ℝ, (∃ k : ℤ, ℓ q = k) ∧ (∃ k : ℤ, u q = k))
    (hconst : ∀ q : SpaceB m, u q - ℓ q = 1)
    (heq : IsLatticeAffineEquiv (integerLattice m) Q (trapezoidPrism hm)) :
    IsLatticeAffineEquiv (integerLattice (m + 1)) P (trapezoidPrism (by omega : 2 ≤ m + 1)) := by
  obtain ⟨ψ, hψΛ, hψQ⟩ := heq
  let ℓ' : SpaceB m →ᵃ[ℝ] ℝ := ℓ.comp ψ.symm.toAffineMap
  have hℓ'_vtx : ∀ w ∈ (trapezoidPrism hm).extremePoints ℝ, ∃ k : ℤ, ℓ' w = k := by
    intro w hw
    rw [← hψQ, tp_affine_extreme_image_b] at hw
    obtain ⟨q, hq, rfl⟩ := hw
    simpa [ℓ'] using (hvtx q hq).1
  obtain ⟨hv0, hv1, hv2, hwk⟩ := tp_trapezoid_vertex_extreme_b hm
  let i0 : Fin m := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hm⟩
  let i1 : Fin m := ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hm⟩
  have hℓ'_basis : ∀ i : Fin m, ∃ k : ℤ, ℓ'.linear (Pi.single i (1 : ℝ)) = k := by
    intro i
    by_cases hi0 : i = i0
    · subst hi0
      obtain ⟨k1, hk1⟩ := hℓ'_vtx _ hv1
      obtain ⟨k2, hk2⟩ := hℓ'_vtx _ hv2
      refine ⟨k2 - k1, ?_⟩
      have hd := affine_difference_b ℓ' (Pi.single i0 (1 : ℝ) + Pi.single i1 (1 : ℝ)) (Pi.single i1 (1 : ℝ))
      rw [add_sub_cancel_right] at hd
      rw [hd, hk2, hk1]; push_cast; rfl
    by_cases hi1 : i = i1
    · subst hi1
      obtain ⟨k0, hk0⟩ := hℓ'_vtx _ hv0
      obtain ⟨k1, hk1⟩ := hℓ'_vtx _ hv1
      refine ⟨k1 - k0, ?_⟩
      have hd := affine_difference_b ℓ' (Pi.single i1 (1 : ℝ)) 0
      rw [sub_zero] at hd
      rw [hd, hk1, hk0]; push_cast; rfl
    have hi2 : 2 ≤ i.val := by
      have : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
      have : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
      omega
    obtain ⟨k0, hk0⟩ := hℓ'_vtx _ hv0
    obtain ⟨ki, hki⟩ := hℓ'_vtx _ (hwk i hi2)
    refine ⟨ki - k0, ?_⟩
    have hd := affine_difference_b ℓ' (Pi.single i (1 : ℝ)) 0
    rw [sub_zero] at hd
    rw [hd, hki, hk0]; push_cast; rfl
  have hℓ_int : ∀ x ∈ integerLattice m, ∃ k : ℤ, ℓ.linear x = k := by
    intro x hx
    have hψx : ψ.linear x ∈ integerLattice m := by
      change ψ.linear x ∈ (integerLattice m : Set (SpaceB m))
      rw [← hψΛ]; exact ⟨x, hx, rfl⟩
    choose c hc using fun i => hψx i
    choose d hd using hℓ'_basis
    refine ⟨∑ i, c i * d i, ?_⟩
    have hlin : ℓ.linear x = ℓ'.linear (ψ.linear x) := by
      change ℓ.linear x = ℓ.linear (ψ.symm.linear (ψ.linear x))
      simp
    rw [hlin]
    have hexp : ψ.linear x = ∑ i, (c i : ℝ) • Pi.single i (1 : ℝ) := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simpa using hc j
      · intro i _ hij; simp [Pi.single_apply, hij.symm]
      · simp
    rw [hexp, map_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, hd i]
  obtain ⟨Ψ₁, hΨ₁_eval, hΨ₁_lat⟩ := tp_shear_equiv_b ψ hψΛ ℓ hℓ_int
  let σ : Equiv.Perm (Fin (m + 1)) :=
    { toFun := fun i => if h : i.val < m then ⟨i.val + 1, by omega⟩ else ⟨0, by omega⟩
      invFun := fun i => if h : i.val = 0 then ⟨m, by omega⟩ else ⟨i.val - 1, by omega⟩
      left_inv := fun i => by
        by_cases h : i.val < m
        · simp [h]
        · have hi : i.val = m := by omega
          simp [h, Fin.ext_iff, hi]
      right_inv := fun i => by
        by_cases h : i.val = 0
        · simp [h, Fin.ext_iff]
        · have hi : i.val - 1 < m := by omega
          simp [h, hi, Fin.ext_iff]; omega }
  obtain ⟨Φ_perm, hΦ_eval, hΦ_lat⟩ := tp_perm_equiv_b σ
  refine ⟨Ψ₁.trans Φ_perm, ?_, ?_⟩
  · rw [tp_trans_linear_image_b, hΨ₁_lat, hΦ_lat]
  · ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨hqQ, hlo, hhi⟩ := (hmem p).mp hp
      have hψq : ψ (Fin.tail p) ∈ trapezoidPrism hm := hψQ ▸ ⟨Fin.tail p, hqQ, rfl⟩
      have h0_icc : p 0 - ℓ (Fin.tail p) ∈ Set.Icc (0 : ℝ) 1 := by
        have := hconst (Fin.tail p)
        exact ⟨by linarith, by linarith⟩
      have hy_val : ∀ k : Fin (m + 1),
          (Ψ₁.trans Φ_perm) p k =
            if h : k.val < m then ψ (Fin.tail p) ⟨k.val, h⟩ else p 0 - ℓ (Fin.tail p) := by
        intro k
        change Φ_perm (Ψ₁ p) k = _
        rw [hΦ_eval, hΨ₁_eval]
        by_cases h : k.val < m
        · simp only [σ, Equiv.coe_fn_mk, dif_pos h]
          exact tp_cons_succ_b (p 0 - ℓ (Fin.tail p)) (ψ (Fin.tail p)) ⟨k.val, h⟩
        · simp only [σ, Equiv.coe_fn_mk, dif_neg h]
          rfl
      refine ⟨?_, ?_⟩
      · have h0' : (Ψ₁.trans Φ_perm) p ⟨0, by omega⟩ = ψ (Fin.tail p) ⟨0, by omega⟩ := by
          rw [hy_val]; simp [show 0 < m by omega]
        have h1' : (Ψ₁.trans Φ_perm) p ⟨1, by omega⟩ = ψ (Fin.tail p) ⟨1, by omega⟩ := by
          rw [hy_val]; simp [show 1 < m by omega]
        change ![(Ψ₁.trans Φ_perm) p ⟨0, _⟩, (Ψ₁.trans Φ_perm) p ⟨1, _⟩] ∈ trapezoid2D
        rw [h0', h1']
        exact hψq.1
      · intro k hk
        rw [hy_val]
        by_cases hlt : k.val < m
        · simp only [dif_pos hlt]
          exact hψq.2 ⟨k.val, hlt⟩ hk
        · simp only [dif_neg hlt]
          exact h0_icc
    · intro hy
      let q_img : SpaceB m := fun i => y ⟨i.val, by omega⟩
      have hq_img : q_img ∈ trapezoidPrism hm := by
        refine ⟨hy.1, fun i hi => hy.2 ⟨i.val, by omega⟩ hi⟩
      rw [← hψQ] at hq_img
      obtain ⟨q, hqQ, hψq⟩ := hq_img
      let z_val : ℝ := y ⟨m, by omega⟩ + ℓ q
      let p : SpaceB (m + 1) := Fin.cons z_val q
      have hy_m : y ⟨m, by omega⟩ ∈ Set.Icc (0 : ℝ) 1 := hy.2 ⟨m, by omega⟩ (by omega)
      have hpP : p ∈ P := by
        rw [hmem]
        have htp : Fin.tail p = q := by funext i; simp [p, Fin.tail]
        rw [htp]
        have := hconst q
        exact ⟨hqQ, by simp [p, z_val]; linarith [hy_m.1], by simp [p, z_val]; linarith [hy_m.2]⟩
      refine ⟨p, hpP, ?_⟩
      funext k
      change Φ_perm (Ψ₁ p) k = y k
      rw [hΦ_eval, hΨ₁_eval]
      have htp : Fin.tail p = q := by funext i; simp [p, Fin.tail]
      rw [htp, hψq]
      by_cases hlt : k.val < m
      · simp only [σ, Equiv.coe_fn_mk, dif_pos hlt]
        exact tp_cons_succ_b (p 0 - ℓ q) q_img ⟨k.val, hlt⟩
      · have hkm_val : k.val = m := by have := k.isLt; omega
        have hkm : k = ⟨m, by omega⟩ := Fin.ext hkm_val
        simp only [σ, Equiv.coe_fn_mk, dif_neg hlt]
        change z_val - ℓ q = y k
        rw [hkm]
        simp [z_val]

set_option maxHeartbeats 1200000 in
private lemma tp_parallelotope_case_b {m : ℕ} (hm : 2 ≤ m)
    {P : Set (SpaceB (m + 1))} {Q : Set (SpaceB m)} {ℓ u : SpaceB m →ᵃ[ℝ] ℝ}
    (hnp : ¬ IsParallelotope P)
    (hQ_lat : IsLatticePolytope (integerLattice m) Q)
    (hmem : ∀ p : SpaceB (m + 1), p ∈ P ↔ Fin.tail p ∈ Q ∧ ℓ (Fin.tail p) ≤ p 0 ∧ p 0 ≤ u (Fin.tail p))
    (hvtx : ∀ q ∈ Q.extremePoints ℝ, (∃ k : ℤ, ℓ q = k) ∧ (∃ k : ℤ, u q = k))
    (hge1 : ∀ q ∈ Q, (1 : ℝ) ≤ u q - ℓ q)
    (hvolP : volume.real P = ∫ q in Q, (u q - ℓ q) ∂volume)
    (hpQ : IsParallelotope Q) :
    ∃ a b : ℕ, 1 ≤ a ∧ a < b ∧
      2 * volume.real P = ((a : ℝ) + b) * volume.real Q ∧
      (volume.real Q = 1 → a = 1 → b = 2 →
        IsLatticeAffineEquiv (integerLattice (m + 1)) P
          (trapezoidPrism (by omega : 2 ≤ m + 1))) := by
  obtain ⟨ψ, hψQ⟩ := hpQ
  let h : SpaceB m →ᵃ[ℝ] ℝ := u - ℓ
  let h' : SpaceB m →ᵃ[ℝ] ℝ := h.comp ψ.toAffineMap
  have hcorner_int : ∀ w : SpaceB m, (∀ i, w i = 0 ∨ w i = 1) →
      ∃ k : ℤ, h' w = k := by
    intro w hw
    have hwE : ψ w ∈ Q.extremePoints ℝ := by
      rw [← hψQ]; exact corner_extreme_b ψ hw
    obtain ⟨⟨kℓ, hkℓ⟩, ⟨ku, hku⟩⟩ := hvtx (ψ w) hwE
    exact ⟨ku - kℓ, by change u (ψ w) - ℓ (ψ w) = _; rw [hku, hkℓ]; push_cast; rfl⟩
  let c : Fin m → ℝ := fun i => h'.linear (Pi.single i (1 : ℝ))
  have hc_int : ∀ i : Fin m, ∃ k : ℤ, c i = k := by
    intro i
    obtain ⟨k0, hk0⟩ := hcorner_int 0 (fun _ => Or.inl rfl)
    obtain ⟨ki, hki⟩ := hcorner_int (Pi.single i (1 : ℝ)) (fun j => by
      by_cases hji : j = i
      · right; simp [hji]
      · left; simp [Pi.single_apply, hji])
    refine ⟨ki - k0, ?_⟩
    have hd := affine_difference_b h' (Pi.single i (1 : ℝ)) 0
    rw [sub_zero] at hd
    change h'.linear (Pi.single i (1 : ℝ)) = _
    rw [hd, hki, hk0]; push_cast; rfl
  choose kc hkc using hc_int
  have hh'_eval : ∀ x : SpaceB m, h' x = h' 0 + ∑ i : Fin m, x i * c i := by
    intro x
    have hx : x = ∑ i : Fin m, x i • Pi.single i (1 : ℝ) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [aff_eval_real_b h' x]
    conv_lhs => rw [hx]
    rw [map_sum]
    have hsum : ∑ i : Fin m, h'.linear (x i • Pi.single i (1 : ℝ)) = ∑ i : Fin m, x i * c i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul]
    rw [hsum, add_comm]
  let w_min : SpaceB m := fun i => if c i < 0 then 1 else 0
  let w_max : SpaceB m := fun i => if c i < 0 then 0 else 1
  have hwmin_c : ∀ i, w_min i = 0 ∨ w_min i = 1 := fun i => by
    dsimp [w_min]; split_ifs <;> simp
  have hwmax_c : ∀ i, w_max i = 0 ∨ w_max i = 1 := fun i => by
    dsimp [w_max]; split_ifs <;> simp
  obtain ⟨az, haz⟩ := hcorner_int w_min hwmin_c
  obtain ⟨bz, hbz⟩ := hcorner_int w_max hwmax_c
  have hwmin_Q : ψ w_min ∈ Q := by
    rw [← hψQ]; exact (corner_extreme_b ψ hwmin_c).1
  have hwmax_Q : ψ w_max ∈ Q := by
    rw [← hψQ]; exact (corner_extreme_b ψ hwmax_c).1
  have haz_ge1 : (1 : ℤ) ≤ az := by
    have h1 := hge1 (ψ w_min) hwmin_Q
    change (1 : ℝ) ≤ h' w_min at h1
    rw [haz] at h1
    exact_mod_cast h1
  have hdiff_sum : (bz : ℝ) - (az : ℝ) = ∑ i : Fin m, |c i| := by
    rw [← haz, ← hbz, hh'_eval w_max, hh'_eval w_min]
    have : (h' 0 + ∑ i, w_max i * c i) - (h' 0 + ∑ i, w_min i * c i) =
        ∑ i, (w_max i - w_min i) * c i := by
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [w_max, w_min]
    split_ifs with hci
    · rw [abs_of_neg hci]; ring
    · rw [abs_of_nonneg (not_lt.mp hci)]; ring
  have hbz_ge : az ≤ bz := by
    have h0 : (0 : ℝ) ≤ (bz : ℝ) - (az : ℝ) := by
      rw [hdiff_sum]; exact Finset.sum_nonneg fun i _ => abs_nonneg _
    exact_mod_cast (sub_nonneg.mp h0)
  have hlt_ab : az < bz := by
    by_contra hle
    have hab_eq : az = bz := le_antisymm hbz_ge (not_lt.mp hle)
    have hsum0 : ∑ i : Fin m, |c i| = 0 := by rw [← hdiff_sum, hab_eq, sub_self]
    have hc0 : ∀ i : Fin m, c i = 0 := fun i =>
      abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg _)).mp hsum0 i (Finset.mem_univ i))
    have hh_const : ∀ q : SpaceB m, u q - ℓ q = (az : ℝ) := by
      intro q
      have h1 : h q = h' (ψ.symm q) := by simp [h']
      have h2 : h' (ψ.symm q) = h' w_min := by
        rw [hh'_eval (ψ.symm q), hh'_eval w_min]
        simp [hc0]
      rw [← haz, ← h2]
      exact h1
    have haz_pos : (0 : ℝ) < (az : ℝ) := by
      have : (1 : ℝ) ≤ (az : ℝ) := by exact_mod_cast haz_ge1
      linarith
    apply hnp
    let L_par : SpaceB (m + 1) ≃ₗ[ℝ] SpaceB (m + 1) :=
      { toFun := fun p => Fin.cons ((az : ℝ) * p 0 + ℓ.linear (ψ.linear (Fin.tail p))) (ψ.linear (Fin.tail p))
        invFun := fun p => Fin.cons ((az : ℝ)⁻¹ * (p 0 - ℓ.linear (Fin.tail p))) (ψ.linear.symm (Fin.tail p))
        map_add' := fun x y => by
          funext i; refine Fin.cases ?_ ?_ i
          · have ht : Fin.tail (x + y) = Fin.tail x + Fin.tail y := rfl
            simp only [Fin.cons_zero, Pi.add_apply, ht, map_add]; ring
          · intro j; change ψ.linear (Fin.tail x + Fin.tail y) j = _; simp [map_add]
        map_smul' := fun r x => by
          funext i; refine Fin.cases ?_ ?_ i
          · have ht : Fin.tail (r • x) = r • Fin.tail x := rfl
            simp only [Fin.cons_zero, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ht, map_smul]; ring
          · intro j; change ψ.linear (r • Fin.tail x) j = _; simp [map_smul]
        left_inv := fun p => by
          funext i; refine Fin.cases ?_ ?_ i
          · simp [Fin.tail_cons, inv_mul_cancel_left₀ haz_pos.ne']
          · intro j; simp [Fin.tail_cons, Fin.tail]
        right_inv := fun p => by
          funext i; refine Fin.cases ?_ ?_ i
          · simp [Fin.tail_cons, mul_inv_cancel_left₀ haz_pos.ne']
          · intro j; simp [Fin.tail_cons, Fin.tail] }
    let e_par : SpaceB (m + 1) ≃ᵃ[ℝ] SpaceB (m + 1) :=
      L_par.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ (Fin.cons (ℓ (ψ 0)) (ψ 0)))
    refine ⟨e_par, ?_⟩
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      have htx : Fin.tail x ∈ unitCube m := fun j => hx j.succ
      have hx0 : x 0 ∈ Set.Icc (0 : ℝ) 1 := hx 0
      have htail_e : Fin.tail (e_par x) = ψ (Fin.tail x) := by
        funext j
        change ψ.linear (Fin.tail x) j + ψ 0 j = ψ (Fin.tail x) j
        exact (congrFun (affine_eval_b ψ (Fin.tail x)) j).symm
      have h0_e : e_par x 0 = (az : ℝ) * x 0 + ℓ (ψ (Fin.tail x)) := by
        change ((az : ℝ) * x 0 + ℓ.linear (ψ.linear (Fin.tail x))) + ℓ (ψ 0) = _
        have hd := affine_difference_b ℓ (ψ (Fin.tail x)) (ψ 0)
        have hsub : ψ (Fin.tail x) - ψ 0 = ψ.linear (Fin.tail x) := by
          rw [affine_eval_b ψ]; abel
        rw [hsub] at hd
        linarith
      rw [hmem, htail_e, h0_e]
      have hψxQ : ψ (Fin.tail x) ∈ Q := hψQ ▸ ⟨Fin.tail x, htx, rfl⟩
      have hu_eq : u (ψ (Fin.tail x)) = ℓ (ψ (Fin.tail x)) + (az : ℝ) := by
        linarith [hh_const (ψ (Fin.tail x))]
      refine ⟨hψxQ, by nlinarith [hx0.1], by rw [hu_eq]; nlinarith [hx0.2]⟩
    · intro hp
      obtain ⟨hqQ, hlo, hhi⟩ := (hmem p).mp hp
      rw [← hψQ] at hqQ
      obtain ⟨y, hy, hψy⟩ := hqQ
      let z0 : ℝ := (az : ℝ)⁻¹ * (p 0 - ℓ (Fin.tail p))
      let x : SpaceB (m + 1) := Fin.cons z0 y
      have hx : x ∈ unitCube (m + 1) := by
        intro i
        refine Fin.cases ?_ ?_ i
        · have hu_eq : u (Fin.tail p) - ℓ (Fin.tail p) = (az : ℝ) := hh_const (Fin.tail p)
          refine ⟨mul_nonneg (inv_nonneg.mpr haz_pos.le) (by linarith), ?_⟩
          change (az : ℝ)⁻¹ * (p 0 - ℓ (Fin.tail p)) ≤ 1
          rw [inv_mul_le_iff₀ haz_pos]
          linarith
        · intro j; exact hy j
      refine ⟨x, hx, ?_⟩
      funext i
      refine Fin.cases ?_ ?_ i
      · change ((az : ℝ) * z0 + ℓ.linear (ψ.linear y)) + ℓ (ψ 0) = p 0
        have hd := affine_difference_b ℓ (ψ y) (ψ 0)
        have hsub : ψ y - ψ 0 = ψ.linear y := by rw [affine_eval_b ψ]; abel
        rw [hsub, hψy] at hd
        have hmul : (az : ℝ) * z0 = p 0 - ℓ (Fin.tail p) := mul_inv_cancel_left₀ haz_pos.ne' _
        linarith
      · intro j
        change ψ.linear y j + ψ 0 j = p j.succ
        have := congrFun (affine_eval_b ψ y) j
        rw [hψy] at this
        exact this.symm
  let a : ℕ := az.toNat
  let b : ℕ := bz.toNat
  have ha_cast : (a : ℝ) = (az : ℝ) := by
    have : (a : ℤ) = az := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  have hb_cast : (b : ℝ) = (bz : ℝ) := by
    have : (b : ℤ) = bz := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  have ha1 : 1 ≤ a := by omega
  have hab : a < b := by omega
  let center_c : SpaceB m := fun _ => (1 : ℝ) / 2
  let qc : SpaceB m := ψ center_c
  have hQ_symm : ∀ q : SpaceB m, (2 : ℝ) • qc - q ∈ Q ↔ q ∈ Q := by
    intro q
    rw [← hψQ]
    constructor
    · rintro ⟨x, hx, hx_eq⟩
      refine ⟨(1 : SpaceB m) - x, fun i =>
        ⟨show (0 : ℝ) ≤ 1 - x i by linarith [(hx i).2],
         show 1 - x i ≤ 1 by linarith [(hx i).1]⟩, ?_⟩
      have hmid : (1 : SpaceB m) - x = (2 : ℝ) • center_c - x := by
        funext i; simp [center_c]
      rw [hmid]
      have h1 := affine_eval_b ψ ((2 : ℝ) • center_c - x)
      have h2 := affine_eval_b ψ center_c
      have h3 := affine_eval_b ψ x
      have haff : ψ ((2 : ℝ) • center_c - x) = (2 : ℝ) • ψ center_c - ψ x := by
        rw [h1, h2, h3, map_sub, map_smul]; module
      rw [haff, hx_eq]; abel
    · rintro ⟨x, hx, rfl⟩
      refine ⟨(1 : SpaceB m) - x, fun i =>
        ⟨show (0 : ℝ) ≤ 1 - x i by linarith [(hx i).2],
         show 1 - x i ≤ 1 by linarith [(hx i).1]⟩, ?_⟩
      have hmid : (1 : SpaceB m) - x = (2 : ℝ) • center_c - x := by
        funext i; simp [center_c]
      rw [hmid]
      have h1 := affine_eval_b ψ ((2 : ℝ) • center_c - x)
      have h2 := affine_eval_b ψ center_c
      have h3 := affine_eval_b ψ x
      have haff : ψ ((2 : ℝ) • center_c - x) = (2 : ℝ) • ψ center_c - ψ x := by
        rw [h1, h2, h3, map_sub, map_smul]; module
      exact haff
  have hh_symm : ∀ q : SpaceB m, h q + h ((2 : ℝ) • qc - q) = (a : ℝ) + b := by
    intro q
    have hsum1 : h q + h ((2 : ℝ) • qc - q) = 2 * h qc := by
      rw [aff_eval_real_b h q, aff_eval_real_b h ((2 : ℝ) • qc - q), aff_eval_real_b h qc,
        map_sub, map_smul, smul_eq_mul]; ring
    have hsum2 : h' w_min + h' w_max = 2 * h' center_c := by
      rw [hh'_eval w_min, hh'_eval w_max, hh'_eval center_c]
      have hpair : ∑ i : Fin m, w_min i * c i + ∑ i : Fin m, w_max i * c i =
          2 * ∑ i : Fin m, center_c i * c i := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [w_min, w_max, center_c]
        split_ifs <;> ring
      linarith
    rw [hsum1, ha_cast, hb_cast, ← haz, ← hbz]
    exact hsum2.symm
  have hvol_rel : 2 * volume.real P = ((a : ℝ) + b) * volume.real Q := by
    have hQ_comp : IsCompact Q := polytope_compact_b hQ_lat.1.1
    have hQ_meas : MeasurableSet Q := hQ_comp.isClosed.measurableSet
    have hh_cont : Continuous h := by
      have : ⇑h = fun q => h.linear q + h 0 := funext (aff_eval_real_b h)
      rw [this]; exact h.linear.continuous_of_finiteDimensional.add continuous_const
    have hint : IntegrableOn h Q volume := hh_cont.continuousOn.integrableOn_compact hQ_comp
    have hrefl_int : ∫ q in Q, h ((2 : ℝ) • qc - q) ∂volume = ∫ q in Q, h q ∂volume := by
      rw [← integral_indicator hQ_meas, ← integral_indicator hQ_meas]
      have hfun : Q.indicator (fun q => h ((2 : ℝ) • qc - q)) =
          fun q => Q.indicator h ((2 : ℝ) • qc - q) := by
        funext q
        by_cases hq : q ∈ Q
        · rw [Set.indicator_of_mem hq, Set.indicator_of_mem ((hQ_symm q).mpr hq)]
        · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem (fun h' => hq ((hQ_symm q).mp h'))]
      rw [hfun]
      let R_homeo : SpaceB m ≃ₜ SpaceB m :=
        { toFun := fun q => (2 : ℝ) • qc - q
          invFun := fun q => (2 : ℝ) • qc - q
          left_inv := fun q => by change (2 : ℝ) • qc - ((2 : ℝ) • qc - q) = q; abel
          right_inv := fun q => by change (2 : ℝ) • qc - ((2 : ℝ) • qc - q) = q; abel
          continuous_toFun := continuous_const.sub continuous_id
          continuous_invFun := continuous_const.sub continuous_id }
      let R_me : SpaceB m ≃ᵐ SpaceB m := R_homeo.toMeasurableEquiv
      have hmp_refl : MeasurePreserving R_me volume volume := by
        refine ⟨R_me.measurable, ?_⟩
        ext S hS
        rw [Measure.map_apply R_me.measurable hS]
        have hpre : R_me ⁻¹' S =
            (-LinearMap.id : SpaceB m →ₗ[ℝ] SpaceB m) '' ((fun y => (2 : ℝ) • qc + y) ⁻¹' S) := by
          ext q
          change (2 : ℝ) • qc - q ∈ S ↔ _
          simp only [Set.mem_preimage, Set.mem_image, LinearMap.neg_apply, LinearMap.id_apply]
          constructor
          · intro hq; exact ⟨-q, by simpa [sub_eq_add_neg] using hq, neg_neg q⟩
          · rintro ⟨y, hy, rfl⟩; simpa [sub_eq_add_neg] using hy
        rw [hpre, involution_volume_b (-LinearMap.id) (fun x => neg_neg x), translate_volume_b]
      exact hmp_refl.integral_comp R_me.measurableEmbedding (Q.indicator h)
    have hadd : (∫ q in Q, h q ∂volume) + (∫ q in Q, h ((2 : ℝ) • qc - q) ∂volume) =
        ∫ q in Q, (h q + h ((2 : ℝ) • qc - q)) ∂volume := by
      refine (integral_add hint ?_).symm
      have hcont_r : Continuous (fun q => h ((2 : ℝ) • qc - q)) :=
        hh_cont.comp (continuous_const.sub continuous_id)
      exact hcont_r.continuousOn.integrableOn_compact hQ_comp
    rw [hrefl_int] at hadd
    have hconst_int : ∫ q in Q, (h q + h ((2 : ℝ) • qc - q)) ∂volume =
        ((a : ℝ) + b) * volume.real Q := by
      have hcongr : ∀ q ∈ Q, h q + h ((2 : ℝ) • qc - q) = (a : ℝ) + b := fun q _ => hh_symm q
      rw [setIntegral_congr_fun hQ_meas hcongr, integral_const]
      simp [Measure.real, mul_comm]
    rw [hvolP]
    change 2 * ∫ q in Q, h q ∂volume = _
    linarith
  refine ⟨a, b, ha1, hab, hvol_rel, ?_⟩
  intro hQ1 ha_eq1 hb_eq2
  -- Show ψ.linear preserves integerLattice m via det = ±1 and adjugate!
  have hψ_cols : ∀ j : Fin m, ψ.linear (Pi.single j (1 : ℝ)) ∈ integerLattice m := by
    intro j
    have h0E : ψ 0 ∈ Q.extremePoints ℝ := hψQ ▸ corner_extreme_b ψ (fun _ => Or.inl rfl)
    have hjE : ψ (Pi.single j (1 : ℝ)) ∈ Q.extremePoints ℝ := hψQ ▸ corner_extreme_b ψ (fun i => by
      by_cases hij : i = j
      · right; simp [hij]
      · left; simp [Pi.single_apply, hij])
    obtain ⟨v₀, _, hv₀⟩ := hQ_lat.2.2
    have hsub : ψ (Pi.single j (1 : ℝ)) - ψ 0 ∈ integerLattice m := by
      have := (integerLattice m).sub_mem (hv₀ _ hjE) (hv₀ _ h0E)
      simpa only [sub_sub_sub_cancel_right] using this
    have heq_lin : ψ (Pi.single j (1 : ℝ)) - ψ 0 = ψ.linear (Pi.single j (1 : ℝ)) := by
      rw [affine_eval_b ψ (Pi.single j (1 : ℝ))]; abel
    rwa [heq_lin] at hsub
  have hdet1 : |LinearMap.det ψ.linear.toLinearMap| = 1 := by
    have hvolQ : volume.real Q = |LinearMap.det ψ.linear.toLinearMap| := by
      rw [← hψQ, affine_volume_b, unit_cube_volume_b, mul_one]
    linarith
  have hψ_lat : ψ.linear '' (integerLattice m : Set (SpaceB m)) = (integerLattice m : Set (SpaceB m)) := by
    choose A hA using fun i j => hψ_cols j i
    let AM : Matrix (Fin m) (Fin m) ℤ := Matrix.of A
    have hdetA : (AM.det : ℝ) = LinearMap.det ψ.linear.toLinearMap := by
      rw [← det_columns_b ψ.linear]
      change (Int.castRingHom ℝ) AM.det = _
      rw [RingHom.map_det]
      congr 1; ext i j
      change (A i j : ℝ) = ψ.linear (Pi.basisFun ℝ (Fin m) j) i
      rw [Pi.basisFun_apply]
      exact (hA i j).symm
    have hdetA_unit : AM.det = 1 ∨ AM.det = -1 := by
      have habs : |(AM.det : ℝ)| = 1 := by rw [hdetA, hdet1]
      have habs' : |AM.det| = 1 := by exact_mod_cast habs
      exact abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp habs'
    let BM : Matrix (Fin m) (Fin m) ℤ := AM.det • AM.adjugate
    have hAB : AM * BM = 1 := by
      simp only [BM, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul]
      rcases hdetA_unit with h1 | h1 <;> simp [h1]
    have hψ_mul : ∀ x : SpaceB m, ψ.linear x = fun i => ∑ j, (AM i j : ℝ) * x j := by
      intro x
      have hx : x = ∑ j, x j • Pi.single j (1 : ℝ) := by
        funext r; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx]
      rw [map_sum]
      funext i
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
      exact congrArg (· * x j) (hA i j)
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩ i
      choose kx hkx using fun j => hx j
      refine ⟨∑ j, AM i j * kx j, ?_⟩
      rw [hψ_mul x]
      push_cast
      refine Finset.sum_congr rfl fun j _ => by rw [hkx j]
    · intro hy
      choose ky hky using fun j => hy j
      let x : SpaceB m := fun i => ((∑ j, BM i j * ky j : ℤ) : ℝ)
      refine ⟨x, fun i => ⟨∑ j, BM i j * ky j, rfl⟩, ?_⟩
      funext i
      have hmul_x := congrFun (hψ_mul x) i
      rw [hmul_x]
      have hcalc : ∑ j, (AM i j : ℝ) * x j =
          ((∑ k, (∑ j, AM i j * BM j k) * ky k : ℤ) : ℝ) := by
        simp only [x]
        push_cast
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hcalc, hky i]
      congr 1
      have hrow : ∀ k, ∑ j, AM i j * BM j k = if i = k then 1 else 0 := by
        intro k
        have := congrFun (congrFun hAB i) k
        simpa [Matrix.mul_apply, Matrix.one_apply] using this
      simp [hrow]
  -- Now |c_i| sum to b - a = 1, so unique index i₀ with |c i₀| = 1!
  have hsum_nat : ∑ i : Fin m, (kc i).natAbs = 1 := by
    have hsum_r : (∑ i : Fin m, ((kc i).natAbs : ℝ)) = 1 := by
      have h1 : (bz : ℝ) - (az : ℝ) = 1 := by
        rw [← ha_cast, ← hb_cast, ha_eq1, hb_eq2]; norm_num
      rw [← h1, hdiff_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hkc i, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast hsum_r
  have hex_i0 : ∃ i₀ : Fin m, (kc i₀).natAbs = 1 ∧ ∀ j : Fin m, j ≠ i₀ → kc j = 0 := by
    have hpos_ex : ∃ i₀ : Fin m, 0 < (kc i₀).natAbs := by
      by_contra! hall
      have : ∑ i : Fin m, (kc i).natAbs = 0 :=
        Finset.sum_eq_zero fun i _ => Nat.le_zero.mp (hall i)
      omega
    obtain ⟨i₀, hi₀_pos⟩ := hpos_ex
    have hsplit := Finset.add_sum_erase Finset.univ (fun i => (kc i).natAbs) (Finset.mem_univ i₀)
    rw [hsum_nat] at hsplit
    have hi₀_eq : (kc i₀).natAbs = 1 := by omega
    have hrest : ∑ i ∈ Finset.univ.erase i₀, (kc i).natAbs = 0 := by omega
    refine ⟨i₀, hi₀_eq, fun j hj => ?_⟩
    have hj0 := (Finset.sum_eq_zero_iff.mp hrest) j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    exact Int.natAbs_eq_zero.mp hj0
  obtain ⟨i₀, hi₀_abs, hi₀_other⟩ := hex_i0
  have hi₀_pm : kc i₀ = 1 ∨ kc i₀ = -1 := Int.natAbs_eq_iff.mp hi₀_abs
  -- Optionally flip coordinate i₀ in unitCube m so that c i₀ = -1!
  let flip : SpaceB m ≃ᵃ[ℝ] SpaceB m :=
    if kc i₀ = 1 then
      { toFun := fun x i => if i = i₀ then 1 - x i else x i
        invFun := fun x i => if i = i₀ then 1 - x i else x i
        linear :=
          { toFun := fun x i => if i = i₀ then -x i else x i
            invFun := fun x i => if i = i₀ then -x i else x i
            map_add' := fun x y => by
              funext i; by_cases h : i = i₀ <;> simp [h] <;> ring
            map_smul' := fun r x => by
              funext i; by_cases h : i = i₀ <;> simp [h]
            left_inv := fun x => by
              funext i; by_cases h : i = i₀ <;> simp [h]
            right_inv := fun x => by
              funext i; by_cases h : i = i₀ <;> simp [h] }
        map_vadd' := fun v x => by
          funext i; by_cases h : i = i₀ <;> simp [h, vadd_eq_add] <;> ring
        left_inv := fun x => by
          funext i; by_cases h : i = i₀ <;> simp [h]
        right_inv := fun x => by
          funext i; by_cases h : i = i₀ <;> simp [h] }
    else AffineEquiv.refl ℝ (SpaceB m)
  have hflip_cube : flip '' unitCube m = unitCube m := by
    ext x
    by_cases h1 : kc i₀ = 1
    · simp only [flip, if_pos h1]
      constructor
      · rintro ⟨y, hy, rfl⟩ i
        change (if i = i₀ then 1 - y i else y i) ∈ Set.Icc (0 : ℝ) 1
        by_cases hi : i = i₀
        · rw [if_pos hi]; exact ⟨by linarith [(hy i).2], by linarith [(hy i).1]⟩
        · rw [if_neg hi]; exact hy i
      · intro hx
        refine ⟨fun i => if i = i₀ then 1 - x i else x i, fun i => ?_, ?_⟩
        · dsimp only
          by_cases hi : i = i₀
          · rw [if_pos hi]; exact ⟨by linarith [(hx i).2], by linarith [(hx i).1]⟩
          · rw [if_neg hi]; exact hx i
        · funext i
          change (if i = i₀ then 1 - (if i = i₀ then 1 - x i else x i) else (if i = i₀ then 1 - x i else x i)) = x i
          by_cases hi : i = i₀ <;> simp [hi]
    · simp [flip, if_neg h1]
  have hflip_lat : flip.linear '' (integerLattice m : Set (SpaceB m)) = (integerLattice m : Set (SpaceB m)) := by
    by_cases h1 : kc i₀ = 1
    · ext y
      constructor
      · rintro ⟨x, hx, rfl⟩ i
        obtain ⟨ki, hki⟩ := hx i
        dsimp only [flip]
        rw [if_pos h1]
        change ∃ k : ℤ, (if i = i₀ then -x i else x i) = k
        by_cases hi : i = i₀
        · rw [if_pos hi]; exact ⟨-ki, by simp [hki]⟩
        · rw [if_neg hi]; exact ⟨ki, hki⟩
      · intro hy
        refine ⟨fun i => if i = i₀ then -y i else y i, fun i => ?_, ?_⟩
        · obtain ⟨ki, hki⟩ := hy i
          dsimp only
          by_cases hi : i = i₀
          · rw [if_pos hi]; exact ⟨-ki, by simp [hki]⟩
          · rw [if_neg hi]; exact ⟨ki, hki⟩
        · funext i
          dsimp only [flip]
          rw [if_pos h1]
          change (if i = i₀ then -(if i = i₀ then -y i else y i) else (if i = i₀ then -y i else y i)) = y i
          by_cases hi : i = i₀ <;> simp [hi]
    · dsimp only [flip]
      rw [if_neg h1]
      change (fun x => x) '' _ = _
      simp
  let ψ' : SpaceB m ≃ᵃ[ℝ] SpaceB m := flip.trans ψ
  have hψ'_Q : ψ' '' unitCube m = Q := by
    rw [AffineEquiv.coe_trans, Set.image_comp, hflip_cube, hψQ]
  have hψ'_lat : ψ'.linear '' (integerLattice m : Set (SpaceB m)) = (integerLattice m : Set (SpaceB m)) := by
    rw [tp_trans_linear_image_b, hflip_lat, hψ_lat]
  have hh_psi' : ∀ x : SpaceB m, u (ψ' x) - ℓ (ψ' x) = 2 - x i₀ := by
    intro x
    change h' (flip x) = 2 - x i₀
    rw [hh'_eval (flip x)]
    have hsum_single : ∑ i : Fin m, (flip x) i * c i = (flip x) i₀ * c i₀ := by
      rw [Finset.sum_eq_single i₀]
      · intro j _ hji; rw [hkc j, hi₀_other j hji, Int.cast_zero, mul_zero]
      · simp
    rw [hsum_single]
    rcases hi₀_pm with h1 | h1
    · have hc_val : c i₀ = 1 := by rw [hkc i₀, h1]; simp
      have hmin_val : h' 0 = 1 := by
        have : w_min = 0 := by
          funext i; dsimp [w_min]; rw [if_neg]; push_neg
          by_cases hi : i = i₀
          · subst hi; linarith
          · rw [hkc i, hi₀_other i hi, Int.cast_zero]
        rw [← this, haz, ← ha_cast, ha_eq1]; norm_num
      have hfx : flip x i₀ = 1 - x i₀ := by simp [flip, h1]
      rw [hc_val, hmin_val, hfx]; ring
    · have hc_val : c i₀ = -1 := by rw [hkc i₀, h1]; simp
      have hmax_val : h' 0 = 2 := by
        have hwmax_eval := hh'_eval w_max
        have hsum_wmax : ∑ i : Fin m, w_max i * c i = 0 := by
          rw [Finset.sum_eq_single i₀]
          · simp [w_max, hc_val]
          · intro j _ hji; rw [hkc j, hi₀_other j hji, Int.cast_zero, mul_zero]
          · simp
        rw [hsum_wmax, add_zero] at hwmax_eval
        rw [← hwmax_eval, hbz, ← hb_cast, hb_eq2]; norm_num
      have hne1 : kc i₀ ≠ 1 := by omega
      have hfx : flip x i₀ = x i₀ := by simp [flip, hne1]
      rw [hc_val, hmax_val, hfx]; ring
  -- Now ℓ' := ℓ.comp ψ'.toAffineMap is integral on integerLattice m!
  let ℓ' : SpaceB m →ᵃ[ℝ] ℝ := ℓ.comp ψ'.toAffineMap
  have hℓ'_corner : ∀ w : SpaceB m, (∀ i, w i = 0 ∨ w i = 1) → ∃ k : ℤ, ℓ' w = k := by
    intro w hw
    have hwE : ψ' w ∈ Q.extremePoints ℝ := hψ'_Q ▸ corner_extreme_b ψ' hw
    exact (hvtx (ψ' w) hwE).1
  have hℓ'_basis : ∀ i : Fin m, ∃ k : ℤ, ℓ'.linear (Pi.single i (1 : ℝ)) = k := by
    intro i
    obtain ⟨k0, hk0⟩ := hℓ'_corner 0 (fun _ => Or.inl rfl)
    obtain ⟨ki, hki⟩ := hℓ'_corner (Pi.single i (1 : ℝ)) (fun j => by
      by_cases hji : j = i
      · right; simp [hji]
      · left; simp [Pi.single_apply, hji])
    refine ⟨ki - k0, ?_⟩
    have hd := affine_difference_b ℓ' (Pi.single i (1 : ℝ)) 0
    rw [sub_zero] at hd
    change ℓ'.linear (Pi.single i (1 : ℝ)) = _
    rw [hd, hki, hk0]; push_cast; rfl
  have hψ'_symm_lat : ψ'.symm.linear '' (integerLattice m : Set (SpaceB m)) =
      (integerLattice m : Set (SpaceB m)) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : x ∈ (integerLattice m : Set (SpaceB m)) := hx
      rw [← hψ'_lat] at hx'
      obtain ⟨z, hz, rfl⟩ := hx'
      simpa using hz
    · intro hy
      refine ⟨ψ'.linear y, ?_, by simp⟩
      change ψ'.linear y ∈ (integerLattice m : Set (SpaceB m))
      rw [← hψ'_lat]; exact ⟨y, hy, rfl⟩
  have hℓ_int : ∀ x ∈ integerLattice m, ∃ k : ℤ, ℓ.linear x = k := by
    intro x hx
    have hx' : ψ'.symm.linear x ∈ integerLattice m := by
      change ψ'.symm.linear x ∈ (integerLattice m : Set (SpaceB m))
      rw [← hψ'_symm_lat]; exact ⟨x, hx, rfl⟩
    choose cx hcx using fun i => hx' i
    choose d hd using hℓ'_basis
    refine ⟨∑ i, cx i * d i, ?_⟩
    have hlin : ℓ.linear x = ℓ'.linear (ψ'.symm.linear x) := by
      change ℓ.linear x = ℓ.linear (ψ'.linear (ψ'.symm.linear x))
      simp
    rw [hlin]
    have hexp : ψ'.symm.linear x = ∑ i, (cx i : ℝ) • Pi.single i (1 : ℝ) := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simpa using hcx j
      · intro i _ hij; simp [Pi.single_apply, hij.symm]
      · simp
    rw [hexp, map_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, hd i]
  obtain ⟨Ψ₁, hΨ₁_eval, hΨ₁_lat⟩ := tp_shear_equiv_b ψ'.symm hψ'_symm_lat ℓ hℓ_int
  let j1 : Fin (m + 1) := ⟨1, by omega⟩
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap j1 i₀.succ
  have hσ0 : σ 0 = 0 := by
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h; have := congrArg Fin.val h; simp [j1] at this
    · exact (Fin.succ_ne_zero i₀).symm
  have hσ1 : σ j1 = i₀.succ := Equiv.swap_apply_left j1 i₀.succ
  obtain ⟨Φ_perm, hΦ_eval, hΦ_lat⟩ := tp_perm_equiv_b σ
  refine ⟨Ψ₁.trans Φ_perm, ?_, ?_⟩
  · rw [tp_trans_linear_image_b, hΨ₁_lat, hΦ_lat]
  · ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨hqQ, hlo, hhi⟩ := (hmem p).mp hp
      have hxp : ψ'.symm (Fin.tail p) ∈ unitCube m := by
        rw [← hψ'_Q] at hqQ
        obtain ⟨x, hx, hψx⟩ := hqQ
        have : ψ'.symm (Fin.tail p) = x := by rw [← hψx]; simp
        rwa [this]
      have hh_val : u (Fin.tail p) - ℓ (Fin.tail p) = 2 - ψ'.symm (Fin.tail p) i₀ := by
        simpa using hh_psi' (ψ'.symm (Fin.tail p))
      have hy0 : (Ψ₁.trans Φ_perm) p ⟨0, by omega⟩ = p 0 - ℓ (Fin.tail p) := by
        change Φ_perm (Ψ₁ p) ⟨0, by omega⟩ = _
        rw [hΦ_eval, hΨ₁_eval]
        change (Fin.cons (p 0 - ℓ (Fin.tail p)) (ψ'.symm (Fin.tail p)) : SpaceB (m + 1)) (σ 0) = _
        rw [hσ0]; rfl
      have hy1 : (Ψ₁.trans Φ_perm) p j1 = ψ'.symm (Fin.tail p) i₀ := by
        change Φ_perm (Ψ₁ p) j1 = _
        rw [hΦ_eval, hΨ₁_eval, hσ1]
        exact tp_cons_succ_b (p 0 - ℓ (Fin.tail p)) (ψ'.symm (Fin.tail p)) i₀
      refine ⟨?_, ?_⟩
      · change ![(Ψ₁.trans Φ_perm) p ⟨0, _⟩, (Ψ₁.trans Φ_perm) p j1] ∈ trapezoid2D
        rw [trapezoid_coordinates_b, hy0, hy1]
        exact ⟨by linarith, (hxp i₀).1, (hxp i₀).2, by linarith⟩
      · intro k hk
        change Φ_perm (Ψ₁ p) k ∈ Set.Icc (0 : ℝ) 1
        rw [hΦ_eval, hΨ₁_eval]
        have hσk_ne0 : σ k ≠ 0 := by
          intro h
          have hk0 : k = 0 := σ.injective (h.trans hσ0.symm)
          subst hk0; simp at hk
        obtain ⟨r, hr⟩ := Fin.exists_succ_eq.mpr hσk_ne0
        rw [← hr]
        simpa using hxp r
    · intro hy
      have hy' : 0 ≤ y ⟨0, by omega⟩ ∧ 0 ≤ y j1 ∧ y j1 ≤ 1 ∧ y ⟨0, by omega⟩ + y j1 ≤ 2 :=
        (trapezoid_coordinates_b _ _).mp hy.1
      let y' : SpaceB (m + 1) := fun k => y (σ.symm k)
      have hy'0 : y' 0 = y ⟨0, by omega⟩ := by
        have hsym0 : σ.symm 0 = 0 := σ.symm_apply_eq.mpr hσ0.symm
        change y (σ.symm 0) = _
        rw [hsym0]; rfl
      let x : SpaceB m := Fin.tail y'
      have hx_cube : x ∈ unitCube m := by
        intro r
        change y (σ.symm r.succ) ∈ Set.Icc (0 : ℝ) 1
        have hne0 : σ.symm r.succ ≠ 0 := by
          intro h
          have : r.succ = σ 0 := (σ.symm_apply_eq.mp h)
          rw [hσ0] at this
          exact Fin.succ_ne_zero r this
        by_cases h1 : σ.symm r.succ = j1
        · rw [h1]; exact ⟨hy'.2.1, hy'.2.2.1⟩
        · have hge2 : 2 ≤ (σ.symm r.succ).val := by
            have hv0 : (σ.symm r.succ).val ≠ 0 := fun h => hne0 (Fin.ext h)
            have hv1 : (σ.symm r.succ).val ≠ 1 := fun h => h1 (Fin.ext h)
            omega
          exact hy.2 _ hge2
      have hxi₀ : x i₀ = y j1 := by
        change y (σ.symm i₀.succ) = y j1
        have hsym1 : σ.symm i₀.succ = j1 := σ.symm_apply_eq.mpr hσ1.symm
        rw [hsym1]
      let q : SpaceB m := ψ' x
      have hqQ : q ∈ Q := hψ'_Q ▸ ⟨x, hx_cube, rfl⟩
      let p : SpaceB (m + 1) := Fin.cons (y' 0 + ℓ q) q
      have hpP : p ∈ P := by
        rw [hmem]
        have htp : Fin.tail p = q := by funext r; simp [p, Fin.tail]
        rw [htp]
        have hh_q : u q - ℓ q = 2 - x i₀ := hh_psi' x
        refine ⟨hqQ, ?_, ?_⟩
        · simp only [p, Fin.cons_zero]; linarith [hy'.1, hy'0]
        · simp only [p, Fin.cons_zero]; linarith [hy'.2.2.2, hy'0, hxi₀, hh_q]
      refine ⟨p, hpP, ?_⟩
      funext k
      change Φ_perm (Ψ₁ p) k = y k
      rw [hΦ_eval, hΨ₁_eval]
      have htp : Fin.tail p = q := by funext r; simp [p, Fin.tail]
      rw [htp]
      have hψq : ψ'.symm q = x := by simp [q]
      rw [hψq]
      have hp0 : p 0 - ℓ q = y' 0 := by simp [p]
      rw [hp0]
      have hcons : Fin.cons (y' 0) x = y' := by
        funext r; refine Fin.cases ?_ ?_ r <;> simp [x, Fin.tail]
      rw [hcons]
      simp [y']

private lemma transverse_projection_b {n : ℕ} (hn : 3 ≤ n)
    {Λ : AddSubgroup (SpaceB n)} {P : Set (SpaceB n)}
    (hP : IsLatticePolytope Λ P) (hnt : HasNoTriangularTwoFace P)
    (hnp : ¬ IsParallelotope P) (ht : TwoTransverseB P) :
    ∃ (Γ : AddSubgroup (SpaceB (n - 1))) (Q : Set (SpaceB (n - 1))),
      IsLatticePolytope Γ Q ∧ HasNoTriangularTwoFace Q ∧
      normalizedLatticeVolume Γ Q ≤ normalizedLatticeVolume Λ P ∧
      (normalizedLatticeVolume Γ Q = normalizedLatticeVolume Λ P →
        ∀ hm : 2 ≤ n - 1,
          IsLatticeAffineEquiv Γ Q (trapezoidPrism hm) →
          IsLatticeAffineEquiv Λ P (trapezoidPrism (by omega : 2 ≤ n))) ∧
      (IsParallelotope Q →
        ∃ a b : ℕ, 1 ≤ a ∧ a < b ∧
          2 * normalizedLatticeVolume Λ P =
            ((a : ℝ) + b) * normalizedLatticeVolume Γ Q ∧
          (normalizedLatticeVolume Γ Q = 1 → a = 1 → b = 2 →
            IsLatticeAffineEquiv Λ P (trapezoidPrism (by omega : 2 ≤ n)))) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 2 ≤ m := by omega
  obtain ⟨L, hL⟩ := lattice_coordinates_b hP.2.1
  obtain ⟨x₀, hx₀, y₀, hy₀, hxy, S, hScard, hS⟩ := ht
  obtain ⟨v₀, _, hv₀⟩ := hP.2.2
  have hv_lat : x₀ - y₀ ∈ Λ := by
    have := Λ.sub_mem (hv₀ x₀ hx₀) (hv₀ y₀ hy₀)
    simpa only [sub_sub_sub_cancel_right] using this
  have hLv_lat : L (x₀ - y₀) ∈ integerLattice (m + 1) := by
    change L (x₀ - y₀) ∈ (integerLattice (m + 1) : Set (SpaceB (m + 1)))
    rw [← hL]; exact ⟨x₀ - y₀, hv_lat, rfl⟩
  have hLv_ne : L (x₀ - y₀) ≠ 0 := fun h =>
    sub_ne_zero.mpr hxy (L.injective (by simpa using h))
  obtain ⟨g, M, hg_pos, hM_lat, hM_dir⟩ := tp_primitive_basis_b hLv_lat hLv_ne
  let ML : SpaceB (m + 1) ≃ₗ[ℝ] SpaceB (m + 1) := L.trans M
  have hML_lat : ML '' (Λ : Set (SpaceB (m + 1))) = (integerLattice (m + 1) : Set (SpaceB (m + 1))) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change M (L x) ∈ (integerLattice (m + 1) : Set (SpaceB (m + 1)))
      rw [← hM_lat]
      exact ⟨L x, hL ▸ ⟨x, hx, rfl⟩, rfl⟩
    · intro hy
      rw [← hM_lat] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      rw [← hL] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      exact ⟨x, hx, rfl⟩
  let Φ : SpaceB (m + 1) ≃ᵃ[ℝ] SpaceB (m + 1) :=
    (AffineEquiv.vaddConst ℝ (-x₀)).trans ML.toAffineEquiv
  have hΦ_lat : Φ.linear '' (Λ : Set (SpaceB (m + 1))) =
      (integerLattice (m + 1) : Set (SpaceB (m + 1))) := by
    dsimp only [Φ]
    rw [tp_trans_linear_image_b]
    have hid : (AffineEquiv.vaddConst ℝ (-x₀)).linear '' (Λ : Set (SpaceB (m + 1))) =
        (Λ : Set (SpaceB (m + 1))) := by
      change (fun x => x) '' _ = _
      simp
    rw [hid]
    exact hML_lat
  obtain ⟨hP', hnt', hnp', hvolP', hEquivP'⟩ := tp_affine_image_props_b Φ hΦ_lat hP hnt hnp
  let P' : Set (SpaceB (m + 1)) := Φ '' P
  have h0_ext : (0 : SpaceB (m + 1)) ∈ P'.extremePoints ℝ := by
    rw [tp_affine_extreme_image_b]
    refine ⟨x₀, hx₀, ?_⟩
    change ML (x₀ + -x₀) = 0
    simp
  let S' : Finset (Set (SpaceB (m + 1))) := S.image (Φ '' ·)
  have hS'_card : S'.card ≤ 2 := Finset.card_image_le.trans hScard
  have hS' : ∀ B, IsFacet P' B → B ∉ S' →
      Pi.single (0 : Fin (m + 1)) (1 : ℝ) ∈ vectorSpan ℝ B := by
    intro B hB hB_not
    let B₀ := Φ.symm '' B
    have hB_eq : B = Φ '' B₀ := by
      ext y
      exact ⟨fun hy => ⟨Φ.symm y, ⟨y, hy, rfl⟩, Φ.apply_symm_apply y⟩,
        by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz⟩
    have hB₀ : IsFacet P B₀ := (tp_affine_facet_image_b Φ).mp (hB_eq ▸ hB)
    have hB₀_not : B₀ ∉ S := fun h => hB_not (Finset.mem_image.mpr ⟨B₀, h, hB_eq.symm⟩)
    have hdir := hS B₀ hB₀ hB₀_not
    have hmap : Φ.linear (x₀ - y₀) ∈ vectorSpan ℝ B := by
      rw [hB_eq]
      change Φ.linear (x₀ - y₀) ∈ vectorSpan ℝ (Φ.toAffineMap '' B₀)
      rw [vectorSpan_aff_image_b]
      exact Submodule.mem_map_of_mem hdir
    have hdir' : Φ.linear (x₀ - y₀) = (g : ℝ) • Pi.single (0 : Fin (m + 1)) (1 : ℝ) := hM_dir
    rw [hdir'] at hmap
    have hg_ne : (g : ℝ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
    have := (vectorSpan ℝ B).smul_mem (g : ℝ)⁻¹ hmap
    rwa [smul_smul, inv_mul_cancel₀ hg_ne, one_smul] at this
  obtain ⟨ℓ, u, hmem, hQ_lat, hQ_nt, hvtx, hpos⟩ := tp_sandwich_b hP' hnt' h0_ext hS'_card hS'
  let Q : Set (SpaceB m) := Fin.tail '' P'
  have hlu : ∀ q ∈ Q, ℓ q ≤ u q := by
    rintro q ⟨p, hp, rfl⟩
    have := (hmem p).mp hp
    linarith
  have hge1 := tp_height_ge_one_b hnt' hQ_lat.1 hmem hlu hvtx hpos
  obtain ⟨hvol_fub, hvol_le, hvol_eq⟩ := tp_volume_fubini_b hP'.1.1 hQ_lat.1 hmem hge1
  have hvolQ_norm : normalizedLatticeVolume (integerLattice m) Q = volume.real Q :=
    congrFun (tp_integer_covolume_b m) Q
  refine ⟨integerLattice m, Q, hQ_lat, hQ_nt, ?_, ?_, ?_⟩
  · rw [hvolQ_norm, hvolP']; exact hvol_le
  · intro heq hm' htrap
    rw [hvolQ_norm, hvolP'] at heq
    exact hEquivP' _ (tp_trapezoid_rigidity_b hm hmem hvtx (hvol_eq heq) htrap)
  · intro hpQ
    obtain ⟨a, b, ha, hab, hrel, hshape⟩ :=
      tp_parallelotope_case_b hm hnp' hQ_lat hmem hvtx hge1 hvol_fub hpQ
    refine ⟨a, b, ha, hab, ?_, ?_⟩
    · rw [hvolQ_norm, hvolP']; exact hrel
    · intro hQ1 ha1 hb2
      rw [hvolQ_norm] at hQ1
      exact hEquivP' _ (hshape hQ1 ha1 hb2)

private lemma transverse_classification_b {n : ℕ} (hn : 3 ≤ n)
    (ih : SmallB (n - 1))
    {Λ : AddSubgroup (SpaceB n)} {P : Set (SpaceB n)}
    (hP : IsLatticePolytope Λ P) (hnt : HasNoTriangularTwoFace P)
    (hnp : ¬ IsParallelotope P) (ht : TwoTransverseB P)
    (hv : normalizedLatticeVolume Λ P ≤ (3 : ℝ) / 2) :
    IsLatticeAffineEquiv Λ P (trapezoidPrism (by omega : 2 ≤ n)) := by
  obtain ⟨Γ, Q, hQ, hntQ, hle, heq, hpar⟩ :=
    transverse_projection_b hn hP hnt hnp ht
  by_cases hp : IsParallelotope Q
  · obtain ⟨a, b, ha, hab, hvol, hshape⟩ := hpar hp
    have hQ1 := theorem_1_1_a_proof (by omega : 1 ≤ n - 1) hQ hntQ
    have hab3 : 3 ≤ a + b := by omega
    have hab3' : (3 : ℝ) ≤ (a : ℝ) + b := by exact_mod_cast hab3
    have hab0 : 0 ≤ (a : ℝ) + b := by positivity
    have hsum : (a : ℝ) + b ≤ 3 := by
      have hmul := mul_le_mul_of_nonneg_left hQ1 hab0
      linarith
    have hsum' : a + b ≤ 3 := by exact_mod_cast hsum
    have ha1 : a = 1 := by omega
    have hb2 : b = 2 := by omega
    have hQeq : normalizedLatticeVolume Γ Q = 1 := by
      rw [ha1, hb2] at hvol
      norm_num at hvol
      linarith
    exact hshape hQeq ha1 hb2
  · obtain ⟨hm, hmQ⟩ := ih Γ Q hQ hntQ hp (hle.trans hv)
    have hQeq := prism_reverse_b hm hmQ
    apply heq _ hm hmQ
    linarith

private lemma small_classification_b (n : ℕ) : 1 ≤ n → SmallB n := by
  induction n with
  | zero =>
    intro hn
    omega
  | succ m ih =>
    intro hn Λ P hP hnt hnp hv
    obtain ⟨R, hR, h4, hcs⟩ :=
      small_noncentral_face_b hn hP hnt hnp hv
    have hdim := affine_dim_bound_b R
    have hn2 : 2 ≤ m + 1 := by
      rw [hR.2] at hdim
      exact hdim
    by_cases hm : m = 1
    · subst m
      exact ⟨by decide, planar_classification_b hP hR h4 hcs hv⟩
    have hn3 : 3 ≤ m + 1 := by omega
    have ih' : SmallB (m + 1 - 1) := by
      simpa using ih (by omega)
    obtain ⟨A, hA⟩ := distinguished_exists_b (Λ := Λ) hR h4 hcs
    have ht := transverse_exists_b hn3 hP hnt hA ih' hv
    exact ⟨hn2, transverse_classification_b hn3 ih' hP hnt hnp ht hv⟩

/-- **Theorem 1.1(b):** Nonparallelotope bound `V(P) ≥ 3/2` and uniqueness of
`T × [0, 1]^{n-2}` at equality (`n ≥ 2`). -/
theorem theorem_1_1_b_proof {n : ℕ} (hn : 1 ≤ n)
    {Λ : AddSubgroup (Fin n → ℝ)} {P : Set (Fin n → ℝ)}
    (hP : IsLatticePolytope Λ P) (hnt : HasNoTriangularTwoFace P) :
    (¬ IsParallelotope P → (3 : ℝ) / 2 ≤ normalizedLatticeVolume Λ P) ∧
    (∀ hn2 : 2 ≤ n,
      normalizedLatticeVolume Λ P = (3 : ℝ) / 2 ↔
        IsLatticeAffineEquiv Λ P (trapezoidPrism hn2)) := by
  have hclass := small_classification_b n hn
  constructor
  · intro hnp
    by_contra! hlt
    obtain ⟨hn2, he⟩ := hclass Λ P hP hnt hnp hlt.le
    exact (ne_of_lt hlt) (prism_reverse_b hn2 he)
  · intro hn2
    constructor
    · intro he
      have hnp : ¬ IsParallelotope P := by
        intro hp
        exact parallelotope_ne_b hP hp he
      obtain ⟨_, heq⟩ := hclass Λ P hP hnt hnp he.le
      exact heq
    · exact prism_reverse_b hn2

end LatticeVolumesIllumination.Sec3
