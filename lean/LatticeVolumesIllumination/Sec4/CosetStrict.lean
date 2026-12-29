-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LatticeVolumesIllumination.Defs
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Section 4: Exact Borel Fundamental-Domain Coset-Superlevel Decomposition (Theorem 1.3 & Cor 4.1)

Proves Theorem 1.3(a), (b), (c), (d) and Corollary 4.1.
-/

open MeasureTheory Set Finset
open scoped Pointwise ENNReal Classical

@[expose] public section

namespace LatticeVolumesIllumination.Sec4

private abbrev V (d : ℕ) := Fin d → ℝ

private def offsets {d : ℕ} (K : Set (V d)) (Λ : AddSubgroup (V d)) : Set (V d) :=
  {a | a ∈ Λ ∧ ∃ x ∈ K, x + a ∈ K}

private def transversal {d : ℕ} (D : Set (V d)) (Λ : AddSubgroup (V d)) : Prop :=
  MeasurableSet D ∧
  (∀ z : V d, ∃ x ∈ D, z - x ∈ Λ) ∧
  ∀ x ∈ D, ∀ y ∈ D, x - y ∈ Λ → x = y

private def boundedTransversal {d : ℕ} (K D : Set (V d)) (Λ : AddSubgroup (V d)) : Prop :=
  transversal D Λ ∧ {a : V d | a ∈ Λ ∧ ∃ x ∈ D, x + a ∈ K}.Finite

private noncomputable def gap {d : ℕ} (Y Q : Finset (V d)) (c : ℝ)
    (F : Finset (V d)) : ℝ :=
  ((F + Y).card : ℝ) - ((F + Q).card : ℝ) - c * (F.card : ℝ)

private noncomputable def ratio {d : ℕ} (Y Q F : Finset (V d)) : ℝ :=
  (((F + Y).card : ℝ) - ((F + Q).card : ℝ)) / (F.card : ℝ)

private noncomputable def hitCount {d : ℕ} (O : Set (V d)) (F : Finset (V d)) : ℝ :=
  (((F : Set (V d)) ∩ O).ncard : ℝ)

private def fullAt {d : ℕ} (K : Set (V d)) (Λ : AddSubgroup (V d))
    (O : Set (V d)) (F : Finset (V d)) : Prop :=
  ∃ t ∈ O, (F : Set (V d)) = openSection (interior K) Λ t

private noncomputable def fullIndicator {d : ℕ} (K : Set (V d))
    (Λ : AddSubgroup (V d)) (O : Set (V d)) (F : Finset (V d)) : ℝ :=
  if fullAt K Λ O F then 1 else 0

private def average {d : ℕ} (σ : Measure (V d)) (D : Set (V d))
    (F : V d → ℝ → Finset (V d)) (f : Finset (V d) → ℝ) (a : ℝ) : Prop :=
  (∀ x ∈ D, IntegrableOn (fun l => f (F x l)) (Set.Ioo (0 : ℝ) 1)) ∧
  IntegrableOn (fun x => ∫ l in Set.Ioo (0 : ℝ) 1, f (F x l)) D σ ∧
  a = ∫ x in D, (∫ l in Set.Ioo (0 : ℝ) 1, f (F x l)) ∂σ

private lemma average_nonneg {d : ℕ} {σ : Measure (V d)} {D : Set (V d)}
    {F : V d → ℝ → Finset (V d)} {f : Finset (V d) → ℝ} {a : ℝ}
    (h : average σ D F f a)
    (hf : ∀ x ∈ D, ∀ l ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ f (F x l))
    (hD : MeasurableSet D) : 0 ≤ a := by
  rw [h.2.2]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem hD] with x hx
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
  exact hf x hx l hl

private lemma average_mono_mul {d : ℕ} {σ : Measure (V d)} {D : Set (V d)}
    {F : V d → ℝ → Finset (V d)} {f g : Finset (V d) → ℝ} {a b : ℝ}
    (hf : average σ D F f a) (hg : average σ D F g b)
    (k : ℝ) (hD : MeasurableSet D)
    (h : ∀ x ∈ D, ∀ l ∈ Set.Ioo (0 : ℝ) 1, k * f (F x l) ≤ g (F x l)) :
    k * a ≤ b := by
  rw [hf.2.2, hg.2.2, ← integral_const_mul]
  apply integral_mono_ae (hf.2.1.const_mul k) hg.2.1
  filter_upwards [ae_restrict_mem hD] with x hx
  rw [← integral_const_mul]
  apply integral_mono_ae ((hf.1 x hx).const_mul k) (hg.1 x hx)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
  exact h x hx l hl

private lemma average_zero {d : ℕ} {σ : Measure (V d)} {D : Set (V d)}
    {F : V d → ℝ → Finset (V d)} {f : Finset (V d) → ℝ} {a : ℝ}
    (hf : average σ D F f a)
    (h : ∀ᵐ x ∂σ.restrict D, ∀ᵐ l ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      f (F x l) = 0) : a = 0 := by
  rw [hf.2.2]
  calc
    _ = ∫ _x in D, (0 : ℝ) ∂σ := by
      apply integral_congr_ae
      filter_upwards [h] with x hx
      exact integral_eq_zero_of_ae hx
    _ = 0 := by simp

private lemma finite_offsets_of_coordinates {d : ℕ}
    {K : Set (V d)} (hK : IsCompact K)
    {Λ : AddSubgroup (V d)}
    (L : Fin d → V d →ₗ[ℝ] ℝ)
    (hinj : Function.Injective (fun x : V d => fun i => L i x))
    (hint : ∀ a ∈ Λ, ∀ i, ∃ n : ℤ, L i a = n) :
    (offsets K Λ).Finite := by
  have hb : ∀ i, ∃ M : ℕ, ∀ x ∈ K, |L i x| ≤ (M : ℝ) := by
    intro i
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
      ((L i).continuous_of_finiteDimensional.continuousOn)
    obtain ⟨M, hM⟩ := exists_nat_gt C
    refine ⟨M, fun x hx => ?_⟩
    rw [← Real.norm_eq_abs]
    exact (hC x hx).trans hM.le
  choose M hM using hb
  let code : V d → (Fin d → ℤ) := fun a i => ⌊L i a⌋
  have hcode : ∀ a ∈ Λ, ∀ i, (code a i : ℝ) = L i a := by
    intro a ha i
    obtain ⟨n, hn⟩ := hint a ha i
    simp [code, hn]
  have hi : Set.InjOn code (offsets K Λ) := by
    intro a ha b hb hab
    apply hinj
    funext i
    change L i a = L i b
    rw [← hcode a ha.1 i, ← hcode b hb.1 i, hab]
  have hs : code '' offsets K Λ ⊆
      Set.Icc (fun i => -2 * (M i : ℤ)) (fun i => 2 * (M i : ℤ)) := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨x, hx, hxa⟩ := ha.2
    have hbound : ∀ i, -2 * (M i : ℝ) ≤ (code a i : ℝ) ∧
        (code a i : ℝ) ≤ 2 * (M i : ℝ) := by
      intro i
      rw [hcode a ha.1 i]
      have h₁ := abs_le.mp (hM i x hx)
      have h₂ := abs_le.mp (hM i (x + a) hxa)
      rw [map_add] at h₂
      constructor <;> linarith
    constructor
    · intro i
      change -2 * (M i : ℤ) ≤ code a i
      exact_mod_cast (hbound i).1
    · intro i
      change code a i ≤ 2 * (M i : ℤ)
      exact_mod_cast (hbound i).2
  let decode : (∀ i : Fin d, Fin (4 * M i + 1)) → Fin d → ℤ :=
    fun f i => ((f i).val : ℤ) - 2 * (M i : ℤ)
  have hsub : code '' offsets K Λ ⊆ Set.range decode := by
    intro v hv
    have hb : ∀ i, -2 * (M i : ℤ) ≤ v i ∧ v i ≤ 2 * (M i : ℤ) :=
      fun i => ⟨(hs hv).1 i, (hs hv).2 i⟩
    let f : ∀ i : Fin d, Fin (4 * M i + 1) := fun i =>
      ⟨(v i + 2 * (M i : ℤ)).toNat, by
        have h := hb i
        omega⟩
    refine ⟨f, ?_⟩
    funext i
    dsimp [decode, f]
    have h := hb i
    omega
  exact Set.Finite.of_finite_image ((Set.finite_range decode).subset hsub) hi

private lemma basis_lattice_data {d r : ℕ} (hr : r ≤ d)
    {K : Set (V d)} (hK : IsCompact K) {Λ : AddSubgroup (V d)}
    (b : Module.Basis (Fin d) ℝ (V d))
    (hΛ : (Λ : Set (V d)) =
      (Submodule.span ℤ (Set.range (fun i : Fin r => b ⟨i.val, by omega⟩)) : Set (V d))) :
    (offsets K Λ).Finite ∧ boundedTransversal K (basisFundDomain (r := r) b) Λ := by
  let e : Fin r → Fin d := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hr⟩
  have he : Function.Injective e := by
    intro i j hij
    exact Fin.ext (congrArg (fun k : Fin d => k.val) hij)
  have hspan : (Λ : Set (V d)) =
      (Submodule.span ℤ (Set.range (fun i : Fin r => b (e i))) : Set (V d)) := hΛ
  have hcoord : ∀ a ∈ Λ, ∀ i : Fin d, ∃ n : ℤ,
      b.repr a i = (n : ℝ) ∧ (r ≤ i.val → n = 0) := by
    intro a ha
    have ha' : a ∈ Submodule.span ℤ (Set.range (fun i : Fin r => b (e i))) := by
      change a ∈ (Λ : Set (V d)) at ha
      rw [hspan] at ha
      exact ha
    clear ha
    induction ha' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      intro i
      by_cases hij : e j = i
      · subst i
        refine ⟨1, by simp, ?_⟩
        intro h
        exact False.elim ((not_le_of_gt j.isLt) h)
      · refine ⟨0, ?_, fun _ => rfl⟩
        simp [Module.Basis.repr_self, Finsupp.single_apply, hij, Ne.symm hij]
    | zero =>
      intro i
      exact ⟨0, by simp, fun _ => rfl⟩
    | add x y _ _ hx hy =>
      intro i
      obtain ⟨m, hm, hm'⟩ := hx i
      obtain ⟨n, hn, hn'⟩ := hy i
      refine ⟨m + n, by simp [hm, hn], ?_⟩
      intro h
      simp [hm' h, hn' h]
    | smul k x _ hx =>
      intro i
      obtain ⟨n, hn, hn'⟩ := hx i
      refine ⟨k * n, ?_, ?_⟩
      · change b.coord i (k • x) = ((k * n : ℤ) : ℝ)
        rw [map_zsmul, Module.Basis.coord_apply, hn, zsmul_eq_mul, Int.cast_mul]
      · intro h
        simp [hn' h]
  constructor
  · apply finite_offsets_of_coordinates hK (fun i => b.coord i)
    · intro x y h
      apply b.repr.injective
      ext i
      exact congrFun h i
    · intro a ha i
      obtain ⟨n, hn, _⟩ := hcoord a ha i
      exact ⟨n, hn⟩
  · refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · have heq : basisFundDomain (r := r) b =
          ⋂ i : Fin d, ⋂ _h : i.val < r, (b.coord i) ⁻¹' Set.Ico (0 : ℝ) 1 := by
        ext x
        simp [basisFundDomain, Module.Basis.coord_apply]
      rw [heq]
      apply MeasurableSet.iInter
      intro i
      apply MeasurableSet.iInter
      intro _
      exact measurableSet_Ico.preimage
        (b.coord i).continuous_of_finiteDimensional.measurable
    · intro z
      let n : Fin r → ℤ := fun j => ⌊b.repr z (e j)⌋
      let a : V d := ∑ j : Fin r, n j • b (e j)
      have ha : a ∈ Λ := by
        change a ∈ (Λ : Set (V d))
        rw [hspan]
        apply Submodule.sum_mem
        intro j _
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      have har : ∀ j : Fin r, b.repr a (e j) = (n j : ℝ) := by
        intro j
        change b.coord (e j) a = (n j : ℝ)
        dsimp only [a]
        rw [map_sum, Finset.sum_eq_single j]
        · rw [map_zsmul, Module.Basis.coord_apply]
          simp [zsmul_eq_mul]
        · intro k _ hkj
          have hne : e k ≠ e j := fun h => hkj (he h)
          rw [map_zsmul, Module.Basis.coord_apply]
          simp [Module.Basis.repr_self, Finsupp.single_apply, hne, Ne.symm hne]
        · simp
      refine ⟨z - a, ?_, by simpa using ha⟩
      intro i hi
      let j : Fin r := ⟨i.val, hi⟩
      have hij : e j = i := Fin.ext rfl
      rw [← hij, map_sub, Finsupp.sub_apply, har]
      exact ⟨Int.fract_nonneg (b.repr z (e j)), Int.fract_lt_one (b.repr z (e j))⟩
    · intro x hx y hy hxy
      apply b.repr.injective
      ext i
      obtain ⟨n, hn, hn'⟩ := hcoord (x - y) hxy i
      rw [map_sub, Finsupp.sub_apply] at hn
      by_cases hi : i.val < r
      · have h₁ := hx i hi
        have h₂ := hy i hi
        have hl : (-1 : ℝ) < (n : ℝ) := by
          linarith [h₁.1, h₂.2]
        have hu : (n : ℝ) < 1 := by
          linarith [h₁.2, h₂.1]
        have hl' : (-1 : ℤ) < n := by exact_mod_cast hl
        have hu' : n < (1 : ℤ) := by exact_mod_cast hu
        have hz : n = 0 := by omega
        rw [hz, Int.cast_zero] at hn
        exact sub_eq_zero.mp hn
      · rw [hn' (le_of_not_gt hi), Int.cast_zero] at hn
        exact sub_eq_zero.mp hn
    · -- {a ∈ Λ | ∃ x ∈ basisFundDomain b, x + a ∈ K} is finite
      have hbK : ∀ i : Fin d, ∃ M : ℕ, ∀ y ∈ K, |b.repr y i| ≤ (M : ℝ) := by
        intro i
        obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
          ((b.coord i).continuous_of_finiteDimensional.continuousOn)
        obtain ⟨M, hM⟩ := exists_nat_gt C
        refine ⟨M, fun y hy => ?_⟩
        change |b.coord i y| ≤ (M : ℝ)
        rw [← Real.norm_eq_abs]
        exact (hC y hy).trans hM.le
      choose M hM using hbK
      let S := {a : V d | a ∈ Λ ∧ ∃ x ∈ basisFundDomain (r := r) b, x + a ∈ K}
      let code : V d → (Fin d → ℤ) := fun a i => ⌊b.repr a i⌋
      have hcode : ∀ a ∈ Λ, ∀ i, (code a i : ℝ) = b.repr a i := by
        intro a ha i
        obtain ⟨n, hn, _⟩ := hcoord a ha i
        simp [code, hn]
      have hinj : Set.InjOn code S := by
        intro a ha b' hb' hab
        apply b.repr.injective
        ext i
        rw [← hcode a ha.1 i, ← hcode b' hb'.1 i, hab]
      let decode : (∀ i : Fin d, Fin (2 * M i + 3)) → Fin d → ℤ :=
        fun f i => ((f i).val : ℤ) - (M i : ℤ) - 1
      have hsub : code '' S ⊆ Set.range decode := by
        rintro _ ⟨a, ⟨haΛ, x, hxD, hxaK⟩, rfl⟩
        have hbd : ∀ i : Fin d, -((M i : ℤ) + 1) ≤ code a i ∧ code a i ≤ (M i : ℤ) + 1 := by
          intro i
          obtain ⟨n, hn, hn'⟩ := hcoord a haΛ i
          have hcn : code a i = n := by simp [code, hn]
          rw [hcn]
          by_cases hi : i.val < r
          · have h1 := hxD i hi
            have h2 := abs_le.mp (hM i (x + a) hxaK)
            rw [map_add, Finsupp.add_apply, hn] at h2
            have hlo : -((M i : ℝ) + 1) ≤ (n : ℝ) := by linarith [h1.1, h1.2, h2.1]
            have hhi : (n : ℝ) ≤ (M i : ℝ) + 1 := by linarith [h1.1, h1.2, h2.2]
            exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
          · rw [hn' (le_of_not_gt hi)]; omega
        refine ⟨fun i => ⟨(code a i + (M i : ℤ) + 1).toNat, by have := hbd i; omega⟩, ?_⟩
        funext i; dsimp [decode]; have := hbd i; omega
      exact Set.Finite.of_finite_image ((Set.finite_range decode).subset hsub) hinj

private noncomputable def cosetCut {d : ℕ} (S : Finset (V d))
    (w : V d → ℝ) (l : ℝ) : Finset (V d) :=
  S.filter (fun z => l < w z)

private noncomputable def coverValues {d : ℕ} (S T : Finset (V d))
    (w : V d → ℝ) (z : V d) : Finset ℝ :=
  insert 0 ((S.filter (fun x => z - x ∈ T)).image w)

private noncomputable def coverWeight {d : ℕ} (S T : Finset (V d))
    (w : V d → ℝ) (z : V d) : ℝ :=
  (coverValues S T w z).max' ⟨0, Finset.mem_insert_self _ _⟩

private lemma coverWeight_bounds {d : ℕ} (S T : Finset (V d))
    (w : V d → ℝ) (hw : ∀ x ∈ S, w x ∈ Set.Icc (0 : ℝ) 1)
    (z : V d) : coverWeight S T w z ∈ Set.Icc (0 : ℝ) 1 := by
  have hm : coverWeight S T w z ∈ coverValues S T w z :=
    Finset.max'_mem _ _
  rcases Finset.mem_insert.mp hm with h | h
  · rw [h]
    exact ⟨le_rfl, zero_le_one⟩
  · obtain ⟨x, hx, he⟩ := Finset.mem_image.mp h
    rw [← he]
    exact hw x (Finset.mem_filter.mp hx).1

private lemma cosetCut_add {d : ℕ} (S T : Finset (V d))
    (w : V d → ℝ) {l : ℝ} (hl : 0 ≤ l) :
    cosetCut S w l + T =
      (S + T).filter (fun z => l < coverWeight S T w z) := by
  ext z
  constructor
  · intro hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨hxS, hxw⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_add.mpr ⟨x, hxS, y, hy, rfl⟩, ?_⟩
    have hm : w x ∈ coverValues S T w (x + y) := by
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr
        ⟨x, Finset.mem_filter.mpr ⟨hxS, by simpa using hy⟩, rfl⟩
    exact hxw.trans_le (Finset.le_max' _ _ hm)
  · intro hz
    obtain ⟨_, hlt⟩ := Finset.mem_filter.mp hz
    have hm : coverWeight S T w z ∈ coverValues S T w z :=
      Finset.max'_mem _ _
    rcases Finset.mem_insert.mp hm with h | h
    · rw [h] at hlt
      exact False.elim ((not_lt_of_ge hl) hlt)
    · obtain ⟨x, hx, he⟩ := Finset.mem_image.mp h
      obtain ⟨hxS, hxT⟩ := Finset.mem_filter.mp hx
      rw [← he] at hlt
      exact Finset.mem_add.mpr
        ⟨x, Finset.mem_filter.mpr ⟨hxS, hlt⟩, z - x, hxT, by abel⟩

private lemma cosetCut_hit {d : ℕ} (S : Finset (V d))
    (w : V d → ℝ) (O : Set (V d)) (l : ℝ) :
    hitCount O (cosetCut S w l) =
      (((S.filter (fun z => z ∈ O)).filter (fun z => l < w z)).card : ℝ) := by
  have he : (cosetCut S w l : Set (V d)) ∩ O =
      (((S.filter (fun z => z ∈ O)).filter (fun z => l < w z)) : Set (V d)) := by
    ext z
    simp [cosetCut, and_assoc, and_left_comm, and_comm]
  rw [hitCount, he]
  generalize ((S.filter (fun z => z ∈ O)).filter (fun z => l < w z)) = G
  simp

private lemma integral_threshold {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IntegrableOn (fun l : ℝ => if l < t then (1 : ℝ) else 0) (Set.Ioo (0 : ℝ) 1) ∧
    (∫ l in Set.Ioo (0 : ℝ) 1, if l < t then (1 : ℝ) else 0) = t := by
  have he : (fun l : ℝ => if l < t then (1 : ℝ) else 0) =
      (Set.Iio t).indicator (fun _ => (1 : ℝ)) := by
    funext l
    simp [Set.indicator]
  have hi : Integrable (fun _ : ℝ => (1 : ℝ))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    apply integrableOn_const
    · simp [Real.volume_Ioo]
    · change ‖(1 : ℝ)‖ₑ ≠ ∞
      simp
  have hs : Set.Iio t ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 t := by
    ext l
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans_le ht.2⟩⟩
  rw [he]
  refine ⟨hi.indicator measurableSet_Iio, ?_⟩
  rw [integral_indicator measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio, hs, setIntegral_const]
  simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal ht.1]

private lemma integral_filtered_card {d : ℕ} (S : Finset (V d))
    (w : V d → ℝ) (hw : ∀ z ∈ S, w z ∈ Set.Icc (0 : ℝ) 1) :
    IntegrableOn (fun l => ((S.filter (fun z => l < w z)).card : ℝ))
      (Set.Ioo (0 : ℝ) 1) ∧
    (∫ l in Set.Ioo (0 : ℝ) 1, ((S.filter (fun z => l < w z)).card : ℝ)) =
      ∑ z ∈ S, w z := by
  induction S using Finset.induction_on with
  | empty => simp [IntegrableOn]
  | @insert x S hx ih =>
    obtain ⟨hi, he⟩ := ih (fun z hz => hw z (Finset.mem_insert_of_mem hz))
    obtain ⟨hi', he'⟩ := integral_threshold (hw x (Finset.mem_insert_self _ _))
    have hf : (fun l => (((insert x S).filter (fun z => l < w z)).card : ℝ)) =
        (fun l => (if l < w x then (1 : ℝ) else 0) +
          ((S.filter (fun z => l < w z)).card : ℝ)) := by
      funext l
      by_cases h : l < w x
      · simp [Finset.filter_insert, h, hx, add_comm]
      · simp [Finset.filter_insert, h]
    rw [hf, Finset.sum_insert hx]
    refine ⟨Integrable.add hi' hi, ?_⟩
    rw [integral_add hi' hi, he', he]

private def baseIntegral {d : ℕ} (σ : Measure (V d)) (D : Set (V d))
    (f : V d → ℝ) (a : ℝ) : Prop :=
  IntegrableOn f D σ ∧ a = ∫ x in D, f x ∂σ

private lemma average_filtered_card {d : ℕ}
    {σ : Measure (V d)} {D : Set (V d)} (hD : MeasurableSet D)
    {F : V d → ℝ → Finset (V d)} {f : Finset (V d) → ℝ} {a : ℝ}
    (S : V d → Finset (V d)) (w : V d → V d → ℝ)
    (hw : ∀ x ∈ D, ∀ z ∈ S x, w x z ∈ Set.Icc (0 : ℝ) 1)
    (he : ∀ x ∈ D, ∀ l ∈ Set.Ioo (0 : ℝ) 1,
      f (F x l) = (((S x).filter (fun z => l < w x z)).card : ℝ))
    (hm : baseIntegral σ D (fun x => ∑ z ∈ S x, w x z) a) :
    average σ D F f a := by
  have hall : ∀ x ∈ D,
      IntegrableOn (fun l => f (F x l)) (Set.Ioo (0 : ℝ) 1) ∧
      (∫ l in Set.Ioo (0 : ℝ) 1, f (F x l)) = ∑ z ∈ S x, w x z := by
    intro x hx
    obtain ⟨hi, hi'⟩ := integral_filtered_card (S x) (w x) (hw x hx)
    have heq : (fun l => f (F x l)) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
        (fun l => (((S x).filter (fun z => l < w x z)).card : ℝ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
      exact he x hx l hl
    exact ⟨Integrable.congr hi heq.symm, (integral_congr_ae heq).trans hi'⟩
  have heq : (fun x => ∫ l in Set.Ioo (0 : ℝ) 1, f (F x l)) =ᵐ[σ.restrict D]
      (fun x => ∑ z ∈ S x, w x z) := by
    filter_upwards [ae_restrict_mem hD] with x hx
    exact (hall x hx).2
  exact ⟨fun x hx => (hall x hx).1, Integrable.congr hm.1 heq.symm,
    hm.2.trans (integral_congr_ae heq.symm)⟩

private lemma average_sub {d : ℕ} {σ : Measure (V d)} {D : Set (V d)}
    {F : V d → ℝ → Finset (V d)} {f g : Finset (V d) → ℝ} {a b : ℝ}
    (hD : MeasurableSet D) (hf : average σ D F f a) (hg : average σ D F g b) :
    average σ D F (fun G => f G - g G) (a - b) := by
  have he : (fun x => ∫ l in Set.Ioo (0 : ℝ) 1, f (F x l) - g (F x l))
      =ᵐ[σ.restrict D] (fun x => (∫ l in Set.Ioo (0 : ℝ) 1, f (F x l)) -
        (∫ l in Set.Ioo (0 : ℝ) 1, g (F x l))) := by
    filter_upwards [ae_restrict_mem hD] with x hx
    exact integral_sub (hf.1 x hx) (hg.1 x hx)
  refine ⟨fun x hx => Integrable.sub (hf.1 x hx) (hg.1 x hx),
    Integrable.congr (Integrable.sub hf.2.1 hg.2.1) he.symm, ?_⟩
  rw [hf.2.2, hg.2.2, ← integral_sub hf.2.1 hg.2.1]
  exact integral_congr_ae he.symm

private lemma average_const_mul {d : ℕ} {σ : Measure (V d)} {D : Set (V d)}
    {F : V d → ℝ → Finset (V d)} {f : Finset (V d) → ℝ} {a : ℝ}
    (hf : average σ D F f a) (k : ℝ) :
    average σ D F (fun G => k * f G) (k * a) := by
  refine ⟨fun x hx => (hf.1 x hx).const_mul k, ?_⟩
  simp only [integral_const_mul]
  exact ⟨hf.2.1.const_mul k, congrArg (fun r => k * r) hf.2.2⟩

private noncomputable def densityPiece {d : ℕ} (σ : Measure (V d))
    (a : V d) (f : V d → ℝ) : Measure (V d) :=
  translateMeasure (σ.withDensity (fun x => ENNReal.ofReal (f x))) a

private lemma densityPiece_apply {d : ℕ} (σ : Measure (V d))
    (a : V d) (f : V d → ℝ) (B : Set (V d)) (hB : MeasurableSet B) :
    densityPiece σ a f B =
      ∫⁻ x in (fun x => x + a) ⁻¹' B, ENNReal.ofReal (f x) ∂σ := by
  have hm : Measurable (fun x : V d => x + a) :=
    (continuous_id.add continuous_const).measurable
  rw [densityPiece, translateMeasure, Measure.map_apply hm hB,
    withDensity_apply _ (hB.preimage hm)]

private lemma densityPiece_univ {d : ℕ} (σ : Measure (V d))
    (a : V d) (f : V d → ℝ) :
    densityPiece σ a f Set.univ = ∫⁻ x, ENNReal.ofReal (f x) ∂σ := by
  rw [densityPiece_apply _ _ _ _ MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_univ]

private lemma densityPiece_mono {d : ℕ} (σ : Measure (V d)) (a : V d)
    {f g : V d → ℝ} (h : ∀ x, f x ≤ g x) :
    densityPiece σ a f ≤ densityPiece σ a g := by
  apply Measure.le_iff.mpr
  intro B hB
  rw [densityPiece_apply _ _ _ _ hB, densityPiece_apply _ _ _ _ hB]
  exact lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (h x))

private lemma densityPiece_congr_on {d : ℕ} (σ : Measure (V d)) (a : V d)
    {f g : V d → ℝ} {B : Set (V d)} (hB : MeasurableSet B)
    (h : ∀ x, x + a ∈ B → f x = g x) :
    densityPiece σ a f B = densityPiece σ a g B := by
  have hm : Measurable (fun x : V d => x + a) :=
    (continuous_id.add continuous_const).measurable
  rw [densityPiece_apply _ _ _ _ hB, densityPiece_apply _ _ _ _ hB]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (hB.preimage hm)] with x hx
  rw [h x hx]

private lemma densityPiece_max_le {d : ℕ} (σ : Measure (V d)) (a : V d)
    {f g : V d → ℝ} (hf : Measurable f) (hg : Measurable g)
    {ν : Measure (V d)} (h₁ : densityPiece σ a f ≤ ν)
    (h₂ : densityPiece σ a g ≤ ν) :
    densityPiece σ a (fun x => max (f x) (g x)) ≤ ν := by
  let E := {z : V d | f (z - a) ≤ g (z - a)}
  have hm : Measurable (fun z : V d => z - a) :=
    (continuous_id.sub continuous_const).measurable
  have hE : MeasurableSet E := measurableSet_le (hf.comp hm) (hg.comp hm)
  apply Measure.le_iff.mpr
  intro B hB
  have h₃ : MeasurableSet (B ∩ E) := hB.inter hE
  have h₄ : MeasurableSet (B \ E) := hB.diff hE
  have hd : Disjoint (B ∩ E) (B \ E) :=
    Set.disjoint_left.mpr (fun _ hx hy => hy.2 hx.2)
  have he : B ∩ E ∪ B \ E = B := by
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
    tauto
  let k := fun x => max (f x) (g x)
  have hleft : densityPiece σ a k (B ∩ E) = densityPiece σ a g (B ∩ E) := by
    apply densityPiece_congr_on σ a h₃
    intro x hx
    have h : f (x + a - a) ≤ g (x + a - a) := hx.2
    rw [add_sub_cancel_right] at h
    exact max_eq_right h
  have hright : densityPiece σ a k (B \ E) = densityPiece σ a f (B \ E) := by
    apply densityPiece_congr_on σ a h₄
    intro x hx
    have h : ¬ f (x + a - a) ≤ g (x + a - a) := hx.2
    rw [add_sub_cancel_right] at h
    exact max_eq_left (le_of_not_ge h)
  change densityPiece σ a k B ≤ ν B
  calc
    _ = densityPiece σ a k (B ∩ E ∪ B \ E) := by rw [he]
    _ = densityPiece σ a g (B ∩ E) + densityPiece σ a f (B \ E) := by
      rw [measure_union hd h₄, hleft, hright]
    _ ≤ ν (B ∩ E) + ν (B \ E) := add_le_add (h₂ _) (h₁ _)
    _ = ν B := by rw [← measure_union hd h₄, he]

private noncomputable def peak {d : ℕ} (A : Finset (V d))
    (u : V d → V d → ℝ) (x : V d) : ℝ :=
  (insert 0 (A.image (fun a => u a x))).max' ⟨0, Finset.mem_insert_self _ _⟩

private lemma peak_mem {d : ℕ} (A : Finset (V d))
    (u : V d → V d → ℝ) (x : V d) :
    peak A u x = 0 ∨ ∃ a ∈ A, u a x = peak A u x := by
  have h : peak A u x ∈ insert 0 (A.image (fun a => u a x)) :=
    Finset.max'_mem _ _
  rcases Finset.mem_insert.mp h with h | h
  · exact Or.inl h
  · exact Or.inr (Finset.mem_image.mp h)

private lemma peak_nonneg {d : ℕ} (A : Finset (V d))
    (u : V d → V d → ℝ) (x : V d) :
    0 ≤ peak A u x :=
  Finset.le_max' _ _ (Finset.mem_insert_self _ _)

private lemma le_peak {d : ℕ} {A : Finset (V d)}
    (u : V d → V d → ℝ) (x : V d) {a : V d} (ha : a ∈ A) :
    u a x ≤ peak A u x := by
  unfold peak
  exact Finset.le_max' (insert 0 (A.image (fun a => u a x))) (u a x)
    (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, ha, rfl⟩))

private lemma peak_le {d : ℕ} {A : Finset (V d)}
    {u : V d → V d → ℝ} {x : V d} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ a ∈ A, u a x ≤ t) : peak A u x ≤ t := by
  rcases peak_mem A u x with hz | ⟨a, ha, he⟩
  · rw [hz]
    exact ht
  · rw [← he]
    exact h a ha

private lemma peak_insert {d : ℕ} (A : Finset (V d))
    (u : V d → V d → ℝ) (a x : V d) :
    peak (insert a A) u x = max (u a x) (peak A u x) := by
  apply le_antisymm
  · apply peak_le ((peak_nonneg A u x).trans (le_max_right _ _))
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact le_max_left _ _
    · exact (le_peak u x hb).trans (le_max_right _ _)
  · apply max_le
    · exact le_peak u x (Finset.mem_insert_self _ _)
    · apply peak_le (peak_nonneg _ _ _)
      intro b hb
      exact le_peak u x (Finset.mem_insert_of_mem hb)

private lemma peak_empty {d : ℕ} (u : V d → V d → ℝ) :
    peak ∅ u = fun _ => 0 := by
  funext x
  exact le_antisymm (peak_le le_rfl (by simp)) (peak_nonneg _ _ _)

private lemma measurable_peak {d : ℕ} (A : Finset (V d))
    (u : V d → V d → ℝ) (hu : ∀ a ∈ A, Measurable (u a)) :
    Measurable (peak A u) := by
  induction A using Finset.induction_on with
  | empty =>
    rw [peak_empty]
    exact measurable_const
  | @insert a A ha ih =>
    rw [show peak (insert a A) u = fun x => max (u a x) (peak A u x) from
      funext (peak_insert A u a)]
    exact (hu a (Finset.mem_insert_self _ _)).max
      (ih (fun b hb => hu b (Finset.mem_insert_of_mem hb)))

private lemma densityPiece_peak_le {d : ℕ} (σ : Measure (V d))
    (z : V d) (A : Finset (V d)) (u : V d → V d → ℝ)
    (hu : ∀ a ∈ A, Measurable (u a)) {ν : Measure (V d)}
    (h : ∀ a ∈ A, densityPiece σ z (u a) ≤ ν) :
    densityPiece σ z (peak A u) ≤ ν := by
  induction A using Finset.induction_on with
  | empty =>
    rw [peak_empty]
    apply Measure.le_iff.mpr
    intro B hB
    rw [densityPiece_apply _ _ _ _ hB]
    simp
  | @insert a A ha ih =>
    have hu' : ∀ b ∈ A, Measurable (u b) :=
      fun b hb => hu b (Finset.mem_insert_of_mem hb)
    rw [show peak (insert a A) u = fun x => max (u a x) (peak A u x) from
      funext (peak_insert A u a)]
    exact densityPiece_max_le σ z (hu a (Finset.mem_insert_self _ _))
      (measurable_peak A u hu') (h a (Finset.mem_insert_self _ _))
      (ih hu' (fun b hb => h b (Finset.mem_insert_of_mem hb)))

private lemma measure_finset_apply {d : ℕ} (A : Finset (V d))
    (ν : V d → Measure (V d)) (B : Set (V d)) :
    (∑ a ∈ A, ν a) B = ∑ a ∈ A, ν a B := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    rw [Finset.sum_insert ha, Measure.add_apply, ih, Finset.sum_insert ha]

private lemma bounded_density_integrable {d : ℕ}
    (σ : Measure (V d)) [IsProbabilityMeasure σ]
    {f : V d → ℝ} (hf : Measurable f)
    (hb : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) : Integrable f σ := by
  apply Integrable.mono' (integrable_const (1 : ℝ)) hf.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hb x).1]
    exact (hb x).2)

private lemma densityPiece_finite {d : ℕ}
    (σ : Measure (V d)) [IsProbabilityMeasure σ]
    (a : V d) {f : V d → ℝ} (hb : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    densityPiece σ a f Set.univ ≠ ∞ := by
  rw [densityPiece_univ]
  have h : (∫⁻ x, ENNReal.ofReal (f x) ∂σ) ≤ ∫⁻ _x, (1 : ℝ≥0∞) ∂σ := by
    apply lintegral_mono
    intro x
    simpa using ENNReal.ofReal_le_ofReal (hb x).2
  exact ne_of_lt (h.trans_lt (by simp))

private lemma densityPiece_integral {d : ℕ}
    (σ : Measure (V d)) (a : V d) {f : V d → ℝ}
    (hf : Measurable f) (hb : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    (densityPiece σ a f Set.univ).toReal = ∫ x, f x ∂σ := by
  rw [densityPiece_univ]
  exact (integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall (fun x => (hb x).1))
    hf.aestronglyMeasurable).symm

private lemma densityPiece_sum_integral {d : ℕ}
    (σ : Measure (V d)) [IsProbabilityMeasure σ]
    {D : Set (V d)} (hD : σ.restrict D = σ)
    (A : Finset (V d)) (u : V d → V d → ℝ)
    (hu : ∀ a ∈ A, Measurable (u a))
    (hb : ∀ a ∈ A, ∀ x, u a x ∈ Set.Icc (0 : ℝ) 1) :
    baseIntegral σ D (fun x => ∑ a ∈ A, u a x)
      ((∑ a ∈ A, densityPiece σ a (u a)) Set.univ).toReal := by
  have haux : ∀ R : Finset (V d), R ⊆ A →
      (∑ a ∈ R, densityPiece σ a (u a)) Set.univ ≠ ∞ ∧
      Integrable (fun x => ∑ a ∈ R, u a x) σ ∧
      ((∑ a ∈ R, densityPiece σ a (u a)) Set.univ).toReal =
        ∫ x, ∑ a ∈ R, u a x ∂σ := by
    intro R
    induction R using Finset.induction_on with
    | empty =>
      intro _
      simp
    | @insert a R ha ih =>
      intro hR
      have haA := hR (Finset.mem_insert_self a R)
      obtain ⟨hfin, hi, he⟩ :=
        ih (fun b hb => hR (Finset.mem_insert_of_mem hb))
      have hfa := densityPiece_finite σ a (hb a haA)
      have hia := bounded_density_integrable σ (hu a haA) (hb a haA)
      simp only [Finset.sum_insert ha, Measure.add_apply]
      refine ⟨ENNReal.add_ne_top.mpr ⟨hfa, hfin⟩, hia.add hi, ?_⟩
      rw [ENNReal.toReal_add hfa hfin, integral_add hia hi,
        densityPiece_integral σ a (hu a haA) (hb a haA), he]
  unfold baseIntegral IntegrableOn
  rw [hD]
  exact (haux A (Finset.Subset.refl _)).2

private lemma densityPiece_indicator {d : ℕ} (σ : Measure (V d))
    (a : V d) (f : V d → ℝ) {O : Set (V d)} (hO : MeasurableSet O) :
    densityPiece σ a (fun x => if x + a ∈ O then f x else 0) Set.univ =
      densityPiece σ a f O := by
  have hm : Measurable (fun x : V d => x + a) :=
    (continuous_id.add continuous_const).measurable
  rw [densityPiece_univ, densityPiece_apply _ _ _ _ hO]
  have he : (fun x => ENNReal.ofReal (if x + a ∈ O then f x else 0)) =
      ((fun x => x + a) ⁻¹' O).indicator (fun x => ENNReal.ofReal (f x)) := by
    funext x
    by_cases hx : x + a ∈ O <;> simp [Set.indicator, hx]
  rw [he, lintegral_indicator (hO.preimage hm)]

private lemma densityPiece_sum_mass {d : ℕ}
    (σ : Measure (V d)) [IsProbabilityMeasure σ]
    {D : Set (V d)} (hD : σ.restrict D = σ)
    (A : Finset (V d)) (u : V d → V d → ℝ)
    (hu : ∀ a ∈ A, Measurable (u a))
    (hb : ∀ a ∈ A, ∀ x, u a x ∈ Set.Icc (0 : ℝ) 1)
    {μ : Measure (V d)} (hμ : μ = ∑ a ∈ A, densityPiece σ a (u a))
    {O : Set (V d)} (hO : MeasurableSet O) :
    baseIntegral σ D
      (fun x => ∑ a ∈ A, if x + a ∈ O then u a x else 0) (μ.real O) := by
  let v : V d → V d → ℝ := fun a x => if x + a ∈ O then u a x else 0
  have hv : ∀ a ∈ A, Measurable (v a) := by
    intro a ha
    have hm : Measurable (fun x : V d => x + a) :=
      (continuous_id.add continuous_const).measurable
    exact (hu a ha).piecewise (hO.preimage hm) measurable_const
  have hvb : ∀ a ∈ A, ∀ x, v a x ∈ Set.Icc (0 : ℝ) 1 := by
    intro a ha x
    by_cases h : x + a ∈ O
    · simpa [v, h] using hb a ha x
    · simp [v, h]
  have he : (∑ a ∈ A, densityPiece σ a (v a)) Set.univ = μ O := by
    rw [hμ, measure_finset_apply, measure_finset_apply]
    apply Finset.sum_congr rfl
    intro a _
    exact densityPiece_indicator σ a (u a) hO
  have h := densityPiece_sum_integral σ hD A v hv hvb
  rw [he] at h
  exact h

private def cell {d : ℕ} (C : Set (V d)) (a : V d) : Set (V d) :=
  (fun z => z - a) ⁻¹' C

private lemma cell_measurable {d : ℕ} {C : Set (V d)}
    (hC : MeasurableSet C) (a : V d) : MeasurableSet (cell C a) :=
  hC.preimage (continuous_id.sub continuous_const).measurable

private lemma densityPiece_cell {d : ℕ} (σ : Measure (V d))
    {C : Set (V d)} (hC : MeasurableSet C) (hs : σ.restrict C = σ)
    (a : V d) (f : V d → ℝ) :
    densityPiece σ a f (cell C a) = densityPiece σ a f Set.univ := by
  have he : (fun x : V d => x + a) ⁻¹' cell C a = C := by
    ext x
    simp [cell]
  rw [densityPiece_apply _ _ _ _ (cell_measurable hC a), he, hs,
    densityPiece_univ]

private lemma disjoint_cell_mass_le {d : ℕ}
    (σ : Measure (V d)) {C : Set (V d)} (hC : MeasurableSet C)
    (hs : σ.restrict C = σ) (A : Finset (V d)) (u : V d → V d → ℝ)
    (hd : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Disjoint (cell C a) (cell C b))
    {ν : Measure (V d)} (hν : ∀ a ∈ A, densityPiece σ a (u a) ≤ ν) :
    (∑ a ∈ A, densityPiece σ a (u a)) Set.univ ≤ ν Set.univ := by
  rw [measure_finset_apply]
  have haux : ∀ R : Finset (V d), R ⊆ A →
      ∀ B : Set (V d), MeasurableSet B → (∀ a ∈ R, cell C a ⊆ B) →
      (∑ a ∈ R, densityPiece σ a (u a) Set.univ) ≤ ν B := by
    intro R
    induction R using Finset.induction_on with
    | empty =>
      intro _ B _ _
      simp
    | @insert a R ha ih =>
      intro hR B hB hsub
      have haA := hR (Finset.mem_insert_self a R)
      have hRA : R ⊆ A := fun b hb => hR (Finset.mem_insert_of_mem hb)
      have hm := cell_measurable hC a
      have hrest : ∀ b ∈ R, cell C b ⊆ B \ cell C a := by
        intro b hb z hz
        have hne : b ≠ a := by
          intro he
          subst b
          exact ha hb
        exact ⟨hsub b (Finset.mem_insert_of_mem hb) hz,
          fun hz' => Set.disjoint_left.mp (hd b (hRA hb) a haA hne) hz hz'⟩
      have hdis : Disjoint (cell C a) (B \ cell C a) :=
        Set.disjoint_left.mpr (fun _ hx hy => hy.2 hx)
      rw [Finset.sum_insert ha, ← densityPiece_cell σ hC hs a (u a)]
      calc
        _ ≤ ν (cell C a) + ν (B \ cell C a) :=
          add_le_add (hν a haA _) (ih hRA _ (hB.diff hm) hrest)
        _ = ν (cell C a ∪ B \ cell C a) :=
          (measure_union hdis (hB.diff hm)).symm
        _ ≤ ν B := measure_mono (Set.union_subset
          (hsub a (Finset.mem_insert_self _ _)) Set.sdiff_subset)
  exact haux A (Finset.Subset.refl _) Set.univ MeasurableSet.univ
    (fun _ _ => Set.subset_univ _)

private noncomputable def translatedPeak {d : ℕ} (A T : Finset (V d))
    (u : V d → V d → ℝ) (z : V d) : V d → ℝ :=
  peak (A.filter (fun a => z - a ∈ T)) u

private lemma densityPiece_translate {d : ℕ} (σ : Measure (V d))
    (a y : V d) (f : V d → ℝ) (B : Set (V d)) (hB : MeasurableSet B) :
    densityPiece σ a f ((fun x => x + y) ⁻¹' B) =
      densityPiece σ (a + y) f B := by
  have hm : Measurable (fun x : V d => x + y) :=
    (continuous_id.add continuous_const).measurable
  have he : (fun x : V d => x + a) ⁻¹' ((fun x => x + y) ⁻¹' B) =
      (fun x => x + (a + y)) ⁻¹' B := by
    ext x
    simp [add_assoc]
  rw [densityPiece_apply _ _ _ _ (hB.preimage hm),
    densityPiece_apply _ _ _ _ hB, he]

private lemma translatedPeak_majorizes {d : ℕ}
    (σ : Measure (V d)) (A T : Finset (V d)) (u : V d → V d → ℝ)
    {μ : Measure (V d)} (hμ : μ = ∑ a ∈ A, densityPiece σ a (u a))
    {y : V d} (hy : y ∈ T) :
    translateMeasure μ y ≤
      ∑ z ∈ A + T, densityPiece σ z (translatedPeak A T u z) := by
  apply Measure.le_iff.mpr
  intro B hB
  have hm : Measurable (fun x : V d => x + y) :=
    (continuous_id.add continuous_const).measurable
  rw [translateMeasure, Measure.map_apply hm hB, hμ,
    measure_finset_apply, measure_finset_apply]
  let G := A.image (fun a => a + y)
  have hG : G ⊆ A + T := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_add.mpr ⟨a, ha, y, hy, rfl⟩
  have hi : Set.InjOn (fun a : V d => a + y) (A : Set (V d)) :=
    fun _ _ _ _ h => add_right_cancel h
  calc
    _ ≤ ∑ z ∈ G, densityPiece σ z (translatedPeak A T u z) B := by
      rw [Finset.sum_image hi]
      apply Finset.sum_le_sum
      intro a ha
      rw [densityPiece_translate σ a y (u a) B hB]
      apply densityPiece_mono σ (a + y) _ B
      intro x
      exact le_peak u x (Finset.mem_filter.mpr ⟨ha, by simpa using hy⟩)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hG (fun _ _ _ => bot_le)

private lemma translatedPeak_le_majorant {d : ℕ}
    (σ : Measure (V d)) (A T : Finset (V d)) (u : V d → V d → ℝ)
    (hu : ∀ a ∈ A, Measurable (u a))
    {μ : Measure (V d)} (hμ : μ = ∑ a ∈ A, densityPiece σ a (u a))
    {ν : Measure (V d)} (hν : ∀ y ∈ (T : Set (V d)), translateMeasure μ y ≤ ν)
    (z : V d) :
    densityPiece σ z (translatedPeak A T u z) ≤ ν := by
  apply densityPiece_peak_le σ z _ u
    (fun a ha => hu a (Finset.mem_filter.mp ha).1)
  intro a ha
  obtain ⟨haA, hy⟩ := Finset.mem_filter.mp ha
  let y := z - a
  have he : a + y = z := by dsimp [y]; abel
  apply le_trans _ (hν y hy)
  apply Measure.le_iff.mpr
  intro B hB
  have hm : Measurable (fun x : V d => x + y) :=
    (continuous_id.add continuous_const).measurable
  rw [translateMeasure, Measure.map_apply hm hB, hμ, measure_finset_apply]
  have hle := Finset.single_le_sum
    (f := fun b => densityPiece σ b (u b) ((fun x => x + y) ⁻¹' B))
    (fun _ _ => bot_le) haA
  rw [densityPiece_translate σ a y (u a) B hB, he] at hle
  exact hle

private lemma translatedPeak_envelope {d : ℕ}
    (σ : Measure (V d)) [IsProbabilityMeasure σ]
    {D C : Set (V d)} (hD : σ.restrict D = σ)
    (hC : MeasurableSet C) (hs : σ.restrict C = σ)
    {Λ : AddSubgroup (V d)}
    (huniq : ∀ x ∈ C, ∀ y ∈ C, x - y ∈ Λ → x = y)
    (A T : Finset (V d)) (hA : ∀ a ∈ A, a ∈ Λ)
    (hT : ∃ y₀ : V d, ∀ y ∈ T, y - y₀ ∈ Λ)
    (u : V d → V d → ℝ) (hu : ∀ a ∈ A, Measurable (u a))
    (hb : ∀ a ∈ A, ∀ x, u a x ∈ Set.Icc (0 : ℝ) 1)
    {μ : Measure (V d)} (hμ : μ = ∑ a ∈ A, densityPiece σ a (u a)) :
    baseIntegral σ D (fun x => ∑ z ∈ A + T, translatedPeak A T u z x)
      (translateEnvelope μ (T : Set (V d))) := by
  let v := translatedPeak A T u
  let ν := ∑ z ∈ A + T, densityPiece σ z (v z)
  obtain ⟨y₀, hy₀⟩ := hT
  have hcos : ∀ z ∈ A + T, z - y₀ ∈ Λ := by
    intro z hz
    obtain ⟨a, ha, y, hy, rfl⟩ := Finset.mem_add.mp hz
    rw [add_sub_assoc]
    exact Λ.add_mem (hA a ha) (hy₀ y hy)
  have hd : ∀ a ∈ A + T, ∀ b ∈ A + T, a ≠ b →
      Disjoint (cell C a) (cell C b) := by
    intro a ha b hb' hne
    apply Set.disjoint_left.mpr
    intro z hza hzb
    have hdiff : b - a ∈ Λ := by
      simpa only [sub_sub_sub_cancel_right] using Λ.sub_mem (hcos b hb') (hcos a ha)
    have he := huniq (z - a) hza (z - b) hzb (by
      rw [show z - a - (z - b) = b - a by abel]
      exact hdiff)
    exact hne (by have h := congrArg (fun t => z - t) he; simpa using h)
  have he : translateEnvelope μ (T : Set (V d)) = (ν Set.univ).toReal := by
    unfold translateEnvelope
    apply congrArg ENNReal.toReal
    apply le_antisymm
    · apply sInf_le
      exact ⟨ν, fun _ hy => translatedPeak_majorizes σ A T u hμ hy, rfl⟩
    · apply le_sInf
      rintro r ⟨ρ, hρ, rfl⟩
      exact disjoint_cell_mass_le σ hC hs (A + T) v hd
        (fun z _ => translatedPeak_le_majorant σ A T u hu hμ hρ z)
  rw [he]
  apply densityPiece_sum_integral σ hD (A + T) v
  · intro z _
    exact measurable_peak _ u (fun a ha => hu a (Finset.mem_filter.mp ha).1)
  · intro z _ x
    refine ⟨peak_nonneg _ _ _, peak_le zero_le_one ?_⟩
    intro a ha
    exact (hb a (Finset.mem_filter.mp ha).1 x).2

private noncomputable def active {d : ℕ} (A : Finset (V d))
    (C U : Set (V d)) (x : V d) : Finset (V d) :=
  A.filter (fun a => x ∈ C ∧ x + a ∈ U)

private noncomputable def fiber {d : ℕ} (A : Finset (V d))
    (C U : Set (V d)) (x : V d) : Finset (V d) :=
  (active A C U x).image (fun a => x + a)

private lemma fiber_mem {d : ℕ} {A : Finset (V d)}
    {C U : Set (V d)} {x z : V d} :
    z ∈ fiber A C U x ↔ z - x ∈ active A C U x := by
  unfold fiber
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · intro h
    exact ⟨z - x, h, by abel⟩

private lemma fiber_subset {d : ℕ} {A : Finset (V d)}
    {C U : Set (V d)} {Λ : AddSubgroup (V d)}
    (hA : ∀ a ∈ A, a ∈ Λ) (x : V d) :
    (fiber A C U x : Set (V d)) ⊆ openSection U Λ x := by
  intro z hz
  obtain ⟨ha, _, hu⟩ := Finset.mem_filter.mp (fiber_mem.mp hz)
  exact ⟨by simpa [add_comm] using hu, hA _ ha⟩

private lemma fiber_coverWeight {d : ℕ} (A T : Finset (V d))
    (C U : Set (V d)) (u : V d → V d → ℝ)
    (hz : ∀ a ∈ A, ∀ x, a ∉ active A C U x → u a x = 0)
    (x z : V d) :
    coverWeight (fiber A C U x) T (fun t => u (t - x) x) (x + z) =
      translatedPeak A T u z x := by
  let S := fiber A C U x
  let w : V d → ℝ := fun t => u (t - x) x
  let R := A.filter (fun a => z - a ∈ T)
  have he : coverValues S T w (x + z) =
      insert 0 (R.image (fun a => u a x)) := by
    ext r
    simp only [coverValues, Finset.mem_insert, Finset.mem_image,
      Finset.mem_filter, R]
    constructor
    · rintro (hr | ⟨t, ⟨ht, htT⟩, htr⟩)
      · exact Or.inl hr
      · have ha := fiber_mem.mp ht
        refine Or.inr ⟨t - x, ⟨(Finset.mem_filter.mp ha).1, ?_⟩, htr⟩
        rw [show z - (t - x) = x + z - t by abel]
        exact htT
    · rintro (hr | ⟨a, ⟨ha, haT⟩, har⟩)
      · exact Or.inl hr
      · by_cases hact : a ∈ active A C U x
        · refine Or.inr ⟨x + a, ⟨Finset.mem_image.mpr ⟨a, hact, rfl⟩, ?_⟩, ?_⟩
          · simpa using haT
          · simpa [w] using har
        · exact Or.inl (har.symm.trans (hz a ha x hact))
  change coverWeight S T w (x + z) = peak R u x
  unfold coverWeight peak
  congr 1

private lemma fiber_cover_sum {d : ℕ} (A T : Finset (V d))
    (C U : Set (V d)) (u : V d → V d → ℝ)
    (hz : ∀ a ∈ A, ∀ x, a ∉ active A C U x → u a x = 0)
    (x : V d) :
    (∑ z ∈ fiber A C U x + T,
      coverWeight (fiber A C U x) T (fun t => u (t - x) x) z) =
      ∑ z ∈ A + T, translatedPeak A T u z x := by
  let S := fiber A C U x
  let w : V d → ℝ := fun t => u (t - x) x
  let G := (A + T).image (fun z => x + z)
  have hsub : S + T ⊆ G := by
    intro z hz'
    obtain ⟨t, ht, y, hy, rfl⟩ := Finset.mem_add.mp hz'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_image.mpr ⟨a + y,
      Finset.mem_add.mpr ⟨a, (Finset.mem_filter.mp ha).1, y, hy, rfl⟩, by abel⟩
  have hi : Set.InjOn (fun z : V d => x + z) ((A + T : Finset (V d)) : Set (V d)) :=
    fun _ _ _ _ h => add_left_cancel h
  calc
    _ = ∑ z ∈ G, coverWeight S T w z := by
      apply Finset.sum_subset hsub
      intro z _ hnot
      have hm : coverWeight S T w z ∈ coverValues S T w z :=
        Finset.max'_mem _ _
      rcases Finset.mem_insert.mp hm with h | h
      · exact h
      · obtain ⟨t, ht, _⟩ := Finset.mem_image.mp h
        obtain ⟨htS, htT⟩ := Finset.mem_filter.mp ht
        exact False.elim (hnot (Finset.mem_add.mpr
          ⟨t, htS, z - t, htT, by abel⟩))
    _ = _ := by
      rw [Finset.sum_image hi]
      exact Finset.sum_congr rfl
        (fun z _ => fiber_coverWeight A T C U u hz x z)

private lemma fiber_hit_sum {d : ℕ} (A : Finset (V d))
    (C U : Set (V d)) (u : V d → V d → ℝ)
    (hz : ∀ a ∈ A, ∀ x, a ∉ active A C U x → u a x = 0)
    (O : Set (V d)) (x : V d) :
    (∑ z ∈ (fiber A C U x).filter (fun z => z ∈ O), u (z - x) x) =
      ∑ a ∈ A, if x + a ∈ O then u a x else 0 := by
  have hi : Set.InjOn (fun a : V d => x + a)
      (active A C U x : Set (V d)) := fun _ _ _ _ h => add_left_cancel h
  rw [Finset.sum_filter, fiber, Finset.sum_image hi]
  simp only [add_sub_cancel_left]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro a ha hnot
  rw [hz a ha x hnot]
  simp

private def ltLex {d : ℕ} (x y : V d) : Prop :=
  ∃ i : Fin d, (∀ j : Fin d, j < i → x j = y j) ∧ x i < y i

private lemma ltLex_irrefl {d : ℕ} (x : V d) : ¬ ltLex x x := by
  rintro ⟨i, _, hi⟩; exact lt_irrefl _ hi

private lemma ltLex_trans {d : ℕ} {x y z : V d}
    (hxy : ltLex x y) (hyz : ltLex y z) : ltLex x z := by
  obtain ⟨i, hi_eq, hi_lt⟩ := hxy
  obtain ⟨j, hj_eq, hj_lt⟩ := hyz
  rcases lt_trichotomy i j with hij | rfl | hji
  · refine ⟨i, fun k hk => (hi_eq k hk).trans (hj_eq k (hk.trans hij)), ?_⟩
    rw [← hj_eq i hij]; exact hi_lt
  · exact ⟨i, fun k hk => (hi_eq k hk).trans (hj_eq k hk), hi_lt.trans hj_lt⟩
  · refine ⟨j, fun k hk => (hi_eq k (hk.trans hji)).trans (hj_eq k hk), ?_⟩
    rw [hi_eq j hji]; exact hj_lt

private lemma ltLex_trich {d : ℕ} (x y : V d) (hne : x ≠ y) :
    ltLex x y ∨ ltLex y x := by
  have hex : ∃ i : Fin d, x i ≠ y i := by
    by_contra! h; exact hne (funext h)
  let S := Finset.univ.filter (fun i : Fin d => x i ≠ y i)
  have hSne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hex; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let m := S.min' hSne
  have hm : x m ≠ y m := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
  have hlt_eq : ∀ j : Fin d, j < m → x j = y j := by
    intro j hj; by_contra hne'
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩
    exact (not_le_of_gt hj) (Finset.min'_le S j hjS)
  rcases lt_or_gt_of_ne hm with hlt | hgt
  · exact Or.inl ⟨m, hlt_eq, hlt⟩
  · exact Or.inr ⟨m, fun j hj => (hlt_eq j hj).symm, hgt⟩

private lemma ltLex_add_left {d : ℕ} (x a : V d) :
    ltLex (x + a) x ↔ ltLex a 0 := by
  constructor <;> rintro ⟨i, heq, hlt⟩ <;> refine ⟨i, fun j hj => ?_, ?_⟩
  · have := heq j hj; simp only [Pi.add_apply] at this; change a j = 0; linarith
  · simp only [Pi.add_apply] at hlt; change a i < 0; linarith
  · have := heq j hj; change a j = 0 at this; simp [this]
  · change a i < 0 at hlt; simp only [Pi.add_apply]; linarith

private lemma exists_ltLex_min {d : ℕ} (S : Finset (V d)) (hne : S.Nonempty) :
    ∃ x ∈ S, ∀ y ∈ S, ¬ ltLex y x := by
  induction S using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hne).elim
  | @insert a S ha ih =>
    by_cases hSne : S.Nonempty
    · obtain ⟨x, hxS, hmin⟩ := ih hSne
      by_cases hax : ltLex a x
      · refine ⟨a, Finset.mem_insert_self _ _, fun y hy hy_lt => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hyS
        · exact ltLex_irrefl _ hy_lt
        · exact hmin y hyS (ltLex_trans hy_lt hax)
      · refine ⟨x, Finset.mem_insert_of_mem hxS, fun y hy hy_lt => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hyS
        · exact hax hy_lt
        · exact hmin y hyS hy_lt
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]
      exact ⟨a, Finset.mem_singleton_self _, fun y hy => by
        rw [Finset.mem_singleton.mp hy]; exact ltLex_irrefl _⟩

private lemma finite_chart_density {d : ℕ}
    {K : Set (V d)} (hK : IsConvexBody K)
    {Λ : AddSubgroup (V d)} (hfin : (offsets K Λ).Finite)
    {D : Set (V d)} (hD : D = Set.univ ∨ boundedTransversal K D Λ)
    (μ : Measure (V d)) [IsProbabilityMeasure μ] (hμU : μ (interior K) = 1) :
    ∃ σ : Measure (V d), IsProbabilityMeasure σ ∧ σ D = 1 ∧ σ.restrict D = σ ∧
      ∃ (C : Set (V d)) (A : Finset (V d)) (u : V d → V d → ℝ),
        MeasurableSet C ∧ σ.restrict C = σ ∧
        (∀ x ∈ C, ∀ y ∈ C, x - y ∈ Λ → x = y) ∧
        (∀ a ∈ A, a ∈ Λ) ∧
        (∀ a ∈ A, Measurable (u a)) ∧
        (∀ a ∈ A, ∀ x, u a x ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ a ∈ A, ∀ x, a ∉ active A C (interior K) x → u a x = 0) ∧
        μ = (∑ a ∈ A, densityPiece σ a (u a)) ∧
        (∀ x ∈ C, (fiber A C (interior K) x : Set (V d)) =
          openSection (interior K) Λ x) ∧
        (μ = uniformLebesgueOn (interior K) →
          ∀ᵐ x ∂σ, (∀ a ∈ active A C (interior K) x,
            ∀ b ∈ active A C (interior K) x, u a x = u b x) ∧
            openSection (frontier K) Λ x = ∅) ∧
        (IsEquivalentToLebesgueOn μ (interior K) →
          ∀ᵐ x ∂σ, ∀ a ∈ active A C (interior K) x, 0 < u a x) := by
  let U := interior K
  have hU_open : IsOpen U := isOpen_interior
  have hU_meas : MeasurableSet U := hU_open.measurableSet
  -- Step 1: Build fundamental cell C ⊆ D and finite shift set A ⊆ Λ covering U
  have hCA : ∃ (C : Set (V d)) (A : Finset (V d)),
      MeasurableSet C ∧ C ⊆ D ∧
      (∀ x ∈ C, ∀ y ∈ C, x - y ∈ Λ → x = y) ∧
      (∀ a ∈ A, a ∈ Λ) ∧
      (∀ z ∈ U, ∃ a ∈ A, z - a ∈ C) ∧
      (∀ x ∈ C, ∀ z ∈ K, z - x ∈ Λ → z - x ∈ A) ∧
      (∀ x ∈ C, (fiber A C U x : Set (V d)) = openSection U Λ x) := by
    rcases hD with rfl | ⟨hT, hshift⟩
    · let A := hfin.toFinset
      let Aneg := A.filter (fun a => ltLex a 0)
      let C : Set (V d) := U \ ⋃ a ∈ Aneg, (fun x : V d => x + a) ⁻¹' U
      have hC_meas : MeasurableSet C := by
        apply hU_meas.diff
        exact Finset.measurableSet_biUnion Aneg fun a _ =>
          hU_meas.preimage (continuous_id.add continuous_const).measurable
      have hA_mem (a : V d) : a ∈ A ↔ a ∈ offsets K Λ := hfin.mem_toFinset
      have huniq : ∀ x ∈ C, ∀ y ∈ C, x - y ∈ Λ → x = y := by
        intro x hx y hy hxy
        by_contra hne
        have ha : y - x ∈ A := (hA_mem _).mpr ⟨by simpa using Λ.neg_mem hxy,
          x, interior_subset hx.1, by simpa using interior_subset hy.1⟩
        have hb : x - y ∈ A := (hA_mem _).mpr ⟨hxy,
          y, interior_subset hy.1, by simpa using interior_subset hx.1⟩
        rcases ltLex_trich (y - x) 0 (sub_ne_zero.mpr (Ne.symm hne)) with hlt | hgt
        · apply hx.2
          refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨ha, hlt⟩) ?_
          change x + (y - x) ∈ U
          simpa using hy.1
        · have hneg : ltLex (x - y) 0 := by
            obtain ⟨i, hi_eq, hi_lt⟩ := hgt
            refine ⟨i, fun j hj => ?_, ?_⟩
            · have := hi_eq j hj; simp only [Pi.zero_apply, Pi.sub_apply] at this ⊢; linarith
            · simp only [Pi.zero_apply, Pi.sub_apply] at hi_lt ⊢; linarith
          apply hy.2
          refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨hb, hneg⟩) ?_
          change y + (x - y) ∈ U
          simpa using hx.1
      have hcov : ∀ z ∈ U, ∃ a ∈ A, z - a ∈ C := by
        intro z hz
        let Sz := (A.image (fun a => z + a)).filter (fun w => w ∈ U)
        have h0A : (0 : V d) ∈ A :=
          (hA_mem 0).mpr ⟨Λ.zero_mem, z, interior_subset hz, by simpa using interior_subset hz⟩
        have hzSz : z ∈ Sz := Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨0, h0A, by simp⟩, hz⟩
        obtain ⟨x, hxSz, hmin⟩ := exists_ltLex_min Sz ⟨z, hzSz⟩
        obtain ⟨hxImg, hxU⟩ := Finset.mem_filter.mp hxSz
        obtain ⟨b, hbA, rfl⟩ := Finset.mem_image.mp hxImg
        have hnegb : -b ∈ A := (hA_mem (-b)).mpr
          ⟨Λ.neg_mem ((hA_mem b).mp hbA).1, z + b, interior_subset hxU,
            by simpa using interior_subset hz⟩
        refine ⟨-b, hnegb, ?_⟩
        rw [sub_neg_eq_add]
        refine ⟨hxU, ?_⟩
        intro hbad
        obtain ⟨c, hcNeg, hxcU⟩ := Set.mem_iUnion₂.mp hbad
        obtain ⟨hcA, hclt⟩ := Finset.mem_filter.mp hcNeg
        have hbcA : b + c ∈ A := (hA_mem (b + c)).mpr
          ⟨Λ.add_mem ((hA_mem b).mp hbA).1 ((hA_mem c).mp hcA).1,
            z, interior_subset hz, by
              have : z + (b + c) = z + b + c := by abel
              rw [this]; exact interior_subset hxcU⟩
        have hwSz : z + b + c ∈ Sz := Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨b + c, hbcA, by abel⟩, hxcU⟩
        exact hmin (z + b + c) hwSz ((ltLex_add_left (z + b) c).mpr hclt)
      refine ⟨C, A, hC_meas, Set.subset_univ _, huniq, fun a ha => ((hA_mem a).mp ha).1, hcov, ?_, ?_⟩
      · intro x hxC z hzK hzxΛ
        exact (hA_mem (z - x)).mpr ⟨hzxΛ, x, interior_subset hxC.1, by simpa using hzK⟩
      · intro x hxC
        apply Set.Subset.antisymm (fiber_subset (fun a ha => ((hA_mem a).mp ha).1) x)
        intro z ⟨hzU, hzxΛ⟩
        have hzxA : z - x ∈ A := (hA_mem (z - x)).mpr
          ⟨hzxΛ, x, interior_subset hxC.1, by simpa using interior_subset hzU⟩
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨z - x, by simp [active, hzxA, hxC, hzU], by abel⟩)
    · let A := hshift.toFinset
      have hA_mem (a : V d) : a ∈ A ↔ a ∈ Λ ∧ ∃ x ∈ D, x + a ∈ K := hshift.mem_toFinset
      refine ⟨D, A, hT.1, Set.Subset.rfl, hT.2.2, fun a ha => ((hA_mem a).mp ha).1, ?_, ?_, ?_⟩
      · intro z hzU
        obtain ⟨x, hxD, hzxΛ⟩ := hT.2.1 z
        have hzxA : z - x ∈ A := (hA_mem (z - x)).mpr
          ⟨hzxΛ, x, hxD, by simpa using interior_subset hzU⟩
        exact ⟨z - x, hzxA, by simpa using hxD⟩
      · intro x hxD z hzK hzxΛ
        exact (hA_mem (z - x)).mpr ⟨hzxΛ, x, hxD, by simpa using hzK⟩
      · intro x hxD
        apply Set.Subset.antisymm (fiber_subset (fun a ha => ((hA_mem a).mp ha).1) x)
        intro z ⟨hzU, hzxΛ⟩
        have hzxA : z - x ∈ A := (hA_mem (z - x)).mpr
          ⟨hzxΛ, x, hxD, by simpa using interior_subset hzU⟩
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨z - x, by simp [active, hzxA, hxD, hzU], by abel⟩)
  obtain ⟨C, A, hC_meas, hCD, huniq, hA_Λ, hcov, hK_shift, hfull⟩ := hCA
  -- Step 2: Pull back cell restrictions of μ to C and sum into σ
  have hcell_meas (a : V d) : MeasurableSet (cell C a) :=
    hC_meas.preimage (continuous_id.sub continuous_const).measurable
  have hcell_disj : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Disjoint (cell C a) (cell C b) := by
    intro a ha b hb hne
    apply Set.disjoint_left.mpr
    intro z hza hzb
    have hdiff : b - a ∈ Λ := Λ.sub_mem (hA_Λ b hb) (hA_Λ a ha)
    have he := huniq (z - a) hza (z - b) hzb (by rw [show z - a - (z - b) = b - a by abel]; exact hdiff)
    exact hne (by have h := congrArg (fun t => z - t) he; simpa using h)
  have hU_union : (⋃ a ∈ A, cell C a ∩ U) = U := by
    ext z; simp only [Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨_, _, _, hzU⟩; exact hzU
    · intro hzU; obtain ⟨a, haA, hzaC⟩ := hcov z hzU; exact ⟨a, haA, hzaC, hzU⟩
  let ν : V d → Measure (V d) := fun a =>
    Measure.map (fun z : V d => z - a) (μ.restrict (cell C a ∩ U))
  let σ : Measure (V d) := ∑ a ∈ A, ν a
  have hν_apply (a : V d) (B : Set (V d)) (hB : MeasurableSet B) :
      ν a B = μ (((fun x => x + a) '' B) ∩ (cell C a ∩ U)) := by
    have hm : Measurable (fun z : V d => z - a) := (continuous_id.sub continuous_const).measurable
    rw [Measure.map_apply hm hB, Measure.restrict_apply (hB.preimage hm)]
    congr 1; ext z; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨hzB, hcell⟩; exact ⟨⟨z - a, hzB, by abel⟩, hcell⟩
    · rintro ⟨⟨x, hxB, rfl⟩, hcell⟩; simpa using ⟨hxB, hcell⟩
  have hσ_univ : σ Set.univ = 1 := by
    rw [measure_finset_apply]
    have hterm (a : V d) : ν a Set.univ = μ (cell C a ∩ U) := by
      rw [hν_apply a Set.univ MeasurableSet.univ]
      have : (fun x : V d => x + a) '' Set.univ = Set.univ := by
        ext z; exact ⟨fun _ => trivial, fun _ => ⟨z - a, trivial, by abel⟩⟩
      rw [this, Set.univ_inter]
    simp_rw [hterm]
    have hsum : (∑ a ∈ A, μ (cell C a ∩ U)) = μ (⋃ a ∈ A, cell C a ∩ U) := by
      rw [measure_biUnion_finset]
      · intro a ha b hb hne
        exact (hcell_disj a ha b hb hne).mono Set.inter_subset_left Set.inter_subset_left
      · intro a _; exact (hcell_meas a).inter hU_meas
    rw [hsum, hU_union, hμU]
  have hσ_prob : IsProbabilityMeasure σ := ⟨hσ_univ⟩
  letI : IsProbabilityMeasure σ := hσ_prob
  have hσ_C : σ C = 1 := by
    rw [measure_finset_apply]
    have hterm (a : V d) : ν a C = μ (cell C a ∩ U) := by
      rw [hν_apply a C hC_meas]
      congr 1; ext z; simp only [Set.mem_inter_iff, Set.mem_image]
      constructor
      · exact fun h => h.2
      · rintro ⟨hzC, hzU⟩; exact ⟨⟨z - a, hzC, by abel⟩, hzC, hzU⟩
    simp_rw [hterm]
    have hsum : (∑ a ∈ A, μ (cell C a ∩ U)) = μ (⋃ a ∈ A, cell C a ∩ U) := by
      rw [measure_biUnion_finset]
      · intro a ha b hb hne
        exact (hcell_disj a ha b hb hne).mono Set.inter_subset_left Set.inter_subset_left
      · intro a _; exact (hcell_meas a).inter hU_meas
    rw [hsum, hU_union, hμU]
  have hσ_restrict_C : σ.restrict C = σ :=
    Measure.restrict_eq_self_of_ae_mem (by
      rw [ae_iff]; have := prob_compl_eq_zero_iff hC_meas |>.mpr hσ_C; exact this)
  have hσ_D : σ D = 1 := le_antisymm (prob_le_one) (hσ_C ▸ measure_mono hCD)
  have hσ_restrict_D : σ.restrict D = σ :=
    Measure.restrict_eq_self_of_ae_mem (by
      rw [ae_iff]
      have hD_meas : MeasurableSet D := by rcases hD with rfl | ⟨hT, _⟩; exact MeasurableSet.univ; exact hT.1
      exact (prob_compl_eq_zero_iff hD_meas).mpr hσ_D)
  -- Step 3: Radon-Nikodym densities u a x = min 1 (rnDeriv (ν a) σ x).toReal on active set
  have hν_le (a : V d) (ha : a ∈ A) : ν a ≤ σ := by
    apply Measure.le_iff.mpr; intro B _
    rw [measure_finset_apply]
    exact Finset.single_le_sum (f := fun b => ν b B) (fun b _ => bot_le) ha
  have hν_fin (a : V d) (_ : a ∈ A) : IsFiniteMeasure (ν a) :=
    ⟨by
      rw [hν_apply a Set.univ MeasurableSet.univ]
      exact lt_of_le_of_lt (measure_mono (Set.subset_univ _))
        (by rw [measure_univ]; exact ENNReal.one_lt_top)⟩
  let Sact (a : V d) : Set (V d) := C ∩ (fun x : V d => x + a) ⁻¹' U
  have hSact_meas (a : V d) : MeasurableSet (Sact a) :=
    hC_meas.inter (hU_meas.preimage (continuous_id.add continuous_const).measurable)
  have hSact_iff (a : V d) (ha : a ∈ A) (x : V d) :
      a ∈ active A C U x ↔ x ∈ Sact a := by
    simp [active, Sact, ha]
  let u : V d → V d → ℝ := fun a x =>
    if x ∈ Sact a then min 1 ((ν a).rnDeriv σ x).toReal else 0
  have hu_meas (a : V d) (_ : a ∈ A) : Measurable (u a) := by
    refine Measurable.ite (hSact_meas a) ?_ measurable_const
    exact measurable_const.min ((Measure.measurable_rnDeriv (ν a) σ).ennreal_toReal)
  have hu_bounds (a : V d) (_ : a ∈ A) (x : V d) : u a x ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [u]; split_ifs
    · exact ⟨le_min zero_le_one ENNReal.toReal_nonneg, min_le_left _ _⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hu_zero (a : V d) (ha : a ∈ A) (x : V d) (hnot : a ∉ active A C U x) : u a x = 0 := by
    dsimp only [u]; rw [if_neg]; rwa [← hSact_iff a ha x]
  have hν_eq_withDensity (a : V d) (ha : a ∈ A) :
      σ.withDensity (fun x => ENNReal.ofReal (u a x)) = ν a := by
    haveI : IsFiniteMeasure (ν a) := hν_fin a ha
    haveI : SigmaFinite (ν a) := inferInstance
    haveI : SigmaFinite σ := inferInstance
    haveI : (ν a).HaveLebesgueDecomposition σ := inferInstance
    have hac : ν a ≪ σ := Measure.absolutelyContinuous_of_le (hν_le a ha)
    have hrn_le : (ν a).rnDeriv σ ≤ᵐ[σ] 1 := Measure.rnDeriv_le_one_of_le (hν_le a ha)
    have hν_compl : ν a (Sact a)ᶜ = 0 := by
      rw [hν_apply a (Sact a)ᶜ (hSact_meas a).compl]
      have hemp : ((fun x : V d => x + a) '' (Sact a)ᶜ) ∩ (cell C a ∩ U) = ∅ := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_compl_iff, Sact,
          Set.mem_preimage, Set.mem_empty_iff_false, iff_false, not_and]
        rintro ⟨x, hx, rfl⟩ hxC hxaU
        exact hx (by simpa [cell] using hxC) hxaU
      rw [hemp, measure_empty]
    have hrn_zero_compl : ∀ᵐ x ∂σ, x ∉ Sact a → (ν a).rnDeriv σ x = 0 := by
      have h0 : ∫⁻ x in (Sact a)ᶜ, (ν a).rnDeriv σ x ∂σ = 0 := by
        rw [← withDensity_apply _ (hSact_meas a).compl,
          Measure.withDensity_rnDeriv_eq (ν a) σ hac, hν_compl]
      have hae := (lintegral_eq_zero_iff (Measure.measurable_rnDeriv (ν a) σ)).mp h0
      filter_upwards [(ae_restrict_iff' (hSact_meas a).compl).mp hae] with x hx hnx
      exact hx hnx
    have hae_eq : (fun x => ENNReal.ofReal (u a x)) =ᵐ[σ] (ν a).rnDeriv σ := by
      filter_upwards [hrn_le, hrn_zero_compl] with x hle hzc
      dsimp only [u]
      by_cases hx : x ∈ Sact a
      · rw [if_pos hx]
        have hlt_top : (ν a).rnDeriv σ x ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hle
        have hto : ((ν a).rnDeriv σ x).toReal ≤ 1 := by
          have := ENNReal.toReal_mono ENNReal.one_ne_top hle; simpa using this
        rw [min_eq_right hto, ENNReal.ofReal_toReal hlt_top]
      · rw [if_neg hx, ENNReal.ofReal_zero, hzc hx]
    rw [withDensity_congr_ae hae_eq, Measure.withDensity_rnDeriv_eq (ν a) σ hac]
  have hpiece_eq (a : V d) (ha : a ∈ A) :
      densityPiece σ a (u a) = μ.restrict (cell C a ∩ U) := by
    rw [densityPiece, hν_eq_withDensity a ha, translateMeasure]
    have hm1 : Measurable (fun z : V d => z - a) := (continuous_id.sub continuous_const).measurable
    have hm2 : Measurable (fun x : V d => x + a) := (continuous_id.add continuous_const).measurable
    rw [Measure.map_map hm2 hm1]
    have hid : ((fun x : V d => x + a) ∘ (fun z : V d => z - a)) = id := by
      funext z; simp
    rw [hid, Measure.map_id]
  have hμ_eq : μ = ∑ a ∈ A, densityPiece σ a (u a) := by
    ext B hB
    rw [measure_finset_apply]
    have hsum : (∑ a ∈ A, densityPiece σ a (u a) B) =
        ∑ a ∈ A, μ (B ∩ (cell C a ∩ U)) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [hpiece_eq a ha, Measure.restrict_apply hB]
    rw [hsum, ← measure_biUnion_finset]
    · have hun : (⋃ a ∈ A, B ∩ (cell C a ∩ U)) = B ∩ U := by
        rw [← Set.inter_iUnion₂, hU_union]
      rw [hun]
      have hμ_res : μ.restrict U = μ := Measure.restrict_eq_self_of_ae_mem
        (by rw [ae_iff]; exact (prob_compl_eq_zero_iff hU_meas).mpr hμU)
      rw [← Measure.restrict_apply hB, hμ_res]
    · intro a ha b hb hne
      exact (hcell_disj a ha b hb hne).mono
        (Set.inter_subset_right.trans Set.inter_subset_left)
        (Set.inter_subset_right.trans Set.inter_subset_left)
    · intro a _; exact hB.inter ((hcell_meas a).inter hU_meas)
  -- Step 4: Uniform Lebesgue & Equivalent-to-Lebesgue properties
  refine ⟨σ, hσ_prob, hσ_D, hσ_restrict_D, C, A, u, hC_meas, hσ_restrict_C, huniq, hA_Λ,
    hu_meas, hu_bounds, hu_zero, hμ_eq, hfull, ?_, ?_⟩
  · intro hμ_unif
    have hμ_vol : ∀ B : Set (V d), μ B = (volume U)⁻¹ * volume.restrict U B := by
      intro B; rw [hμ_unif, uniformLebesgueOn, Measure.smul_apply, smul_eq_mul]
    have hσ_null_of_vol (B : Set (V d)) (hBm : MeasurableSet B) (hBv : volume B = 0) :
        σ B = 0 := by
      rw [measure_finset_apply]
      apply Finset.sum_eq_zero; intro a _
      rw [hν_apply a B hBm]
      apply measure_mono_null Set.inter_subset_left
      rw [hμ_vol]
      have him : (fun x : V d => x + a) '' B = (fun z => z + (-a)) ⁻¹' B := by
        ext z; exact ⟨fun ⟨x, hx, h⟩ => by simpa [← h] using hx, fun hz => ⟨z + -a, hz, by abel⟩⟩
      have hBshift_m : MeasurableSet ((fun x : V d => x + a) '' B) := by
        rw [him]; exact hBm.preimage (continuous_id.add continuous_const).measurable
      rw [Measure.restrict_apply hBshift_m]
      have h0 : volume (((fun x : V d => x + a) '' B) ∩ U) = 0 := by
        apply measure_mono_null Set.inter_subset_left
        rw [him, measure_preimage_add_right volume (-a) B]
        exact hBv
      rw [h0, mul_zero]
    -- Part (1): openSection (frontier K) Λ x = ∅ for σ-a.e. x
    have hreg_ae : ∀ᵐ x ∂σ, openSection (frontier K) Λ x = ∅ := by
      let Fbad : Set (V d) := ⋃ a ∈ A, (fun x : V d => x + a) ⁻¹' frontier K
      have hFbad_meas : MeasurableSet Fbad :=
        Finset.measurableSet_biUnion A fun a _ =>
          isClosed_frontier.measurableSet.preimage (continuous_id.add continuous_const).measurable
      have hvol_fr : volume (frontier K) = 0 := hK.1.addHaar_frontier volume
      have hFbad_vol : volume Fbad = 0 := by
        refine measure_biUnion_null_iff A.countable_toSet |>.mpr fun a _ => ?_
        rw [measure_preimage_add_right volume a (frontier K)]
        exact hvol_fr
      have hσ_bad : σ Fbad = 0 := hσ_null_of_vol Fbad hFbad_meas hFbad_vol
      have hae_C : ∀ᵐ x ∂σ, x ∈ C := by
        rw [ae_iff]; exact (prob_compl_eq_zero_iff hC_meas).mpr hσ_C
      have hae_not_bad : ∀ᵐ x ∂σ, x ∉ Fbad := by
        rw [ae_iff]; simpa using hσ_bad
      filter_upwards [hae_C, hae_not_bad] with x hxC hxnot
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z ⟨hzfr, hzxΛ⟩
      have hzK : z ∈ K := hK.2.1.isClosed.frontier_subset hzfr
      have haA : z - x ∈ A := hK_shift x hxC z hzK hzxΛ
      apply hxnot
      refine Set.mem_biUnion haA ?_
      change x + (z - x) ∈ frontier K
      simpa using hzfr
    -- Part (2): u a x = u b x for σ-a.e. x whenever a, b ∈ active A C U x
    have hpair_ae : ∀ a ∈ A, ∀ b ∈ A,
        ∀ᵐ x ∂σ, a ∈ active A C U x → b ∈ active A C U x → u a x = u b x := by
      intro a ha b hb
      let Eab := Sact a ∩ Sact b
      have hEab_meas : MeasurableSet Eab := (hSact_meas a).inter (hSact_meas b)
      have hν_eq_on (B : Set (V d)) (hBm : MeasurableSet B) :
          ν a (B ∩ Eab) = ν b (B ∩ Eab) := by
        have hBE : MeasurableSet (B ∩ Eab) := hBm.inter hEab_meas
        have hcalc (c : V d) (hsub : B ∩ Eab ⊆ Sact c) :
            ν c (B ∩ Eab) = (volume U)⁻¹ * volume (B ∩ Eab) := by
          have him : (fun x : V d => x + c) '' (B ∩ Eab) = (fun z => z + (-c)) ⁻¹' (B ∩ Eab) := by
            ext z; exact ⟨fun ⟨x, hx, h⟩ => by simpa [← h] using hx, fun hz => ⟨z + -c, hz, by abel⟩⟩
          have hsub_cell : (fun x : V d => x + c) '' (B ∩ Eab) ⊆ cell C c ∩ U := by
            rintro _ ⟨x, hx, rfl⟩
            have hxc := hsub hx
            exact ⟨by simpa [cell] using hxc.1, hxc.2⟩
          have him_meas : MeasurableSet ((fun x : V d => x + c) '' (B ∩ Eab)) := by
            rw [him]; exact hBE.preimage (continuous_id.add continuous_const).measurable
          rw [hν_apply c (B ∩ Eab) hBE, Set.inter_eq_left.mpr hsub_cell, hμ_vol,
            Measure.restrict_apply him_meas,
            Set.inter_eq_left.mpr (hsub_cell.trans Set.inter_subset_right),
            him, measure_preimage_add_right volume (-c) (B ∩ Eab)]
        rw [hcalc a (Set.inter_subset_right.trans Set.inter_subset_left),
          hcalc b (Set.inter_subset_right.trans Set.inter_subset_right)]
      have hlint_eq : ∀ B : Set (V d), MeasurableSet B →
          ∫⁻ x in B, ENNReal.ofReal (u a x) ∂(σ.restrict Eab) =
          ∫⁻ x in B, ENNReal.ofReal (u b x) ∂(σ.restrict Eab) := by
        intro B hBm
        simp only [Measure.restrict_restrict hBm]
        have h1 : ∫⁻ x in B ∩ Eab, ENNReal.ofReal (u a x) ∂σ = ν a (B ∩ Eab) := by
          rw [← withDensity_apply _ (hBm.inter hEab_meas), hν_eq_withDensity a ha]
        have h2 : ∫⁻ x in B ∩ Eab, ENNReal.ofReal (u b x) ∂σ = ν b (B ∩ Eab) := by
          rw [← withDensity_apply _ (hBm.inter hEab_meas), hν_eq_withDensity b hb]
        rw [h1, h2, hν_eq_on B hBm]
      have hae_ofReal : (fun x => ENNReal.ofReal (u a x)) =ᵐ[σ.restrict Eab]
          (fun x => ENNReal.ofReal (u b x)) := by
        apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
          (ENNReal.measurable_ofReal.comp (hu_meas a ha))
          (ENNReal.measurable_ofReal.comp (hu_meas b hb))
        intro B hBm _
        exact hlint_eq B hBm
      filter_upwards [(ae_restrict_iff' hEab_meas).mp hae_ofReal] with x hx ha_act hb_act
      have hxE : x ∈ Eab := ⟨(hSact_iff a ha x).mp ha_act, (hSact_iff b hb x).mp hb_act⟩
      exact (ENNReal.ofReal_eq_ofReal_iff (hu_bounds a ha x).1 (hu_bounds b hb x).1).mp (hx hxE)
    have hall_pairs : ∀ᵐ x ∂σ, ∀ a ∈ A, ∀ b ∈ A,
        a ∈ active A C U x → b ∈ active A C U x → u a x = u b x := by
      have h1 : ∀ᵐ x ∂σ, ∀ a ∈ (A : Set (V d)), ∀ b ∈ (A : Set (V d)),
          a ∈ active A C U x → b ∈ active A C U x → u a x = u b x := by
        rw [ae_ball_iff A.countable_toSet]
        intro a ha
        rw [ae_ball_iff A.countable_toSet]
        exact fun b hb => hpair_ae a ha b hb
      filter_upwards [h1] with x hx a ha b hb
      exact hx a ha b hb
    filter_upwards [hall_pairs, hreg_ae] with x hEq hReg
    refine ⟨fun a ha_act b hb_act =>
      hEq a (Finset.mem_filter.mp ha_act).1 b (Finset.mem_filter.mp hb_act).1 ha_act hb_act,
      hReg⟩
  · intro heq
    have hper : ∀ a ∈ A, ∀ᵐ x ∂σ, a ∈ active A C U x → 0 < u a x := by
      intro a ha
      let Za := {x : V d | x ∈ Sact a ∧ u a x = 0}
      have hZa_meas : MeasurableSet Za :=
        (hSact_meas a).inter (isClosed_singleton.measurableSet.preimage (hu_meas a ha))
      have hνa_Za : ν a Za = 0 := by
        rw [← hν_eq_withDensity a ha, withDensity_apply _ hZa_meas]
        refine (lintegral_eq_zero_iff (hu_meas a ha |> ENNReal.measurable_ofReal.comp)).mpr ?_
        filter_upwards [ae_restrict_mem hZa_meas] with x hx
        simp [hx.2]
      have hZa_sub : (fun x : V d => x + a) '' Za ⊆ cell C a ∩ U := by
        rintro _ ⟨x, ⟨⟨hxC, hxaU⟩, _⟩, rfl⟩
        exact ⟨by simpa [cell] using hxC, hxaU⟩
      have hμ_Za : μ ((fun x : V d => x + a) '' Za) = 0 := by
        rw [hν_apply a Za hZa_meas, Set.inter_eq_left.mpr hZa_sub] at hνa_Za
        exact hνa_Za
      have hvol_Za_shift : volume ((fun x : V d => x + a) '' Za) = 0 := by
        have h0 := heq.2 hμ_Za
        have himg_meas : MeasurableSet ((fun x : V d => x + a) '' Za) := by
          have : (fun x : V d => x + a) '' Za = (fun z => z - a) ⁻¹' Za := by
            ext z; exact ⟨fun ⟨x, hx, h⟩ => by simpa [← h] using hx, fun hz => ⟨z - a, hz, by abel⟩⟩
          rw [this]; exact hZa_meas.preimage (continuous_id.sub continuous_const).measurable
        rw [Measure.restrict_apply himg_meas,
          Set.inter_eq_left.mpr (hZa_sub.trans Set.inter_subset_right)] at h0
        exact h0
      have hvol_Za : volume Za = 0 := by
        have him : (fun x : V d => x + a) '' Za = (fun z => z + (-a)) ⁻¹' Za := by
          ext z; simp only [Set.mem_image, Set.mem_preimage]
          exact ⟨fun ⟨x, hx, h⟩ => by simpa [← h] using hx, fun hz => ⟨z + -a, hz, by abel⟩⟩
        rw [him, measure_preimage_add_right volume (-a) Za] at hvol_Za_shift
        exact hvol_Za_shift
      have hσ_Za : σ Za = 0 := by
        rw [measure_finset_apply]
        apply Finset.sum_eq_zero; intro b hb
        rw [hν_apply b Za hZa_meas]
        apply measure_mono_null Set.inter_subset_left
        apply heq.1
        have himg_meas : MeasurableSet ((fun x : V d => x + b) '' Za) := by
          have : (fun x : V d => x + b) '' Za = (fun z => z + (-b)) ⁻¹' Za := by
            ext z; exact ⟨fun ⟨x, hx, h⟩ => by simpa [← h] using hx, fun hz => ⟨z + -b, hz, by abel⟩⟩
          rw [this]; exact hZa_meas.preimage (continuous_id.add continuous_const).measurable
        rw [Measure.restrict_apply himg_meas]
        apply measure_mono_null Set.inter_subset_left
        have him : (fun x : V d => x + b) '' Za = (fun z => z + (-b)) ⁻¹' Za := by
          ext z; exact ⟨fun ⟨x, hx, h⟩ => by simpa [← h] using hx, fun hz => ⟨z + -b, hz, by abel⟩⟩
        rw [him, measure_preimage_add_right volume (-b) Za]
        exact hvol_Za
      have hae : ∀ᵐ x ∂σ, x ∉ Za := by rw [ae_iff]; simpa using hσ_Za
      filter_upwards [hae] with x hx hact
      have hxS : x ∈ Sact a := (hSact_iff a ha x).mp hact
      have hne0 : u a x ≠ 0 := fun h0 => hx ⟨hxS, h0⟩
      exact lt_of_le_of_ne (hu_bounds a ha x).1 (Ne.symm hne0)
    have hall : ∀ᵐ x ∂σ, ∀ a ∈ A, a ∈ active A C U x → 0 < u a x :=
      (ae_ball_iff A.countable_toSet).mpr hper
    filter_upwards [hall] with x hx a hact
    exact hx a (Finset.mem_filter.mp hact).1 hact

private lemma section_recenter_eq {d : ℕ} {Λ : AddSubgroup (V d)}
    {x t : V d} (ht : t - x ∈ Λ) (U : Set (V d)) :
    openSection U Λ x = openSection U Λ t := by
  ext z
  constructor
  · intro hz
    exact ⟨hz.1, by
      simpa only [sub_sub_sub_cancel_right] using Λ.sub_mem hz.2 ht⟩
  · intro hz
    exact ⟨hz.1, by simpa using Λ.add_mem hz.2 ht⟩

private lemma uniform_chart_cut {d : ℕ} {K C : Set (V d)}
    {Λ : AddSubgroup (V d)} {A : Finset (V d)} {u : V d → V d → ℝ}
    (hA : ∀ a ∈ A, a ∈ Λ)
    (hfull : ∀ x ∈ C, (fiber A C (interior K) x : Set (V d)) =
      openSection (interior K) Λ x)
    {x : V d} (heq : ∀ a ∈ active A C (interior K) x,
      ∀ b ∈ active A C (interior K) x, u a x = u b x)
    (hreg : openSection (frontier K) Λ x = ∅) (l : ℝ) :
    cosetCut (fiber A C (interior K) x) (fun z => u (z - x) x) l = ∅ ∨
      ∃ t ∈ interior K, openSection (frontier K) Λ t = ∅ ∧
        (cosetCut (fiber A C (interior K) x) (fun z => u (z - x) x) l :
          Set (V d)) = openSection (interior K) Λ t := by
  let S := fiber A C (interior K) x
  let F := cosetCut S (fun z => u (z - x) x) l
  by_cases hn : F.Nonempty
  · obtain ⟨t, ht⟩ := hn
    obtain ⟨htS, hlt⟩ := Finset.mem_filter.mp ht
    have ha := fiber_mem.mp htS
    have hxC := (Finset.mem_filter.mp ha).2.1
    have htU := fiber_subset (C := C) (U := interior K) hA x htS
    have he : F = S := by
      ext z
      constructor
      · intro hz
        exact (Finset.mem_filter.mp hz).1
      · intro hz
        apply Finset.mem_filter.mpr
        refine ⟨hz, ?_⟩
        change l < u (z - x) x
        rw [heq _ (fiber_mem.mp hz) _ ha]
        exact hlt
    refine Or.inr ⟨t, htU.1, ?_, ?_⟩
    · rw [← section_recenter_eq htU.2, hreg]
    · change (F : Set (V d)) = _
      rw [he, ← section_recenter_eq htU.2]
      exact hfull x hxC
  · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hn)

private noncomputable def floorOfActive {d : ℕ} (A : Finset (V d))
    (C U : Set (V d)) (u : V d → V d → ℝ) (x : V d) : ℝ :=
  1 - peak A (fun a z => if z ∈ C ∧ z + a ∈ U then 1 - u a z else 0) x

private lemma floorOfActive_spec {d : ℕ} (A : Finset (V d))
    (C U : Set (V d)) (u : V d → V d → ℝ) (x : V d)
    {l : ℝ} (hl : l < 1) :
    l < floorOfActive A C U u x ↔ ∀ a ∈ active A C U x, l < u a x := by
  let v : V d → V d → ℝ :=
    fun a z => if z ∈ C ∧ z + a ∈ U then 1 - u a z else 0
  change l < 1 - peak A v x ↔ _
  constructor
  · intro h a ha
    obtain ⟨haA, haC⟩ := Finset.mem_filter.mp ha
    have hle := le_peak v x haA
    rw [show v a x = 1 - u a x by simp [v, haC]] at hle
    linarith
  · intro h
    rcases peak_mem A v x with hz | ⟨a, ha, he⟩
    · rw [hz, sub_zero]
      exact hl
    · rw [← he]
      by_cases hc : x ∈ C ∧ x + a ∈ U
      · have hlt := h a (Finset.mem_filter.mpr ⟨ha, hc⟩)
        rw [show v a x = 1 - u a x by simp [v, hc]]
        linarith
      · rw [show v a x = 0 by simp [v, hc], sub_zero]
        exact hl

private lemma floorOfActive_measurable {d : ℕ} (A : Finset (V d))
    {C U : Set (V d)} (hC : MeasurableSet C) (hU : MeasurableSet U)
    (u : V d → V d → ℝ) (hu : ∀ a ∈ A, Measurable (u a)) :
    Measurable (floorOfActive A C U u) := by
  unfold floorOfActive
  apply Measurable.sub measurable_const
  apply measurable_peak
  intro a ha
  have hm : Measurable (fun x : V d => x + a) :=
    (continuous_id.add continuous_const).measurable
  exact (measurable_const.sub (hu a ha)).piecewise
    (hC.inter (hU.preimage hm)) measurable_const

private lemma floorOfActive_bounds {d : ℕ} (A : Finset (V d))
    (C U : Set (V d)) (u : V d → V d → ℝ)
    (hb : ∀ a ∈ A, ∀ x, u a x ∈ Set.Icc (0 : ℝ) 1) (x : V d) :
    floorOfActive A C U u x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold floorOfActive
  refine ⟨sub_nonneg.mpr (peak_le zero_le_one ?_), sub_le_self _ (peak_nonneg _ _ _)⟩
  intro a ha
  by_cases h : x ∈ C ∧ x + a ∈ U
  · rw [if_pos h]
    exact sub_le_self _ (hb a ha x).1
  · rw [if_neg h]
    exact zero_le_one

private lemma full_cut_iff {d : ℕ} {K C O : Set (V d)}
    {Λ : AddSubgroup (V d)} {A : Finset (V d)}
    (u : V d → V d → ℝ) (hA : ∀ a ∈ A, a ∈ Λ)
    (hfull : ∀ x ∈ C, (fiber A C (interior K) x : Set (V d)) =
      openSection (interior K) Λ x)
    (hOU : O ⊆ interior K) (x : V d) {l : ℝ} (hl : l < 1) :
    fullAt K Λ O (cosetCut (fiber A C (interior K) x) (fun z => u (z - x) x) l) ↔
      (∃ a ∈ A, x ∈ C ∧ x + a ∈ O) ∧ l < floorOfActive A C (interior K) u x := by
  let S := fiber A C (interior K) x
  let F := cosetCut S (fun z => u (z - x) x) l
  rw [floorOfActive_spec _ _ _ _ _ hl]
  constructor
  · rintro ⟨t, ht, he⟩
    have htF : t ∈ F := by
      change t ∈ (F : Set (V d))
      rw [show (F : Set (V d)) = openSection (interior K) Λ t from he]
      exact ⟨hOU ht, by simp⟩
    have htS := (Finset.mem_filter.mp htF).1
    have ha := fiber_mem.mp htS
    obtain ⟨haA, hxC, _⟩ := Finset.mem_filter.mp ha
    have htΛ := hA _ haA
    refine ⟨⟨t - x, haA, hxC, by simpa [add_comm] using ht⟩, ?_⟩
    intro a ha'
    have hz : x + a ∈ S := Finset.mem_image.mpr ⟨a, ha', rfl⟩
    have hzF : x + a ∈ F := by
      change x + a ∈ (F : Set (V d))
      rw [show (F : Set (V d)) = openSection (interior K) Λ t from he,
        ← section_recenter_eq htΛ, ← hfull x hxC]
      exact hz
    have hlt : l < u (x + a - x) x := (Finset.mem_filter.mp hzF).2
    simpa using hlt
  · rintro ⟨⟨a, ha, hxC, ht⟩, hlt⟩
    have htΛ : x + a - x ∈ Λ := by simpa using hA a ha
    have he : F = S := by
      ext z
      exact Finset.mem_filter.trans
        ⟨fun h => h.1, fun h => ⟨h, hlt _ (fiber_mem.mp h)⟩⟩
    refine ⟨x + a, ht, ?_⟩
    change (F : Set (V d)) = _
    rw [he, ← section_recenter_eq htΛ]
    exact hfull x hxC

private lemma positive_full_average {d : ℕ}
    {K C D : Set (V d)} {Λ : AddSubgroup (V d)} {A : Finset (V d)}
    (σ : Measure (V d)) [IsProbabilityMeasure σ]
    (hD : σ.restrict D = σ) (hmD : MeasurableSet D)
    (hC : MeasurableSet C) (hA : ∀ a ∈ A, a ∈ Λ)
    (u : V d → V d → ℝ) (hu : ∀ a ∈ A, Measurable (u a))
    (hb : ∀ a ∈ A, ∀ x, u a x ∈ Set.Icc (0 : ℝ) 1)
    (hz : ∀ a ∈ A, ∀ x, a ∉ active A C (interior K) x → u a x = 0)
    (hfull : ∀ x ∈ C, (fiber A C (interior K) x : Set (V d)) =
      openSection (interior K) Λ x)
    (hp : ∀ᵐ x ∂σ, ∀ a ∈ active A C (interior K) x, 0 < u a x)
    {O : Set (V d)} (hO : MeasurableSet O) (hOU : O ⊆ interior K)
    {m : ℝ} (hm : 0 < m)
    (hmass : baseIntegral σ D
      (fun x => ∑ a ∈ A, if x + a ∈ O then u a x else 0) m) :
    ∃ a : ℝ, 0 < a ∧
      average σ D
        (fun x l => cosetCut (fiber A C (interior K) x) (fun z => u (z - x) x) l)
        (fullIndicator K Λ O) a := by
  let E := {x : V d | ∃ a ∈ A, x ∈ C ∧ x + a ∈ O}
  have hE : MeasurableSet E := by
    have he : E = ⋃ a ∈ A, C ∩ (fun x => x + a) ⁻¹' O := by
      ext x
      simp only [E, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
        exists_prop]
    rw [he]
    exact Finset.measurableSet_biUnion A fun a _ =>
      hC.inter (hO.preimage (continuous_id.add continuous_const).measurable)
  let r : V d → ℝ := E.indicator (floorOfActive A C (interior K) u)
  have hrm : Measurable r :=
    (floorOfActive_measurable A hC isOpen_interior.measurableSet u hu).indicator hE
  have hrb : ∀ x, r x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    by_cases h : x ∈ E
    · simpa [r, h] using floorOfActive_bounds A C (interior K) u hb x
    · simp [r, h]
  have hri := bounded_density_integrable σ hrm hrb
  have hrpos : 0 < ∫ x, r x ∂σ := by
    have hnn : 0 ≤ᵐ[σ] r := Filter.Eventually.of_forall (fun x => (hrb x).1)
    apply lt_of_le_of_ne (integral_nonneg_of_ae hnn)
    intro he
    have hrzero : r =ᵐ[σ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnn hri).mp he.symm
    have hzero : (fun x => ∑ a ∈ A, if x + a ∈ O then u a x else 0)
        =ᵐ[σ] 0 := by
      filter_upwards [hp, hrzero] with x hx hxr
      have hnot : x ∉ E := by
        intro hxE
        have hlt := (floorOfActive_spec A C (interior K) u x
          (show (0 : ℝ) < 1 by norm_num)).mpr hx
        have hpos : 0 < r x := by simpa [r, hxE] using hlt
        exact hpos.ne' hxr
      change (∑ a ∈ A, if x + a ∈ O then u a x else 0) = 0
      apply Finset.sum_eq_zero
      intro a ha
      by_cases hxa : x + a ∈ O
      · rw [if_pos hxa]
        apply hz a ha x
        intro hact
        exact hnot ⟨a, ha, (Finset.mem_filter.mp hact).2.1, hxa⟩
      · rw [if_neg hxa]
    have he' := hmass.2
    rw [hD, integral_eq_zero_of_ae hzero] at he'
    exact hm.ne' he'
  refine ⟨∫ x, r x ∂σ, hrpos, ?_⟩
  apply average_filtered_card hmD (fun _ => ({0} : Finset (V d))) (fun x _ => r x)
  · exact fun x _ _ _ => hrb x
  · intro x _ l hl
    have he : fullAt K Λ O
        (cosetCut (fiber A C (interior K) x) (fun z => u (z - x) x) l) ↔
        l < r x := by
      rw [full_cut_iff u hA hfull hOU x hl.2]
      change (x ∈ E ∧ l < floorOfActive A C (interior K) u x) ↔ l < r x
      by_cases h : x ∈ E
      · simp [r, h]
      · simp [r, h, not_lt_of_ge hl.1.le]
    by_cases h : l < r x
    · simp [fullIndicator, he.mpr h, h]
    · simp [fullIndicator, mt he.mp h, h]
  · simp only [Finset.sum_singleton]
    unfold baseIntegral IntegrableOn
    rw [hD]
    exact ⟨hri, rfl⟩

private lemma finite_coset_weights {d : ℕ}
    {K : Set (V d)} (hK : IsConvexBody K)
    {Y : Finset (V d)} (hYne : Y.Nonempty)
    {Λ : AddSubgroup (V d)} (hfin : (offsets K Λ).Finite)
    (hcoset : ∃ y₀ : V d, ∀ y ∈ Y, y - y₀ ∈ Λ)
    {D : Set (V d)} (hD : D = Set.univ ∨ boundedTransversal K D Λ)
    (μ : Measure (V d)) [IsProbabilityMeasure μ] (hμU : μ (interior K) = 1) :
    ∃ σ : Measure (V d), IsProbabilityMeasure σ ∧ σ D = 1 ∧
      ∃ (S : V d → Finset (V d)) (w : V d → V d → ℝ),
        (∀ x ∈ D, (S x : Set (V d)) ⊆ openSection (interior K) Λ x) ∧
        (∀ x ∈ D, ∀ z ∈ S x, w x z ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ T : Finset (V d), T ⊆ Y →
          baseIntegral σ D (fun x => ∑ z ∈ S x + T, coverWeight (S x) T (w x) z)
            (translateEnvelope μ (T : Set (V d)))) ∧
        (∀ O : Set (V d), MeasurableSet O → O ⊆ interior K →
          baseIntegral σ D (fun x => ∑ z ∈ (S x).filter (fun z => z ∈ O), w x z)
            (μ.real O)) ∧
        (μ = uniformLebesgueOn (interior K) →
          ∀ᵐ x ∂σ.restrict D, ∀ᵐ l ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
            cosetCut (S x) (w x) l = ∅ ∨
              ∃ t ∈ interior K, openSection (frontier K) Λ t = ∅ ∧
                (cosetCut (S x) (w x) l : Set (V d)) = openSection (interior K) Λ t) ∧
        (IsEquivalentToLebesgueOn μ (interior K) →
          ∀ O : Set (V d), IsOpen O → O.Nonempty → O ⊆ interior K →
            ∃ a : ℝ, 0 < a ∧
              average σ D (fun x l => cosetCut (S x) (w x) l) (fullIndicator K Λ O) a) := by
  have hmD : MeasurableSet D := by
    rcases hD with h | h
    · rw [h]
      exact MeasurableSet.univ
    · exact h.1.1
  obtain ⟨σ, hσ, hσD, hrD, C, A, u, hC, hrC, huniq, hA, hu, hb, hz,
    hμ, hfull, hunif, hpos⟩ := finite_chart_density hK hfin hD μ hμU
  letI : IsProbabilityMeasure σ := hσ
  let S := fiber A C (interior K)
  let w : V d → V d → ℝ := fun x z => u (z - x) x
  refine ⟨σ, hσ, hσD, S, w, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x _
    exact fiber_subset hA x
  · intro x _ z hzS
    exact hb _ (Finset.mem_filter.mp (fiber_mem.mp hzS)).1 x
  · intro T hT
    obtain ⟨y₀, hy₀⟩ := hcoset
    have ht : ∃ y₀ : V d, ∀ y ∈ T, y - y₀ ∈ Λ :=
      ⟨y₀, fun y hy => hy₀ y (hT hy)⟩
    have he : (fun x => ∑ z ∈ S x + T, coverWeight (S x) T (w x) z) =
        (fun x => ∑ z ∈ A + T, translatedPeak A T u z x) :=
      funext (fiber_cover_sum A T C (interior K) u hz)
    rw [he]
    exact translatedPeak_envelope σ hrD hC hrC huniq A T hA ht u hu hb hμ
  · intro O hO _
    have he : (fun x => ∑ z ∈ (S x).filter (fun z => z ∈ O), w x z) =
        (fun x => ∑ a ∈ A, if x + a ∈ O then u a x else 0) :=
      funext (fiber_hit_sum A C (interior K) u hz O)
    rw [he]
    exact densityPiece_sum_mass σ hrD A u hu hb hμ hO
  · intro he
    rw [hrD]
    filter_upwards [hunif he] with x hx
    exact Filter.Eventually.of_forall
      (fun l => uniform_chart_cut hA hfull hx.1 hx.2 l)
  · intro heq O ho hn hOU
    have hp : 0 < μ O := by
      apply bot_lt_iff_ne_bot.mpr
      intro hzero
      have hnull := heq.2 hzero
      rw [Measure.restrict_apply ho.measurableSet,
        Set.inter_eq_left.mpr hOU] at hnull
      exact (ho.measure_pos volume hn).ne' hnull
    have hm : 0 < μ.real O := ENNReal.toReal_pos hp.ne' (measure_ne_top μ O)
    exact positive_full_average σ hrD hmD hC hA u hu hb hz hfull (hpos heq)
      ho.measurableSet hOU hm
      (densityPiece_sum_mass σ hrD A u hu hb hμ ho.measurableSet)

private lemma finite_coset_layers {d : ℕ}
    {K : Set (V d)} (hK : IsConvexBody K)
    {Y Q : Finset (V d)} (hQY : Q ⊆ Y) (hYne : Y.Nonempty)
    {Λ : AddSubgroup (V d)} (hfin : (offsets K Λ).Finite)
    (hcoset : ∃ y₀ : V d, ∀ y ∈ Y, y - y₀ ∈ Λ)
    {D : Set (V d)} (hD : D = Set.univ ∨ boundedTransversal K D Λ)
    (μ : Measure (V d)) [IsProbabilityMeasure μ] (hμU : μ (interior K) = 1) :
    ∃ σ : Measure (V d), IsProbabilityMeasure σ ∧ σ D = 1 ∧
      ∃ F : V d → ℝ → Finset (V d),
        (∀ x ∈ D, ∀ l ∈ Set.Ioo (0 : ℝ) 1,
          (F x l : Set (V d)) ⊆ openSection (interior K) Λ x) ∧
        (∀ c : ℝ, average σ D F (gap Y Q c)
          (translateEnvelope μ (Y : Set (V d)) -
            translateEnvelope μ (Q : Set (V d)) - c)) ∧
        (∀ O : Set (V d), MeasurableSet O → O ⊆ interior K →
          average σ D F (hitCount O) (μ.real O)) ∧
        (μ = uniformLebesgueOn (interior K) →
          ∀ᵐ x ∂σ.restrict D, ∀ᵐ l ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
            F x l = ∅ ∨ ∃ t ∈ interior K, openSection (frontier K) Λ t = ∅ ∧
              (F x l : Set (V d)) = openSection (interior K) Λ t) ∧
        (IsEquivalentToLebesgueOn μ (interior K) →
          ∀ O : Set (V d), IsOpen O → O.Nonempty → O ⊆ interior K →
            ∃ a : ℝ, 0 < a ∧ average σ D F (fullIndicator K Λ O) a) := by
  have hmD : MeasurableSet D := by
    rcases hD with h | h
    · rw [h]
      exact MeasurableSet.univ
    · exact h.1.1
  obtain ⟨σ, hσ, hσD, S, w, hS, hw, henv, hmass, hu, heq⟩ :=
    finite_coset_weights hK hYne hfin hcoset hD μ hμU
  let F : V d → ℝ → Finset (V d) := fun x l => cosetCut (S x) (w x) l
  have hF : ∀ x ∈ D, ∀ l ∈ Set.Ioo (0 : ℝ) 1,
      (F x l : Set (V d)) ⊆ openSection (interior K) Λ x := by
    intro x hx l _ z hz
    exact hS x hx (Finset.mem_filter.mp hz).1
  have hsum : ∀ T : Finset (V d), T ⊆ Y →
      average σ D F (fun G => ((G + T).card : ℝ))
        (translateEnvelope μ (T : Set (V d))) := by
    intro T hT
    refine average_filtered_card hmD (fun x => S x + T)
      (fun x => coverWeight (S x) T (w x)) ?_ ?_ (henv T hT)
    · intro x hx z _
      exact coverWeight_bounds (S x) T (w x) (hw x hx) z
    · intro x _ l hl
      dsimp only [F]
      rw [cosetCut_add _ _ _ hl.1.le]
  have hhit : ∀ O : Set (V d), MeasurableSet O → O ⊆ interior K →
      average σ D F (hitCount O) (μ.real O) := by
    intro O hO hOU
    refine average_filtered_card hmD (fun x => (S x).filter (fun z => z ∈ O))
      w ?_ ?_ (hmass O hO hOU)
    · intro x hx z hz
      exact hw x hx z (Finset.mem_filter.mp hz).1
    · intro x _ l _
      exact cosetCut_hit (S x) (w x) O l
  have hcard : average σ D F (fun G => (G.card : ℝ)) 1 := by
    have hm := hmass (interior K) isOpen_interior.measurableSet Set.Subset.rfl
    rw [show μ.real (interior K) = 1 by simp [Measure.real, hμU]] at hm
    refine average_filtered_card hmD
      (fun x => (S x).filter (fun z => z ∈ interior K)) w ?_ ?_ hm
    · intro x hx z hz
      exact hw x hx z (Finset.mem_filter.mp hz).1
    · intro x hx l _
      have he : (S x).filter (fun z => z ∈ interior K) = S x := by
        ext z
        exact Finset.mem_filter.trans
          ⟨fun h => h.1, fun h => ⟨h, (hS x hx h).1⟩⟩
      rw [he]
      rfl
  refine ⟨σ, hσ, hσD, F, hF, ?_, hhit, hu, heq⟩
  intro c
  have h := average_sub hmD
    (average_sub hmD (hsum Y (Finset.Subset.refl _)) (hsum Q hQY))
    (average_const_mul hcard c)
  rw [mul_one] at h
  exact h

/-- **Theorem 1.3(a):** Exact Borel fundamental-domain coset-superlevel decomposition. -/
theorem theorem_1_3_a_proof {d r : ℕ} (hd : 1 ≤ d) (hr : r ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {Y Q : Finset (Fin d → ℝ)} (hQY : Q ⊆ Y) (hYne : Y.Nonempty)
    (hYbd : (Y : Set (Fin d → ℝ)) ⊆ frontier K)
    {Λ : AddSubgroup (Fin d → ℝ)}
    (b : Module.Basis (Fin d) ℝ (Fin d → ℝ))
    (hΛ : (Λ : Set (Fin d → ℝ)) =
      (Submodule.span ℤ (Set.range (fun i : Fin r => b ⟨i.val, by omega⟩)) : Set (Fin d → ℝ)))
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
  obtain ⟨hfin, hD⟩ := basis_lattice_data hr hK.2.1 b hΛ
  obtain ⟨σ, hσ, hσD, F, hF, hg, ho, _⟩ :=
    finite_coset_layers hK hQY hYne hfin hcoset (Or.inr hD) μ hμU
  exact ⟨σ, hσ, hσD, F, hF, fun c => (hg c).2.2,
    fun O hO hOU => (ho O hO hOU).2.2⟩

private lemma body_of_rational {d N : ℕ} {K : Set (V d)} {Y : Finset (V d)}
    (h : IsNRationalPolytopeOn N K Y) : IsConvexBody K := by
  obtain ⟨⟨S, hS⟩, hi⟩ := h.2.1
  refine ⟨?_, ?_, hi⟩
  · rw [hS]
    exact convex_convexHull ℝ _
  · rw [hS]
    exact S.finite_toSet.isCompact_convexHull (𝕜 := ℝ)

private lemma diff_coset {d : ℕ} {Y : Finset (V d)} (hY : Y.Nonempty) :
    ∃ y₀ : V d, ∀ y ∈ Y, y - y₀ ∈ diffGroup (Y : Set (V d)) := by
  obtain ⟨y₀, hy₀⟩ := hY
  refine ⟨y₀, fun y hy => ?_⟩
  exact AddSubgroup.subset_closure ⟨y, hy, y₀, hy₀, rfl⟩

private lemma affine_add {d : ℕ} (g : V d →ᵃ[ℝ] ℝ) (x a : V d) :
    g (x + a) = g x + g.linear a := by
  have h := g.map_vadd x a
  change g (a + x) = g.linear a + g x at h
  rw [add_comm x a, h, add_comm]

private lemma affine_sub {d : ℕ} (g : V d →ᵃ[ℝ] ℝ) (x y : V d) :
    g.linear (x - y) = g x - g y := by
  have h := affine_add g y (x - y)
  rw [add_comm y, sub_add_cancel] at h
  linarith

private lemma lower_on_hull {d : ℕ} {S : Finset (V d)}
    (L : V d →ₗ[ℝ] ℝ) (p : V d) (t : ℝ)
    (h : ∀ x ∈ S, t ≤ L (x - p)) :
    ∀ x ∈ convexHull ℝ (S : Set (V d)), t ≤ L (x - p) := by
  have hc : Convex ℝ {x : V d | t ≤ L (x - p)} := by
    intro x hx y hy a b ha hb hab
    change t ≤ L (x - p) at hx
    change t ≤ L (y - p) at hy
    change t ≤ L (a • x + b • y - p)
    have he : a • x + b • y - p = a • (x - p) + b • (y - p) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    rw [he, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    calc
      t = a * t + b * t := by rw [← add_mul, hab, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)
  have hsub : (S : Set (V d)) ⊆ {x : V d | t ≤ L (x - p)} := fun x hx => h x hx
  exact fun _ hx => convexHull_min hsub hc hx

private lemma full_vectorSpan {d : ℕ} {K : Set (V d)}
    (hK : (interior K).Nonempty) : vectorSpan ℝ K = ⊤ := by
  obtain ⟨x, hx⟩ := hK
  apply top_unique
  intro v _
  let f : ℝ → V d := fun t => x + t • v
  have hf : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have h0 : (0 : ℝ) ∈ f ⁻¹' interior K := by simpa [f] using hx
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.isOpen_iff.mp (isOpen_interior.preimage hf) 0 h0
  have ht : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith : 0 < δ / 2)]
    linarith
  have hy : f (δ / 2) ∈ interior K := hball ht
  have hm : f (δ / 2) - x ∈ vectorSpan ℝ K :=
    vsub_mem_vectorSpan ℝ (interior_subset hy) (interior_subset hx)
  have hm' : (δ / 2) • v ∈ vectorSpan ℝ K := by simpa [f] using hm
  have hn : δ / 2 ≠ 0 := by linarith
  have hh := (vectorSpan ℝ K).smul_mem (δ / 2)⁻¹ hm'
  rwa [smul_smul, inv_mul_cancel₀ hn, one_smul] at hh

private lemma vectorSpan_le_ker_of_zero {d : ℕ} {A : Set (V d)}
    (L : V d →ₗ[ℝ] ℝ) (p : V d) (h : ∀ x ∈ A, L (x - p) = 0) :
    vectorSpan ℝ A ≤ LinearMap.ker L := by
  unfold vectorSpan
  apply Submodule.span_le.mpr
  rintro _ ⟨x, hx, y, hy, rfl⟩
  change L (x - y) = 0
  rw [← sub_sub_sub_cancel_right x y p, map_sub, h x hx, h y hy, sub_zero]

private lemma nonzero_on_generator {d : ℕ} {S : Finset (V d)}
    {K : Set (V d)} (hS : K = convexHull ℝ (S : Set (V d)))
    (hK : (interior K).Nonempty) (L : V d →ₗ[ℝ] ℝ) (p u : V d)
    (hu : L u ≠ 0) : ∃ x ∈ S, L (x - p) ≠ 0 := by
  by_contra! h
  have hpos := lower_on_hull (S := S) L p 0 (fun x hx => (h x hx).ge)
  have hneg := lower_on_hull (S := S) (-L) p 0 (by
    intro x hx
    simp [h x hx])
  have hz : ∀ x ∈ K, L (x - p) = 0 := by
    intro x hx
    rw [hS] at hx
    have hn : 0 ≤ -L (x - p) := hneg x hx
    exact le_antisymm (neg_nonneg.mp hn) (hpos x hx)
  have hle := vectorSpan_le_ker_of_zero L p hz
  rw [full_vectorSpan hK] at hle
  exact hu (hle (show u ∈ (⊤ : Submodule ℝ (V d)) by trivial))

private lemma maximize_contacts {d : ℕ} (S : Finset (V d)) (p v : V d)
    (L₀ : V d →ₗ[ℝ] ℝ) (hv₀ : L₀ v ≠ 0)
    (h₀ : ∀ x ∈ S, 0 ≤ L₀ (x - p)) :
    ∃ L : V d →ₗ[ℝ] ℝ, L v ≠ 0 ∧ (∀ x ∈ S, 0 ≤ L (x - p)) ∧
      ∀ B : V d →ₗ[ℝ] ℝ, B v = 0 →
        (∀ x ∈ S, L (x - p) = 0 → B (x - p) = 0) →
        ∀ x ∈ S, B (x - p) ≤ 0 := by
  let C : (V d →ₗ[ℝ] ℝ) → Finset (V d) :=
    fun L => S.filter (fun x => L (x - p) = 0)
  let A := S.powerset.filter (fun s => ∃ L : V d →ₗ[ℝ] ℝ,
    L v ≠ 0 ∧ (∀ x ∈ S, 0 ≤ L (x - p)) ∧ C L = s)
  have hA : ∀ L : V d →ₗ[ℝ] ℝ, L v ≠ 0 →
      (∀ x ∈ S, 0 ≤ L (x - p)) → C L ∈ A := by
    intro L hv hL
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), L, hv, hL, rfl⟩
  obtain ⟨s, hs, hmax⟩ := A.exists_max_image Finset.card
    ⟨C L₀, hA L₀ hv₀ h₀⟩
  obtain ⟨L, hv, hL, rfl⟩ := (Finset.mem_filter.mp hs).2
  refine ⟨L, hv, hL, ?_⟩
  intro B hBv hB x hx
  by_contra! hxB
  let P := S.filter (fun z => 0 < B (z - p))
  let r : V d → ℝ := fun z => L (z - p) / B (z - p)
  obtain ⟨y, hy, hmin⟩ := P.exists_min_image r
    ⟨x, Finset.mem_filter.mpr ⟨hx, hxB⟩⟩
  obtain ⟨hyS, hyB⟩ := Finset.mem_filter.mp hy
  have hr : 0 ≤ r y := div_nonneg (hL y hyS) hyB.le
  let L' : V d →ₗ[ℝ] ℝ := L - r y • B
  have hform : ∀ z, L' z = L z - r y * B z := fun _ => rfl
  have hv' : L' v ≠ 0 := by simpa [hform, hBv] using hv
  have hL' : ∀ z ∈ S, 0 ≤ L' (z - p) := by
    intro z hz
    rw [hform, sub_nonneg]
    by_cases hb : 0 < B (z - p)
    · exact (le_div_iff₀ hb).mp (hmin z (Finset.mem_filter.mpr ⟨hz, hb⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos hr (le_of_not_gt hb)).trans (hL z hz)
  have hsub : C L ⊆ C L' := by
    intro z hz
    obtain ⟨hzS, hzL⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hzS, by simp [hform, hzL, hB z hzS hzL]⟩
  have hy' : y ∈ C L' := by
    apply Finset.mem_filter.mpr
    refine ⟨hyS, ?_⟩
    rw [hform]
    dsimp only [r]
    rw [div_mul_cancel₀ _ hyB.ne', sub_self]
  have hyne : y ∉ C L := by
    intro h
    exact hyB.ne' (hB y hyS (Finset.mem_filter.mp h).2)
  have hlt : (C L).card < (C L').card :=
    Finset.card_lt_card ⟨hsub, fun hh => hyne (hh hy')⟩
  exact (not_lt_of_ge (hmax (C L') (hA L' hv' hL'))) hlt

private lemma contact_span_eq_ker {d : ℕ} {S : Finset (V d)}
    {K : Set (V d)} (hS : K = convexHull ℝ (S : Set (V d)))
    (hK : (interior K).Nonempty) {p v : V d} (hp : p ∈ K)
    (L : V d →ₗ[ℝ] ℝ) (hv : L v ≠ 0)
    (hmax : ∀ B : V d →ₗ[ℝ] ℝ, B v = 0 →
      (∀ x ∈ S, L (x - p) = 0 → B (x - p) = 0) →
      ∀ x ∈ S, B (x - p) ≤ 0) :
    vectorSpan ℝ {x ∈ K | L (x - p) = 0} = LinearMap.ker L := by
  let F := {x ∈ K | L (x - p) = 0}
  have hpF : p ∈ F := ⟨hp, by simp⟩
  have hsub : (S : Set (V d)) ⊆ K := by
    rw [hS]
    exact subset_convexHull ℝ _
  apply le_antisymm (vectorSpan_le_ker_of_zero (A := F) L p (fun _ hx => hx.2))
  intro u hu
  change L u = 0 at hu
  by_contra hnot
  obtain ⟨A, hAu, hA⟩ := Submodule.exists_le_ker_of_notMem hnot
  let B : V d →ₗ[ℝ] ℝ := A - (A v / L v) • L
  have hform : ∀ z, B z = A z - A v / L v * L z := fun _ => rfl
  have hBv : B v = 0 := by
    rw [hform, div_mul_cancel₀ _ hv, sub_self]
  have hBu : B u ≠ 0 := by
    intro h
    have hz : A u = 0 := by simpa [hform, hu] using h
    exact hAu hz
  have hB : ∀ x ∈ S, L (x - p) = 0 → B (x - p) = 0 := by
    intro x hx hL
    have hxF : x ∈ F := ⟨hsub hx, hL⟩
    have hzero : A (x - p) = 0 := hA (vsub_mem_vectorSpan ℝ hxF hpF)
    simp [hform, hzero, hL]
  have h₁ := hmax B hBv hB
  have h₂ := hmax (-B) (by simp [hBv]) (by
    intro x hx hL
    simp [hB x hx hL])
  obtain ⟨x, hx, hne⟩ := nonzero_on_generator hS hK B p u hBu
  have hn : -B (x - p) ≤ 0 := h₂ x hx
  exact hne (le_antisymm (h₁ x hx) (neg_nonpos.mp hn))

private lemma slack_in_direction {d : ℕ} {K : Set (V d)}
    (hK : IsFullDimPolytope K) (v : V d) (hv : v ≠ 0) :
    ∃ g : V d →ᵃ[ℝ] ℝ, IsNormalizedFacetSlack K g ∧ g.linear v ≠ 0 := by
  obtain ⟨S, hS⟩ := hK.1
  have hsub : (S : Set (V d)) ⊆ K := by
    rw [hS]
    exact subset_convexHull ℝ _
  have hi : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨i, hi⟩ := hi
  let L₀ : V d →ₗ[ℝ] ℝ := LinearMap.proj i
  have hv₀ : L₀ v ≠ 0 := hi
  obtain ⟨z, hz, _⟩ := nonzero_on_generator hS hK.2 L₀ 0 v hv₀
  obtain ⟨p, hp, hmin⟩ := S.exists_min_image (fun x => L₀ x) ⟨z, hz⟩
  have h₀ : ∀ x ∈ S, 0 ≤ L₀ (x - p) := by
    intro x hx
    rw [map_sub]
    exact sub_nonneg.mpr (hmin x hx)
  obtain ⟨L, hLv, hL, hmax⟩ := maximize_contacts S p v L₀ hv₀ h₀
  have hker := contact_span_eq_ker hS hK.2 (hsub hp) L hLv hmax
  obtain ⟨q, hq, hqmax⟩ := S.exists_max_image (fun x => L (x - p)) ⟨p, hp⟩
  let M := L (q - p)
  have hM : 0 < M := by
    obtain ⟨x, hx, hne⟩ := nonzero_on_generator hS hK.2 L p v hLv
    exact (lt_of_le_of_ne (hL x hx) (Ne.symm hne)).trans_le (hqmax x hx)
  have hbounds : ∀ x ∈ K, 0 ≤ L (x - p) ∧ L (x - p) ≤ M := by
    intro x hx
    rw [hS] at hx
    refine ⟨lower_on_hull L p 0 hL x hx, ?_⟩
    have hn := lower_on_hull (S := S) (-L) p (-M) (by
      intro y hy
      change -M ≤ -L (y - p)
      exact neg_le_neg (hqmax y hy)) x hx
    exact le_of_neg_le_neg hn
  let T : V d →ₗ[ℝ] ℝ := M⁻¹ • L
  let g : V d →ᵃ[ℝ] ℝ := {
    toFun := fun x => T (x - p)
    linear := T
    map_vadd' := by
      intro x a
      change T (a + x - p) = T a + T (x - p)
      rw [add_sub_assoc, map_add] }
  have hg : ∀ x, g x = L (x - p) / M := by
    intro x
    change M⁻¹ * L (x - p) = _
    rw [div_eq_inv_mul]
  have hg0 : g p = 0 := by simp [hg]
  have hg1 : g q = 1 := by
    rw [hg]
    exact div_self hM.ne'
  have hgb : ∀ x ∈ K, 0 ≤ g x ∧ g x ≤ 1 := by
    intro x hx
    rw [hg]
    exact ⟨div_nonneg (hbounds x hx).1 hM.le, (div_le_one hM).mpr (hbounds x hx).2⟩
  have hface : {x ∈ K | g x = 0} = {x ∈ K | L (x - p) = 0} := by
    ext x
    simp [hg, div_eq_iff hM.ne']
  have hsurj : Function.Surjective L := by
    intro a
    refine ⟨(a / L v) • v, ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hLv]
  have hdim : affineDim {x ∈ K | g x = 0} + 1 = affineDim K := by
    rw [hface]
    unfold affineDim
    rw [hker, full_vectorSpan hK.2]
    have hrank := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj] at hrank
    simpa [add_comm] using hrank
  have hproper : {x ∈ K | g x = 0} ≠ K := by
    intro he
    have hm : q ∈ {x ∈ K | g x = 0} := by rw [he]; exact hsub hq
    exact zero_ne_one (hm.2.symm.trans hg1)
  have hf : IsFace K {x ∈ K | g x = 0} :=
    ⟨fun _ hx => hx.1, ⟨p, hsub hp, hg0⟩, g, fun x hx => (hgb x hx).1, rfl⟩
  refine ⟨g, ⟨hgb, ⟨p, hsub hp, hg0⟩, ⟨q, hsub hq, hg1⟩,
    hf, hproper, hdim⟩, ?_⟩
  change M⁻¹ * L v ≠ 0
  exact mul_ne_zero (inv_ne_zero hM.ne') hLv

private lemma separating_slacks {d : ℕ} (hd : 1 ≤ d)
    {K : Set (V d)} (hK : IsFullDimPolytope K) :
    ∃ g : Fin d → (V d →ᵃ[ℝ] ℝ),
      (∀ i, IsNormalizedFacetSlack K (g i)) ∧
      Function.Injective (fun x : V d => fun i => (g i).linear x) := by
  have hv₀ : (fun _ : Fin d => (1 : ℝ)) ≠ 0 := by
    intro h
    have he := congrFun h ⟨0, by omega⟩
    exact one_ne_zero he
  obtain ⟨g₀, hg₀, _⟩ := slack_in_direction hK _ hv₀
  have hstep : ∀ P : Submodule ℝ (V d),
      ∃ g : V d →ᵃ[ℝ] ℝ, IsNormalizedFacetSlack K g ∧
        (P = ⊥ ∨ Module.finrank ℝ ↥(P ⊓ LinearMap.ker g.linear) <
          Module.finrank ℝ P) := by
    intro P
    by_cases h : ∃ v ∈ P, v ≠ 0
    · obtain ⟨v, hv, hv'⟩ := h
      obtain ⟨g, hg, hgv⟩ := slack_in_direction hK v hv'
      refine ⟨g, hg, Or.inr ?_⟩
      have hlt : P ⊓ LinearMap.ker g.linear < P := by
        refine lt_of_le_not_ge inf_le_left ?_
        intro hle
        exact hgv (hle hv).2
      exact Submodule.finrank_lt_finrank_of_lt hlt
    · refine ⟨g₀, hg₀, Or.inl (bot_unique ?_)⟩
      intro v hv
      change v = 0
      by_contra hv'
      exact h ⟨v, hv, hv'⟩
  have hbuild : ∀ n : ℕ, ∀ P : Submodule ℝ (V d), Module.finrank ℝ P ≤ n →
      ∃ g : Fin n → (V d →ᵃ[ℝ] ℝ),
        (∀ i, IsNormalizedFacetSlack K (g i)) ∧
        ∀ v ∈ P, (∀ i, (g i).linear v = 0) → v = 0 := by
    intro n
    induction n with
    | zero =>
      intro P hP
      refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
      intro v hv _
      obtain ⟨g, _, h⟩ := hstep P
      rcases h with h | h
      · rw [h] at hv
        exact hv
      · omega
    | succ n ih =>
      intro P hP
      obtain ⟨g, hg, h⟩ := hstep P
      rcases h with h | h
      · refine ⟨fun _ => g, fun _ => hg, ?_⟩
        intro v hv _
        rw [h] at hv
        exact hv
      have hr : Module.finrank ℝ ↥(P ⊓ LinearMap.ker g.linear) ≤ n := by
        omega
      obtain ⟨G, hG, hsep⟩ := ih _ hr
      refine ⟨Fin.cons g G, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using hg
        · simpa using hG j
      · intro v hv hz
        apply hsep v
        · exact ⟨hv, by simpa using hz 0⟩
        · intro j
          simpa using hz j.succ
  have hdim : Module.finrank ℝ ↥(⊤ : Submodule ℝ (V d)) ≤ d := by
    simp [V, Module.finrank_pi]
  obtain ⟨g, hg, hsep⟩ := hbuild d ⊤ hdim
  refine ⟨g, hg, ?_⟩
  intro x y hxy
  apply sub_eq_zero.mp
  apply hsep (x - y) (by trivial)
  intro i
  rw [map_sub]
  exact sub_eq_zero.mpr (congrFun hxy i)

private lemma slack_lt_one {d : ℕ} {K : Set (V d)} {g : V d →ᵃ[ℝ] ℝ}
    (hg : IsNormalizedFacetSlack K g) {x : V d} (hx : x ∈ interior K) :
    g x < 1 := by
  have hle := (hg.1 x (interior_subset hx)).2
  by_contra! h
  have he : g x = 1 := le_antisymm hle h
  obtain ⟨y, _, hy⟩ := hg.2.1
  let f : ℝ → V d := fun t => x + t • (x - y)
  have hf : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have ho : IsOpen (f ⁻¹' interior K) := isOpen_interior.preimage hf
  have h0 : (0 : ℝ) ∈ f ⁻¹' interior K := by simpa [f] using hx
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp ho 0 h0
  have ht : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith : 0 < δ / 2)]
    linarith
  have hval := (hg.1 _ (interior_subset (hball ht))).2
  change g (x + (δ / 2) • (x - y)) ≤ 1 at hval
  rw [affine_add, map_smul, smul_eq_mul, affine_sub, he, hy] at hval
  linarith

private lemma rational_coordinates {d N : ℕ} {K : Set (V d)} {Y : Finset (V d)}
    (hNR : IsNRationalPolytopeOn N K Y)
    {g : V d →ᵃ[ℝ] ℝ} (hg : IsNormalizedFacetSlack K g)
    (a : V d) (ha : a ∈ diffGroup (Y : Set (V d))) :
    ∃ n : ℤ, (N : ℝ) * g.linear a = n := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast hNR.1.ne'
  unfold diffGroup at ha
  induction ha using AddSubgroup.closure_induction with
  | mem a ha =>
    obtain ⟨x, hx, y, hy, rfl⟩ := ha
    obtain ⟨m, hm⟩ := hNR.2.2 g hg x hx
    obtain ⟨n, hn⟩ := hNR.2.2 g hg y hy
    refine ⟨m - n, ?_⟩
    rw [affine_sub, hm, hn, Int.cast_sub, mul_sub,
      mul_div_cancel₀ _ hN, mul_div_cancel₀ _ hN]
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    exact ⟨m + n, by rw [map_add, mul_add, hm, hn, Int.cast_add]⟩
  | neg x _ hx =>
    obtain ⟨m, hm⟩ := hx
    exact ⟨-m, by rw [map_neg, mul_neg, hm, Int.cast_neg]⟩

private lemma rational_geometry {d N : ℕ} (hd : 1 ≤ d)
    {K : Set (V d)} {Y : Finset (V d)} (hNR : IsNRationalPolytopeOn N K Y) :
    (offsets K (diffGroup (Y : Set (V d)))).Finite ∧
    ∀ t : V d, ∀ F : Finset (V d),
      (F : Set (V d)) ⊆ openSection (interior K) (diffGroup (Y : Set (V d))) t →
      F.card ≤ N ^ d := by
  obtain ⟨g, hg, hinj⟩ := separating_slacks hd hNR.2.1
  have hN : (0 : ℝ) < N := by exact_mod_cast hNR.1
  let L : Fin d → V d →ₗ[ℝ] ℝ := fun i => (N : ℝ) • (g i).linear
  have hL : Function.Injective (fun x : V d => fun i => L i x) := by
    intro x y hxy
    apply hinj
    funext i
    apply mul_left_cancel₀ hN.ne'
    exact congrFun hxy i
  have hZ : ∀ a ∈ diffGroup (Y : Set (V d)), ∀ i, ∃ n : ℤ, L i a = n :=
    fun a ha i => rational_coordinates hNR (hg i) a ha
  refine ⟨finite_offsets_of_coordinates (body_of_rational hNR).2.1 L hL hZ, ?_⟩
  intro t F hF
  let u : F → Fin d → ℝ := fun x i => (N : ℝ) * g i x.1
  have hu : ∀ x : F, ∀ i, 0 ≤ u x i ∧ u x i < (N : ℝ) := by
    intro x i
    have hx := (hF x.2).1
    refine ⟨mul_nonneg hN.le ((hg i).1 x.1 (interior_subset hx)).1, ?_⟩
    exact (mul_lt_mul_of_pos_left (slack_lt_one (hg i) hx) hN).trans_eq (mul_one _)
  have hfloor : ∀ x : F, ∀ i, 0 ≤ ⌊u x i⌋ ∧ ⌊u x i⌋ < (N : ℤ) := by
    intro x i
    refine ⟨Int.floor_nonneg.mpr (hu x i).1, ?_⟩
    apply Int.floor_lt.mpr
    simpa using (hu x i).2
  let code : F → Fin d → Fin N := fun x i =>
    ⟨⌊u x i⌋.toNat, by have h := hfloor x i; omega⟩
  have hcode : Function.Injective code := by
    intro x y hxy
    have hsub : x.1 - y.1 ∈ diffGroup (Y : Set (V d)) := by
      have h := (diffGroup (Y : Set (V d))).sub_mem (hF x.2).2 (hF y.2).2
      simpa only [sub_sub_sub_cancel_right] using h
    apply Subtype.ext
    apply hinj
    funext i
    obtain ⟨n, hn⟩ := rational_coordinates hNR (hg i) _ hsub
    have he : ⌊u x i⌋ = ⌊u y i⌋ := by
      have hh := congrArg Fin.val (congrFun hxy i)
      change ⌊u x i⌋.toNat = ⌊u y i⌋.toNat at hh
      have hx := hfloor x i
      have hy := hfloor y i
      omega
    have hdif : u x i - u y i = (n : ℝ) := by
      dsimp [u]
      rw [← mul_sub, ← affine_sub, hn]
    have h₁ := Int.floor_le (u x i)
    have h₂ := Int.lt_floor_add_one (u x i)
    have h₃ := Int.floor_le (u y i)
    have h₄ := Int.lt_floor_add_one (u y i)
    rw [he] at h₁ h₂
    have hl : (-1 : ℝ) < (n : ℝ) := by linarith
    have hr : (n : ℝ) < 1 := by linarith
    have hl' : (-1 : ℤ) < n := by exact_mod_cast hl
    have hr' : n < (1 : ℤ) := by exact_mod_cast hr
    have hz : n = 0 := by omega
    rw [hz, Int.cast_zero, map_sub] at hn
    exact sub_eq_zero.mp ((mul_eq_zero.mp hn).resolve_left hN.ne')
  have hcard := Fintype.card_le_of_injective code hcode
  simpa [Fintype.card_fun] using hcard

private lemma recenter {d : ℕ} {U : Set (V d)} {Λ : AddSubgroup (V d)}
    {x : V d} {F : Finset (V d)}
    (hF : (F : Set (V d)) ⊆ openSection U Λ x)
    {t : V d} (ht : t ∈ F) :
    t ∈ U ∧ (F : Set (V d)) ⊆ openSection U Λ t := by
  refine ⟨(hF ht).1, ?_⟩
  intro z hz
  refine ⟨(hF hz).1, ?_⟩
  simpa only [sub_sub_sub_cancel_right] using Λ.sub_mem (hF hz).2 (hF ht).2

private lemma gap_nonneg {d : ℕ} {K : Set (V d)} {Λ : AddSubgroup (V d)}
    {Y Q : Finset (V d)} {c : ℝ}
    (hlb : ∀ t ∈ interior K, ∀ F : Finset (V d), F.Nonempty →
      (F : Set (V d)) ⊆ openSection (interior K) Λ t → c ≤ ratio Y Q F)
    {x : V d} {F : Finset (V d)}
    (hF : (F : Set (V d)) ⊆ openSection (interior K) Λ x) :
    0 ≤ gap Y Q c F := by
  by_cases hn : F.Nonempty
  · obtain ⟨t, ht⟩ := hn
    obtain ⟨htU, hsub⟩ := recenter hF ht
    have hp : (0 : ℝ) < F.card := by exact_mod_cast Finset.card_pos.mpr ⟨t, ht⟩
    exact sub_nonneg.mpr ((le_div_iff₀ hp).mp (hlb t htU F ⟨t, ht⟩ hsub))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    simp [gap]

private lemma card_sum_mono {d : ℕ} {Y Q : Finset (V d)} (hQY : Q ⊆ Y)
    (F : Finset (V d)) : (F + Q).card ≤ (F + Y).card := by
  apply Finset.card_le_card
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
  exact Finset.mem_add.mpr ⟨x, hx, y, hQY hy, rfl⟩

private lemma card_sum_bound {d : ℕ} (F Y : Finset (V d)) :
    (F + Y).card ≤ F.card * Y.card := by
  have he : F + Y = (F ×ˢ Y).image (fun p => p.1 + p.2) := by
    ext z
    simp only [Finset.mem_add, Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨x, hx, y, hy, h⟩
      exact ⟨(x, y), ⟨hx, hy⟩, h⟩
    · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, h⟩
      exact ⟨x, hx, y, hy, h⟩
  rw [he]
  exact Finset.card_image_le.trans (le_of_eq (Finset.card_product _ _))

private lemma reduce_fraction (m n : ℕ) (hn : 0 < n) :
    ∃ p q : ℕ, 1 ≤ q ∧ q ≤ n ∧ Nat.Coprime p q ∧
      (m : ℝ) / (n : ℝ) = (p : ℝ) / (q : ℝ) := by
  let g := Nat.gcd m n
  have hg : 0 < g := Nat.gcd_pos_of_pos_right m hn
  have hm : m / g * g = m := Nat.div_mul_cancel (Nat.gcd_dvd_left m n)
  have hn' : n / g * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_right m n)
  have hq : 0 < n / g := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, zero_mul] at hn'
    exact hn.ne' hn'.symm
  refine ⟨m / g, n / g, hq, Nat.div_le_self _ _,
    Nat.coprime_div_gcd_div_gcd hg, ?_⟩
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hqR : ((n / g : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  apply (div_eq_div_iff hnR hqR).mpr
  have hmR : ((m / g : ℕ) : ℝ) * (g : ℝ) = m := by exact_mod_cast hm
  have hnR' : ((n / g : ℕ) : ℝ) * (g : ℝ) = n := by exact_mod_cast hn'
  calc
    (m : ℝ) * ((n / g : ℕ) : ℝ) =
        (((m / g : ℕ) : ℝ) * (g : ℝ)) * ((n / g : ℕ) : ℝ) := by rw [hmR]
    _ = ((m / g : ℕ) : ℝ) * (((n / g : ℕ) : ℝ) * (g : ℝ)) := by ring
    _ = ((m / g : ℕ) : ℝ) * (n : ℝ) := by rw [hnR']

private lemma finite_min_ratio {d M : ℕ} {K : Set (V d)} {Λ : AddSubgroup (V d)}
    {Y Q : Finset (V d)} (hQY : Q ⊆ Y) (hU : (interior K).Nonempty)
    (hbound : ∀ t : V d, ∀ F : Finset (V d),
      (F : Set (V d)) ⊆ openSection (interior K) Λ t → F.card ≤ M) :
    ∃ p q : ℕ, 1 ≤ q ∧ q ≤ M ∧ Nat.Coprime p q ∧
      (∀ t ∈ interior K, ∀ F : Finset (V d), F.Nonempty →
        (F : Set (V d)) ⊆ openSection (interior K) Λ t →
        (p : ℝ) / (q : ℝ) ≤ ratio Y Q F) ∧
      (∃ t ∈ interior K, ∃ F : Finset (V d), F.Nonempty ∧
        (F : Set (V d)) ⊆ openSection (interior K) Λ t ∧
        ratio Y Q F = (p : ℝ) / (q : ℝ)) := by
  let A : Set ℝ := {a | ∃ t ∈ interior K, ∃ F : Finset (V d), F.Nonempty ∧
    (F : Set (V d)) ⊆ openSection (interior K) Λ t ∧ ratio Y Q F = a}
  have hA : A.Nonempty := by
    obtain ⟨t, ht⟩ := hU
    refine ⟨ratio Y Q {t}, t, ht, {t}, Finset.singleton_nonempty _, ?_, rfl⟩
    intro x hx
    have he : x = t := by simpa using hx
    subst x
    exact ⟨ht, by simp⟩
  let R := (Finset.range (M * Y.card + 1)) ×ˢ (Finset.range (M + 1))
  let f : ℕ × ℕ → ℝ := fun x => (x.1 : ℝ) / (x.2 : ℝ)
  have hfin : A.Finite := by
    apply (R.finite_toSet.image f).subset
    rintro a ⟨t, ht, F, hn, hF, rfl⟩
    refine ⟨((F + Y).card - (F + Q).card, F.card), ?_, ?_⟩
    · have hcard := hbound t F hF
      have hc := (card_sum_bound F Y).trans (Nat.mul_le_mul_right Y.card hcard)
      change _ ∈ R
      simp only [R, Finset.mem_product, Finset.mem_range]
      omega
    · simp only [f, ratio, Nat.cast_sub (card_sum_mono hQY F)]
  have hnA : hfin.toFinset.Nonempty := by
    obtain ⟨a, ha⟩ := hA
    exact ⟨a, by simpa using ha⟩
  let a := hfin.toFinset.min' hnA
  have ha : a ∈ A := by
    simpa only [Set.Finite.mem_toFinset] using
      (Finset.min'_mem hfin.toFinset hnA)
  have hmin : ∀ ⦃b : ℝ⦄, b ∈ A → a ≤ b := by
    intro b hb
    exact Finset.min'_le _ _ (by simpa using hb)
  obtain ⟨t, ht, F, hn, hF, hFa⟩ := ha
  obtain ⟨p, q, hq, hqF, hcop, he⟩ :=
    reduce_fraction ((F + Y).card - (F + Q).card) F.card (Finset.card_pos.mpr hn)
  rw [Nat.cast_sub (card_sum_mono hQY F)] at he
  have he' : ratio Y Q F = (p : ℝ) / (q : ℝ) := he
  refine ⟨p, q, hq, hqF.trans (hbound t F hF), hcop, ?_, t, ht, F, hn, hF, he'⟩
  intro u hu G hG hsub
  rw [← he', hFa]
  exact hmin ⟨u, hu, G, hG, hsub, rfl⟩

private noncomputable def atomCount {d : ℕ} (F : Finset (V d)) : Measure (V d) :=
  ∑ x ∈ F, Measure.dirac x

private lemma atomCount_apply {d : ℕ} (F : Finset (V d)) (A : Set (V d))
    (hA : MeasurableSet A) :
    atomCount F A = ∑ x ∈ F, if x ∈ A then (1 : ℝ≥0∞) else 0 := by
  induction F using Finset.induction_on with
  | empty => simp [atomCount]
  | @insert x F hx ih =>
    unfold atomCount at *
    rw [Finset.sum_insert hx, Measure.add_apply, ih, Finset.sum_insert hx,
      Measure.dirac_apply' _ hA]
    simp [Set.indicator]

private lemma atomCount_univ {d : ℕ} (F : Finset (V d)) :
    atomCount F Set.univ = (F.card : ℝ≥0∞) := by
  rw [atomCount_apply _ _ MeasurableSet.univ]
  simp

private lemma atomCount_singleton {d : ℕ} {F : Finset (V d)} {x : V d}
    (hx : x ∈ F) : atomCount F {x} = 1 := by
  rw [atomCount_apply _ _ (measurableSet_singleton _)]
  simp [hx]

private lemma atomCount_translate_le {d : ℕ} (F Y : Finset (V d))
    {y : V d} (hy : y ∈ Y) (A : Set (V d)) (hA : MeasurableSet A) :
    atomCount F ((fun x => x + y) ⁻¹' A) ≤ atomCount (F + Y) A := by
  have hm : Measurable (fun x : V d => x + y) :=
    (continuous_id.add continuous_const).measurable
  rw [atomCount_apply _ _ (hA.preimage hm), atomCount_apply _ _ hA]
  let G := F.image (fun x => x + y)
  have hG : G ⊆ F + Y := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_add.mpr ⟨x, hx, y, hy, rfl⟩
  have hi : Set.InjOn (fun x : V d => x + y) (F : Set (V d)) :=
    fun _ _ _ _ h => add_right_cancel h
  calc
    _ = ∑ z ∈ G, if z ∈ A then (1 : ℝ≥0∞) else 0 := by
      rw [Finset.sum_image hi]
      rfl
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hG (fun _ _ _ => bot_le)

private lemma sum_singletons_le {d : ℕ} (ν : Measure (V d)) (F : Finset (V d))
    (A : Set (V d)) (hFA : (F : Set (V d)) ⊆ A) :
    (∑ x ∈ F, ν {x}) ≤ ν A := by
  have he : (∑ x ∈ F, ν {x}) = ν (F : Set (V d)) := by
    clear hFA
    induction F using Finset.induction_on with
    | empty => simp
    | @insert x F hx ih =>
      rw [Finset.sum_insert hx, ih, Finset.coe_insert, ← Set.singleton_union]
      rw [measure_union (by simp [hx]) F.finite_toSet.measurableSet]
  rw [he]
  exact measure_mono hFA

private lemma translate_envelope_atomic {d : ℕ} (F Y : Finset (V d)) :
    translateEnvelope (uniformAtomicMeasure F) (Y : Set (V d)) =
      ((F + Y).card : ℝ) / (F.card : ℝ) := by
  let w : ℝ≥0∞ := (F.card : ℝ≥0∞)⁻¹
  let μ := uniformAtomicMeasure F
  let A : Set ℝ≥0∞ := {r | ∃ ν : Measure (V d),
    (∀ y ∈ (Y : Set (V d)), translateMeasure μ y ≤ ν) ∧ ν Set.univ = r}
  have hu : sInf A ≤ w * ((F + Y).card : ℝ≥0∞) := by
    apply sInf_le
    refine ⟨w • atomCount (F + Y), ?_, ?_⟩
    · intro y hy
      apply Measure.le_iff.mpr
      intro B hB
      have hm : Measurable (fun x : V d => x + y) :=
        (continuous_id.add continuous_const).measurable
      rw [translateMeasure, Measure.map_apply hm hB]
      change (w • atomCount F) _ ≤ (w • atomCount (F + Y)) _
      rw [Measure.smul_apply, Measure.smul_apply]
      exact mul_le_mul_right (atomCount_translate_le F Y hy B hB) w
    · rw [Measure.smul_apply, atomCount_univ]
      rfl
  have hl : w * ((F + Y).card : ℝ≥0∞) ≤ sInf A := by
    apply le_sInf
    rintro r ⟨ν, hν, rfl⟩
    calc
      _ = ∑ _z ∈ F + Y, w := by simp [mul_comm]
      _ ≤ ∑ z ∈ F + Y, ν {z} := by
        apply Finset.sum_le_sum
        intro z hz
        obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
        have hm : Measurable (fun t : V d => t + y) :=
          (continuous_id.add continuous_const).measurable
        have he : (fun t : V d => t + y) ⁻¹' {x + y} = {x} := by
          ext t
          simp
        have hle := hν y hy {x + y}
        rw [translateMeasure, Measure.map_apply hm (measurableSet_singleton _), he] at hle
        change (w • atomCount F) {x} ≤ _ at hle
        rwa [Measure.smul_apply, atomCount_singleton hx, smul_eq_mul, mul_one] at hle
      _ ≤ ν Set.univ := sum_singletons_le ν _ _ (Set.subset_univ _)
  change (sInf A).toReal = _
  rw [le_antisymm hu hl]
  simp [w, ENNReal.toReal_mul, div_eq_mul_inv, mul_comm]

/-- **Theorem 1.3(b):** Minimum ratio `c = p / q` and finite atomic attainment on `N`-rational
polytopes. -/
theorem theorem_1_3_b_proof {d N : ℕ} (hd : 1 ≤ d)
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
  have hK := body_of_rational hNR
  obtain ⟨hfin, hbound⟩ := rational_geometry hd hNR
  obtain ⟨p, q, hq, hqM, hcop, hlb, hatt⟩ :=
    finite_min_ratio hQY hK.2.2 hbound
  refine ⟨p, q, hq, hqM, hcop, hlb, hatt, ?_, ?_⟩
  · intro μ hμ hμU
    letI : IsProbabilityMeasure μ := hμ
    obtain ⟨σ, _, _, F, hF, hg, _⟩ :=
      finite_coset_layers hK hQY hYne hfin (diff_coset hYne)
        (D := Set.univ) (Or.inl rfl) μ hμU
    apply sub_nonneg.mp
    exact average_nonneg (hg ((p : ℝ) / q))
      (fun x hx l hl => gap_nonneg hlb (hF x hx l hl)) MeasurableSet.univ
  · intro t ht F hn hF he
    rw [translate_envelope_atomic, translate_envelope_atomic, ← sub_div]
    exact he

private def patch {d : ℕ} (K : Set (V d)) (Λ : AddSubgroup (V d))
    (Y Q : Finset (V d)) (c : ℝ) (O : Set (V d)) : Prop :=
  IsOpen O ∧ O.Nonempty ∧ O ⊆ interior K ∧
  ∀ t ∈ O, ∀ F : Finset (V d),
    (F : Set (V d)) ⊆ openSection (interior K) Λ t → t ∈ F →
    c * (F.card : ℝ) < ((F + Y).card : ℝ) - ((F + Q).card : ℝ)

private noncomputable def shift {d : ℕ} (a : V d) (F : Finset (V d)) : Finset (V d) :=
  F.image (fun x => x + a)

private lemma mem_shift {d : ℕ} {a z : V d} {F : Finset (V d)} :
    z ∈ shift a F ↔ z - a ∈ F := by
  unfold shift
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro hz
    exact ⟨z - a, hz, sub_add_cancel _ _⟩

private lemma card_shift {d : ℕ} (a : V d) (F : Finset (V d)) :
    (shift a F).card = F.card := by
  apply Finset.card_image_of_injective
  intro x y h
  exact add_right_cancel h

private lemma shift_add {d : ℕ} (a : V d) (F Y : Finset (V d)) :
    shift a F + Y = shift a (F + Y) := by
  ext z
  constructor
  · intro hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    apply Finset.mem_image.mpr
    exact ⟨u + y, Finset.mem_add.mpr ⟨u, hu, y, hy, rfl⟩, by abel⟩
  · intro hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨u, hu, y, hy, rfl⟩ := Finset.mem_add.mp hx
    exact Finset.mem_add.mpr
      ⟨u + a, Finset.mem_image.mpr ⟨u, hu, rfl⟩, y, hy, by abel⟩

private lemma gap_shift {d : ℕ} (a : V d) (F Y Q : Finset (V d)) (c : ℝ) :
    gap Y Q c (shift a F) = gap Y Q c F := by
  simp only [gap, shift_add, card_shift]

private lemma regular_point {d : ℕ} {K : Set (V d)} (hK : IsConvexBody K)
    {Λ : AddSubgroup (V d)} (hfin : (offsets K Λ).Finite)
    {O : Set (V d)} (ho : IsOpen O) (hne : O.Nonempty) (hOU : O ⊆ interior K) :
    ∃ t ∈ O, openSection (frontier K) Λ t = ∅ := by
  have haux : ∀ S : Set (V d), S.Finite →
      ∀ W : Set (V d), IsOpen W → W.Nonempty →
      ∃ t ∈ W, ∀ a ∈ S, t + a ∉ frontier K := by
    intro S hS
    induction S, hS using Set.Finite.induction_on with
    | empty =>
      intro W _ hW
      obtain ⟨t, ht⟩ := hW
      exact ⟨t, ht, by simp⟩
    | @insert a S _ _ ih =>
      intro W hW hn
      let f : V d → V d := fun x => x + a
      have hf : Continuous f := continuous_id.add continuous_const
      by_cases hs : W ⊆ f ⁻¹' K
      · obtain ⟨t, ht, htS⟩ := ih W hW hn
        refine ⟨t, ht, ?_⟩
        intro b hb
        rcases Set.mem_insert_iff.mp hb with rfl | hb
        · have hint : t + b ∈ interior K := by
            let g : V d → V d := fun z => z - b
            have hg : Continuous g := continuous_id.sub continuous_const
            apply mem_interior_iff_mem_nhds.mpr
            apply Filter.mem_of_superset
              ((hW.preimage hg).mem_nhds (show t + b ∈ g ⁻¹' W by simpa [g] using ht))
            intro z hz
            have hh := hs hz
            change z - b + b ∈ K at hh
            simpa using hh
          exact fun h => h.2 hint
        · exact htS b hb
      · obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp hs
        have hopen : IsOpen (W ∩ (f ⁻¹' K)ᶜ) :=
          hW.inter (hK.2.1.isClosed.preimage hf).isOpen_compl
        obtain ⟨t, ht, htS⟩ := ih _ hopen ⟨x, hx, hx'⟩
        refine ⟨t, ht.1, ?_⟩
        intro b hb
        rcases Set.mem_insert_iff.mp hb with rfl | hb
        · intro h
          apply ht.2
          exact hK.2.1.isClosed.closure_subset h.1
        · exact htS b hb
  obtain ⟨t, ht, havoid⟩ := haux _ hfin O ho hne
  refine ⟨t, ht, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  intro z hz
  have hzK := hK.2.1.isClosed.closure_subset hz.1.1
  have ha : z - t ∈ offsets K Λ :=
    ⟨hz.2, t, interior_subset (hOU ht), by simpa [add_comm] using hzK⟩
  apply havoid (z - t) ha
  simpa [add_comm] using hz.1

private lemma stable_neighborhood {d : ℕ} {K : Set (V d)} (hK : IsConvexBody K)
    {Λ : AddSubgroup (V d)} (hfin : (offsets K Λ).Finite) (v : V d) :
    ∃ W : Set (V d), IsOpen W ∧ v ∈ W ∧
      ∀ x ∈ W, ∀ a ∈ offsets K Λ,
        (v + a ∈ interior K → x + a ∈ interior K) ∧
        (v + a ∉ K → x + a ∉ K) := by
  have haux : ∀ S : Set (V d), S.Finite →
      ∃ W : Set (V d), IsOpen W ∧ v ∈ W ∧
        ∀ x ∈ W, ∀ a ∈ S,
          (v + a ∈ interior K → x + a ∈ interior K) ∧
          (v + a ∉ K → x + a ∉ K) := by
    intro S hS
    induction S, hS using Set.Finite.induction_on with
    | empty => exact ⟨Set.univ, isOpen_univ, Set.mem_univ _, by simp⟩
    | @insert a S _ _ ih =>
      obtain ⟨W, ho, hv, hw⟩ := ih
      let f : V d → V d := fun x => x + a
      have hf : Continuous f := continuous_id.add continuous_const
      have hlocal : ∃ B : Set (V d), IsOpen B ∧ v ∈ B ∧
          ∀ x ∈ B, (v + a ∈ interior K → x + a ∈ interior K) ∧
            (v + a ∉ K → x + a ∉ K) := by
        by_cases h₁ : v + a ∈ interior K
        · refine ⟨f ⁻¹' interior K, isOpen_interior.preimage hf, h₁, ?_⟩
          intro x hx
          exact ⟨fun _ => hx, fun h => False.elim (h (interior_subset h₁))⟩
        · by_cases h₂ : v + a ∈ K
          · exact ⟨Set.univ, isOpen_univ, Set.mem_univ _,
              fun _ _ => ⟨fun h => False.elim (h₁ h), fun h => False.elim (h h₂)⟩⟩
          · exact ⟨f ⁻¹' Kᶜ, hK.2.1.isClosed.isOpen_compl.preimage hf, h₂,
              fun _ hx => ⟨fun h => False.elim (h₁ h), fun _ => hx⟩⟩
      obtain ⟨B, hB, hvB, hb⟩ := hlocal
      refine ⟨W ∩ B, ho.inter hB, ⟨hv, hvB⟩, ?_⟩
      intro x hx b hbs
      rcases Set.mem_insert_iff.mp hbs with rfl | hbs
      · exact hb x hx.2
      · exact hw x hx.1 b hbs
  exact haux _ hfin

private lemma stable_sections {d : ℕ} {K : Set (V d)} (hK : IsConvexBody K)
    {Λ : AddSubgroup (V d)} (hfin : (offsets K Λ).Finite)
    {v : V d} (hv : v ∈ interior K) (hreg : openSection (frontier K) Λ v = ∅) :
    ∃ O : Set (V d), IsOpen O ∧ v ∈ O ∧ O ⊆ interior K ∧
      ∀ t ∈ O, ∀ a ∈ Λ, (t + a ∈ interior K ↔ v + a ∈ interior K) := by
  obtain ⟨W, hW, hvW, hw⟩ := stable_neighborhood hK hfin v
  refine ⟨W ∩ interior K, hW.inter isOpen_interior, ⟨hvW, hv⟩,
    Set.inter_subset_right, ?_⟩
  intro t ht a ha
  constructor
  · intro hta
    have hoff : a ∈ offsets K Λ :=
      ⟨ha, t, interior_subset ht.2, interior_subset hta⟩
    have hva : v + a ∈ K := by
      by_contra h
      exact (hw t ht.1 a hoff).2 h (interior_subset hta)
    by_contra h
    have hm : v + a ∈ openSection (frontier K) Λ v :=
      ⟨⟨subset_closure hva, h⟩, by simpa using ha⟩
    rw [hreg] at hm
    exact hm
  · intro hva
    have hoff : a ∈ offsets K Λ :=
      ⟨ha, v, interior_subset hv, interior_subset hva⟩
    exact (hw t ht.1 a hoff).1 hva

private lemma shift_to_center {d : ℕ} {K : Set (V d)} {Λ : AddSubgroup (V d)}
    {t v : V d}
    (hs : ∀ a ∈ Λ, (t + a ∈ interior K ↔ v + a ∈ interior K))
    {F : Finset (V d)} (hF : (F : Set (V d)) ⊆ openSection (interior K) Λ t) :
    (shift (v - t) F : Set (V d)) ⊆ openSection (interior K) Λ v := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
  have h := hF hx
  have he : x + (v - t) = v + (x - t) := by abel
  rw [he]
  exact ⟨(hs _ h.2).mp (by simpa [add_comm] using h.1), by simpa using h.2⟩

private lemma shift_full_to_center {d : ℕ} {K : Set (V d)} {Λ : AddSubgroup (V d)}
    {t v : V d}
    (hs : ∀ a ∈ Λ, (t + a ∈ interior K ↔ v + a ∈ interior K))
    {F : Finset (V d)} (hF : (F : Set (V d)) = openSection (interior K) Λ t) :
    (shift (v - t) F : Set (V d)) = openSection (interior K) Λ v := by
  apply Set.Subset.antisymm (shift_to_center hs hF.subset)
  intro z hz
  apply mem_shift.mpr
  change z - (v - t) ∈ (F : Set (V d))
  rw [hF]
  have he : z - (v - t) = t + (z - v) := by abel
  rw [he]
  exact ⟨(hs _ hz.2).mpr (by simpa [add_comm] using hz.1), by simpa using hz.2⟩

private lemma patch_iff_regular {d : ℕ} {K : Set (V d)} (hK : IsConvexBody K)
    {Λ : AddSubgroup (V d)} (hfin : (offsets K Λ).Finite)
    (Y Q : Finset (V d)) (c : ℝ) :
    (∃ O, patch K Λ Y Q c O) ↔
      ∃ v ∈ interior K, openSection (frontier K) Λ v = ∅ ∧
        ∀ F : Finset (V d), (F : Set (V d)) ⊆ openSection (interior K) Λ v →
          v ∈ F → c * (F.card : ℝ) < ((F + Y).card : ℝ) - ((F + Q).card : ℝ) := by
  constructor
  · rintro ⟨O, ho, hn, hU, hpatch⟩
    obtain ⟨v, hv, hreg⟩ := regular_point hK hfin ho hn hU
    exact ⟨v, hU hv, hreg, hpatch v hv⟩
  · rintro ⟨v, hv, hreg, hstrict⟩
    obtain ⟨O, ho, hvO, hU, hs⟩ := stable_sections hK hfin hv hreg
    refine ⟨O, ho, ⟨v, hvO⟩, hU, ?_⟩
    intro t ht F hF hmem
    have hvF : v ∈ shift (v - t) F := by
      rw [mem_shift]
      simpa using hmem
    have h := hstrict _ (shift_to_center (hs t ht) hF) hvF
    simpa only [shift_add, card_shift] using h

private lemma integer_gap {p q a b n : ℕ} (hq : 1 ≤ q)
    (h : (p : ℝ) / (q : ℝ) * (n : ℝ) < (a : ℝ) - (b : ℝ)) :
    1 / (q : ℝ) ≤ (a : ℝ) - (b : ℝ) - (p : ℝ) / (q : ℝ) * (n : ℝ) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have h' : (p : ℝ) * n < ((a : ℝ) - b) * q := by
    rw [div_mul_eq_mul_div] at h
    exact (div_lt_iff₀ hqR).mp h
  have h'' : (p : ℝ) * n + (b : ℝ) * q < (a : ℝ) * q := by
    linarith
  have hnat : p * n + b * q < a * q := by exact_mod_cast h''
  have hnat' : p * n + b * q + 1 ≤ a * q := by omega
  have hr : (p : ℝ) * n + (b : ℝ) * q + 1 ≤ (a : ℝ) * q := by
    exact_mod_cast hnat'
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hqR).mpr
  rw [sub_mul, div_mul_cancel₀ _ hqR.ne']
  linarith

private lemma hitCount_bound {d : ℕ} (O : Set (V d)) (F : Finset (V d)) :
    hitCount O F ≤ (F.card : ℝ) := by
  have h : ((F : Set (V d)) ∩ O).ncard ≤ F.card := by
    simpa using Set.ncard_le_ncard (Set.inter_subset_left (s := (F : Set (V d))) (t := O))
      F.finite_toSet
  unfold hitCount
  exact_mod_cast h

private lemma pointwise_patch_gain {d N p q : ℕ}
    {K : Set (V d)} {Λ : AddSubgroup (V d)} {Y Q : Finset (V d)}
    (hq : 1 ≤ q) (hN : 0 < N)
    (hbound : ∀ t : V d, ∀ F : Finset (V d),
      (F : Set (V d)) ⊆ openSection (interior K) Λ t → F.card ≤ N ^ d)
    (hlb : ∀ t ∈ interior K, ∀ F : Finset (V d), F.Nonempty →
      (F : Set (V d)) ⊆ openSection (interior K) Λ t →
      (p : ℝ) / (q : ℝ) ≤ ratio Y Q F)
    {O : Set (V d)} (ho : patch K Λ Y Q ((p : ℝ) / q) O)
    {x : V d} {F : Finset (V d)}
    (hF : (F : Set (V d)) ⊆ openSection (interior K) Λ x) :
    ((q : ℝ) * (N : ℝ) ^ d)⁻¹ * hitCount O F ≤ gap Y Q ((p : ℝ) / q) F := by
  by_cases hhit : ((F : Set (V d)) ∩ O).Nonempty
  · obtain ⟨t, ht, htO⟩ := hhit
    have hs := ho.2.2.2 t htO F (recenter hF ht).2 ht
    have hgap := integer_gap hq hs
    have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    have hcard : (F.card : ℝ) ≤ (N : ℝ) ^ d := by exact_mod_cast hbound x F hF
    calc
      _ ≤ ((q : ℝ) * (N : ℝ) ^ d)⁻¹ * (N : ℝ) ^ d :=
        mul_le_mul_of_nonneg_left ((hitCount_bound O F).trans hcard) (by positivity)
      _ = 1 / (q : ℝ) := by
        rw [mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity : (N : ℝ) ^ d ≠ 0),
          mul_one, one_div]
      _ ≤ _ := hgap
  · have he := Set.not_nonempty_iff_eq_empty.mp hhit
    have hz : hitCount O F = 0 := by simp [hitCount, he]
    rw [hz, mul_zero]
    exact gap_nonneg hlb hF

private lemma patch_gain {d N p q : ℕ}
    {K : Set (V d)} {Y Q : Finset (V d)}
    (hK : IsConvexBody K) (hQY : Q ⊆ Y) (hYne : Y.Nonempty)
    (hfin : (offsets K (diffGroup (Y : Set (V d)))).Finite)
    (hq : 1 ≤ q) (hN : 0 < N)
    (hbound : ∀ t : V d, ∀ F : Finset (V d),
      (F : Set (V d)) ⊆ openSection (interior K) (diffGroup (Y : Set (V d))) t →
      F.card ≤ N ^ d)
    (hlb : ∀ t ∈ interior K, ∀ F : Finset (V d), F.Nonempty →
      (F : Set (V d)) ⊆ openSection (interior K) (diffGroup (Y : Set (V d))) t →
      (p : ℝ) / (q : ℝ) ≤ ratio Y Q F)
    {O : Set (V d)}
    (ho : patch K (diffGroup (Y : Set (V d))) Y Q ((p : ℝ) / q) O)
    (μ : Measure (V d)) [IsProbabilityMeasure μ] (hμ : μ (interior K) = 1) :
    (p : ℝ) / q + μ.real O / ((q : ℝ) * (N : ℝ) ^ d) ≤
      translateEnvelope μ (Y : Set (V d)) - translateEnvelope μ (Q : Set (V d)) := by
  obtain ⟨σ, _, _, F, hF, hg, hO, _⟩ :=
    finite_coset_layers hK hQY hYne hfin (diff_coset hYne)
      (D := Set.univ) (Or.inl rfl) μ hμ
  have h := average_mono_mul (hO O ho.1.measurableSet ho.2.2.1)
    (hg ((p : ℝ) / q)) ((q : ℝ) * (N : ℝ) ^ d)⁻¹ MeasurableSet.univ
    (fun x hx l hl => pointwise_patch_gain hq hN hbound hlb ho (hF x hx l hl))
  rw [div_eq_inv_mul (μ.real O)]
  linarith

private lemma optimal_in_open {d : ℕ}
    {K : Set (V d)} {Λ : AddSubgroup (V d)} {Y Q : Finset (V d)} {c : ℝ}
    (hlb : ∀ t ∈ interior K, ∀ F : Finset (V d), F.Nonempty →
      (F : Set (V d)) ⊆ openSection (interior K) Λ t → c ≤ ratio Y Q F)
    (hno : ¬ ∃ O, patch K Λ Y Q c O)
    {W : Set (V d)} (ho : IsOpen W) (hn : W.Nonempty) (hU : W ⊆ interior K) :
    ∃ t ∈ W, ∃ F : Finset (V d), t ∈ F ∧
      (F : Set (V d)) ⊆ openSection (interior K) Λ t ∧ ratio Y Q F = c := by
  by_contra h
  apply hno
  refine ⟨W, ho, hn, hU, ?_⟩
  intro t ht F hF hmem
  have hp : (0 : ℝ) < F.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨t, hmem⟩
  have hle := hlb t (hU ht) F ⟨t, hmem⟩ hF
  have hne : ratio Y Q F ≠ c := fun he => h ⟨t, ht, F, hmem, hF, he⟩
  exact (lt_div_iff₀ hp).mp (lt_of_le_of_ne hle (Ne.symm hne))

private lemma dense_optimal_sequence {d : ℕ} (hd : 1 ≤ d)
    {K : Set (V d)} {Λ : AddSubgroup (V d)} {Y Q : Finset (V d)} {c : ℝ}
    (hK : IsConvexBody K) (hfin : (offsets K Λ).Finite)
    (hlb : ∀ t ∈ interior K, ∀ F : Finset (V d), F.Nonempty →
      (F : Set (V d)) ⊆ openSection (interior K) Λ t → c ≤ ratio Y Q F)
    (hno : ¬ ∃ O, patch K Λ Y Q c O) :
    ∃ F : ℕ → Finset (V d),
      (∀ n, (F n).Nonempty ∧ (F n : Set (V d)) ⊆ interior K ∧ ratio Y Q (F n) = c) ∧
      (∀ i j, i ≠ j → Disjoint (F i + Y) (F j + Y)) ∧
      (∀ W : Set (V d), IsOpen W → (W ∩ K).Nonempty →
        ∃ n, ((F n : Set (V d)) ∩ W).Nonempty) := by
  letI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨B, hB⟩ := TopologicalSpace.exists_seq_basis (V d)
  let W : ℕ → Set (V d) := fun n =>
    if (B n ∩ interior K).Nonempty then B n ∩ interior K else interior K
  have hW : ∀ n, IsOpen (W n) ∧ (W n).Nonempty ∧ W n ⊆ interior K := by
    intro n
    have hop := hB.isOpen (Set.mem_range_self n)
    by_cases h : (B n ∩ interior K).Nonempty
    · rw [show W n = B n ∩ interior K by simp [W, h]]
      exact ⟨hop.inter isOpen_interior, h, Set.inter_subset_right⟩
    · rw [show W n = interior K by simp [W, h]]
      exact ⟨isOpen_interior, hK.2.2, Set.Subset.rfl⟩
  have hchoose : ∀ n (E : Finset (V d)), ∃ F : Finset (V d),
      F.Nonempty ∧ (F : Set (V d)) ⊆ interior K ∧ ratio Y Q F = c ∧
      ((F : Set (V d)) ∩ W n).Nonempty ∧ Disjoint (F + Y) E := by
    intro n E
    let A := hfin.toFinset
    let bad := ((E ×ˢ Y) ×ˢ A).image (fun p => p.1.1 - p.1.2 - p.2)
    have hne : (W n \ (bad : Set (V d))).Nonempty := by
      by_contra h
      have hsub : W n ⊆ (bad : Set (V d)) := by
        intro x hx
        by_contra hbad
        exact h ⟨x, hx, hbad⟩
      have hz := bad.finite_toSet.countable.measure_zero (volume : Measure (V d))
      have hp := (hW n).1.measure_pos (volume : Measure (V d)) (hW n).2.1
      exact hp.ne' (measure_mono_null hsub hz)
    have hopen := (hW n).1.sdiff bad.finite_toSet.isClosed
    obtain ⟨t, ht, F, htF, hF, he⟩ :=
      optimal_in_open hlb hno hopen hne
        (fun _ hx => (hW n).2.2 hx.1)
    refine ⟨F, ⟨t, htF⟩, fun x hx => (hF hx).1, he, ⟨t, htF, ht.1⟩, ?_⟩
    apply Finset.disjoint_left.mpr
    intro z hz hE
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
    have ha : x - t ∈ offsets K Λ :=
      ⟨(hF hx).2, t, interior_subset ((hW n).2.2 ht.1),
        by simpa [add_comm] using interior_subset (hF hx).1⟩
    have ha' : x - t ∈ A := by simpa [A] using ha
    apply ht.2
    exact Finset.mem_image.mpr
      ⟨((x + y, y), x - t), Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨hE, hy⟩, ha'⟩, by dsimp; abel⟩
  choose G hG using hchoose
  let E : ℕ → Finset (V d) := Nat.rec ∅ (fun n e => e ∪ (G n e + Y))
  let F : ℕ → Finset (V d) := fun n => G n (E n)
  have hstep : ∀ n, E (n + 1) = E n ∪ (F n + Y) := fun _ => rfl
  have hmono : Monotone E := by
    apply monotone_nat_of_le_succ
    intro n
    rw [hstep]
    exact Finset.subset_union_left
  have hdis : ∀ i j, i < j → Disjoint (F i + Y) (F j + Y) := by
    intro i j hij
    have hi : F i + Y ⊆ E (i + 1) := by
      rw [hstep]
      exact Finset.subset_union_right
    have hsub : F i + Y ⊆ E j := hi.trans (hmono hij)
    exact Disjoint.mono_left hsub (hG j (E j)).2.2.2.2.symm
  refine ⟨F, fun n => ⟨(hG n (E n)).1, (hG n (E n)).2.1,
    (hG n (E n)).2.2.1⟩, ?_, ?_⟩
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hdis i j h
    · exact (hdis j i h).symm
  · intro O ho hn
    obtain ⟨x, hx, hxK⟩ := hn
    have hcl : x ∈ closure (interior K) := by
      rw [hK.1.closure_interior_eq_closure_of_nonempty_interior hK.2.2]
      exact subset_closure hxK
    obtain ⟨z, hzO, hzU⟩ := mem_closure_iff.mp hcl O ho hx
    obtain ⟨S, ⟨n, rfl⟩, hz, hsub⟩ :=
      hB.exists_subset_of_mem_open (show z ∈ O ∩ interior K from ⟨hzO, hzU⟩)
        (ho.inter isOpen_interior)
    have hnB : (B n ∩ interior K).Nonempty := ⟨z, hz, hzU⟩
    obtain ⟨t, htF, htW⟩ := (hG n (E n)).2.2.2.1
    rw [show W n = B n ∩ interior K by simp [W, hnB]] at htW
    exact ⟨n, t, htF, (hsub htW.1).1⟩

private noncomputable def weightedAtoms {d : ℕ} (F : ℕ → Finset (V d))
    (w : ℕ → ℝ≥0∞) : Measure (V d) :=
  Measure.sum (fun n => w n • atomCount (F n))

private lemma weightedAtoms_apply {d : ℕ} (F : ℕ → Finset (V d))
    (w : ℕ → ℝ≥0∞) (A : Set (V d)) :
    weightedAtoms F w A = ∑' n, w n * atomCount (F n) A := by
  rw [weightedAtoms, Measure.sum_apply_of_countable]
  apply tsum_congr
  intro n
  rw [Measure.smul_apply, smul_eq_mul]

private lemma weightedAtoms_singleton {d : ℕ} (F : ℕ → Finset (V d))
    (w : ℕ → ℝ≥0∞) (n : ℕ) {x : V d} (hx : x ∈ F n) :
    w n ≤ weightedAtoms F w {x} := by
  have h := Measure.le_sum (fun i => w i • atomCount (F i)) n {x}
  rw [Measure.smul_apply, smul_eq_mul, atomCount_singleton hx, mul_one] at h
  exact h

private lemma weightedAtoms_mass {d : ℕ} (F : ℕ → Finset (V d))
    (w : ℕ → ℝ≥0∞) (A : Set (V d)) (hA : MeasurableSet A)
    (hsub : ∀ n, (F n : Set (V d)) ⊆ A) :
    weightedAtoms F w A = ∑' n, w n * ((F n).card : ℝ≥0∞) := by
  rw [weightedAtoms_apply]
  apply tsum_congr
  intro n
  have he : atomCount (F n) A = ((F n).card : ℝ≥0∞) := by
    rw [atomCount_apply _ _ hA]
    calc
      _ = ∑ _x ∈ F n, (1 : ℝ≥0∞) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [if_pos (hsub n hx)]
      _ = _ := by simp
  rw [he]

private lemma weightedAtoms_envelope {d : ℕ} (F : ℕ → Finset (V d))
    (w : ℕ → ℝ≥0∞) (S : Finset (V d))
    (hdis : ∀ i j, i ≠ j → Disjoint (F i + S) (F j + S)) :
    translateEnvelope (weightedAtoms F w) (S : Set (V d)) =
      (∑' n, w n * ((F n + S).card : ℝ≥0∞)).toReal := by
  let T : ℝ≥0∞ := ∑' n, w n * ((F n + S).card : ℝ≥0∞)
  let A : Set ℝ≥0∞ := {r | ∃ ν : Measure (V d),
    (∀ y ∈ (S : Set (V d)), translateMeasure (weightedAtoms F w) y ≤ ν) ∧
      ν Set.univ = r}
  have hu : T ∈ A := by
    refine ⟨weightedAtoms (fun n => F n + S) w, ?_, ?_⟩
    · intro y hy
      apply Measure.le_iff.mpr
      intro B hB
      have hm : Measurable (fun x : V d => x + y) :=
        (continuous_id.add continuous_const).measurable
      rw [translateMeasure, Measure.map_apply hm hB, weightedAtoms_apply,
        weightedAtoms_apply]
      apply ENNReal.tsum_le_tsum
      intro n
      exact mul_le_mul_right (atomCount_translate_le (F n) S hy B hB) (w n)
    · exact weightedAtoms_mass _ _ _ MeasurableSet.univ (fun _ => Set.subset_univ _)
  have hl : T ≤ sInf A := by
    apply le_sInf
    rintro r ⟨ν, hν, rfl⟩
    let C : ℕ → Set (V d) := fun n => (F n + S : Finset (V d))
    have hpair : Pairwise (fun i j => Disjoint (C i) (C j)) := by
      intro i j hij
      apply Set.disjoint_left.mpr
      intro z hi hj
      exact Finset.disjoint_left.mp (hdis i j hij) hi hj
    have hmC : ∀ n, MeasurableSet (C n) :=
      fun n => (F n + S).finite_toSet.measurableSet
    calc
      T ≤ ∑' n, ν (C n) := by
        apply ENNReal.tsum_le_tsum
        intro n
        calc
          _ = ∑ _z ∈ F n + S, w n := by simp [mul_comm]
          _ ≤ ∑ z ∈ F n + S, ν {z} := by
            apply Finset.sum_le_sum
            intro z hz
            obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
            have hm : Measurable (fun t : V d => t + y) :=
              (continuous_id.add continuous_const).measurable
            have he : (fun t : V d => t + y) ⁻¹' {x + y} = {x} := by
              ext t
              simp
            have hle := hν y hy {x + y}
            rw [translateMeasure, Measure.map_apply hm (measurableSet_singleton _),
              he] at hle
            exact (weightedAtoms_singleton F w n hx).trans hle
          _ ≤ ν (C n) := sum_singletons_le ν _ _ Set.Subset.rfl
      _ = ν (⋃ n, C n) := (measure_iUnion hpair hmC).symm
      _ ≤ ν Set.univ := measure_mono (Set.subset_univ _)
  change (sInf A).toReal = T.toReal
  rw [le_antisymm (sInf_le hu) hl]

private lemma positive_atom_weights {d : ℕ} (F : ℕ → Finset (V d))
    (hF : ∀ n, (F n).Nonempty) :
    ∃ w : ℕ → ℝ≥0∞, (∀ n, 0 < w n) ∧
      (∑' n, w n * ((F n).card : ℝ≥0∞)) = 1 := by
  let w : ℕ → ℝ≥0∞ := fun n =>
    (2 : ℝ≥0∞)⁻¹ ^ (n + 1) * ((F n).card : ℝ≥0∞)⁻¹
  refine ⟨w, ?_, ?_⟩
  · intro n
    apply bot_lt_iff_ne_bot.mpr
    exact mul_ne_zero (pow_ne_zero _ (by simp)) (by simp)
  · calc
      _ = ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := by
        apply tsum_congr
        intro n
        have hc : ((F n).card : ℝ≥0∞) ≠ 0 := by
          exact_mod_cast (Finset.card_pos.mpr (hF n)).ne'
        dsimp only [w]
        rw [mul_assoc, ENNReal.inv_mul_cancel hc (by simp), mul_one]
      _ = 1 := by
        simp_rw [pow_succ]
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]
        exact ENNReal.mul_inv_cancel (by norm_num) (by simp)

private lemma weighted_sumset_bound {d : ℕ} (F : ℕ → Finset (V d))
    (w : ℕ → ℝ≥0∞)
    (hw : (∑' n, w n * ((F n).card : ℝ≥0∞)) = 1)
    (S : Finset (V d)) :
    (∑' n, w n * ((F n + S).card : ℝ≥0∞)) ≤ (S.card : ℝ≥0∞) := by
  calc
    _ ≤ ∑' n, (w n * ((F n).card : ℝ≥0∞)) * (S.card : ℝ≥0∞) := by
      apply ENNReal.tsum_le_tsum
      intro n
      rw [mul_assoc, ← Nat.cast_mul]
      apply mul_le_mul_right
      exact_mod_cast card_sum_bound (F n) S
    _ = _ := by rw [ENNReal.tsum_mul_right, hw, one_mul]

private lemma weighted_ratio_identity {d : ℕ} (F : ℕ → Finset (V d))
    (w : ℕ → ℝ≥0∞) {Y Q : Finset (V d)} {c : ℝ} (hQY : Q ⊆ Y)
    (hw : (∑' n, w n * ((F n).card : ℝ≥0∞)) = 1)
    (hF : ∀ n, (F n).Nonempty ∧ ratio Y Q (F n) = c) :
    (∑' n, w n * ((F n + Y).card : ℝ≥0∞)).toReal -
      (∑' n, w n * ((F n + Q).card : ℝ≥0∞)).toReal = c := by
  have hc : 0 ≤ c := by
    rw [← (hF 0).2]
    unfold ratio
    apply div_nonneg _ (Nat.cast_nonneg _)
    exact sub_nonneg.mpr (by exact_mod_cast card_sum_mono hQY (F 0))
  have hcard : ∀ n, ((F n + Y).card : ℝ≥0∞) =
      ((F n + Q).card : ℝ≥0∞) + ((F n).card : ℝ≥0∞) * ENNReal.ofReal c := by
    intro n
    have hn : ((F n).card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr (hF n).1).ne'
    have he := (div_eq_iff hn).mp (hF n).2
    have he' : ((F n + Y).card : ℝ) =
        ((F n + Q).card : ℝ) + ((F n).card : ℝ) * c := by
      linarith
    have hz := congrArg ENNReal.ofReal he'
    rw [ENNReal.ofReal_add (Nat.cast_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) hc), ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hz
    simpa using hz
  have he : (∑' n, w n * ((F n + Y).card : ℝ≥0∞)) =
      (∑' n, w n * ((F n + Q).card : ℝ≥0∞)) + ENNReal.ofReal c := by
    calc
      _ = ∑' n, (w n * ((F n + Q).card : ℝ≥0∞) +
          w n * ((F n).card : ℝ≥0∞) * ENNReal.ofReal c) := by
        apply tsum_congr
        intro n
        rw [hcard, mul_add, mul_assoc]
      _ = _ := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, hw, one_mul]
  have hf : (∑' n, w n * ((F n + Q).card : ℝ≥0∞)) ≠ ∞ :=
    ne_of_lt ((weighted_sumset_bound F w hw Q).trans_lt (by simp))
  rw [he, ENNReal.toReal_add hf ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hc]
  ring

private lemma disjoint_atomic_mixture {d : ℕ}
    {K : Set (V d)} {Y Q : Finset (V d)} {c : ℝ}
    (hK : IsConvexBody K) (hQY : Q ⊆ Y)
    (F : ℕ → Finset (V d))
    (hF : ∀ n, (F n).Nonempty ∧ (F n : Set (V d)) ⊆ interior K ∧ ratio Y Q (F n) = c)
    (hdis : ∀ i j, i ≠ j → Disjoint (F i + Y) (F j + Y))
    (hdense : ∀ W : Set (V d), IsOpen W → (W ∩ K).Nonempty →
      ∃ n, ((F n : Set (V d)) ∩ W).Nonempty) :
    ∃ μ : Measure (V d), IsProbabilityMeasure μ ∧ μ (interior K) = 1 ∧
      measureSupport μ = K ∧
      translateEnvelope μ (Y : Set (V d)) - translateEnvelope μ (Q : Set (V d)) ≤ c := by
  obtain ⟨w, hwpos, hw⟩ := positive_atom_weights F (fun n => (hF n).1)
  have hmass : weightedAtoms F w Set.univ = 1 := by
    rw [weightedAtoms_mass F w _ MeasurableSet.univ (fun _ => Set.subset_univ _), hw]
  have hU : weightedAtoms F w (interior K) = 1 := by
    rw [weightedAtoms_mass F w _ isOpen_interior.measurableSet
      (fun n => (hF n).2.1), hw]
  have hnull : weightedAtoms F w Kᶜ = 0 := by
    unfold weightedAtoms
    apply Measure.sum_apply_eq_zero.mpr
    intro n
    have hz : atomCount (F n) Kᶜ = 0 := by
      rw [atomCount_apply _ _ hK.2.1.isClosed.isOpen_compl.measurableSet]
      apply Finset.sum_eq_zero
      intro x hx
      have hxK : x ∈ K := interior_subset ((hF n).2.1 hx)
      exact if_neg (fun h => h hxK)
    rw [Measure.smul_apply, hz, smul_zero]
  have hsupp : measureSupport (weightedAtoms F w) = K := by
    ext x
    constructor
    · intro hx
      by_contra hnot
      exact (hx Kᶜ hK.2.1.isClosed.isOpen_compl hnot).ne' hnull
    · intro hx W ho hxW
      obtain ⟨n, z, hzF, hzW⟩ := hdense W ho ⟨x, hxW, hx⟩
      exact (hwpos n).trans_le ((weightedAtoms_singleton F w n hzF).trans
        (measure_mono (Set.singleton_subset_iff.mpr hzW)))
  have hsub : ∀ n, F n + Q ⊆ F n + Y := by
    intro n z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
    exact Finset.mem_add.mpr ⟨x, hx, y, hQY hy, rfl⟩
  have hdisQ : ∀ i j, i ≠ j → Disjoint (F i + Q) (F j + Q) := by
    intro i j hij
    exact Disjoint.mono (hsub i) (hsub j) (hdis i j hij)
  refine ⟨weightedAtoms F w, ⟨hmass⟩, hU, hsupp, ?_⟩
  rw [weightedAtoms_envelope F w Y hdis, weightedAtoms_envelope F w Q hdisQ]
  exact le_of_eq (weighted_ratio_identity F w hQY hw
    (fun n => ⟨(hF n).1, (hF n).2.2⟩))

private lemma dense_optimal_mixture {d : ℕ} (hd : 1 ≤ d)
    {K : Set (V d)} {Λ : AddSubgroup (V d)} {Y Q : Finset (V d)} {c : ℝ}
    (hK : IsConvexBody K) (hQY : Q ⊆ Y) (hfin : (offsets K Λ).Finite)
    (hlb : ∀ t ∈ interior K, ∀ F : Finset (V d), F.Nonempty →
      (F : Set (V d)) ⊆ openSection (interior K) Λ t → c ≤ ratio Y Q F)
    (hno : ¬ ∃ O, patch K Λ Y Q c O) :
    ∃ μ : Measure (V d), IsProbabilityMeasure μ ∧ μ (interior K) = 1 ∧
      measureSupport μ = K ∧
      translateEnvelope μ (Y : Set (V d)) - translateEnvelope μ (Q : Set (V d)) ≤ c := by
  obtain ⟨F, hF, hdis, hdense⟩ := dense_optimal_sequence hd hK hfin hlb hno
  exact disjoint_atomic_mixture hK hQY F hF hdis hdense

/-- **Theorem 1.3(c):** Full-support strictness characterization and quantitative patch gain. -/
theorem theorem_1_3_c_proof {d N p q : ℕ} (hd : 1 ≤ d)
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
  have hK := body_of_rational hNR
  obtain ⟨hfin, hbound⟩ := rational_geometry hd hNR
  let Λ := diffGroup (Y : Set (V d))
  let c : ℝ := (p : ℝ) / q
  have hlb : ∀ t ∈ interior K, ∀ F : Finset (V d), F.Nonempty →
      (F : Set (V d)) ⊆ openSection (interior K) Λ t → c ≤ ratio Y Q F := hc_lb
  have hgain : ∀ O : Set (V d), patch K Λ Y Q c O →
      ∀ μ : Measure (V d), IsProbabilityMeasure μ → μ (interior K) = 1 →
        c + μ.real O / ((q : ℝ) * (N : ℝ) ^ d) ≤
          translateEnvelope μ (Y : Set (V d)) - translateEnvelope μ (Q : Set (V d)) := by
    intro O ho μ hμ hμU
    letI : IsProbabilityMeasure μ := hμ
    exact patch_gain hK hQY hYne hfin hq1 hNR.1 hbound hlb ho μ hμU
  refine ⟨⟨?_, ?_⟩, patch_iff_regular hK hfin Y Q c, hgain⟩
  · intro hi
    by_contra hno
    obtain ⟨μ, hμ, hμU, hsupp, hle⟩ :=
      dense_optimal_mixture hd hK hQY hfin hlb hno
    exact (not_lt_of_ge hle) (hi μ hμ hμU hsupp)
  · rintro ⟨O, ho⟩ μ hμ hμU hsupp
    letI : IsProbabilityMeasure μ := hμ
    have ho' : patch K Λ Y Q c O := ho
    obtain ⟨t, ht⟩ := ho'.2.1
    have htK : t ∈ K := interior_subset (ho'.2.2.1 ht)
    have hts : t ∈ measureSupport μ := by rw [hsupp]; exact htK
    have hp : 0 < μ O := hts O ho'.1 ht
    have hpR : 0 < μ.real O :=
      ENNReal.toReal_pos hp.ne' (measure_ne_top μ O)
    have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have hNR' : (0 : ℝ) < N := by exact_mod_cast hNR.1
    exact lt_of_lt_of_le (lt_add_of_pos_right _ (div_pos hpR (by positivity)))
      (hgain O ho' μ hμ hμU)

private lemma uniform_volume_properties {d : ℕ} {K : Set (V d)} (hK : IsConvexBody K) :
    IsProbabilityMeasure (uniformLebesgueOn (interior K)) ∧
    uniformLebesgueOn (interior K) (interior K) = 1 ∧
    IsEquivalentToLebesgueOn (uniformLebesgueOn (interior K)) (interior K) := by
  have hp : 0 < volume (interior K) := isOpen_interior.measure_pos volume hK.2.2
  have hf : volume (interior K) ≠ ∞ :=
    ne_of_lt ((measure_mono interior_subset).trans_lt hK.2.1.measure_lt_top)
  have hnorm : (volume (interior K))⁻¹ * volume (interior K) = 1 :=
    ENNReal.inv_mul_cancel hp.ne' hf
  have hmeasure : ∀ A : Set (V d), uniformLebesgueOn (interior K) A =
      (volume (interior K))⁻¹ * volume.restrict (interior K) A := by
    intro A
    rw [uniformLebesgueOn, Measure.smul_apply, smul_eq_mul]
  refine ⟨⟨?_⟩, ?_, ?_, ?_⟩
  · rw [hmeasure, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, hnorm]
  · rw [hmeasure, Measure.restrict_apply isOpen_interior.measurableSet,
      Set.inter_self, hnorm]
  · intro A hA
    rw [hmeasure, hA, mul_zero]
  · intro A hA
    rw [hmeasure] at hA
    exact (mul_eq_zero.mp hA).resolve_left (by simpa using hf)

private lemma uniform_strict_regular {d : ℕ}
    {K : Set (V d)} {Λ : AddSubgroup (V d)} {Y Q : Finset (V d)} {c : ℝ}
    (hK : IsConvexBody K) (hQY : Q ⊆ Y) (hYne : Y.Nonempty)
    (hfin : (offsets K Λ).Finite)
    (hcoset : ∃ y₀ : V d, ∀ y ∈ Y, y - y₀ ∈ Λ)
    (hlb : ∀ t ∈ interior K, ∀ F : Finset (V d), F.Nonempty →
      (F : Set (V d)) ⊆ openSection (interior K) Λ t → c ≤ ratio Y Q F)
    (hstrict : c < translateEnvelope (uniformLebesgueOn (interior K)) (Y : Set (V d)) -
      translateEnvelope (uniformLebesgueOn (interior K)) (Q : Set (V d))) :
    ∃ t ∈ interior K, openSection (frontier K) Λ t = ∅ ∧
      ∃ F : Finset (V d), (F : Set (V d)) = openSection (interior K) Λ t ∧
        c * (F.card : ℝ) < ((F + Y).card : ℝ) - ((F + Q).card : ℝ) := by
  obtain ⟨hprob, hU, _⟩ := uniform_volume_properties hK
  letI : IsProbabilityMeasure (uniformLebesgueOn (interior K)) := hprob
  obtain ⟨σ, _, _, F, hF, hg, _, hu, _⟩ :=
    finite_coset_layers hK hQY hYne hfin hcoset (D := Set.univ)
      (Or.inl rfl) (uniformLebesgueOn (interior K)) hU
  by_contra hno
  have hz : ∀ᵐ x ∂σ.restrict Set.univ,
      ∀ᵐ l ∂volume.restrict (Set.Ioo (0 : ℝ) 1), gap Y Q c (F x l) = 0 := by
    filter_upwards [hu rfl] with x hx
    filter_upwards [hx, ae_restrict_mem measurableSet_Ioo] with l hl hlI
    rcases hl with he | ⟨t, ht, hreg, he⟩
    · simp [he, gap]
    · have hle : ((F x l + Y).card : ℝ) - ((F x l + Q).card : ℝ) ≤
          c * ((F x l).card : ℝ) := by
        by_contra! h
        exact hno ⟨t, ht, hreg, F x l, he, h⟩
      exact le_antisymm (sub_nonpos.mpr hle)
        (gap_nonneg hlb (hF x (Set.mem_univ x) l hlI))
  have he := average_zero (hg c) hz
  exact (sub_pos.mpr hstrict).ne' he

private lemma regular_strict_equivalent {d : ℕ}
    {K : Set (V d)} {Λ : AddSubgroup (V d)} {Y Q : Finset (V d)} {c : ℝ}
    (hK : IsConvexBody K) (hQY : Q ⊆ Y) (hYne : Y.Nonempty)
    (hfin : (offsets K Λ).Finite)
    (hcoset : ∃ y₀ : V d, ∀ y ∈ Y, y - y₀ ∈ Λ)
    (hlb : ∀ t ∈ interior K, ∀ F : Finset (V d), F.Nonempty →
      (F : Set (V d)) ⊆ openSection (interior K) Λ t → c ≤ ratio Y Q F)
    {v : V d} (hv : v ∈ interior K) (hreg : openSection (frontier K) Λ v = ∅)
    {F₀ : Finset (V d)} (hF₀ : (F₀ : Set (V d)) = openSection (interior K) Λ v)
    (hstrict : c * (F₀.card : ℝ) < ((F₀ + Y).card : ℝ) - ((F₀ + Q).card : ℝ))
    (μ : Measure (V d)) [IsProbabilityMeasure μ] (hU : μ (interior K) = 1)
    (heq : IsEquivalentToLebesgueOn μ (interior K)) :
    c < translateEnvelope μ (Y : Set (V d)) - translateEnvelope μ (Q : Set (V d)) := by
  obtain ⟨O, ho, hvO, hOU, hs⟩ := stable_sections hK hfin hv hreg
  obtain ⟨σ, _, _, F, hF, hg, _, _, hfull⟩ :=
    finite_coset_layers hK hQY hYne hfin hcoset (D := Set.univ)
      (Or.inl rfl) μ hU
  obtain ⟨a, ha, havg⟩ := hfull heq O ho ⟨v, hvO⟩ hOU
  have hpos : 0 < gap Y Q c F₀ := sub_pos.mpr hstrict
  have hle : gap Y Q c F₀ * a ≤
      translateEnvelope μ (Y : Set (V d)) - translateEnvelope μ (Q : Set (V d)) - c := by
    apply average_mono_mul havg (hg c) _ MeasurableSet.univ
    intro x hx l hl
    by_cases h : fullAt K Λ O (F x l)
    · rw [fullIndicator, if_pos h, mul_one]
      obtain ⟨t, ht, he⟩ := h
      have hshift : shift (v - t) (F x l) = F₀ := by
        apply Finset.coe_injective
        exact (shift_full_to_center (hs t ht) he).trans hF₀.symm
      rw [← hshift, gap_shift]
    · rw [fullIndicator, if_neg h, mul_zero]
      exact gap_nonneg hlb (hF x hx l hl)
  exact sub_pos.mp ((mul_pos hpos ha).trans_le hle)

/-- **Theorem 1.3(d):** Lebesgue-equivalent strictness characterization. -/
theorem theorem_1_3_d_proof {d N p q : ℕ} (hd : 1 ≤ d)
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
  have hK := body_of_rational hNR
  have hfin := (rational_geometry hd hNR).1
  have hcoset := diff_coset hYne
  obtain ⟨hprob, hU, heq⟩ := uniform_volume_properties hK
  have hforward := uniform_strict_regular hK hQY hYne hfin hcoset
    (c := (p : ℝ) / q) hc_lb
  refine ⟨⟨?_, ?_⟩, hforward, ?_⟩
  · intro h
    exact h _ hprob hU heq
  · intro h μ hμ hμU hμeq
    letI : IsProbabilityMeasure μ := hμ
    obtain ⟨v, hv, hreg, F, hF, hgap⟩ := hforward h
    exact regular_strict_equivalent hK hQY hYne hfin hcoset
      (c := (p : ℝ) / q) hc_lb hv hreg hF hgap μ hμU hμeq
  · rintro ⟨v, hv, hreg, F, hF, hgap⟩
    letI : IsProbabilityMeasure (uniformLebesgueOn (interior K)) := hprob
    exact regular_strict_equivalent hK hQY hYne hfin hcoset
      (c := (p : ℝ) / q) hc_lb hv hreg hF hgap _ hU heq

private lemma illuminated_interval {d : ℕ} {K : Set (V d)} (hK : IsConvexBody K)
    {v w : V d} (hv : v ∈ frontier K) (hw : Illuminates K w v) :
    ∃ s : ℝ, 0 < s ∧ ∀ ε : ℝ, 0 < ε → ε < s → v + ε • w ∈ interior K := by
  obtain ⟨s, hs, hvs⟩ := hw.2
  refine ⟨s, hs, ?_⟩
  intro ε hε hεs
  apply hK.1.openSegment_closure_interior_subset_interior hv.1 hvs
  refine ⟨1 - ε / s, ε / s, sub_pos.mpr ((div_lt_one hs).mpr hεs),
    div_pos hε hs, by ring, ?_⟩
  rw [smul_add, smul_smul, div_mul_cancel₀ _ hs.ne', ← add_assoc, ← add_smul,
    sub_add_cancel, one_smul]

private lemma singleton_section_near {d : ℕ}
    {K : Set (V d)} {Λ : AddSubgroup (V d)} (hK : IsConvexBody K)
    (hfin : (offsets K Λ).Finite)
    {v w : V d} (hv : v ∈ frontier K)
    (hvU : openSection (interior K) Λ v = ∅)
    (hw : Illuminates K w v)
    (hu_slack : ∀ u ∈ openSection (frontier K) Λ v, u ≠ v →
      ∃ g : V d →ᵃ[ℝ] ℝ, IsNormalizedFacetSlack K g ∧ g u = 0 ∧ g.linear w < 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      v + ε • w ∈ interior K ∧
      ∀ z ∈ K, z - (v + ε • w) ∈ Λ → z = v + ε • w := by
  obtain ⟨s, hs, hseg⟩ := illuminated_interval hK hv hw
  obtain ⟨W, hW, hvW, hstable⟩ := stable_neighborhood hK hfin v
  let f : ℝ → V d := fun ε => v + ε • w
  have hf : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have h0 : (0 : ℝ) ∈ f ⁻¹' W := by simpa [f] using hvW
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hW.preimage hf) 0 h0
  refine ⟨min s δ, lt_min hs hδ, ?_⟩
  intro ε hε hε₀
  have ht := hseg ε hε (lt_of_lt_of_le hε₀ (min_le_left _ _))
  have htW : v + ε • w ∈ W := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε]
    exact lt_of_lt_of_le hε₀ (min_le_right _ _)
  refine ⟨ht, ?_⟩
  intro z hz hzΛ
  let a := z - (v + ε • w)
  have ha : a ∈ Λ := hzΛ
  have he : v + ε • w + a = z := by
    dsimp [a]
    abel
  have hoff : a ∈ offsets K Λ :=
    ⟨ha, v + ε • w, interior_subset ht, by rw [he]; exact hz⟩
  have hva : v + a ∈ K := by
    by_contra h
    have hn := (hstable _ htW a hoff).2 h
    rw [he] at hn
    exact hn hz
  have hnot : v + a ∉ interior K := by
    intro h
    have hm : v + a ∈ openSection (interior K) Λ v :=
      ⟨h, by simpa using ha⟩
    rw [hvU] at hm
    exact hm
  have hbd : v + a ∈ openSection (frontier K) Λ v :=
    ⟨⟨subset_closure hva, hnot⟩, by simpa using ha⟩
  by_cases hzero : v + a = v
  · have haz : a = 0 := add_left_cancel (hzero.trans (add_zero v).symm)
    rw [haz, add_zero] at he
    exact he.symm
  · obtain ⟨g, hg, hg0, hgw⟩ := hu_slack _ hbd hzero
    have hgz := (hg.1 z hz).1
    have hz' : z = (v + a) + ε • w := by
      rw [← he]
      abel
    rw [hz', affine_add, map_smul, smul_eq_mul, hg0, zero_add] at hgz
    exact False.elim ((not_lt_of_ge hgz) (mul_neg_of_pos_of_neg hε hgw))

private lemma singleton_sum_card {d : ℕ} (t : V d) (Y : Finset (V d)) :
    (({t} : Finset (V d)) + Y).card = Y.card := by
  have he : ({t} : Finset (V d)) + Y = shift t Y := by
    ext z
    constructor
    · intro hz
      obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
      have hxt := Finset.mem_singleton.mp hx
      subst x
      exact Finset.mem_image.mpr ⟨y, hy, add_comm _ _⟩
    · intro hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_add.mpr ⟨t, by simp, y, hy, add_comm _ _⟩
  rw [he, card_shift]

/-- **Corollary 4.1:** Singleton-coset strictness test. -/
theorem corollary_4_1_proof {d N : ℕ} (hd : 1 ≤ d)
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
  have hK := body_of_rational hNR
  have hfin := (rational_geometry hd hNR).1
  obtain ⟨ε₀, hε₀, hnear⟩ :=
    singleton_section_near hK hfin hv hvU hw hu_slack
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hlt
  obtain ⟨ht, hsingle⟩ := hnear ε hε hlt
  refine ⟨ht, ?_, ?_⟩
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    have he := hsingle z (hK.2.1.isClosed.closure_subset hz.1.1) hz.2
    exact hz.1.2 (he.symm ▸ ht)
  · intro F hF htF
    have he : F = {v + ε • w} := by
      ext z
      constructor
      · intro hz
        exact Finset.mem_singleton.mpr
          (hsingle z (interior_subset (hF hz).1) (hF hz).2)
      · intro hz
        rw [Finset.mem_singleton.mp hz]
        exact htF
    rw [he, singleton_sum_card, singleton_sum_card, Finset.card_singleton,
      Nat.cast_one, mul_one]
    exact hc

end LatticeVolumesIllumination.Sec4
