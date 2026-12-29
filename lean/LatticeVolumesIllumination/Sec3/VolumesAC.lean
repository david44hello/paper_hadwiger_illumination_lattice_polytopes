-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LatticeVolumesIllumination.Sec2.HeightDescent
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-!
# Section 3.1: Coning Identity and Theorems 1.1(a) and 1.1(c)

Proves `theorem_1_1_a_proof` (`V(P) ≥ 1`) and `theorem_1_1_c_proof` (`V(P) > 2` with a `≥ 5`-gon
2-face) using the lattice coning identity (2) and height descent (`lemma_2_3_b_int`).
-/

open MeasureTheory Set Finset
open scoped Pointwise Classical

@[expose] public section

namespace LatticeVolumesIllumination.Sec3

section Counting

variable {ι α : Type*}

private lemma countIndicator (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (∑ x ∈ s, if p x then 1 else 0 : ℕ) = (s.filter p).card := by
  rw [← Finset.sum_filter]
  simp

private lemma countOne (t : Finset α) (f : α → ℕ) :
    t.card ≤ (∑ x ∈ t, f x) + (t.filter fun x => f x = 0).card := by
  have h : (∑ _x ∈ t, (1 : ℕ)) ≤
      ∑ x ∈ t, (f x + if f x = 0 then 1 else 0) := by
    apply Finset.sum_le_sum
    intro x _
    split_ifs <;> omega
  rw [Finset.sum_add_distrib, countIndicator] at h
  simpa using h

private lemma countTwo (t : Finset α) (f : α → ℕ) :
    t.card * 2 ≤ (∑ x ∈ t, f x) +
      2 * (t.filter fun x => f x = 0).card +
      (t.filter fun x => f x = 1).card := by
  have h : (∑ _x ∈ t, (2 : ℕ)) ≤
      ∑ x ∈ t, (f x + 2 * (if f x = 0 then 1 else 0) +
        (if f x = 1 then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro x _
    split_ifs <;> omega
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, countIndicator, countIndicator] at h
  simpa using h

private lemma sumSubsetNat (s t : Finset α) (h : s ⊆ t) (f : α → ℕ) :
    ∑ x ∈ s, f x ≤ ∑ x ∈ t, f x := by
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)

private lemma smallSubset (s : Finset α) (k : ℕ) (hk : k ≤ s.card) :
    ∃ t : Finset α, t ⊆ s ∧ t.card = k := by
  induction k with
  | zero => exact ⟨∅, Finset.empty_subset _, rfl⟩
  | succ k ih =>
    obtain ⟨t, hts, ht⟩ := ih (by omega)
    have hn : ¬ s ⊆ t := by
      intro h
      have := Finset.card_le_card h
      omega
    obtain ⟨x, hx, hxt⟩ := Finset.not_subset.mp hn
    exact ⟨insert x t, Finset.insert_subset hx hts, by
      rw [Finset.card_insert_of_notMem hxt, ht]⟩

private lemma choosePoints {A : Set α} {k : ℕ} (hk : 0 < k)
    (hA : k ≤ A.ncard) :
    ∃ t : Finset α, t.card = k ∧ ∀ x ∈ t, x ∈ A := by
  have hfin : A.Finite := Set.finite_of_ncard_ne_zero (by omega)
  have he : A.ncard = hfin.toFinset.card := by
    rw [← Set.ncard_coe_finset, hfin.coe_toFinset]
  obtain ⟨t, ht, hcard⟩ := smallSubset hfin.toFinset k (by omega)
  exact ⟨t, hcard, fun x hx => hfin.mem_toFinset.mp (ht hx)⟩

private lemma twoPoints {t : Finset α} (ht : 2 ≤ t.card) :
    ∃ x ∈ t, ∃ y ∈ t, x ≠ y := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < t.card)
  have he : 0 < (t.erase x).card := by
    rw [Finset.card_erase_of_mem hx]
    omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp he
  obtain ⟨hne, hym⟩ := Finset.mem_erase.mp hy
  exact ⟨x, hx, y, hym, Ne.symm hne⟩

private lemma twoEndpointEstimate (s : Finset ι) (a b : ι → ℕ)
    (hs : s.card = 5)
    (he : (s.filter fun i => a i = b i).card ≤ 2) :
    2 ≤ ∑ i ∈ s, a i ∨ 2 ≤ ∑ i ∈ s, b i := by
  have h : (∑ _i ∈ s, (1 : ℕ)) ≤
      ∑ i ∈ s, (a i + b i + if a i = b i then 1 else 0) := by
    apply Finset.sum_le_sum
    intro i _
    split_ifs <;> omega
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, countIndicator] at h
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
  omega

private structure PlanarTests (s : Finset ι) (t : Finset α)
    (a : ι → α → ℕ) : Prop where
  levels : ∀ i ∈ s, ∀ k : ℕ, (t.filter fun x => a i x = k).card ≤ 2
  corners : ∀ x ∈ t,
    (s.filter fun i =>
      2 ≤ (t.filter fun y => a i y = 0).card ∧ a i x = 0).card ≤ 2
  opposite : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
    ∀ x ∈ t, ∀ y ∈ t, x ≠ y →
      a i x = a i y → a j x = a j y →
      ∀ z ∈ t, a i z < a i x → a j x < a j z

private lemma fourPointEstimate (s : Finset ι) (t : Finset α)
    (a : ι → α → ℕ) (hs : s.card = 5) (ht : t.card = 4)
    (h : PlanarTests s t a) :
    ∃ x ∈ t, 4 ≤ ∑ i ∈ s, a i x := by
  let p : ι → Prop := fun i => 2 ≤ (t.filter fun y => a i y = 0).card
  let D := s.filter p
  have hDs : D ⊆ s := Finset.filter_subset _ _
  have hcorner (x : α) (hx : x ∈ t) :
      (D.filter fun i => a i x = 0).card ≤ 2 := by
    simpa only [D, p, Finset.filter_filter] using h.corners x hx
  have hsize : D.card ≤ 4 := by
    have hlow : (∑ _i ∈ D, (2 : ℕ)) ≤
        ∑ i ∈ D, ∑ x ∈ t, (if a i x = 0 then 1 else 0 : ℕ) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [countIndicator]
      exact (Finset.mem_filter.mp hi).2
    rw [Finset.sum_comm] at hlow
    have hupp : (∑ x ∈ t, ∑ i ∈ D, (if a i x = 0 then 1 else 0 : ℕ)) ≤
        ∑ _x ∈ t, (2 : ℕ) := by
      apply Finset.sum_le_sum
      intro x hx
      rw [countIndicator]
      exact hcorner x hx
    have hh := hlow.trans hupp
    simp only [Finset.sum_const, smul_eq_mul, ht] at hh
    omega
  by_contra hbad
  have hrow (x : α) (hx : x ∈ t) : (∑ i ∈ s, a i x) ≤ 3 := by
    by_contra hgt
    exact hbad ⟨x, hx, by omega⟩
  have htotal : (∑ i ∈ s, ∑ x ∈ t, a i x) ≤ 12 := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _x ∈ t, (3 : ℕ) := Finset.sum_le_sum hrow
      _ = 12 := by simp [ht]
  have hlow : (∑ _i ∈ s, (4 : ℕ)) ≤
      ∑ i ∈ s, ((∑ x ∈ t, a i x) + 2 * (if p i then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro i hi
    have h0 := h.levels i hi 0
    have h1 := h.levels i hi 1
    have hh := countTwo t (a i)
    by_cases hp : p i
    · rw [if_pos hp]
      omega
    · rw [if_neg hp]
      unfold p at hp
      omega
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, countIndicator] at hlow
  simp only [Finset.sum_const, smul_eq_mul, hs] at hlow
  have hDcard : D.card = 4 := by
    change 20 ≤ (∑ i ∈ s, ∑ x ∈ t, a i x) + 2 * D.card at hlow
    omega
  have hdiff : ¬ s ⊆ D := by
    intro hsub
    have := Finset.card_le_card hsub
    omega
  obtain ⟨i, hi, hiD⟩ := Finset.not_subset.mp hdiff
  have hzi : (t.filter fun x => a i x = 0).card < 2 := by
    by_contra hge
    exact hiD (Finset.mem_filter.mpr ⟨hi, by
      change 2 ≤ (t.filter fun x => a i x = 0).card
      omega⟩)
  have hbig : ∃ x ∈ t, 2 ≤ a i x := by
    by_contra hn
    have hu : (∑ _x ∈ t, (1 : ℕ)) ≤
        ∑ x ∈ t, ((if a i x = 0 then 1 else 0) +
          (if a i x = 1 then 1 else 0) : ℕ) := by
      apply Finset.sum_le_sum
      intro x hx
      have hh : a i x < 2 := by
        by_contra hge
        exact hn ⟨x, hx, by omega⟩
      split_ifs <;> omega
    rw [Finset.sum_add_distrib, countIndicator, countIndicator] at hu
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hu
    have := h.levels i hi 1
    omega
  obtain ⟨x, hx, hix⟩ := hbig
  have hdx : 2 ≤ ∑ j ∈ D, a j x := by
    have hh := countOne D (fun j => a j x)
    have hc := hcorner x hx
    omega
  have hins : insert i D ⊆ s := Finset.insert_subset hi hDs
  have hh := sumSubsetNat (insert i D) s hins (fun j => a j x)
  rw [Finset.sum_insert hiD] at hh
  have := hrow x hx
  omega

private lemma fivePointEstimate (s : Finset ι) (t : Finset α)
    (a : ι → α → ℕ) (hs : s.card = 5) (ht : t.card = 5)
    (h : PlanarTests s t a)
    (hpar : ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧
      ∀ i ∈ s, ∃ k : ℤ, (a i x : ℤ) - a i y = k + k) :
    ∃ x ∈ t, 5 ≤ ∑ i ∈ s, a i x := by
  by_contra hbad
  have hrow (x : α) (hx : x ∈ t) : (∑ i ∈ s, a i x) ≤ 4 := by
    by_contra hgt
    exact hbad ⟨x, hx, by omega⟩
  have htotal : (∑ i ∈ s, ∑ x ∈ t, a i x) ≤ 20 := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _x ∈ t, (4 : ℕ) := Finset.sum_le_sum hrow
      _ = 20 := by simp [ht]
  have hcolLow (i : ι) (hi : i ∈ s) : 4 ≤ ∑ x ∈ t, a i x := by
    have hh := countTwo t (a i)
    have h0 := h.levels i hi 0
    have h1 := h.levels i hi 1
    omega
  have hcol (i : ι) (hi : i ∈ s) : (∑ x ∈ t, a i x) = 4 := by
    have he : (∑ _j ∈ s.erase i, (4 : ℕ)) ≤
        ∑ j ∈ s.erase i, ∑ x ∈ t, a j x := by
      apply Finset.sum_le_sum
      intro j hj
      exact hcolLow j (Finset.mem_erase.mp hj).2
    rw [← Finset.add_sum_erase s (fun j => ∑ x ∈ t, a j x) hi] at htotal
    simp only [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hi, hs] at he
    have := hcolLow i hi
    omega
  have hzero (i : ι) (hi : i ∈ s) :
      (t.filter fun x => a i x = 0).card = 2 := by
    have hh := countTwo t (a i)
    have h0 := h.levels i hi 0
    have h1 := h.levels i hi 1
    have hc := hcol i hi
    omega
  have hzeroRow (x : α) (hx : x ∈ t) :
      (s.filter fun i => a i x = 0).card ≤ 2 := by
    apply le_trans _ (h.corners x hx)
    apply Finset.card_le_card
    intro i hi
    obtain ⟨his, hix⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨his, (hzero i his).ge, hix⟩
  have honeRow (x : α) (hx : x ∈ t) :
      2 ≤ (s.filter fun i => a i x = 1).card := by
    have hh := countTwo s (fun i => a i x)
    have hz := hzeroRow x hx
    have hr := hrow x hx
    omega
  have hentry (i : ι) (hi : i ∈ s) (x : α) (hx : x ∈ t) :
      a i x ≤ 2 := by
    have hz : ((s.erase i).filter fun j => a j x = 0).card ≤ 2 := by
      apply le_trans _ (hzeroRow x hx)
      apply Finset.card_le_card
      intro j hj
      obtain ⟨hje, hjx⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hje).2, hjx⟩
    have hh := countOne (s.erase i) (fun j => a j x)
    rw [Finset.card_erase_of_mem hi, hs] at hh
    have hr := hrow x hx
    rw [← Finset.add_sum_erase s (fun j => a j x) hi] at hr
    omega
  obtain ⟨x, hx, y, hy, hxy, hmod⟩ := hpar
  obtain ⟨i, hi, j, hj, hij⟩ := twoPoints (honeRow x hx)
  obtain ⟨his, hix⟩ := Finset.mem_filter.mp hi
  obtain ⟨hjs, hjx⟩ := Finset.mem_filter.mp hj
  have hiy : a i y = 1 := by
    obtain ⟨k, hk⟩ := hmod i his
    have := hentry i his y hy
    omega
  have hjy : a j y = 1 := by
    obtain ⟨k, hk⟩ := hmod j hjs
    have := hentry j hjs y hy
    omega
  let Z := t.filter fun z => a i z = 0
  have hZ : Z.card = 2 := hzero i his
  have hxZ : x ∉ Z := by
    intro hm
    have := (Finset.mem_filter.mp hm).2
    omega
  have hZsub : Z ⊆ t := Finset.filter_subset _ _
  have hsumZ : 4 ≤ ∑ z ∈ Z, a j z := by
    calc
      4 = ∑ _z ∈ Z, (2 : ℕ) := by simp [hZ]
      _ ≤ ∑ z ∈ Z, a j z := by
        apply Finset.sum_le_sum
        intro z hz
        obtain ⟨hzt, hiz⟩ := Finset.mem_filter.mp hz
        have hopp := h.opposite i his j hjs hij x hx y hy hxy
          (hix.trans hiy.symm) (hjx.trans hjy.symm) z hzt (by omega)
        omega
  have hh := sumSubsetNat (insert x Z) t (Finset.insert_subset hx hZsub) (a j)
  rw [Finset.sum_insert hxZ] at hh
  have := hcol j hjs
  omega

end Counting

section Geometry

variable {n : ℕ} {P : Set (Fin n → ℝ)}
    {Λ : AddSubgroup (Fin n → ℝ)}

private def LargeFace (P : Set (Fin n → ℝ)) : Prop :=
  ∃ F : Set (Fin n → ℝ), IsTwoFace P F ∧ 5 ≤ (F.extremePoints ℝ).ncard

private def SectionData (P B : Set (Fin n → ℝ)) (w : ℝ) : Prop :=
  (n = 1 → w = 1) ∧
  (2 ≤ n →
    ∃ (Γ : AddSubgroup (Fin (n - 1) → ℝ)) (Q : Set (Fin (n - 1) → ℝ)),
      IsLatticePolytope Γ Q ∧ HasNoTriangularTwoFace Q ∧
      w = normalizedLatticeVolume Γ Q ∧
      (∀ R : Set (Fin n → ℝ), IsTwoFace P R →
        5 ≤ (R.extremePoints ℝ).ncard → R ⊆ B → LargeFace Q))

private structure Presentation (P : Set (Fin n → ℝ)) where
  dim : affineDim P = n
  vertices : (P.extremePoints ℝ).Finite
  faceVertices : ∀ A : Set (Fin n → ℝ), IsFace P A →
    A.extremePoints ℝ ⊆ P.extremePoints ℝ
  edgeVertices : ∀ A : Set (Fin n → ℝ), IsFace P A →
    affineDim A = 1 → 2 ≤ (A.extremePoints ℝ).ncard
  facets : Finset (Set (Fin n → ℝ))
  mem_facets : ∀ B, B ∈ facets ↔ IsFacet P B
  intersection : ∀ A : Set (Fin n → ℝ),
    IsFace P A ∨ (∃ v ∈ P.extremePoints ℝ, A = {v}) →
    ∀ x ∈ P, (∀ B ∈ facets, A ⊆ B → x ∈ B) → x ∈ A

private lemma affineDifference (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ)
    (x y : Fin n → ℝ) : g x - g y = g.linear (x - y) := by
  have hh := g.map_vadd y (x - y)
  change g (x - y + y) = g.linear (x - y) + g y at hh
  rw [sub_add_cancel] at hh
  exact sub_eq_of_eq_add hh

private lemma affineMix (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ)
    (x y : Fin n → ℝ) (a b : ℝ) (hab : a + b = 1) :
    g (a • x + b • y) = a * g x + b * g y := by
  have he (z : Fin n → ℝ) : g z = g.linear z + g 0 := by
    have h := affineDifference g z 0
    rw [sub_zero] at h
    exact sub_eq_iff_eq_add.mp h
  rw [he (a • x + b • y), he x, he y, map_add, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul]
  linear_combination -g 0 * hab

private lemma polyConvex (hP : IsPolytope P) : Convex ℝ P := by
  obtain ⟨s, rfl⟩ := hP
  exact convex_convexHull ℝ _

private lemma finiteHullCompact {S : Set (Fin n → ℝ)} (hS : S.Finite) :
    IsCompact (convexHull ℝ S) := by
  first
  | exact hS.isCompact_convexHull
  | exact hS.isCompact_convexHull ℝ

private lemma polyCompact (hP : IsPolytope P) : IsCompact P := by
  obtain ⟨s, rfl⟩ := hP
  exact finiteHullCompact s.finite_toSet

private lemma polyVertices (hP : IsPolytope P) :
    (P.extremePoints ℝ).Finite := by
  obtain ⟨s, rfl⟩ := hP
  apply s.finite_toSet.subset
  apply extremePoints_convexHull_subset

private lemma polyVertexHull (hP : IsPolytope P) :
    convexHull ℝ (P.extremePoints ℝ) = P := by
  have h := closure_convexHull_extremePoints (polyCompact hP) (polyConvex hP)
  rwa [(finiteHullCompact (polyVertices hP)).isClosed.closure_eq] at h

private lemma faceConvex {A : Set (Fin n → ℝ)}
    (hc : Convex ℝ P) (hA : IsFace P A) : Convex ℝ A := by
  obtain ⟨_, _, g, _, rfl⟩ := hA
  intro x hx y hy a b ha hb hab
  refine ⟨hc hx.1 hy.1 ha hb hab, ?_⟩
  rw [affineMix g x y a b hab, hx.2, hy.2]
  ring

private lemma zeroMix (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ)
    {x y : Fin n → ℝ} {a b : ℝ}
    (hx : 0 ≤ g x) (hy : 0 ≤ g y)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (h : g (a • x + b • y) = 0) :
    g x = 0 ∧ g y = 0 := by
  rw [affineMix g x y a b hab] at h
  constructor
  · by_contra he
    have := mul_pos ha (lt_of_le_of_ne hx (Ne.symm he))
    linarith [mul_nonneg hb.le hy]
  · by_contra he
    have := mul_pos hb (lt_of_le_of_ne hy (Ne.symm he))
    linarith [mul_nonneg ha.le hx]

private lemma faceHull {A S : Set (Fin n → ℝ)}
    (hP : P = convexHull ℝ S) (hA : IsFace P A) :
    A = convexHull ℝ (S ∩ A) := by
  have hc : Convex ℝ P := hP.symm ▸ convex_convexHull ℝ S
  have hs : S ⊆ P := hP.symm ▸ subset_convexHull ℝ S
  apply Set.Subset.antisymm _ (convexHull_min Set.inter_subset_right (faceConvex hc hA))
  obtain ⟨hsub, _, g, hg, he⟩ := hA
  have hh : P ⊆ {x ∈ P | g x = 0 → x ∈ convexHull ℝ (S ∩ A)} := by
    refine hP.le.trans (convexHull_min ?_ ?_)
    · intro x hx
      refine ⟨hs hx, fun hz => subset_convexHull ℝ (S ∩ A) ⟨hx, ?_⟩⟩
      rw [he]
      exact ⟨hs hx, hz⟩
    · intro x hx y hy a b ha hb hab
      refine ⟨hc hx.1 hy.1 ha hb hab, ?_⟩
      intro hz
      rcases ha.eq_or_lt with ha | ha
      · have hb' : b = 1 := by linarith
        subst a
        subst b
        simp only [zero_smul, one_smul, zero_add] at hz ⊢
        exact hy.2 hz
      rcases hb.eq_or_lt with hb | hb
      · have ha' : a = 1 := by linarith
        subst a
        subst b
        simp only [zero_smul, one_smul, add_zero] at hz ⊢
        exact hx.2 hz
      obtain ⟨h1, h2⟩ := zeroMix g (hg x hx.1) (hg y hy.1) ha hb hab hz
      exact (convex_convexHull ℝ _) (hx.2 h1) (hy.2 h2) ha.le hb.le hab
  intro x hx
  apply (hh (hsub hx)).2
  rw [he] at hx
  exact hx.2

private lemma facePoly {A : Set (Fin n → ℝ)}
    (hP : IsPolytope P) (hA : IsFace P A) : IsPolytope A := by
  obtain ⟨s, hs⟩ := hP
  have hf : ((s : Set (Fin n → ℝ)) ∩ A).Finite :=
    s.finite_toSet.subset Set.inter_subset_left
  exact ⟨hf.toFinset, by rw [hf.coe_toFinset]; exact faceHull hs hA⟩

private lemma faceExtreme {A : Set (Fin n → ℝ)}
    (hA : IsFace P A) : A.extremePoints ℝ ⊆ P.extremePoints ℝ := by
  intro x hx
  obtain ⟨hsub, _, g, hg, he⟩ := hA
  refine ⟨hsub hx.1, ?_⟩
  intro y hy z hz hm
  have hmx := hm
  obtain ⟨a, b, ha, hb, hab, heq⟩ := hmx
  have hxg : g x = 0 := by
    have h := hx.1
    rw [he] at h
    exact h.2
  rw [← heq] at hxg
  obtain ⟨hy0, hz0⟩ := zeroMix g (hg y hy) (hg z hz) ha hb hab hxg
  have hyA : y ∈ A := by rw [he]; exact ⟨hy, hy0⟩
  have hzA : z ∈ A := by rw [he]; exact ⟨hz, hz0⟩
  exact hx.2 hyA hzA hm

private lemma faceFinite (hP : IsPolytope P) :
    {A : Set (Fin n → ℝ) | IsFace P A}.Finite := by
  obtain ⟨s, hs⟩ := hP
  apply (s.finite_toSet.powerset.image (convexHull ℝ)).subset
  intro A hA
  exact ⟨(s : Set (Fin n → ℝ)) ∩ A, Set.inter_subset_left, (faceHull hs hA).symm⟩

private lemma facetFinite (hP : IsPolytope P) :
    {A : Set (Fin n → ℝ) | IsFacet P A}.Finite :=
  (faceFinite hP).subset (fun _ h => h.1)

private lemma nonnegativeHull {S : Set (Fin n → ℝ)}
    (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ) (hg : ∀ x ∈ S, 0 ≤ g x) :
    ∀ x ∈ convexHull ℝ S, 0 ≤ g x := by
  have h : convexHull ℝ S ⊆ {x | 0 ≤ g x} := by
    apply convexHull_min (fun x hx => hg x hx)
    intro x hx y hy a b ha hb hab
    change 0 ≤ g (a • x + b • y)
    rw [affineMix g x y a b hab]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  exact fun _ hx => h hx

private lemma exposeGenerators {A S : Set (Fin n → ℝ)}
    (hP : P = convexHull ℝ S) (hsub : A ⊆ P) (hne : A.Nonempty)
    (hc : Convex ℝ A) (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ)
    (hz : ∀ x ∈ A, g x = 0) (hp : ∀ x ∈ S, x ∉ A → 0 < g x) :
    IsFace P A := by
  have hg : ∀ x ∈ P, 0 ≤ g x := by
    rw [hP]
    apply nonnegativeHull
    intro x hx
    by_cases h : x ∈ A
    · exact (hz x h).ge
    · exact (hp x hx h).le
  let B := {x ∈ P | g x = 0}
  have hAB : A ⊆ B := fun x hx => ⟨hsub hx, hz x hx⟩
  have hB : IsFace P B :=
    ⟨fun _ h => h.1, hne.mono hAB, g, hg, rfl⟩
  have hBA : B ⊆ A := by
    rw [faceHull hP hB]
    apply convexHull_min _ hc
    intro x hx
    by_contra hn
    exact (hp x hx.1 hn).ne' hx.2.2
  rwa [Set.Subset.antisymm hAB hBA]

private lemma vertexFace (hP : IsPolytope P)
    {v : Fin n → ℝ} (hv : v ∈ P.extremePoints ℝ) : IsFace P {v} := by
  obtain ⟨s, hs⟩ := hP
  let T := (s : Set (Fin n → ℝ)) \ {v}
  have hf : T.Finite := s.finite_toSet.subset Set.diff_subset
  have hsub : convexHull ℝ T ⊆ P := by
    rw [hs]
    exact convexHull_mono Set.diff_subset
  have hvT : v ∉ convexHull ℝ T := by
    intro hm
    have he : v ∈ (convexHull ℝ T).extremePoints ℝ := by
      refine ⟨hm, ?_⟩
      intro x hx y hy hxy
      exact hv.2 (hsub hx) (hsub hy) hxy
    have hsub' : (convexHull ℝ T).extremePoints ℝ ⊆ T := by
      apply extremePoints_convexHull_subset
    have ht : v ∈ T := hsub' he
    exact ht.2 rfl
  obtain ⟨f, c, hfc, hcf⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ T)
      (finiteHullCompact hf).isClosed hvT
  let g := f.toLinearMap.toAffineMap - AffineMap.const ℝ (Fin n → ℝ) (f v)
  apply exposeGenerators hs (Set.singleton_subset_iff.mpr hv.1)
    (Set.singleton_nonempty v) (convex_singleton v) g
  · intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    change f x - f x = 0
    exact sub_self _
  · intro x hx hne
    change 0 < f x - f v
    exact sub_pos.mpr (hfc.trans (hcf x (subset_convexHull ℝ T ⟨hx, hne⟩)))

private lemma vanishSpan {A : Set (Fin n → ℝ)}
    (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ) (hg : ∀ x ∈ A, g x = 0) :
    vectorSpan ℝ A ≤ LinearMap.ker g.linear := by
  rw [vectorSpan_def]
  apply Submodule.span_le.mpr
  rintro _ ⟨x, hx, y, hy, rfl⟩
  change g.linear (x - y) = 0
  rw [← affineDifference, hg x hx, hg y hy, sub_zero]

private lemma faceDimStrict {A B : Set (Fin n → ℝ)}
    (hA : IsFace P A) (hAB : A ⊆ B) (hBP : B ⊆ P)
    (hne : A ≠ B) : affineDim A < affineDim B := by
  obtain ⟨_, ⟨a, ha⟩, g, _, he⟩ := hA
  have hz : ∀ y ∈ A, g y = 0 := by
    intro y hy
    rw [he] at hy
    exact hy.2
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne (vectorSpan_mono ℝ hAB) ?_
  intro h
  apply hne
  apply Set.Subset.antisymm hAB
  intro x hx
  have hm : x - a ∈ vectorSpan ℝ A := by
    rw [h]
    exact vsub_mem_vectorSpan ℝ hx (hAB ha)
  have h0 : g.linear (x - a) = 0 := vanishSpan g hz hm
  rw [← affineDifference, hz a ha, sub_zero] at h0
  rw [he]
  exact ⟨hBP hx, h0⟩

private lemma facetNotSubset {A B : Set (Fin n → ℝ)}
    (hA : IsFacet P A) (hB : IsFacet P B) (hne : A ≠ B) :
    ¬ A ⊆ B := by
  intro h
  have hd := faceDimStrict hA.1 h hB.1.1 hne
  have ha := hA.2.2
  have hb := hB.2.2
  omega

private lemma fullDimension (hP : IsFullDimPolytope P) : affineDim P = n := by
  have htop : affineSpan ℝ P = ⊤ := by
    apply affineSpan_eq_top_of_nonempty_interior
    rw [(polyConvex hP.1).convexHull_eq]
    exact hP.2
  have hw : vectorSpan ℝ P = ⊤ := by
    rw [← direction_affineSpan, htop]
    simp
  rw [affineDim, hw]
  simp

private lemma positiveDimensionVertices (hP : IsPolytope P)
    (hd : 0 < affineDim P) : 2 ≤ (P.extremePoints ℝ).ncard := by
  let V := polyVertices hP
  have he : (P.extremePoints ℝ).ncard = V.toFinset.card := by
    rw [← Set.ncard_coe_finset, V.coe_toFinset]
  have hh : convexHull ℝ (V.toFinset : Set (Fin n → ℝ)) = P := by
    rw [V.coe_toFinset]
    exact polyVertexHull hP
  by_contra hn
  have hsmall (x : Fin n → ℝ) (hs : P ⊆ {x}) : False := by
    have hw : vectorSpan ℝ P = ⊥ := by
      apply bot_unique
      rw [vectorSpan_def]
      apply Submodule.span_le.mpr
      rintro _ ⟨u, hu, v, hv, rfl⟩
      have heq : u = v := (Set.mem_singleton_iff.mp (hs hu)).trans
        (Set.mem_singleton_iff.mp (hs hv)).symm
      change u - v ∈ (⊥ : Submodule ℝ (Fin n → ℝ))
      rw [heq, sub_self]
      exact Submodule.zero_mem _
    rw [affineDim, hw] at hd
    simp at hd
  have hcases : V.toFinset.card = 0 ∨ V.toFinset.card = 1 := by omega
  rcases hcases with h | h
  · rw [Finset.card_eq_zero.mp h] at hh
    simp at hh
    apply hsmall 0
    rw [← hh]
    exact Set.empty_subset _
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h
    rw [hx] at hh
    simp at hh
    exact hsmall x hh.symm.le

private lemma linearSeparator (W : Submodule ℝ (Fin n → ℝ))
    {u : Fin n → ℝ} (hu : u ∉ W) :
    ∃ f : (Fin n → ℝ) →ₗ[ℝ] ℝ, (∀ v ∈ W, f v = 0) ∧ 0 < f u := by
  obtain ⟨f, c, hfc, hcf⟩ :=
    geometric_hahn_banach_point_closed W.convex W.closed_of_finiteDimensional hu
  have hc := hcf 0 W.zero_mem
  rw [map_zero] at hc
  refine ⟨-f.toLinearMap, ?_, ?_⟩
  · intro v hv
    have hz : f v = 0 := by
      by_contra hn
      have hh := hcf ((c / f v) • v) (W.smul_mem _ hv)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hn] at hh
      exact (lt_irrefl c) hh
    change -f v = 0
    rw [hz, neg_zero]
  · change 0 < -f u
    linarith

private lemma enlargeFace (hP : IsPolytope P)
    {A : Set (Fin n → ℝ)} (hA : IsFace P A)
    {x : Fin n → ℝ} (hx : x ∈ P) (hxA : x ∉ A)
    (hd : affineDim A + 1 < affineDim P) :
    ∃ B : Set (Fin n → ℝ), IsFace P B ∧ A ⊆ B ∧ A ≠ B ∧ x ∉ B := by
  obtain ⟨s, hs⟩ := hP
  obtain ⟨hAP, ⟨a, ha⟩, g, hg, he⟩ := hA
  have hz : ∀ y ∈ A, g y = 0 := by
    intro y hy
    rw [he] at hy
    exact hy.2
  have hxg : 0 < g x := by
    apply lt_of_le_of_ne (hg x hx)
    intro h
    apply hxA
    rw [he]
    exact ⟨hx, h.symm⟩
  let W := vectorSpan ℝ A ⊔ ℝ ∙ (x - a)
  have hW : Module.finrank ℝ W < affineDim P := by
    have hxa : x - a ≠ 0 := sub_ne_zero.mpr (by
      intro h
      exact hxA (h.symm ▸ ha))
    have h1 : Module.finrank ℝ (ℝ ∙ (x - a)) = 1 := by
      apply finrank_span_singleton
      exact hxa
    have hh := Submodule.finrank_sup_add_finrank_inf_eq
      (vectorSpan ℝ A) (ℝ ∙ (x - a))
    rw [h1] at hh
    unfold W
    unfold affineDim at *
    omega
  obtain ⟨y, hy, hyW⟩ : ∃ y ∈ P, y - a ∉ W := by
    by_contra hn
    have hall (y : Fin n → ℝ) (hy : y ∈ P) : y - a ∈ W := by
      by_contra h
      exact hn ⟨y, hy, h⟩
    have hle : vectorSpan ℝ P ≤ W := by
      rw [vectorSpan_def]
      apply Submodule.span_le.mpr
      rintro _ ⟨u, hu, v, hv, rfl⟩
      change u - v ∈ W
      rw [show u - v = (u - a) - (v - a) by abel]
      exact W.sub_mem (hall u hu) (hall v hv)
    exact (not_lt_of_ge (Submodule.finrank_mono hle)) hW
  obtain ⟨l, hl, hly⟩ := linearSeparator W hyW
  let f := l.toAffineMap - AffineMap.const ℝ (Fin n → ℝ) (l a)
  have hf (z : Fin n → ℝ) : f z = l (z - a) := by
    change l z - l a = l (z - a)
    rw [map_sub]
  have hfA (z : Fin n → ℝ) (hzA : z ∈ A) : f z = 0 := by
    rw [hf]
    exact hl _ ((show vectorSpan ℝ A ≤ W from le_sup_left)
      (vsub_mem_vectorSpan ℝ hzA ha))
  have hfx : f x = 0 := by
    rw [hf]
    apply hl
    exact (show ℝ ∙ (x - a) ≤ W from le_sup_right)
      (Submodule.mem_span_singleton_self _)
  let T := s.filter fun z => 0 < f z
  have hT : T.Nonempty := by
    by_contra hn
    have hneg : ∀ z ∈ (s : Set (Fin n → ℝ)), 0 ≤ (-f) z := by
      intro z hz
      change 0 ≤ -f z
      exact neg_nonneg.mpr (le_of_not_gt
        (fun h => hn ⟨z, Finset.mem_filter.mpr ⟨hz, h⟩⟩))
    have hy' := nonnegativeHull (-f) hneg y (hs ▸ hy)
    change 0 ≤ -f y at hy'
    rw [hf] at hy'
    linarith
  obtain ⟨z, hzT, hmin⟩ := Finset.exists_min_image T (fun u => g u / f u) hT
  obtain ⟨hzs, hfz⟩ := Finset.mem_filter.mp hzT
  have hsP : (s : Set (Fin n → ℝ)) ⊆ P := hs.symm ▸ subset_convexHull ℝ _
  let c := g z / f z
  have hc : 0 ≤ c := div_nonneg (hg z (hsP hzs)) hfz.le
  let p := g - c • f
  have hp (u : Fin n → ℝ) : p u = g u - c * f u := rfl
  have hpP : ∀ u ∈ P, 0 ≤ p u := by
    rw [hs]
    apply nonnegativeHull
    intro u hu
    rw [hp]
    by_cases hfu : 0 < f u
    · exact sub_nonneg.mpr ((le_div_iff₀ hfu).mp
        (hmin u (Finset.mem_filter.mpr ⟨hu, hfu⟩)))
    · exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hc
        (le_of_not_gt hfu)).trans (hg u (hsP hu)))
  let B := {u ∈ P | p u = 0}
  have hAB : A ⊆ B := by
    intro u hu
    refine ⟨hAP hu, ?_⟩
    rw [hp, hz u hu, hfA u hu, mul_zero, sub_zero]
  refine ⟨B, ⟨fun _ h => h.1, ⟨a, hAB ha⟩, p, hpP, rfl⟩, hAB, ?_, ?_⟩
  · intro h
    have hzB : z ∈ B := by
      refine ⟨hsP hzs, ?_⟩
      rw [hp]
      unfold c
      rw [div_mul_cancel₀ _ hfz.ne', sub_self]
    have hzA : z ∈ A := h.symm ▸ hzB
    exact hfz.ne' (hfA z hzA)
  · intro h
    have hpx := h.2
    rw [hp, hfx, mul_zero, sub_zero] at hpx
    exact hxg.ne' hpx

private lemma facetAvoid (hP : IsPolytope P)
    {A : Set (Fin n → ℝ)} (hA : IsFace P A)
    {x : Fin n → ℝ} (hx : x ∈ P) (hxA : x ∉ A) :
    ∃ B : Set (Fin n → ℝ), IsFacet P B ∧ A ⊆ B ∧ x ∉ B := by
  let T := {B : Set (Fin n → ℝ) | IsFace P B ∧ A ⊆ B ∧ x ∉ B}
  have hf : T.Finite := (faceFinite hP).subset (fun _ h => h.1)
  have ha : A ∈ hf.toFinset := hf.mem_toFinset.mpr ⟨hA, Set.Subset.rfl, hxA⟩
  obtain ⟨B, hb, hmax⟩ := Finset.exists_max_image hf.toFinset affineDim ⟨A, ha⟩
  obtain ⟨hB, hAB, hxB⟩ := hf.mem_toFinset.mp hb
  have hne : B ≠ P := by
    intro he
    exact hxB (he.symm ▸ hx)
  have hlt := faceDimStrict hB hB.1 Set.Subset.rfl hne
  refine ⟨B, ⟨hB, hne, ?_⟩, hAB, hxB⟩
  by_contra hn
  obtain ⟨C, hC, hBC, hneBC, hxC⟩ :=
    enlargeFace hP hB hx hxB (by omega)
  have hc : C ∈ hf.toFinset :=
    hf.mem_toFinset.mpr ⟨hC, hAB.trans hBC, hxC⟩
  exact (not_lt_of_ge (hmax C hc)) (faceDimStrict hB hBC hC.1 hneBC)

private lemma polytopePresentation (hP : IsFullDimPolytope P) :
    Nonempty (Presentation P) := by
  let hf := facetFinite hP.1
  refine ⟨{
    dim := fullDimension hP
    vertices := polyVertices hP.1
    faceVertices := fun _ h => faceExtreme h
    edgeVertices := ?_
    facets := hf.toFinset
    mem_facets := fun _ => hf.mem_toFinset
    intersection := ?_
  }⟩
  · intro A hA hd
    exact positiveDimensionVertices (facePoly hP.1 hA) (by omega)
  · intro A hA x hx hall
    have hface : IsFace P A := by
      rcases hA with h | ⟨v, hv, rfl⟩
      · exact h
      · exact vertexFace hP.1 hv
    by_contra hn
    obtain ⟨B, hB, hAB, hxB⟩ := facetAvoid hP.1 hface hx hn
    exact hxB (hall B (hf.mem_toFinset.mpr hB) hAB)

private lemma faceTrans {A B : Set (Fin n → ℝ)}
    (hP : IsPolytope P) (hB : IsFace P B) (hA : IsFace B A) :
    IsFace P A := by
  have hc := faceConvex (faceConvex (polyConvex hP) hB) hA
  obtain ⟨s, hs⟩ := hP
  have hsP : (s : Set (Fin n → ℝ)) ⊆ P := hs.symm ▸ subset_convexHull ℝ _
  obtain ⟨hBP, _, g, hg, heB⟩ := hB
  obtain ⟨hAB, hne, f, hf, heA⟩ := hA
  let T := s.filter fun y => 0 < g y
  have hbound : ∃ c : ℝ, ∀ y ∈ T, -f y / g y < c := by
    by_cases ht : T.Nonempty
    · obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image T (fun y => -f y / g y) ht
      exact ⟨-f z / g z + 1, fun y hy => lt_of_le_of_lt (hmax y hy)
        (lt_add_one _)⟩
    · exact ⟨0, fun y hy => (ht ⟨y, hy⟩).elim⟩
  obtain ⟨c, hbound⟩ := hbound
  let p := f + c • g
  have hp (y : Fin n → ℝ) : p y = f y + c * g y := rfl
  apply exposeGenerators hs (hAB.trans hBP) hne hc p
  · intro y hy
    have hyB := hAB hy
    rw [heA] at hy
    rw [heB] at hyB
    rw [hp, hy.2, hyB.2, mul_zero, add_zero]
  · intro y hy hyA
    rw [hp]
    by_cases hyB : y ∈ B
    · have hfy : 0 < f y := by
        refine lt_of_le_of_ne (hf y hyB) ?_
        intro he
        apply hyA
        rw [heA]
        exact ⟨hyB, he.symm⟩
      rw [heB] at hyB
      rwa [hyB.2, mul_zero, add_zero]
    · have hgy : 0 < g y := by
        refine lt_of_le_of_ne (hg y (hsP hy)) ?_
        intro he
        apply hyB
        rw [heB]
        exact ⟨hsP hy, he.symm⟩
      have hh := (div_lt_iff₀ hgy).mp
        (hbound y (Finset.mem_filter.mpr ⟨hy, hgy⟩))
      linarith

private lemma chartMix {m : ℕ}
    (f : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ))
    (x y : Fin n → ℝ) (a b : ℝ) (hab : a + b = 1) :
    f (a • x + b • y) = a • f x + b • f y := by
  have h := f.map_vadd y (a • (x - y))
  change f (a • (x - y) + y) = f.linear (a • (x - y)) + f y at h
  have hd := f.map_vadd y (x - y)
  change f (x - y + y) = f.linear (x - y) + f y at hd
  rw [sub_add_cancel] at hd
  rw [map_smul, ← sub_eq_of_eq_add hd] at h
  rw [show b = 1 - a by linarith]
  rw [show a • x + (1 - a) • y = a • (x - y) + y by module, h]
  module

private lemma chartPoly {m : ℕ}
    (f : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ))
    {A : Set (Fin n → ℝ)} (hA : IsPolytope A) :
    IsPolytope (f '' A) := by
  obtain ⟨s, rfl⟩ := hA
  refine ⟨s.image f, ?_⟩
  rw [Finset.coe_image]
  apply Set.Subset.antisymm
  · have hsub : convexHull ℝ (s : Set (Fin n → ℝ)) ⊆
        f ⁻¹' convexHull ℝ (f '' (s : Set (Fin n → ℝ))) := by
      apply convexHull_min
      · intro x hx
        exact subset_convexHull ℝ _ ⟨x, hx, rfl⟩
      · intro x hx y hy a b ha hb hab
        change f (a • x + b • y) ∈ convexHull ℝ _
        rw [chartMix f x y a b hab]
        exact (convex_convexHull ℝ _) hx hy ha hb hab
    rintro _ ⟨x, hx, rfl⟩
    exact hsub hx
  · apply convexHull_min
    · exact Set.image_mono (subset_convexHull ℝ _)
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
      exact ⟨a • x + b • y, (convex_convexHull ℝ _) hx hy ha hb hab,
        chartMix f x y a b hab⟩

private lemma chartRetract {m : ℕ}
    (f : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ))
    (r : (Fin m → ℝ) →ᵃ[ℝ] (Fin n → ℝ))
    {A : Set (Fin n → ℝ)} (hr : ∀ x ∈ A, r (f x) = x) :
    r '' (f '' A) = A := by
  ext x
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, h⟩
    rw [hr y hy] at h
    exact h ▸ hy
  · intro hx
    exact ⟨f x, ⟨x, hx, rfl⟩, hr x hx⟩

private lemma chartDimLe {m : ℕ}
    (f : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ))
    (A : Set (Fin n → ℝ)) :
    affineDim (f '' A) ≤ affineDim A := by
  let W := vectorSpan ℝ A
  let l := f.linear.comp W.subtype
  have hsub : vectorSpan ℝ (f '' A) ≤ LinearMap.range l := by
    rw [vectorSpan_def]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨⟨x - y, vsub_mem_vectorSpan ℝ hx hy⟩, ?_⟩
    change f.linear (x - y) = f x - f y
    have hh := f.map_vadd y (x - y)
    change f (x - y + y) = f.linear (x - y) + f y at hh
    rw [sub_add_cancel] at hh
    exact (sub_eq_of_eq_add hh).symm
  exact (Submodule.finrank_mono hsub).trans (LinearMap.finrank_range_le l)

private lemma chartDim {m : ℕ}
    (f : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ))
    (r : (Fin m → ℝ) →ᵃ[ℝ] (Fin n → ℝ))
    {A : Set (Fin n → ℝ)} (hr : ∀ x ∈ A, r (f x) = x) :
    affineDim (f '' A) = affineDim A := by
  apply le_antisymm (chartDimLe f A)
  have h := chartDimLe r (f '' A)
  rwa [chartRetract f r hr] at h

private lemma chartExtreme {m : ℕ}
    (f : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ))
    (r : (Fin m → ℝ) →ᵃ[ℝ] (Fin n → ℝ))
    {A : Set (Fin n → ℝ)} (hc : Convex ℝ A)
    (hr : ∀ x ∈ A, r (f x) = x) :
    (f '' A).extremePoints ℝ = f '' (A.extremePoints ℝ) := by
  have hinj : Set.InjOn f A := by
    intro x hx y hy he
    rw [← hr x hx, ← hr y hy, he]
  ext z
  constructor
  · intro hz
    obtain ⟨x, hx, rfl⟩ := hz.1
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    intro u hu v hv hm
    apply hinj hu hx
    apply hz.2 (show f u ∈ f '' A from ⟨u, hu, rfl⟩)
      (show f v ∈ f '' A from ⟨v, hv, rfl⟩)
    obtain ⟨a, b, ha, hb, hab, he⟩ := hm
    refine ⟨a, b, ha, hb, hab, ?_⟩
    rw [← chartMix f u v a b hab, he]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ ⟨a, b, ha, hb, hab, he⟩
    apply congrArg f
    apply hx.2 hu hv
    refine ⟨a, b, ha, hb, hab, hinj (hc hu hv ha.le hb.le hab) hx.1 ?_⟩
    rw [chartMix f u v a b hab]
    exact he

private lemma chartCard {m : ℕ}
    (f : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ))
    (r : (Fin m → ℝ) →ᵃ[ℝ] (Fin n → ℝ))
    {A : Set (Fin n → ℝ)} (hc : Convex ℝ A)
    (hr : ∀ x ∈ A, r (f x) = x) :
    ((f '' A).extremePoints ℝ).ncard = (A.extremePoints ℝ).ncard := by
  rw [chartExtreme f r hc hr]
  have hinj : Set.InjOn f (A.extremePoints ℝ) := by
    intro x hx y hy he
    rw [← hr x hx.1, ← hr y hy.1, he]
  exact hinj.ncard_image

private lemma chartTwoFace {m : ℕ}
    (f : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ))
    (r : (Fin m → ℝ) →ᵃ[ℝ] (Fin n → ℝ))
    {A F : Set (Fin n → ℝ)} (hr : ∀ x ∈ A, r (f x) = x)
    (hF : IsTwoFace A F) :
    IsTwoFace (f '' A) (f '' F) := by
  refine ⟨?_, (chartDim f r (A := F) (fun x hx => hr x (hF.1.1 hx))).trans hF.2⟩
  obtain ⟨hsub, hne, g, hg, he⟩ := hF.1
  refine ⟨Set.image_mono hsub, hne.image f, g.comp r, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    change 0 ≤ g (r (f x))
    rw [hr x hx]
    exact hg x hx
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxA := hsub hx
      refine ⟨⟨x, hxA, rfl⟩, ?_⟩
      change g (r (f x)) = 0
      rw [hr x hxA]
      rw [he] at hx
      exact hx.2
    · rintro ⟨⟨x, hx, rfl⟩, hz⟩
      change g (r (f x)) = 0 at hz
      rw [hr x hx] at hz
      refine ⟨x, ?_, rfl⟩
      rw [he]
      exact ⟨hx, hz⟩

private lemma restrictFace {B R : Set (Fin n → ℝ)}
    (hB : B ⊆ P) (hR : IsFace P R) (hRB : R ⊆ B) :
    IsFace B R := by
  obtain ⟨_, hne, g, hg, he⟩ := hR
  refine ⟨hRB, hne, g, fun x hx => hg x (hB hx), ?_⟩
  ext x
  constructor
  · intro hx
    refine ⟨hRB hx, ?_⟩
    rw [he] at hx
    exact hx.2
  · intro hx
    rw [he]
    exact ⟨hB hx.1, hx.2⟩

private lemma chartSection {m : ℕ} {B : Set (Fin n → ℝ)}
    (hP : IsPolytope P) (hnt : HasNoTriangularTwoFace P)
    (hB : IsFace P B)
    (f : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ))
    (r : (Fin m → ℝ) →ᵃ[ℝ] (Fin n → ℝ))
    (hr : ∀ x ∈ B, r (f x) = x)
    (hfull : (interior (f '' B)).Nonempty)
    {Γ : AddSubgroup (Fin m → ℝ)} (hΓ : IsFullLattice Γ)
    {o : Fin n → ℝ} (ho : o ∈ B.extremePoints ℝ)
    (hlat : ∀ x ∈ B.extremePoints ℝ, f x - f o ∈ Γ) :
    IsLatticePolytope Γ (f '' B) ∧ HasNoTriangularTwoFace (f '' B) ∧
    (∀ R : Set (Fin n → ℝ), IsTwoFace P R →
      5 ≤ (R.extremePoints ℝ).ncard → R ⊆ B → LargeFace (f '' B)) := by
  have hc := faceConvex (polyConvex hP) hB
  have hp := chartPoly f (facePoly hP hB)
  have he := chartExtreme f r hc hr
  have hinv : ∀ y ∈ f '' B, f (r y) = y := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hr x hx]
  refine ⟨⟨⟨hp, hfull⟩, hΓ, f o, ?_, ?_⟩, ?_, ?_⟩
  · rw [he]
    exact ⟨o, ho, rfl⟩
  · intro y hy
    rw [he] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact hlat x hx
  · intro T hT
    have hh := chartTwoFace r f hinv hT
    rw [chartRetract f r hr] at hh
    have hmin := hnt (r '' T) ⟨faceTrans hP hB hh.1, hh.2⟩
    have hcT := faceConvex (polyConvex hp) hT.1
    rw [chartCard r f hcT (fun x hx => hinv x (hT.1.1 hx))] at hmin
    exact hmin
  · intro R hR h5 hRB
    have hR' : IsTwoFace B R := ⟨restrictFace hB.1 hR.1 hRB, hR.2⟩
    refine ⟨f '' R, chartTwoFace f r hr hR', ?_⟩
    rw [chartCard f r (faceConvex (polyConvex hP) hR.1)
      (fun x hx => hr x (hRB hx))]
    exact h5

private noncomputable def rowDet (v : Fin n → (Fin n → ℝ)) : ℝ :=
  (Matrix.of v).det

private lemma rowDet_sum (v : Fin n → (Fin n → ℝ))
    (a : Fin n → Fin n → ℝ) :
    rowDet (fun i => ∑ j, a i j • v j) = rowDet a * rowDet v := by
  have he : Matrix.of (fun i => ∑ j, a i j • v j) =
      Matrix.of a * Matrix.of v := by
    ext i j
    simp [Matrix.mul_apply, Finset.sum_apply]
  unfold rowDet
  rw [he, Matrix.det_mul]

private lemma rowDet_replace (v : Fin n → (Fin n → ℝ))
    (i : Fin n) (a : Fin n → ℝ) :
    rowDet (Function.update v i (∑ j, a j • v j)) = a i * rowDet v := by
  exact Matrix.det_updateRow_sum (Matrix.of v) i a

private lemma coordinateExpansion (b : Module.Basis (Fin n) ℝ (Fin n → ℝ))
    (x : Fin n → ℝ) :
    ∑ i, b.equivFun x i • b i = x := by
  exact b.sum_repr x

private lemma coordinateBasis (b : Module.Basis (Fin n) ℝ (Fin n → ℝ))
    (i j : Fin n) :
    b.equivFun (b i) j = if i = j then 1 else 0 := by
  simp [Module.Basis.equivFun_apply, Finsupp.single_apply, eq_comm]

private lemma rowDet_basis_ne (b : Module.Basis (Fin n) ℝ (Fin n → ℝ)) :
    rowDet b ≠ 0 := by
  let a := fun i : Fin n => b.equivFun (Pi.single i (1 : ℝ))
  have he : (fun i => ∑ j, a i j • b j) =
      (fun i : Fin n => Pi.single i (1 : ℝ)) := by
    funext i
    exact coordinateExpansion b _
  have h := rowDet_sum (⇑b) a
  rw [he] at h
  have hid : Matrix.of (fun i : Fin n => Pi.single i (1 : ℝ)) =
      (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    simp [Pi.single_apply, Matrix.one_apply, eq_comm]
  unfold rowDet at h
  rw [hid, Matrix.det_one] at h
  intro hz
  unfold rowDet at hz
  rw [hz, mul_zero] at h
  exact one_ne_zero h

private lemma basisFromIndependent (v : Fin n → (Fin n → ℝ))
    (hv : LinearIndependent ℝ v) :
    ∃ b : Module.Basis (Fin n) ℝ (Fin n → ℝ), ⇑b = v := by
  have hc : Fintype.card (Fin n) = Module.finrank ℝ (Fin n → ℝ) := by simp
  exact ⟨basisOfLinearIndependentOfCardEqFinrank' v hv hc,
    coe_basisOfLinearIndependentOfCardEqFinrank' v hv hc⟩

private lemma basisFromDet (v : Fin n → (Fin n → ℝ)) (hv : rowDet v ≠ 0) :
    ∃ b : Module.Basis (Fin n) ℝ (Fin n → ℝ), ⇑b = v := by
  apply basisFromIndependent
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have h := rowDet_replace v i a
  have h0 := rowDet_replace v i 0
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_mul] at h0
  rw [ha, h0] at h
  exact (mul_eq_zero.mp h.symm).resolve_right hv

private lemma replaceBasis (b : Module.Basis (Fin n) ℝ (Fin n → ℝ))
    (i : Fin n) (z : Fin n → ℝ) (hz : b.equivFun z i ≠ 0) :
    ∃ b' : Module.Basis (Fin n) ℝ (Fin n → ℝ),
      ⇑b' = Function.update (⇑b) i z ∧
      rowDet b' = b.equivFun z i * rowDet b := by
  have he := rowDet_replace (⇑b) i (b.equivFun z)
  rw [coordinateExpansion] at he
  obtain ⟨b', hb'⟩ := basisFromDet (Function.update (⇑b) i z)
    (by rw [he]; exact mul_ne_zero hz (rowDet_basis_ne b))
  exact ⟨b', hb', by rw [hb', he]⟩

private lemma fullLatticeBasis (hΛ : IsFullLattice Λ) :
    ∃ b : Module.Basis (Fin n) ℝ (Fin n → ℝ),
      (Λ : Set (Fin n → ℝ)) =
        (Submodule.span ℤ (Set.range b) : Set (Fin n → ℝ)) := by
  obtain ⟨v, hv, he⟩ := hΛ
  obtain ⟨b, hb⟩ := basisFromIndependent v hv
  exact ⟨b, by rw [hb]; exact he⟩

private lemma basisInLattice (b : Module.Basis (Fin n) ℝ (Fin n → ℝ))
    (hb : (Λ : Set (Fin n → ℝ)) =
      (Submodule.span ℤ (Set.range b) : Set (Fin n → ℝ))) :
    ∀ i, b i ∈ Λ := by
  intro i
  change b i ∈ (Λ : Set (Fin n → ℝ))
  rw [hb]
  exact Submodule.subset_span (Set.mem_range_self i)

private lemma integralCoordinates (b : Module.Basis (Fin n) ℝ (Fin n → ℝ))
    (hb : (Λ : Set (Fin n → ℝ)) =
      (Submodule.span ℤ (Set.range b) : Set (Fin n → ℝ)))
    {u : Fin n → ℝ} (hu : u ∈ Λ) (i : Fin n) :
    ∃ k : ℤ, b.equivFun u i = k := by
  have hm : u ∈ Submodule.span ℤ (Set.range b) := by
    change u ∈ (Λ : Set (Fin n → ℝ)) at hu
    rw [hb] at hu
    exact hu
  clear hu
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    refine ⟨if j = i then 1 else 0, ?_⟩
    rw [coordinateBasis]
    split_ifs <;> simp
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨c, hc⟩ := hy
    exact ⟨a + c, by rw [map_add, Pi.add_apply, ha, hc, Int.cast_add]⟩
  | smul k x _ hx =>
    obtain ⟨a, ha⟩ := hx
    refine ⟨k * a, ?_⟩
    rw [map_zsmul, Pi.smul_apply, zsmul_eq_mul, ha, Int.cast_mul]

private lemma spanFromCoordinates (b : Module.Basis (Fin n) ℝ (Fin n → ℝ))
    (hv : ∀ i, b i ∈ Λ)
    (hc : ∀ u ∈ Λ, ∀ i, ∃ k : ℤ, b.equivFun u i = k) :
    (Λ : Set (Fin n → ℝ)) =
      (Submodule.span ℤ (Set.range b) : Set (Fin n → ℝ)) := by
  apply Set.Subset.antisymm
  · intro u hu
    change u ∈ Submodule.span ℤ (Set.range b)
    rw [← coordinateExpansion b u]
    apply Submodule.sum_mem
    intro i _
    obtain ⟨k, hk⟩ := hc u hu i
    rw [hk, Int.cast_smul_eq_zsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  · intro u hu
    change u ∈ Submodule.span ℤ (Set.range b) at hu
    change u ∈ Λ
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hv i
    | zero => exact Λ.zero_mem
    | add x y _ _ hx hy => exact Λ.add_mem hx hy
    | smul k x _ hx => exact Λ.zsmul_mem hx k

private lemma determinantMultiple (b : Module.Basis (Fin n) ℝ (Fin n → ℝ))
    (hb : (Λ : Set (Fin n → ℝ)) =
      (Submodule.span ℤ (Set.range b) : Set (Fin n → ℝ)))
    (v : Fin n → (Fin n → ℝ)) (hv : ∀ i, v i ∈ Λ) :
    ∃ k : ℕ, |rowDet v| = (k : ℝ) * |rowDet b| := by
  have hex : ∀ i j, ∃ k : ℤ, b.equivFun (v i) j = k :=
    fun i j => integralCoordinates b hb (hv i) j
  choose a ha using hex
  let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of a
  let c := fun i j => (a i j : ℝ)
  have he : (fun i => ∑ j, c i j • b j) = v := by
    funext i
    simp only [c, ← ha]
    exact coordinateExpansion b _
  have hm := rowDet_sum (⇑b) c
  rw [he] at hm
  have hcast : rowDet c = (A.det : ℝ) := by
    exact ((Int.castRingHom ℝ).map_det A).symm
  rw [hm, hcast, abs_mul]
  refine ⟨A.det.natAbs, ?_⟩
  have habs : |(A.det : ℝ)| = (A.det.natAbs : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [habs]

private lemma covolumeOfBasis (b : Module.Basis (Fin n) ℝ (Fin n → ℝ))
    (hb : (Λ : Set (Fin n → ℝ)) =
      (Submodule.span ℤ (Set.range b) : Set (Fin n → ℝ))) :
    latticeCovolume Λ = |rowDet b| := by
  have ht (a : Module.Basis (Fin n) ℝ (Fin n → ℝ)) :
      |Matrix.det (Matrix.of (fun i j => a j i))| = |rowDet a| := by
    change |(Matrix.of (⇑a)).transpose.det| = |(Matrix.of (⇑a)).det|
    rw [Matrix.det_transpose]
  unfold latticeCovolume
  apply le_antisymm
  · apply csInf_le
    · refine ⟨0, ?_⟩
      rintro r ⟨a, _, rfl⟩
      exact abs_nonneg _
    · exact ⟨b, hb, (ht b).symm⟩
  · apply le_csInf
    · exact ⟨_, b, hb, rfl⟩
    · rintro r ⟨a, ha, rfl⟩
      rw [ht]
      obtain ⟨k, hk⟩ := determinantMultiple b hb (⇑a) (basisInLattice a ha)
      have hk0 : k ≠ 0 := by
        intro h
        rw [h, Nat.cast_zero, zero_mul] at hk
        exact (abs_ne_zero.mpr (rowDet_basis_ne a)) hk
      have hk1 : (1 : ℝ) ≤ k := by
        exact_mod_cast (show 1 ≤ k by omega)
      rw [hk]
      simpa using mul_le_mul_of_nonneg_right hk1 (abs_nonneg (rowDet b))

private lemma standardLattice (d : ℕ) :
    ∃ Γ : AddSubgroup (Fin d → ℝ),
      IsFullLattice Γ ∧ latticeCovolume Γ = 1 ∧
      ∀ x : Fin d → ℝ, (∀ i, ∃ k : ℤ, x i = k) → x ∈ Γ := by
  let b := Pi.basisFun ℝ (Fin d)
  let Γ := (Submodule.span ℤ (Set.range b)).toAddSubgroup
  have hb : (Γ : Set (Fin d → ℝ)) =
      (Submodule.span ℤ (Set.range b) : Set (Fin d → ℝ)) := rfl
  refine ⟨Γ, ⟨⇑b, b.linearIndependent, hb⟩, ?_, ?_⟩
  · rw [covolumeOfBasis b hb]
    have he : Matrix.of (⇑b) = (1 : Matrix (Fin d) (Fin d) ℝ) := by
      ext i j
      simp [b, Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply, eq_comm]
    unfold rowDet
    rw [he, Matrix.det_one, abs_one]
  · intro x hx
    change x ∈ Submodule.span ℤ (Set.range b)
    have he : (∑ i, x i • b i) = x := by
      ext j
      simp [Finset.sum_apply, b, Pi.basisFun_apply, Pi.single_apply]
    rw [← he]
    apply Submodule.sum_mem
    intro i _
    obtain ⟨k, hk⟩ := hx i
    rw [hk, Int.cast_smul_eq_zsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

private def Adapted {d : ℕ} (Γ : AddSubgroup (Fin (d + 1) → ℝ))
    (l : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ)
    (b : Module.Basis (Fin (d + 1)) ℝ (Fin (d + 1) → ℝ)) : Prop :=
  (∀ i, b i ∈ Γ) ∧ l (b 0) < 0 ∧ ∀ i, i ≠ 0 → l (b i) = 0

private lemma adaptedFormula {d : ℕ} {Γ : AddSubgroup (Fin (d + 1) → ℝ)}
    {l : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ}
    {b : Module.Basis (Fin (d + 1)) ℝ (Fin (d + 1) → ℝ)}
    (hb : Adapted Γ l b) (x : Fin (d + 1) → ℝ) :
    l x = b.equivFun x 0 * l (b 0) := by
  calc
    l x = l (∑ i, b.equivFun x i • b i) :=
      congrArg l (coordinateExpansion b x).symm
    _ = _ := by
      rw [map_sum, Finset.sum_eq_single 0]
      · rw [map_smul, smul_eq_mul]
      · intro i _ hi
        rw [map_smul, hb.2.2 i hi, smul_zero]
      · simp

private lemma negativeFirst {d : ℕ} {Γ : AddSubgroup (Fin (d + 1) → ℝ)}
    (hΓ : IsFullLattice Γ) (l : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ)
    (hp : ∃ x, 0 < l x) :
    ∃ b : Module.Basis (Fin (d + 1)) ℝ (Fin (d + 1) → ℝ),
      (∀ i, b i ∈ Γ) ∧ l (b 0) < 0 := by
  obtain ⟨a, ha⟩ := fullLatticeBasis hΓ
  have hmem := basisInLattice a ha
  obtain ⟨i, hi⟩ : ∃ i, l (a i) ≠ 0 := by
    by_contra hn
    obtain ⟨x, hx⟩ := hp
    have he : l x = 0 := by
      rw [← coordinateExpansion a x, map_sum]
      apply Finset.sum_eq_zero
      intro j _
      have hz : l (a j) = 0 := by
        by_contra h
        exact hn ⟨j, h⟩
      rw [map_smul, hz, smul_zero]
    exact hx.ne' he
  let b := a.reindex (Equiv.swap i 0)
  have hb (j : Fin (d + 1)) : b j ∈ Γ := by
    simp only [b, Module.Basis.reindex_apply]
    exact hmem _
  have h0 : l (b 0) ≠ 0 := by simpa [b] using hi
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · exact ⟨b, hb, hneg⟩
  · have hc : b.equivFun (-b 0) 0 ≠ 0 := by
      rw [map_neg, Pi.neg_apply, coordinateBasis, if_pos rfl]
      norm_num
    obtain ⟨b', he, _⟩ := replaceBasis b 0 (-b 0) hc
    refine ⟨b', ?_, ?_⟩
    · intro j
      rw [he]
      by_cases hj : j = 0
      · subst j
        rw [Function.update_self]
        exact Γ.neg_mem (hb _)
      · rw [Function.update_of_ne hj]
        exact hb _
    · rw [he, Function.update_self, map_neg]
      exact neg_neg_of_pos hpos

private lemma facetCoordinateWitness {d : ℕ}
    {Γ : AddSubgroup (Fin (d + 1) → ℝ)}
    {B : Set (Fin (d + 1) → ℝ)}
    (hB : IsPolytope B) (hd : affineDim B = d)
    {o : Fin (d + 1) → ℝ} (ho : o ∈ B)
    (hlat : ∀ x ∈ B.extremePoints ℝ, x - o ∈ Γ)
    (l : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ)
    (hl : vectorSpan ℝ B ≤ LinearMap.ker l)
    (b : Module.Basis (Fin (d + 1)) ℝ (Fin (d + 1) → ℝ))
    (hb : l (b 0) < 0) (i : Fin (d + 1)) (hi : i ≠ 0) :
    ∃ u ∈ Γ, l u = 0 ∧ b.equivFun u i ≠ 0 := by
  let f : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.proj i).comp b.equivFun.toLinearMap
  by_contra hn
  have hz (x : Fin (d + 1) → ℝ) (hx : x ∈ B.extremePoints ℝ) :
      f (x - o) = 0 := by
    by_contra he
    exact hn ⟨x - o, hlat x hx, hl (vsub_mem_vectorSpan ℝ hx.1 ho), he⟩
  let p := f.toAffineMap - AffineMap.const ℝ (Fin (d + 1) → ℝ) (f o)
  have hp (x : Fin (d + 1) → ℝ) : p x = f (x - o) := by
    change f x - f o = f (x - o)
    rw [map_sub]
  have hall : ∀ x ∈ B, p x = 0 := by
    have hsub : B ⊆ {x | p x = 0} := by
      rw [← polyVertexHull hB]
      apply convexHull_min
      · intro x hx
        exact (hp x).trans (hz x hx)
      · intro x hx y hy a c ha hc hac
        change p x = 0 at hx
        change p y = 0 at hy
        change p (a • x + c • y) = 0
        rw [affineMix p x y a c hac, hx, hy]
        ring
    exact fun _ hx => hsub hx
  have hsub : vectorSpan ℝ B ≤ LinearMap.ker f := by
    rw [vectorSpan_def]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, y, hy, rfl⟩
    change f (x - y) = 0
    have hx' := (hp x).symm.trans (hall x hx)
    have hy' := (hp y).symm.trans (hall y hy)
    rw [show x - y = (x - o) - (y - o) by abel, map_sub, hx', hy', sub_zero]
  have hlt : vectorSpan ℝ B < LinearMap.ker f := by
    refine lt_of_le_of_ne hsub ?_
    intro he
    have hm : b 0 ∈ vectorSpan ℝ B := by
      rw [he]
      change b.equivFun (b 0) i = 0
      rw [coordinateBasis, if_neg (Ne.symm hi)]
    exact hb.ne (hl hm)
  have hlt' : LinearMap.ker f < ⊤ := by
    refine lt_of_le_of_ne le_top ?_
    intro he
    have hm : b i ∈ LinearMap.ker f := by rw [he]; trivial
    change b.equivFun (b i) i = 0 at hm
    rw [coordinateBasis, if_pos rfl] at hm
    exact one_ne_zero hm
  have h1 := Submodule.finrank_lt_finrank_of_lt hlt
  have h2 := Submodule.finrank_lt_finrank_of_lt hlt'
  have ht : Module.finrank ℝ (⊤ : Submodule ℝ (Fin (d + 1) → ℝ)) = d + 1 := by
    simp
  unfold affineDim at hd
  omega

private lemma adaptedExists {d : ℕ} {Γ : AddSubgroup (Fin (d + 1) → ℝ)}
    (hΓ : IsFullLattice Γ) {B : Set (Fin (d + 1) → ℝ)}
    (hB : IsPolytope B) (hd : affineDim B = d)
    {o : Fin (d + 1) → ℝ} (ho : o ∈ B)
    (hlat : ∀ x ∈ B.extremePoints ℝ, x - o ∈ Γ)
    (l : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ)
    (hl : vectorSpan ℝ B ≤ LinearMap.ker l)
    (hp : ∃ x, 0 < l x) :
    ∃ b : Module.Basis (Fin (d + 1)) ℝ (Fin (d + 1) → ℝ),
      Adapted Γ l b := by
  have hex (s : Finset (Fin (d + 1))) :
      ∃ b : Module.Basis (Fin (d + 1)) ℝ (Fin (d + 1) → ℝ),
        (∀ i, b i ∈ Γ) ∧ l (b 0) < 0 ∧ ∀ i ∈ s, i ≠ 0 → l (b i) = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨b, hb, hneg⟩ := negativeFirst hΓ l hp
      exact ⟨b, hb, hneg, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨b, hb, hneg, hs⟩ := ih
      by_cases hi0 : i = 0
      · refine ⟨b, hb, hneg, ?_⟩
        intro j hj hj0
        rcases Finset.mem_insert.mp hj with he | hm
        · exact (hj0 (he.trans hi0)).elim
        · exact hs j hm hj0
      obtain ⟨u, hu, hzu, hcu⟩ :=
        facetCoordinateWitness hB hd ho hlat l hl b hneg i hi0
      obtain ⟨b', he, _⟩ := replaceBasis b i u hcu
      refine ⟨b', ?_, ?_, ?_⟩
      · intro j
        rw [he]
        by_cases hji : j = i
        · subst j
          rwa [Function.update_self]
        · rw [Function.update_of_ne hji]
          exact hb _
      · rw [he, Function.update_of_ne (Ne.symm hi0)]
        exact hneg
      · intro j hj hj0
        rw [he]
        rcases Finset.mem_insert.mp hj with hji | hjs
        · subst j
          rwa [Function.update_self]
        · have hji : j ≠ i := by
            intro h
            exact hi (h ▸ hjs)
          rw [Function.update_of_ne hji]
          exact hs j hjs hj0
  obtain ⟨b, hb, hneg, hs⟩ := hex Finset.univ
  exact ⟨b, hb, hneg, fun i => hs i (Finset.mem_univ _)⟩

private lemma minimalAdapted {d : ℕ} {Γ : AddSubgroup (Fin (d + 1) → ℝ)}
    (hΓ : IsFullLattice Γ) (l : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ)
    (hex : ∃ b : Module.Basis (Fin (d + 1)) ℝ (Fin (d + 1) → ℝ),
      Adapted Γ l b) :
    ∃ b : Module.Basis (Fin (d + 1)) ℝ (Fin (d + 1) → ℝ),
      Adapted Γ l b ∧
      ∀ b' : Module.Basis (Fin (d + 1)) ℝ (Fin (d + 1) → ℝ),
        Adapted Γ l b' → |rowDet b| ≤ |rowDet b'| := by
  obtain ⟨a, ha⟩ := fullLatticeBasis hΓ
  let p : ℕ → Prop := fun k =>
    ∃ b : Module.Basis (Fin (d + 1)) ℝ (Fin (d + 1) → ℝ),
      Adapted Γ l b ∧ |rowDet b| = (k : ℝ) * |rowDet a|
  have hp : ∃ k, p k := by
    obtain ⟨b, hb⟩ := hex
    obtain ⟨k, hk⟩ := determinantMultiple a ha (⇑b) hb.1
    exact ⟨k, b, hb, hk⟩
  obtain ⟨b, hb, he⟩ := Nat.find_spec hp
  refine ⟨b, hb, ?_⟩
  intro b' hb'
  obtain ⟨k, hk⟩ := determinantMultiple a ha (⇑b') hb'.1
  have hmin : Nat.find hp ≤ k := Nat.find_min' hp ⟨b', hb', hk⟩
  rw [he, hk]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmin) (abs_nonneg _)

private lemma minimalAdaptedIntegral {d : ℕ}
    {Γ : AddSubgroup (Fin (d + 1) → ℝ)}
    {l : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ}
    {b : Module.Basis (Fin (d + 1)) ℝ (Fin (d + 1) → ℝ)}
    (hb : Adapted Γ l b)
    (hmin : ∀ b' : Module.Basis (Fin (d + 1)) ℝ (Fin (d + 1) → ℝ),
      Adapted Γ l b' → |rowDet b| ≤ |rowDet b'|) :
    ∀ u ∈ Γ, ∀ i, ∃ k : ℤ, b.equivFun u i = k := by
  have haux (u : Fin (d + 1) → ℝ) (hu : u ∈ Γ) (i : Fin (d + 1))
      (hplane : i = 0 ∨ l u = 0) :
      ∃ k : ℤ, b.equivFun u i = k := by
    let k : ℤ := ⌊b.equivFun u i⌋
    let z := u - k • b i
    have hz : z ∈ Γ := Γ.sub_mem hu (Γ.zsmul_mem (hb.1 i) k)
    have he : b.equivFun z i = b.equivFun u i - (k : ℝ) := by
      unfold z
      rw [map_sub, map_zsmul, Pi.sub_apply, Pi.smul_apply, zsmul_eq_mul,
        coordinateBasis, if_pos rfl, mul_one]
    have hle : (k : ℝ) ≤ b.equivFun u i := Int.floor_le _
    have hlt : b.equivFun u i < (k : ℝ) + 1 := Int.lt_floor_add_one _
    refine ⟨k, ?_⟩
    by_contra hn
    have hp : 0 < b.equivFun z i := by
      rw [he]
      exact sub_pos.mpr (lt_of_le_of_ne hle (Ne.symm hn))
    have hs : b.equivFun z i < 1 := by rw [he]; linarith
    obtain ⟨b', he', hdet⟩ := replaceBasis b i z hp.ne'
    have hb' : Adapted Γ l b' := by
      refine ⟨?_, ?_, ?_⟩
      · intro j
        rw [he']
        by_cases hj : j = i
        · subst j
          rwa [Function.update_self]
        · rw [Function.update_of_ne hj]
          exact hb.1 _
      · rw [he']
        by_cases hi : i = 0
        · subst i
          rw [Function.update_self, adaptedFormula hb z]
          exact mul_neg_of_pos_of_neg hp hb.2.1
        · rw [Function.update_of_ne (Ne.symm hi)]
          exact hb.2.1
      · intro j hj
        rw [he']
        by_cases hji : j = i
        · subst j
          rw [Function.update_self]
          have hu0 := hplane.resolve_left hj
          unfold z
          rw [map_sub, map_zsmul, hu0, hb.2.2 i hj, smul_zero, sub_zero]
        · rw [Function.update_of_ne hji]
          exact hb.2.2 j hj
    have hm := hmin b' hb'
    rw [hdet, abs_mul, abs_of_pos hp] at hm
    have hd := abs_pos.mpr (rowDet_basis_ne b)
    have hh := mul_lt_mul_of_pos_right hs hd
    rw [one_mul] at hh
    exact (not_lt_of_ge hm) hh
  intro u hu i
  obtain ⟨k, hk⟩ := haux u hu 0 (Or.inl rfl)
  by_cases hi : i = 0
  · subst i
    exact ⟨k, hk⟩
  let z := u - k • b 0
  have hz : z ∈ Γ := Γ.sub_mem hu (Γ.zsmul_mem (hb.1 0) k)
  have hz0 : l z = 0 := by
    rw [adaptedFormula hb z]
    unfold z
    rw [map_sub, map_zsmul, Pi.sub_apply, Pi.smul_apply, zsmul_eq_mul,
      coordinateBasis, if_pos rfl, mul_one, hk, sub_self, zero_mul]
  obtain ⟨m, hm⟩ := haux z hz i (Or.inr hz0)
  refine ⟨m, ?_⟩
  unfold z at hm
  rw [map_sub, map_zsmul, Pi.sub_apply, Pi.smul_apply, coordinateBasis,
    if_neg (Ne.symm hi), smul_zero, sub_zero] at hm
  exact hm

private lemma adaptedLatticeBasis {d : ℕ}
    {Γ : AddSubgroup (Fin (d + 1) → ℝ)}
    (hΓ : IsFullLattice Γ) {B : Set (Fin (d + 1) → ℝ)}
    (hB : IsPolytope B) (hd : affineDim B = d)
    {o : Fin (d + 1) → ℝ} (ho : o ∈ B)
    (hlat : ∀ x ∈ B.extremePoints ℝ, x - o ∈ Γ)
    (g : (Fin (d + 1) → ℝ) →ᵃ[ℝ] ℝ)
    (hz : ∀ x ∈ B, g x = 0) (hp : ∃ x, 0 < g x) :
    ∃ b : Module.Basis (Fin (d + 1)) ℝ (Fin (d + 1) → ℝ),
      Adapted Γ g.linear b ∧
      (Γ : Set (Fin (d + 1) → ℝ)) =
        (Submodule.span ℤ (Set.range b) : Set (Fin (d + 1) → ℝ)) := by
  obtain ⟨x, hx⟩ := hp
  have hp' : ∃ u, 0 < g.linear u := by
    refine ⟨x - o, ?_⟩
    rw [← affineDifference, hz o ho, sub_zero]
    exact hx
  obtain ⟨b, hb, hmin⟩ := minimalAdapted hΓ g.linear
    (adaptedExists hΓ hB hd ho hlat g.linear (vanishSpan g hz) hp')
  exact ⟨b, hb, spanFromCoordinates b hb.1 (minimalAdaptedIntegral hb hmin)⟩

private lemma chartInterior {m : ℕ}
    (f : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ))
    (r : (Fin m → ℝ) →ᵃ[ℝ] (Fin n → ℝ))
    {B : Set (Fin n → ℝ)} (hB : IsPolytope B) (hne : B.Nonempty)
    (hd : affineDim B = m) (hr : ∀ x ∈ B, r (f x) = x) :
    (interior (f '' B)).Nonempty := by
  have hdim := (chartDim f r hr).trans hd
  have hw : vectorSpan ℝ (f '' B) = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_le le_top
    unfold affineDim at hdim
    rw [hdim]
    simp
  have hdir : (affineSpan ℝ (f '' B)).direction = ⊤ := by
    rw [direction_affineSpan, hw]
  apply (polyConvex (chartPoly f hB)).interior_nonempty_iff_affineSpan_eq_top.mpr
  obtain ⟨x, hx⟩ := hne
  have hx' : f x ∈ affineSpan ℝ (f '' B) :=
    subset_affineSpan ℝ _ ⟨x, hx, rfl⟩
  apply top_unique
  intro y _
  have hy : y - f x ∈ (affineSpan ℝ (f '' B)).direction := by
    rw [hdir]
    trivial
  have hm := (affineSpan ℝ (f '' B)).vadd_mem_of_mem_direction hy hx'
  change y - f x + f x ∈ affineSpan ℝ (f '' B) at hm
  rwa [sub_add_cancel] at hm

private def joinCoord {d : ℕ} (t : ℝ) (z : Fin d → ℝ) : Fin (d + 1) → ℝ :=
  Fin.cases t (fun i => z i)

private lemma joinCoord_zero {d : ℕ} (t : ℝ) (z : Fin d → ℝ) :
    joinCoord t z 0 = t := rfl

private lemma joinCoord_succ {d : ℕ} (t : ℝ) (z : Fin d → ℝ) (i : Fin d) :
    joinCoord t z i.succ = z i := by
  simp [joinCoord]

private lemma facetChart {d : ℕ}
    {Γ : AddSubgroup (Fin (d + 1) → ℝ)}
    {B : Set (Fin (d + 1) → ℝ)}
    (hB : IsPolytope B) (hd : affineDim B = d)
    {o : Fin (d + 1) → ℝ} (ho : o ∈ B)
    (g : (Fin (d + 1) → ℝ) →ᵃ[ℝ] ℝ)
    (hz : ∀ x ∈ B, g x = 0)
    (b : Module.Basis (Fin (d + 1)) ℝ (Fin (d + 1) → ℝ))
    (hb : Adapted Γ g.linear b) :
    ∃ (f : (Fin (d + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ))
      (r : (Fin d → ℝ) →ᵃ[ℝ] (Fin (d + 1) → ℝ)),
      (∀ x y i, (f x - f y) i = b.equivFun (x - y) i.succ) ∧
      (∀ x ∈ B, r (f x) = x) ∧
      (interior (f '' B)).Nonempty := by
  let L : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    LinearMap.pi fun i => (LinearMap.proj i.succ).comp b.equivFun.toLinearMap
  let J : (Fin d → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ) :=
    { toFun := fun z => joinCoord 0 z
      map_add' := by
        intro u v
        ext i
        cases i using Fin.cases with
        | zero => simp [joinCoord_zero]
        | succ j => simp [joinCoord_succ]
      map_smul' := by
        intro c u
        ext i
        cases i using Fin.cases with
        | zero => simp [joinCoord_zero]
        | succ j => simp [joinCoord_succ] }
  let f := L.toAffineMap - AffineMap.const ℝ (Fin (d + 1) → ℝ) (L o)
  let r := (b.equivFun.symm.toLinearMap.comp J).toAffineMap +
    AffineMap.const ℝ (Fin d → ℝ) o
  have hf (x : Fin (d + 1) → ℝ) : f x = L (x - o) := by
    change L x - L o = L (x - o)
    rw [map_sub]
  have hr (x : Fin (d + 1) → ℝ) (hx : x ∈ B) : r (f x) = x := by
    have h0 : b.equivFun (x - o) 0 = 0 := by
      have hh := adaptedFormula hb (x - o)
      rw [← affineDifference, hz x hx, hz o ho, sub_zero] at hh
      exact (mul_eq_zero.mp hh.symm).resolve_right hb.2.1.ne
    have he : J (f x) = b.equivFun (x - o) := by
      ext i
      change joinCoord 0 (f x) i = _
      cases i using Fin.cases with
      | zero => rw [joinCoord_zero, h0]
      | succ j =>
        rw [joinCoord_succ, hf]
        rfl
    change b.equivFun.symm (J (f x)) + o = x
    rw [he, LinearEquiv.symm_apply_apply, sub_add_cancel]
  refine ⟨f, r, ?_, hr, chartInterior f r hB ⟨o, ho⟩ hd hr⟩
  intro x y i
  rw [hf, hf, ← map_sub, show x - o - (y - o) = x - y by abel]
  rfl

private lemma coneMembership {B : Set (Fin n → ℝ)}
    (hc : Convex ℝ B) (hne : B.Nonempty) (x z : Fin n → ℝ) :
    z ∈ convexHull ℝ (insert x B) ↔
      ∃ y ∈ B, ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ z - x = a • (y - x) := by
  let S := {z | ∃ y ∈ B, ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ z - x = a • (y - x)}
  have hconv : Convex ℝ S := by
    rintro u ⟨y, hy, a, ha, ha1, hu⟩ v ⟨w, hw, c, hc0, hc1, hv⟩
      p q hp hq hpq
    let t := p * a + q * c
    have ht : 0 ≤ t := add_nonneg (mul_nonneg hp ha) (mul_nonneg hq hc0)
    have ht1 : t ≤ 1 := by
      unfold t
      nlinarith
    have he : p • u + q • v - x =
        (p * a) • (y - x) + (q * c) • (w - x) := by
      calc
        _ = p • (u - x) + q • (v - x) := by
          rw [smul_sub, smul_sub]
          have hh : p • x + q • x = x := by
            rw [← add_smul, hpq, one_smul]
          rw [show p • u - p • x + (q • v - q • x) =
            p • u + q • v - (p • x + q • x) by abel, hh]
        _ = _ := by rw [hu, hv, smul_smul, smul_smul]
    rcases ht.eq_or_lt with ht0 | htpos
    · have hpa : p * a = 0 := by
        have := mul_nonneg hq hc0
        have := mul_nonneg hp ha
        unfold t at ht0
        linarith
      have hqc : q * c = 0 := by
        unfold t at ht0
        linarith
      exact ⟨y, hy, 0, le_rfl, zero_le_one, by
        simp only [he, hpa, hqc, zero_smul, add_zero]⟩
    · have hsum : p * a / t + q * c / t = 1 := by
        rw [← add_div]
        exact div_self htpos.ne'
      refine ⟨(p * a / t) • y + (q * c / t) • w,
        hc hy hw (div_nonneg (mul_nonneg hp ha) ht)
          (div_nonneg (mul_nonneg hq hc0) ht) hsum, t, ht, ht1, ?_⟩
      have hcancel (r : ℝ) : t * (r / t) = r := by
        rw [mul_comm, div_mul_cancel₀ _ htpos.ne']
      rw [he, smul_sub t, smul_add t, smul_smul, smul_smul,
        hcancel, hcancel]
      unfold t
      module
  constructor
  · have hsub : insert x B ⊆ S := by
      intro y hy
      rcases hy with rfl | hy
      · obtain ⟨w, hw⟩ := hne
        exact ⟨w, hw, 0, le_rfl, zero_le_one, by simp⟩
      · exact ⟨y, hy, 1, zero_le_one, le_rfl, by simp⟩
    exact fun hz => convexHull_min hsub hconv hz
  · rintro ⟨y, hy, a, ha, ha1, he⟩
    have hx' : x ∈ convexHull ℝ (insert x B) :=
      subset_convexHull ℝ _ (Set.mem_insert _ _)
    have hy' : y ∈ convexHull ℝ (insert x B) :=
      subset_convexHull ℝ _ (Set.mem_insert_of_mem _ hy)
    have hh := (convex_convexHull ℝ _) hx' hy' (sub_nonneg.mpr ha1) ha
      (show 1 - a + a = 1 by ring)
    have he' : (1 - a) • x + a • y = z := by
      calc
        _ = a • (y - x) + x := by module
        _ = z := by rw [← he, sub_add_cancel]
    rwa [he'] at hh

private lemma coneCompact {B : Set (Fin n → ℝ)}
    (hB : IsPolytope B) (x : Fin n → ℝ) :
    IsCompact (convexHull ℝ (insert x B)) := by
  obtain ⟨s, hs⟩ := hB
  have he : convexHull ℝ (insert x B) =
      convexHull ℝ (insert x (s : Set (Fin n → ℝ))) := by
    apply Set.Subset.antisymm
    · apply convexHull_min _ (convex_convexHull ℝ _)
      intro y hy
      rcases hy with rfl | hy
      · exact subset_convexHull ℝ _ (Set.mem_insert _ _)
      · rw [hs] at hy
        exact convexHull_mono (Set.subset_insert _ _) hy
    · apply convexHull_mono
      exact Set.insert_subset_insert (hs.symm ▸ subset_convexHull ℝ _)
  rw [he]
  exact finiteHullCompact (s.finite_toSet.insert x)

open MeasureTheory.Measure in
private lemma coordinateFubini {d : ℕ} (C : Set (Fin (d + 1) → ℝ))
    (hc : IsCompact C) :
    volume.real C =
      ∫ t : ℝ, volume.real {z : Fin d → ℝ | joinCoord t z ∈ C} := by
  let e := MeasurableEquiv.piFinSuccAbove
    (fun _ : Fin (d + 1) => ℝ) 0
  have hp : MeasurePreserving e volume
      ((volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ))) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
  have hj (t : ℝ) (z : Fin d → ℝ) : e (joinCoord t z) = (t, z) := by
    apply Prod.ext
    · exact joinCoord_zero t z
    · funext i
      change joinCoord t z ((0 : Fin (d + 1)).succAbove i) = z i
      have h0 : (0 : Fin (d + 1)).succAbove i = i.succ := by
        simp [Fin.succAbove]
      rw [h0, joinCoord_succ]
  let A := e.symm ⁻¹' C
  have hm : MeasurableSet A := hc.measurableSet.preimage e.symm.measurable
  have hv : (volume.prod volume) A = volume C := by
    rw [← hp.map_eq, Measure.map_apply e.measurable hm]
    have he : e ⁻¹' A = C := by
      ext z
      change e.symm (e z) ∈ C ↔ z ∈ C
      rw [e.symm_apply_apply]
    rw [he]
  let F := A.indicator (fun _ => (1 : ℝ))
  have hi : Integrable F (volume.prod volume) := by
    unfold F
    rw [integrable_indicator_iff hm]
    apply integrableOn_const
    · rw [hv]
      exact hc.measure_lt_top.ne
    · change ‖(1 : ℝ)‖ₑ ≠ ⊤
      simp
  calc
    volume.real C = ∫ p, F p ∂(volume.prod volume) := by
      unfold F
      rw [integral_indicator hm, setIntegral_const, smul_eq_mul, mul_one]
      exact congrArg ENNReal.toReal hv.symm
    _ = ∫ t : ℝ, ∫ z : Fin d → ℝ, F (t, z) := by
      exact integral_prod F hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with t
      let S := (fun z : Fin d → ℝ => (t, z)) ⁻¹' A
      have hS : MeasurableSet S :=
        hm.preimage (measurable_const.prodMk measurable_id)
      have he : S = {z : Fin d → ℝ | joinCoord t z ∈ C} := by
        ext z
        change e.symm (t, z) ∈ C ↔ joinCoord t z ∈ C
        rw [← hj t z, e.symm_apply_apply]
      rw [← he]
      change (∫ z : Fin d → ℝ, S.indicator (fun _ => (1 : ℝ)) z) =
        volume.real S
      rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one]

private lemma coordinateVolume (b : Module.Basis (Fin n) ℝ (Fin n → ℝ))
    (hb : (Λ : Set (Fin n → ℝ)) =
      (Submodule.span ℤ (Set.range b) : Set (Fin n → ℝ)))
    (x : Fin n → ℝ) (S : Set (Fin n → ℝ)) :
    normalizedLatticeVolume Λ S =
      volume.real {z | b.equivFun.symm z + x ∈ S} := by
  let L := b.equivFun.symm.toLinearMap
  have hbasis (j : Fin n) : L (Pi.single j (1 : ℝ)) = b j := by
    apply b.equivFun.injective
    change b.equivFun (b.equivFun.symm (Pi.single j (1 : ℝ))) =
      b.equivFun (b j)
    rw [LinearEquiv.apply_symm_apply]
    funext i
    simp [Pi.single_apply, coordinateBasis, eq_comm]
  have hm : LinearMap.toMatrix' L = (Matrix.of (⇑b)).transpose := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    exact congrFun (hbasis j) i
  have hd : LinearMap.det L = rowDet b := by
    rw [← LinearMap.det_toMatrix', hm, Matrix.det_transpose]
    rfl
  have hn : LinearMap.det L ≠ 0 := by
    rw [hd]
    exact rowDet_basis_ne b
  let T := (fun y => y + x) ⁻¹' S
  have ht : volume T = volume S := measure_preimage_add_right volume x S
  change volume.real S / latticeCovolume Λ = volume.real (L ⁻¹' T)
  rw [covolumeOfBasis b hb]
  unfold Measure.real
  rw [Measure.addHaar_preimage_linearMap volume hn T, ht, hd,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    abs_inv, div_eq_mul_inv, mul_comm]

private lemma zeroDimensionalVolume (S : Set (Fin 0 → ℝ)) (hS : S.Nonempty) :
    volume.real S = 1 := by
  obtain ⟨x, hx⟩ := hS
  have he : S = Set.univ := by
    ext y
    have hy : y = x := Subsingleton.elim _ _
    simp [hy, hx]
  rw [he]
  simp [Measure.real, volume_pi, Measure.pi_univ]

private lemma scaledSectionVolume {d : ℕ} (Q : Set (Fin d → ℝ))
    (z : Fin d → ℝ) (a : ℝ) (ha : 0 ≤ a) :
    volume.real (a • ((fun y => y + z) ⁻¹' Q)) = a ^ d * volume.real Q := by
  have ht : volume ((fun y => y + z) ⁻¹' Q) = volume Q := by
    exact measure_preimage_add_right volume z Q
  unfold Measure.real
  rw [Measure.addHaar_smul_of_nonneg volume ha, ht]
  simp [ha, pow_nonneg ha]

private lemma coneSliceIntegral {d : ℕ} (H V : ℝ) (hH : 0 ≤ H)
    (F : ℝ → ℝ)
    (hout : ∀ t, t ∉ Set.Icc 0 H → F t = 0)
    (hin : 0 < H → ∀ t ∈ Set.Icc 0 H, F t = (t / H) ^ d * V) :
    ((d + 1 : ℕ) : ℝ) * (∫ t : ℝ, F t) = H * V := by
  have he : (∫ t : ℝ, F t) = ∫ t in (0 : ℝ)..H, F t := by
    rw [intervalIntegral.integral_of_le hH, ← integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc]
    congr 1
    funext t
    by_cases ht : t ∈ Set.Icc 0 H
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht, hout t ht]
  rw [he]
  rcases hH.eq_or_lt with hz | hp
  · subst H
    simp
  have hi : (∫ t in (0 : ℝ)..H, F t) =
      ∫ t in (0 : ℝ)..H, (t / H) ^ d * V := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hp.le]
    exact hin hp
  rw [hi]
  simp only [div_eq_mul_inv, mul_pow]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    integral_pow]
  have hd : (d : ℝ) + 1 ≠ 0 := by positivity
  simp only [Nat.cast_add, Nat.cast_one, zero_pow (Nat.succ_ne_zero d), sub_zero]
  rw [pow_succ]
  have hpow : H ^ d * (H⁻¹) ^ d = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hp.ne', one_pow]
  calc
    _ = (H ^ d * (H⁻¹) ^ d) * (H * V) := by
      field_simp [hp.ne', hd]
      <;> ring
    _ = _ := by rw [hpow, one_mul]

private lemma coneCoordinateFormula {d : ℕ}
    {B : Set (Fin (d + 1) → ℝ)} (hB : IsPolytope B) (hne : B.Nonempty)
    (b : Module.Basis (Fin (d + 1)) ℝ (Fin (d + 1) → ℝ))
    (f : (Fin (d + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ))
    (hf : ∀ x y i, (f x - f y) i = b.equivFun (x - y) i.succ)
    (x : Fin (d + 1) → ℝ) (H : ℝ) (hH : 0 ≤ H)
    (hheight : ∀ y ∈ B, b.equivFun (y - x) 0 = H) :
    ((d + 1 : ℕ) : ℝ) *
      volume.real {z | b.equivFun.symm z + x ∈ convexHull ℝ (insert x B)} =
      H * volume.real (f '' B) := by
  let C := {z | b.equivFun.symm z + x ∈ convexHull ℝ (insert x B)}
  have hc : IsCompact C := by
    have he : C = (fun p => b.equivFun (p - x)) ''
        convexHull ℝ (insert x B) := by
      ext z
      constructor
      · intro hz
        refine ⟨b.equivFun.symm z + x, hz, ?_⟩
        change b.equivFun (b.equivFun.symm z + x - x) = z
        rw [add_sub_cancel_right, LinearEquiv.apply_symm_apply]
      · rintro ⟨p, hp, rfl⟩
        change b.equivFun.symm (b.equivFun (p - x)) + x ∈
          convexHull ℝ (insert x B)
        rwa [LinearEquiv.symm_apply_apply, sub_add_cancel]
    rw [he]
    apply (coneCompact hB x).image
    exact b.equivFun.toContinuousLinearEquiv.continuous.comp
      (continuous_id.sub continuous_const)
  have hm (t : ℝ) (z : Fin d → ℝ) :
      joinCoord t z ∈ C ↔
        ∃ y ∈ B, ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧
          t = a * H ∧ z = a • (f y - f x) := by
    change b.equivFun.symm (joinCoord t z) + x ∈
      convexHull ℝ (insert x B) ↔ _
    rw [coneMembership (polyConvex hB) hne, add_sub_cancel_right]
    constructor
    · rintro ⟨y, hy, a, ha, ha1, he⟩
      have hh := congrArg b.equivFun he
      rw [LinearEquiv.apply_symm_apply, map_smul] at hh
      refine ⟨y, hy, a, ha, ha1, ?_, ?_⟩
      · have h0 := congrFun hh 0
        rwa [joinCoord_zero, Pi.smul_apply, smul_eq_mul, hheight y hy] at h0
      · ext i
        have hi := congrFun hh i.succ
        rw [joinCoord_succ, Pi.smul_apply] at hi
        rw [Pi.smul_apply, hf]
        exact hi
    · rintro ⟨y, hy, a, ha, ha1, ht, hz⟩
      refine ⟨y, hy, a, ha, ha1, ?_⟩
      apply b.equivFun.injective
      rw [LinearEquiv.apply_symm_apply, map_smul]
      ext i
      cases i using Fin.cases with
      | zero =>
        rw [joinCoord_zero, Pi.smul_apply, smul_eq_mul, hheight y hy, ht]
      | succ j =>
        rw [joinCoord_succ, hz, Pi.smul_apply, Pi.smul_apply, hf]
  let F := fun t : ℝ => volume.real {z : Fin d → ℝ | joinCoord t z ∈ C}
  change ((d + 1 : ℕ) : ℝ) * volume.real C = _
  rw [coordinateFubini C hc]
  apply coneSliceIntegral H (volume.real (f '' B)) hH F
  · intro t ht
    have he : {z : Fin d → ℝ | joinCoord t z ∈ C} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro z hz
      obtain ⟨y, hy, a, ha, ha1, he, _⟩ := (hm t z).mp hz
      apply ht
      rw [he]
      exact ⟨mul_nonneg ha hH, by simpa using mul_le_mul_of_nonneg_right ha1 hH⟩
    unfold F
    rw [he]
    simp
  · intro hp t ht
    have ha : 0 ≤ t / H := div_nonneg ht.1 hp.le
    have ha1 : t / H ≤ 1 := (div_le_one hp).mpr ht.2
    have he : {z : Fin d → ℝ | joinCoord t z ∈ C} =
        (t / H) • ((fun y => y + f x) ⁻¹' (f '' B)) := by
      ext z
      constructor
      · intro hz
        obtain ⟨y, hy, a, _, _, he, hz'⟩ := (hm t z).mp hz
        have hea : t / H = a := (div_eq_iff hp.ne').mpr he
        refine ⟨f y - f x, ?_, ?_⟩
        · change f y - f x + f x ∈ f '' B
          rw [sub_add_cancel]
          exact ⟨y, hy, rfl⟩
        · rw [hea, hz']
      · rintro ⟨w, hw, he⟩
        change w + f x ∈ f '' B at hw
        obtain ⟨y, hy, hyw⟩ := hw
        apply (hm t z).mpr
        refine ⟨y, hy, t / H, ha, ha1, (div_mul_cancel₀ t hp.ne').symm, ?_⟩
        rw [hyw, add_sub_cancel_right]
        exact he.symm
    unfold F
    rw [he]
    exact scaledSectionVolume _ _ _ ha

private lemma latticeFacetCoordinates (hn : 1 ≤ n)
    (hΛ : IsFullLattice Λ) {B : Set (Fin n → ℝ)}
    (hB : IsPolytope B) (hd : affineDim B + 1 = n)
    {o : Fin n → ℝ} (ho : o ∈ B.extremePoints ℝ)
    (hlat : ∀ x ∈ B.extremePoints ℝ, x - o ∈ Λ)
    (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ)
    (hz : ∀ x ∈ B, g x = 0) (hp : ∃ x, 0 < g x) :
    ∃ (c : ℝ) (Γ : AddSubgroup (Fin (n - 1) → ℝ))
      (f : (Fin n → ℝ) →ᵃ[ℝ] (Fin (n - 1) → ℝ))
      (r : (Fin (n - 1) → ℝ) →ᵃ[ℝ] (Fin n → ℝ)),
      0 < c ∧ IsFullLattice Γ ∧
      (∀ x ∈ B, r (f x) = x) ∧
      (interior (f '' B)).Nonempty ∧
      (∀ x ∈ B.extremePoints ℝ, f x - f o ∈ Γ) ∧
      (∀ u ∈ Λ, ∃ k : ℤ, c * g.linear u = k) ∧
      ∀ x, 0 ≤ g x →
        c * g x * (if n = 1 then 1 else normalizedLatticeVolume Γ (f '' B)) =
          (n : ℝ) * normalizedLatticeVolume Λ (convexHull ℝ (insert x B)) := by
  cases n with
  | zero => omega
  | succ d =>
    have hd' : affineDim B = d := by omega
    obtain ⟨b, hb, hspan⟩ := adaptedLatticeBasis hΛ hB hd' ho.1 hlat g hz hp
    obtain ⟨f, r, hf, hr, hfull⟩ := facetChart hB hd' ho.1 g hz b hb
    obtain ⟨Γ, hΓ, hcov, hmem⟩ := standardLattice d
    let c : ℝ := -(g.linear (b 0))⁻¹
    have hneg := hb.2.1
    have hc : 0 < c := by
      unfold c
      rw [← inv_neg]
      exact inv_pos.mpr (neg_pos.mpr hneg)
    have hcoord (u : Fin (d + 1) → ℝ) :
        c * g.linear u = -b.equivFun u 0 := by
      rw [adaptedFormula hb u]
      unfold c
      field_simp [hneg.ne]
      <;> ring
    refine ⟨c, Γ, f, r, hc, hΓ, hr, hfull, ?_, ?_, ?_⟩
    · intro y hy
      apply hmem
      intro i
      rw [hf]
      exact integralCoordinates b hspan (hlat y hy) _
    · intro u hu
      obtain ⟨k, hk⟩ := integralCoordinates b hspan hu 0
      exact ⟨-k, by rw [hcoord, hk, Int.cast_neg]⟩
    · intro x hx
      have hh (y : Fin (d + 1) → ℝ) (hy : y ∈ B) :
          b.equivFun (y - x) 0 = c * g x := by
        have he := hcoord (y - x)
        rw [← affineDifference, hz y hy, zero_sub, mul_neg] at he
        exact (neg_injective he).symm
      have hv : (if d.succ = 1 then (1 : ℝ)
          else normalizedLatticeVolume Γ (f '' B)) = volume.real (f '' B) := by
        split_ifs with he
        · have h0 : d = 0 := by omega
          subst d
          exact (zeroDimensionalVolume (f '' B) (Set.Nonempty.image f ⟨o, ho.1⟩)).symm
        · unfold normalizedLatticeVolume
          rw [hcov, div_one]
      rw [hv, coordinateVolume b hspan x]
      exact (coneCoordinateFormula hB ⟨o, ho.1⟩ b f hf x (c * g x)
        (mul_nonneg hc.le hx) hh).symm

private lemma latticePyramid (hn : 1 ≤ n)
    (hP : IsLatticePolytope Λ P) (hnt : HasNoTriangularTwoFace P)
    {B : Set (Fin n → ℝ)} (hB : IsFacet P B) :
    ∃ (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ) (w : ℝ),
      (∀ x ∈ P, 0 ≤ g x) ∧
      (∀ x ∈ P, g x = 0 ↔ x ∈ B) ∧
      (∀ x ∈ P.extremePoints ℝ, ∃ k : ℕ, g x = k) ∧
      (∀ u ∈ Λ, ∃ k : ℤ, g.linear u = k) ∧
      SectionData P B w ∧
      ∀ x ∈ P, g x * w =
        (n : ℝ) * normalizedLatticeVolume Λ (convexHull ℝ (insert x B)) := by
  have hpoly := facePoly hP.1.1 hB.1
  have hd := hB.2.2
  rw [fullDimension hP.1] at hd
  have hne : (B.extremePoints ℝ).Nonempty := by
    by_contra h
    have he := polyVertexHull hpoly
    rw [Set.not_nonempty_iff_eq_empty.mp h] at he
    simp at he
    exact hB.1.2.1.ne_empty he.symm
  obtain ⟨o, ho⟩ := hne
  obtain ⟨v, _, hv⟩ := hP.2.2
  have hoP := faceExtreme hB.1 ho
  have hdiff (x : Fin n → ℝ) (hx : x ∈ P.extremePoints ℝ) :
      x - o ∈ Λ := by
    rw [show x - o = (x - v) - (o - v) by abel]
    exact Λ.sub_mem (hv x hx) (hv o hoP)
  obtain ⟨g, hg, he⟩ := hB.1.2.2
  have hz (x : Fin n → ℝ) (hx : x ∈ B) : g x = 0 := by
    rw [he] at hx
    exact hx.2
  have hp : ∃ x, 0 < g x := by
    obtain ⟨x, hx, hxB⟩ := Set.not_subset.mp
      (show ¬ P ⊆ B from fun h => hB.2.1 (Set.Subset.antisymm hB.1.1 h))
    refine ⟨x, lt_of_le_of_ne (hg x hx) ?_⟩
    intro h
    apply hxB
    rw [he]
    exact ⟨hx, h.symm⟩
  obtain ⟨c, Γ, f, r, hc, hΓ, hr, hfull, hlat, hint, hvol⟩ :=
    latticeFacetCoordinates hn hP.2.1 hpoly hd ho
      (fun x hx => hdiff x (faceExtreme hB.1 hx)) g hz hp
  let w : ℝ := if n = 1 then 1 else normalizedLatticeVolume Γ (f '' B)
  refine ⟨c • g, w, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact mul_nonneg hc.le (hg x hx)
  · intro x hx
    change c * g x = 0 ↔ x ∈ B
    constructor
    · intro h
      have h0 := (mul_eq_zero.mp h).resolve_left hc.ne'
      rw [he]
      exact ⟨hx, h0⟩
    · intro hxB
      rw [hz x hxB, mul_zero]
  · intro x hx
    obtain ⟨k, hk⟩ := hint (x - o) (hdiff x hx)
    rw [← affineDifference, hz o ho.1, sub_zero] at hk
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := by
      rw [← hk]
      exact mul_nonneg hc.le (hg x hx.1)
    have hk' : (0 : ℤ) ≤ k := by exact_mod_cast hk0
    refine ⟨k.toNat, ?_⟩
    change c * g x = (k.toNat : ℝ)
    rw [hk]
    exact_mod_cast (Int.toNat_of_nonneg hk').symm
  · intro u hu
    obtain ⟨k, hk⟩ := hint u hu
    refine ⟨k, ?_⟩
    have hh := affineDifference (c • g) u 0
    rw [sub_zero] at hh
    rw [← hh]
    change c * g u - c * g 0 = (k : ℝ)
    rw [← mul_sub, affineDifference, sub_zero, hk]
  · refine ⟨fun h => if_pos h, ?_⟩
    intro hn2
    obtain ⟨hQ, hntQ, hlarge⟩ :=
      chartSection hP.1.1 hnt hB.1 f r hr hfull hΓ ho hlat
    exact ⟨Γ, f '' B, hQ, hntQ, if_neg (by omega), hlarge⟩
  · intro x hx
    exact hvol x (hg x hx)

private lemma affineZeroNull (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ)
    (hne : ∃ x, g x ≠ 0) : volume {x | g x = 0} = 0 := by
  let Z := {x | g x = 0}
  have hc : Convex ℝ Z := by
    intro x hx y hy a b ha hb hab
    change g x = 0 at hx
    change g y = 0 at hy
    change g (a • x + b • y) = 0
    rw [affineMix g x y a b hab, hx, hy]
    ring
  have hi : interior Z = ∅ := by
    by_contra hn
    have hi' : (interior Z).Nonempty := Set.nonempty_iff_ne_empty.mpr hn
    have ht : affineSpan ℝ Z = ⊤ := by
      apply affineSpan_eq_top_of_nonempty_interior
      rw [hc.convexHull_eq]
      exact hi'
    have hw : vectorSpan ℝ Z = ⊤ := by
      rw [← direction_affineSpan, ht]
      simp
    obtain ⟨x, hx⟩ := hne
    obtain ⟨z, hz⟩ := hi'
    have hz0 : g z = 0 := interior_subset hz
    have hmem : x - z ∈ vectorSpan ℝ Z := by rw [hw]; trivial
    have h0 : g.linear (x - z) = 0 :=
      vanishSpan g (A := Z) (fun _ h => h) hmem
    rw [← affineDifference, hz0, sub_zero] at h0
    exact hx h0
  have hsub : Z ⊆ frontier Z := by
    rw [frontier, hi, Set.diff_empty]
    exact subset_closure
  exact measure_mono_null hsub (hc.addHaar_frontier volume)

private lemma pyramidCompact (hP : IsPolytope P)
    {B : Set (Fin n → ℝ)} (hB : IsFace P B) (x : Fin n → ℝ) :
    IsCompact (convexHull ℝ (insert x B)) := by
  obtain ⟨s, hs⟩ := facePoly hP hB
  have he : convexHull ℝ (insert x B) =
      convexHull ℝ (insert x (s : Set (Fin n → ℝ))) := by
    apply Set.Subset.antisymm
    · apply convexHull_min _ (convex_convexHull ℝ _)
      intro y hy
      rcases hy with rfl | hy
      · exact subset_convexHull ℝ _ (Set.mem_insert _ _)
      · rw [hs] at hy
        exact convexHull_mono (Set.subset_insert _ _) hy
    · apply convexHull_mono
      exact Set.insert_subset_insert (hs.symm ▸ subset_convexHull ℝ _)
  rw [he]
  exact finiteHullCompact (s.finite_toSet.insert x)

private lemma pyramidOverlap {B C : Set (Fin n → ℝ)}
    (hB : IsFacet P B) (hC : IsFacet P C) (hne : B ≠ C)
    {x : Fin n → ℝ} (hx : x ∈ P) :
    volume (convexHull ℝ (insert x B) ∩ convexHull ℝ (insert x C)) = 0 := by
  obtain ⟨g, hg, heB⟩ := hB.1.2.2
  obtain ⟨f, hf, heC⟩ := hC.1.2.2
  have hzB (y : Fin n → ℝ) (hy : y ∈ B) : g y = 0 := by
    rw [heB] at hy
    exact hy.2
  have hzC (y : Fin n → ℝ) (hy : y ∈ C) : f y = 0 := by
    rw [heC] at hy
    exact hy.2
  obtain ⟨z, hzC', hzB'⟩ := Set.not_subset.mp
    (facetNotSubset hC hB (Ne.symm hne))
  have hgz : 0 < g z := by
    refine lt_of_le_of_ne (hg z (hC.1.1 hzC')) ?_
    intro he
    apply hzB'
    rw [heB]
    exact ⟨hC.1.1 hzC', he.symm⟩
  by_cases h0 : g x = 0
  · apply measure_mono_null _ (affineZeroNull g ⟨z, hgz.ne'⟩)
    intro y hy
    have hsub : convexHull ℝ (insert x B) ⊆ {u | g u = 0} := by
      apply convexHull_min
      · intro u hu
        rcases hu with rfl | hu
        · exact h0
        · exact hzB u hu
      · intro u hu v hv a b ha hb hab
        change g u = 0 at hu
        change g v = 0 at hv
        change g (a • u + b • v) = 0
        rw [affineMix g u v a b hab, hu, hv]
        ring
    exact hsub hy.1
  by_cases h1 : f x = 0
  · obtain ⟨u, huB, huC⟩ := Set.not_subset.mp (facetNotSubset hB hC hne)
    have hfu : f u ≠ 0 := by
      intro he
      apply huC
      rw [heC]
      exact ⟨hB.1.1 huB, he⟩
    apply measure_mono_null _ (affineZeroNull f ⟨u, hfu⟩)
    intro y hy
    have hsub : convexHull ℝ (insert x C) ⊆ {v | f v = 0} := by
      apply convexHull_min
      · intro v hv
        rcases hv with rfl | hv
        · exact h1
        · exact hzC v hv
      · intro v hv w hw a b ha hb hab
        change f v = 0 at hv
        change f w = 0 at hw
        change f (a • v + b • w) = 0
        rw [affineMix f v w a b hab, hv, hw]
        ring
    exact hsub hy.2
  let p := f x • g - g x • f
  have hp (y : Fin n → ℝ) : p y = f x * g y - g x * f y := rfl
  have hpz : p z ≠ 0 := by
    rw [hp, hzC z hzC', mul_zero, sub_zero]
    exact mul_ne_zero h1 hgz.ne'
  have hpx : p x = 0 := by rw [hp]; ring
  have hleft : ∀ y ∈ insert x B, 0 ≤ (-p) y := by
    intro y hy
    change 0 ≤ -p y
    rcases hy with rfl | hy
    · rw [hpx, neg_zero]
    · rw [hp, hzB y hy, mul_zero, zero_sub, neg_neg]
      exact mul_nonneg (hg x hx) (hf y (hB.1.1 hy))
  have hright : ∀ y ∈ insert x C, 0 ≤ p y := by
    intro y hy
    rcases hy with rfl | hy
    · exact hpx.ge
    · rw [hp, hzC y hy, mul_zero, sub_zero]
      exact mul_nonneg (hf x hx) (hg y (hC.1.1 hy))
  apply measure_mono_null _ (affineZeroNull p ⟨z, hpz⟩)
  intro y hy
  have hl := nonnegativeHull (-p) hleft y hy.1
  have hr := nonnegativeHull p hright y hy.2
  change 0 ≤ -p y at hl
  exact le_antisymm (neg_nonneg.mp hl) hr

private lemma pyramidPacking (hn : 1 ≤ n) (hP : IsLatticePolytope Λ P)
    (s : Finset (Set (Fin n → ℝ))) (hs : ∀ B ∈ s, IsFacet P B)
    (x : Fin n → ℝ) (hx : x ∈ P) :
    (∑ B ∈ s, (n : ℝ) *
      normalizedLatticeVolume Λ (convexHull ℝ (insert x B))) ≤
      (n : ℝ) * normalizedLatticeVolume Λ P := by
  let C := fun B : Set (Fin n → ℝ) => convexHull ℝ (insert x B)
  have hsub (B : Set (Fin n → ℝ)) (hB : B ∈ s) : C B ⊆ P := by
    apply convexHull_min _ (polyConvex hP.1.1)
    exact Set.insert_subset hx (hs B hB).1.1
  have hc (B : Set (Fin n → ℝ)) (hB : B ∈ s) : IsCompact (C B) :=
    pyramidCompact hP.1.1 (hs B hB).1 x
  have hdis : Set.Pairwise (s : Set (Set (Fin n → ℝ)))
      (fun B F => AEDisjoint volume (C B) (C F)) := by
    intro B hB F hF hne
    exact pyramidOverlap (hs B hB) (hs F hF) hne hx
  have he : volume (⋃ B ∈ s, C B) = ∑ B ∈ s, volume (C B) := by
    apply measure_biUnion_finset₀
    · exact hdis
    · intro B hB
      exact (hc B hB).measurableSet.nullMeasurableSet
  have hU : (⋃ B ∈ s, C B) ⊆ P := by
    intro y hy
    obtain ⟨B, hy⟩ := Set.mem_iUnion.mp hy
    obtain ⟨hB, hy⟩ := Set.mem_iUnion.mp hy
    exact hsub B hB hy
  have hvol : (∑ B ∈ s, volume.real (C B)) ≤ volume.real P := by
    have hm := measure_mono (μ := volume) hU
    rw [he] at hm
    have hh := ENNReal.toReal_mono (polyCompact hP.1.1).measure_lt_top.ne hm
    rw [ENNReal.toReal_sum (fun B hB => (hc B hB).measure_lt_top.ne)] at hh
    exact hh
  have hcov : 0 ≤ latticeCovolume Λ := by
    apply Real.sInf_nonneg
    rintro r ⟨b, _, rfl⟩
    exact abs_nonneg _
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold normalizedLatticeVolume
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right hvol hcov

private structure Fan (Λ : AddSubgroup (Fin n → ℝ)) (P : Set (Fin n → ℝ))
    extends Presentation P where
  g : Set (Fin n → ℝ) → ((Fin n → ℝ) →ᵃ[ℝ] ℝ)
  w : Set (Fin n → ℝ) → ℝ
  nonneg : ∀ B ∈ facets, ∀ x ∈ P, 0 ≤ g B x
  zero : ∀ B ∈ facets, ∀ x ∈ P, g B x = 0 ↔ x ∈ B
  integer : ∀ B ∈ facets, ∀ x ∈ P.extremePoints ℝ, ∃ k : ℕ, g B x = k
  linearInteger : ∀ B ∈ facets, ∀ u ∈ Λ, ∃ k : ℤ, (g B).linear u = k
  sectionData : ∀ B ∈ facets, SectionData P B (w B)
  bound : ∀ x ∈ P, (∑ B ∈ facets, g B x * w B) ≤
    (n : ℝ) * normalizedLatticeVolume Λ P

private lemma makeFan (hn : 1 ≤ n) (hP : IsLatticePolytope Λ P)
    (hnt : HasNoTriangularTwoFace P) :
    Nonempty (Fan Λ P) := by
  obtain ⟨D⟩ := polytopePresentation hP.1
  have hex : ∀ B : Set (Fin n → ℝ),
      ∃ (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ) (w : ℝ), B ∈ D.facets →
        (∀ x ∈ P, 0 ≤ g x) ∧
        (∀ x ∈ P, g x = 0 ↔ x ∈ B) ∧
        (∀ x ∈ P.extremePoints ℝ, ∃ k : ℕ, g x = k) ∧
        (∀ u ∈ Λ, ∃ k : ℤ, g.linear u = k) ∧
        SectionData P B w ∧
        ∀ x ∈ P, g x * w =
          (n : ℝ) * normalizedLatticeVolume Λ (convexHull ℝ (insert x B)) := by
    intro B
    by_cases hB : B ∈ D.facets
    · obtain ⟨g, w, hw⟩ := latticePyramid hn hP hnt ((D.mem_facets B).mp hB)
      exact ⟨g, w, fun _ => hw⟩
    · exact ⟨0, 0, fun h => (hB h).elim⟩
  choose g w hw using hex
  refine ⟨{
    toPresentation := D
    g := g
    w := w
    nonneg := fun B hB => (hw B hB).1
    zero := fun B hB => (hw B hB).2.1
    integer := fun B hB => (hw B hB).2.2.1
    linearInteger := fun B hB => (hw B hB).2.2.2.1
    sectionData := fun B hB => (hw B hB).2.2.2.2.1
    bound := ?_
  }⟩
  intro x hx
  calc
    _ = ∑ B ∈ D.facets, (n : ℝ) *
        normalizedLatticeVolume Λ (convexHull ℝ (insert x B)) := by
      apply Finset.sum_congr rfl
      intro B hB
      exact (hw B hB).2.2.2.2.2 x hx
    _ ≤ _ := pyramidPacking hn hP D.facets
      (fun B hB => (D.mem_facets B).mp hB) x hx

private noncomputable def Fan.a (D : Fan Λ P)
    (B : Set (Fin n → ℝ)) (x : Fin n → ℝ) : ℕ :=
  ⌊D.g B x⌋₊

private lemma Fan.cast_a (D : Fan Λ P) {B : Set (Fin n → ℝ)}
    (hB : B ∈ D.facets) {x : Fin n → ℝ} (hx : x ∈ P.extremePoints ℝ) :
    (D.a B x : ℝ) = D.g B x := by
  obtain ⟨k, hk⟩ := D.integer B hB x hx
  simp [Fan.a, hk]

private noncomputable def Fan.through (D : Fan Λ P) (A : Set (Fin n → ℝ)) :
    Finset (Set (Fin n → ℝ)) :=
  D.facets.filter fun B => A ⊆ B

private lemma Fan.through_subset (D : Fan Λ P) (A : Set (Fin n → ℝ)) :
    D.through A ⊆ D.facets :=
  Finset.filter_subset _ _

private lemma Fan.sum_cast (D : Fan Λ P) (s : Finset (Set (Fin n → ℝ)))
    (hs : s ⊆ D.facets) {x : Fin n → ℝ} (hx : x ∈ P.extremePoints ℝ) :
    ((∑ B ∈ s, D.a B x : ℕ) : ℝ) = ∑ B ∈ s, D.g B x := by
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro B hB
  exact D.cast_a (hs hB) hx

private lemma Fan.sum_nonneg (D : Fan Λ P) (s : Finset (Set (Fin n → ℝ)))
    (hs : s ⊆ D.facets) {x : Fin n → ℝ} (hx : x ∈ P) :
    0 ≤ ∑ B ∈ s, D.g B x := by
  exact Finset.sum_nonneg (fun B hB => D.nonneg B (hs hB) x hx)

private lemma Fan.sum_le_volume (D : Fan Λ P)
    (hw : ∀ B ∈ D.facets, 1 ≤ D.w B)
    (s : Finset (Set (Fin n → ℝ))) (hs : s ⊆ D.facets)
    {x : Fin n → ℝ} (hx : x ∈ P) :
    (∑ B ∈ s, D.g B x) ≤ (n : ℝ) * normalizedLatticeVolume Λ P := by
  calc
    _ ≤ ∑ B ∈ s, D.g B x * D.w B := by
      apply Finset.sum_le_sum
      intro B hB
      have hh := mul_le_mul_of_nonneg_left (hw B (hs hB))
        (D.nonneg B (hs hB) x hx)
      simpa using hh
    _ ≤ ∑ B ∈ D.facets, D.g B x * D.w B := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hs
      intro B hB _
      exact mul_nonneg (D.nonneg B hB x hx) (zero_le_one.trans (hw B hB))
    _ ≤ _ := D.bound x hx

private lemma Fan.strict_bound (D : Fan Λ P)
    (hw : ∀ B ∈ D.facets, 1 ≤ D.w B)
    (s t : Finset (Set (Fin n → ℝ))) (hs : s ⊆ D.facets)
    (ht : t ⊆ D.facets) (hst : Disjoint s t)
    (hlarge : ∀ B ∈ s, 2 < D.w B)
    {x : Fin n → ℝ} (hx : x ∈ P) (hpos : 0 < ∑ B ∈ s, D.g B x) :
    2 * (∑ B ∈ s, D.g B x) + (∑ B ∈ t, D.g B x) <
      (n : ℝ) * normalizedLatticeVolume Λ P := by
  have hex : ∃ B ∈ s, 0 < D.g B x := by
    by_contra hh
    have hnp : ∀ B ∈ s, D.g B x ≤ 0 := by
      intro B hB
      exact le_of_not_gt (fun h => hh ⟨B, hB, h⟩)
    exact (not_lt_of_ge (Finset.sum_nonpos hnp)) hpos
  have hfirst : 2 * (∑ B ∈ s, D.g B x) <
      ∑ B ∈ s, D.g B x * D.w B := by
    rw [Finset.mul_sum]
    apply Finset.sum_lt_sum
    · intro B hB
      rw [mul_comm 2]
      exact mul_le_mul_of_nonneg_left (hlarge B hB).le (D.nonneg B (hs hB) x hx)
    · obtain ⟨B, hB, hb⟩ := hex
      refine ⟨B, hB, ?_⟩
      rw [mul_comm 2]
      exact mul_lt_mul_of_pos_left (hlarge B hB) hb
  have hsecond : (∑ B ∈ t, D.g B x) ≤ ∑ B ∈ t, D.g B x * D.w B := by
    apply Finset.sum_le_sum
    intro B hB
    have hh := mul_le_mul_of_nonneg_left (hw B (ht hB))
      (D.nonneg B (ht hB) x hx)
    simpa using hh
  have hunion : s ∪ t ⊆ D.facets := by
    intro B hB
    rcases Finset.mem_union.mp hB with hB | hB
    · exact hs hB
    · exact ht hB
  calc
    _ < (∑ B ∈ s, D.g B x * D.w B) + ∑ B ∈ t, D.g B x * D.w B :=
      add_lt_add_of_lt_of_le hfirst hsecond
    _ = ∑ B ∈ s ∪ t, D.g B x * D.w B := (Finset.sum_union hst).symm
    _ ≤ ∑ B ∈ D.facets, D.g B x * D.w B := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hunion
      intro B hB _
      exact mul_nonneg (D.nonneg B hB x hx) (zero_le_one.trans (hw B hB))
    _ ≤ _ := D.bound x hx

private lemma affineSumApply (s : Finset (Set (Fin n → ℝ)))
    (g : Set (Fin n → ℝ) → ((Fin n → ℝ) →ᵃ[ℝ] ℝ)) (x : Fin n → ℝ) :
    (∑ B ∈ s, g B) x = ∑ B ∈ s, g B x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert B s hB ih => simp [Finset.sum_insert, hB, ih]

private lemma Fan.descent (D : Fan Λ P) (hn : 1 ≤ n)
    (hP : IsFullDimPolytope P) (hnt : HasNoTriangularTwoFace P)
    (A : Set (Fin n → ℝ))
    (hA : IsFace P A ∨ (∃ v ∈ P.extremePoints ℝ, A = {v}))
    (hd : affineDim A < n) :
    ∃ (L : Set (Fin n → ℝ)) (h : ℕ),
      IsFace P L ∧
      (∀ x ∈ L, (∑ B ∈ D.through A, D.g B x) = (h : ℝ)) ∧
      n ≤ affineDim L + h ∧ vectorSpan ℝ L ≤ vectorSpan ℝ A := by
  let s := D.through A
  let H : (Fin n → ℝ) →ᵃ[ℝ] ℝ := ∑ B ∈ s, D.g B
  have hs : s ⊆ D.facets := D.through_subset A
  have heval (x : Fin n → ℝ) : H x = ∑ B ∈ s, D.g B x :=
    affineSumApply s D.g x
  have hsub : A ⊆ P := by
    rcases hA with h | ⟨v, hv, h⟩
    · exact h.1
    · rw [h]
      exact Set.singleton_subset_iff.mpr hv.1
  have hne : A.Nonempty := by
    rcases hA with h | ⟨v, _, h⟩
    · exact h.2.1
    · exact ⟨v, by simp [h]⟩
  have hnn (x : Fin n → ℝ) (hx : x ∈ P) : 0 ≤ H x := by
    rw [heval]
    exact D.sum_nonneg s hs hx
  have hzero : {x ∈ P | H x = 0} = A := by
    ext x
    constructor
    · rintro ⟨hx, hHx⟩
      apply D.intersection A hA x hx
      intro B hB hAB
      have hBs : B ∈ s := Finset.mem_filter.mpr ⟨hB, hAB⟩
      have hle : D.g B x ≤ ∑ C ∈ s, D.g C x := by
        exact Finset.single_le_sum (fun C hC => D.nonneg C (hs hC) x hx) hBs
      rw [← heval, hHx] at hle
      exact (D.zero B hB x hx).mp (le_antisymm hle (D.nonneg B hB x hx))
    · intro hx
      refine ⟨hsub hx, ?_⟩
      rw [heval]
      apply Finset.sum_eq_zero
      intro B hB
      obtain ⟨hBF, hAB⟩ := Finset.mem_filter.mp hB
      exact (D.zero B hBF x (hsub hx)).mpr (hAB hx)
  have hmin : (∀ x ∈ P, 0 ≤ H x) ∧ ∃ x ∈ P, H x = 0 := by
    refine ⟨hnn, ?_⟩
    obtain ⟨x, hx⟩ := hne
    have hm : x ∈ {x ∈ P | H x = 0} := by rw [hzero]; exact hx
    exact ⟨x, hm.1, hm.2⟩
  have hnc : ∃ x ∈ P, 0 < H x := by
    by_contra hh
    have he : A = P := by
      apply Set.Subset.antisymm hsub
      intro x hx
      rw [← hzero]
      exact ⟨hx, le_antisymm
        (le_of_not_gt (fun hp => hh ⟨x, hx, hp⟩)) (hnn x hx)⟩
    rw [he, D.dim] at hd
    omega
  let V := D.vertices.toFinset
  let w : ℕ := ∑ x ∈ V, ∑ B ∈ s, D.a B x
  have hint : ∀ x ∈ P.extremePoints ℝ, ∃ k : ℕ, k ≤ w ∧ H x = k := by
    intro x hx
    refine ⟨∑ B ∈ s, D.a B x, ?_, ?_⟩
    · have hxV : x ∈ V := D.vertices.mem_toFinset.mpr hx
      exact Finset.single_le_sum (f := fun y => ∑ B ∈ s, D.a B y)
        (fun _ _ => Nat.zero_le _) hxV
    · rw [heval, D.sum_cast s hs hx]
  obtain ⟨L, h, hL, _, hconst, hdim, hspan⟩ :=
    Sec2.lemma_2_3_b_int hn hP hnt H hmin hnc w hint
  rw [hzero] at hspan
  refine ⟨L, h, hL, ?_, hdim, hspan⟩
  intro x hx
  exact (heval x).symm.trans (hconst x hx)

private lemma spanDimMono {A B : Set (Fin n → ℝ)}
    (h : vectorSpan ℝ A ≤ vectorSpan ℝ B) :
    affineDim A ≤ affineDim B :=
  Submodule.finrank_mono h

private lemma singletonDim (v : Fin n → ℝ) : affineDim ({v} : Set (Fin n → ℝ)) = 0 := by
  simp [affineDim]

private lemma vertexHeight (D : Fan Λ P) (hn : 1 ≤ n)
    (hP : IsLatticePolytope Λ P) (hnt : HasNoTriangularTwoFace P) :
    ∃ (s : Finset (Set (Fin n → ℝ))) (x : Fin n → ℝ),
      s ⊆ D.facets ∧ x ∈ P ∧ (n : ℝ) ≤ ∑ B ∈ s, D.g B x := by
  obtain ⟨v, hv, _⟩ := hP.2.2
  obtain ⟨L, h, hL, hconst, hdim, hspan⟩ :=
    D.descent hn hP.1 hnt {v} (Or.inr ⟨v, hv, rfl⟩)
      (by rw [singletonDim]; omega)
  have hLd := spanDimMono hspan
  rw [singletonDim] at hLd
  obtain ⟨x, hx⟩ := hL.2.1
  refine ⟨D.through {v}, x, D.through_subset _, hL.1 hx, ?_⟩
  rw [hconst x hx]
  exact_mod_cast (show n ≤ h by omega)

end Geometry

/-- **Theorem 1.1(a):** Every lattice `n`-polytope (`n ≥ 1`) without triangular `2`-faces
satisfies `V(P) ≥ 1`. -/
theorem theorem_1_1_a_proof {n : ℕ} (hn : 1 ≤ n)
    {Λ : AddSubgroup (Fin n → ℝ)} {P : Set (Fin n → ℝ)}
    (hP : IsLatticePolytope Λ P) (hnt : HasNoTriangularTwoFace P) :
    (1 : ℝ) ≤ normalizedLatticeVolume Λ P := by
  induction n with
  | zero => omega
  | succ d ih =>
    obtain ⟨D⟩ := makeFan hn hP hnt
    have hw : ∀ B ∈ D.facets, 1 ≤ D.w B := by
      intro B hB
      by_cases hd : d = 0
      · exact ((D.sectionData B hB).1 (by omega)).ge
      · obtain ⟨Γ, Q, hQ, hntQ, he, _⟩ :=
          (D.sectionData B hB).2 (by omega)
        rw [he]
        exact ih (by omega) hQ hntQ
    obtain ⟨s, x, hs, hx, hh⟩ := vertexHeight D hn hP hnt
    have hbound := hh.trans (D.sum_le_volume hw s hs hx)
    have hpos : (0 : ℝ) < (d.succ : ℝ) := by positivity
    by_contra hlt
    have hv : normalizedLatticeVolume Λ P < 1 := lt_of_not_ge hlt
    have hmul := mul_lt_mul_of_pos_left hv hpos
    rw [mul_one] at hmul
    exact (not_lt_of_ge hbound) hmul

section LargePolygon

variable {n : ℕ} {P : Set (Fin n → ℝ)}
    {Λ : AddSubgroup (Fin n → ℝ)}

private lemma latticeCoordinates {v : Fin n → (Fin n → ℝ)}
    {z : Fin n → ℝ} (hz : z ∈ Submodule.span ℤ (Set.range v)) :
    ∃ c : Fin n → ℤ, z = ∑ i, c i • v i := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine ⟨fun j => if j = i then 1 else 0, ?_⟩
    simp [ite_smul]
  | zero =>
    exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a + b, ?_⟩
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, ha, hb]
  | smul k x _ hx =>
    obtain ⟨a, ha⟩ := hx
    refine ⟨fun i => k * a i, ?_⟩
    rw [ha, Finset.smul_sum]
    simp only [mul_smul]

private lemma parityPair {Γ : AddSubgroup (Fin 2 → ℝ)}
    {Q : Set (Fin 2 → ℝ)} (hQ : IsLatticePolytope Γ Q)
    (t : Finset (Fin 2 → ℝ)) (ht : t.card = 5)
    (htQ : ∀ x ∈ t, x ∈ Q.extremePoints ℝ) :
    ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ∃ u ∈ Γ, x - y = u + u := by
  obtain ⟨v, _, hv⟩ := hQ.2.1
  obtain ⟨o, _, ho⟩ := hQ.2.2
  have hcoord : ∀ x : Fin 2 → ℝ, ∃ c : Fin 2 → ℤ,
      x ∈ t → x - o = ∑ i, c i • v i := by
    intro x
    by_cases hx : x ∈ t
    · have hm : x - o ∈ Submodule.span ℤ (Set.range v) := by
        have hm : x - o ∈ (Γ : Set (Fin 2 → ℝ)) := ho x (htQ x hx)
        rw [hv] at hm
        exact hm
      obtain ⟨c, hc⟩ := latticeCoordinates hm
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose c hc using hcoord
  let color : (Fin 2 → ℝ) → Fin 2 → Fin 2 :=
    fun x i => ⟨(c x i % 2).toNat, by omega⟩
  have hpair : ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ color x = color y := by
    by_contra hnone
    have hinj : Set.InjOn color (t : Set (Fin 2 → ℝ)) := by
      intro x hx y hy he
      by_contra hne
      exact hnone ⟨x, hx, y, hy, hne, he⟩
    have hcard : (t.image color).card = t.card :=
      Finset.card_image_of_injOn hinj
    have hu := Finset.card_le_univ (t.image color)
    rw [hcard, ht] at hu
    norm_num [Fintype.card_fun] at hu
  obtain ⟨x, hx, y, hy, hxy, he⟩ := hpair
  let b : Fin 2 → ℤ := fun i => (c x i - c y i) / 2
  have hb (i : Fin 2) : c x i - c y i = b i + b i := by
    have hh := congrArg Fin.val (congrFun he i)
    change (c x i % 2).toNat = (c y i % 2).toNat at hh
    unfold b
    omega
  let u := ∑ i, b i • v i
  have hu : u ∈ Γ := by
    change u ∈ (Γ : Set (Fin 2 → ℝ))
    rw [hv]
    change (∑ i, b i • v i) ∈ Submodule.span ℤ (Set.range v)
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  refine ⟨x, hx, y, hy, hxy, u, hu, ?_⟩
  calc
    x - y = (x - o) - (y - o) := by abel
    _ = (∑ i, c x i • v i) - ∑ i, c y i • v i := by
      rw [hc x hx, hc y hy]
    _ = ∑ i, (c x i - c y i) • v i := by
      simp only [sub_smul, Finset.sum_sub_distrib]
    _ = u + u := by
      simp only [hb, add_smul, Finset.sum_add_distrib, u]

private lemma slackParity {Γ : AddSubgroup (Fin 2 → ℝ)}
    {Q : Set (Fin 2 → ℝ)} (D : Fan Γ Q) (hQ : IsLatticePolytope Γ Q)
    (s : Finset (Set (Fin 2 → ℝ))) (hs : s ⊆ D.facets)
    (t : Finset (Fin 2 → ℝ)) (ht : t.card = 5)
    (htQ : ∀ x ∈ t, x ∈ Q.extremePoints ℝ) :
    ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧
      ∀ B ∈ s, ∃ k : ℤ, (D.a B x : ℤ) - D.a B y = k + k := by
  obtain ⟨x, hx, y, hy, hxy, u, hu, he⟩ := parityPair hQ t ht htQ
  refine ⟨x, hx, y, hy, hxy, ?_⟩
  intro B hB
  obtain ⟨k, hk⟩ := D.linearInteger B (hs hB) u hu
  refine ⟨k, ?_⟩
  have hh : (D.a B x : ℝ) - (D.a B y : ℝ) = (k : ℝ) + (k : ℝ) := by
    rw [D.cast_a (hs hB) (htQ x hx), D.cast_a (hs hB) (htQ y hy),
      affineDifference, he, map_add, hk]
  exact_mod_cast hh

private structure FiveSupports (D : Fan Λ P) (R : Set (Fin n → ℝ)) where
  s : Finset (Set (Fin n → ℝ))
  subset : s ⊆ D.facets
  card : s.card = 5
  disjoint : Disjoint (D.through R) s
  edge : ∀ L : Set (Fin n → ℝ), IsFace P L →
    affineDim L = 1 → vectorSpan ℝ L ≤ vectorSpan ℝ R →
    ∀ x ∈ L.extremePoints ℝ, ∀ y ∈ L.extremePoints ℝ, x ≠ y →
      (s.filter fun B => D.a B x = D.a B y).card ≤ 2
  plane : ∀ L : Set (Fin n → ℝ), IsTwoFace P L →
    vectorSpan ℝ L ≤ vectorSpan ℝ R →
    ∀ t : Finset (Fin n → ℝ), (∀ x ∈ t, x ∈ L.extremePoints ℝ) →
      PlanarTests s t D.a

private lemma liftFacet (hP : IsPolytope P)
    {R E : Set (Fin n → ℝ)} (hR : IsFace P R) (hE : IsFacet R E) :
    ∃ B : Set (Fin n → ℝ), IsFacet P B ∧ R ∩ B = E := by
  obtain ⟨x, hx, hxE⟩ := Set.not_subset.mp
    (show ¬ R ⊆ E from fun h => hE.2.1 (Set.Subset.antisymm hE.1.1 h))
  obtain ⟨B, hB, hEB, hxB⟩ :=
    facetAvoid hP (faceTrans hP hR hE.1) (hR.1 hx) hxE
  have hsub : E ⊆ R ∩ B := fun y hy => ⟨hE.1.1 hy, hEB hy⟩
  have hface : IsFace R (R ∩ B) := by
    obtain ⟨g, hg, he⟩ := hB.1.2.2
    refine ⟨Set.inter_subset_left, hE.1.2.1.mono hsub, g,
      fun y hy => hg y (hR.1 hy), ?_⟩
    ext y
    rw [he]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hR.1 h.1, h.2⟩⟩
  have hne : R ∩ B ≠ R := by
    intro he
    have hm : x ∈ R ∩ B := he.symm ▸ hx
    exact hxB hm.2
  refine ⟨B, hB, ?_⟩
  by_contra hn
  have hd1 := faceDimStrict hE.1 hsub Set.inter_subset_left (Ne.symm hn)
  have hd2 := faceDimStrict hface Set.inter_subset_left Set.Subset.rfl hne
  have hd := hE.2.2
  omega

private lemma atMostTwo {α : Type*} (s : Finset α)
    (h : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x ≠ y → x ≠ z → y ≠ z → False) :
    s.card ≤ 2 := by
  by_contra hn
  obtain ⟨x, hx, y, hy, hxy⟩ := twoPoints (t := s) (by omega)
  have hym : y ∈ s.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxy, hy⟩
  have hpos : 0 < ((s.erase x).erase y).card := by
    rw [Finset.card_erase_of_mem hym, Finset.card_erase_of_mem hx]
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
  obtain ⟨hzy, hz'⟩ := Finset.mem_erase.mp hz
  obtain ⟨hzx, hzS⟩ := Finset.mem_erase.mp hz'
  exact h x hx y hy z hzS hxy (Ne.symm hzx) (Ne.symm hzy)

private lemma extremeBetween {A : Set (Fin n → ℝ)}
    {x y z : Fin n → ℝ} (hx : x ∈ A) (hy : y ∈ A)
    (hz : z ∈ A.extremePoints ℝ) (hxz : x ≠ z)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (he : z - x = t • (y - x)) : False := by
  have hm : z ∈ openSegment ℝ x y := by
    refine ⟨1 - t, t, by linarith, ht, by ring, ?_⟩
    calc
      (1 - t) • x + t • y = x + t • (y - x) := by module
      _ = z := by rw [← he]; abel
  have hh := hz.2 hx hy hm
  first
  | exact hxz hh
  | exact hxz hh.symm

private lemma extremeNotCollinear {A : Set (Fin n → ℝ)}
    {x y z : Fin n → ℝ} (hx : x ∈ A.extremePoints ℝ)
    (hy : y ∈ A.extremePoints ℝ) (hz : z ∈ A.extremePoints ℝ)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (t : ℝ) (he : z - x = t • (y - x)) : False := by
  rcases lt_trichotomy t 0 with ht | ht | ht
  · have hp : 0 < 1 - t := by linarith
    have he' : z - y = (1 - t) • (x - y) := by
      calc
        z - y = z - x + (x - y) := by abel
        _ = (1 - t) • (x - y) := by rw [he]; module
    have hrev : x - y = (1 - t)⁻¹ • (z - y) := by
      rw [he', inv_smul_smul₀ hp.ne']
    exact extremeBetween hy.1 hz.1 hx (Ne.symm hxy)
      (inv_pos.mpr hp) (inv_lt_one_of_one_lt₀ (by linarith)) hrev
  · rw [ht, zero_smul] at he
    exact hxz (sub_eq_zero.mp he).symm
  · rcases lt_trichotomy t 1 with ht' | ht' | ht'
    · exact extremeBetween hx.1 hy.1 hz hxz ht ht' he
    · rw [ht', one_smul] at he
      have hh := congrArg (fun w : Fin n → ℝ => w + x) he
      apply hyz
      simpa only [sub_add_cancel] using hh.symm
    · have hrev : y - x = t⁻¹ • (z - x) := by
        rw [he, inv_smul_smul₀ ht.ne']
      exact extremeBetween hx.1 hz.1 hy hxy (inv_pos.mpr ht)
        (inv_lt_one_of_one_lt₀ ht') hrev

private lemma lineVertices {A : Set (Fin n → ℝ)}
    (t : Finset (Fin n → ℝ)) (ht : ∀ x ∈ t, x ∈ A.extremePoints ℝ)
    (W : Submodule ℝ (Fin n → ℝ)) (hd : Module.finrank ℝ W ≤ 1)
    (hw : ∀ x ∈ t, ∀ y ∈ t, x - y ∈ W) :
    t.card ≤ 2 := by
  apply atMostTwo
  intro x hx y hy z hz hxy hxz hyz
  have hne : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  have h1 : Module.finrank ℝ (ℝ ∙ (y - x)) = 1 := by
    apply finrank_span_singleton
    exact hne
  have he : ℝ ∙ (y - x) = W := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_le.mpr
      exact Set.singleton_subset_iff.mpr (hw y hy x hx)
    · omega
  have hm : z - x ∈ ℝ ∙ (y - x) := by
    rw [he]
    exact hw z hz x hx
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
  exact extremeNotCollinear (ht x hx) (ht y hy) (ht z hz)
    hxy hxz hyz c hc.symm

private lemma pointOutside {A : Set (Fin n → ℝ)} (hd : 0 < affineDim A)
    (x : Fin n → ℝ) : ∃ y ∈ A, y ∉ ({x} : Set (Fin n → ℝ)) := by
  apply Set.not_subset.mp
  intro h
  have hh := spanDimMono (vectorSpan_mono ℝ h)
  rw [singletonDim] at hh
  omega

private lemma fivePolygonEdges {R : Set (Fin n → ℝ)}
    (hR : IsPolytope R) (hd : affineDim R = 2)
    (h5 : 5 ≤ (R.extremePoints ℝ).ncard) :
    ∃ U : Finset (Set (Fin n → ℝ)), U.card = 5 ∧ ∀ E ∈ U, IsFacet R E := by
  let hf := facetFinite hR
  let T := hf.toFinset
  have hT (E : Set (Fin n → ℝ)) : E ∈ T ↔ IsFacet R E := hf.mem_toFinset
  obtain ⟨t, ht, htR⟩ := choosePoints (by decide : 0 < 5) h5
  have hincident (x : Fin n → ℝ) (hx : x ∈ t) :
      2 ≤ (T.filter fun E => x ∈ E).card := by
    have hv := vertexFace hR (htR x hx)
    obtain ⟨y, hy, hyx⟩ := pointOutside (A := R) (by omega) x
    obtain ⟨E, hE, hxE, hyE⟩ := facetAvoid hR hv hy hyx
    have hdE := hE.2.2
    obtain ⟨z, hz, hzx⟩ := pointOutside (A := E) (by omega) x
    obtain ⟨F, hF, hxF, hzF⟩ := facetAvoid hR hv (hE.1.1 hz) hzx
    have hne : E ≠ F := by
      intro he
      exact hzF (he ▸ hz)
    have hsub : ({E, F} : Finset (Set (Fin n → ℝ))) ⊆
        T.filter fun B => x ∈ B := by
      intro B hB
      simp only [Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with hBE | hBF
      · subst B
        exact Finset.mem_filter.mpr ⟨(hT E).mpr hE, hxE rfl⟩
      · subst B
        exact Finset.mem_filter.mpr ⟨(hT F).mpr hF, hxF rfl⟩
    simpa [hne] using Finset.card_le_card hsub
  have hends (E : Set (Fin n → ℝ)) (hE : E ∈ T) :
      (t.filter fun x => x ∈ E).card ≤ 2 := by
    have hdE := ((hT E).mp hE).2.2
    apply lineVertices _ (A := R) _ (vectorSpan ℝ E)
    · change affineDim E ≤ 1
      omega
    · intro x hx y hy
      exact vsub_mem_vectorSpan ℝ (Finset.mem_filter.mp hx).2
        (Finset.mem_filter.mp hy).2
    · intro x hx
      exact htR x (Finset.mem_filter.mp hx).1
  have hl : (∑ _x ∈ t, (2 : ℕ)) ≤
      ∑ x ∈ t, ∑ E ∈ T, (if x ∈ E then 1 else 0 : ℕ) := by
    apply Finset.sum_le_sum
    intro x hx
    rw [countIndicator]
    exact hincident x hx
  rw [Finset.sum_comm] at hl
  have hu : (∑ E ∈ T, ∑ x ∈ t, (if x ∈ E then 1 else 0 : ℕ)) ≤
      ∑ _E ∈ T, (2 : ℕ) := by
    apply Finset.sum_le_sum
    intro E hE
    rw [countIndicator]
    exact hends E hE
  have hh := hl.trans hu
  simp only [Finset.sum_const, smul_eq_mul, ht] at hh
  obtain ⟨U, hU, hcard⟩ := smallSubset T 5 (by omega)
  exact ⟨U, hcard, fun E hE => (hT E).mp (hU hE)⟩

private lemma planeBasis {W : Submodule ℝ (Fin n → ℝ)}
    (hd : Module.finrank ℝ W = 2)
    {u v : Fin n → ℝ} (hu : u ∈ W) (hv : v ∈ W) (hne : u ≠ 0)
    (f : (Fin n → ℝ) →ₗ[ℝ] ℝ) (hfu : f u = 0) (hfv : f v ≠ 0)
    {z : Fin n → ℝ} (hz : z ∈ W) :
    ∃ a b : ℝ, z = a • u + b • v := by
  let U := ℝ ∙ u
  let V := U ⊔ ℝ ∙ v
  have h1 : Module.finrank ℝ U = 1 := by
    unfold U
    apply finrank_span_singleton
    exact hne
  have hlt : U < V := by
    refine lt_of_le_of_ne le_sup_left ?_
    intro he
    have hm : v ∈ U := by
      rw [he]
      exact (show ℝ ∙ v ≤ V from le_sup_right) (Submodule.mem_span_singleton_self _)
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hm
    apply hfv
    rw [← ha, map_smul, hfu, smul_zero]
  have hdim := Submodule.finrank_lt_finrank_of_lt hlt
  have he : V = W := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply sup_le
      · apply Submodule.span_le.mpr
        exact Set.singleton_subset_iff.mpr hu
      · apply Submodule.span_le.mpr
        exact Set.singleton_subset_iff.mpr hv
    · omega
  have hm : z ∈ V := he.symm ▸ hz
  obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.mp hm
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hp
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hq
  exact ⟨a, b, by rw [ha, hb, hpq]⟩

private lemma oppositeSlacks {W : Submodule ℝ (Fin n → ℝ)}
    (hd : Module.finrank ℝ W = 2)
    (f g : (Fin n → ℝ) →ₗ[ℝ] ℝ)
    (hsep : ∃ v ∈ W, 0 < f v ∧ g v < 0)
    {u : Fin n → ℝ} (hu : u ∈ W) (hne : u ≠ 0)
    (hfu : f u = 0) (hgu : g u = 0)
    {z : Fin n → ℝ} (hz : z ∈ W) (hfz : f z < 0) :
    0 < g z := by
  obtain ⟨v, hv, hfv, hgv⟩ := hsep
  obtain ⟨a, b, he⟩ := planeBasis hd hu hv hne f hfu hfv.ne' hz
  rw [he, map_add, map_smul, map_smul, hfu, smul_zero, zero_add,
    smul_eq_mul] at hfz
  have hb : b < 0 := by
    by_contra hn
    exact (not_lt_of_ge (mul_nonneg (le_of_not_gt hn) hfv.le)) hfz
  rw [he, map_add, map_smul, map_smul, hgu, smul_zero, zero_add, smul_eq_mul]
  exact mul_pos_of_neg_of_neg hb hgv

private lemma fiveCuts (D : Fan Λ P) (hP : IsFullDimPolytope P)
    {R : Set (Fin n → ℝ)} (hR : IsTwoFace P R)
    (h5 : 5 ≤ (R.extremePoints ℝ).ncard) :
    ∃ s : Finset (Set (Fin n → ℝ)), s ⊆ D.facets ∧ s.card = 5 ∧
      Disjoint (D.through R) s ∧
      (∀ B ∈ s, ∃ u ∈ vectorSpan ℝ R, 0 < (D.g B).linear u) ∧
      (∀ B ∈ s, ∀ C ∈ s, B ≠ C →
        ∃ u ∈ vectorSpan ℝ R, 0 < (D.g B).linear u ∧ (D.g C).linear u < 0) := by
  obtain ⟨U, hU, hfac⟩ := fivePolygonEdges (facePoly hP.1 hR.1) hR.2 h5
  have hex : ∀ E : Set (Fin n → ℝ), ∃ B : Set (Fin n → ℝ),
      E ∈ U → IsFacet P B ∧ R ∩ B = E := by
    intro E
    by_cases h : E ∈ U
    · obtain ⟨B, hB, he⟩ := liftFacet hP.1 hR.1 (hfac E h)
      exact ⟨B, fun _ => ⟨hB, he⟩⟩
    · exact ⟨∅, fun he => (h he).elim⟩
  choose b hb using hex
  let s := U.image b
  have hs : s ⊆ D.facets := by
    intro B hB
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hB
    exact (D.mem_facets _).mpr (hb E hE).1
  have hinj : Set.InjOn b (U : Set (Set (Fin n → ℝ))) := by
    intro E hE F hF he
    rw [← (hb E hE).2, ← (hb F hF).2, he]
  have hsCard : s.card = 5 := (Finset.card_image_of_injOn hinj).trans hU
  have hcut (B : Set (Fin n → ℝ)) (hB : B ∈ s) :
      IsFacet R (R ∩ B) := by
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hB
    rw [(hb E hE).2]
    exact hfac E hE
  have hdiff (B : Set (Fin n → ℝ)) (hB : B ∈ s)
      (C : Set (Fin n → ℝ)) (hC : C ∈ s) (hne : B ≠ C) :
      R ∩ B ≠ R ∩ C := by
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hC
    rw [(hb E hE).2, (hb F hF).2]
    exact fun he => hne (congrArg b he)
  have hpos (B : Set (Fin n → ℝ)) (hB : B ∈ s)
      (x : Fin n → ℝ) (hx : x ∈ R) (hxb : x ∉ R ∩ B) :
      0 < D.g B x := by
    have hxP := hR.1.1 hx
    refine lt_of_le_of_ne (D.nonneg B (hs hB) x hxP) ?_
    intro he
    exact hxb ⟨hx, (D.zero B (hs hB) x hxP).mp he.symm⟩
  have hzero (B : Set (Fin n → ℝ)) (hB : B ∈ s)
      (x : Fin n → ℝ) (hx : x ∈ R ∩ B) : D.g B x = 0 :=
    (D.zero B (hs hB) x (hR.1.1 hx.1)).mpr hx.2
  refine ⟨s, hs, hsCard, ?_, ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro B hBR hB
    have hsub := (Finset.mem_filter.mp hBR).2
    exact (hcut B hB).2.1 (Set.inter_eq_left.mpr hsub)
  · intro B hB
    obtain ⟨x, hx, hxB⟩ := Set.not_subset.mp
      (show ¬ R ⊆ R ∩ B from fun h =>
        (hcut B hB).2.1 (Set.Subset.antisymm Set.inter_subset_left h))
    obtain ⟨y, hy⟩ := (hcut B hB).1.2.1
    refine ⟨x - y, vsub_mem_vectorSpan ℝ hx hy.1, ?_⟩
    rw [← affineDifference, hzero B hB y hy, sub_zero]
    exact hpos B hB x hx hxB
  · intro B hB C hC hne
    obtain ⟨x, hx, hxB⟩ := Set.not_subset.mp
      (facetNotSubset (hcut C hC) (hcut B hB) (Ne.symm (hdiff B hB C hC hne)))
    obtain ⟨y, hy, hyC⟩ := Set.not_subset.mp
      (facetNotSubset (hcut B hB) (hcut C hC) (hdiff B hB C hC hne))
    refine ⟨x - y, vsub_mem_vectorSpan ℝ hx.1 hy.1, ?_, ?_⟩
    · rw [← affineDifference, hzero B hB y hy, sub_zero]
      exact hpos B hB x hx.1 hxB
    · rw [← affineDifference, hzero C hC x hx, zero_sub]
      exact neg_neg_of_pos (hpos C hC y hy.1 hyC)

private lemma fiveSupportingFacets (D : Fan Λ P)
    (hP : IsFullDimPolytope P)
    {R : Set (Fin n → ℝ)} (hR : IsTwoFace P R)
    (h5 : 5 ≤ (R.extremePoints ℝ).ncard) :
    Nonempty (FiveSupports D R) := by
  obtain ⟨s, hs, hcard, hdis, hactive, hsep⟩ := fiveCuts D hP hR h5
  let W := vectorSpan ℝ R
  let f := fun B : Set (Fin n → ℝ) => (D.g B).linear
  have hd : Module.finrank ℝ W = 2 := hR.2
  have hdiff (B : Set (Fin n → ℝ)) (hB : B ∈ s)
      (x : Fin n → ℝ) (hx : x ∈ P.extremePoints ℝ)
      (y : Fin n → ℝ) (hy : y ∈ P.extremePoints ℝ) :
      f B (x - y) = (D.a B x : ℝ) - (D.a B y : ℝ) := by
    unfold f
    rw [← affineDifference, D.cast_a (hs hB) hx, D.cast_a (hs hB) hy]
  have hopp (B : Set (Fin n → ℝ)) (hB : B ∈ s)
      (C : Set (Fin n → ℝ)) (hC : C ∈ s) (hne : B ≠ C)
      {u : Fin n → ℝ} (hu : u ∈ W) (hu0 : u ≠ 0)
      (hbu : f B u = 0) (hcu : f C u = 0)
      {z : Fin n → ℝ} (hz : z ∈ W) (hbz : f B z < 0) :
      0 < f C z :=
    oppositeSlacks hd (f B) (f C) (hsep B hB C hC hne)
      hu hu0 hbu hcu hz hbz
  refine ⟨⟨s, hs, hcard, hdis, ?_, ?_⟩⟩
  · intro L hL _ hspan x hx y hy hxy
    have hu : x - y ∈ W := hspan (vsub_mem_vectorSpan ℝ hx.1 hy.1)
    have hu0 : x - y ≠ 0 := sub_ne_zero.mpr hxy
    let T := s.filter fun B => D.a B x = D.a B y
    have hz (B : Set (Fin n → ℝ)) (hB : B ∈ T) : f B (x - y) = 0 := by
      obtain ⟨hb, he⟩ := Finset.mem_filter.mp hB
      rw [hdiff B hb x (D.faceVertices L hL hx) y (D.faceVertices L hL hy),
        he, sub_self]
    apply atMostTwo
    intro B hB C hC F hF hBC hBF hCF
    have hb := (Finset.mem_filter.mp hB).1
    have hc := (Finset.mem_filter.mp hC).1
    have hf := (Finset.mem_filter.mp hF).1
    obtain ⟨v, hv, hbv, hcv⟩ := hsep B hb C hc hBC
    have hfv := hopp C hc F hf hCF hu hu0 (hz C hC) (hz F hF) hv hcv
    have hbneg : f B (-v) < 0 := by
      rw [map_neg]
      exact neg_neg_of_pos hbv
    have hfneg := hopp B hb F hf hBF hu hu0 (hz B hB) (hz F hF)
      (W.neg_mem hv) hbneg
    rw [map_neg] at hfneg
    linarith
  · intro L hL hspan t ht
    have hW : vectorSpan ℝ L = W := by
      apply Submodule.eq_of_le_of_finrank_le hspan
      change affineDim R ≤ affineDim L
      rw [hR.2, hL.2]
    have hv (x : Fin n → ℝ) (hx : x ∈ t) : x ∈ P.extremePoints ℝ :=
      D.faceVertices L hL.1 (ht x hx)
    have hw (x : Fin n → ℝ) (hx : x ∈ t)
        (y : Fin n → ℝ) (hy : y ∈ t) : x - y ∈ W :=
      hspan (vsub_mem_vectorSpan ℝ (ht x hx).1 (ht y hy).1)
    have hnonconstant (B : Set (Fin n → ℝ)) (hB : B ∈ s) :
        ∃ z ∈ L, 0 < D.g B z := by
      by_contra hn
      have hz (z : Fin n → ℝ) (hz : z ∈ L) : D.g B z = 0 := by
        exact le_antisymm (le_of_not_gt (fun h => hn ⟨z, hz, h⟩))
          (D.nonneg B (hs hB) z (hL.1.1 hz))
      obtain ⟨u, hu, hbu⟩ := hactive B hB
      have hm : u ∈ vectorSpan ℝ L := by rw [hW]; exact hu
      exact hbu.ne' (vanishSpan (D.g B) hz hm)
    refine ⟨?_, ?_, ?_⟩
    · intro B hB k
      let K := W ⊓ LinearMap.ker (f B)
      have hlt : K < W := by
        refine lt_of_le_of_ne inf_le_left ?_
        intro he
        obtain ⟨u, hu, hbu⟩ := hactive B hB
        have hm : u ∈ K := he.symm ▸ hu
        exact hbu.ne' hm.2
      have hdim := Submodule.finrank_lt_finrank_of_lt hlt
      refine lineVertices _ (A := L) ?_ K (by omega) ?_
      · intro x hx
        exact ht x (Finset.mem_filter.mp hx).1
      · intro x hx y hy
        obtain ⟨hxt, hxe⟩ := Finset.mem_filter.mp hx
        obtain ⟨hyt, hye⟩ := Finset.mem_filter.mp hy
        refine ⟨hw x hxt y hyt, ?_⟩
        change f B (x - y) = 0
        rw [hdiff B hB x (hv x hxt) y (hv y hyt), hxe, hye, sub_self]
    · intro x hx
      let Z := s.filter fun B =>
        2 ≤ (t.filter fun y => D.a B y = 0).card ∧ D.a B x = 0
      have hdata (B : Set (Fin n → ℝ)) (hB : B ∈ Z) :
          ∃ u ∈ W, u ≠ 0 ∧ f B u = 0 ∧ ∀ C ∈ Z, C ≠ B → 0 < f C u := by
        obtain ⟨hb, hsize, hbx⟩ := Finset.mem_filter.mp hB
        let Y := t.filter fun y => D.a B y = 0
        have hxY : x ∈ Y := Finset.mem_filter.mpr ⟨hx, hbx⟩
        have hsize' : 2 ≤ Y.card := hsize
        have hpos : 0 < (Y.erase x).card := by
          rw [Finset.card_erase_of_mem hxY]
          omega
        obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
        obtain ⟨hyx, hyY⟩ := Finset.mem_erase.mp hy
        obtain ⟨hyt, hby⟩ := Finset.mem_filter.mp hyY
        have hu := hw y hyt x hx
        have hu0 : y - x ≠ 0 := sub_ne_zero.mpr hyx
        have hbu : f B (y - x) = 0 := by
          rw [hdiff B hb y (hv y hyt) x (hv x hx), hby, hbx, sub_self]
        refine ⟨y - x, hu, hu0, hbu, ?_⟩
        intro C hC hne
        obtain ⟨hc, _, hcx⟩ := Finset.mem_filter.mp hC
        have hcu : 0 ≤ f C (y - x) := by
          rw [hdiff C hc y (hv y hyt) x (hv x hx), hcx, Nat.cast_zero, sub_zero]
          exact Nat.cast_nonneg _
        refine lt_of_le_of_ne hcu ?_
        intro he
        obtain ⟨z, hz, hbz⟩ := hnonconstant B hb
        have hzx : x - z ∈ W := hspan (vsub_mem_vectorSpan ℝ (ht x hx).1 hz)
        have hbx0 : D.g B x = 0 := by
          rw [← D.cast_a (hs hb) (hv x hx), hbx, Nat.cast_zero]
        have hcx0 : D.g C x = 0 := by
          rw [← D.cast_a (hs hc) (hv x hx), hcx, Nat.cast_zero]
        have hbneg : f B (x - z) < 0 := by
          unfold f
          rw [← affineDifference, hbx0, zero_sub]
          exact neg_neg_of_pos hbz
        have hcp := hopp B hb C hc (Ne.symm hne) hu hu0 hbu he.symm hzx hbneg
        unfold f at hcp
        rw [← affineDifference, hcx0, zero_sub] at hcp
        linarith [D.nonneg C (hs hc) z (hL.1.1 hz)]
      apply atMostTwo
      intro B hB C hC F hF hBC hBF hCF
      obtain ⟨u, hu, hu0, hbu, hpu⟩ := hdata B hB
      obtain ⟨v, hvW, _, hcv, hpv⟩ := hdata C hC
      obtain ⟨w, hwW, _, hfw, hpw⟩ := hdata F hF
      have hcu := hpu C hC (Ne.symm hBC)
      have hfu := hpu F hF (Ne.symm hBF)
      have hbv := hpv B hB hBC
      have hfv := hpv F hF (Ne.symm hCF)
      have hbw := hpw B hB hBF
      have hcw := hpw C hC hCF
      obtain ⟨a, b, he⟩ := planeBasis hd hu hvW hu0 (f B) hbu hbv.ne' hwW
      rw [he, map_add, map_smul, map_smul, hbu, smul_zero, zero_add,
        smul_eq_mul] at hbw
      rw [he, map_add, map_smul, map_smul, hcv, smul_zero, add_zero,
        smul_eq_mul] at hcw
      have ha : 0 < a := by
        by_contra hn
        exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg
          (le_of_not_gt hn) hcu.le)) hcw
      have hb : 0 < b := by
        by_contra hn
        exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg
          (le_of_not_gt hn) hbv.le)) hbw
      rw [he, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hfw
      exact (add_pos (mul_pos ha hfu) (mul_pos hb hfv)).ne' hfw
    · intro B hB C hC hne x hx y hy hxy hbe hce z hz hbz
      have hbu : f B (x - y) = 0 := by
        rw [hdiff B hB x (hv x hx) y (hv y hy), hbe, sub_self]
      have hcu : f C (x - y) = 0 := by
        rw [hdiff C hC x (hv x hx) y (hv y hy), hce, sub_self]
      have hbneg : f B (z - x) < 0 := by
        rw [hdiff B hB z (hv z hz) x (hv x hx)]
        exact sub_neg.mpr (by exact_mod_cast hbz)
      have hcp := hopp B hB C hC hne (hw x hx y hy) (sub_ne_zero.mpr hxy)
        hbu hcu (hw z hz x hx) hbneg
      rw [hdiff C hC z (hv z hz) x (hv x hx)] at hcp
      exact_mod_cast sub_pos.mp hcp

private lemma facetLowerBounds (D : Fan Λ P) (hn : 1 ≤ n) :
    ∀ B ∈ D.facets, 1 ≤ D.w B := by
  intro B hB
  by_cases he : n = 1
  · exact ((D.sectionData B hB).1 he).ge
  · obtain ⟨Γ, Q, hQ, hntQ, hw, _⟩ :=
      (D.sectionData B hB).2 (by omega)
    rw [hw]
    exact theorem_1_1_a_proof (by omega) hQ hntQ

private lemma planarVolume {Γ : AddSubgroup (Fin 2 → ℝ)}
    {Q : Set (Fin 2 → ℝ)} (D : Fan Γ Q)
    (hQ : IsLatticePolytope Γ Q)
    {R : Set (Fin 2 → ℝ)} (hR : IsTwoFace Q R)
    (h5 : 5 ≤ (R.extremePoints ℝ).ncard) :
    (2 : ℝ) < normalizedLatticeVolume Γ Q := by
  obtain ⟨S⟩ := fiveSupportingFacets D hQ.1 hR h5
  obtain ⟨t, ht, htR⟩ := choosePoints (by decide : 0 < 5) h5
  have htQ (x : Fin 2 → ℝ) (hx : x ∈ t) : x ∈ Q.extremePoints ℝ :=
    D.faceVertices R hR.1 (htR x hx)
  have htest := S.plane R hR le_rfl t htR
  have hpar := slackParity D hQ S.s S.subset t ht htQ
  obtain ⟨x, hx, hsum⟩ :=
    fivePointEstimate S.s t D.a S.card ht htest hpar
  have hreal : (5 : ℝ) ≤ ∑ B ∈ S.s, D.g B x := by
    rw [← D.sum_cast S.s S.subset (htQ x hx)]
    exact_mod_cast hsum
  have hvol := D.sum_le_volume (facetLowerBounds D (by decide)) S.s S.subset
    (htQ x hx).1
  norm_num at hvol
  linarith

private lemma edgeContribution (D : Fan Λ P) {R L : Set (Fin n → ℝ)}
    (S : FiveSupports D R) (hL : IsFace P L)
    (hd : affineDim L = 1) (hspan : vectorSpan ℝ L ≤ vectorSpan ℝ R) :
    ∃ x ∈ L, (2 : ℝ) ≤ ∑ B ∈ S.s, D.g B x := by
  obtain ⟨t, ht, htL⟩ := choosePoints (by decide : 0 < 2)
    (D.edgeVertices L hL hd)
  obtain ⟨x, hx, y, hy, hxy⟩ := twoPoints (t := t) (by omega)
  have hxL := htL x hx
  have hyL := htL y hy
  have he := S.edge L hL hd hspan x hxL y hyL hxy
  rcases twoEndpointEstimate S.s (fun B => D.a B x) (fun B => D.a B y)
      S.card he with h | h
  · refine ⟨x, hxL.1, ?_⟩
    rw [← D.sum_cast S.s S.subset (D.faceVertices L hL hxL)]
    exact_mod_cast h
  · refine ⟨y, hyL.1, ?_⟩
    rw [← D.sum_cast S.s S.subset (D.faceVertices L hL hyL)]
    exact_mod_cast h

private lemma planeContribution (D : Fan Λ P) {R L : Set (Fin n → ℝ)}
    (S : FiveSupports D R) (hnt : HasNoTriangularTwoFace P)
    (hL : IsTwoFace P L) (hspan : vectorSpan ℝ L ≤ vectorSpan ℝ R) :
    ∃ x ∈ L, (4 : ℝ) ≤ ∑ B ∈ S.s, D.g B x := by
  obtain ⟨t, ht, htL⟩ := choosePoints (by decide : 0 < 4) (hnt L hL)
  have htest := S.plane L hL hspan t htL
  obtain ⟨x, hx, hsum⟩ := fourPointEstimate S.s t D.a S.card ht htest
  have hxL := htL x hx
  refine ⟨x, hxL.1, ?_⟩
  rw [← D.sum_cast S.s S.subset (D.faceVertices L hL.1 hxL)]
  exact_mod_cast hsum

private lemma faceContribution (D : Fan Λ P) {R L : Set (Fin n → ℝ)}
    (S : FiveSupports D R) (hnt : HasNoTriangularTwoFace P)
    (hR : IsTwoFace P R) (hL : IsFace P L)
    (hspan : vectorSpan ℝ L ≤ vectorSpan ℝ R) :
    ∃ x ∈ L, 2 * (affineDim L : ℝ) ≤ ∑ B ∈ S.s, D.g B x := by
  have hd := spanDimMono hspan
  rw [hR.2] at hd
  have hcases : affineDim L = 0 ∨ affineDim L = 1 ∨ affineDim L = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · obtain ⟨x, hx⟩ := hL.2.1
    refine ⟨x, hx, ?_⟩
    simpa [h0] using D.sum_nonneg S.s S.subset (hL.1 hx)
  · obtain ⟨x, hx, hh⟩ := edgeContribution D S hL h1 hspan
    refine ⟨x, hx, ?_⟩
    simpa [h1] using hh
  · obtain ⟨x, hx, hh⟩ := planeContribution D S hnt ⟨hL, h2⟩ hspan
    refine ⟨x, hx, ?_⟩
    norm_num [h2]
    exact hh

private lemma higherVolume (D : Fan Λ P) (hn : 3 ≤ n)
    (hP : IsLatticePolytope Λ P) (hnt : HasNoTriangularTwoFace P)
    {R : Set (Fin n → ℝ)} (hR : IsTwoFace P R)
    (h5 : 5 ≤ (R.extremePoints ℝ).ncard)
    (hw : ∀ B ∈ D.through R, 2 < D.w B) :
    (2 : ℝ) < normalizedLatticeVolume Λ P := by
  obtain ⟨S⟩ := fiveSupportingFacets D hP.1 hR h5
  obtain ⟨L, h, hL, hconst, hdim, hspan⟩ :=
    D.descent (by omega) hP.1 hnt R (Or.inl hR.1) (by rw [hR.2]; omega)
  have hLd := spanDimMono hspan
  rw [hR.2] at hLd
  have hh : 0 < h := by omega
  obtain ⟨x, hx, hT⟩ := faceContribution D S hnt hR hL hspan
  have hxP := hL.1 hx
  have hpos : 0 < ∑ B ∈ D.through R, D.g B x := by
    rw [hconst x hx]
    exact_mod_cast hh
  have hb := D.strict_bound (facetLowerBounds D (by omega))
    (D.through R) S.s (D.through_subset R) S.subset S.disjoint hw hxP hpos
  rw [hconst x hx] at hb
  have hd : (n : ℝ) ≤ (affineDim L : ℝ) + (h : ℝ) := by
    exact_mod_cast hdim
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  by_contra hbad
  have hv : normalizedLatticeVolume Λ P ≤ 2 := le_of_not_gt hbad
  have hm := mul_le_mul_of_nonneg_left hv hn0
  linarith

end LargePolygon

/-- **Theorem 1.1(c):** Every lattice `n`-polytope (`n ≥ 1`) without triangular `2`-faces and
with a `2`-face having at least `5` vertices satisfies `V(P) > 2`. -/
theorem theorem_1_1_c_proof {n : ℕ} (hn : 1 ≤ n)
    {Λ : AddSubgroup (Fin n → ℝ)} {P : Set (Fin n → ℝ)}
    (hP : IsLatticePolytope Λ P) (hnt : HasNoTriangularTwoFace P)
    (h5 : ∃ F : Set (Fin n → ℝ), IsTwoFace P F ∧ 5 ≤ (F.extremePoints ℝ).ncard) :
    (2 : ℝ) < normalizedLatticeVolume Λ P := by
  induction n with
  | zero => omega
  | succ d ih =>
    obtain ⟨R, hR, hcard⟩ := h5
    obtain ⟨D⟩ := makeFan hn hP hnt
    have hdim : affineDim R ≤ affineDim P :=
      spanDimMono (vectorSpan_mono ℝ hR.1.1)
    rw [hR.2, D.dim] at hdim
    by_cases he : d = 1
    · subst d
      exact planarVolume D hP hR hcard
    · have hn3 : 3 ≤ d.succ := by omega
      apply higherVolume D hn3 hP hnt hR hcard
      intro B hB
      obtain ⟨hBF, hRB⟩ := Finset.mem_filter.mp hB
      obtain ⟨Γ, Q, hQ, hntQ, hw, hlarge⟩ :=
        (D.sectionData B hBF).2 (by omega)
      rw [hw]
      exact ih (by omega) hQ hntQ (hlarge R hR hcard hRB)

theorem facet_integral_frame_export {n : ℕ} (hn : 2 ≤ n)
    {Λ : AddSubgroup (Fin n → ℝ)} {P : Set (Fin n → ℝ)}
    (hP : IsLatticePolytope Λ P)
    (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ) (hg : IsNormalizedFacetSlack P g) :
    ∃ (m : ℕ) (r : ℝ)
      (f : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ))
      (s : (Fin n → ℝ) ≃ᵃ[ℝ] (ℝ × (Fin m → ℝ))),
      1 ≤ m ∧ m < n ∧ 0 < r ∧
      f.linear '' (Λ : Set (Fin n → ℝ)) =
        (integerLattice n : Set (Fin n → ℝ)) ∧
      (∀ U : Set (Fin n → ℝ), volume.real (s '' U) = volume.real U) ∧
      (∀ x, (s (f x)).1 = g x * r) ∧
      IsFullDimPolytope {z : Fin m → ℝ | ((0 : ℝ), z) ∈ (f.trans s) '' P} ∧
      ∀ x ∈ P.extremePoints ℝ,
        (∃ k : ℤ, (s (f x)).1 = (k : ℝ)) ∧
        (s (f x)).2 ∈ integerLattice m := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  let B : Set (Fin (m + 1) → ℝ) := {x ∈ P | g x = 0}
  have hB_face : IsFace P B := hg.2.2.2.1
  have hB_dim : affineDim B = m := by
    have hd : affineDim B + 1 = affineDim P := hg.2.2.2.2.2
    rw [fullDimension hP.1] at hd
    omega
  have hB_poly : IsPolytope B := facePoly hP.1.1 hB_face
  have hB_ne : (B.extremePoints ℝ).Nonempty := by
    by_contra h
    have he := polyVertexHull hB_poly
    rw [Set.not_nonempty_iff_eq_empty.mp h] at he
    simp at he
    obtain ⟨x, hxP, hxg⟩ := hg.2.1
    exact Set.notMem_empty x (he ▸ ⟨hxP, hxg⟩)
  obtain ⟨o, ho⟩ := hB_ne
  obtain ⟨v, _, hv⟩ := hP.2.2
  have hoP := faceExtreme hB_face ho
  have hdiff (x : Fin (m + 1) → ℝ) (hx : x ∈ P.extremePoints ℝ) :
      x - o ∈ Λ := by
    rw [show x - o = (x - v) - (o - v) by abel]
    exact Λ.sub_mem (hv x hx) (hv o hoP)
  have hz (x : Fin (m + 1) → ℝ) (hx : x ∈ B) : g x = 0 := hx.2
  have hp : ∃ x, 0 < g x := by
    obtain ⟨x, _, hx1⟩ := hg.2.2.1
    exact ⟨x, by linarith⟩
  obtain ⟨b, hb, hspan⟩ := adaptedLatticeBasis hP.2.1 hB_poly hB_dim ho.1
    (fun x hx => hdiff x (faceExtreme hB_face hx)) g hz hp
  obtain ⟨fc, rc, hfc, hrc, hfull⟩ := facetChart hB_poly hB_dim ho.1 g hz b hb
  let flip : (Fin (m + 1) → ℝ) ≃ₗ[ℝ] (Fin (m + 1) → ℝ) :=
    { toFun := fun z i => Fin.cases (-z 0) (fun j => z j.succ) i
      invFun := fun z i => Fin.cases (-z 0) (fun j => z j.succ) i
      map_add' := by
        intro u v; ext i; cases i using Fin.cases with
        | zero => change -(u 0 + v 0) = -u 0 + -v 0; ring
        | succ j => rfl
      map_smul' := by
        intro c u; ext i; cases i using Fin.cases with
        | zero => change -(c * u 0) = c * (-u 0); ring
        | succ j => rfl
      left_inv := by
        intro z; ext i; cases i using Fin.cases with
        | zero => change -(-z 0) = z 0; ring
        | succ j => rfl
      right_inv := by
        intro z; ext i; cases i using Fin.cases with
        | zero => change -(-z 0) = z 0; ring
        | succ j => rfl }
  let L : (Fin (m + 1) → ℝ) ≃ₗ[ℝ] (Fin (m + 1) → ℝ) := b.equivFun.trans flip
  let f : (Fin (m + 1) → ℝ) ≃ᵃ[ℝ] (Fin (m + 1) → ℝ) :=
    (AffineEquiv.vaddConst ℝ (-o)).trans L.toAffineEquiv
  have hf_apply (x : Fin (m + 1) → ℝ) : f x = L (x - o) := by
    change L (x + -o) = L (x - o)
    rw [sub_eq_add_neg]
  have hf_lin (u : Fin (m + 1) → ℝ) : f.linear u = L u := by
    have h1 := f.map_vadd (0 : Fin (m + 1) → ℝ) u
    change f (u + 0) = f.linear u + f 0 at h1
    rw [add_zero, hf_apply, hf_apply, zero_sub, map_neg] at h1
    have h2 : L (u - o) = L u + -L o := by
      rw [map_sub, sub_eq_add_neg]
    exact add_right_cancel (h1.symm.trans h2)
  let sLin : (Fin (m + 1) → ℝ) ≃ₗ[ℝ] (ℝ × (Fin m → ℝ)) :=
    { toFun := fun z => (z 0, fun j => z j.succ)
      invFun := fun p => joinCoord p.1 p.2
      map_add' := by intro u v; rfl
      map_smul' := by intro c u; rfl
      left_inv := by
        intro z; ext i; cases i using Fin.cases with
        | zero => exact joinCoord_zero _ _
        | succ j => exact joinCoord_succ _ _ j
      right_inv := by
        rintro ⟨t, z⟩; apply Prod.ext
        · exact joinCoord_zero t z
        · ext j; exact joinCoord_succ t z j }
  let s : (Fin (m + 1) → ℝ) ≃ᵃ[ℝ] (ℝ × (Fin m → ℝ)) := sLin.toAffineEquiv
  let r : ℝ := -(g.linear (b 0))⁻¹
  have hneg := hb.2.1
  have hr : 0 < r := by
    unfold r
    rw [← inv_neg]
    exact inv_pos.mpr (neg_pos.mpr hneg)
  have hsf (x : Fin (m + 1) → ℝ) :
      s (f x) = (-b.equivFun (x - o) 0, fun j : Fin m => b.equivFun (x - o) j.succ) := by
    rw [hf_apply]
    apply Prod.ext
    · rfl
    · ext j; rfl
  have hcoord (x : Fin (m + 1) → ℝ) : (s (f x)).1 = g x * r := by
    rw [hsf]
    have hg0 : g x = g.linear (x - o) := by
      rw [← affineDifference, hz o ho.1, sub_zero]
    rw [hg0, adaptedFormula hb (x - o)]
    unfold r
    field_simp [hneg.ne]
  have hlat_img : f.linear '' (Λ : Set (Fin (m + 1) → ℝ)) =
      (integerLattice (m + 1) : Set (Fin (m + 1) → ℝ)) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨u, hu, rfl⟩
      rw [hf_lin]
      intro i
      cases i using Fin.cases with
      | zero =>
        obtain ⟨k, hk⟩ := integralCoordinates b hspan hu 0
        exact ⟨-k, by change -b.equivFun u 0 = _; rw [hk, Int.cast_neg]⟩
      | succ j =>
        obtain ⟨k, hk⟩ := integralCoordinates b hspan hu j.succ
        exact ⟨k, hk⟩
    · intro z hz_int
      let z' : Fin (m + 1) → ℝ := flip z
      have hz'_int (i : Fin (m + 1)) : ∃ k : ℤ, z' i = k := by
        cases i using Fin.cases with
        | zero =>
          obtain ⟨k, hk⟩ := hz_int 0
          exact ⟨-k, by change -z 0 = _; rw [hk, Int.cast_neg]⟩
        | succ j => exact hz_int j.succ
      let u := b.equivFun.symm z'
      have hu : u ∈ Λ := by
        change u ∈ (Λ : Set (Fin (m + 1) → ℝ))
        rw [hspan]
        have hsum : u = ∑ i, z' i • b i := by
          apply b.equivFun.injective
          change b.equivFun (b.equivFun.symm z') = b.equivFun (∑ i, z' i • b i)
          rw [LinearEquiv.apply_symm_apply, map_sum]
          ext j
          simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul,
            coordinateBasis, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte]
        rw [hsum]
        apply Submodule.sum_mem
        intro i _
        obtain ⟨k, hk⟩ := hz'_int i
        rw [hk, Int.cast_smul_eq_zsmul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
      refine ⟨u, hu, ?_⟩
      rw [hf_lin]
      change flip (b.equivFun (b.equivFun.symm (flip z))) = z
      rw [LinearEquiv.apply_symm_apply]
      exact flip.right_inv z
  have hs_vol (U : Set (Fin (m + 1) → ℝ)) :
      volume.real (s '' U) = volume.real U := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have hp := MeasureTheory.volume_preserving_piFinSuccAbove
      (fun _ : Fin (m + 1) => ℝ) 0
    have he_eq : ∀ z : Fin (m + 1) → ℝ, s z = e z := by
      intro z
      apply Prod.ext
      · rfl
      · ext j
        change z j.succ = z ((0 : Fin (m + 1)).succAbove j)
        simp [Fin.succAbove]
    have him : s '' U = e.symm ⁻¹' U := by
      ext p
      constructor
      · rintro ⟨z, hz, rfl⟩
        rw [he_eq z]
        change e.symm (e z) ∈ U
        rwa [e.symm_apply_apply]
      · intro hp_mem
        refine ⟨e.symm p, hp_mem, ?_⟩
        rw [he_eq, e.apply_symm_apply]
    unfold Measure.real
    rw [him]
    exact congrArg ENNReal.toReal (hp.symm.measure_preimage_equiv U)
  have hsec_eq : {z : Fin m → ℝ | ((0 : ℝ), z) ∈ (f.trans s) '' P} =
      (fun z => z - fc o) '' (fc '' B) := by
    ext z
    constructor
    · rintro ⟨x, hxP, hxs⟩
      change s (f x) = ((0 : ℝ), z) at hxs
      have hx0 : g x = 0 := by
        have h1 : (s (f x)).1 = 0 := congrArg Prod.fst hxs
        rw [hcoord] at h1
        exact (mul_eq_zero.mp h1).resolve_right hr.ne'
      have hxB : x ∈ B := ⟨hxP, hx0⟩
      refine ⟨fc x, ⟨x, hxB, rfl⟩, ?_⟩
      ext j
      change (fc x - fc o) j = z j
      rw [hfc x o j]
      have h2 := congrFun (congrArg Prod.snd ((hsf x).symm.trans hxs)) j
      exact h2
    · rintro ⟨_, ⟨x, hxB, rfl⟩, rfl⟩
      refine ⟨x, hxB.1, ?_⟩
      change s (f x) = ((0 : ℝ), fc x - fc o)
      apply Prod.ext
      · change (s (f x)).1 = 0
        rw [hcoord, hxB.2, zero_mul]
      · change (s (f x)).2 = fc x - fc o
        rw [hsf]
        ext j
        exact (hfc x o j).symm
  have hsec_full :
      IsFullDimPolytope {z : Fin m → ℝ | ((0 : ℝ), z) ∈ (f.trans s) '' P} := by
    rw [hsec_eq]
    let tr : (Fin m → ℝ) ≃ᵃ[ℝ] (Fin m → ℝ) := AffineEquiv.vaddConst ℝ (-fc o)
    have htr : (fun z => z - fc o) = (tr : (Fin m → ℝ) → (Fin m → ℝ)) := by
      ext z; simp [tr, sub_eq_add_neg]
    rw [htr]
    refine ⟨chartPoly tr.toAffineMap (chartPoly fc hB_poly), ?_⟩
    obtain ⟨y, hy⟩ := hfull
    refine ⟨tr y, ?_⟩
    have ho_img : IsOpen (tr '' interior (fc '' B)) := by
      have heq : (tr : (Fin m → ℝ) → (Fin m → ℝ)) = fun z => z + -fc o := by
        ext z; rfl
      rw [heq]
      exact (Homeomorph.addRight (-fc o)).isOpenMap _ isOpen_interior
    exact interior_maximal (Set.image_mono interior_subset) ho_img ⟨y, hy, rfl⟩
  refine ⟨m, r, f, s, hm, by omega, hr, hlat_img, hs_vol, hcoord, hsec_full, ?_⟩
  intro x hx
  have hfx : f x ∈ integerLattice (m + 1) := by
    rw [hf_apply, ← hf_lin]
    change f.linear (x - o) ∈ (integerLattice (m + 1) : Set (Fin (m + 1) → ℝ))
    rw [← hlat_img]
    exact ⟨x - o, hdiff x hx, rfl⟩
  refine ⟨hfx 0, fun j => hfx j.succ⟩

theorem lattice_facet_datum_export {n : ℕ} (hn : 2 ≤ n)
    {Λ : AddSubgroup (Fin n → ℝ)} {P : Set (Fin n → ℝ)}
    (hP : IsLatticePolytope Λ P) (hnt : HasNoTriangularTwoFace P)
    {B : Set (Fin n → ℝ)} (hB : IsFacet P B) :
    ∃ (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ) (w : ℝ)
      (Γ : AddSubgroup (Fin (n - 1) → ℝ))
      (fc : (Fin n → ℝ) →ᵃ[ℝ] (Fin (n - 1) → ℝ))
      (rc : (Fin (n - 1) → ℝ) →ᵃ[ℝ] (Fin n → ℝ)),
      (∀ x ∈ P, 0 ≤ g x) ∧
      B = {x ∈ P | g x = 0} ∧
      (∀ x ∈ P.extremePoints ℝ, ∃ k : ℕ, g x = (k : ℝ)) ∧
      (∀ x ∈ P, g x * w =
        (n : ℝ) * normalizedLatticeVolume Λ (convexHull ℝ (insert x B))) ∧
      (∀ x ∈ B, rc (fc x) = x) ∧
      (∀ u ∈ Λ, fc.linear u ∈ Γ) ∧
      (∀ v ∈ Γ, rc.linear v ∈ Λ) ∧
      IsLatticePolytope Γ (fc '' B) ∧
      HasNoTriangularTwoFace (fc '' B) ∧
      w = normalizedLatticeVolume Γ (fc '' B) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have hpoly := facePoly hP.1.1 hB.1
  have hd : affineDim B = d := by
    have h1 := hB.2.2
    rw [fullDimension hP.1] at h1
    omega
  have hne : (B.extremePoints ℝ).Nonempty := by
    by_contra h
    have he := polyVertexHull hpoly
    rw [Set.not_nonempty_iff_eq_empty.mp h] at he
    simp at he
    exact hB.1.2.1.ne_empty he.symm
  obtain ⟨o, ho⟩ := hne
  obtain ⟨v, _, hv⟩ := hP.2.2
  have hoP := faceExtreme hB.1 ho
  have hdiff (x : Fin (d + 1) → ℝ) (hx : x ∈ P.extremePoints ℝ) :
      x - o ∈ Λ := by
    rw [show x - o = (x - v) - (o - v) by abel]
    exact Λ.sub_mem (hv x hx) (hv o hoP)
  obtain ⟨g0, hg0, he⟩ := hB.1.2.2
  have hz (x : Fin (d + 1) → ℝ) (hx : x ∈ B) : g0 x = 0 := by
    rw [he] at hx; exact hx.2
  have hp : ∃ x, 0 < g0 x := by
    obtain ⟨x, hx, hxB⟩ := Set.not_subset.mp
      (show ¬ P ⊆ B from fun h => hB.2.1 (Set.Subset.antisymm hB.1.1 h))
    refine ⟨x, lt_of_le_of_ne (hg0 x hx) ?_⟩
    intro h; apply hxB; rw [he]; exact ⟨hx, h.symm⟩
  obtain ⟨b, hb, hspan⟩ := adaptedLatticeBasis hP.2.1 hpoly hd ho.1
    (fun x hx => hdiff x (faceExtreme hB.1 hx)) g0 hz hp
  let L_fc : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    LinearMap.pi fun i => (LinearMap.proj i.succ).comp b.equivFun.toLinearMap
  let J_rc : (Fin d → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ) :=
    { toFun := fun z => joinCoord 0 z
      map_add' := by
        intro u v; ext i; cases i using Fin.cases with
        | zero => simp [joinCoord_zero]
        | succ j => simp [joinCoord_succ]
      map_smul' := by
        intro c u; ext i; cases i using Fin.cases with
        | zero => simp [joinCoord_zero]
        | succ j => simp [joinCoord_succ] }
  let fc : (Fin (d + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ) :=
    L_fc.toAffineMap - AffineMap.const ℝ (Fin (d + 1) → ℝ) (L_fc o)
  let rc : (Fin d → ℝ) →ᵃ[ℝ] (Fin (d + 1) → ℝ) :=
    (b.equivFun.symm.toLinearMap.comp J_rc).toAffineMap +
      AffineMap.const ℝ (Fin d → ℝ) o
  have hfc_apply (x : Fin (d + 1) → ℝ) : fc x = L_fc (x - o) := by
    change L_fc x - L_fc o = L_fc (x - o); rw [map_sub]
  have hfc (x y : Fin (d + 1) → ℝ) (i : Fin d) :
      (fc x - fc y) i = b.equivFun (x - y) i.succ := by
    rw [hfc_apply, hfc_apply, ← map_sub, show x - o - (y - o) = x - y by abel]; rfl
  have hrc (x : Fin (d + 1) → ℝ) (hx : x ∈ B) : rc (fc x) = x := by
    have h0 : b.equivFun (x - o) 0 = 0 := by
      have hh := adaptedFormula hb (x - o)
      rw [← affineDifference, hz x hx, hz o ho.1, sub_zero] at hh
      exact (mul_eq_zero.mp hh.symm).resolve_right hb.2.1.ne
    have heJ : J_rc (fc x) = b.equivFun (x - o) := by
      ext i; change joinCoord 0 (fc x) i = _
      cases i using Fin.cases with
      | zero => rw [joinCoord_zero, h0]
      | succ j => rw [joinCoord_succ, hfc_apply]; rfl
    change b.equivFun.symm (J_rc (fc x)) + o = x
    rw [heJ, LinearEquiv.symm_apply_apply, sub_add_cancel]
  have hfull : (interior (fc '' B)).Nonempty :=
    chartInterior fc rc hpoly ⟨o, ho.1⟩ hd hrc
  let bStd := Pi.basisFun ℝ (Fin d)
  have hstd_span : (integerLattice d : Set (Fin d → ℝ)) =
      (Submodule.span ℤ (Set.range bStd) : Set (Fin d → ℝ)) := by
    apply Set.Subset.antisymm
    · intro z hz_int
      have hsum : (∑ i, z i • bStd i) = z := by
        ext j; simp [Finset.sum_apply, bStd, Pi.basisFun_apply, Pi.single_apply]
      rw [← hsum]
      apply Submodule.sum_mem
      intro i _
      obtain ⟨k, hk⟩ := hz_int i
      rw [hk, Int.cast_smul_eq_zsmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
    · intro z hz_sp
      induction hz_sp using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        intro j
        by_cases h : j = i
        · exact ⟨1, by simp [bStd, Pi.basisFun_apply, Pi.single_apply, h]⟩
        · exact ⟨0, by simp [bStd, Pi.basisFun_apply, Pi.single_apply, h]⟩
      | zero => exact (integerLattice d).zero_mem
      | add x y _ _ hx hy => exact (integerLattice d).add_mem hx hy
      | smul a x _ hx => exact (integerLattice d).zsmul_mem hx a
  have hΓ : IsFullLattice (integerLattice d) := ⟨⇑bStd, bStd.linearIndependent, hstd_span⟩
  have hcov : latticeCovolume (integerLattice d) = 1 := by
    rw [covolumeOfBasis bStd hstd_span]
    have heM : Matrix.of (⇑bStd) = (1 : Matrix (Fin d) (Fin d) ℝ) := by
      ext i j; simp [bStd, Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply, eq_comm]
    unfold rowDet; rw [heM, Matrix.det_one, abs_one]
  let c : ℝ := -(g0.linear (b 0))⁻¹
  have hneg := hb.2.1
  have hc : 0 < c := by
    unfold c; rw [← inv_neg]; exact inv_pos.mpr (neg_pos.mpr hneg)
  have hcoord (u : Fin (d + 1) → ℝ) : c * g0.linear u = -b.equivFun u 0 := by
    rw [adaptedFormula hb u]; unfold c; field_simp [hneg.ne]
  have hlat (x : Fin (d + 1) → ℝ) (hx : x ∈ B.extremePoints ℝ) :
      fc x - fc o ∈ integerLattice d := by
    intro i; rw [hfc]
    exact integralCoordinates b hspan (hdiff x (faceExtreme hB.1 hx)) _
  obtain ⟨hQ, hntQ, _⟩ := chartSection hP.1.1 hnt hB.1 fc rc hrc hfull hΓ ho hlat
  let g := c • g0
  let w := normalizedLatticeVolume (integerLattice d) (fc '' B)
  refine ⟨g, w, integerLattice d, fc, rc, ?_, ?_, ?_, ?_, hrc, ?_, ?_, hQ, hntQ, rfl⟩
  · intro x hx; exact mul_nonneg hc.le (hg0 x hx)
  · rw [he]; ext x; constructor
    · rintro ⟨hxP, hx0⟩; exact ⟨hxP, by change c * g0 x = 0; rw [hx0, mul_zero]⟩
    · rintro ⟨hxP, hx0⟩
      exact ⟨hxP, (mul_eq_zero.mp hx0).resolve_left hc.ne'⟩
  · intro x hx
    obtain ⟨k, hk⟩ := integralCoordinates b hspan (hdiff x hx) 0
    have hg_eq : g x = ((-k : ℤ) : ℝ) := by
      have hh := hcoord (x - o)
      rw [← affineDifference, hz o ho.1, sub_zero, hk] at hh
      change c * g0 x = _
      rw [hh, Int.cast_neg]
    have hk0 : (0 : ℝ) ≤ ((-k : ℤ) : ℝ) := by
      rw [← hg_eq]; exact mul_nonneg hc.le (hg0 x hx.1)
    have hk' : (0 : ℤ) ≤ -k := by exact_mod_cast hk0
    refine ⟨(-k).toNat, ?_⟩
    rw [hg_eq]; exact_mod_cast (Int.toNat_of_nonneg hk').symm
  · intro x hx
    have hh (y : Fin (d + 1) → ℝ) (hy : y ∈ B) :
        b.equivFun (y - x) 0 = c * g0 x := by
      have h1 := hcoord (y - x)
      rw [← affineDifference, hz y hy, zero_sub, mul_neg] at h1
      exact (neg_injective h1).symm
    have hw_eq : w = volume.real (fc '' B) := by
      unfold w normalizedLatticeVolume; rw [hcov, div_one]
    change c * g0 x * w = _
    rw [hw_eq, coordinateVolume b hspan x]
    exact (coneCoordinateFormula hpoly ⟨o, ho.1⟩ b fc hfc x (c * g0 x)
      (mul_nonneg hc.le (hg0 x hx)) hh).symm
  · intro u hu i
    have h1 : fc.linear u = L_fc u := by simp [fc]
    rw [h1]
    exact integralCoordinates b hspan hu i.succ
  · intro z hz_int
    have h1 : rc.linear z = b.equivFun.symm (J_rc z) := by simp [rc]
    rw [h1]
    change b.equivFun.symm (J_rc z) ∈ (Λ : Set (Fin (d + 1) → ℝ))
    rw [hspan]
    have hsum : b.equivFun.symm (J_rc z) = ∑ i : Fin d, z i • b i.succ := by
      apply b.equivFun.injective
      rw [LinearEquiv.apply_symm_apply, map_sum]
      ext k
      cases k using Fin.cases with
      | zero =>
        change joinCoord 0 z 0 = _
        rw [joinCoord_zero]
        simp [Finset.sum_apply, coordinateBasis]
      | succ j =>
        change joinCoord 0 z j.succ = _
        rw [joinCoord_succ]
        simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul,
          coordinateBasis, Fin.succ_inj, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum]
    apply Submodule.sum_mem
    intro i _
    obtain ⟨k, hk⟩ := hz_int i
    rw [hk, Int.cast_smul_eq_zsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i.succ))

end LatticeVolumesIllumination.Sec3
