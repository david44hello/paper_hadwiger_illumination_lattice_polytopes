-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LatticeVolumesIllumination.Sec2.PlanarPoly
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic

/-!
# Section 2 (Lemma 2.3): Height Descent and First-Layer Transfer

Proves Lemma 2.3(a), (b), (c):
- (a) Unique descending edge `[x, u]` at minimum positive height `b > 0` and tangent cone
  inclusion `A - u ⊆ T_x`.
- (b) Height descent chain: face `L` on which `H` is constant with `affineDim L ≥ n - h ≥ n - w`
  (integer-valued `H`) or `affineDim L ≥ n - m` (at most `m + 1` vertex values), and
  `vectorSpan ℝ L ≤ vectorSpan ℝ A`.
- (c) First-layer transfer: relative cover of a facet `B` tilts to illuminate `B` and the
  first positive layer `{H = b}` (when `b < H_max`), yielding `I(P) ≤ I(B) + I(C)` for
  `≤ 3` vertex heights or `4` heights with `C` a facet.
-/

open Set Finset
open scoped Pointwise Classical

@[expose] public section

namespace LatticeVolumesIllumination.Sec2

/-- Tangent cone of `P` at `x`: `{λ • (y - x) | λ ≥ 0, y ∈ P}`. -/
def tangentCone {n : ℕ} (P : Set (Fin n → ℝ)) (x : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {w | ∃ (lam : ℝ) (y : Fin n → ℝ), 0 ≤ lam ∧ y ∈ P ∧ w = lam • (y - x)}

private abbrev Pt (n : ℕ) := Fin n → ℝ

private abbrev Height (n : ℕ) := Pt n →ᵃ[ℝ] ℝ

private noncomputable def shifted {n : ℕ} (H : Height n) (a : ℝ) : Height n :=
  H - AffineMap.const ℝ (Pt n) a

private noncomputable def reversed {n : ℕ} (H : Height n) (a : ℝ) : Height n :=
  AffineMap.const ℝ (Pt n) a - H

@[simp] private lemma shifted_apply {n : ℕ} (H : Height n) (a : ℝ) (x : Pt n) :
    shifted H a x = H x - a := rfl

@[simp] private lemma reversed_apply {n : ℕ} (H : Height n) (a : ℝ) (x : Pt n) :
    reversed H a x = a - H x := rfl

private lemma linear_sub_apply {n : ℕ} (f : Height n) (x y : Pt n) :
    f.linear (x - y) = f x - f y := by
  have h : f ((x - y) + y) = f.linear (x - y) + f y :=
    f.map_vadd y (x - y)
  rw [sub_add_cancel] at h
  linarith

private lemma affine_combination {n : ℕ} (f : Height n) (x y : Pt n)
    (a b : ℝ) (hab : a + b = 1) :
    f (a • x + b • y) = a * f x + b * f y := by
  have he : a • x + b • y = a • (x - y) + y := by
    rw [show b = 1 - a by linarith]
    module
  rw [he]
  have hf : f (a • (x - y) + y) = f.linear (a • (x - y)) + f y :=
    f.map_vadd y (a • (x - y))
  rw [hf, map_smul, linear_sub_apply, smul_eq_mul]
  rw [show b = 1 - a by linarith]
  ring

private lemma poly_convex {n : ℕ} {P : Set (Pt n)} (hP : IsPolytope P) :
    Convex ℝ P := by
  obtain ⟨S, rfl⟩ := hP
  exact convex_convexHull ℝ _

private lemma poly_compact {n : ℕ} {P : Set (Pt n)} (hP : IsPolytope P) :
    IsCompact P := by
  obtain ⟨S, rfl⟩ := hP
  exact S.finite_toSet.isCompact_convexHull ℝ

private lemma poly_vertices_finite {n : ℕ} {P : Set (Pt n)} (hP : IsPolytope P) :
    (P.extremePoints ℝ).Finite := by
  obtain ⟨S, rfl⟩ := hP
  apply S.finite_toSet.subset
  exact extremePoints_convexHull_subset

private lemma poly_vertices_hull {n : ℕ} {P : Set (Pt n)} (hP : IsPolytope P) :
    convexHull ℝ (P.extremePoints ℝ) = P := by
  have hc := poly_compact hP
  have hv := poly_vertices_finite hP
  have h := closure_convexHull_extremePoints hc (poly_convex hP)
  rwa [(hv.isCompact_convexHull ℝ).isClosed.closure_eq] at h

private lemma affine_nonneg_hull {n : ℕ} {S : Set (Pt n)} (f : Height n)
    (hf : ∀ x ∈ S, 0 ≤ f x) :
    ∀ x ∈ convexHull ℝ S, 0 ≤ f x := by
  have hc : Convex ℝ {x | 0 ≤ f x} := by
    intro x hx y hy a b ha hb hab
    change 0 ≤ f (a • x + b • y)
    rw [affine_combination f x y a b hab]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  exact convexHull_min (fun x hx => hf x hx) hc

private lemma affine_zero_hull {n : ℕ} {S : Set (Pt n)} (f : Height n)
    (hf : ∀ x ∈ S, f x = 0) :
    ∀ x ∈ convexHull ℝ S, f x = 0 := by
  have hc : Convex ℝ {x | f x = 0} := by
    intro x hx y hy a b ha hb hab
    change f x = 0 at hx
    change f y = 0 at hy
    change f (a • x + b • y) = 0
    rw [affine_combination f x y a b hab, hx, hy]
    ring
  exact convexHull_min (fun x hx => hf x hx) hc

private lemma zero_slice_hull {n : ℕ} {S : Set (Pt n)} (f : Height n)
    (hf : ∀ x ∈ S, 0 ≤ f x) :
    {x ∈ convexHull ℝ S | f x = 0} = convexHull ℝ {x ∈ S | f x = 0} := by
  let T := {x ∈ S | f x = 0}
  let D := convexHull ℝ T
  have hD : Convex ℝ D := convex_convexHull ℝ _
  have hc : Convex ℝ {x | 0 ≤ f x ∧ (f x = 0 → x ∈ D)} := by
    intro x hx y hy a b ha hb hab
    change 0 ≤ f x ∧ (f x = 0 → x ∈ D) at hx
    change 0 ≤ f y ∧ (f y = 0 → y ∈ D) at hy
    change 0 ≤ f (a • x + b • y) ∧ (f (a • x + b • y) = 0 → _)
    rw [affine_combination f x y a b hab]
    have hax := mul_nonneg ha hx.1
    have hby := mul_nonneg hb hy.1
    refine ⟨add_nonneg hax hby, ?_⟩
    intro he
    rcases ha.eq_or_lt with h | h
    · have ha0 : a = 0 := h.symm
      have hb1 : b = 1 := by linarith
      have hy0 : f y = 0 := by simpa [ha0, hb1] using he
      simpa [ha0, hb1] using hy.2 hy0
    rcases hb.eq_or_lt with h' | h'
    · have hb0 : b = 0 := h'.symm
      have ha1 : a = 1 := by linarith
      have hx0 : f x = 0 := by simpa [ha1, hb0] using he
      simpa [ha1, hb0] using hx.2 hx0
    have hx0 : f x = 0 := by
      exact (mul_eq_zero.mp (show a * f x = 0 by linarith)).resolve_left h.ne'
    have hy0 : f y = 0 := by
      exact (mul_eq_zero.mp (show b * f y = 0 by linarith)).resolve_left h'.ne'
    exact hD (hx.2 hx0) (hy.2 hy0) ha hb hab
  have hs : S ⊆ {x | 0 ≤ f x ∧ (f x = 0 → x ∈ D)} := by
    intro x hx
    exact ⟨hf x hx, fun he => subset_convexHull ℝ T ⟨hx, he⟩⟩
  apply Set.Subset.antisymm
  · intro x hx
    exact (convexHull_min hs hc hx.1).2 hx.2
  · intro x hx
    exact ⟨convexHull_mono (show T ⊆ S from fun _ h => h.1) hx,
      affine_zero_hull f (S := T) (fun _ h => h.2) x hx⟩

private lemma poly_slice {n : ℕ} {P : Set (Pt n)} (hP : IsPolytope P)
    (H : Height n) (a : ℝ) (ha : ∀ y ∈ P, a ≤ H y) :
    {x ∈ P | H x = a} = convexHull ℝ {x ∈ P.extremePoints ℝ | H x = a} := by
  have h := zero_slice_hull (S := P.extremePoints ℝ) (shifted H a)
    (fun x hx => by simpa using sub_nonneg.mpr (ha x hx.1))
  rw [poly_vertices_hull hP] at h
  simpa only [shifted_apply, sub_eq_zero] using h

private lemma hull_nonempty_source {n : ℕ} {S : Set (Pt n)}
    (h : (convexHull ℝ S).Nonempty) : S.Nonempty := by
  by_contra hs
  rw [Set.not_nonempty_iff_eq_empty.mp hs] at h
  simpa using h

private lemma min_vertex {n : ℕ} {P : Set (Pt n)} (hP : IsPolytope P)
    (H : Height n) (a : ℝ)
    (ha : (∀ y ∈ P, a ≤ H y) ∧ ∃ y ∈ P, H y = a) :
    ∃ v ∈ P.extremePoints ℝ, H v = a := by
  have h : {y ∈ P | H y = a}.Nonempty := by
    obtain ⟨y, hy, he⟩ := ha.2
    exact ⟨y, hy, he⟩
  rw [poly_slice hP H a ha.1] at h
  exact hull_nonempty_source h

private lemma max_vertex {n : ℕ} {P : Set (Pt n)} (hP : IsPolytope P)
    (H : Height n) (a : ℝ)
    (ha : (∀ y ∈ P, H y ≤ a) ∧ ∃ y ∈ P, H y = a) :
    ∃ v ∈ P.extremePoints ℝ, H v = a := by
  have h0 : (∀ y ∈ P, 0 ≤ reversed H a y) ∧ ∃ y ∈ P, reversed H a y = 0 := by
    constructor
    · intro y hy
      simp only [reversed_apply]
      exact sub_nonneg.mpr (ha.1 y hy)
    · obtain ⟨y, hy, he⟩ := ha.2
      exact ⟨y, hy, by simp [he]⟩
  obtain ⟨v, hv, he⟩ := min_vertex hP (reversed H a) 0 h0
  exact ⟨v, hv, (sub_eq_zero.mp he).symm⟩

private lemma face_self {n : ℕ} {P : Set (Pt n)} (hne : P.Nonempty) :
    IsFace P P := by
  refine ⟨Set.Subset.rfl, hne, 0, ?_, ?_⟩
  · intro x hx
    simp
  · ext x
    simp

private lemma face_poly {n : ℕ} {P F : Set (Pt n)} (hP : IsPolytope P)
    (hF : IsFace P F) : IsPolytope F := by
  obtain ⟨_, _, f, hf, rfl⟩ := hF
  let S := {x ∈ P.extremePoints ℝ | f x = 0}
  have hS : S.Finite := (poly_vertices_finite hP).subset (fun _ h => h.1)
  refine ⟨hS.toFinset, ?_⟩
  rw [hS.coe_toFinset]
  exact poly_slice hP f 0 hf

private lemma face_vertices_subset {n : ℕ} {P F : Set (Pt n)}
    (hP : IsPolytope P) (hF : IsFace P F) :
    F.extremePoints ℝ ⊆ P.extremePoints ℝ := by
  obtain ⟨_, _, f, hf, rfl⟩ := hF
  rw [poly_slice hP f 0 hf]
  exact Set.Subset.trans extremePoints_convexHull_subset (fun _ h => h.1)

private lemma finite_minimum {ι : Type*} {S : Set ι}
    (hS : S.Finite) (f : ι → ℝ) (hne : S.Nonempty) :
    ∃ x ∈ S, ∀ y ∈ S, f x ≤ f y := by
  have ht : hS.toFinset.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hS.mem_toFinset.mpr hx⟩
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image hS.toFinset f ht
  exact ⟨x, hS.mem_toFinset.mp hx, fun y hy => hmin y (hS.mem_toFinset.mpr hy)⟩

private lemma finite_maximum {ι : Type*} {S : Set ι}
    (hS : S.Finite) (f : ι → ℝ) (hne : S.Nonempty) :
    ∃ x ∈ S, ∀ y ∈ S, f y ≤ f x := by
  obtain ⟨x, hx, hm⟩ := finite_minimum hS (fun y => -f y) hne
  exact ⟨x, hx, fun y hy => neg_le_neg_iff.mp (hm y hy)⟩

private lemma finite_positive_perturbation {ι : Type*} {S : Set ι}
    (hS : S.Finite) (f g : ι → ℝ) (hf : ∀ x ∈ S, 0 < f x) :
    ∃ t : ℝ, 0 < t ∧ ∀ x ∈ S, 0 < f x + t * g x := by
  let T := {x ∈ S | g x < 0}
  have hT : T.Finite := hS.subset (fun _ h => h.1)
  by_cases hne : T.Nonempty
  · obtain ⟨z, hz, hmin⟩ := finite_minimum hT (fun x => f x / (-g x)) hne
    have hr : 0 < f z / (-g z) := div_pos (hf z hz.1) (neg_pos.mpr hz.2)
    refine ⟨(f z / (-g z)) / 2, by positivity, ?_⟩
    intro x hx
    by_cases hg : g x < 0
    · have hlt : (f z / (-g z)) / 2 < f x / (-g x) :=
        lt_of_lt_of_le (by linarith) (hmin x ⟨hx, hg⟩)
      have hm := (lt_div_iff₀ (neg_pos.mpr hg)).mp hlt
      linarith
    · exact add_pos_of_pos_of_nonneg (hf x hx)
        (mul_nonneg (by positivity) (le_of_not_gt hg))
  · refine ⟨1, zero_lt_one, ?_⟩
    intro x hx
    have hg : 0 ≤ g x := le_of_not_gt (fun h => hne ⟨x, hx, h⟩)
    exact add_pos_of_pos_of_nonneg (hf x hx) (mul_nonneg zero_le_one hg)

private lemma face_trans {n : ℕ} {P F G : Set (Pt n)}
    (hP : IsPolytope P) (hF : IsFace P F) (hG : IsFace F G) :
    IsFace P G := by
  obtain ⟨hFP, _, f, hf, hFe⟩ := hF
  obtain ⟨hGF, hne, g, hg, hGe⟩ := hG
  let S := P.extremePoints ℝ \ F
  have hS : S.Finite := (poly_vertices_finite hP).subset (fun _ h => h.1)
  have hp : ∀ x ∈ S, 0 < f x := by
    intro x hx
    refine lt_of_le_of_ne (hf x hx.1.1) ?_
    intro he
    apply hx.2
    rw [hFe]
    exact ⟨hx.1.1, he.symm⟩
  obtain ⟨t, ht, hstrict⟩ := finite_positive_perturbation hS f g hp
  let q : Height n := f + t • g
  have hq : ∀ x : Pt n, q x = f x + t * g x := fun _ => rfl
  have hqV : ∀ x ∈ P.extremePoints ℝ, 0 ≤ q x ∧ (q x = 0 → x ∈ G) := by
    intro x hx
    rw [hq]
    by_cases hxF : x ∈ F
    · have hfx : f x = 0 := by
        rw [hFe] at hxF
        exact hxF.2
      have hgx := hg x hxF
      refine ⟨by rw [hfx, zero_add]; exact mul_nonneg ht.le hgx, ?_⟩
      intro he
      rw [hGe]
      refine ⟨hxF, ?_⟩
      rw [hfx, zero_add] at he
      exact (mul_eq_zero.mp he).resolve_left ht.ne'
    · have hs := hstrict x ⟨hx, hxF⟩
      exact ⟨hs.le, fun he => (hs.ne' he).elim⟩
  have hqP : ∀ x ∈ P, 0 ≤ q x := by
    have h := affine_nonneg_hull q (S := P.extremePoints ℝ) (fun x hx => (hqV x hx).1)
    rwa [poly_vertices_hull hP] at h
  refine ⟨hGF.trans hFP, hne, q, hqP, ?_⟩
  apply Set.Subset.antisymm
  · intro x hx
    have hxF := hGF hx
    have hfx : f x = 0 := by
      rw [hFe] at hxF
      exact hxF.2
    have hgx : g x = 0 := by
      rw [hGe] at hx
      exact hx.2
    exact ⟨hFP hxF, by rw [hq, hfx, hgx]; ring⟩
  · rw [poly_slice hP q 0 hqP]
    have hconv : Convex ℝ G := by
      rw [hGe]
      have hFc : Convex ℝ F := by
        rw [hFe]
        intro x hx y hy a b ha hb hab
        refine ⟨poly_convex hP hx.1 hy.1 ha hb hab, ?_⟩
        rw [affine_combination f x y a b hab, hx.2, hy.2]
        ring
      intro x hx y hy a b ha hb hab
      refine ⟨hFc hx.1 hy.1 ha hb hab, ?_⟩
      rw [affine_combination g x y a b hab, hx.2, hy.2]
      ring
    exact convexHull_min (fun x hx => (hqV x hx.1).2 hx.2) hconv

private lemma face_no_triangles {n : ℕ} {P F : Set (Pt n)}
    (hP : IsPolytope P) (hnt : HasNoTriangularTwoFace P) (hF : IsFace P F) :
    HasNoTriangularTwoFace F := by
  intro G hG
  exact hnt G ⟨face_trans hP hF hG.1, hG.2⟩

private lemma tangent_nonneg {n : ℕ} {P : Set (Pt n)} {x v : Pt n}
    (f : Height n) (hf : ∀ y ∈ P, 0 ≤ f y) (hx : f x = 0)
    (hv : v ∈ tangentCone P x) : 0 ≤ f.linear v := by
  obtain ⟨t, y, ht, hy, rfl⟩ := hv
  rw [map_smul, linear_sub_apply, hx, sub_zero, smul_eq_mul]
  exact mul_nonneg ht (hf y hy)

private lemma tangent_add {n : ℕ} {P : Set (Pt n)} (hc : Convex ℝ P)
    {x v w : Pt n} (hv : v ∈ tangentCone P x) (hw : w ∈ tangentCone P x) :
    v + w ∈ tangentCone P x := by
  obtain ⟨a, y, ha, hy, rfl⟩ := hv
  obtain ⟨b, z, hb, hz, rfl⟩ := hw
  by_cases h : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    exact ⟨0, y, le_rfl, hy, by simp [ha0, hb0]⟩
  have hp : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h)
  have he : a / (a + b) + b / (a + b) = 1 := by
    rw [← add_div, div_self h]
  refine ⟨a + b, (a / (a + b)) • y + (b / (a + b)) • z, hp.le,
    hc hy hz (div_nonneg ha hp.le) (div_nonneg hb hp.le) he, ?_⟩
  rw [smul_sub (a + b), smul_add, smul_smul, smul_smul,
    mul_div_cancel₀ _ h, mul_div_cancel₀ _ h]
  module

private lemma tangent_smul {n : ℕ} {P : Set (Pt n)} {x v : Pt n}
    {t : ℝ} (ht : 0 ≤ t) (hv : v ∈ tangentCone P x) :
    t • v ∈ tangentCone P x := by
  obtain ⟨a, y, ha, hy, rfl⟩ := hv
  exact ⟨t * a, y, mul_nonneg ht ha, hy, by rw [smul_smul]⟩

private lemma tangent_difference {n : ℕ} {P : Set (Pt n)} {x y : Pt n}
    (hy : y ∈ P) : y - x ∈ tangentCone P x :=
  ⟨1, y, zero_le_one, hy, by simp⟩

private lemma tangent_zero {n : ℕ} {P : Set (Pt n)} {x : Pt n} (hx : x ∈ P) :
    (0 : Pt n) ∈ tangentCone P x :=
  ⟨0, x, le_rfl, hx, by simp⟩

private lemma tangent_pointed {n : ℕ} {P : Set (Pt n)} {x v : Pt n}
    (hx : x ∈ P.extremePoints ℝ)
    (hv : v ∈ tangentCone P x) (hnv : -v ∈ tangentCone P x) :
    v = 0 := by
  obtain ⟨a, y, ha, hy, hev⟩ := hv
  obtain ⟨b, z, hb, hz, henv⟩ := hnv
  by_cases ha0 : a = 0
  · simpa [ha0] using hev
  by_cases hb0 : b = 0
  · have : -v = 0 := by simpa [hb0] using henv
    exact neg_eq_zero.mp this
  have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  have hp := add_pos hap hbp
  have hsum : a • (y - x) + b • (z - x) = 0 := by
    rw [← hev, ← henv, add_neg_cancel]
  have hseg : x ∈ openSegment ℝ y z := by
    refine ⟨a / (a + b), b / (a + b), div_pos hap hp, div_pos hbp hp,
      by rw [← add_div, div_self hp.ne'], ?_⟩
    have he : a • y + b • z = (a + b) • x := by
      calc
        a • y + b • z =
            (a • (y - x) + b • (z - x)) + (a + b) • x := by module
        _ = (a + b) • x := by rw [hsum, zero_add]
    calc
      (a / (a + b)) • y + (b / (a + b)) • z =
          (a + b)⁻¹ • (a • y + b • z) := by
            rw [smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
      _ = x := by rw [he, inv_smul_smul₀ hp.ne']
  have hyx : y = x := hx.2 hy hz hseg
  simpa [hyx] using hev

private lemma span_from_base {n : ℕ} {S : Set (Pt n)} {x : Pt n}
    (hx : x ∈ S) {W : Submodule ℝ (Pt n)}
    (h : ∀ y ∈ S, y - x ∈ W) : vectorSpan ℝ S ≤ W := by
  rw [vectorSpan_eq_span_vsub_set_right ℝ hx]
  apply Submodule.span_le.mpr
  rintro _ ⟨y, hy, rfl⟩
  exact h y hy

private lemma span_diff {n : ℕ} {S : Set (Pt n)} {x y : Pt n}
    (hx : x ∈ S) (hy : y ∈ S) : y - x ∈ vectorSpan ℝ S := by
  rw [vectorSpan_eq_span_vsub_set_right ℝ hx]
  exact Submodule.subset_span ⟨y, hy, rfl⟩

private lemma span_zero {n : ℕ} {S : Set (Pt n)} {x : Pt n}
    (hx : x ∈ S) (f : Height n) (h : ∀ y ∈ S, f y = f x) :
    vectorSpan ℝ S ≤ LinearMap.ker f.linear := by
  apply span_from_base hx
  intro y hy
  rw [LinearMap.mem_ker, linear_sub_apply, h y hy, sub_self]

private lemma span_hull {n : ℕ} (S : Set (Pt n)) :
    vectorSpan ℝ (convexHull ℝ S) = vectorSpan ℝ S := by
  rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]

private lemma vertex_support {n : ℕ} {P : Set (Pt n)} (hP : IsPolytope P)
    {x : Pt n} (hx : x ∈ P.extremePoints ℝ) :
    ∃ f : Height n, f x = 0 ∧ ∀ y ∈ P, y ≠ x → 0 < f y := by
  let S := P.extremePoints ℝ \ {x}
  have hS : S.Finite := (poly_vertices_finite hP).subset (fun _ h => h.1)
  have hsub : convexHull ℝ S ⊆ P :=
    convexHull_min (fun _ h => h.1.1) (poly_convex hP)
  have hout : x ∉ convexHull ℝ S := by
    intro hm
    have he : x ∈ (convexHull ℝ S).extremePoints ℝ := by
      refine ⟨hm, ?_⟩
      intro y hy z hz hs
      exact hx.2 (hsub hy) (hsub hz) hs
    exact (extremePoints_convexHull_subset he).2 rfl
  obtain ⟨g, c, hgc, hcg⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ S)
      (hS.isCompact_convexHull ℝ).isClosed hout
  let f : Height n := shifted g.toLinearMap.toAffineMap (g x)
  have hfx : f x = 0 := sub_self _
  have hpos : ∀ y ∈ P.extremePoints ℝ, y ≠ x → 0 < f y := by
    intro y hy hne
    exact sub_pos.mpr (hgc.trans (hcg y (subset_convexHull ℝ S ⟨hy, hne⟩)))
  have hnn : ∀ y ∈ P, 0 ≤ f y := by
    have hv : ∀ y ∈ P.extremePoints ℝ, 0 ≤ f y := by
      intro y hy
      by_cases he : y = x
      · rw [he, hfx]
      · exact (hpos y hy he).le
    have h := affine_nonneg_hull f hv
    rwa [poly_vertices_hull hP] at h
  refine ⟨f, hfx, ?_⟩
  intro y hy hne
  refine lt_of_le_of_ne (hnn y hy) ?_
  intro he
  have hm : y ∈ {z ∈ P | f z = 0} := ⟨hy, he.symm⟩
  rw [poly_slice hP f 0 hnn] at hm
  have hs : {z ∈ P.extremePoints ℝ | f z = 0} ⊆ ({x} : Set (Pt n)) := by
    intro z hz
    exact Set.mem_singleton_iff.mpr
      (by_contra fun h => (hpos z hz.1 h).ne' hz.2)
  have hm' := convexHull_mono (𝕜 := ℝ) hs hm
  rw [convexHull_singleton] at hm'
  exact hne hm'

private lemma separate_subspace {n : ℕ} (W : Submodule ℝ (Pt n))
    {d : Pt n} (hd : d ∉ W) :
    ∃ g : Pt n →ₗ[ℝ] ℝ, (∀ w ∈ W, g w = 0) ∧ g d < 0 := by
  obtain ⟨g, c, hgc, hcg⟩ :=
    geometric_hahn_banach_point_closed W.convex W.closed_of_finiteDimensional hd
  have hc : c < 0 := by simpa using hcg 0 W.zero_mem
  refine ⟨g.toLinearMap, ?_, hgc.trans hc⟩
  intro w hw
  change g w = 0
  by_contra hne
  have h := hcg ((c / g w) • w) (W.smul_mem _ hw)
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at h
  exact (lt_irrefl _) h

private lemma first_collision {ι : Type*} {S : Set ι} (hS : S.Finite)
    (f g : ι → ℝ) (hf : ∀ y ∈ S, 0 ≤ f y)
    (hzero : ∀ y ∈ S, f y = 0 → g y = 0)
    (hneg : ∃ y ∈ S, g y < 0) :
    ∃ t : ℝ, 0 < t ∧ (∀ y ∈ S, 0 ≤ f y + t * g y) ∧
      ∃ z ∈ S, 0 < f z ∧ f z + t * g z = 0 := by
  let T := {y ∈ S | g y < 0}
  have hT : T.Finite := hS.subset (fun _ h => h.1)
  obtain ⟨z, hz, hm⟩ := finite_minimum hT (fun y => f y / (-g y)) hneg
  have hfz : 0 < f z := lt_of_le_of_ne (hf z hz.1)
    (fun he => hz.2.ne (hzero z hz.1 he.symm))
  have hgz := neg_pos.mpr hz.2
  have ht := div_pos hfz hgz
  refine ⟨f z / (-g z), ht, ?_, z, hz.1, hfz, ?_⟩
  · intro y hy
    by_cases hgy : g y < 0
    · have h := (le_div_iff₀ (neg_pos.mpr hgy)).mp (hm y ⟨hy, hgy⟩)
      linarith
    · exact add_nonneg (hf y hy) (mul_nonneg ht.le (le_of_not_gt hgy))
  · have h := div_mul_cancel₀ (f z) hgz.ne'
    linarith

private lemma exposed_hull_face {n : ℕ} {S T : Set (Pt n)}
    (f : Height n) (hf : ∀ y ∈ S, 0 ≤ f y)
    (hT : T.Nonempty) (he : {y ∈ S | f y = 0} = T) :
    IsFace (convexHull ℝ S) (convexHull ℝ T) := by
  have hs : T ⊆ S := by rw [← he]; exact fun _ h => h.1
  obtain ⟨x, hx⟩ := hT
  refine ⟨convexHull_mono hs, ⟨x, subset_convexHull ℝ T hx⟩,
    f, affine_nonneg_hull f hf, ?_⟩
  rw [zero_slice_hull f hf, he]

private lemma ray_pair {n : ℕ} {P S : Set (Pt n)}
    (hP : IsPolytope P) (hS : S ⊆ P.extremePoints ℝ)
    {x y : Pt n} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    ∃ z ∈ S, z ≠ x ∧ ∃ g : Height n,
      (∀ w ∈ S, 0 ≤ g w) ∧ ∀ w ∈ S, g w = 0 ↔ w = x ∨ w = z := by
  obtain ⟨f, hfx, hf⟩ := vertex_support hP (hS hx)
  let r := fun w : Pt n => (f w)⁻¹ • (w - x)
  let T := r '' (S \ {x})
  have hfin : T.Finite :=
    ((poly_vertices_finite hP).subset (show S \ {x} ⊆ P.extremePoints ℝ
      from fun _ h => hS h.1)).image r
  have hpoly : IsPolytope (convexHull ℝ T) :=
    ⟨hfin.toFinset, by rw [hfin.coe_toFinset]⟩
  have hneT : (convexHull ℝ T).Nonempty :=
    ⟨r y, subset_convexHull ℝ T ⟨y, ⟨hy, Ne.symm hne⟩, rfl⟩⟩
  have hneV : ((convexHull ℝ T).extremePoints ℝ).Nonempty := by
    apply hull_nonempty_source
    rwa [poly_vertices_hull hpoly]
  obtain ⟨q, hq⟩ := hneV
  obtain ⟨z, hz, rfl⟩ := extremePoints_convexHull_subset hq
  have hzx : z ≠ x := hz.2
  obtain ⟨l, hlq, hl⟩ := vertex_support hpoly hq
  let g : Height n := shifted l (l x) - (l.linear (r z)) • f
  have hg : ∀ w : Pt n, g w = l.linear (w - x) - l.linear (r z) * f w := by
    intro w
    rw [linear_sub_apply]
    rfl
  have hratio : ∀ w ∈ S, w ≠ x → g w = f w * l (r w) := by
    intro w hw hwx
    have hp := hf w (hS hw).1 hwx
    have he : l.linear (r w) - l.linear (r z) = l (r w) := by
      rw [← map_sub, linear_sub_apply, hlq, sub_zero]
    rw [hg, ← he]
    have hw' : l.linear (r w) = (f w)⁻¹ * l.linear (w - x) := by
      simp only [r, map_smul, smul_eq_mul]
    rw [hw']
    field_simp
  have hinj : ∀ w ∈ S, w ≠ x → r w = r z → w = z := by
    intro w hw hwx he
    by_contra hwz
    have hp := hf w (hS hw).1 hwx
    have hpz := hf z (hS hz.1).1 hzx
    obtain ⟨a, haw, ha⟩ := vertex_support hP (hS hw)
    obtain ⟨b, hbz, hb⟩ := vertex_support hP (hS hz.1)
    have hax := ha x (hS hx).1 (Ne.symm hwx)
    have haz := ha z (hS hz.1).1 (Ne.symm hwz)
    have hbx := hb x (hS hx).1 (Ne.symm hzx)
    have hbw := hb w (hS hw).1 hwz
    have hae := congrArg a.linear he
    have hbe := congrArg b.linear he
    simp only [r, map_smul, smul_eq_mul, linear_sub_apply, haw, hbz] at hae hbe
    field_simp at hae hbe
    have hlt : f z < f w := by
      by_contra! h
      nlinarith [mul_pos hp haz, mul_le_mul_of_nonneg_right h hax.le]
    nlinarith [mul_pos hpz hbw, mul_lt_mul_of_pos_right hlt hbx]
  have hgx : g x = 0 := by simp [hg, hfx]
  have hgz : g z = 0 := by rw [hratio z hz.1 hzx, hlq, mul_zero]
  have hstrict : ∀ w ∈ S, w ≠ x → w ≠ z → 0 < g w := by
    intro w hw hwx hwz
    rw [hratio w hw hwx]
    exact mul_pos (hf w (hS hw).1 hwx)
      (hl (r w) (subset_convexHull ℝ T ⟨w, ⟨hw, hwx⟩, rfl⟩)
        (fun h => hwz (hinj w hw hwx h)))
  refine ⟨z, hz.1, hzx, g, ?_, ?_⟩
  · intro w hw
    by_cases hwx : w = x
    · rw [hwx, hgx]
    by_cases hwz : w = z
    · rw [hwz, hgz]
    exact (hstrict w hw hwx hwz).le
  · intro w hw
    constructor
    · intro he
      by_cases hwx : w = x
      · exact Or.inl hwx
      exact Or.inr (by_contra fun hwz => (hstrict w hw hwx hwz).ne' he)
    · rintro (rfl | rfl)
      · exact hgx
      · exact hgz

private lemma finrank_sandwich {n : ℕ} {W V D : Submodule ℝ (Pt n)}
    (hlt : W < V) (hle : V ≤ W ⊔ D) (hd : Module.finrank ℝ D = 1) :
    Module.finrank ℝ W + 1 = Module.finrank ℝ V := by
  apply le_antisymm
  · exact Nat.succ_le_of_lt (Submodule.finrank_lt_finrank_of_lt hlt)
  · calc
      Module.finrank ℝ V ≤ Module.finrank ℝ (W ⊔ D : Submodule ℝ (Pt n)) :=
        Submodule.finrank_mono hle
      _ ≤ Module.finrank ℝ (W ⊔ D : Submodule ℝ (Pt n)) +
          Module.finrank ℝ (W ⊓ D : Submodule ℝ (Pt n)) :=
        Nat.le_add_right _ _
      _ = Module.finrank ℝ W + Module.finrank ℝ D :=
        Submodule.finrank_sup_add_finrank_inf_eq W D
      _ = Module.finrank ℝ W + 1 := by rw [hd]

private lemma triangle_dim {n : ℕ} (H : Height n) {x y z : Pt n}
    (hx : H x ≠ 0) (hy : H y = 0) (hz : H z = 0) (hne : y ≠ z) :
    affineDim (convexHull ℝ ({x, y, z} : Set (Pt n))) = 2 := by
  let S : Set (Pt n) := {y, z}
  let W := vectorSpan ℝ S
  let V := vectorSpan ℝ (insert x S)
  have hdim : Module.finrank ℝ W = 1 := by
    change Module.finrank ℝ (vectorSpan ℝ ({y, z} : Set (Pt n))) = 1
    rw [vectorSpan_pair, vsub_eq_sub, finrank_span_singleton]
    simp [sub_eq_zero, hne, Ne.symm hne]
  have hyS : y ∈ S := by simp [S]
  have hW : W ≤ LinearMap.ker H.linear := by
    apply span_zero hyS
    intro w hw
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl <;> simp_all
  have hxy : x - y ∉ W := by
    intro h
    have he := LinearMap.mem_ker.mp (hW h)
    rw [linear_sub_apply, hy, sub_zero] at he
    exact hx he
  have hWV : W ≤ V := by
    apply span_from_base hyS
    intro w hw
    exact span_diff (Set.mem_insert_of_mem x hyS) (Set.mem_insert_of_mem x hw)
  have hlt : W < V := lt_of_le_not_ge hWV (fun h =>
    hxy (h (span_diff (Set.mem_insert_of_mem x hyS) (Set.mem_insert x S))))
  let D := Submodule.span ℝ ({x - y} : Set (Pt n))
  have hd : Module.finrank ℝ D = 1 := by
    apply finrank_span_singleton
    exact fun h => hxy (h.symm ▸ W.zero_mem)
  have hle : V ≤ W ⊔ D := by
    apply span_from_base (Set.mem_insert_of_mem x hyS)
    intro w hw
    rcases Set.mem_insert_iff.mp hw with rfl | hw
    · exact (show D ≤ W ⊔ D from le_sup_right) (Submodule.subset_span (by simp))
    · exact (show W ≤ W ⊔ D from le_sup_left) (span_diff hyS hw)
  have hdimV := finrank_sandwich hlt hle hd
  rw [hdim] at hdimV
  unfold affineDim
  rw [span_hull]
  change Module.finrank ℝ V = 2
  exact hdimV.symm

private lemma no_pyramid {n : ℕ} {P S : Set (Pt n)}
    (hP : IsPolytope P) (hnt : HasNoTriangularTwoFace P)
    (H : Height n) {x : Pt n} (hx : H x ≠ 0)
    (hS : S ⊆ P.extremePoints ℝ) (hzero : ∀ w ∈ S, H w = 0)
    (hface : IsFace P (convexHull ℝ (insert x S))) :
    ∀ y ∈ S, ∀ z ∈ S, y = z := by
  intro y hy z hz
  by_contra hne
  obtain ⟨w, hw, hwy, g, hg, he⟩ := ray_pair hP hS hy hz hne
  let q : Height n := g - (g x / H x) • H
  have hqx : q x = 0 := by
    change g x - g x / H x * H x = 0
    rw [div_mul_cancel₀ _ hx, sub_self]
  have hqS : ∀ u ∈ S, q u = g u := by
    intro u hu
    change g u - g x / H x * H u = g u
    rw [hzero u hu, mul_zero, sub_zero]
  have hq : ∀ u ∈ insert x S, 0 ≤ q u := by
    intro u hu
    rcases Set.mem_insert_iff.mp hu with rfl | hu
    · exact hqx.ge
    · rw [hqS u hu]
      exact hg u hu
  have hcut : {u ∈ insert x S | q u = 0} = ({x, y, w} : Set (Pt n)) := by
    ext u
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | hu, h⟩
      · exact Or.inl rfl
      · rw [hqS u hu] at h
        exact Or.inr ((he u hu).mp h)
    · rintro (hu | hu | hu) <;> subst u
      · exact ⟨Or.inl rfl, hqx⟩
      · exact ⟨Or.inr hy, (hqS y hy).trans ((he y hy).mpr (Or.inl rfl))⟩
      · exact ⟨Or.inr hw, (hqS w hw).trans ((he w hw).mpr (Or.inr rfl))⟩
  have ht := face_trans hP hface
    (exposed_hull_face q hq ⟨x, by simp⟩ hcut)
  have hcard := hnt _ ⟨ht, triangle_dim H hx (hzero y hy) (hzero w hw) (Ne.symm hwy)⟩
  have hsup := Set.ncard_le_ncard
    (extremePoints_convexHull_subset (𝕜 := ℝ) (A := ({x, y, w} : Set (Pt n))))
    (by simp)
  have hxy : x ≠ y := fun h => hx (h ▸ hzero y hy)
  have hxw : x ≠ w := fun h => hx (h ▸ hzero w hw)
  have hthree : ({x, y, w} : Set (Pt n)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hxy, hxw]) (by simp),
      Set.ncard_insert_of_notMem (by simp [Ne.symm hwy]) (by simp),
      Set.ncard_singleton]
  omega

private lemma bridge_face {n : ℕ} {P : Set (Pt n)} (hP : IsPolytope P)
    (H : Height n) (hmin : ∀ y ∈ P, 0 ≤ H y)
    {b : ℝ} (hb : 0 < b)
    (hgap : ∀ y ∈ P.extremePoints ℝ, 0 < H y → b ≤ H y)
    (f : Height n) (hf : ∀ y ∈ P.extremePoints ℝ, 0 ≤ f y)
    (hzero : ∀ y ∈ P.extremePoints ℝ, f y = 0 → H y = b)
    {u : Pt n} (hu : u ∈ P.extremePoints ℝ) (hu0 : H u = 0)
    (hmu : ∀ y ∈ P.extremePoints ℝ, H y = 0 → f u ≤ f y) :
    IsFace P (convexHull ℝ
      ({y ∈ P.extremePoints ℝ | f y = 0} ∪
        {y ∈ P.extremePoints ℝ | H y = 0 ∧ f y = f u})) := by
  let q : Height n := f + (f u / b) • H - AffineMap.const ℝ (Pt n) (f u)
  have he : ∀ y, q y = f y + f u / b * H y - f u := fun _ => rfl
  have hq : ∀ y ∈ P.extremePoints ℝ, 0 ≤ q y ∧
      (q y = 0 ↔ f y = 0 ∨ H y = 0 ∧ f y = f u) := by
    intro y hy
    rw [he]
    rcases (hmin y hy.1).eq_or_lt with h | h
    · have hle := hmu y hy h.symm
      have hn : f y ≠ 0 := fun he' => hb.ne (h.trans (hzero y hy he'))
      rw [← h, mul_zero, add_zero]
      simp [hn, sub_nonneg.mpr hle, sub_eq_zero]
    · have hle := mul_le_mul_of_nonneg_left (hgap y hy h)
        (div_nonneg (hf u hu) hb.le)
      rw [div_mul_cancel₀ _ hb.ne'] at hle
      refine ⟨by linarith [hf y hy], ?_⟩
      constructor
      · intro hq0
        exact Or.inl (by linarith [hf y hy])
      · rintro (hfy | ⟨hy0, _⟩)
        · rw [hzero y hy hfy, div_mul_cancel₀ _ hb.ne', hfy]
          ring
        · exact (h.ne' hy0).elim
  have hcut : {y ∈ P.extremePoints ℝ | q y = 0} =
      {y ∈ P.extremePoints ℝ | f y = 0} ∪
        {y ∈ P.extremePoints ℝ | H y = 0 ∧ f y = f u} := by
    ext y
    by_cases hy : y ∈ P.extremePoints ℝ
    · simp only [Set.mem_setOf_eq, Set.mem_union, hy, true_and, (hq y hy).2]
    · simp [hy]
  have h := exposed_hull_face q (S := P.extremePoints ℝ)
    (fun y hy => (hq y hy).1) ⟨u, Or.inr ⟨hu, hu0, rfl⟩⟩ hcut
  rwa [poly_vertices_hull hP] at h

private lemma support_min_unique {n : ℕ} {P : Set (Pt n)}
    (hP : IsPolytope P) (hnt : HasNoTriangularTwoFace P)
    (H : Height n) (hmin : ∀ y ∈ P, 0 ≤ H y)
    {b : ℝ} (hb : 0 < b)
    (hgap : ∀ y ∈ P.extremePoints ℝ, 0 < H y → b ≤ H y)
    {x : Pt n} (hx : x ∈ P.extremePoints ℝ) (hHx : H x = b)
    (f : Height n) (hfx : f x = 0)
    (hf : ∀ y ∈ P.extremePoints ℝ, y ≠ x → 0 < f y)
    {u : Pt n} (hu : u ∈ P.extremePoints ℝ) (hu0 : H u = 0)
    (hmu : ∀ y ∈ P.extremePoints ℝ, H y = 0 → f u ≤ f y) :
    IsFace P (segment ℝ x u) ∧
    ∀ y ∈ P.extremePoints ℝ, H y = 0 → f y = f u → y = u := by
  let T := {y ∈ P.extremePoints ℝ | H y = 0 ∧ f y = f u}
  have hnn : ∀ y ∈ P.extremePoints ℝ, 0 ≤ f y := by
    intro y hy
    by_cases h : y = x
    · rw [h, hfx]
    · exact (hf y hy h).le
  have he : ∀ y ∈ P.extremePoints ℝ, f y = 0 → y = x :=
    fun y hy h => by_contra fun hn => (hf y hy hn).ne' h
  have hface := bridge_face hP H hmin hb hgap f hnn
    (fun y hy h => (congrArg H (he y hy h)).trans hHx) hu hu0 hmu
  have hs : {y ∈ P.extremePoints ℝ | f y = 0} = {x} := by
    ext y
    exact ⟨fun h => he y h.1 h.2, by
      intro h
      rw [Set.mem_singleton_iff] at h
      subst y
      exact ⟨hx, hfx⟩⟩
  rw [hs, Set.singleton_union] at hface
  have htu : u ∈ T := ⟨hu, hu0, rfl⟩
  have huq := no_pyramid hP hnt H (x := x) (S := T)
    (by rw [hHx]; exact hb.ne') (fun _ h => h.1) (fun _ h => h.2.1) hface
  have ht : T = {u} := by
    ext y
    exact ⟨fun h => huq y h u htu, by
      intro h
      rw [Set.mem_singleton_iff] at h
      exact h.symm ▸ htu⟩
  change IsFace P (convexHull ℝ (insert x T)) at hface
  rw [ht, convexHull_pair] at hface
  exact ⟨hface, fun y hy hy0 he' => huq y ⟨hy, hy0, he'⟩ u htu⟩

private lemma tangent_separate {n : ℕ} {P : Set (Pt n)}
    (hP : IsPolytope P) {x d : Pt n} (hx : x ∈ P.extremePoints ℝ)
    (hd : d ∉ tangentCone P x) :
    ∃ g : Height n, g x = 0 ∧
      (∀ y ∈ P.extremePoints ℝ, y ≠ x → 0 < g y) ∧ g.linear d < 0 := by
  obtain ⟨f, hfx, hf⟩ := vertex_support hP hx
  let S := insert (-d) ((fun y => y - x) '' (P.extremePoints ℝ \ {x}))
  have hS : S.Finite :=
    (((poly_vertices_finite hP).diff).image (fun y => y - x)).insert _
  let D := {w : Pt n | ∃ a : ℝ, 0 ≤ a ∧ w + a • d ∈ tangentCone P x ∧
    0 < f.linear w + a * (1 + f.linear d)}
  have hc : Convex ℝ D := by
    rintro v ⟨a, ha, hva, hpa⟩ w ⟨b, hb, hwb, hpb⟩ s t hs ht hst
    refine ⟨s * a + t * b, add_nonneg (mul_nonneg hs ha) (mul_nonneg ht hb), ?_, ?_⟩
    · have he : s • v + t • w + (s * a + t * b) • d =
          s • (v + a • d) + t • (w + b • d) := by module
      rw [he]
      exact tangent_add (poly_convex hP) (tangent_smul hs hva) (tangent_smul ht hwb)
    · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hp : 0 < s * (f.linear v + a * (1 + f.linear d)) +
          t * (f.linear w + b * (1 + f.linear d)) := by
        rcases hs.eq_or_lt with h | h
        · rw [← h, zero_mul, zero_add, show t = 1 by linarith, one_mul]
          exact hpb
        · exact add_pos_of_pos_of_nonneg (mul_pos h hpa) (mul_nonneg ht hpb.le)
      linarith
  have hs : S ⊆ D := by
    intro w hw
    rcases Set.mem_insert_iff.mp hw with rfl | hw
    · refine ⟨1, zero_le_one, ?_, ?_⟩
      · simpa using (tangent_zero (x := x) hx.1)
      · rw [map_neg]
        linarith
    · obtain ⟨y, hy, rfl⟩ := hw
      refine ⟨0, le_rfl, by simpa using (tangent_difference (x := x) hy.1.1), ?_⟩
      rw [linear_sub_apply, hfx, sub_zero, zero_mul, add_zero]
      exact hf y hy.1.1 hy.2
  have hout : (0 : Pt n) ∉ convexHull ℝ S := by
    intro hm
    obtain ⟨a, ha, hcone, hpos⟩ := convexHull_min hs hc hm
    have hne : a ≠ 0 := by
      intro he
      simp [he] at hpos
    rw [zero_add] at hcone
    have h := tangent_smul (inv_nonneg.mpr ha) hcone
    rw [inv_smul_smul₀ hne] at h
    exact hd h
  obtain ⟨l, c, hl, hcl⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ S) (hS.isCompact_convexHull ℝ).isClosed hout
  rw [map_zero] at hl
  let g := shifted l.toLinearMap.toAffineMap (l x)
  have he : ∀ y, g y = l (y - x) := by
    intro y
    rw [map_sub]
    rfl
  refine ⟨g, by simp [he], ?_, ?_⟩
  · intro y hy hne
    rw [he]
    exact hl.trans (hcl _ (subset_convexHull ℝ S
      (Set.mem_insert_of_mem _ ⟨y, ⟨hy, hne⟩, rfl⟩)))
  · have h := hl.trans (hcl _ (subset_convexHull ℝ S (Set.mem_insert _ _)))
    change 0 < l (-d) at h
    rw [map_neg, neg_pos] at h
    have hlin := linear_sub_apply g (d + x) x
    rw [add_sub_cancel_right, he, he, add_sub_cancel_right, sub_self,
      map_zero, sub_zero] at hlin
    rwa [hlin]

private lemma descending_edge_geometry {n : ℕ}
    {P : Set (Pt n)} (hP : IsPolytope P) (hnt : HasNoTriangularTwoFace P)
    (H : Height n)
    (hmin0 : (∀ y ∈ P, 0 ≤ H y) ∧ (∃ y ∈ P, H y = 0))
    {b : ℝ} (hb_pos : 0 < b)
    (hb_min : ∀ v ∈ P.extremePoints ℝ, 0 < H v → b ≤ H v)
    {x : Pt n} (hxV : x ∈ P.extremePoints ℝ) (hHx : H x = b) :
    ∃ u : Pt n, (u ∈ P ∧ H u = 0) ∧ u ∈ P.extremePoints ℝ ∧
      IsFace P (segment ℝ x u) ∧
      ∀ y ∈ {y ∈ P | H y = 0}, y - u ∈ tangentCone P x := by
  let A := {y ∈ P.extremePoints ℝ | H y = 0}
  have hA : A.Finite := (poly_vertices_finite hP).subset (fun _ h => h.1)
  have hne : A.Nonempty := min_vertex hP H 0 hmin0
  obtain ⟨f, hfx, hf⟩ := vertex_support hP hxV
  obtain ⟨u, hu, hm⟩ := finite_minimum hA f hne
  obtain ⟨hedge, huniq⟩ := support_min_unique hP hnt H hmin0.1 hb_pos hb_min
    hxV hHx f hfx (fun y hy => hf y hy.1) hu.1 hu.2
    (fun y hy he => hm y ⟨hy, he⟩)
  refine ⟨u, ⟨hu.1.1, hu.2⟩, hu.1, hedge, ?_⟩
  have hvertices : ∀ y ∈ A, y - u ∈ tangentCone P x := by
    intro y hy
    by_contra hout
    obtain ⟨g, hgx, hg, hgd⟩ := tangent_separate hP hxV hout
    rw [linear_sub_apply] at hgd
    obtain ⟨t, ht, hnonneg, z, hz, hzf, hzt⟩ :=
      first_collision hA (fun v => f v - f u) (fun v => g v - g u)
        (fun v hv => sub_nonneg.mpr (hm v hv))
        (fun v hv he => by
          have h := huniq v hv.1 hv.2 (sub_eq_zero.mp he)
          rw [h, sub_self])
        ⟨y, hy, hgd⟩
    let q : Height n := f + t • g
    have hq : ∀ v, q v = f v + t * g v := fun _ => rfl
    have hqx : q x = 0 := by rw [hq, hfx, hgx]; ring
    have hqp : ∀ v ∈ P.extremePoints ℝ, v ≠ x → 0 < q v := by
      intro v hv hne'
      rw [hq]
      exact add_pos (hf v hv.1 hne') (mul_pos ht (hg v hv hne'))
    have hmq : ∀ v ∈ P.extremePoints ℝ, H v = 0 → q u ≤ q v := by
      intro v hv he
      rw [hq, hq]
      linarith [hnonneg v ⟨hv, he⟩]
    have huq := (support_min_unique hP hnt H hmin0.1 hb_pos hb_min hxV hHx
      q hqx hqp hu.1 hu.2 hmq).2
    have he := huq z hz.1 hz.2 (by rw [hq, hq]; linarith)
    rw [he, sub_self] at hzf
    exact (lt_irrefl _) hzf
  have hc : Convex ℝ {y | y - u ∈ tangentCone P x} := by
    intro v hv w hw a b ha hb hab
    change a • v + b • w - u ∈ tangentCone P x
    have he : a • v + b • w - u = a • (v - u) + b • (w - u) := by
      rw [show b = 1 - a by linarith]
      module
    rw [he]
    exact tangent_add (poly_convex hP) (tangent_smul ha hv) (tangent_smul hb hw)
  intro y hy
  rw [poly_slice hP H 0 hmin0.1] at hy
  exact convexHull_min (show A ⊆ {y | y - u ∈ tangentCone P x}
    from fun v hv => hvertices v hv) hc hy

/-- **Lemma 2.3(a):** Every vertex `x` at the least strictly positive height `b > 0` has a
unique descending edge `[x, u]` (with `u ∈ A = {H = 0}`), and `A - u ⊆ T_x`. -/
theorem lemma_2_3_a {n : ℕ} (hn : 1 ≤ n)
    {P : Set (Fin n → ℝ)} (hP : IsFullDimPolytope P) (hnt : HasNoTriangularTwoFace P)
    (H : (Fin n → ℝ) →ᵃ[ℝ] ℝ)
    (hmin0 : (∀ y ∈ P, 0 ≤ H y) ∧ (∃ y ∈ P, H y = 0))
    (hnonconst : ∃ y ∈ P, 0 < H y)
    {b : ℝ} (hb_pos : 0 < b)
    (hb_min : ∀ v ∈ P.extremePoints ℝ, 0 < H v → b ≤ H v)
    {x : Fin n → ℝ} (hxV : x ∈ P.extremePoints ℝ) (hHx : H x = b) :
    let A := {y ∈ P | H y = 0}
    ∃! u : Fin n → ℝ, u ∈ A ∧ u ∈ P.extremePoints ℝ ∧
      IsFace P (segment ℝ x u) ∧
      ∀ y ∈ A, y - u ∈ tangentCone P x := by
  dsimp only
  obtain ⟨u, hu, huV, hedge, hcone⟩ :=
    descending_edge_geometry hP.1 hnt H hmin0 hb_pos hb_min hxV hHx
  refine ⟨u, ⟨hu, huV, hedge, hcone⟩, ?_⟩
  intro v hv
  have hvu := hcone v hv.1
  have huv := hv.2.2.2 u hu
  have hneg : -(v - u) ∈ tangentCone P x := by
    rw [neg_sub]
    exact huv
  exact sub_eq_zero.mp (tangent_pointed hxV hvu hneg)

private lemma facet_through_avoiding {n : ℕ} {P : Set (Pt n)}
    (hP : IsPolytope P) {x u : Pt n} (hx : x ∈ P.extremePoints ℝ)
    (hu : u ∈ P) (hne : x ≠ u) :
    ∃ F : Set (Pt n), IsFacet P F ∧ x ∈ F ∧ u ∉ F := by
  obtain ⟨f, hfx, hf⟩ := vertex_support hP hx
  have hsingle : IsFace P {x} := by
    refine ⟨Set.singleton_subset_iff.mpr hx.1, Set.singleton_nonempty _, f, ?_, ?_⟩
    · intro y hy
      by_cases h : y = x
      · rw [h, hfx]
      · exact (hf y hy h).le
    · ext y
      constructor
      · intro h
        rw [Set.mem_singleton_iff] at h
        subst y
        exact ⟨hx.1, hfx⟩
      · intro h
        exact Set.mem_singleton_iff.mpr
          (by_contra fun hn => (hf y h.1 hn).ne' h.2)
  let D := {k : ℕ | ∃ F : Set (Pt n), IsFace P F ∧ x ∈ F ∧ u ∉ F ∧ affineDim F = k}
  have hfin : D.Finite := by
    apply (Set.finite_Iic (affineDim P)).subset
    rintro k ⟨F, hF, hxF, _, rfl⟩
    change affineDim F ≤ affineDim P
    apply Submodule.finrank_mono
    apply span_from_base hxF
    exact fun y hy => span_diff hx.1 (hF.1 hy)
  have hD : D.Nonempty :=
    ⟨_, {x}, hsingle, by simp, by simpa using Ne.symm hne, rfl⟩
  obtain ⟨k, hk, hmax⟩ := finite_maximum hfin (fun k => (k : ℝ)) hD
  obtain ⟨F, hF, hxF, huF, rfl⟩ := hk
  obtain ⟨q, hq, hFe⟩ := hF.2.2
  have hqx : q x = 0 := by rw [hFe] at hxF; exact hxF.2
  have hqu : q u ≠ 0 := fun h => huF (by rw [hFe]; exact ⟨hu, h⟩)
  let W := vectorSpan ℝ F
  let V := vectorSpan ℝ P
  let L := Submodule.span ℝ ({u - x} : Set (Pt n))
  have hW : W ≤ LinearMap.ker q.linear := by
    apply span_zero hxF
    intro y hy
    rw [hFe] at hy
    exact hy.2.trans hqx.symm
  have hWV : W ≤ V :=
    span_from_base hxF (fun y hy => span_diff hx.1 (hF.1 hy))
  have hout : u - x ∉ W := by
    intro h
    have he := LinearMap.mem_ker.mp (hW h)
    rw [linear_sub_apply, hqx, sub_zero] at he
    exact hqu he
  have hlt : W < V := lt_of_le_not_ge hWV
    (fun h => hout (h (span_diff hx.1 hu)))
  have hle : V ≤ W ⊔ L := by
    apply span_from_base hx.1
    intro y hy
    by_contra hyout
    obtain ⟨g, hg, hgy⟩ := separate_subspace (W ⊔ L) hyout
    let l := shifted g.toAffineMap (g x)
    have hl : ∀ z, l z = g (z - x) := by
      intro z
      rw [map_sub]
      rfl
    have hlu : l u = 0 := by
      rw [hl]
      exact hg _ ((show L ≤ W ⊔ L from le_sup_right)
        (Submodule.subset_span (by simp)))
    have hlF : ∀ z ∈ F, l z = 0 := by
      intro z hz
      rw [hl]
      exact hg _ ((show W ≤ W ⊔ L from le_sup_left) (span_diff hxF hz))
    have hneg : ∃ z ∈ P.extremePoints ℝ, l z < 0 := by
      by_contra! hn
      have h := affine_nonneg_hull l hn
      rw [poly_vertices_hull hP] at h
      have h' := h y hy
      rw [hl] at h'
      exact hgy.not_ge h'
    obtain ⟨t, ht, hnn, z, hz, hpz, hez⟩ :=
      first_collision (poly_vertices_finite hP) q l (fun v hv => hq v hv.1)
        (fun v hv he => hlF v (by rw [hFe]; exact ⟨hv.1, he⟩)) hneg
    let r : Height n := q + t • l
    let G := {v ∈ P | r v = 0}
    have hr : ∀ v, r v = q v + t * l v := fun _ => rfl
    have hFG : F ⊆ G := by
      intro v hv
      have hvq : q v = 0 := by rw [hFe] at hv; exact hv.2
      exact ⟨hF.1 hv, by rw [hr, hvq, hlF v hv]; ring⟩
    have hG : IsFace P G := by
      refine ⟨fun _ h => h.1, ⟨x, hFG hxF⟩, r, ?_, rfl⟩
      have h := affine_nonneg_hull r (S := P.extremePoints ℝ) hnn
      rwa [poly_vertices_hull hP] at h
    have huG : u ∉ G := by
      intro h
      have he := h.2
      rw [hr, hlu, mul_zero, add_zero] at he
      exact hqu he
    have hWG : W < vectorSpan ℝ G := by
      refine lt_of_le_not_ge
        (span_from_base hxF (fun v hv => span_diff (hFG hxF) (hFG hv))) ?_
      intro h
      have hm := h (span_diff (hFG hxF) (show z ∈ G from ⟨hz.1, hez⟩))
      have he := LinearMap.mem_ker.mp (hW hm)
      rw [linear_sub_apply, hqx, sub_zero] at he
      exact hpz.ne' he
    have hm := hmax (affineDim G) ⟨G, hG, hFG hxF, huG, rfl⟩
    have hm' : affineDim G ≤ affineDim F := by exact_mod_cast hm
    exact (Submodule.finrank_lt_finrank_of_lt hWG).not_ge hm'
  have h₄ : Module.finrank ℝ L = 1 :=
    finrank_span_singleton (sub_ne_zero.mpr (Ne.symm hne))
  refine ⟨F, ⟨hF, fun he => huF (he.symm ▸ hu), ?_⟩, hxF, huF⟩
  exact finrank_sandwich hlt hle h₄

private lemma first_minimum_span {n : ℕ} {P F : Set (Pt n)}
    (hP : IsPolytope P) (hnt : HasNoTriangularTwoFace P)
    (H : Height n)
    (hmin0 : (∀ y ∈ P, 0 ≤ H y) ∧ (∃ y ∈ P, H y = 0))
    {b : ℝ} (hb : 0 < b)
    (hgap : ∀ v ∈ P.extremePoints ℝ, 0 < H v → b ≤ H v)
    (hF : IsFace P F)
    (hminF : (∀ y ∈ F, b ≤ H y) ∧ ∃ y ∈ F, H y = b) :
    vectorSpan ℝ {y ∈ F | H y = b} ≤ vectorSpan ℝ {y ∈ P | H y = 0} := by
  let A := {y ∈ P | H y = 0}
  let Q := {y ∈ F | H y = b}
  let W := vectorSpan ℝ A
  have hQF : IsFace F Q := by
    obtain ⟨x, hx, he⟩ := hminF.2
    refine ⟨fun _ h => h.1, ⟨x, hx, he⟩, shifted H b,
      fun y hy => sub_nonneg.mpr (hminF.1 y hy), ?_⟩
    simp only [Q, shifted_apply, sub_eq_zero]
  have hQ := face_trans hP hF hQF
  have hpoly := face_poly hP hQ
  obtain ⟨q, hq, hqe⟩ := hQ.2.2
  let B := {v ∈ P.extremePoints ℝ | H v = 0}
  have hB : B.Finite := (poly_vertices_finite hP).subset (fun _ h => h.1)
  have hneB : B.Nonempty := min_vertex hP H 0 hmin0
  obtain ⟨u, hu, hmu⟩ := finite_minimum hB q hneB
  obtain ⟨f, hfu, hf⟩ := vertex_support hP hu.1
  let S := Q.extremePoints ℝ
  have hS : S.Finite := poly_vertices_finite hpoly
  have hneS : S.Nonempty := by
    apply hull_nonempty_source
    rw [poly_vertices_hull hpoly]
    exact hQ.2.1
  have hSP : S ⊆ P.extremePoints ℝ := face_vertices_subset hP hQ
  obtain ⟨x, hx, hmx⟩ := finite_minimum hS f hneS
  have hunique : ∀ l : Height n, (∀ v ∈ S, 0 ≤ l v) →
      (∀ v ∈ B, v ≠ u → l u < l v) →
      ∀ y ∈ S, l y = 0 → ∀ z ∈ S, l z = 0 → y = z := by
    intro l hl hlB
    let R := P.extremePoints ℝ \ Q
    have hR : R.Finite := (poly_vertices_finite hP).subset (fun _ h => h.1)
    have hpos : ∀ v ∈ R, 0 < q v := by
      intro v hv
      refine lt_of_le_of_ne (hq v hv.1.1) ?_
      intro he
      apply hv.2
      rw [hqe]
      exact ⟨hv.1.1, he.symm⟩
    obtain ⟨t, ht, hstrict⟩ := finite_positive_perturbation hR q l hpos
    let r : Height n := q + t • l
    have hr : ∀ v, r v = q v + t * l v := fun _ => rfl
    have hQv : ∀ v ∈ P.extremePoints ℝ, v ∈ Q → v ∈ S := by
      intro v hv hvQ
      refine ⟨hvQ, ?_⟩
      intro a ha c hc hseg
      exact hv.2 (hQ.1 ha) (hQ.1 hc) hseg
    have hrnn : ∀ v ∈ P.extremePoints ℝ, 0 ≤ r v := by
      intro v hv
      rw [hr]
      by_cases hvQ : v ∈ Q
      · exact add_nonneg (hq v hv.1) (mul_nonneg ht.le (hl v (hQv v hv hvQ)))
      · exact (hstrict v ⟨hv, hvQ⟩).le
    have hrzero : ∀ v ∈ P.extremePoints ℝ, r v = 0 → H v = b := by
      intro v hv he
      have hvQ : v ∈ Q := by
        by_contra hn
        exact (hstrict v ⟨hv, hn⟩).ne' he
      exact hvQ.2
    have hrB : ∀ v ∈ B, v ≠ u → r u < r v := by
      intro v hv hn
      rw [hr, hr]
      exact add_lt_add_of_le_of_lt (hmu v hv) (mul_lt_mul_of_pos_left (hlB v hv hn) ht)
    have hm : ∀ v ∈ P.extremePoints ℝ, H v = 0 → r u ≤ r v := by
      intro v hv he
      by_cases hn : v = u
      · rw [hn]
      · exact (hrB v ⟨hv, he⟩ hn).le
    have hface := bridge_face hP H hmin0.1 hb hgap r hrnn hrzero hu.1 hu.2 hm
    have hsingle : {v ∈ P.extremePoints ℝ | H v = 0 ∧ r v = r u} = {u} := by
      ext v
      constructor
      · intro hv
        exact Set.mem_singleton_iff.mpr (by_contra fun hn =>
          (hrB v ⟨hv.1, hv.2.1⟩ hn).ne' hv.2.2)
      · intro hv
        rw [Set.mem_singleton_iff] at hv
        subst v
        exact ⟨hu.1, hu.2, rfl⟩
    rw [hsingle, Set.union_comm, Set.singleton_union] at hface
    have hpyr := no_pyramid hP hnt (shifted H b) (x := u)
      (S := {v ∈ P.extremePoints ℝ | r v = 0})
      (by simp [hu.2, hb.ne']) (fun _ h => h.1)
      (fun v hv => sub_eq_zero.mpr (hrzero v hv.1 hv.2)) hface
    have hmem : ∀ v ∈ S, l v = 0 → r v = 0 := by
      intro v hv he
      have hvQ := hv.1
      rw [hqe] at hvQ
      rw [hr, hvQ.2, he, mul_zero, add_zero]
    exact fun y hy hey z hz hez =>
      hpyr y ⟨hSP hy, hmem y hy hey⟩ z ⟨hSP hz, hmem z hz hez⟩
  let f₀ := shifted f (f x)
  have h₀ : ∀ v ∈ S, 0 ≤ f₀ v := fun v hv => sub_nonneg.mpr (hmx v hv)
  have h₀B : ∀ v ∈ B, v ≠ u → f₀ u < f₀ v := by
    intro v hv hn
    exact sub_lt_sub_right (hfu.symm ▸ hf v hv.1.1 hn) _
  have h₀x : f₀ x = 0 := sub_self _
  have hspan : vectorSpan ℝ S ≤ W := by
    apply span_from_base hx
    intro y hy
    by_contra hout
    obtain ⟨g, hg, hgy⟩ := separate_subspace W hout
    let l := shifted g.toAffineMap (g x)
    have hl : ∀ v, l v = g (v - x) := by
      intro v
      rw [map_sub]
      rfl
    have hlx : l x = 0 := by simp [hl]
    obtain ⟨t, ht, hnn, z, hz, hpz, hez⟩ :=
      first_collision hS f₀ l h₀
        (fun v hv he => by rw [hunique f₀ h₀ h₀B v hv he x hx h₀x, hlx])
        ⟨y, hy, by rw [hl]; exact hgy⟩
    let p : Height n := f₀ + t • l
    have hp : ∀ v, p v = f₀ v + t * l v := fun _ => rfl
    have hpB : ∀ v ∈ B, v ≠ u → p u < p v := by
      intro v hv hn
      have hdiff := hg (v - u) (span_diff (S := A) ⟨hu.1.1, hu.2⟩ ⟨hv.1.1, hv.2⟩)
      have he : l v = l u := by
        rw [hl, hl, map_sub, map_sub]
        rw [map_sub] at hdiff
        linarith
      rw [hp, hp, he]
      exact add_lt_add_left (h₀B v hv hn) _
    have he := hunique p hnn hpB z hz hez x hx (by rw [hp, h₀x, hlx]; ring)
    rw [he, h₀x] at hpz
    exact (lt_irrefl _) hpz
  change vectorSpan ℝ Q ≤ W
  rw [← poly_vertices_hull hpoly, span_hull]
  exact hspan

private lemma positive_vertex {n : ℕ} {P : Set (Pt n)} (hP : IsPolytope P)
    (H : Height n) (hpos : ∃ y ∈ P, 0 < H y) :
    ∃ v ∈ P.extremePoints ℝ, 0 < H v := by
  by_contra h
  have hv : ∀ v ∈ P.extremePoints ℝ, 0 ≤ reversed H 0 v := by
    intro v hv
    simp only [reversed_apply, zero_sub, neg_nonneg]
    exact le_of_not_gt (fun hp => h ⟨v, hv, hp⟩)
  have hp := affine_nonneg_hull (reversed H 0) hv
  rw [poly_vertices_hull hP] at hp
  obtain ⟨y, hy, hpos⟩ := hpos
  have hs := hp y hy
  simp only [reversed_apply] at hs
  linarith

private lemma least_positive_vertex {n : ℕ} {P : Set (Pt n)}
    (hP : IsPolytope P) (H : Height n) (hpos : ∃ y ∈ P, 0 < H y) :
    ∃ x ∈ P.extremePoints ℝ, 0 < H x ∧
      ∀ v ∈ P.extremePoints ℝ, 0 < H v → H x ≤ H v := by
  let S := {v ∈ P.extremePoints ℝ | 0 < H v}
  have hs : S.Finite := (poly_vertices_finite hP).subset (fun _ h => h.1)
  have hne : S.Nonempty := positive_vertex hP H hpos
  obtain ⟨x, hx, hmin⟩ := finite_minimum hs (fun v => H v) hne
  exact ⟨x, hx.1, hx.2, fun v hv hp => hmin v ⟨hv, hp⟩⟩

private lemma descent_step_zero {n : ℕ} {P : Set (Pt n)}
    (hP : IsPolytope P) (hnt : HasNoTriangularTwoFace P)
    (H : Height n)
    (hmin0 : (∀ y ∈ P, 0 ≤ H y) ∧ (∃ y ∈ P, H y = 0))
    (hpos : ∃ y ∈ P, 0 < H y) :
    ∃ (F : Set (Pt n)) (b : ℝ), IsFacet P F ∧ 0 < b ∧
      ((∀ y ∈ F, b ≤ H y) ∧ ∃ y ∈ F, H y = b) ∧
      vectorSpan ℝ {y ∈ F | H y = b} ≤ vectorSpan ℝ {y ∈ P | H y = 0} := by
  obtain ⟨x, hx, hbx, hgap⟩ := least_positive_vertex hP H hpos
  obtain ⟨u, hu, huV, hedge, hcone⟩ :=
    descending_edge_geometry hP hnt H hmin0 hbx hgap hx rfl
  have hxu : x ≠ u := by
    intro he
    have h := hu.2
    rw [← he] at h
    linarith
  obtain ⟨F, hF, hxF, huF⟩ := facet_through_avoiding hP hx hu.1 hxu
  have hdis : ∀ y ∈ F, 0 < H y := by
    intro y hy
    have hyP := hF.1.1 hy
    refine lt_of_le_of_ne (hmin0.1 y hyP) ?_
    intro he
    obtain ⟨g, hg, hFe⟩ := hF.1.2.2
    have hgx : g x = 0 := by
      rw [hFe] at hxF
      exact hxF.2
    have hgy : g y = 0 := by
      rw [hFe] at hy
      exact hy.2
    have hgu : 0 < g u := by
      refine lt_of_le_of_ne (hg u hu.1) ?_
      intro h
      apply huF
      rw [hFe]
      exact ⟨hu.1, h.symm⟩
    have hlin := tangent_nonneg g hg hgx (hcone y ⟨hyP, he.symm⟩)
    rw [linear_sub_apply] at hlin
    linarith
  have hFp := face_poly hP hF.1
  have hlow : ∀ y ∈ F, H x ≤ H y := by
    have hv : ∀ y ∈ F.extremePoints ℝ, 0 ≤ shifted H (H x) y := by
      intro y hy
      exact sub_nonneg.mpr (hgap y (face_vertices_subset hP hF.1 hy)
        (hdis y hy.1))
    have h := affine_nonneg_hull (shifted H (H x)) hv
    rw [poly_vertices_hull hFp] at h
    intro y hy
    exact sub_nonneg.mp (h y hy)
  have hm : (∀ y ∈ F, H x ≤ H y) ∧ ∃ y ∈ F, H y = H x :=
    ⟨hlow, x, hxF, rfl⟩
  exact ⟨F, H x, hF, hbx, hm,
    first_minimum_span hP hnt H hmin0 hbx hgap hF.1 hm⟩

private lemma descent_step {n : ℕ} {P : Set (Pt n)}
    (hP : IsPolytope P) (hnt : HasNoTriangularTwoFace P)
    (H : Height n) (a : ℝ)
    (hmin : (∀ y ∈ P, a ≤ H y) ∧ (∃ y ∈ P, H y = a))
    (hpos : ∃ y ∈ P, a < H y) :
    ∃ (F : Set (Pt n)) (b : ℝ), IsFacet P F ∧ a < b ∧
      ((∀ y ∈ F, b ≤ H y) ∧ ∃ y ∈ F, H y = b) ∧
      vectorSpan ℝ {y ∈ F | H y = b} ≤ vectorSpan ℝ {y ∈ P | H y = a} := by
  have h0 : (∀ y ∈ P, 0 ≤ shifted H a y) ∧ ∃ y ∈ P, shifted H a y = 0 := by
    constructor
    · exact fun y hy => sub_nonneg.mpr (hmin.1 y hy)
    · obtain ⟨y, hy, he⟩ := hmin.2
      exact ⟨y, hy, by simp [he]⟩
  have hp : ∃ y ∈ P, 0 < shifted H a y := by
    obtain ⟨y, hy, he⟩ := hpos
    exact ⟨y, hy, sub_pos.mpr he⟩
  obtain ⟨F, b, hF, hb, hm, hs⟩ :=
    descent_step_zero hP hnt (shifted H a) h0 hp
  have he₁ : {y ∈ F | shifted H a y = b} = {y ∈ F | H y = a + b} := by
    ext y
    simp only [Set.mem_setOf_eq, shifted_apply]
    constructor
    · rintro ⟨hy, he⟩
      exact ⟨hy, by linarith⟩
    · rintro ⟨hy, he⟩
      exact ⟨hy, by linarith⟩
  have he₀ : {y ∈ P | shifted H a y = 0} = {y ∈ P | H y = a} := by
    simp only [shifted_apply, sub_eq_zero]
  rw [he₁, he₀] at hs
  refine ⟨F, a + b, hF, by linarith, ⟨?_, ?_⟩, hs⟩
  · intro y hy
    have h := hm.1 y hy
    rw [shifted_apply] at h
    linarith
  · obtain ⟨y, hy, he⟩ := hm.2
    rw [shifted_apply] at he
    exact ⟨y, hy, by linarith⟩

private lemma full_affine_dim {n : ℕ} {P : Set (Pt n)}
    (hP : IsFullDimPolytope P) : affineDim P = n := by
  have ha : affineSpan ℝ P = ⊤ :=
    affineSpan_eq_top_of_nonempty_interior (s := P)
      (by rw [(poly_convex hP.1).convexHull_eq]; exact hP.2)
  have hv : vectorSpan ℝ P = ⊤ := by
    rw [← direction_affineSpan, ha]
    simp
  unfold affineDim
  rw [hv]
  simp

private lemma descent_chain {n : ℕ} {P : Set (Pt n)}
    (hP : IsPolytope P) (hnt : HasNoTriangularTwoFace P)
    (H : Height n) (a : ℝ)
    (hmin : (∀ y ∈ P, a ≤ H y) ∧ (∃ y ∈ P, H y = a)) :
    ∃ (L : Set (Pt n)) (c : ℝ) (T : Set ℝ),
      IsFace P L ∧ (∀ y ∈ L, H y = c) ∧
      vectorSpan ℝ L ≤ vectorSpan ℝ {y ∈ P | H y = a} ∧
      T.Finite ∧ T ⊆ H '' (P.extremePoints ℝ) ∧
      (∀ t ∈ T, a ≤ t ∧ t ≤ c) ∧
      affineDim P + 1 ≤ affineDim L + T.ncard := by
  induction hk : affineDim P using Nat.strong_induction_on generalizing P a with
  | ind k ih =>
    by_cases hpos : ∃ y ∈ P, a < H y
    · obtain ⟨F, b, hF, hab, hb, hs⟩ := descent_step hP hnt H a hmin hpos
      have hdim := hF.2.2
      have hlt : affineDim F < k := by omega
      obtain ⟨L, c, T, hL, hc, hspan, hT, hTV, hbounds, hcard⟩ :=
        ih (affineDim F) hlt (face_poly hP hF.1)
          (face_no_triangles hP hnt hF.1) b hb rfl
      have haT : a ∉ T := by
        intro ha
        have h := (hbounds a ha).1
        linarith
      have hac : a ≤ c := by
        obtain ⟨y, hy⟩ := hL.2.1
        have h := hb.1 y (hL.1 hy)
        rw [hc y hy] at h
        linarith
      refine ⟨L, c, insert a T, face_trans hP hF.1 hL, hc, hspan.trans hs,
        hT.insert a, ?_, ?_, ?_⟩
      · intro t ht
        rcases Set.mem_insert_iff.mp ht with hta | ht
        · obtain ⟨v, hv, he⟩ := min_vertex hP H a hmin
          exact ⟨v, hv, he.trans hta.symm⟩
        · obtain ⟨v, hv, he⟩ := hTV ht
          exact ⟨v, face_vertices_subset hP hF.1 hv, he⟩
      · intro t ht
        rcases Set.mem_insert_iff.mp ht with rfl | ht
        · exact ⟨le_rfl, hac⟩
        · exact ⟨hab.le.trans (hbounds t ht).1, (hbounds t ht).2⟩
      · rw [Set.ncard_insert_of_notMem haT hT]
        omega
    · have he : ∀ y ∈ P, H y = a := by
        intro y hy
        exact le_antisymm (le_of_not_gt (fun h => hpos ⟨y, hy, h⟩)) (hmin.1 y hy)
      have heP : {y ∈ P | H y = a} = P := by
        ext y
        exact ⟨fun h => h.1, fun h => ⟨h, he y h⟩⟩
      obtain ⟨v, hv, hev⟩ := min_vertex hP H a hmin
      refine ⟨P, a, {a}, face_self ⟨v, hv.1⟩, he, by rw [heP],
        Set.finite_singleton _, ?_, ?_, ?_⟩
      · intro t ht
        rw [Set.mem_singleton_iff] at ht
        exact ⟨v, hv, hev.trans ht.symm⟩
      · intro t ht
        rw [Set.mem_singleton_iff] at ht
        exact ⟨ht.ge, ht.le⟩
      · simp [hk]

/-- **Lemma 2.3(b) (integer-valued height):** If `H` is integer-valued on `vert(P)` with
minimum `0` on `A` and maximum `w : ℕ`, there exists a face `L` of `P` on which `H` takes a
constant natural value `h ≤ w` with `n ≤ affineDim L + h` and
`vectorSpan ℝ L ≤ vectorSpan ℝ A`. -/
theorem lemma_2_3_b_int {n : ℕ} (hn : 1 ≤ n)
    {P : Set (Fin n → ℝ)} (hP : IsFullDimPolytope P) (hnt : HasNoTriangularTwoFace P)
    (H : (Fin n → ℝ) →ᵃ[ℝ] ℝ)
    (hmin0 : (∀ y ∈ P, 0 ≤ H y) ∧ (∃ y ∈ P, H y = 0))
    (hnonconst : ∃ y ∈ P, 0 < H y)
    (w : ℕ)
    (hint : ∀ v ∈ P.extremePoints ℝ, ∃ k : ℕ, k ≤ w ∧ H v = (k : ℝ)) :
    let A := {y ∈ P | H y = 0}
    ∃ (L : Set (Fin n → ℝ)) (h : ℕ),
      IsFace P L ∧ h ≤ w ∧ (∀ y ∈ L, H y = (h : ℝ)) ∧
      n ≤ affineDim L + h ∧
      vectorSpan ℝ L ≤ vectorSpan ℝ A := by
  dsimp only
  obtain ⟨L, c, T, hL, hc, hs, hT, hTV, hbounds, hdim⟩ :=
    descent_chain hP.1 hnt H 0 hmin0
  have hLc : (∀ y ∈ L, c ≤ H y) ∧ ∃ y ∈ L, H y = c := by
    obtain ⟨y, hy⟩ := hL.2.1
    exact ⟨fun z hz => (hc z hz).ge, y, hy, hc y hy⟩
  obtain ⟨x, hx, he⟩ := min_vertex (face_poly hP.1 hL) H c hLc
  obtain ⟨h, hhw, hh⟩ := hint x (face_vertices_subset hP.1 hL hx)
  have hch : c = (h : ℝ) := he.symm.trans hh
  let S : Finset ℝ := (Finset.range (h + 1)).image (fun k : ℕ => (k : ℝ))
  have hsub : T ⊆ (S : Set ℝ) := by
    intro t ht
    obtain ⟨v, hv, hvh⟩ := hTV ht
    obtain ⟨k, _, hk⟩ := hint v hv
    have hkt : (k : ℝ) = t := hk.symm.trans hvh
    have hle : (k : ℝ) ≤ (h : ℝ) := by
      rw [hkt, ← hch]
      exact (hbounds t ht).2
    have hkn : k ≤ h := by exact_mod_cast hle
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), hkt⟩
  have hcard : T.ncard ≤ h + 1 := by
    calc
      T.ncard ≤ (S : Set ℝ).ncard := Set.ncard_le_ncard hsub S.finite_toSet
      _ = S.card := Set.ncard_coe_finset S
      _ ≤ (Finset.range (h + 1)).card := Finset.card_image_le
      _ = h + 1 := Finset.card_range _
  rw [full_affine_dim hP] at hdim
  exact ⟨L, h, hL, hhw, fun y hy => (hc y hy).trans hch, by omega, hs⟩

/-- **Lemma 2.3(b) (general real height):** If `H` takes at most `m + 1` distinct values on
`vert(P)` with minimum `0` on `A`, there exists a face `L` of `P` on which `H` is constant
with `n ≤ affineDim L + m` and `vectorSpan ℝ L ≤ vectorSpan ℝ A`. -/
theorem lemma_2_3_b_real {n m : ℕ} (hn : 1 ≤ n)
    {P : Set (Fin n → ℝ)} (hP : IsFullDimPolytope P) (hnt : HasNoTriangularTwoFace P)
    (H : (Fin n → ℝ) →ᵃ[ℝ] ℝ)
    (hmin0 : (∀ y ∈ P, 0 ≤ H y) ∧ (∃ y ∈ P, H y = 0))
    (hnonconst : ∃ y ∈ P, 0 < H y)
    (hvals : (H '' (P.extremePoints ℝ)).ncard ≤ m + 1) :
    let A := {y ∈ P | H y = 0}
    ∃ (L : Set (Fin n → ℝ)) (c : ℝ),
      IsFace P L ∧ (∀ y ∈ L, H y = c) ∧
      n ≤ affineDim L + m ∧
      vectorSpan ℝ L ≤ vectorSpan ℝ A := by
  dsimp only
  obtain ⟨L, c, T, hL, hc, hs, hT, hTV, hbounds, hdim⟩ :=
    descent_chain hP.1 hnt H 0 hmin0
  have hcard := Set.ncard_le_ncard hTV ((poly_vertices_finite hP.1).image H)
  rw [full_affine_dim hP] at hdim
  exact ⟨L, c, hL, hc, by omega, hs⟩

private lemma illuminate_combination {n : ℕ} {P : Set (Pt n)}
    (hc : Convex ℝ P) {u x y : Pt n} (hx : Illuminates P u x) (hy : y ∈ P)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Illuminates P u (a • x + b • y) := by
  obtain ⟨hu, s, hs, hxs⟩ := hx
  refine ⟨hu, a * s, mul_pos ha hs, ?_⟩
  have he : a • x + b • y + (a * s) • u = a • (x + s • u) + b • y := by
    module
  rw [he]
  exact hc.combo_interior_self_mem_interior hxs hy ha hb hab

private lemma illuminate_hull {n : ℕ} {P S : Set (Pt n)}
    (hc : Convex ℝ P) (hS : S ⊆ P) {U : Finset (Pt n)}
    (hU : IlluminatesSet P U S) :
    IlluminatesSet P U (convexHull ℝ S) := by
  let D := {x ∈ P | ∃ u ∈ U, Illuminates P u x}
  have hD : Convex ℝ D := by
    intro x hx y hy a b ha hb hab
    refine ⟨hc hx.1 hy.1 ha hb hab, ?_⟩
    rcases ha.eq_or_lt with ha0 | hap
    · have hb1 : b = 1 := by linarith
      simpa [← ha0, hb1] using hy.2
    · obtain ⟨u, hu, hux⟩ := hx.2
      exact ⟨u, hu, illuminate_combination hc hux hy.1 hap hb hab⟩
  have hsub : S ⊆ D := fun x hx => ⟨hS hx, hU x hx⟩
  intro x hx
  exact (convexHull_min hsub hD hx).2

private lemma illuminate_vertices_bound {n : ℕ} {P : Set (Pt n)}
    (hP : IsPolytope P) {U : Finset (Pt n)}
    (hU : IlluminatesSet P U (P.extremePoints ℝ)) :
    illuminationNumber P ≤ U.card := by
  have h := illuminate_hull (poly_convex hP)
    (show P.extremePoints ℝ ⊆ P from fun _ hx => hx.1) hU
  rw [poly_vertices_hull hP] at h
  have hfront : IlluminatesSet P U (frontier P) := by
    intro x hx
    have hxcl := frontier_subset_closure hx
    rw [(poly_compact hP).isClosed.closure_eq] at hxcl
    exact h x hxcl
  unfold illuminationNumber minLights
  exact Nat.sInf_le (show U.card ∈ {k : ℕ | ∃ V : Finset (Pt n), V.card ≤ k ∧
    IlluminatesSet P V (frontier P)} from ⟨U, le_rfl, hfront⟩)

private lemma combine_covers {n : ℕ} {P S T : Set (Pt n)}
    (hP : IsPolytope P) {r s : ℕ}
    (hS : ∃ U : Finset (Pt n), U.card ≤ r ∧ IlluminatesSet P U S)
    (hT : ∃ V : Finset (Pt n), V.card ≤ s ∧ IlluminatesSet P V T)
    (hcover : P.extremePoints ℝ ⊆ S ∪ T) :
    illuminationNumber P ≤ r + s := by
  obtain ⟨U, hU, hu⟩ := hS
  obtain ⟨V, hV, hv⟩ := hT
  have hUV : IlluminatesSet P (U ∪ V) (P.extremePoints ℝ) := by
    intro x hx
    rcases hcover hx with hxS | hxT
    · obtain ⟨u, hmu, hi⟩ := hu x hxS
      exact ⟨u, Finset.mem_union.mpr (Or.inl hmu), hi⟩
    · obtain ⟨v, hmv, hi⟩ := hv x hxT
      exact ⟨v, Finset.mem_union.mpr (Or.inr hmv), hi⟩
  calc
    illuminationNumber P ≤ (U ∪ V).card := illuminate_vertices_bound hP hUV
    _ ≤ U.card + V.card := Finset.card_union_le _ _
    _ ≤ r + s := Nat.add_le_add hU hV

private lemma relative_ball {n : ℕ} {G : Set (Pt n)} {z : Pt n}
    (hz : z ∈ intrinsicInterior ℝ G) :
    ∃ r : ℝ, 0 < r ∧ ∀ w : Pt n, w ∈ affineSpan ℝ G → dist w z < r → w ∈ G := by
  obtain ⟨z', hz', rfl⟩ := hz
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz')
  refine ⟨r, hr, ?_⟩
  intro w hw hd
  exact hball (show (⟨w, hw⟩ : affineSpan ℝ G) ∈ Metric.ball z' r from hd)

private lemma relative_move {n : ℕ} {G : Set (Pt n)} {z d : Pt n}
    (hz : z ∈ intrinsicInterior ℝ G) (hd : d ∈ vectorSpan ℝ G) :
    ∀ᶠ t : ℝ in nhds 0, z + t • d ∈ G := by
  obtain ⟨r, hr, hball⟩ := relative_ball hz
  have hzG : z ∈ G := intrinsicInterior_subset hz
  have hzA := subset_affineSpan ℝ G hzG
  have hd' : d ∈ (affineSpan ℝ G).direction := by
    rw [direction_affineSpan]
    exact hd
  have hc : Continuous (fun t : ℝ => dist (z + t • d) z) := by fun_prop
  have he : ∀ᶠ t : ℝ in nhds 0, dist (z + t • d) z < r :=
    hc.continuousAt.eventually (gt_mem_nhds (by simpa using hr))
  filter_upwards [he] with t ht
  apply hball _ _ ht
  rw [add_comm]
  exact AffineSubspace.vadd_mem_of_mem_direction
    ((affineSpan ℝ G).direction.smul_mem t hd') hzA

private lemma relative_cover_exists {n : ℕ} {G : Set (Pt n)}
    (hG : IsPolytope G) (hne : G.Nonempty) :
    ∃ V : Finset (Pt n), V.card ≤ relIlluminationNumber G ∧
      (∀ v ∈ V, v ∈ vectorSpan ℝ G) ∧
      ∀ x ∈ G, ∃ v ∈ V, RelIlluminates G v x := by
  have hcl := (poly_compact hG).isClosed
  have hfront : intrinsicFrontier ℝ G ⊆ G := by
    rintro _ ⟨x, hx, rfl⟩
    have h := frontier_subset_closure hx
    rw [(hcl.preimage continuous_subtype_val).closure_eq] at h
    exact h
  have hi : ∀ x ∈ G, x ∉ intrinsicFrontier ℝ G → x ∈ intrinsicInterior ℝ G := by
    intro x hx hn
    let z : affineSpan ℝ G := ⟨x, subset_affineSpan ℝ G hx⟩
    refine ⟨z, ?_, rfl⟩
    by_contra hout
    exact hn ⟨z, ⟨subset_closure hx, hout⟩, rfl⟩
  by_cases hb : (intrinsicFrontier ℝ G).Nonempty
  · have hz : (intrinsicInterior ℝ G).Nonempty :=
      (intrinsicInterior_nonempty (poly_convex hG)).mpr hne
    obtain ⟨z, hz⟩ := hz
    obtain ⟨r, hr, hball⟩ := relative_ball hz
    have hzG : z ∈ G := intrinsicInterior_subset hz
    have hlocal : ∀ w : Pt n, w ∈ affineSpan ℝ G → dist w z < r →
        w ∈ intrinsicInterior ℝ G := by
      intro w hw hd
      let a : affineSpan ℝ G := ⟨w, hw⟩
      refine ⟨a, mem_interior_iff_mem_nhds.mpr ?_, rfl⟩
      have ho : IsOpen {p : affineSpan ℝ G | dist (p : Pt n) z < r} :=
        isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const
      exact Filter.mem_of_superset (ho.mem_nhds (show a ∈ _ from hd))
        (fun p hp => hball p p.property hp)
    let O := fun x : G => Metric.ball (x : Pt n) r
    have hcover : G ⊆ ⋃ x : G, O x := by
      intro x hx
      exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self hr⟩
    obtain ⟨s, hs⟩ := (poly_compact hG).elim_finite_subcover O
      (fun _ => Metric.isOpen_ball) hcover
    let V := s.image (fun x : G => z - (x : Pt n))
    let D := {k : ℕ | ∃ U : Finset (Pt n), U.card ≤ k ∧
      (∀ v ∈ U, v ∈ vectorSpan ℝ G) ∧
      ∀ x ∈ intrinsicFrontier ℝ G, ∃ v ∈ U, RelIlluminates G v x}
    have hD : D.Nonempty := by
      refine ⟨V.card, V, le_rfl, ?_, ?_⟩
      · intro v hv
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
        exact span_diff x.property hzG
      · intro y hy
        have hyG := hfront hy
        obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hs hyG)
        obtain ⟨hxS, hdist⟩ := Set.mem_iUnion.mp hx
        refine ⟨z - (x : Pt n), Finset.mem_image.mpr ⟨x, hxS, rfl⟩,
          1, zero_lt_one, ?_⟩
        rw [one_smul]
        apply hlocal
        · rw [add_comm]
          apply AffineSubspace.vadd_mem_of_mem_direction _ (subset_affineSpan ℝ G hyG)
          rw [direction_affineSpan]
          exact span_diff x.property hzG
        · rw [dist_eq_norm, show y + (z - (x : Pt n)) - z = y - x by abel,
            ← dist_eq_norm]
          exact hdist
    obtain ⟨U, hU, hspan, hc⟩ := Nat.sInf_mem hD
    have hnum : relIlluminationNumber G = sInf D := by
      unfold relIlluminationNumber
      rw [if_pos hb]
    refine ⟨U, hnum.symm ▸ hU, hspan, ?_⟩
    intro x hx
    by_cases hxfront : x ∈ intrinsicFrontier ℝ G
    · exact hc x hxfront
    obtain ⟨y, hy⟩ := hb
    obtain ⟨v, hv, _⟩ := hc y hy
    have hxi := hi x hx hxfront
    have hm := relative_move hxi (hspan v hv)
    have hsub : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), x + t • v ∈ G :=
      hm.filter_mono nhdsWithin_le_nhds
    obtain ⟨t, ht, htm⟩ := (Filter.Eventually.and
      (self_mem_nhdsWithin : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), t ∈ Set.Ioi 0)
      hsub).exists
    obtain ⟨r', hr', hball'⟩ := relative_ball hxi
    have hcont : Continuous (fun a : ℝ => dist (x + a • v) x) := by fun_prop
    have hsmall : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), dist (x + a • v) x < r' :=
      (hcont.continuousAt.eventually (gt_mem_nhds (by simpa using hr'))).filter_mono
        nhdsWithin_le_nhds
    obtain ⟨a, ha, had⟩ := (Filter.Eventually.and
      (self_mem_nhdsWithin : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), a ∈ Set.Ioi 0)
      hsmall).exists
    have hmem : x + a • v ∈ affineSpan ℝ G := by
      rw [add_comm]
      apply AffineSubspace.vadd_mem_of_mem_direction _ (subset_affineSpan ℝ G hx)
      rw [direction_affineSpan]
      exact (vectorSpan ℝ G).smul_mem a (hspan v hv)
    let p : affineSpan ℝ G := ⟨x + a • v, hmem⟩
    refine ⟨v, hv, a, ha, p, mem_interior_iff_mem_nhds.mpr ?_, rfl⟩
    have ho : IsOpen {p : affineSpan ℝ G | dist (p : Pt n) x < r'} :=
      isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const
    exact Filter.mem_of_superset (ho.mem_nhds (show p ∈ _ from had))
      (fun q hq => hball' q q.property hq)
  · refine ⟨{0}, ?_, ?_, ?_⟩
    · simp [relIlluminationNumber, hb]
    · intro v hv
      simp only [Finset.mem_singleton] at hv
      rw [hv]
      exact Submodule.zero_mem _
    · intro x hx
      exact ⟨0, by simp, 1, zero_lt_one, by simpa using hi x hx (fun h => hb ⟨x, h⟩)⟩

private lemma vertex_not_interior {n : ℕ} {P : Set (Pt n)}
    {x w : Pt n} (hx : x ∈ P.extremePoints ℝ) (hw : w ≠ 0) :
    x ∉ interior P := by
  intro hi
  have hc₁ : Continuous (fun t : ℝ => x + t • w) := by fun_prop
  have hc₂ : Continuous (fun t : ℝ => x - t • w) := by fun_prop
  have h₁ : ∀ᶠ t : ℝ in nhds 0, x + t • w ∈ P :=
    hc₁.continuousAt.eventually (mem_interior_iff_mem_nhds.mp (by simpa using hi))
  have h₂ : ∀ᶠ t : ℝ in nhds 0, x - t • w ∈ P :=
    hc₂.continuousAt.eventually (mem_interior_iff_mem_nhds.mp (by simpa using hi))
  have h := (h₁.and h₂).filter_mono
    (nhdsWithin_le_nhds : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhds 0)
  obtain ⟨t, ht, hp, hm⟩ := (Filter.Eventually.and
    (self_mem_nhdsWithin : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), t ∈ Set.Ioi 0) h).exists
  have hseg : x ∈ openSegment ℝ (x + t • w) (x - t • w) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    module
  have he := hx.2 hp hm hseg
  have hz : t • w = 0 := add_left_cancel (he.trans (add_zero x).symm)
  exact (smul_ne_zero (show 0 < t from ht).ne' hw) hz

private lemma finite_eventually {ι : Type*} {S : Set ι} (hS : S.Finite)
    (p : ι → ℝ → Prop)
    (hp : ∀ x ∈ S, ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), p x t) :
    ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ x ∈ S, p x t := by
  induction S, hS using Set.Finite.induction_on with
  | empty => simp
  | @insert x S hx hS ih =>
    have h := ih (fun y hy => hp y (Set.mem_insert_of_mem x hy))
    filter_upwards [hp x (Set.mem_insert x S), h] with t ht hrest
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl | hy
    · exact ht
    · exact hrest y hy

private lemma relative_cover_tilt {n : ℕ} (hn : 1 ≤ n)
    {P G : Set (Pt n)} (hP : IsFullDimPolytope P) (hG : IsFace P G)
    (X : Set (Pt n)) (hX : X.Finite)
    (htransfer : ∀ x ∈ X, ∃ u ∈ G.extremePoints ℝ,
      ∀ v ∈ vectorSpan ℝ G, RelIlluminates G v u → Illuminates P v x) :
    ∃ U : Finset (Pt n), U.card ≤ relIlluminationNumber G ∧
      IlluminatesSet P U (G ∪ X) := by
  have hpoly := face_poly hP.1 hG
  obtain ⟨V, hnum, hspan, hcover⟩ := relative_cover_exists hpoly hG.2.1
  obtain ⟨p, hp⟩ := hP.2
  obtain ⟨z, hz⟩ := hG.2.1
  let d := p - z
  let U := fun t : ℝ => V.image (fun v => v + t • d)
  let L := nhdsWithin (0 : ℝ) (Set.Ioi 0)
  have hpos : ∀ᶠ t : ℝ in L, 0 < t := self_mem_nhdsWithin
  have hverts : ∀ x ∈ G.extremePoints ℝ,
      ∀ᶠ t : ℝ in L, ∃ v ∈ U t, Illuminates P v x := by
    intro x hx
    obtain ⟨v, hv, s, hs, hy⟩ := hcover x hx.1
    let y := x + s • v
    have hyG : y ∈ G := intrinsicInterior_subset hy
    have hd := span_diff hz hyG
    have hm := relative_move hy hd
    have hc : ContinuousAt (fun t : ℝ => s * t / (1 - s * t)) 0 := by
      fun_prop (disch := norm_num)
    have htend : Filter.Tendsto (fun t : ℝ => s * t / (1 - s * t)) L (nhds 0) := by
      have h := hc.tendsto.mono_left (show L ≤ nhds 0 from nhdsWithin_le_nhds)
      simpa using h
    have hsmall : ∀ᶠ t : ℝ in L, s * t < 1 :=
      ((show Continuous (fun t : ℝ => s * t) by fun_prop).continuousAt.eventually
        (gt_mem_nhds (by norm_num))).filter_mono nhdsWithin_le_nhds
    filter_upwards [hpos, hsmall, htend.eventually hm] with t ht hst hw
    let a := s * t
    have ha : 0 < a := mul_pos hs ht
    have hb : 0 < 1 - a := sub_pos.mpr hst
    have hi : x + s • (v + t • d) ∈ interior P := by
      have hi' := (poly_convex hP.1).combo_interior_self_mem_interior
        hp (hG.1 hw) ha hb.le (show a + (1 - a) = 1 by ring)
      have he : a • p + (1 - a) • (y + (a / (1 - a)) • (y - z)) =
          x + s • (v + t • d) := by
        rw [smul_add (1 - a), smul_smul, mul_div_cancel₀ _ hb.ne']
        dsimp [a, y, d]
        module
      rw [← he]
      exact hi'
    have hne : v + t • d ≠ 0 := by
      intro he
      rw [he, smul_zero, add_zero] at hi
      have hone : (1 : Pt n) ≠ 0 := by
        intro h
        have h' := congrFun h (⟨0, by omega⟩ : Fin n)
        exact one_ne_zero (α := ℝ) h'
      exact vertex_not_interior (face_vertices_subset hP.1 hG hx) hone hi
    exact ⟨_, Finset.mem_image.mpr ⟨v, hv, rfl⟩, hne, s, hs, hi⟩
  have hextra : ∀ x ∈ X, ∀ᶠ t : ℝ in L, ∃ v ∈ U t, Illuminates P v x := by
    intro x hx
    obtain ⟨u, hu, htr⟩ := htransfer x hx
    obtain ⟨v, hv, hl⟩ := hcover u hu.1
    obtain ⟨hne, s, hs, hi⟩ := htr v (hspan v hv) hl
    have hc : Continuous (fun t : ℝ => x + s • (v + t • d)) := by fun_prop
    have hc' : Continuous (fun t : ℝ => v + t • d) := by fun_prop
    have he : ∀ᶠ t : ℝ in nhds 0, x + s • (v + t • d) ∈ interior P :=
      hc.continuousAt.eventually (isOpen_interior.mem_nhds (by simpa using hi))
    have he' : ∀ᶠ t : ℝ in nhds 0, v + t • d ≠ 0 :=
      hc'.continuousAt.eventually (isOpen_ne.mem_nhds (by simpa using hne))
    filter_upwards [he.filter_mono (show L ≤ nhds 0 from nhdsWithin_le_nhds),
      he'.filter_mono (show L ≤ nhds 0 from nhdsWithin_le_nhds)] with t ht ht'
    exact ⟨_, Finset.mem_image.mpr ⟨v, hv, rfl⟩, ht', s, hs, ht⟩
  have hv := finite_eventually (poly_vertices_finite hpoly)
    (fun x t => ∃ v ∈ U t, Illuminates P v x) hverts
  have he := finite_eventually hX (fun x t => ∃ v ∈ U t, Illuminates P v x) hextra
  obtain ⟨t, ht, ht'⟩ := (hv.and he).exists
  have hG' := illuminate_hull (poly_convex hP.1)
    (show G.extremePoints ℝ ⊆ P from fun _ h => hG.1 h.1)
    (U := U t) ht
  rw [poly_vertices_hull hpoly] at hG'
  refine ⟨U t, Finset.card_image_le.trans hnum, ?_⟩
  intro x hx
  exact hx.elim (hG' x) (ht' x)

private lemma face_cover {n : ℕ} (hn : 1 ≤ n)
    {P G : Set (Pt n)} (hP : IsFullDimPolytope P) (hG : IsFace P G) :
    ∃ U : Finset (Pt n), U.card ≤ relIlluminationNumber G ∧
      IlluminatesSet P U G := by
  obtain ⟨U, hU, hu⟩ := relative_cover_tilt hn hP hG ∅ Set.finite_empty
    (by intro x hx; exact hx.elim)
  exact ⟨U, hU, fun x hx => hu x (Or.inl hx)⟩

private lemma intermediate_interior {n : ℕ} {P : Set (Pt n)}
    (hP : IsFullDimPolytope P) (H : Height n) {a : ℝ}
    (hlo : ∃ y ∈ P, H y < a) (hhi : ∃ y ∈ P, a < H y) :
    ∃ p ∈ interior P, H p = a := by
  obtain ⟨p, hp⟩ := hP.2
  rcases lt_trichotomy (H p) a with h | h | h
  · obtain ⟨y, hy, hya⟩ := hhi
    have hd : 0 < H y - H p := by linarith
    let s := (H y - a) / (H y - H p)
    have hs : 0 < s := div_pos (sub_pos.mpr hya) hd
    have hsl : s < 1 := (div_lt_one hd).mpr (by linarith)
    have he : s + (1 - s) = 1 := by ring
    refine ⟨_, (poly_convex hP.1).combo_interior_self_mem_interior
      hp hy hs (sub_nonneg.mpr hsl.le) he, ?_⟩
    rw [affine_combination H p y s (1 - s) he]
    have hmul : s * (H y - H p) = H y - a := div_mul_cancel₀ _ hd.ne'
    linarith
  · exact ⟨p, hp, h⟩
  · obtain ⟨y, hy, hya⟩ := hlo
    have hd : 0 < H p - H y := by linarith
    let s := (a - H y) / (H p - H y)
    have hs : 0 < s := div_pos (sub_pos.mpr hya) hd
    have hsl : s < 1 := (div_lt_one hd).mpr (by linarith)
    have he : s + (1 - s) = 1 := by ring
    refine ⟨_, (poly_convex hP.1).combo_interior_self_mem_interior
      hp hy hs (sub_nonneg.mpr hsl.le) he, ?_⟩
    rw [affine_combination H p y s (1 - s) he]
    have hmul : s * (H p - H y) = a - H y := div_mul_cancel₀ _ hd.ne'
    linarith

private lemma transfer_tangent_light {n : ℕ}
    {P : Set (Pt n)} (hP : IsFullDimPolytope P)
    (H : Height n)
    (hmin0 : (∀ y ∈ P, 0 ≤ H y) ∧ (∃ y ∈ P, H y = 0))
    {Hmax : ℝ} (hHmax : (∀ y ∈ P, H y ≤ Hmax) ∧ (∃ y ∈ P, H y = Hmax))
    (hB : IsFacet P {y ∈ P | H y = 0})
    {x u : Pt n} (hx : x ∈ P.extremePoints ℝ)
    (hxp : 0 < H x) (hxl : H x < Hmax)
    (hu : u ∈ {y ∈ P | H y = 0}) (huV : u ∈ P.extremePoints ℝ)
    (hcone : ∀ y ∈ {y ∈ P | H y = 0}, y - u ∈ tangentCone P x)
    (v : Pt n) (hv : v ∈ vectorSpan ℝ {y ∈ P | H y = 0})
    (hl : RelIlluminates {y ∈ P | H y = 0} v u) :
    Illuminates P v x := by
  let B := {y ∈ P | H y = 0}
  have hxu : x - u ≠ 0 := by
    intro he
    have h := sub_eq_zero.mp he
    rw [h, hu.2] at hxp
    exact (lt_irrefl _) hxp
  have hker : vectorSpan ℝ B = LinearMap.ker H.linear := by
    have hle : vectorSpan ℝ B ≤ LinearMap.ker H.linear :=
      span_zero hu H (fun y hy => hy.2.trans hu.2.symm)
    have hproper : LinearMap.ker H.linear < ⊤ := by
      refine lt_top_iff_ne_top.mpr ?_
      intro he
      have hm : x - u ∈ LinearMap.ker H.linear := by rw [he]; trivial
      rw [LinearMap.mem_ker, linear_sub_apply, hu.2, sub_zero] at hm
      exact hxp.ne' hm
    have hlt := Submodule.finrank_lt_finrank_of_lt hproper
    have hdim := hB.2.2
    rw [full_affine_dim hP] at hdim
    change Module.finrank ℝ (vectorSpan ℝ B) + 1 = n at hdim
    have htop : Module.finrank ℝ (⊤ : Submodule ℝ (Pt n)) = n := by simp [Pt]
    by_contra hne
    have hlt' := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hne)
    have hbad : Module.finrank ℝ (vectorSpan ℝ B) + 1 <
        Module.finrank ℝ (⊤ : Submodule ℝ (Pt n)) :=
      lt_of_le_of_lt (Nat.succ_le_of_lt hlt') hlt
    exact hbad.ne (hdim.trans htop.symm)
  obtain ⟨ymax, hymax, hey⟩ := hHmax.2
  obtain ⟨p, hp, hHp⟩ := intermediate_interior hP H (a := H x)
    ⟨u, hu.1, by rw [hu.2]; exact hxp⟩
    ⟨ymax, hymax, by rw [hey]; exact hxl⟩
  have hd : x - p ∈ vectorSpan ℝ B := by
    rw [hker, LinearMap.mem_ker, linear_sub_apply, hHp, sub_self]
  obtain ⟨s, hs, hrel⟩ := hl
  have hm := relative_move hrel hd
  have hm' := hm.filter_mono
    (nhdsWithin_le_nhds : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhds 0)
  obtain ⟨t, ht, hmem⟩ := (Filter.Eventually.and
    (self_mem_nhdsWithin : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), t ∈ Set.Ioi 0)
    hm').exists
  have ht' : 0 < t := ht
  obtain ⟨a, y, ha, hy, he⟩ := hcone _ hmem
  have he' : s • v = a • (y - x) + t • (p - x) := by
    calc
      s • v = (u + s • v + t • (x - p) - u) + t • (p - x) := by module
      _ = _ := by rw [he]
  have hat := add_pos_of_nonneg_of_pos ha ht'
  have hsum : t / (a + t) + a / (a + t) = 1 := by
    rw [← add_div, add_comm t a, div_self hat.ne']
  have hi := (poly_convex hP.1).combo_interior_self_mem_interior
    hp hy (div_pos ht' hat) (div_nonneg ha hat.le) hsum
  have heq : x + (s / (a + t)) • v =
      (t / (a + t)) • p + (a / (a + t)) • y := by
    have haux : (a + t) • x + s • v = t • p + a • y := by
      rw [he']
      module
    calc
      x + (s / (a + t)) • v =
          (a + t)⁻¹ • ((a + t) • x + s • v) := by
            rw [smul_add, inv_smul_smul₀ hat.ne', smul_smul, div_eq_inv_mul]
      _ = _ := by
        rw [haux, smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
  rw [← heq] at hi
  refine ⟨?_, s / (a + t), div_pos hs hat, hi⟩
  intro hv0
  rw [hv0, smul_zero, add_zero] at hi
  exact vertex_not_interior hx hxu hi

private lemma extreme_of_subset {n : ℕ} {P F : Set (Pt n)}
    (hsub : F ⊆ P) {x : Pt n} (hx : x ∈ P.extremePoints ℝ) (hxF : x ∈ F) :
    x ∈ F.extremePoints ℝ := by
  refine ⟨hxF, ?_⟩
  intro y hy z hz hseg
  exact hx.2 (hsub hy) (hsub hz) hseg

/-- **Lemma 2.3(c) (first-layer illumination):** If `B = {H = 0}` is a facet of `P` and
`b < H_max`, there exists a finite set of `relIlluminationNumber B` nonzero directions
illuminating both `B` and every vertex of `P` at height `b`. -/
theorem lemma_2_3_c_first_layer {n : ℕ} (hn : 1 ≤ n)
    {P : Set (Fin n → ℝ)} (hP : IsFullDimPolytope P) (hnt : HasNoTriangularTwoFace P)
    (H : (Fin n → ℝ) →ᵃ[ℝ] ℝ)
    (hmin0 : (∀ y ∈ P, 0 ≤ H y) ∧ (∃ y ∈ P, H y = 0))
    {Hmax : ℝ} (hHmax : (∀ y ∈ P, H y ≤ Hmax) ∧ (∃ y ∈ P, H y = Hmax)) (hHmax_pos : 0 < Hmax)
    (hB_facet : IsFacet P {y ∈ P | H y = 0})
    {b : ℝ} (hb_pos : 0 < b) (hb_lt : b < Hmax)
    (hb_min : ∀ v ∈ P.extremePoints ℝ, 0 < H v → b ≤ H v) :
    let B := {y ∈ P | H y = 0}
    ∃ U : Finset (Fin n → ℝ), U.card ≤ relIlluminationNumber B ∧
      IlluminatesSet P U (B ∪ {v ∈ P.extremePoints ℝ | H v = b}) := by
  dsimp only
  let X := {v ∈ P.extremePoints ℝ | H v = b}
  have hX : X.Finite := (poly_vertices_finite hP.1).subset (fun _ h => h.1)
  have hpos : ∃ y ∈ P, 0 < H y := by
    obtain ⟨y, hy, he⟩ := hHmax.2
    exact ⟨y, hy, by rw [he]; exact hHmax_pos⟩
  apply relative_cover_tilt hn hP hB_facet.1 X hX
  intro x hx
  obtain ⟨u, hu, _⟩ :=
    lemma_2_3_a hn hP hnt H hmin0 hpos hb_pos hb_min hx.1 hx.2
  refine ⟨u, extreme_of_subset hB_facet.1.1 hu.2.1 hu.1, ?_⟩
  intro v hv hl
  exact transfer_tangent_light hP H hmin0 hHmax hB_facet hx.1
    (by rw [hx.2]; exact hb_pos) (by rw [hx.2]; exact hb_lt)
    hu.1 hu.2.1 hu.2.2.2 v hv hl

private lemma remove_endpoints_card {S : Set ℝ} (hS : S.Finite)
    {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hab : a < b)
    (hbound : ∀ t ∈ S, a ≤ t ∧ t ≤ b) :
    {t ∈ S | a < t ∧ t < b}.ncard + 2 = S.ncard := by
  let T := {t ∈ S | a < t ∧ t < b}
  have ht : T.Finite := hS.subset (fun _ h => h.1)
  have haT : a ∉ T := fun h => (lt_irrefl a) h.2.1
  have hbT : b ∉ T := fun h => (lt_irrefl b) h.2.2
  have he : S = insert a (insert b T) := by
    ext t
    constructor
    · intro h
      rcases (hbound t h).1.eq_or_lt with he | hl
      · exact Set.mem_insert_iff.mpr (Or.inl he.symm)
      rcases (hbound t h).2.eq_or_lt with he | hu
      · exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_insert_iff.mpr (Or.inl he)))
      · exact Set.mem_insert_iff.mpr
          (Or.inr (Set.mem_insert_iff.mpr (Or.inr ⟨h, hl, hu⟩)))
    · intro h
      rcases Set.mem_insert_iff.mp h with rfl | h
      · exact ha
      rcases Set.mem_insert_iff.mp h with rfl | h
      · exact hb
      · exact h.1
  have hna : a ∉ insert b T := by
    intro h
    exact (Set.mem_insert_iff.mp h).elim hab.ne haT
  change T.ncard + 2 = S.ncard
  conv_rhs => rw [he]
  rw [Set.ncard_insert_of_notMem hna (ht.insert b),
    Set.ncard_insert_of_notMem hbT ht]

private lemma one_value {S : Set ℝ} (hS : S.Finite) (hc : S.ncard ≤ 1)
    {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) : x = y := by
  by_contra hne
  have hsub : ({x, y} : Set ℝ) ⊆ S := by
    intro t ht
    rcases Set.mem_insert_iff.mp ht with rfl | ht
    · exact hx
    · rw [Set.mem_singleton_iff] at ht
      exact ht.symm ▸ hy
  have h := Set.ncard_le_ncard hsub hS
  rw [Set.ncard_insert_of_notMem (by simpa using hne : x ∉ ({y} : Set ℝ))
    (Set.finite_singleton _), Set.ncard_singleton] at h
  omega

private lemma two_values {S : Set ℝ} (hS : S.Finite) (hc : S.ncard ≤ 2)
    {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    ∀ t ∈ S, t = x ∨ t = y := by
  intro t ht
  by_cases htx : t = x
  · exact Or.inl htx
  by_cases hty : t = y
  · exact Or.inr hty
  have hsub : ({t, x, y} : Set ℝ) ⊆ S := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact ht
    · exact hx
    · exact hy
  have h := Set.ncard_le_ncard hsub hS
  have htn : t ∉ ({x, y} : Set ℝ) := by simp [htx, hty]
  have hxn : x ∉ ({y} : Set ℝ) := by simp [hne]
  rw [Set.ncard_insert_of_notMem htn ((Set.finite_singleton y).insert x),
    Set.ncard_insert_of_notMem hxn (Set.finite_singleton y),
    Set.ncard_singleton] at h
  omega

private lemma upper_layer_cover {n : ℕ} (hn : 1 ≤ n)
    {P : Set (Pt n)} (hP : IsFullDimPolytope P) (hnt : HasNoTriangularTwoFace P)
    (H : Height n)
    (hmin0 : (∀ y ∈ P, 0 ≤ H y) ∧ (∃ y ∈ P, H y = 0))
    {M : ℝ} (hmax : (∀ y ∈ P, H y ≤ M) ∧ (∃ y ∈ P, H y = M))
    (hM : 0 < M) (hC : IsFacet P {y ∈ P | H y = M})
    {d : ℝ} (hd : 0 < d) (hdM : d < M)
    (hgap : ∀ v ∈ P.extremePoints ℝ, H v < M → H v ≤ d) :
    ∃ U : Finset (Pt n), U.card ≤ relIlluminationNumber {y ∈ P | H y = M} ∧
      IlluminatesSet P U
        ({y ∈ P | H y = M} ∪ {v ∈ P.extremePoints ℝ | H v = d}) := by
  let K := reversed H M
  have hK0 : (∀ y ∈ P, 0 ≤ K y) ∧ ∃ y ∈ P, K y = 0 := by
    constructor
    · exact fun y hy => sub_nonneg.mpr (hmax.1 y hy)
    · obtain ⟨y, hy, he⟩ := hmax.2
      exact ⟨y, hy, by simp [K, he]⟩
  have hKM : (∀ y ∈ P, K y ≤ M) ∧ ∃ y ∈ P, K y = M := by
    constructor
    · intro y hy
      change M - H y ≤ M
      linarith [hmin0.1 y hy]
    · obtain ⟨y, hy, he⟩ := hmin0.2
      exact ⟨y, hy, by simp [K, he]⟩
  have heC : {y ∈ P | K y = 0} = {y ∈ P | H y = M} := by
    ext y
    simp only [Set.mem_setOf_eq, K, reversed_apply, sub_eq_zero]
    exact and_congr_right (fun _ => eq_comm)
  have heD : {y ∈ P.extremePoints ℝ | K y = M - d} =
      {y ∈ P.extremePoints ℝ | H y = d} := by
    ext y
    simp only [Set.mem_setOf_eq, K, reversed_apply, sub_right_inj]
  have hKF : IsFacet P {y ∈ P | K y = 0} := by
    rw [heC]
    exact hC
  have hgapK : ∀ v ∈ P.extremePoints ℝ, 0 < K v → M - d ≤ K v := by
    intro v hv hk
    change 0 < M - H v at hk
    change M - d ≤ M - H v
    exact sub_le_sub_left (hgap v hv (by linarith)) M
  have h := lemma_2_3_c_first_layer hn hP hnt K hK0 hKM hM hKF
    (sub_pos.mpr hdM) (show M - d < M by linarith) hgapK
  dsimp only at h
  rw [heC, heD] at h
  exact h

/-- **Lemma 2.3(c) (three/four heights bound):** If `B = {H = 0}` is a facet of `P`,
`C = {H = H_max}`, and either `H` takes at most `3` values on `vert(P)`, or `H` takes `4`
values and `C` is also a facet, then `I(P) ≤ I(B) + I(C)`. -/
theorem lemma_2_3_c {n : ℕ} (hn : 1 ≤ n)
    {P : Set (Fin n → ℝ)} (hP : IsFullDimPolytope P) (hnt : HasNoTriangularTwoFace P)
    (H : (Fin n → ℝ) →ᵃ[ℝ] ℝ)
    (hmin0 : (∀ y ∈ P, 0 ≤ H y) ∧ (∃ y ∈ P, H y = 0))
    {Hmax : ℝ} (hHmax : (∀ y ∈ P, H y ≤ Hmax) ∧ (∃ y ∈ P, H y = Hmax)) (hHmax_pos : 0 < Hmax)
    (hB_facet : IsFacet P {y ∈ P | H y = 0})
    (hheights : (H '' (P.extremePoints ℝ)).ncard ≤ 3 ∨
      ((H '' (P.extremePoints ℝ)).ncard ≤ 4 ∧ IsFacet P {y ∈ P | H y = Hmax})) :
    illuminationNumber P ≤
      relIlluminationNumber {y ∈ P | H y = 0} + relIlluminationNumber {y ∈ P | H y = Hmax} := by
  let B := {y ∈ P | H y = 0}
  let C := {y ∈ P | H y = Hmax}
  let S := H '' (P.extremePoints ℝ)
  let T := {t ∈ S | 0 < t ∧ t < Hmax}
  have hS : S.Finite := (poly_vertices_finite hP.1).image H
  have hT : T.Finite := hS.subset (fun _ h => h.1)
  obtain ⟨v₀, hv₀, he₀⟩ := min_vertex hP.1 H 0 hmin0
  obtain ⟨v₁, hv₁, he₁⟩ := max_vertex hP.1 H Hmax hHmax
  have h0S : (0 : ℝ) ∈ S := ⟨v₀, hv₀, he₀⟩
  have hMS : Hmax ∈ S := ⟨v₁, hv₁, he₁⟩
  have hbounds : ∀ t ∈ S, 0 ≤ t ∧ t ≤ Hmax := by
    rintro t ⟨v, hv, rfl⟩
    exact ⟨hmin0.1 v hv.1, hHmax.1 v hv.1⟩
  have hcount : T.ncard + 2 = S.ncard :=
    remove_endpoints_card hS h0S hMS hHmax_pos hbounds
  have hCF : IsFace P C := by
    refine ⟨fun _ h => h.1, ⟨v₁, hv₁.1, he₁⟩, reversed H Hmax, ?_, ?_⟩
    · exact fun y hy => sub_nonneg.mpr (hHmax.1 y hy)
    · ext y
      simp only [C, Set.mem_setOf_eq, reversed_apply, sub_eq_zero]
      exact and_congr_right (fun _ => eq_comm)
  have hclass : ∀ v ∈ P.extremePoints ℝ, v ∈ B ∨ v ∈ C ∨ H v ∈ T := by
    intro v hv
    rcases (hmin0.1 v hv.1).eq_or_lt with he | hp
    · exact Or.inl ⟨hv.1, he.symm⟩
    rcases (hHmax.1 v hv.1).eq_or_lt with he | hl
    · exact Or.inr (Or.inl ⟨hv.1, he⟩)
    · exact Or.inr (Or.inr ⟨⟨v, hv, rfl⟩, hp, hl⟩)
  by_cases hne : T.Nonempty
  · obtain ⟨b, hb, hmin⟩ := finite_minimum hT (fun t => t) hne
    have hbpos : 0 < b := hb.2.1
    have hblt : b < Hmax := hb.2.2
    have hgap : ∀ v ∈ P.extremePoints ℝ, 0 < H v → b ≤ H v := by
      intro v hv hp
      rcases (hHmax.1 v hv.1).eq_or_lt with he | hl
      · rw [he]
        exact hblt.le
      · exact hmin (H v) ⟨⟨v, hv, rfl⟩, hp, hl⟩
    have hbottom := lemma_2_3_c_first_layer hn hP hnt H hmin0 hHmax hHmax_pos
      hB_facet hbpos hblt hgap
    dsimp only at hbottom
    by_cases hsmall : T.ncard ≤ 1
    · refine combine_covers hP.1 hbottom (face_cover hn hP hCF) ?_
      intro v hv
      rcases hclass v hv with hvB | hvC | hvT
      · exact Or.inl (Or.inl hvB)
      · exact Or.inr hvC
      · exact Or.inl (Or.inr ⟨hv, one_value hT hsmall hvT hb⟩)
    · have hfour : S.ncard ≤ 4 ∧ IsFacet P C := by
        rcases hheights with hthree | hfour
        · change S.ncard ≤ 3 at hthree
          omega
        · exact hfour
      have htwo : T.ncard ≤ 2 := by omega
      obtain ⟨d, hd, hmax⟩ := finite_maximum hT (fun t => t) hne
      have hbd : b ≠ d := by
        intro he
        have hsub : T ⊆ ({b} : Set ℝ) := by
          intro t ht
          have h₁ : b ≤ t := hmin t ht
          have h₂ : t ≤ d := hmax t ht
          rw [Set.mem_singleton_iff]
          linarith
        have hc := Set.ncard_le_ncard hsub (Set.finite_singleton b)
        rw [Set.ncard_singleton] at hc
        exact hsmall hc
      have hgapD : ∀ v ∈ P.extremePoints ℝ, H v < Hmax → H v ≤ d := by
        intro v hv hl
        rcases (hmin0.1 v hv.1).eq_or_lt with he | hp
        · rw [← he]
          exact hd.2.1.le
        · exact hmax (H v) ⟨⟨v, hv, rfl⟩, hp, hl⟩
      have htop := upper_layer_cover hn hP hnt H hmin0 hHmax hHmax_pos
        hfour.2 hd.2.1 hd.2.2 hgapD
      refine combine_covers hP.1 hbottom htop ?_
      intro v hv
      rcases hclass v hv with hvB | hvC | hvT
      · exact Or.inl (Or.inl hvB)
      · exact Or.inr (Or.inl hvC)
      · rcases two_values hT htwo hb hd hbd (H v) hvT with he | he
        · exact Or.inl (Or.inr ⟨hv, he⟩)
        · exact Or.inr (Or.inr ⟨hv, he⟩)
  · refine combine_covers hP.1 (face_cover hn hP hB_facet.1)
      (face_cover hn hP hCF) ?_
    intro v hv
    rcases hclass v hv with hvB | hvC | hvT
    · exact Or.inl hvB
    · exact Or.inr hvC
    · exact (hne ⟨H v, hvT⟩).elim

end LatticeVolumesIllumination.Sec2
