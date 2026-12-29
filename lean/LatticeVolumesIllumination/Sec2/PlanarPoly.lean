-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LatticeVolumesIllumination.Defs
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

open Set Finset Filter MeasureTheory
open scoped Pointwise Classical Topology ENNReal

@[expose] public section

namespace LatticeVolumesIllumination.Sec2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A vector `v` illuminates `x` in `P` relative to `affineSpan ℝ P`:
`x + s • v ∈ intrinsicInterior ℝ P` for some `s > 0`. -/
def RelIlluminates (P : Set E) (v x : E) : Prop :=
  ∃ s : ℝ, 0 < s ∧ x + s • v ∈ intrinsicInterior ℝ P

/-- Relative illumination number `I(P)` in `affineSpan ℝ P`, with `I(point) = 1` when
`intrinsicFrontier ℝ P` is empty. -/
noncomputable def relIlluminationNumber (P : Set E) : ℕ :=
  if (intrinsicFrontier ℝ P).Nonempty then
    sInf {n : ℕ | ∃ U : Finset E, U.card ≤ n ∧
      (∀ u ∈ U, u ∈ vectorSpan ℝ P) ∧
      ∀ x ∈ intrinsicFrontier ℝ P, ∃ u ∈ U, RelIlluminates P u x}
  else 1

private lemma poly_convex {P : Set E} (hP : IsPolytope P) :
    Convex ℝ P := by
  obtain ⟨S, rfl⟩ := hP
  exact convex_convexHull ℝ _

private lemma poly_compact {P : Set E} (hP : IsPolytope P) :
    IsCompact P := by
  obtain ⟨S, rfl⟩ := hP
  apply Set.Finite.isCompact_convexHull
  exact S.finite_toSet

private lemma small_step {P : Set E} {x : E} (hx : x ∈ interior P) (v : E) :
    ∃ t : ℝ, 0 < t ∧ x + t • v ∈ interior P := by
  have hc : Continuous (fun t : ℝ => x + t • v) := by fun_prop
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∈ interior P := by
    apply (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually
    exact isOpen_interior.eventually_mem (by simpa using hx)
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, ht'⟩ := (hp.and he).exists
  exact ⟨t, ht, ht'⟩

private lemma compact_frontier_nonempty {n : ℕ} (hn : 1 ≤ n)
    {P : Set (Fin n → ℝ)} (hc : IsCompact P) (hne : P.Nonempty) :
    (frontier P).Nonempty := by
  let i : Fin n := ⟨0, hn⟩
  obtain ⟨x, hx, hmax⟩ :=
    hc.exists_isMaxOn hne (continuous_apply i).continuousOn
  refine ⟨x, subset_closure hx, ?_⟩
  intro hi
  obtain ⟨t, ht, hmem⟩ := small_step hi (fun _ => (1 : ℝ))
  have h : (x + t • (fun _ : Fin n => (1 : ℝ)) : Fin n → ℝ) i ≤ x i :=
    hmax (interior_subset hmem)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one] at h
  linarith

private lemma full_span {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsFullDimPolytope P) :
    affineSpan ℝ P = ⊤ := by
  exact (poly_convex hP.1).interior_nonempty_iff_affineSpan_eq_top.mp hP.2

private lemma full_intrinsic {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsFullDimPolytope P) :
    intrinsicInterior ℝ P = interior P ∧
    intrinsicFrontier ℝ P = frontier P ∧
    vectorSpan ℝ P = ⊤ := by
  have hs := full_span hP
  let A := affineSpan ℝ P
  have hall : ∀ x : Fin n → ℝ, x ∈ A := by
    intro x
    unfold A
    rw [hs]
    trivial
  let e : A ≃ₜ (Fin n → ℝ) :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, hall x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  have he : e '' (e ⁻¹' P) = P := by
    apply Set.Subset.antisymm (Set.image_preimage_subset _ _)
    intro y hy
    obtain ⟨x, rfl⟩ := e.surjective y
    exact ⟨x, hy, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · change e '' interior (e ⁻¹' P) = interior P
    rw [e.image_interior, he]
  · change e '' frontier (e ⁻¹' P) = frontier P
    rw [e.image_frontier, he]
  · rw [← direction_affineSpan, hs]
    simp

private lemma frontier_step_ne_zero {P : Set E} {x u : E}
    (hx : x ∈ frontier P) {s : ℝ} (hs : x + s • u ∈ interior P) :
    u ≠ 0 := by
  intro hu
  apply hx.2
  simpa [hu] using hs

/-- For a full-dimensional polytope `P ⊂ ℝ^n` (`n ≥ 1`), `relIlluminationNumber P = illuminationNumber P`. -/
theorem relIlluminationNumber_eq_illuminationNumber {n : ℕ} (hn : 1 ≤ n)
    {P : Set (Fin n → ℝ)} (hP : IsFullDimPolytope P) :
    relIlluminationNumber P = illuminationNumber P := by
  obtain ⟨hi, hf, hv⟩ := full_intrinsic hP
  have hne := compact_frontier_nonempty hn (poly_compact hP.1)
    (hP.2.mono interior_subset)
  unfold relIlluminationNumber illuminationNumber minLights
  rw [hf, if_pos hne]
  apply congrArg (sInf : Set ℕ → ℕ)
  ext k
  constructor
  · rintro ⟨U, hU, _, hcov⟩
    refine ⟨U, hU, ?_⟩
    intro x hx
    obtain ⟨u, hu, s, hs, hmem⟩ := hcov x hx
    rw [hi] at hmem
    exact ⟨u, hu, frontier_step_ne_zero hx hmem, s, hs, hmem⟩
  · rintro ⟨U, hU, hcov⟩
    refine ⟨U, hU, ?_, ?_⟩
    · intro u _
      rw [hv]
      exact Submodule.mem_top
    · intro x hx
      obtain ⟨u, hu, _, s, hs, hmem⟩ := hcov x hx
      exact ⟨u, hu, s, hs, hi.symm ▸ hmem⟩

private abbrev Plane := Fin 2 → ℝ

private def HasCover (P : Set E) (k : ℕ) : Prop :=
  ∃ U : Finset E, U.card ≤ k ∧ IlluminatesSet P U P

private lemma cover_bound {P : Set E} {k : ℕ}
    (hclosed : IsClosed P) (hc : HasCover P k) :
    illuminationNumber P ≤ k := by
  obtain ⟨U, hU, hcov⟩ := hc
  unfold illuminationNumber minLights
  apply Nat.sInf_le
  refine ⟨U, hU, ?_⟩
  intro x hx
  exact hcov x (hclosed.frontier_subset hx)

private lemma mix_interior {P : Set E} (hP : Convex ℝ P)
    {x y : E} (hx : x ∈ P) (hy : y ∈ interior P)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : a + b = 1) :
    a • x + b • y ∈ interior P := by
  let f : E → E := fun z => b⁻¹ • (z - a • x)
  have hf : Continuous f := by
    unfold f
    fun_prop
  have ho : IsOpen (f ⁻¹' interior P) := isOpen_interior.preimage hf
  have hsub : f ⁻¹' interior P ⊆ P := by
    intro z hz
    have hm := hP hx (interior_subset hz) ha hb.le hab
    change a • x + b • (b⁻¹ • (z - a • x)) ∈ P at hm
    rw [smul_smul, mul_inv_cancel₀ hb.ne', one_smul] at hm
    simpa [add_comm] using hm
  apply interior_maximal hsub ho
  change b⁻¹ • (a • x + b • y - a • x) ∈ interior P
  rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hb.ne', one_smul]
  exact hy

private lemma shorten_light {P : Set E} (hP : Convex ℝ P)
    {x u : E} (hx : x ∈ P) {s t : ℝ} (ht : 0 < t) (hts : t ≤ s)
    (hs : x + s • u ∈ interior P) :
    x + t • u ∈ interior P := by
  have hspos : 0 < s := ht.trans_le hts
  have hratio : t / s ≤ 1 := (div_le_one hspos).mpr hts
  have hm := mix_interior hP hx hs (sub_nonneg.mpr hratio)
    (div_pos ht hspos) (sub_add_cancel 1 (t / s))
  rw [smul_add, smul_smul, div_mul_cancel₀ _ hspos.ne'] at hm
  convert hm using 1
  module

private def litPart (P : Set E) (U : Finset E) : Set E :=
  {x | x ∈ P ∧ ∃ u ∈ U, Illuminates P u x}

private lemma litPart_convex {P : Set E} (hP : Convex ℝ P) (U : Finset E) :
    Convex ℝ (litPart P U) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hP hx.1 hy.1 ha hb hab, ?_⟩
  rcases hb.eq_or_lt with hb0 | hbpos
  · have ha1 : a = 1 := by linarith
    simpa [← hb0, ha1] using hx.2
  · obtain ⟨u, hu, hne, s, hs, hmem⟩ := hy.2
    refine ⟨u, hu, hne, b * s, mul_pos hbpos hs, ?_⟩
    have hm := mix_interior hP hx.1 hmem ha hbpos hab
    rw [smul_add, smul_smul, ← add_assoc] at hm
    exact hm

private lemma cover_of_generators {P : Set E} {S : Finset E}
    (hS : P = convexHull ℝ (S : Set E)) {U : Finset E}
    (hU : ∀ x ∈ S, ∃ u ∈ U, Illuminates P u x) :
    IlluminatesSet P U P := by
  have hc : Convex ℝ P := by
    rw [hS]
    exact convex_convexHull ℝ _
  have hsub : (S : Set E) ⊆ litPart P U := by
    intro x hx
    refine ⟨?_, hU x hx⟩
    rw [hS]
    exact subset_convexHull ℝ _ hx
  have hall : P ⊆ litPart P U := by
    rw [hS] at *
    exact convexHull_min hsub (litPart_convex hc U)
  exact fun x hx => (hall hx).2

private lemma affine_add {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : V →ᵃ[ℝ] W) (x v : V) :
    f (x + v) = f x + f.linear v := by
  rw [add_comm x v, add_comm (f x)]
  change f (v +ᵥ x) = f.linear v +ᵥ f x
  exact f.map_vadd _ _

private lemma affine_continuous {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : V →ᵃ[ℝ] W) : Continuous f := by
  have he : (fun x => f x) = fun x => f 0 + f.linear x := by
    funext x
    simpa using affine_add f 0 x
  change Continuous (fun x => f x)
  rw [he]
  exact continuous_const.add f.linear.continuous_of_finiteDimensional

private lemma affine_linear_injective {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : V →ᵃ[ℝ] W) (hf : Function.Injective f) :
    Function.Injective f.linear := by
  intro x y h
  apply hf
  have hx := affine_add f 0 x
  have hy := affine_add f 0 y
  simp only [zero_add] at hx hy
  rw [hx, hy, h]

private lemma affine_plane_equiv (f : Plane →ᵃ[ℝ] Plane)
    (hf : Function.Injective f) :
    ∃ e : Plane ≃ᵃ[ℝ] Plane, ∀ x, e x = f x := by
  have hlin := affine_linear_injective f hf
  have hsur : Function.Surjective f.linear :=
    LinearMap.surjective_of_injective hlin
  have hsur' : Function.Surjective f := by
    intro y
    obtain ⟨x, hx⟩ := hsur (y - f 0)
    refine ⟨x, ?_⟩
    have h := affine_add f 0 x
    simpa [hx] using h
  let e : Plane ≃ᵃ[ℝ] Plane :=
    { toEquiv := Equiv.ofBijective f ⟨hf, hsur'⟩
      linear := LinearEquiv.ofBijective f.linear ⟨hlin, hsur⟩
      map_vadd' := by
        intro p v
        exact f.map_vadd _ _ }
  exact ⟨e, fun _ => rfl⟩

private lemma affine_cover_transport (e : Plane ≃ᵃ[ℝ] Plane)
    {P Q : Set Plane} (he : e '' P = Q)
    {U : Finset Plane} (hU : IlluminatesSet P U (frontier P)) :
    ∃ V : Finset Plane, V.card ≤ U.card ∧ IlluminatesSet Q V (frontier Q) := by
  let h : Plane ≃ₜ Plane :=
    { toEquiv := e.toEquiv
      continuous_toFun := affine_continuous e.toAffineMap
      continuous_invFun := affine_continuous e.symm.toAffineMap }
  have hi : e '' interior P = interior Q := by
    rw [← he]
    exact h.image_interior P
  have hf : e '' frontier P = frontier Q := by
    rw [← he]
    exact h.image_frontier P
  refine ⟨U.image e.linear, Finset.card_image_le, ?_⟩
  intro y hy
  rw [← hf] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  obtain ⟨u, hu, hne, s, hs, hm⟩ := hU x hx
  refine ⟨e.linear u, Finset.mem_image.mpr ⟨u, hu, rfl⟩,
    ?_, s, hs, ?_⟩
  · intro hz
    apply hne
    exact e.linear.injective (hz.trans (map_zero e.linear).symm)
  · rw [← hi]
    refine ⟨x + s • u, hm, ?_⟩
    change e.toAffineMap (x + s • u) =
      e.toAffineMap x + s • e.toAffineMap.linear u
    rw [affine_add, map_smul]

private lemma affine_illumination (e : Plane ≃ᵃ[ℝ] Plane)
    (P : Set Plane) :
    illuminationNumber (e '' P) = illuminationNumber P := by
  unfold illuminationNumber minLights
  apply congrArg (sInf : Set ℕ → ℕ)
  ext k
  constructor
  · rintro ⟨U, hU, hcov⟩
    have he : e.symm '' (e '' P) = P := by
      ext x
      simp
    obtain ⟨V, hV, hc⟩ := affine_cover_transport e.symm he hcov
    exact ⟨V, hV.trans hU, hc⟩
  · rintro ⟨U, hU, hcov⟩
    obtain ⟨V, hV, hc⟩ := affine_cover_transport e (P := P)
      (Q := e '' P) rfl hcov
    exact ⟨V, hV.trans hU, hc⟩

private lemma cube_interior {x : Plane} :
    x ∈ interior (unitCube 2) ↔ ∀ i, 0 < x i ∧ x i < 1 := by
  constructor
  · intro hx i
    obtain ⟨s, hs, hsx⟩ := small_step hx (fun _ => (-1 : ℝ))
    obtain ⟨t, ht, htx⟩ := small_step hx (fun _ => (1 : ℝ))
    have h₁ := (interior_subset hsx i).1
    have h₂ := (interior_subset htx i).2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h₁ h₂
    constructor <;> linarith
  · intro hx
    let O : Set Plane := ⋂ i : Fin 2, (fun y : Plane => y i) ⁻¹' Set.Ioo 0 1
    have ho : IsOpen O := by
      apply isOpen_iInter_of_finite
      intro i
      exact isOpen_Ioo.preimage (continuous_apply i)
    have hsub : O ⊆ unitCube 2 := by
      intro y hy i
      have h : y i ∈ Set.Ioo (0 : ℝ) 1 := Set.mem_iInter.mp hy i
      exact ⟨h.1.le, h.2.le⟩
    apply interior_maximal hsub ho
    exact Set.mem_iInter.mpr hx

private def corner (b : Fin 2 → Bool) : Plane :=
  fun i => if b i then 1 else 0

private def cubeDir (b : Fin 2 → Bool) : Plane :=
  fun i => if b i then -1 else 1

private lemma corner_frontier (b : Fin 2 → Bool) :
    corner b ∈ frontier (unitCube 2) := by
  refine ⟨subset_closure ?_, ?_⟩
  · intro i
    simp only [corner, Set.mem_Icc]
    split <;> norm_num
  · intro h
    have hh := cube_interior.mp h 0
    unfold corner at hh
    split at hh <;> norm_num at hh

private lemma cube_cover : HasCover (unitCube 2) 4 := by
  let U := (Finset.univ : Finset (Fin 2 → Bool)).image cubeDir
  refine ⟨U, ?_, ?_⟩
  · apply Finset.card_image_le.trans
    simp
  · intro x hx
    let b : Fin 2 → Bool := fun i => decide (1 / 2 < x i)
    refine ⟨cubeDir b, Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩,
      ?_, 1 / 4, by norm_num, cube_interior.mpr ?_⟩
    · intro h
      have hh := congrFun h 0
      simp only [cubeDir, Pi.zero_apply] at hh
      split at hh <;> norm_num at hh
    · intro i
      have h := hx i
      simp only [Set.mem_Icc] at h
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cubeDir, b,
        decide_eq_true_eq]
      split <;> constructor <;> linarith

private lemma corner_sign {b : Fin 2 → Bool} {u : Plane}
    (h : Illuminates (unitCube 2) u (corner b)) (i : Fin 2) :
    u i < 0 ↔ b i = true := by
  obtain ⟨_, s, hs, hm⟩ := h
  have hh := cube_interior.mp hm i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, corner] at hh
  cases hb : b i
  · simp [hb] at hh ⊢
    have hu : 0 < u i := pos_of_mul_pos_right hh.1 hs.le
    exact hu.le
  · simp [hb] at hh ⊢
    have hneg : s * u i < 0 := by linarith
    exact neg_of_mul_neg_right hneg hs.le

private lemma cube_cover_lower {U : Finset Plane}
    (hU : IlluminatesSet (unitCube 2) U (frontier (unitCube 2))) :
    4 ≤ U.card := by
  have hex : ∀ b : Fin 2 → Bool, ∃ u : U,
      Illuminates (unitCube 2) u.val (corner b) := by
    intro b
    obtain ⟨u, hu, h⟩ := hU _ (corner_frontier b)
    exact ⟨⟨u, hu⟩, h⟩
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro b c hbc
    funext i
    have hb := corner_sign (hf b) i
    have hc := corner_sign (hf c) i
    rw [hbc] at hb
    have he := hb.symm.trans hc
    cases h₁ : b i <;> cases h₂ : c i <;> simp_all
  simpa using Fintype.card_le_of_injective f hinj

private lemma cube_illumination : illuminationNumber (unitCube 2) = 4 := by
  have hclosed : IsClosed (unitCube 2) := by
    have he : unitCube 2 =
        ⋂ i : Fin 2, (fun x : Plane => x i) ⁻¹' Set.Icc (0 : ℝ) 1 := by
      ext x
      simp [unitCube]
    rw [he]
    exact isClosed_iInter fun i => isClosed_Icc.preimage (continuous_apply i)
  apply le_antisymm (cover_bound hclosed cube_cover)
  obtain ⟨U, _, hc⟩ := cube_cover
  let A : Set ℕ := {k | ∃ V : Finset Plane, V.card ≤ k ∧
    IlluminatesSet (unitCube 2) V (frontier (unitCube 2))}
  have hA : A.Nonempty := by
    refine ⟨U.card, U, le_rfl, ?_⟩
    intro x hx
    exact hc x (hclosed.frontier_subset hx)
  have hm : sInf A ∈ A := Nat.sInf_mem hA
  obtain ⟨V, hV, hcov⟩ := hm
  exact (cube_cover_lower hcov).trans hV

private lemma parallelotope_illumination {P : Set Plane}
    (hP : IsParallelotope P) :
    illuminationNumber P = 4 := by
  obtain ⟨e, rfl⟩ := hP
  rw [affine_illumination, cube_illumination]

private structure SupportEdge (P : Set Plane) (Y : Plane →ₗ[ℝ] ℝ)
    (a b : Plane) : Prop where
  left_mem : a ∈ P
  right_mem : b ∈ P
  level : Y a = Y b
  ordered : a 0 ≤ b 0
  lower : ∀ x ∈ P, Y a ≤ Y x
  ends : ∀ x ∈ P, Y x = Y a → a 0 ≤ x 0 ∧ x 0 ≤ b 0

private def Separates (Y : Plane →ₗ[ℝ] ℝ) : Prop :=
  ∀ x y : Plane, x 0 = y 0 → Y x = Y y → x = y

private lemma separates_neg {Y : Plane →ₗ[ℝ] ℝ} (hY : Separates Y) :
    Separates (-Y) := by
  intro x y hx hy
  apply hY x y hx
  simpa using hy

private lemma support_endpoints {P : Set Plane} (hc : IsCompact P)
    (Y : Plane →ₗ[ℝ] ℝ) {p : Plane}
    (hp : p ∈ P) (hmin : ∀ x ∈ P, Y p ≤ Y x) :
    ∃ a b, SupportEdge P Y a b ∧ Y a = Y p := by
  let S := P ∩ {x | Y x = Y p}
  have hs : IsCompact S := hc.inter_right
    (isClosed_eq Y.continuous_of_finiteDimensional continuous_const)
  have hn : S.Nonempty := ⟨p, hp, rfl⟩
  obtain ⟨a, ha, hamin⟩ :=
    hs.exists_isMinOn hn (continuous_apply (0 : Fin 2)).continuousOn
  obtain ⟨b, hb, hbmax⟩ :=
    hs.exists_isMaxOn hn (continuous_apply (0 : Fin 2)).continuousOn
  have ha' : Y a = Y p := ha.2
  have hb' : Y b = Y p := hb.2
  refine ⟨a, b, ⟨ha.1, hb.1, ha'.trans hb'.symm, hamin hb, ?_, ?_⟩, ha'⟩
  · intro x hx
    rw [ha']
    exact hmin x hx
  · intro x hx he
    have hx' : x ∈ S := ⟨hx, he.trans ha'⟩
    exact ⟨hamin hx', hbmax hx'⟩

private lemma horizontal_support {P : Set Plane} (hP : IsFullDimPolytope P) :
    ∃ (Y : Plane →ₗ[ℝ] ℝ) (a b c d : Plane),
      Separates Y ∧ SupportEdge P Y a b ∧ SupportEdge P (-Y) c d ∧
      a 0 < b 0 ∧ Y a < Y c := by
  obtain ⟨S, hS⟩ := hP.1
  obtain ⟨o, ho⟩ := hP.2
  have hc := poly_compact hP.1
  have hn : P.Nonempty := ⟨o, interior_subset ho⟩
  have hsub : (S : Set Plane) ⊆ P := by
    rw [hS]
    exact subset_convexHull ℝ _
  obtain ⟨r, hr, hrmin⟩ :=
    hc.exists_isMinOn hn (continuous_apply (0 : Fin 2)).continuousOn
  let A := P ∩ {x : Plane | x 0 = r 0}
  have hAc : IsCompact A := hc.inter_right
    (isClosed_eq (continuous_apply (0 : Fin 2)) continuous_const)
  have hAn : A.Nonempty := ⟨r, hr, rfl⟩
  obtain ⟨p, hp, hpmin⟩ :=
    hAc.exists_isMinOn hAn (continuous_apply (1 : Fin 2)).continuousOn
  have hpr : p 0 = r 0 := hp.2
  have hleft : ∀ x ∈ P, p 0 ≤ x 0 := by
    intro x hx
    rw [hpr]
    exact hrmin hx
  let T := S.filter (fun x => p 0 < x 0)
  have hT : T.Nonempty := by
    by_contra h
    have hub : P ⊆ {x : Plane | x 0 ≤ p 0} := by
      rw [hS]
      refine convexHull_min ?_ ?_
      · intro x hx
        change x 0 ≤ p 0
        exact le_of_not_gt (fun hlt =>
          h ⟨x, Finset.mem_filter.mpr ⟨hx, hlt⟩⟩)
      · intro x hx y hy a b ha hb hab
        change x 0 ≤ p 0 at hx
        change y 0 ≤ p 0 at hy
        change (a • x + b • y) 0 ≤ p 0
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc
          _ ≤ a * p 0 + b * p 0 :=
            add_le_add (mul_le_mul_of_nonneg_left hx ha)
              (mul_le_mul_of_nonneg_left hy hb)
          _ = p 0 := by rw [← add_mul, hab, one_mul]
    obtain ⟨t, ht, hm⟩ := small_step ho (fun _ => (1 : ℝ))
    have hh : (o + t • (fun _ : Fin 2 => (1 : ℝ)) : Plane) 0 ≤ p 0 :=
      hub (interior_subset hm)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one] at hh
    linarith [hleft o (interior_subset ho)]
  let slope : Plane → ℝ := fun x => (x 1 - p 1) / (x 0 - p 0)
  obtain ⟨q, hq, hqmin⟩ := Finset.exists_min_image T slope hT
  have hqS : q ∈ S := (Finset.mem_filter.mp hq).1
  have hpq : p 0 < q 0 := (Finset.mem_filter.mp hq).2
  let m := slope q
  let Y : Plane →ₗ[ℝ] ℝ :=
    (LinearMap.proj 1 : Plane →ₗ[ℝ] ℝ) -
      m • (LinearMap.proj 0 : Plane →ₗ[ℝ] ℝ)
  have hYdef : ∀ x : Plane, Y x = x 1 - m * x 0 := fun _ => rfl
  have hY : Separates Y := by
    intro x y hx hy
    simp only [hYdef] at hy
    rw [hx] at hy
    funext i
    fin_cases i
    · exact hx
    · change x 1 = y 1
      linarith
  have hlow : P ⊆ {x : Plane | Y p ≤ Y x} := by
    rw [hS]
    refine convexHull_min ?_ ?_
    · intro x hx
      change Y p ≤ Y x
      simp only [hYdef]
      rcases (hleft x (hsub hx)).eq_or_lt with he | he
      · have hxA : x ∈ A := ⟨hsub hx, he.symm.trans hpr⟩
        have hh : p 1 ≤ x 1 := hpmin hxA
        rw [he]
        linarith
      · have hm : m ≤ (x 1 - p 1) / (x 0 - p 0) :=
          hqmin x (Finset.mem_filter.mpr ⟨hx, he⟩)
        have hm' := (le_div_iff₀ (sub_pos.mpr he)).mp hm
        linarith
    · intro x hx y hy a b ha hb hab
      change Y p ≤ Y x at hx
      change Y p ≤ Y y at hy
      change Y p ≤ Y (a • x + b • y)
      simp only [map_add, map_smul, smul_eq_mul]
      calc
        Y p = a * Y p + b * Y p := by rw [← add_mul, hab, one_mul]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx ha)
          (mul_le_mul_of_nonneg_left hy hb)
  have hlevel : Y q = Y p := by
    have hm : m * (q 0 - p 0) = q 1 - p 1 :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr hpq.ne')
    simp only [hYdef]
    linarith
  obtain ⟨a, b, hbot, ha⟩ :=
    support_endpoints hc Y hp.1 (fun _ hx => hlow hx)
  obtain ⟨z, hz, hzmin⟩ :=
    hc.exists_isMinOn hn (-Y).continuous_of_finiteDimensional.continuousOn
  obtain ⟨c, d, htop, _⟩ :=
    support_endpoints hc (-Y) hz (fun _ hx => hzmin hx)
  refine ⟨Y, a, b, c, d, hY, hbot, htop, ?_, ?_⟩
  · have h₁ := (hbot.ends p hp.1 ha.symm).1
    have h₂ := (hbot.ends q (hsub hqS) (hlevel.trans ha.symm)).2
    exact h₁.trans_lt (hpq.trans_le h₂)
  · let v : Plane := ![0, 1]
    have hv : Y v = 1 := by
      rw [hYdef]
      change (1 : ℝ) - m * 0 = 1
      ring
    obtain ⟨t, ht, hm⟩ := small_step ho v
    have hu : Y (o + t • v) ≤ Y c := by
      simpa using htop.lower _ (interior_subset hm)
    rw [map_add, map_smul, smul_eq_mul, hv] at hu
    linarith [hbot.lower o (interior_subset ho)]

private lemma same_level_formula {Y : Plane →ₗ[ℝ] ℝ} (hY : Separates Y)
    {a b x y : Plane} (hab : a 0 < b 0) (he : Y a = Y b)
    (hxy : Y x = Y y) :
    x + ((y 0 - x 0) / (b 0 - a 0)) • (b - a) = y := by
  apply hY
  · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]
    ring
  · simp [map_add, map_smul, map_sub, he, hxy]

private lemma edge_subset {P : Set Plane} {Y : Plane →ₗ[ℝ] ℝ}
    (hY : Separates Y) {a b : Plane} (h : SupportEdge P Y a b)
    {C : Set Plane} (hC : Convex ℝ C) (ha : a ∈ C) (hb : b ∈ C)
    {x : Plane} (hx : x ∈ P) (he : Y x = Y a) :
    x ∈ C := by
  obtain ⟨hax, hxb⟩ := h.ends x hx he
  rcases h.ordered.eq_or_lt with hab | hab
  · have hxa : x = a := hY x a (by linarith) he
    exact hxa.symm ▸ ha
  · let t := (x 0 - a 0) / (b 0 - a 0)
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hax) (sub_nonneg.mpr hab.le)
    have ht' : t ≤ 1 := (div_le_one (sub_pos.mpr hab)).mpr (by linarith)
    have hm := hC ha hb (sub_nonneg.mpr ht') ht (sub_add_cancel 1 t)
    have heq : (1 - t) • a + t • b = x := by
      calc
        _ = a + t • (b - a) := by module
        _ = x := same_level_formula hY hab h.level he.symm
    exact heq ▸ hm

private lemma interior_at_level_aux {P : Set Plane} (hc : Convex ℝ P)
    (Y : Plane →ₗ[ℝ] ℝ) {a o x : Plane}
    (ha : a ∈ P) (ho : o ∈ interior P)
    (hax : Y a < Y x) (hxo : Y x ≤ Y o) :
    ∃ z ∈ interior P, Y z = Y x := by
  have hao : 0 < Y o - Y a := by linarith
  let t := (Y x - Y a) / (Y o - Y a)
  have ht : 0 < t := div_pos (sub_pos.mpr hax) hao
  have ht' : t ≤ 1 := (div_le_one hao).mpr (by linarith)
  refine ⟨(1 - t) • a + t • o,
    mix_interior hc ha ho (sub_nonneg.mpr ht') ht (sub_add_cancel 1 t), ?_⟩
  simp only [map_add, map_smul, smul_eq_mul]
  calc
    _ = Y a + t * (Y o - Y a) := by ring
    _ = Y x := by
      unfold t
      rw [div_mul_cancel₀ _ hao.ne']
      ring

private lemma interior_at_level {P : Set Plane} (hc : Convex ℝ P)
    (hne : (interior P).Nonempty) (Y : Plane →ₗ[ℝ] ℝ)
    {a c x : Plane} (ha : a ∈ P) (hc' : c ∈ P)
    (hax : Y a < Y x) (hxc : Y x < Y c) :
    ∃ z ∈ interior P, Y z = Y x := by
  obtain ⟨o, ho⟩ := hne
  rcases le_total (Y x) (Y o) with h | h
  · exact interior_at_level_aux hc Y ha ho hax h
  · obtain ⟨z, hz, he⟩ := interior_at_level_aux hc (-Y) (x := x) hc' ho
      (by simpa using hxc) (by simpa using h)
    exact ⟨z, hz, by simpa using he⟩

private lemma horizontal_light {P : Set Plane} (hc : Convex ℝ P)
    (hne : (interior P).Nonempty) {Y : Plane →ₗ[ℝ] ℝ} (hY : Separates Y)
    {a b c x : Plane} (ha : a ∈ P) (hc' : c ∈ P)
    (hab : a 0 < b 0) (he : Y a = Y b)
    (hax : Y a < Y x) (hxc : Y x < Y c) :
    Illuminates P (b - a) x ∨ Illuminates P (a - b) x := by
  obtain ⟨z, hz, hy⟩ := interior_at_level hc hne Y ha hc' hax hxc
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (by
    intro h
    exact hab.ne (congrFun h.symm 0))
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr (by
    intro h
    exact hab.ne (congrFun h 0))
  rcases lt_trichotomy (x 0) (z 0) with h | h | h
  · left
    refine ⟨hba, (z 0 - x 0) / (b 0 - a 0),
      div_pos (sub_pos.mpr h) (sub_pos.mpr hab), ?_⟩
    rw [same_level_formula hY hab he hy.symm]
    exact hz
  · left
    have hx : x = z := hY x z h hy.symm
    subst x
    exact ⟨hba, small_step hz _⟩
  · right
    refine ⟨hab', (x 0 - z 0) / (b 0 - a 0),
      div_pos (sub_pos.mpr h) (sub_pos.mpr hab), ?_⟩
    have heq :
        x + ((x 0 - z 0) / (b 0 - a 0)) • (a - b) = z := by
      calc
        _ = x + ((z 0 - x 0) / (b 0 - a 0)) • (b - a) := by
          rw [← neg_sub (z 0) (x 0), neg_div, neg_smul, ← neg_sub b a,
            smul_neg, neg_neg]
        _ = z := same_level_formula hY hab he hy.symm
    rw [heq]
    exact hz

private lemma eventual_light {P : Set Plane} {x : Plane}
    {f : ℝ → Plane} (hf : Continuous f) (h : Illuminates P (f 0) x) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Illuminates P (f t) x := by
  obtain ⟨hne, s, hs, hm⟩ := h
  have h₁ : ∀ᶠ t : ℝ in 𝓝[>] 0, f t ≠ 0 :=
    (hf.continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually
      (isOpen_ne.eventually_mem hne)
  have hc : Continuous (fun t => x + s • f t) := by fun_prop
  have h₂ : ∀ᶠ t : ℝ in 𝓝[>] 0, x + s • f t ∈ interior P :=
    (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually
      (isOpen_interior.eventually_mem hm)
  filter_upwards [h₁, h₂] with t ht ht'
  exact ⟨ht, s, hs, ht'⟩

private lemma eventual_finset {α : Type*} (S : Finset α)
    (p : ℝ → α → Prop)
    (h : ∀ x ∈ S, ∀ᶠ t : ℝ in 𝓝[>] 0, p t x) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ S, p t x := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have h₁ := h a (Finset.mem_insert_self _ _)
    have h₂ := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    filter_upwards [h₁, h₂] with t ht ht'
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ht
    · exact ht' x hx

private lemma tilted_edge_lights {P : Set Plane} (hc : Convex ℝ P)
    {a b o : Plane} (ha : a ∈ P) (hb : b ∈ P) (ho : o ∈ interior P)
    (hab : b - a ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      Illuminates P ((1 - t) • b + t • o - a) a := by
  let f : ℝ → Plane := fun t => (1 - t) • b + t • o - a
  have hf : Continuous f := by unfold f; fun_prop
  have hn : f 0 ≠ 0 := by simpa [f] using hab
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, f t ≠ 0 :=
    (hf.continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually
      (isOpen_ne.eventually_mem hn)
  have hlt : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [he, hlt, self_mem_nhdsWithin] with t ht ht' ht''
  refine ⟨ht, 1, one_pos, ?_⟩
  rw [one_smul, add_sub_cancel]
  exact mix_interior hc hb ho (sub_nonneg.mpr ht'.le) ht'' (sub_add_cancel 1 t)

private lemma three_lights_of_top {P : Set Plane} (hP : IsFullDimPolytope P)
    {Y : Plane →ₗ[ℝ] ℝ} (hY : Separates Y)
    {a b c d : Plane} (hbot : SupportEdge P Y a b)
    (htop : SupportEdge P (-Y) c d) (hab : a 0 < b 0)
    {w : Plane} (hwc : Illuminates P w c) (hwd : Illuminates P w d) :
    HasCover P 3 := by
  obtain ⟨S, hS⟩ := hP.1
  obtain ⟨o, ho⟩ := hP.2
  have hc := poly_convex hP.1
  let f : ℝ → Plane := fun t => (1 - t) • b + t • o - a
  let g : ℝ → Plane := fun t => (1 - t) • a + t • o - b
  let U : ℝ → Finset Plane := fun t => {f t, g t, w}
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (by
    intro h
    exact hab.ne (congrFun h.symm 0))
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr (by
    intro h
    exact hab.ne (congrFun h 0))
  have ha : ∀ᶠ t : ℝ in 𝓝[>] 0, Illuminates P (f t) a :=
    tilted_edge_lights hc hbot.left_mem hbot.right_mem ho hba
  have hb : ∀ᶠ t : ℝ in 𝓝[>] 0, Illuminates P (g t) b :=
    tilted_edge_lights hc hbot.right_mem hbot.left_mem ho hab'
  have hall : ∀ x ∈ S, ∀ᶠ t : ℝ in 𝓝[>] 0, x ∈ litPart P (U t) := by
    intro x hx
    have hxp : x ∈ P := by
      rw [hS]
      exact subset_convexHull ℝ _ hx
    have hlow := hbot.lower x hxp
    have hhigh : Y x ≤ Y c := by simpa using htop.lower x hxp
    rcases hlow.eq_or_lt with he | he
    · filter_upwards [ha, hb] with t hta htb
      apply edge_subset hY hbot (litPart_convex hc (U t)) _ _ hxp he.symm
      · exact ⟨hbot.left_mem, f t, by simp [U], hta⟩
      · exact ⟨hbot.right_mem, g t, by simp [U], htb⟩
    · rcases hhigh.eq_or_lt with he' | he'
      · apply Filter.Eventually.of_forall
        intro t
        apply edge_subset (separates_neg hY) htop (litPart_convex hc (U t))
          _ _ hxp (by simpa using he')
        · exact ⟨htop.left_mem, w, by simp [U], hwc⟩
        · exact ⟨htop.right_mem, w, by simp [U], hwd⟩
      · rcases horizontal_light hc hP.2 hY hbot.left_mem htop.left_mem hab
          hbot.level he he' with h | h
        · have hh : Illuminates P (f 0) x := by simpa [f] using h
          filter_upwards [eventual_light hf hh] with t ht
          exact ⟨hxp, f t, by simp [U], ht⟩
        · have hh : Illuminates P (g 0) x := by simpa [g] using h
          filter_upwards [eventual_light hg hh] with t ht
          exact ⟨hxp, g t, by simp [U], ht⟩
  obtain ⟨t, ht⟩ := (eventual_finset S (fun t x => x ∈ litPart P (U t)) hall).exists
  refine ⟨U t, ?_, cover_of_generators hS (fun x hx => (ht x hx).2)⟩
  unfold U
  exact (Finset.card_insert_le _ _).trans (by
    have h := Finset.card_insert_le (g t) ({w} : Finset Plane)
    simp only [Finset.card_singleton] at h
    omega)

private lemma longer_chord_lights {P : Set Plane} (hP : IsFullDimPolytope P)
    {Y : Plane →ₗ[ℝ] ℝ} (hY : Separates Y)
    {a b c d p q : Plane} (hbot : SupportEdge P Y a b)
    (htop : SupportEdge P (-Y) c d) (hgap : Y a < Y c)
    (hp : p ∈ P) (hq : q ∈ P) (hpq : Y p = Y q)
    (hlong : d 0 - c 0 < q 0 - p 0) :
    ∃ w, Illuminates P w c ∧ Illuminates P w d := by
  have hc := poly_convex hP.1
  obtain ⟨o, ho⟩ := hP.2
  have hoc : Y o ≤ Y c := by
    simpa using htop.lower o (interior_subset ho)
  let z := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • o
  have hz : z ∈ interior P :=
    mix_interior hc hbot.left_mem ho (by norm_num) (by norm_num) (by norm_num)
  have hzc : Y z < Y c := by
    simp only [z, map_add, map_smul, smul_eq_mul]
    linarith
  have hpos : 0 < q 0 - p 0 := by linarith [htop.ordered]
  let t := (d 0 - c 0) / (q 0 - p 0)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr htop.ordered) hpos.le
  have ht' : t < 1 := (div_lt_one hpos).mpr hlong
  let r := t • p + (1 - t) • z
  let s := t • q + (1 - t) • z
  have hr : r ∈ interior P :=
    mix_interior hc hp hz ht (sub_pos.mpr ht') (by ring)
  have hs : s ∈ interior P :=
    mix_interior hc hq hz ht (sub_pos.mpr ht') (by ring)
  have hpc : Y p ≤ Y c := by simpa using htop.lower p hp
  have hrc : Y r < Y c := by
    simp only [r, map_add, map_smul, smul_eq_mul]
    nlinarith [mul_nonneg ht (sub_nonneg.mpr hpc),
      mul_pos (sub_pos.mpr ht') (sub_pos.mpr hzc)]
  have hne : r - c ≠ 0 := sub_ne_zero.mpr (by
    intro h
    exact hrc.ne (congrArg Y h))
  have hcd : Y c = Y d := by simpa using htop.level
  have he : d + (r - c) = s := by
    apply hY
    · simp only [r, s, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hm : t * (q 0 - p 0) = d 0 - c 0 := div_mul_cancel₀ _ hpos.ne'
      linarith
    · simp only [r, s, map_add, map_sub, map_smul, smul_eq_mul, hpq, hcd]
      ring
  refine ⟨r - c, ⟨hne, 1, one_pos, ?_⟩, ⟨hne, 1, one_pos, ?_⟩⟩
  · simpa using hr
  · rw [one_smul, he]
    exact hs

private noncomputable def shiftedMap {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : V →ₗ[ℝ] W) (p : W) : V →ᵃ[ℝ] W where
  toFun x := L x + p
  linear := L
  map_vadd' := by
    intro x y
    simp only [vadd_eq_add, map_add, add_assoc]

private lemma maximal_edges_parallelotope {P : Set Plane}
    (hc : Convex ℝ P) {Y : Plane →ₗ[ℝ] ℝ} (hY : Separates Y)
    {a b c d : Plane} (hbot : SupportEdge P Y a b)
    (htop : SupportEdge P (-Y) c d) (hab : a 0 < b 0)
    (hgap : Y a < Y c) (heq : d 0 - c 0 = b 0 - a 0)
    (hmax : ∀ p ∈ P, ∀ q ∈ P, Y p = Y q → q 0 - p 0 ≤ b 0 - a 0) :
    IsParallelotope P := by
  have hcd : Y c = Y d := by simpa using htop.level
  let l : ℝ → Plane := fun t => (1 - t) • a + t • c
  let r : ℝ → Plane := fun t => (1 - t) • b + t • d
  have hl : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → l t ∈ P := by
    intro t ht ht'
    exact hc hbot.left_mem htop.left_mem (sub_nonneg.mpr ht') ht
      (sub_add_cancel 1 t)
  have hr : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → r t ∈ P := by
    intro t ht ht'
    exact hc hbot.right_mem htop.right_mem (sub_nonneg.mpr ht') ht
      (sub_add_cancel 1 t)
  have hly : ∀ t : ℝ, Y (l t) = Y a + t * (Y c - Y a) := by
    intro t
    simp only [l, map_add, map_smul, smul_eq_mul]
    ring
  have hright : ∀ t : ℝ, r t = l t + (b - a) := by
    intro t
    apply hY
    · simp only [r, l, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination t * heq
    · simp only [r, l, map_add, map_smul, map_sub, hbot.level, hcd,
        sub_self, add_zero]
  let L : Plane →ₗ[ℝ] Plane :=
    (LinearMap.proj 0 : Plane →ₗ[ℝ] ℝ).smulRight (b - a) +
      (LinearMap.proj 1 : Plane →ₗ[ℝ] ℝ).smulRight (c - a)
  let f := shiftedMap L a
  have hform : ∀ x : Plane, f x = l (x 1) + x 0 • (b - a) := by
    intro x
    change (x 0 • (b - a) + x 1 • (c - a)) + a =
      ((1 - x 1) • a + x 1 • c) + x 0 • (b - a)
    module
  have hfy : ∀ x : Plane, Y (f x) = Y a + x 1 * (Y c - Y a) := by
    intro x
    rw [hform, map_add, map_smul, map_sub, hbot.level, sub_self,
      smul_zero, add_zero, hly, hbot.level]
  have hinj : Function.Injective f := by
    intro x y hxy
    have hy := congrArg Y hxy
    rw [hfy, hfy] at hy
    have h₁ : x 1 = y 1 :=
      mul_right_cancel₀ (sub_ne_zero.mpr hgap.ne') (add_left_cancel hy)
    rw [hform x, hform y, h₁] at hxy
    have hh := congrFun (add_left_cancel hxy) 0
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hh
    have h₀ : x 0 = y 0 :=
      mul_right_cancel₀ (sub_ne_zero.mpr hab.ne') hh
    funext i
    fin_cases i
    · exact h₀
    · exact h₁
  obtain ⟨e, he⟩ := affine_plane_equiv f hinj
  refine ⟨e, ?_⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    rw [he, hform]
    have hm := hc (hl (x 1) (hx 1).1 (hx 1).2)
      (hr (x 1) (hx 1).1 (hx 1).2)
      (sub_nonneg.mpr (hx 0).2) (hx 0).1 (sub_add_cancel 1 (x 0))
    rw [hright] at hm
    convert hm using 1
    module
  · intro z hz
    have haz := hbot.lower z hz
    have hzc : Y z ≤ Y c := by simpa using htop.lower z hz
    let t := (Y z - Y a) / (Y c - Y a)
    have ht : 0 ≤ t :=
      div_nonneg (sub_nonneg.mpr haz) (sub_nonneg.mpr hgap.le)
    have ht' : t ≤ 1 :=
      (div_le_one (sub_pos.mpr hgap)).mpr (by linarith)
    have htz : Y (l t) = Y z := by
      rw [hly]
      unfold t
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hgap.ne')]
      ring
    have htr : Y (r t) = Y z := by
      rw [hright, map_add, map_sub, hbot.level, sub_self, add_zero, htz]
    have h₁ := hmax (l t) (hl t ht ht') z hz htz
    have h₂ := hmax z hz (r t) (hr t ht ht') htr.symm
    rw [hright] at h₂
    simp only [Pi.add_apply, Pi.sub_apply] at h₂
    let s := (z 0 - l t 0) / (b 0 - a 0)
    have hs : 0 ≤ s :=
      div_nonneg (by linarith) (sub_nonneg.mpr hab.le)
    have hs' : s ≤ 1 := (div_le_one (sub_pos.mpr hab)).mpr h₁
    refine ⟨![s, t], ?_, ?_⟩
    · intro i
      fin_cases i
      · exact ⟨hs, hs'⟩
      · exact ⟨ht, ht'⟩
    · rw [he, hform]
      change l t + s • (b - a) = z
      exact same_level_formula hY hab hbot.level htz

private lemma nonparallelotope_cover {P : Set Plane} (hP : IsFullDimPolytope P)
    (hn : ¬ IsParallelotope P) : HasCover P 3 := by
  obtain ⟨Y, a, b, c, d, hY, hbot, htop, hab, hgap⟩ := horizontal_support hP
  by_contra hcov
  have hmaxTop : ∀ p ∈ P, ∀ q ∈ P, Y p = Y q →
      q 0 - p 0 ≤ d 0 - c 0 := by
    intro p hp q hq he
    by_contra! hl
    obtain ⟨w, hwc, hwd⟩ :=
      longer_chord_lights hP hY hbot htop hgap hp hq he hl
    exact hcov (three_lights_of_top hP hY hbot htop hab hwc hwd)
  have habcd := hmaxTop a hbot.left_mem b hbot.right_mem hbot.level
  have hcd : c 0 < d 0 := by linarith
  have hbot' : SupportEdge P (-(-Y)) a b := by simpa using hbot
  have hgap' : (-Y) c < (-Y) a := by simpa using hgap
  have hmaxBot : ∀ p ∈ P, ∀ q ∈ P, Y p = Y q →
      q 0 - p 0 ≤ b 0 - a 0 := by
    intro p hp q hq he
    by_contra! hl
    obtain ⟨w, hwa, hwb⟩ :=
      longer_chord_lights hP (separates_neg hY) htop hbot' hgap'
        hp hq (by simpa using he) hl
    exact hcov (three_lights_of_top hP (separates_neg hY) htop hbot' hcd hwa hwb)
  have hcde : Y c = Y d := by simpa using htop.level
  have hcdab := hmaxBot c htop.left_mem d htop.right_mem hcde
  exact hn (maximal_edges_parallelotope (poly_convex hP.1) hY hbot htop hab
    hgap (le_antisymm hcdab habcd) hmaxBot)

/-- **Lemma 2.2(a):** Every planar convex polygon `P ⊂ ℝ²` satisfies `I(P) ≤ 3` unless `P` is
a parallelogram (for which `I(P) = 4`). -/
theorem lemma_2_2_a {P : Set (Fin 2 → ℝ)} (hP : IsFullDimPolytope P) :
    (¬ IsParallelotope P → illuminationNumber P ≤ 3) ∧
    (IsParallelotope P → illuminationNumber P = 4) := by
  constructor
  · intro hn
    exact cover_bound (poly_compact hP.1).isClosed (nonparallelotope_cover hP hn)
  · exact parallelotope_illumination

private structure PlaneChart {d : ℕ} (F : Set (Fin d → ℝ))
    (f : Plane →ᵃ[ℝ] (Fin d → ℝ)) (g : (Fin d → ℝ) →ᵃ[ℝ] Plane) : Prop where
  left : ∀ x, g (f x) = x
  into : ∀ x, f x ∈ affineSpan ℝ F
  right : ∀ y ∈ affineSpan ℝ F, f (g y) = y

private lemma plane_chart_exists {d : ℕ} {F : Set (Fin d → ℝ)}
    (hPoly : IsPolytope F) (hdim : affineDim F = 2) :
    ∃ (f : Plane →ᵃ[ℝ] (Fin d → ℝ)) (g : (Fin d → ℝ) →ᵃ[ℝ] Plane),
      PlaneChart F f g ∧ IsFullDimPolytope (f ⁻¹' F) := by
  have hn : F.Nonempty := by
    by_contra h
    have hbot : vectorSpan ℝ F = ⊥ := by
      rw [Set.not_nonempty_iff_eq_empty.mp h]
      apply vectorSpan_empty
    have hz (D : Submodule ℝ (Fin d → ℝ)) (hD : D = ⊥) :
        Module.finrank ℝ D = 0 := by
      subst D
      simp
    exact (by decide : (0 : ℕ) ≠ 2) ((hz _ hbot).symm.trans hdim)
  obtain ⟨p, hp⟩ := hn
  have hpA := subset_affineSpan ℝ F hp
  let D := vectorSpan ℝ F
  have hD : Module.finrank ℝ Plane = Module.finrank ℝ D := by
    have hd : Module.finrank ℝ D = 2 := hdim
    rw [hd]
    simp [Plane]
  let e : Plane ≃ₗ[ℝ] D := by
    apply LinearEquiv.ofFinrankEq
    exact hD
  let L : Plane →ₗ[ℝ] (Fin d → ℝ) := D.subtype.comp e.toLinearMap
  have hL : Function.Injective L := by
    intro x y hxy
    apply e.injective
    exact Subtype.ext hxy
  obtain ⟨M, hM⟩ := LinearMap.exists_leftInverse_of_injective L
    (LinearMap.ker_eq_bot.mpr hL)
  have hML : ∀ x, M (L x) = x := by
    intro x
    first
    | exact hM x
    | exact congrArg (fun R : Plane →ₗ[ℝ] Plane => R x) hM
  let f := shiftedMap L p
  let g := shiftedMap M (-M p)
  have hgf : ∀ x, g (f x) = x := by
    intro x
    change M (L x + p) + -M p = x
    rw [map_add, hML]
    abel
  have hinto : ∀ x, f x ∈ affineSpan ℝ F := by
    intro x
    have hv : L x ∈ (affineSpan ℝ F).direction := by
      rw [direction_affineSpan]
      exact (e x).property
    exact AffineSubspace.vadd_mem_of_mem_direction hv hpA
  have hright : ∀ y ∈ affineSpan ℝ F, f (g y) = y := by
    intro y hy
    have hm := (affineSpan ℝ F).vsub_mem_direction hy hpA
    rw [direction_affineSpan, vsub_eq_sub] at hm
    obtain ⟨x, hx⟩ := e.surjective ⟨y - p, hm⟩
    have hl : L x = y - p := congrArg Subtype.val hx
    have hfx : f x = y := by
      change L x + p = y
      rw [hl, sub_add_cancel]
    rw [← hfx, hgf]
  have hpre : f ⁻¹' F = g '' F := by
    apply Set.Subset.antisymm
    · intro x hx
      exact ⟨f x, hx, hgf x⟩
    · rintro _ ⟨y, hy, rfl⟩
      change f (g y) ∈ F
      rw [hright y (subset_affineSpan ℝ F hy)]
      exact hy
  have hpoly' : IsPolytope (f ⁻¹' F) := by
    rw [hpre]
    obtain ⟨S, hS⟩ := hPoly
    refine ⟨S.image g, ?_⟩
    rw [hS, g.image_convexHull, Finset.coe_image]
  refine ⟨f, g, ⟨hgf, hinto, hright⟩, hpoly', ?_⟩
  apply (poly_convex hpoly').interior_nonempty_iff_affineSpan_eq_top.mpr
  have hle : affineSpan ℝ F ≤ (affineSpan ℝ (f ⁻¹' F)).comap g := by
    apply affineSpan_le.mpr
    intro y hy
    change g y ∈ affineSpan ℝ (f ⁻¹' F)
    apply subset_affineSpan ℝ _
    rw [hpre]
    exact ⟨y, hy, rfl⟩
  apply top_unique
  intro x _
  have hx : g (f x) ∈ affineSpan ℝ (f ⁻¹' F) := hle (hinto x)
  rwa [hgf] at hx

private lemma chart_injective {d : ℕ} {F : Set (Fin d → ℝ)}
    {f : Plane →ᵃ[ℝ] (Fin d → ℝ)} {g : (Fin d → ℝ) →ᵃ[ℝ] Plane}
    (h : PlaneChart F f g) : Function.Injective f := by
  intro x y he
  rw [← h.left x, ← h.left y, he]

private lemma chart_right_mem {d : ℕ} {F : Set (Fin d → ℝ)}
    {f : Plane →ᵃ[ℝ] (Fin d → ℝ)} {g : (Fin d → ℝ) →ᵃ[ℝ] Plane}
    (h : PlaneChart F f g) {y : Fin d → ℝ} (hy : y ∈ F) :
    f (g y) = y :=
  h.right y (subset_affineSpan ℝ F hy)

private lemma chart_image {d : ℕ} {F : Set (Fin d → ℝ)}
    {f : Plane →ᵃ[ℝ] (Fin d → ℝ)} {g : (Fin d → ℝ) →ᵃ[ℝ] Plane}
    (h : PlaneChart F f g) :
    f '' (f ⁻¹' F) = F := by
  apply Set.Subset.antisymm (Set.image_preimage_subset _ _)
  intro y hy
  have he := chart_right_mem h hy
  exact ⟨g y, show f (g y) ∈ F from he.symm ▸ hy, he⟩

private lemma chart_intrinsic {d : ℕ} {F : Set (Fin d → ℝ)}
    {f : Plane →ᵃ[ℝ] (Fin d → ℝ)} {g : (Fin d → ℝ) →ᵃ[ℝ] Plane}
    (h : PlaneChart F f g) :
    intrinsicInterior ℝ F = f '' interior (f ⁻¹' F) ∧
    intrinsicFrontier ℝ F = f '' frontier (f ⁻¹' F) := by
  let A := affineSpan ℝ F
  let e : Plane ≃ₜ A :=
    { toFun := fun x => ⟨f x, h.into x⟩
      invFun := fun y => g y.val
      left_inv := h.left
      right_inv := fun y => Subtype.ext (h.right y.val y.property)
      continuous_toFun := (affine_continuous f).subtype_mk _
      continuous_invFun := (affine_continuous g).comp continuous_subtype_val }
  let S : Set A := (Subtype.val : A → Fin d → ℝ) ⁻¹' F
  have he : e '' (f ⁻¹' F) = S := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hx
    · intro y hy
      obtain ⟨x, rfl⟩ := e.surjective y
      exact ⟨x, hy, rfl⟩
  constructor
  · change (Subtype.val : A → Fin d → ℝ) '' interior S = _
    rw [← he, ← e.image_interior, Set.image_image]
    rfl
  · change (Subtype.val : A → Fin d → ℝ) '' frontier S = _
    rw [← he, ← e.image_frontier, Set.image_image]
    rfl

private lemma chart_direction {d : ℕ} {F : Set (Fin d → ℝ)}
    {f : Plane →ᵃ[ℝ] (Fin d → ℝ)} {g : (Fin d → ℝ) →ᵃ[ℝ] Plane}
    (h : PlaneChart F f g) (u : Plane) :
    f.linear u ∈ vectorSpan ℝ F := by
  have hm := (affineSpan ℝ F).vsub_mem_direction (h.into u) (h.into 0)
  rw [direction_affineSpan, vsub_eq_sub] at hm
  have he : f u = f 0 + f.linear u := by
    simpa using affine_add f 0 u
  rw [he, add_sub_cancel_left] at hm
  exact hm

private lemma chart_illumination {d : ℕ} {F : Set (Fin d → ℝ)}
    {f : Plane →ᵃ[ℝ] (Fin d → ℝ)} {g : (Fin d → ℝ) →ᵃ[ℝ] Plane}
    (h : PlaneChart F f g) (hp : IsFullDimPolytope (f ⁻¹' F)) :
    relIlluminationNumber F = illuminationNumber (f ⁻¹' F) := by
  obtain ⟨hi, hf⟩ := chart_intrinsic h
  have hne := compact_frontier_nonempty (n := 2) (by decide)
    (poly_compact hp.1) (hp.2.mono interior_subset)
  have hne' : (intrinsicFrontier ℝ F).Nonempty := by
    rw [hf]
    exact hne.image f
  unfold relIlluminationNumber illuminationNumber minLights
  rw [if_pos hne']
  apply congrArg (sInf : Set ℕ → ℕ)
  ext k
  constructor
  · rintro ⟨U, hU, _, hcov⟩
    refine ⟨U.image g.linear, Finset.card_image_le.trans hU, ?_⟩
    intro x hx
    have hfx : f x ∈ intrinsicFrontier ℝ F := by
      rw [hf]
      exact ⟨x, hx, rfl⟩
    obtain ⟨v, hv, s, hs, hm⟩ := hcov (f x) hfx
    rw [hi] at hm
    obtain ⟨z, hz, he⟩ := hm
    have he' := congrArg g he
    rw [h.left, affine_add, map_smul, h.left] at he'
    have hmem : x + s • g.linear v ∈ interior (f ⁻¹' F) := he' ▸ hz
    exact ⟨g.linear v, Finset.mem_image.mpr ⟨v, hv, rfl⟩,
      frontier_step_ne_zero hx hmem, s, hs, hmem⟩
  · rintro ⟨U, hU, hcov⟩
    refine ⟨U.image f.linear, Finset.card_image_le.trans hU, ?_, ?_⟩
    · intro v hv
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv
      exact chart_direction h u
    · intro y hy
      rw [hf] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      obtain ⟨u, hu, _, s, hs, hm⟩ := hcov x hx
      refine ⟨f.linear u, Finset.mem_image.mpr ⟨u, hu, rfl⟩, s, hs, ?_⟩
      rw [hi]
      exact ⟨x + s • u, hm, by rw [affine_add, map_smul]⟩

private lemma cube_affine_span : affineSpan ℝ (unitCube 2) = ⊤ := by
  have hc : Convex ℝ (unitCube 2) := by
    intro x hx y hy a b ha hb hab i
    change 0 ≤ (a • x + b • y) i ∧ (a • x + b • y) i ≤ 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hx' := hx i
    have hy' := hy i
    constructor
    · exact add_nonneg (mul_nonneg ha hx'.1) (mul_nonneg hb hy'.1)
    · nlinarith [mul_le_mul_of_nonneg_left hx'.2 ha,
        mul_le_mul_of_nonneg_left hy'.2 hb]
  apply hc.interior_nonempty_iff_affineSpan_eq_top.mp
  exact ⟨fun _ => 1 / 2, cube_interior.mpr (by intro i; norm_num)⟩

private lemma chart_parallelotope {d : ℕ} {F : Set (Fin d → ℝ)}
    {f : Plane →ᵃ[ℝ] (Fin d → ℝ)} {g : (Fin d → ℝ) →ᵃ[ℝ] Plane}
    (h : PlaneChart F f g) (hdim : affineDim F = 2) :
    IsParallelogram F ↔ IsParallelotope (f ⁻¹' F) := by
  constructor
  · rintro ⟨_, hface⟩
    unfold IsParallelotopeFace at hface
    rw [hdim] at hface
    obtain ⟨φ, hφ, he⟩ := hface
    have hinto : ∀ x : Plane, φ x ∈ affineSpan ℝ F := by
      have hle : affineSpan ℝ (unitCube 2) ≤ (affineSpan ℝ F).comap φ := by
        apply affineSpan_le.mpr
        intro x hx
        change φ x ∈ affineSpan ℝ F
        apply subset_affineSpan ℝ F
        rw [← he]
        exact ⟨x, hx, rfl⟩
      rw [cube_affine_span] at hle
      intro x
      exact hle (show x ∈ (⊤ : AffineSubspace ℝ Plane) from trivial)
    have hinj : Function.Injective (g.comp φ) := by
      intro x y hxy
      apply hφ
      change g (φ x) = g (φ y) at hxy
      rw [← h.right _ (hinto x), ← h.right _ (hinto y), hxy]
    obtain ⟨e, heq⟩ := affine_plane_equiv (g.comp φ) hinj
    refine ⟨e, ?_⟩
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      change f (e z) ∈ F
      rw [heq]
      change f (g (φ z)) ∈ F
      rw [h.right _ (hinto z), ← he]
      exact ⟨z, hz, rfl⟩
    · intro hx
      change f x ∈ F at hx
      rw [← he] at hx
      obtain ⟨z, hz, hz'⟩ := hx
      refine ⟨z, hz, ?_⟩
      rw [heq]
      change g (φ z) = x
      rw [hz', h.left]
  · rintro ⟨e, he⟩
    refine ⟨hdim, ?_⟩
    unfold IsParallelotopeFace
    rw [hdim]
    refine ⟨f.comp e.toAffineMap, (chart_injective h).comp e.injective, ?_⟩
    change (fun x => f (e x)) '' unitCube 2 = F
    rw [← Set.image_image, he, chart_image h]

/-- **Lemma 2.2(a) (relative 2D version):** Every `2`-dimensional convex polytope `F ⊂ ℝ^d`
satisfies `relIlluminationNumber F ≤ 3` unless `F` is a parallelogram (`= 4`). -/
theorem lemma_2_2_a_rel {d : ℕ} {F : Set (Fin d → ℝ)}
    (hPoly : IsPolytope F) (hdim : affineDim F = 2) :
    (¬ IsParallelogram F → relIlluminationNumber F ≤ 3) ∧
    (IsParallelogram F → relIlluminationNumber F = 4) := by
  obtain ⟨f, g, h, hp⟩ := plane_chart_exists hPoly hdim
  rw [chart_illumination h hp, chart_parallelotope h hdim]
  exact lemma_2_2_a hp

private def GeneratesBy (P V : Set E) : Prop :=
  ∀ x ∈ P, ∃ y ∈ P, ∃ v ∈ V, y + v = x + x

private lemma generates_extreme {P : Set E} (h : IsVertexGenerated P) :
    GeneratesBy P (P.extremePoints ℝ) := by
  intro x hx
  have hm : (2 : ℝ) • x ∈ P + P.extremePoints ℝ := by
    rw [h]
    exact ⟨x, hx, rfl⟩
  obtain ⟨y, hy, v, hv, he⟩ := hm
  exact ⟨y, hy, v, hv, by simpa [two_smul] using he⟩

private lemma affine_pair_sum {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : V →ᵃ[ℝ] W) {x y z : V} (h : y + z = x + x) :
    f y + f z = f x + f x := by
  have h₁ := affine_add f 0 x
  have h₂ := affine_add f 0 y
  have h₃ := affine_add f 0 z
  simp only [zero_add] at h₁ h₂ h₃
  have hl := congrArg f.linear h
  rw [map_add, map_add] at hl
  rw [h₁, h₂, h₃]
  calc
    _ = (f 0 + f 0) + (f.linear y + f.linear z) := by abel
    _ = _ := by rw [hl]; abel

private lemma chart_generates {d : ℕ} {F V : Set (Fin d → ℝ)}
    {f : Plane →ᵃ[ℝ] (Fin d → ℝ)} {g : (Fin d → ℝ) →ᵃ[ℝ] Plane}
    (h : PlaneChart F f g) (hv : V ⊆ F) (hgen : GeneratesBy F V) :
    GeneratesBy (f ⁻¹' F) (g '' V) := by
  intro x hx
  obtain ⟨y, hy, v, hv', he⟩ := hgen (f x) hx
  refine ⟨g y, ?_, g v, ⟨v, hv', rfl⟩, ?_⟩
  · change f (g y) ∈ F
    rw [chart_right_mem h hy]
    exact hy
  · have hh := affine_pair_sum g he
    rw [h.left] at hh
    exact hh

private lemma chart_subset {d : ℕ} {F V : Set (Fin d → ℝ)}
    {f : Plane →ᵃ[ℝ] (Fin d → ℝ)} {g : (Fin d → ℝ) →ᵃ[ℝ] Plane}
    (h : PlaneChart F f g) (hv : V ⊆ F) :
    g '' V ⊆ f ⁻¹' F := by
  rintro _ ⟨v, hv', rfl⟩
  change f (g v) ∈ F
  rw [chart_right_mem h (hv hv')]
  exact hv hv'

private lemma chart_ncard {d : ℕ} {F V : Set (Fin d → ℝ)}
    {f : Plane →ᵃ[ℝ] (Fin d → ℝ)} {g : (Fin d → ℝ) →ᵃ[ℝ] Plane}
    (h : PlaneChart F f g) (hv : V ⊆ F) :
    (g '' V).ncard = V.ncard := by
  have hi : Set.InjOn g V := by
    intro x hx y hy he
    rw [← chart_right_mem h (hv hx), ← chart_right_mem h (hv hy), he]
  exact hi.ncard_image

private def translateSet (P : Set Plane) (v : Plane) : Set Plane :=
  (fun x => v + x) '' P

private lemma common_light_overlap {P : Set Plane} (hc : Convex ℝ P)
    {u v w : Plane} (hu : u ∈ P) (hv : v ∈ P)
    (hwu : Illuminates P w u) (hwv : Illuminates P w v) :
    0 < volume (translateSet P u ∩ translateSet P v) := by
  obtain ⟨_, s, hs, hsu⟩ := hwu
  obtain ⟨_, t, ht, htv⟩ := hwv
  let r := min s t
  have hr : 0 < r := lt_min hs ht
  have hru := shorten_light hc hu hr (min_le_left s t) hsu
  have hrv := shorten_light hc hv hr (min_le_right s t) htv
  let O : Set Plane :=
    (fun x => x - u) ⁻¹' interior P ∩ (fun x => x - v) ⁻¹' interior P
  have ho : IsOpen O :=
    (isOpen_interior.preimage (continuous_id.sub continuous_const)).inter
      (isOpen_interior.preimage (continuous_id.sub continuous_const))
  have hn : O.Nonempty := by
    refine ⟨u + v + r • w, ?_, ?_⟩
    · change u + v + r • w - u ∈ interior P
      convert hrv using 1
      abel
    · change u + v + r • w - v ∈ interior P
      convert hru using 1
      abel
  have hsub : O ⊆ translateSet P u ∩ translateSet P v := by
    intro x hx
    exact ⟨⟨x - u, interior_subset hx.1, by abel⟩,
      ⟨x - v, interior_subset hx.2, by abel⟩⟩
  exact (ho.measure_pos volume hn).trans_le (measure_mono hsub)

private lemma four_translates_disjoint {P V : Set Plane} (hc : IsCompact P)
    (hcard : V.ncard = 4) (hgen : GeneratesBy P V)
    {u v : Plane} (hu : u ∈ V) (hv : v ∈ V) (hne : u ≠ v) :
    volume (translateSet P u ∩ translateSet P v) = 0 := by
  have hfin : V.Finite := Set.finite_of_ncard_ne_zero (by omega)
  let S := hfin.toFinset
  let T := S.erase u
  have hS : ∀ x, x ∈ S ↔ x ∈ V := fun _ => hfin.mem_toFinset
  have hScard : S.card = 4 :=
    (Set.ncard_eq_toFinset_card V hfin).symm.trans hcard
  have hTcard : T.card = 3 := by
    unfold T
    rw [Finset.card_erase_of_mem ((hS u).mpr hu), hScard]
  have hvT : v ∈ T :=
    Finset.mem_erase.mpr ⟨hne.symm, (hS v).mpr hv⟩
  let B : Set Plane := ⋃ w ∈ T, translateSet P w
  have hvol : ∀ w : Plane, volume (translateSet P w) = volume P := by
    intro w
    have he : translateSet P w = (fun x => -w + x) ⁻¹' P := by
      apply Set.Subset.antisymm
      · rintro _ ⟨x, hx, rfl⟩
        change -w + (w + x) ∈ P
        simpa using hx
      · intro x hx
        exact ⟨-w + x, hx, by abel⟩
    have hm : Measurable (fun x : Plane => -w + x) := by fun_prop
    have hmap : Measure.map (fun x : Plane => -w + x) volume = volume := by
      first
      | exact (measurePreserving_add_left volume (-w)).map_eq
      | apply Measure.IsAddLeftInvariant.map_add_left_eq_self
    rw [he, ← Measure.map_apply hm hc.measurableSet, hmap]
  have hB : volume B ≤ 3 * volume P := by
    calc
      volume B ≤ ∑ w ∈ T, volume (translateSet P w) :=
        measure_biUnion_finset_le T (translateSet P)
      _ = 3 * volume P := by
        simp [hvol, hTcard, nsmul_eq_mul]
  have hcover : (2 : ℝ) • P ⊆ B ∪ translateSet P u := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, w, hw, he⟩ := hgen x hx
    have hm : (2 : ℝ) • x ∈ translateSet P w := by
      refine ⟨y, hy, ?_⟩
      change w + y = (2 : ℝ) • x
      rw [add_comm, he, two_smul]
    by_cases hwu : w = u
    · right
      rwa [hwu] at hm
    · left
      have hwT : w ∈ T := Finset.mem_erase.mpr ⟨hwu, (hS w).mpr hw⟩
      exact Set.mem_iUnion.mpr ⟨w, Set.mem_iUnion.mpr ⟨hwT, hm⟩⟩
  have hscale : volume ((2 : ℝ) • P) = 4 * volume P := by
    rw [Measure.addHaar_smul_of_nonneg volume (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [Plane, Module.finrank_pi]
  have hmeas : MeasurableSet (translateSet P u) := by
    have hcont : Continuous (fun x : Plane => u + x) := by fun_prop
    exact (hc.image hcont).measurableSet
  have hle : 4 * volume P ≤ volume (B ∪ translateSet P u) := by
    rw [← hscale]
    exact measure_mono hcover
  have hbound :
      4 * volume P + volume (B ∩ translateSet P u) ≤ 4 * volume P := by
    calc
      _ ≤ volume (B ∪ translateSet P u) + volume (B ∩ translateSet P u) :=
        add_le_add hle le_rfl
      _ = volume B + volume (translateSet P u) :=
        measure_union_add_inter _ hmeas
      _ ≤ 3 * volume P + volume P := add_le_add hB (hvol u).le
      _ = 4 * volume P := by rw [← add_one_mul]; norm_num
  have hfinite : (4 : ℝ≥0∞) * volume P ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) hc.measure_lt_top.ne
  have hzero : volume (B ∩ translateSet P u) ≤ 0 := by
    apply (ENNReal.add_le_add_iff_left hfinite).mp
    rw [add_zero]
    exact hbound
  have hsub : translateSet P u ∩ translateSet P v ⊆ B ∩ translateSet P u := by
    intro x hx
    exact ⟨Set.mem_iUnion.mpr ⟨v, Set.mem_iUnion.mpr ⟨hvT, hx.2⟩⟩, hx.1⟩
  exact le_antisymm ((measure_mono hsub).trans hzero) bot_le

private lemma four_generators_lower {P V : Set Plane} (hP : IsFullDimPolytope P)
    (hsub : V ⊆ P) (hcard : V.ncard = 4) (hgen : GeneratesBy P V)
    {U : Finset Plane} (hU : IlluminatesSet P U P) :
    4 ≤ U.card := by
  have hfin : V.Finite := Set.finite_of_ncard_ne_zero (by omega)
  let S := hfin.toFinset
  have hS : ∀ x, x ∈ S ↔ x ∈ V := fun x => hfin.mem_toFinset
  have hex : ∀ x : S, ∃ u : U, Illuminates P u.val x.val := by
    intro x
    obtain ⟨u, hu, h⟩ := hU x.val (hsub ((hS x.val).mp x.property))
    exact ⟨⟨u, hu⟩, h⟩
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    by_contra hne
    have hx := (hS x.val).mp x.property
    have hy := (hS y.val).mp y.property
    have hzero := four_translates_disjoint (poly_compact hP.1) hcard hgen hx hy hne
    have hfx := hf x
    rw [he] at hfx
    have hpos := common_light_overlap (poly_convex hP.1) (hsub hx) (hsub hy)
      hfx (hf y)
    exact hpos.ne' hzero
  have hle := Fintype.card_le_of_injective f hinj
  have hScard : S.card = 4 := by
    rw [← hcard]
    exact (Set.ncard_eq_toFinset_card V hfin).symm
  simpa [hScard] using hle

private lemma four_generators_parallelotope {P V : Set Plane}
    (hP : IsFullDimPolytope P) (hsub : V ⊆ P)
    (hcard : V.ncard = 4) (hgen : GeneratesBy P V) :
    IsParallelotope P := by
  by_contra hn
  obtain ⟨U, hU, hcov⟩ := nonparallelotope_cover hP hn
  have hle := four_generators_lower hP hsub hcard hgen hcov
  omega

/-- **Lemma 2.2(b):** Every planar convex quadrilateral `P ⊂ ℝ²` satisfying `P + vert(P) = 2P`
is a parallelogram. -/
theorem lemma_2_2_b {P : Set (Fin 2 → ℝ)} (hP : IsFullDimPolytope P)
    (hquad : (P.extremePoints ℝ).ncard = 4) (hvg : IsVertexGenerated P) :
    IsParallelotope P := by
  exact four_generators_parallelotope (V := P.extremePoints ℝ) hP
    (fun _ hx => hx.1) hquad (generates_extreme hvg)

/-- **Lemma 2.2(b) (relative 2D version):** Every `2`-dimensional convex polytope `F ⊂ ℝ^d`
with `4` vertices and `F + vert(F) = 2F` is a parallelogram. -/
theorem lemma_2_2_b_rel {d : ℕ} {F : Set (Fin d → ℝ)}
    (hPoly : IsPolytope F) (hdim : affineDim F = 2)
    (hquad : (F.extremePoints ℝ).ncard = 4) (hvg : IsVertexGenerated F) :
    IsParallelogram F := by
  obtain ⟨f, g, h, hp⟩ := plane_chart_exists hPoly hdim
  have hv : F.extremePoints ℝ ⊆ F := fun _ hx => hx.1
  apply (chart_parallelotope h hdim).mpr
  apply four_generators_parallelotope hp (chart_subset h hv)
  · rw [chart_ncard h hv, hquad]
  · exact chart_generates h hv (generates_extreme hvg)

end LatticeVolumesIllumination.Sec2
