-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LatticeVolumesIllumination.Sec2.Zonotope
public import LatticeVolumesIllumination.Sec2.HeightDescent
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Tactic

/-!
# Section 2 (Lemma 2.4): Local Four-Height Illumination

Proves:
- Parallelotopes have `I(P) = 2^n`.
- Nonparallelotope zonotopes have `I(P) ≤ 2^n - 1`.
- Lemma 2.4(i) and (ii): local four-height illumination with `b ≥ 1/2` gives `I(P) ≤ 2^n`
  with equality iff `P` is a parallelotope.
-/

open Set Finset
open scoped Pointwise Classical
open Filter Topology

@[expose] public section

namespace LatticeVolumesIllumination.Sec2

private lemma affine_add {n : ℕ}
    (e : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) (x v : Fin n → ℝ) :
    e (x + v) = e x + e.linear v := by
  rw [add_comm x v, add_comm (e x)]
  change e.toAffineMap (v +ᵥ x) = e.toAffineMap.linear v +ᵥ e.toAffineMap x
  rw [AffineMap.map_vadd]

private lemma affine_continuous {n : ℕ}
    (e : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) :
    Continuous e := by
  have h : (fun x => e (0 : Fin n → ℝ) + e.linear x) = e := by
    funext x
    rw [← affine_add, zero_add]
  rw [← h]
  exact continuous_const.add e.linear.toLinearMap.continuous_of_finiteDimensional

private lemma map_cover {n : ℕ}
    (e : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ))
    {K : Set (Fin n → ℝ)} {U : Finset (Fin n → ℝ)}
    (hU : IlluminatesSet K U (frontier K)) :
    IlluminatesSet (e '' K) (U.image e.linear) (frontier (e '' K)) := by
  let f : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) :=
    { toEquiv := e.toEquiv
      continuous_toFun := affine_continuous e
      continuous_invFun := affine_continuous e.symm }
  have hf : e '' frontier K = frontier (e '' K) := f.image_frontier K
  have hi : e '' interior K = interior (e '' K) := f.image_interior K
  intro y hy
  rw [← hf] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  obtain ⟨u, hu, hne, s, hs, hxs⟩ := hU x hx
  refine ⟨e.linear u, Finset.mem_image.mpr ⟨u, hu, rfl⟩, ?_, s, hs, ?_⟩
  · intro h
    apply hne
    apply e.linear.injective
    simpa using h
  · rw [← hi]
    refine ⟨x + s • u, hxs, ?_⟩
    rw [affine_add, map_smul]

private lemma affine_illumination {n : ℕ}
    (e : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) (K : Set (Fin n → ℝ)) :
    illuminationNumber (e '' K) = illuminationNumber K := by
  unfold illuminationNumber minLights
  apply congrArg (fun S : Set ℕ => sInf S)
  ext m
  constructor
  · rintro ⟨U, hcard, hU⟩
    have h := map_cover e.symm hU
    have he : e.symm '' (e '' K) = K := by
      rw [Set.image_image]
      simp
    rw [he] at h
    exact ⟨_, Finset.card_image_le.trans hcard, h⟩
  · rintro ⟨U, hcard, hU⟩
    exact ⟨_, Finset.card_image_le.trans hcard, map_cover e hU⟩

private lemma illumination_le_of_cover {n m : ℕ}
    {P : Set (Fin n → ℝ)} {U : Finset (Fin n → ℝ)}
    (hcard : U.card ≤ m) (hU : IlluminatesSet P U (frontier P)) :
    illuminationNumber P ≤ m := by
  unfold illuminationNumber minLights
  exact Nat.sInf_le ⟨U, hcard, hU⟩

private lemma cube_closed (n : ℕ) : IsClosed (unitCube n) := by
  have h : unitCube n =
      ⋂ i : Fin n, (fun x : Fin n → ℝ => x i) ⁻¹' Set.Icc (0 : ℝ) 1 := by
    ext x
    simp [unitCube]
  rw [h]
  exact isClosed_iInter fun i => isClosed_Icc.preimage (continuous_apply i)

private lemma cube_inside {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i ∧ x i < 1) :
    x ∈ interior (unitCube n) := by
  rw [mem_interior_iff_mem_nhds]
  change ∀ᶠ y : Fin n → ℝ in 𝓝 x, ∀ i, y i ∈ Set.Icc (0 : ℝ) 1
  rw [Filter.eventually_all]
  intro i
  exact (continuous_apply i).continuousAt.eventually
    (Icc_mem_nhds (hx i).1 (hx i).2)

private lemma cube_inside_coord {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ interior (unitCube n)) (i : Fin n) :
    0 < x i ∧ x i < 1 := by
  let f : ℝ → (Fin n → ℝ) := fun t j => x j + t
  have hc : Continuous f := by
    unfold f
    fun_prop
  have h0 : f 0 = x := by
    funext j
    simp [f]
  have hm : f ⁻¹' unitCube n ∈ 𝓝 (0 : ℝ) := by
    apply hc.continuousAt
    rw [h0]
    exact mem_interior_iff_mem_nhds.mp hx
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hm
  have hp : f (δ / 2) ∈ unitCube n := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  have hn : f (-(δ / 2)) ∈ unitCube n := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by positivity)]
    linarith
  have ha := (hp i).2
  have hb := (hn i).1
  dsimp [f] at ha hb
  constructor <;> linarith

private noncomputable def cubeBits {n : ℕ} (x : Fin n → ℝ) : Fin n → Bool :=
  fun i => decide (x i ≤ 1 / 2)

private noncomputable def corner {n : ℕ} (σ : Fin n → Bool) : Fin n → ℝ :=
  fun i => if σ i then 0 else 1

private noncomputable def signLight {n : ℕ} (σ : Fin n → Bool) : Fin n → ℝ :=
  fun i => if σ i then 1 else -1

private def Inward {n : ℕ} (σ : Fin n → Bool) (v : Fin n → ℝ) : Prop :=
  ∀ i, if σ i then 0 < v i else v i < 0

private lemma inward_ne_zero {n : ℕ} (hn : 1 ≤ n)
    {σ : Fin n → Bool} {v : Fin n → ℝ} (h : Inward σ v) :
    v ≠ 0 := by
  intro hv
  have hi := h ⟨0, hn⟩
  rw [hv] at hi
  split at hi <;> simp at hi

private lemma signLight_inward {n : ℕ} (σ : Fin n → Bool) :
    Inward σ (signLight σ) := by
  intro i
  cases h : σ i <;> simp [signLight, h]

private lemma positive_small :
    ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), 0 < s :=
  self_mem_nhdsWithin

private lemma small_linear_limit (a b : ℝ) :
    Tendsto (fun s : ℝ => a + s * b) (𝓝[>] (0 : ℝ)) (𝓝 a) := by
  have h : ContinuousWithinAt (fun s : ℝ => a + s * b) (Set.Ioi 0) 0 :=
    (continuous_const.add (continuous_id.mul continuous_const)).continuousWithinAt
  unfold ContinuousWithinAt at h
  simpa using h

private lemma cube_move_eventually {n : ℕ} {x v : Fin n → ℝ}
    (hx : x ∈ unitCube n) (hv : Inward (cubeBits x) v) :
    ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), x + s • v ∈ interior (unitCube n) := by
  have h : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
      ∀ i, 0 < x i + s * v i ∧ x i + s * v i < 1 := by
    rw [Filter.eventually_all]
    intro i
    have hi := hv i
    have hxi := hx i
    change 0 ≤ x i ∧ x i ≤ 1 at hxi
    by_cases hhalf : x i ≤ 1 / 2
    · have hvi : 0 < v i := by
        have he : cubeBits x i = true := decide_eq_true hhalf
        rwa [if_pos he] at hi
      have hu : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), x i + s * v i < 1 :=
        (small_linear_limit (x i) (v i)).eventually
          (gt_mem_nhds (by linarith : x i < 1))
      filter_upwards [positive_small, hu] with s hs hsu
      exact ⟨add_pos_of_nonneg_of_pos hxi.1 (mul_pos hs hvi), hsu⟩
    · have hvi : v i < 0 := by
        have he : ¬ cubeBits x i = true := fun h => hhalf (of_decide_eq_true h)
        rwa [if_neg he] at hi
      have hl : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), 0 < x i + s * v i :=
        (small_linear_limit (x i) (v i)).eventually
          (lt_mem_nhds (by linarith : 0 < x i))
      filter_upwards [positive_small, hl] with s hs hsl
      exact ⟨hsl, by linarith [mul_neg_of_pos_of_neg hs hvi]⟩
  filter_upwards [h] with s hs
  exact cube_inside hs

private lemma cube_corner_frontier {n : ℕ} (hn : 1 ≤ n) (σ : Fin n → Bool) :
    corner σ ∈ frontier (unitCube n) := by
  have hc : corner σ ∈ unitCube n := by
    intro i
    cases h : σ i <;> simp [corner, h]
  refine ⟨subset_closure hc, ?_⟩
  intro hi
  let i : Fin n := ⟨0, hn⟩
  have h := cube_inside_coord hi i
  cases he : σ i <;> simp [corner, he] at h

private lemma cube_corner_sign {n : ℕ} {σ : Fin n → Bool} {v : Fin n → ℝ}
    (h : Illuminates (unitCube n) v (corner σ)) :
    Inward σ v := by
  obtain ⟨_, s, hs, hmem⟩ := h
  intro i
  have hi := cube_inside_coord hmem i
  cases he : σ i
  · simp [corner, he] at hi ⊢
    by_contra! hvi
    linarith [mul_nonneg hs.le hvi]
  · simp [corner, he] at hi ⊢
    by_contra! hvi
    linarith [mul_nonpos_of_nonneg_of_nonpos hs.le hvi]

private lemma inward_unique {n : ℕ} {σ τ : Fin n → Bool} {v : Fin n → ℝ}
    (hσ : Inward σ v) (hτ : Inward τ v) :
    σ = τ := by
  funext i
  have hs := hσ i
  have ht := hτ i
  cases h1 : σ i <;> cases h2 : τ i <;>
    simp [h1, h2] at hs ht ⊢ <;> linarith

private lemma cube_cover_lower {n : ℕ} (hn : 1 ≤ n)
    {U : Finset (Fin n → ℝ)}
    (hU : IlluminatesSet (unitCube n) U (frontier (unitCube n))) :
    2 ^ n ≤ U.card := by
  have h : ∀ σ : Fin n → Bool, ∃ u : ↥U, Inward σ u.val := by
    intro σ
    obtain ⟨u, hu, hit⟩ := hU _ (cube_corner_frontier hn σ)
    exact ⟨⟨u, hu⟩, cube_corner_sign hit⟩
  choose f hf using h
  have hinj : Function.Injective f := by
    intro σ τ he
    have hs := hf σ
    rw [he] at hs
    exact inward_unique hs (hf τ)
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective f hinj

private lemma cube_cover_upper {n : ℕ} (hn : 1 ≤ n) :
    ∃ U : Finset (Fin n → ℝ), U.card ≤ 2 ^ n ∧
      IlluminatesSet (unitCube n) U (frontier (unitCube n)) := by
  let U := (Finset.univ : Finset (Fin n → Bool)).image signLight
  refine ⟨U, ?_, ?_⟩
  · exact Finset.card_image_le.trans (by simp [Fintype.card_fun])
  · intro x hx
    have hxc : x ∈ unitCube n := by
      have h := hx.1
      rwa [(cube_closed n).closure_eq] at h
    have hv := signLight_inward (cubeBits x)
    obtain ⟨s, hs, hmem⟩ :=
      (positive_small.and (cube_move_eventually hxc hv)).exists
    exact ⟨signLight (cubeBits x),
      Finset.mem_image.mpr ⟨cubeBits x, Finset.mem_univ _, rfl⟩,
      inward_ne_zero hn hv, s, hs, hmem⟩

private lemma cube_illumination {n : ℕ} (hn : 1 ≤ n) :
    illuminationNumber (unitCube n) = 2 ^ n := by
  obtain ⟨U, hcard, hU⟩ := cube_cover_upper hn
  apply le_antisymm (illumination_le_of_cover hcard hU)
  let S : Set ℕ := {m | ∃ V : Finset (Fin n → ℝ), V.card ≤ m ∧
    IlluminatesSet (unitCube n) V (frontier (unitCube n))}
  have hS : S.Nonempty := ⟨2 ^ n, U, hcard, hU⟩
  have hm : sInf S ∈ S := Nat.sInf_mem hS
  obtain ⟨V, hV, hcover⟩ := hm
  exact (cube_cover_lower hn hcover).trans hV

/-- Every parallelotope `P ⊂ ℝ^n` (`n ≥ 1`) has `I(P) = 2^n`. -/
theorem parallelotope_illuminationNumber {n : ℕ} (hn : 1 ≤ n)
    {P : Set (Fin n → ℝ)} (hpar : IsParallelotope P) :
    illuminationNumber P = 2 ^ n := by
  obtain ⟨e, rfl⟩ := hpar
  rw [affine_illumination, cube_illumination hn]

private lemma span_top_of_interior {n : ℕ}
    {P : Set (Fin n → ℝ)} {S : Submodule ℝ (Fin n → ℝ)}
    (hP : (interior P).Nonempty)
    (hsub : ∀ x ∈ P, ∀ y ∈ P, x - y ∈ S) :
    S = ⊤ := by
  obtain ⟨x, hx⟩ := hP
  have hxP := interior_subset hx
  apply top_unique
  intro v _
  have hc : Continuous (fun a : ℝ => x + a • v) := by fun_prop
  have hev : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), x + a • v ∈ P := by
    have hm : ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), x + a • v ∈ P := by
      apply hc.continuousAt
      simpa using mem_interior_iff_mem_nhds.mp hx
    exact hm.filter_mono nhdsWithin_le_nhds
  obtain ⟨a, ha, hav⟩ := (positive_small.and hev).exists
  have hmem : a • v ∈ S := by
    simpa using hsub _ hav _ hxP
  simpa [smul_smul, ha.ne'] using S.smul_mem a⁻¹ hmem

private lemma full_affineDim {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsFullDimPolytope P) : affineDim P = n := by
  have ht : vectorSpan ℝ P = ⊤ := by
    apply span_top_of_interior hP.2
    intro x hx y hy
    exact vsub_mem_vectorSpan ℝ hx hy
  calc
    affineDim P = Module.finrank ℝ (⊤ : Submodule ℝ (Fin n → ℝ)) :=
      congrArg (fun S : Submodule ℝ (Fin n → ℝ) => Module.finrank ℝ S) ht
    _ = n := by simp

private lemma generator_subfamily {n k : ℕ}
    (t : Fin n → ℝ) (e : Fin k → (Fin n → ℝ))
    (hp : (interior (segmentSum t e)).Nonempty)
    (m : ℕ) (hm : m ≤ n) :
    ∃ idx : Fin m → Fin k, LinearIndependent ℝ (fun i => e (idx i)) := by
  induction m with
  | zero =>
    exact ⟨Fin.elim0, linearIndependent_empty_type⟩
  | succ m ih =>
    obtain ⟨idx, hidx⟩ := ih (by omega)
    let S := Submodule.span ℝ (Set.range (fun i => e (idx i)))
    have hex : ∃ j, e j ∉ S := by
      by_contra! hall
      have hmem : ∀ x ∈ segmentSum t e, x - t ∈ S := by
        rintro x ⟨c, _, rfl⟩
        rw [add_sub_cancel_left]
        exact S.sum_mem fun i _ => S.smul_mem _ (hall i)
      have htop : S = ⊤ := by
        apply span_top_of_interior hp
        intro x hx y hy
        have h := S.sub_mem (hmem x hx) (hmem y hy)
        simpa only [sub_sub_sub_cancel_right] using h
      have hspan : ⊤ ≤ Submodule.span ℝ (Set.range (fun i => e (idx i))) := by
        change ⊤ ≤ S
        rw [htop]
      let b := Module.Basis.mk hidx hspan
      have heq : n = m := by
        simpa using Module.finrank_eq_card_basis b
      omega
    obtain ⟨j, hj⟩ := hex
    refine ⟨Fin.cons j idx, ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_succ] at hc
    simp only [Fin.cons_zero, Fin.cons_succ] at hc
    have hrest : (∑ i : Fin m, c i.succ • e (idx i)) ∈ S := by
      apply S.sum_mem
      intro i _
      exact S.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
    have hzero : c 0 = 0 := by
      by_contra hne
      have hfirst : c 0 • e j ∈ S := by
        rw [eq_neg_of_add_eq_zero_left hc]
        exact S.neg_mem hrest
      apply hj
      simpa [smul_smul, hne] using S.smul_mem (c 0)⁻¹ hfirst
    rw [hzero, zero_smul, zero_add] at hc
    have hr := Fintype.linearIndependent_iff.mp hidx (fun i => c i.succ) hc
    intro i
    exact Fin.cases hzero hr i

private lemma generator_chart {n k : ℕ}
    (t : Fin n → ℝ) (e : Fin k → (Fin n → ℝ))
    (hp : (interior (segmentSum t e)).Nonempty) :
    ∃ (idx : Fin n → Fin k) (A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)),
      Function.Injective idx ∧
      ∀ c : Fin n → ℝ, A (∑ i, c i • e (idx i)) = c := by
  obtain ⟨idx, hidx⟩ := generator_subfamily t e hp n le_rfl
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun c => ∑ i, c i • e (idx i)
      map_add' := by
        intro a b
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro a b
        simp [Finset.smul_sum, smul_smul] }
  have hinj : Function.Injective L := by
    intro a b hab
    have hz : L (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have he := Fintype.linearIndependent_iff.mp hidx (a - b) hz
    funext i
    exact sub_eq_zero.mp (he i)
  have hsurj : Function.Surjective L :=
    LinearMap.injective_iff_surjective.mp hinj
  let A := (LinearEquiv.ofBijective L ⟨hinj, hsurj⟩).symm
  refine ⟨idx, A, ?_, ?_⟩
  · intro i j hij
    exact hidx.injective (congrArg e hij)
  · intro c
    exact A.apply_symm_apply c

private noncomputable def unused {n k : ℕ} (idx : Fin n → Fin k) :
    Finset (Fin k) :=
  Finset.univ \ Finset.univ.image idx

private lemma unused_iff {n k : ℕ} (idx : Fin n → Fin k) (j : Fin k) :
    j ∈ unused idx ↔ ∀ i, idx i ≠ j := by
  simp [unused]

private lemma chart_sum {n k : ℕ}
    (t : Fin n → ℝ) (e : Fin k → (Fin n → ℝ))
    (idx : Fin n → Fin k) (hi : Function.Injective idx)
    (A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (hA : ∀ b : Fin n → ℝ, A (∑ i, b i • e (idx i)) = b)
    (c : Fin k → ℝ) :
    A (t + ∑ j, c j • e j) =
      (A t + ∑ j ∈ unused idx, A (c j • e j)) + (fun i => c (idx i)) := by
  have hsub : Finset.univ.image idx ⊆ (Finset.univ : Finset (Fin k)) :=
    Finset.subset_univ _
  have hsum :
      (∑ j ∈ Finset.univ.image idx, A (c j • e j)) =
        (fun i => c (idx i)) := by
    rw [Finset.sum_image hi.injOn, ← map_sum]
    exact hA (fun i => c (idx i))
  rw [map_add, map_sum, ← Finset.sum_sdiff hsub, hsum]
  simp only [unused, add_assoc]

private lemma chart_box {n k : ℕ}
    (t : Fin n → ℝ) (e : Fin k → (Fin n → ℝ))
    (idx : Fin n → Fin k) (hi : Function.Injective idx)
    (A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (hA : ∀ b : Fin n → ℝ, A (∑ i, b i • e (idx i)) = b)
    (c : Fin k → ℝ) (hc : ∀ j, c j ∈ Set.Icc (0 : ℝ) 1)
    (b : Fin n → ℝ) (hb : b ∈ unitCube n) :
    (A t + ∑ j ∈ unused idx, A (c j • e j)) + b ∈
      A '' segmentSum t e := by
  let d : Fin k → ℝ := fun j =>
    if h : ∃ i, idx i = j then b h.choose else c j
  have hd : ∀ j, d j ∈ Set.Icc (0 : ℝ) 1 := by
    intro j
    unfold d
    split
    · exact hb _
    · exact hc j
  have hdi : (fun i => d (idx i)) = b := by
    funext i
    have h : ∃ l, idx l = idx i := ⟨i, rfl⟩
    simp only [d, dif_pos h]
    rw [hi h.choose_spec]
  have hdu : ∀ j ∈ unused idx, d j = c j := by
    intro j hj
    have hn : ¬ ∃ i, idx i = j := by
      rintro ⟨i, he⟩
      exact (unused_iff idx j).mp hj i he
    simp [d, hn]
  refine ⟨t + ∑ j, d j • e j, ⟨d, hd, rfl⟩, ?_⟩
  rw [chart_sum t e idx hi A hA, hdi]
  have hsum :
      (∑ j ∈ unused idx, A (d j • e j)) =
        ∑ j ∈ unused idx, A (c j • e j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hdu j hj]
  rw [hsum]

private lemma extra_generator {n k : ℕ}
    (t : Fin n → ℝ) (e : Fin k → (Fin n → ℝ))
    (hne : ∀ i, e i ≠ 0)
    (hnpar : ∀ i j, i ≠ j → ∀ r : ℝ, e i ≠ r • e j)
    (hnp : ¬ IsParallelotope (segmentSum t e))
    (idx : Fin n → Fin k) (hi : Function.Injective idx)
    (A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (hA : ∀ b : Fin n → ℝ, A (∑ i, b i • e (idx i)) = b) :
    ∃ j ∈ unused idx, ∃ p q : Fin n,
      p ≠ q ∧ A (e j) p ≠ 0 ∧ A (e j) q ≠ 0 := by
  have hu : (unused idx).Nonempty := by
    by_contra h
    have he : unused idx = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    apply hnp
    let f : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ) :=
      (AffineEquiv.vaddConst ℝ (A t)).trans A.symm.toAffineEquiv
    have hf : ∀ b, A (f b) = A t + b := by
      intro b
      change A (A.symm (b + A t)) = A t + b
      rw [A.apply_symm_apply, add_comm]
    refine ⟨f, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨b, hb, rfl⟩
      have hm := chart_box t e idx hi A hA (fun _ => 0) (by simp) b hb
      rw [he, Finset.sum_empty, add_zero, ← hf] at hm
      obtain ⟨x, hx, hxf⟩ := hm
      rwa [← A.injective hxf]
    · rintro _ ⟨c, hc, rfl⟩
      refine ⟨fun i => c (idx i), fun i => hc (idx i), ?_⟩
      apply A.injective
      rw [hf, chart_sum t e idx hi A hA, he, Finset.sum_empty, add_zero]
  obtain ⟨j, hj⟩ := hu
  have hg : A (e j) ≠ 0 := by
    intro h
    apply hne j
    apply A.injective
    simpa using h
  have hp : ∃ p, A (e j) p ≠ 0 := by
    by_contra! h
    exact hg (funext h)
  obtain ⟨p, hp⟩ := hp
  have hq : ∃ q, p ≠ q ∧ A (e j) q ≠ 0 := by
    by_contra! h
    let b : Fin n → ℝ := fun i => if i = p then A (e j) p else 0
    have hb : A (e j) = b := by
      funext i
      by_cases hip : i = p
      · subst i
        simp [b]
      · simp [b, hip, h i (Ne.symm hip)]
    have he : e j = A (e j) p • e (idx p) := by
      have hs : (∑ i, b i • e (idx i)) = A (e j) p • e (idx p) := by
        simp [b, ite_smul]
      apply A.injective
      rw [← hs, hA, hb]
    exact hnpar j (idx p) (Ne.symm ((unused_iff idx j).mp hj p)) _ he
  obtain ⟨q, hpq, hq⟩ := hq
  exact ⟨j, hj, p, q, hpq, hp, hq⟩

private lemma chart_tile {n k : ℕ}
    (t : Fin n → ℝ) (e : Fin k → (Fin n → ℝ))
    (idx : Fin n → Fin k) (hi : Function.Injective idx)
    (A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (hA : ∀ b : Fin n → ℝ, A (∑ i, b i • e (idx i)) = b)
    (j : Fin k) (hj : j ∈ unused idx)
    {x : Fin n → ℝ} (hx : x ∈ A '' segmentSum t e) :
    ∃ (z : Fin n → ℝ) (c : ℝ) (b : Fin n → ℝ),
      c ∈ Set.Icc (0 : ℝ) 1 ∧ b ∈ unitCube n ∧
      x = z + c • A (e j) + b ∧
      ∀ d ∈ Set.Icc (0 : ℝ) 1, ∀ a ∈ unitCube n,
        z + d • A (e j) + a ∈ A '' segmentSum t e := by
  obtain ⟨y, ⟨c, hc, rfl⟩, rfl⟩ := hx
  let z := A t + ∑ l ∈ (unused idx).erase j, A (c l • e l)
  refine ⟨z, c j, fun i => c (idx i), hc j, fun i => hc (idx i), ?_, ?_⟩
  · rw [chart_sum t e idx hi A hA, ← Finset.sum_erase_add _ _ hj]
    simp only [z, map_smul, add_assoc]
  · intro d hd a ha
    let c' := Function.update c j d
    have hc' : ∀ l, c' l ∈ Set.Icc (0 : ℝ) 1 := by
      intro l
      by_cases hl : l = j
      · subst l
        simpa [c'] using hd
      · simpa [c', hl] using hc l
    have he :
        (∑ l ∈ (unused idx).erase j, A (c' l • e l)) =
        ∑ l ∈ (unused idx).erase j, A (c l • e l) := by
      apply Finset.sum_congr rfl
      intro l hl
      have hlj := (Finset.mem_erase.mp hl).1
      simp [c', hlj]
    have hm := chart_box t e idx hi A hA c' hc' a ha
    rw [← Finset.sum_erase_add _ _ hj, he] at hm
    simpa only [z, c', Function.update_self, map_smul, add_assoc] using hm

private noncomputable def tiltedLamp {n : ℕ}
    (τ : Fin n → Bool) (g : Fin n → ℝ) (σ : Fin n → Bool) :
    Fin n → ℝ :=
  fun i =>
    let a := if σ i = τ i ∨ g i = 0 then |g i| + 1 else |g i| / 2
    if σ i then a else -a

private lemma tiltedLamp_inward {n : ℕ}
    (τ : Fin n → Bool) (g : Fin n → ℝ) (σ : Fin n → Bool) :
    Inward σ (tiltedLamp τ g σ) := by
  intro i
  have ha : 0 < (if σ i = τ i ∨ g i = 0 then |g i| + 1 else |g i| / 2) := by
    split
    · positivity
    · rename_i h
      have hg : g i ≠ 0 := fun he => h (Or.inr he)
      exact half_pos (abs_pos.mpr hg)
  cases hs : σ i <;> simp [tiltedLamp, hs] at ha ⊢ <;> linarith

private lemma flipped_lamp {n : ℕ}
    (τ : Fin n → Bool) (g : Fin n → ℝ)
    (i : Fin n) (r : ℝ) (hr : |r| = 1)
    (hi : if τ i then r * g i < 0 else 0 < r * g i) :
    ∃ σ : Fin n → Bool, σ ≠ τ ∧
      Inward τ (tiltedLamp τ g σ - r • g) := by
  let σ := Function.update τ i (!τ i)
  have hne : σ ≠ τ := by
    intro he
    have h := congrFun he i
    cases ht : τ i <;> simp [σ, ht] at h
  refine ⟨σ, hne, ?_⟩
  intro j
  have hab : |r * g j| = |g j| := by rw [abs_mul, hr, one_mul]
  by_cases hji : j = i
  · subst j
    have hg : g i ≠ 0 := by
      intro he
      rw [he, mul_zero] at hi
      split at hi <;> linarith
    cases ht : τ i
    · have hp : 0 < r * g i := by simpa [ht] using hi
      rw [abs_of_pos hp] at hab
      simp [tiltedLamp, σ, ht, hg]
      linarith
    · have hm : r * g i < 0 := by simpa [ht] using hi
      rw [abs_of_neg hm] at hab
      simp [tiltedLamp, σ, ht, hg]
      linarith
  · have h₁ := le_abs_self (r * g j)
    have h₂ := neg_le_abs (r * g j)
    rw [hab] at h₁ h₂
    cases ht : τ j <;> simp [tiltedLamp, σ, hji, ht] <;> linarith

private lemma tile_move {n : ℕ} {P : Set (Fin n → ℝ)}
    {z g b v : Fin n → ℝ} {c r : ℝ}
    (hb : b ∈ unitCube n)
    (htile : ∀ d ∈ Set.Icc (0 : ℝ) 1, ∀ a ∈ unitCube n,
      z + d • g + a ∈ P)
    (hne : v ≠ 0)
    (hin : Inward (cubeBits b) (v - r • g))
    (hc : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), c + s * r ∈ Set.Icc (0 : ℝ) 1) :
    Illuminates P v (z + c • g + b) := by
  obtain ⟨s, hs, hsc, hsb⟩ :=
    (positive_small.and (hc.and (cube_move_eventually hb hin))).exists
  let w := z + (c + s * r) • g
  let O : Set (Fin n → ℝ) := {y | y - w ∈ interior (unitCube n)}
  have hopen : IsOpen O := by
    exact isOpen_interior.preimage (continuous_id.sub continuous_const)
  have hsub : O ⊆ P := by
    intro y hy
    have hm := htile _ hsc (y - w) (interior_subset hy)
    change w + (y - w) ∈ P at hm
    rwa [add_sub_cancel] at hm
  refine ⟨hne, s, hs, interior_maximal hsub hopen ?_⟩
  change z + c • g + b + s • v - w ∈ interior (unitCube n)
  have he : z + c • g + b + s • v - w = b + s • (v - r • g) := by
    dsimp [w]
    module
  rw [he]
  exact hsb

private lemma tile_cover {n : ℕ} (hn : 1 ≤ n)
    {P : Set (Fin n → ℝ)} (g : Fin n → ℝ)
    (p q : Fin n) (hpq : p ≠ q) (hp : g p ≠ 0) (hq : g q ≠ 0)
    (htiles : ∀ x ∈ P, ∃ (z : Fin n → ℝ) (c : ℝ) (b : Fin n → ℝ),
      c ∈ Set.Icc (0 : ℝ) 1 ∧ b ∈ unitCube n ∧
      x = z + c • g + b ∧
      ∀ d ∈ Set.Icc (0 : ℝ) 1, ∀ a ∈ unitCube n,
        z + d • g + a ∈ P) :
    ∃ U : Finset (Fin n → ℝ), U.card < 2 ^ n ∧ IlluminatesSet P U P := by
  let τ : Fin n → Bool := fun i =>
    if i = p then decide (g p < 0) else decide (0 < g i)
  let D := (Finset.univ : Finset (Fin n → Bool)).erase τ
  let U := D.image (tiltedLamp τ g)
  have hmem (σ : Fin n → Bool) (hσ : σ ≠ τ) : tiltedLamp τ g σ ∈ U := by
    exact Finset.mem_image.mpr
      ⟨σ, Finset.mem_erase.mpr ⟨hσ, Finset.mem_univ _⟩, rfl⟩
  refine ⟨U, ?_, ?_⟩
  · have hd : D.card < (Finset.univ : Finset (Fin n → Bool)).card :=
      Finset.card_erase_lt_of_mem (Finset.mem_univ τ)
    exact lt_of_le_of_lt Finset.card_image_le (by simpa [Fintype.card_fun] using hd)
  · intro x hx
    obtain ⟨z, c, b, hc, hb, rfl, ht⟩ := htiles x hx
    by_cases hbits : cubeBits b = τ
    · by_cases hclt : c < 1
      · have hip : if τ p then (1 : ℝ) * g p < 0 else 0 < (1 : ℝ) * g p := by
          by_cases hgp : g p < 0
          · simp [τ, hgp]
          · have hpos : 0 < g p := lt_of_le_of_ne (le_of_not_gt hgp) (Ne.symm hp)
            simp [τ, hgp, hpos]
        obtain ⟨σ, hσ, hin⟩ := flipped_lamp τ g p 1 (by simp) hip
        have hstay : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
            c + s * 1 ∈ Set.Icc (0 : ℝ) 1 := by
          have hu : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), c + s * 1 < 1 :=
            (small_linear_limit c 1).eventually (gt_mem_nhds hclt)
          filter_upwards [positive_small, hu] with s hs hu'
          exact ⟨by linarith [hc.1], hu'.le⟩
        refine ⟨_, hmem σ hσ, tile_move hb ht
          (inward_ne_zero hn (tiltedLamp_inward τ g σ)) ?_ hstay⟩
        rwa [hbits]
      · have hcpos : 0 < c := by linarith
        have hiq : if τ q then (-1 : ℝ) * g q < 0 else 0 < (-1 : ℝ) * g q := by
          by_cases hgq : 0 < g q
          · simp [τ, Ne.symm hpq, hgq]
          · have hneg : g q < 0 := lt_of_le_of_ne (le_of_not_gt hgq) hq
            simp [τ, Ne.symm hpq, hgq, hneg]
        obtain ⟨σ, hσ, hin⟩ := flipped_lamp τ g q (-1) (by simp) hiq
        have hstay : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
            c + s * (-1) ∈ Set.Icc (0 : ℝ) 1 := by
          have hl : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), 0 < c + s * (-1) :=
            (small_linear_limit c (-1)).eventually (lt_mem_nhds hcpos)
          filter_upwards [positive_small, hl] with s hs hl'
          exact ⟨hl'.le, by linarith [hc.2]⟩
        refine ⟨_, hmem σ hσ, tile_move hb ht
          (inward_ne_zero hn (tiltedLamp_inward τ g σ)) ?_ hstay⟩
        rwa [hbits]
    · have hin := tiltedLamp_inward τ g (cubeBits b)
      have hstay : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
          c + s * 0 ∈ Set.Icc (0 : ℝ) 1 := by
        simp [hc]
      refine ⟨_, hmem _ hbits, tile_move hb ht (inward_ne_zero hn hin) ?_ hstay⟩
      simpa using hin

private lemma closed_polytope {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsPolytope P) : IsClosed P := by
  obtain ⟨S, rfl⟩ := hP
  exact (S.finite_toSet.isCompact_convexHull ℝ).isClosed

/-- Every nonparallelotope full-dimensional zonotope `P ⊂ ℝ^n` (`n ≥ 1`) satisfies
`I(P) ≤ 2^n - 1`. -/
theorem nonparallelotope_zonotope_illuminationNumber {n : ℕ} (hn : 1 ≤ n)
    {P : Set (Fin n → ℝ)} (hP : IsFullDimPolytope P)
    (hzono : IsZonotope P) (hnp : ¬ IsParallelotope P) :
    illuminationNumber P < 2 ^ n := by
  obtain ⟨k, t, e, hne, hnpar, rfl⟩ := hzono
  obtain ⟨idx, A, hi, hA⟩ := generator_chart t e hP.2
  obtain ⟨j, hj, p, q, hpq, hp, hq⟩ :=
    extra_generator t e hne hnpar hnp idx hi A hA
  let Q := A '' segmentSum t e
  have ht : ∀ x ∈ Q, ∃ (z : Fin n → ℝ) (c : ℝ) (b : Fin n → ℝ),
      c ∈ Set.Icc (0 : ℝ) 1 ∧ b ∈ unitCube n ∧
      x = z + c • A (e j) + b ∧
      ∀ d ∈ Set.Icc (0 : ℝ) 1, ∀ a ∈ unitCube n,
        z + d • A (e j) + a ∈ Q := by
    intro x hx
    exact chart_tile t e idx hi A hA j hj hx
  obtain ⟨U, hcard, hcover⟩ := tile_cover hn (A (e j)) p q hpq hp hq ht
  have hQ : IsClosed Q := by
    have he : Q = A.symm ⁻¹' segmentSum t e := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa using hy
      · intro hx
        exact ⟨A.symm x, hx, A.apply_symm_apply x⟩
    rw [he]
    exact (closed_polytope hP.1).preimage
      A.symm.toLinearMap.continuous_of_finiteDimensional
  have hf : IlluminatesSet Q U (frontier Q) := by
    intro x hx
    have hm := hx.1
    rw [hQ.closure_eq] at hm
    exact hcover x hm
  have hbound : illuminationNumber Q < 2 ^ n :=
    lt_of_le_of_lt (illumination_le_of_cover le_rfl hf) hcard
  have heq : illuminationNumber Q = illuminationNumber (segmentSum t e) :=
    affine_illumination A.toAffineEquiv _
  rwa [heq] at hbound

/-- Normalized slack condition of Lemma 2.4 on a facet `B`: `t_B` takes either at most `3`
values on `vert(P)`, or `4` values `0 < a < b < 1` with `b ≥ 1/2`. -/
def HasAtMostFourHeightsHalf {n : ℕ} (P B : Set (Fin n → ℝ)) : Prop :=
  ∀ tB : (Fin n → ℝ) →ᵃ[ℝ] ℝ, IsNormalizedFacetSlack P tB → {x ∈ P | tB x = 0} = B →
    (tB '' (P.extremePoints ℝ)).ncard ≤ 3 ∨
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧ (1 : ℝ) / 2 ≤ b ∧
      tB '' (P.extremePoints ℝ) ⊆ {0, a, b, 1}

private def LocalFour {n : ℕ} (P : Set (Fin n → ℝ)) : Prop :=
  ∀ B : Set (Fin n → ℝ), IsFacet P B →
    (∃ F : Set (Fin n → ℝ), IsTwoFace P F ∧ F ⊆ B ∧ ¬ IsParallelogram F) →
    HasAtMostFourHeightsHalf P B

private def SharpBound {n : ℕ} (P : Set (Fin n → ℝ)) : Prop :=
  illuminationNumber P ≤ 2 ^ n ∧
    (illuminationNumber P = 2 ^ n ↔ IsParallelotope P)

private lemma sharp_of_strict {n : ℕ} {P : Set (Fin n → ℝ)}
    (hnp : ¬ IsParallelotope P) (h : illuminationNumber P < 2 ^ n) :
    SharpBound P := by
  exact ⟨h.le, fun he => (h.ne he).elim, fun hp => (hnp hp).elim⟩

private lemma parallelogram_symmetric {n : ℕ} {F : Set (Fin n → ℝ)}
    (hF : IsParallelogram F) : IsCentrallySymmetric F := by
  obtain ⟨_, e, _, he⟩ := hF
  let c : Fin (affineDim F) → ℝ := fun _ => 1 / 2
  have hmap (x v : Fin (affineDim F) → ℝ) :
      e (x + v) = e x + e.linear v := by
    rw [add_comm x v, add_comm (e x)]
    change e (v +ᵥ x) = e.linear v +ᵥ e x
    rw [AffineMap.map_vadd]
  have hsym : ∀ x ∈ F, (2 : ℝ) • e c - x ∈ F := by
    intro x hx
    have hx' := he.symm.subset hx
    apply he.subset
    obtain ⟨y, hy, rfl⟩ := hx'
    refine ⟨c + (c - y), ?_, ?_⟩
    · intro i
      have hi := hy i
      change 0 ≤ y i ∧ y i ≤ 1 at hi
      simp only [Pi.add_apply, Pi.sub_apply, c, Set.mem_Icc]
      constructor <;> linarith
    · have h₁ := hmap y (c - y)
      rw [add_sub_cancel] at h₁
      rw [hmap, two_smul ℝ]
      have h₂ : e.linear (c - y) = e c - e y := by
        rw [h₁, add_sub_cancel_left]
      rw [h₂]
      abel
  refine ⟨e c, fun x => ⟨?_, hsym x⟩⟩
  intro hx
  have h := hsym _ hx
  simpa only [sub_sub_cancel] using h

private lemma bad_face_of_not_zonotope {n : ℕ} (hn : 1 ≤ n)
    {P : Set (Fin n → ℝ)} (hP : IsFullDimPolytope P)
    (hz : ¬ IsZonotope P) :
    ∃ F, IsTwoFace P F ∧ ¬ IsParallelogram F := by
  by_contra! h
  apply hz
  apply lemma_2_1_a hn hP
  intro F hF
  exact parallelogram_symmetric (h F hF)

private lemma face_dim_le {n : ℕ} (F : Set (Fin n → ℝ)) :
    affineDim F ≤ n := by
  simpa [affineDim] using (vectorSpan ℝ F).finrank_le

private lemma slack_diff {n : ℕ}
    (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ) (x y : Fin n → ℝ) :
    g.linear (x - y) = g x - g y := by
  have he : g ((x - y) + y) = g.linear (x - y) + g y := by
    change g ((x - y) +ᵥ y) = g.linear (x - y) +ᵥ g y
    rw [AffineMap.map_vadd]
  rw [sub_add_cancel] at he
  exact eq_sub_of_add_eq he.symm

private lemma slack_span_ker {n : ℕ}
    {G : Set (Fin n → ℝ)} (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ)
    (hg : ∀ x ∈ G, g x = 0) :
    vectorSpan ℝ G ≤ LinearMap.ker g.linear := by
  change Submodule.span ℝ (G -ᵥ G) ≤ LinearMap.ker g.linear
  apply Submodule.span_le.mpr
  rintro _ ⟨x, hx, y, hy, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  change g.linear (x - y) = 0
  rw [slack_diff, hg x hx, hg y hy, sub_self]

private lemma slack_nonneg_hull {n : ℕ}
    {S : Set (Fin n → ℝ)} (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ)
    (hg : ∀ x ∈ S, 0 ≤ g x) :
    ∀ x ∈ convexHull ℝ S, 0 ≤ g x := by
  have hcv : Convex ℝ {x | 0 ≤ g x} := by
    intro x hx y hy a b ha hb hab
    change 0 ≤ g x at hx
    change 0 ≤ g y at hy
    change 0 ≤ g (a • x + b • y)
    have he : a • x + b • y = a • (x - y) + y := by
      have hb' : b = 1 - a := by linarith
      rw [hb']
      module
    have hm : g (a • (x - y) + y) = g.linear (a • (x - y)) + g y := by
      change g (a • (x - y) +ᵥ y) = g.linear (a • (x - y)) +ᵥ g y
      rw [AffineMap.map_vadd]
    rw [he, hm, map_smul, slack_diff, smul_eq_mul]
    have hb' : b = 1 - a := by linarith
    have hxy := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
    rw [hb'] at hxy
    linarith
  exact fun _ hx => convexHull_min (fun x hx => hg x hx) hcv hx

private lemma annihilator_with_vector {n : ℕ}
    (S : Submodule ℝ (Fin n → ℝ)) (w : Fin n → ℝ)
    (hd : Module.finrank ℝ S + 1 < n) :
    ∃ f : (Fin n → ℝ) →ₗ[ℝ] ℝ,
      f ≠ 0 ∧ (∀ z ∈ S, f z = 0) ∧ f w = 0 := by
  let b := Module.finBasis ℝ S
  let L : (Fin n → ℝ) →ₗ[ℝ]
      ((Fin (Module.finrank ℝ S) → ℝ) × ℝ) :=
    { toFun := fun v =>
        ((fun i => ∑ j, v j * (b i).val j), ∑ j, v j * w j)
      map_add' := by
        intro x y
        apply Prod.ext
        · funext i
          simp [add_mul, Finset.sum_add_distrib]
        · simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro a x
        apply Prod.ext
        · funext i
          simp [Finset.mul_sum, mul_assoc]
        · simp [Finset.mul_sum, mul_assoc] }
  have hex : ∃ u, L u = 0 ∧ u ≠ 0 := by
    by_contra! h
    have hi : Function.Injective L := by
      intro x y hxy
      apply sub_eq_zero.mp
      exact h (x - y) (by rw [map_sub, hxy, sub_self])
    have hle := LinearMap.finrank_le_finrank_of_injective hi
    simp [Module.finrank_prod] at hle
    omega
  obtain ⟨u, hu, hne⟩ := hex
  let f : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => ∑ j, u j * v j
      map_add' := by
        intro x y
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro a x
        simp [Finset.mul_sum, mul_left_comm] }
  have hf : f.comp S.subtype = 0 := by
    apply b.ext
    intro i
    exact congrFun (congrArg Prod.fst hu) i
  refine ⟨f, ?_, ?_, congrArg Prod.snd hu⟩
  · intro he
    apply hne
    funext i
    have hz : f (fun j => if j = i then 1 else 0) = 0 := by
      rw [he]
      rfl
    change (∑ j, u j * (if j = i then (1 : ℝ) else 0)) = 0 at hz
    simpa [mul_ite] using hz
  · intro z hz
    have he := LinearMap.congr_fun hf (⟨z, hz⟩ : S)
    exact he

private lemma slack_tilt {n : ℕ}
    {P : Set (Fin n → ℝ)} (hP : IsPolytope P)
    (g h : (Fin n → ℝ) →ᵃ[ℝ] ℝ)
    (hg : ∀ x ∈ P, 0 ≤ g x)
    (hz : ∀ x ∈ P, g x = 0 → h x = 0)
    (hp : ∃ x ∈ P, 0 < h x) :
    ∃ r : ℝ, 0 < r ∧
      (∀ x ∈ P, 0 ≤ g x - r * h x) ∧
      ∃ x ∈ P, 0 < g x ∧ g x - r * h x = 0 := by
  obtain ⟨S, hS⟩ := hP
  have hsub : (S : Set (Fin n → ℝ)) ⊆ P := by
    rw [hS]
    exact subset_convexHull ℝ _
  let U := S.filter fun x => 0 < h x
  have hU : U.Nonempty := by
    by_contra hne
    have hn : ∀ x ∈ (S : Set (Fin n → ℝ)), 0 ≤ (-h) x := by
      intro x hx
      change 0 ≤ -h x
      apply neg_nonneg.mpr
      by_contra! hpos
      exact hne ⟨x, Finset.mem_filter.mpr ⟨hx, hpos⟩⟩
    obtain ⟨x, hx, hpos⟩ := hp
    rw [hS] at hx
    have hh := slack_nonneg_hull (-h) hn x hx
    change 0 ≤ -h x at hh
    linarith
  obtain ⟨z, hzU, hmin⟩ :=
    Finset.exists_min_image U (fun x => g x / h x) hU
  obtain ⟨hzS, hhz⟩ := Finset.mem_filter.mp hzU
  have hzP := hsub hzS
  have hgz : 0 < g z := by
    apply lt_of_le_of_ne (hg z hzP)
    intro he
    exact hhz.ne' (hz z hzP he.symm)
  let r := g z / h z
  have hr : 0 < r := div_pos hgz hhz
  refine ⟨r, hr, ?_, z, hzP, hgz, ?_⟩
  · have hn : ∀ x ∈ (S : Set (Fin n → ℝ)), 0 ≤ (g - r • h) x := by
      intro x hx
      change 0 ≤ g x - r * h x
      by_cases hh : 0 < h x
      · have hle : r ≤ g x / h x :=
          hmin x (Finset.mem_filter.mpr ⟨hx, hh⟩)
        exact sub_nonneg.mpr ((le_div_iff₀ hh).mp hle)
      · exact sub_nonneg.mpr
          ((mul_nonpos_of_nonneg_of_nonpos hr.le (le_of_not_gt hh)).trans
            (hg x (hsub hx)))
    intro x hx
    rw [hS] at hx
    exact slack_nonneg_hull (g - r • h) hn x hx
  · unfold r
    rw [div_mul_cancel₀ _ hhz.ne', sub_self]

private lemma proper_face_dim_lt {n : ℕ}
    {P G : Set (Fin n → ℝ)} (hG : IsFace P G)
    {y : Fin n → ℝ} (hy : y ∈ P) (hny : y ∉ G) :
    affineDim G < n := by
  obtain ⟨_, ⟨x, hx⟩, g, _, he⟩ := hG
  have hg : ∀ z ∈ G, g z = 0 := by
    intro z hz
    rw [he] at hz
    exact hz.2
  have hne : vectorSpan ℝ G ≠ ⊤ := by
    intro htop
    have hm : y - x ∈ vectorSpan ℝ G := by rw [htop]; trivial
    have hz := LinearMap.mem_ker.mp (slack_span_ker g hg hm)
    rw [slack_diff, hg x hx, sub_zero] at hz
    apply hny
    rw [he]
    exact ⟨hy, hz⟩
  apply lt_of_le_of_ne (face_dim_le G)
  intro heq
  apply hne
  apply Submodule.eq_top_of_finrank_eq
  simpa [affineDim] using heq

private lemma enlarge_proper_face {n : ℕ}
    {P G : Set (Fin n → ℝ)} (hP : IsFullDimPolytope P)
    (hG : IsFace P G) {y : Fin n → ℝ}
    (hy : y ∈ P) (hny : y ∉ G) (hd : affineDim G + 1 < n) :
    ∃ B, IsFace P B ∧ G ⊆ B ∧ y ∉ B ∧ affineDim G < affineDim B := by
  obtain ⟨hsub, ⟨x, hx⟩, g, hg, he⟩ := hG
  have hgG : ∀ z ∈ G, g z = 0 := by
    intro z hz
    rw [he] at hz
    exact hz.2
  have hgy : g y ≠ 0 := by
    intro h
    apply hny
    rw [he]
    exact ⟨hy, h⟩
  obtain ⟨f, hf, hfG, hfy⟩ :=
    annihilator_with_vector (vectorSpan ℝ G) (y - x) hd
  have hex : ∃ z ∈ P, f (z - x) ≠ 0 := by
    by_contra! hall
    have htop : LinearMap.ker f = ⊤ := by
      apply span_top_of_interior hP.2
      intro u hu v hv
      rw [LinearMap.mem_ker]
      have h := congrArg₂ (fun a b : ℝ => a - b) (hall u hu) (hall v hv)
      change f (u - x) - f (v - x) = 0 - 0 at h
      rwa [← map_sub, sub_sub_sub_cancel_right, sub_zero] at h
    apply hf
    apply LinearMap.ext
    intro v
    have hv : v ∈ LinearMap.ker f := by rw [htop]; trivial
    exact LinearMap.mem_ker.mp hv
  obtain ⟨z, hz, hfz⟩ := hex
  let h : (Fin n → ℝ) →ᵃ[ℝ] ℝ :=
    f (z - x) • (f.toAffineMap - AffineMap.const ℝ _ (f x))
  have hh (v) : h v = f (z - x) * f (v - x) := by
    rw [map_sub f v x]
    rfl
  have hhG : ∀ v ∈ G, h v = 0 := by
    intro v hv
    have hm : v - x ∈ vectorSpan ℝ G := vsub_mem_vectorSpan ℝ hv hx
    rw [hh, hfG (v - x) hm, mul_zero]
  have hhy : h y = 0 := by rw [hh, hfy, mul_zero]
  have hhz : 0 < h z := by
    rw [hh]
    exact mul_self_pos.mpr hfz
  obtain ⟨r, _, hnonneg, w, hw, hgw, hwe⟩ :=
    slack_tilt hP.1 g h hg
      (fun v hv hgv => hhG v (by rw [he]; exact ⟨hv, hgv⟩))
      ⟨z, hz, hhz⟩
  let B := {v ∈ P | (g - r • h) v = 0}
  have hGB : G ⊆ B := by
    intro v hv
    refine ⟨hsub hv, ?_⟩
    change g v - r * h v = 0
    rw [hgG v hv, hhG v hv, mul_zero, sub_zero]
  have hwB : w ∈ B := ⟨hw, hwe⟩
  refine ⟨B, ⟨fun _ hv => hv.1, ⟨w, hwB⟩, g - r • h, hnonneg, rfl⟩,
    hGB, ?_, ?_⟩
  · intro hyB
    have hyzero := hyB.2
    change g y - r * h y = 0 at hyzero
    rw [hhy, mul_zero, sub_zero] at hyzero
    exact hgy hyzero
  · change Module.finrank ℝ (vectorSpan ℝ G) <
      Module.finrank ℝ (vectorSpan ℝ B)
    apply Submodule.finrank_lt_finrank_of_lt
    refine ⟨vectorSpan_mono ℝ hGB, ?_⟩
    intro hle
    have hm : w - x ∈ vectorSpan ℝ G :=
      hle (vsub_mem_vectorSpan ℝ hwB (hGB hx))
    have hzero := LinearMap.mem_ker.mp (slack_span_ker g hgG hm)
    rw [slack_diff, hgG x hx, sub_zero] at hzero
    exact hgw.ne' hzero

private lemma facet_avoiding {n : ℕ}
    {P F : Set (Fin n → ℝ)} (hP : IsFullDimPolytope P)
    (hF : IsFace P F) {y : Fin n → ℝ} (hy : y ∈ P) (hny : y ∉ F) :
    ∃ B, IsFacet P B ∧ F ⊆ B ∧ y ∉ B := by
  suffices aux : ∀ d : ℕ, ∀ G : Set (Fin n → ℝ),
      IsFace P G → F ⊆ G → y ∉ G → n ≤ affineDim G + d →
      ∃ B, IsFacet P B ∧ F ⊆ B ∧ y ∉ B by
    exact aux n F hF (Set.Subset.refl _) hny (by omega)
  intro d
  induction d with
  | zero =>
    intro G hG _ hnyG hd
    have hlt := proper_face_dim_lt hG hy hnyG
    omega
  | succ d ih =>
    intro G hG hFG hnyG hd
    have hlt := proper_face_dim_lt hG hy hnyG
    by_cases he : affineDim G + 1 = n
    · refine ⟨G, ⟨hG, ?_, ?_⟩, hFG, hnyG⟩
      · intro h
        exact hnyG (h.symm ▸ hy)
      · rw [full_affineDim hP]
        exact he
    · obtain ⟨B, hB, hGB, hnyB, hdim⟩ :=
        enlarge_proper_face hP hG hy hnyG (by omega)
      exact ih B hB (hFG.trans hGB) hnyB (by omega)

private lemma bad_facet_exists {n : ℕ} (hn : 3 ≤ n)
    {P F : Set (Fin n → ℝ)} (hP : IsFullDimPolytope P)
    (hF : IsTwoFace P F) :
    ∃ B, IsFacet P B ∧ F ⊆ B := by
  have hex : ∃ y ∈ P, y ∉ F := by
    by_contra! h
    have he : F = P := Set.Subset.antisymm hF.1.1 h
    have hd := hF.2
    rw [he, full_affineDim hP] at hd
    omega
  obtain ⟨y, hy, hny⟩ := hex
  obtain ⟨B, hB, hFB, _⟩ := facet_avoiding hP hF.1 hy hny
  exact ⟨B, hB, hFB⟩

private lemma normalized_slack_exists {n : ℕ}
    {P B : Set (Fin n → ℝ)} (hP : IsFullDimPolytope P)
    (hB : IsFacet P B) :
    ∃ t : (Fin n → ℝ) →ᵃ[ℝ] ℝ,
      IsNormalizedFacetSlack P t ∧ {x ∈ P | t x = 0} = B := by
  obtain ⟨⟨hsub, hne, g, hg, he⟩, hproper, hdim⟩ := hB
  have hcompact : IsCompact P := by
    obtain ⟨S, hS⟩ := hP.1
    rw [hS]
    exact S.finite_toSet.isCompact_convexHull ℝ
  have hcont : Continuous g := g.continuous_of_finiteDimensional
  obtain ⟨x, hx, hmax⟩ :=
    hcompact.exists_isMaxOn (hne.mono hsub) hcont.continuousOn
  have hpos : 0 < g x := by
    by_contra! h
    apply hproper
    apply Set.Subset.antisymm hsub
    intro y hy
    rw [he]
    exact ⟨hy, le_antisymm ((hmax hy).trans h) (hg y hy)⟩
  let t : (Fin n → ℝ) →ᵃ[ℝ] ℝ := (g x)⁻¹ • g
  have ht (y) : t y = (g x)⁻¹ * g y := rfl
  have hzero (y) : t y = 0 ↔ g y = 0 := by
    rw [ht, mul_eq_zero]
    simp [hpos.ne']
  have hface : {y ∈ P | t y = 0} = B := by
    rw [he]
    ext y
    simp only [Set.mem_setOf_eq, hzero]
  refine ⟨t, ⟨?_, ?_, ?_, ?_⟩, hface⟩
  · intro y hy
    rw [ht]
    refine ⟨mul_nonneg (inv_nonneg.mpr hpos.le) (hg y hy), ?_⟩
    calc
      (g x)⁻¹ * g y ≤ (g x)⁻¹ * g x :=
        mul_le_mul_of_nonneg_left (hmax hy) (inv_nonneg.mpr hpos.le)
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  · obtain ⟨y, hy⟩ := hne
    have hy' := hy
    rw [he] at hy'
    exact ⟨y, hsub hy, (hzero y).mpr hy'.2⟩
  · exact ⟨x, hx, by rw [ht, inv_mul_cancel₀ hpos.ne']⟩
  · rw [hface]
    exact ⟨⟨hsub, hne, g, hg, he⟩, hproper, hdim⟩

private lemma opposite_face {n : ℕ}
    {P : Set (Fin n → ℝ)} {t : (Fin n → ℝ) →ᵃ[ℝ] ℝ}
    (ht : IsNormalizedFacetSlack P t) :
    IsFace P {x ∈ P | t x = 1} ∧ {x ∈ P | t x = 1} ≠ P := by
  let H : (Fin n → ℝ) →ᵃ[ℝ] ℝ := AffineMap.const ℝ _ (1 : ℝ) - t
  have hH (x) : H x = 1 - t x := rfl
  refine ⟨⟨fun _ h => h.1, ?_, H, ?_, ?_⟩, ?_⟩
  · obtain ⟨x, hx, he⟩ := ht.2.2.1
    exact ⟨x, hx, he⟩
  · intro x hx
    rw [hH]
    exact sub_nonneg.mpr (ht.1 x hx).2
  · ext x
    simp only [Set.mem_setOf_eq, hH, sub_eq_zero]
    exact and_congr Iff.rfl eq_comm
  · intro he
    obtain ⟨x, hx, h0⟩ := ht.2.1
    have hx' : x ∈ {y ∈ P | t y = 1} := by rwa [he]
    linarith [hx'.2]

private lemma opposite_dim_lt {n : ℕ}
    {P : Set (Fin n → ℝ)} {t : (Fin n → ℝ) →ᵃ[ℝ] ℝ}
    (ht : IsNormalizedFacetSlack P t) :
    affineDim {x ∈ P | t x = 1} < n := by
  let C := {x ∈ P | t x = 1}
  have hdiff (x y : Fin n → ℝ) : t.linear (x - y) = t x - t y := by
    have he : t ((x - y) + y) = t.linear (x - y) + t y := by
      change t ((x - y) +ᵥ y) = t.linear (x - y) +ᵥ t y
      rw [AffineMap.map_vadd]
    rw [sub_add_cancel] at he
    exact eq_sub_of_add_eq he.symm
  have hsub : vectorSpan ℝ C ≤ LinearMap.ker t.linear := by
    change Submodule.span ℝ (C -ᵥ C) ≤ LinearMap.ker t.linear
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    change t.linear (x - y) = 0
    rw [hdiff, hx.2, hy.2, sub_self]
  have hne : vectorSpan ℝ C ≠ ⊤ := by
    intro he
    obtain ⟨x, hx, hx0⟩ := ht.2.1
    obtain ⟨y, hy, hy1⟩ := ht.2.2.1
    have hm : x - y ∈ vectorSpan ℝ C := by rw [he]; trivial
    have hz := LinearMap.mem_ker.mp (hsub hm)
    rw [hdiff, hx0, hy1] at hz
    norm_num at hz
  have hle := face_dim_le C
  change affineDim C < n
  apply lt_of_le_of_ne hle
  intro he
  apply hne
  apply Submodule.eq_top_of_finrank_eq
  simpa [affineDim] using he

private lemma polytope_vertices {n : ℕ}
    {P : Set (Fin n → ℝ)} (hP : IsPolytope P) :
    (P.extremePoints ℝ).Finite ∧ convexHull ℝ (P.extremePoints ℝ) = P := by
  obtain ⟨S, rfl⟩ := hP
  have hf : ((convexHull ℝ (S : Set (Fin n → ℝ))).extremePoints ℝ).Finite := by
    apply S.finite_toSet.subset
    apply extremePoints_convexHull_subset
  refine ⟨hf, ?_⟩
  rw [← (hf.isCompact_convexHull ℝ).isClosed.closure_eq]
  exact closure_convexHull_extremePoints
    (S.finite_toSet.isCompact_convexHull ℝ) (convex_convexHull ℝ _)

private lemma lf_affine_add {m n : ℕ}
    (f : (Fin m → ℝ) →ᵃ[ℝ] (Fin n → ℝ)) (x v : Fin m → ℝ) :
    f (x + v) = f x + f.linear v := by
  rw [add_comm x v, add_comm (f x)]
  change f (v +ᵥ x) = f.linear v +ᵥ f x
  rw [AffineMap.map_vadd]

private lemma lf_affine_diff {m n : ℕ}
    (f : (Fin m → ℝ) →ᵃ[ℝ] (Fin n → ℝ)) (x y : Fin m → ℝ) :
    f.linear (x - y) = f x - f y := by
  have h := lf_affine_add f y (x - y)
  rw [add_sub_cancel] at h
  rw [h, add_sub_cancel_left]

private lemma lf_affine_mix {m n : ℕ}
    (f : (Fin m → ℝ) →ᵃ[ℝ] (Fin n → ℝ)) (x y : Fin m → ℝ)
    {a b : ℝ} (hab : a + b = 1) :
    f (a • x + b • y) = a • f x + b • f y := by
  have hb : b = 1 - a := by linarith
  have he : a • x + b • y = y + a • (x - y) := by
    rw [hb]
    module
  rw [he, lf_affine_add, map_smul, lf_affine_diff, hb]
  module

private lemma lf_scalar_mix {n : ℕ}
    (f : (Fin n → ℝ) →ᵃ[ℝ] ℝ) (x y : Fin n → ℝ)
    {a b : ℝ} (hab : a + b = 1) :
    f (a • x + b • y) = a * f x + b * f y := by
  have hb : b = 1 - a := by linarith
  have he : a • x + b • y = a • (x - y) + y := by
    rw [hb]
    module
  have hm : f (a • (x - y) + y) = f.linear (a • (x - y)) + f y := by
    change f (a • (x - y) +ᵥ y) = f.linear (a • (x - y)) +ᵥ f y
    rw [AffineMap.map_vadd]
  rw [he, hm, map_smul, slack_diff, smul_eq_mul, hb]
  ring

private lemma lf_convex_image {m n : ℕ}
    (f : (Fin m → ℝ) →ᵃ[ℝ] (Fin n → ℝ))
    {S : Set (Fin m → ℝ)} (hS : Convex ℝ S) :
    Convex ℝ (f '' S) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  exact ⟨_, hS hx hy ha hb hab, lf_affine_mix f x y hab⟩

private lemma lf_hull_image {m n : ℕ}
    (f : (Fin m → ℝ) →ᵃ[ℝ] (Fin n → ℝ))
    (S : Set (Fin m → ℝ)) :
    convexHull ℝ (f '' S) = f '' convexHull ℝ S := by
  apply Set.Subset.antisymm
  · exact convexHull_min (Set.image_mono (subset_convexHull ℝ S))
      (lf_convex_image f (convex_convexHull ℝ S))
  · have hcv : Convex ℝ (f ⁻¹' convexHull ℝ (f '' S)) := by
      intro x hx y hy a b ha hb hab
      change f (a • x + b • y) ∈ convexHull ℝ (f '' S)
      rw [lf_affine_mix f x y hab]
      exact convex_convexHull ℝ _ hx hy ha hb hab
    have hsub : S ⊆ f ⁻¹' convexHull ℝ (f '' S) := by
      intro x hx
      exact subset_convexHull ℝ _ ⟨x, hx, rfl⟩
    rintro _ ⟨x, hx, rfl⟩
    exact convexHull_min hsub hcv hx

private lemma lf_poly_image {m n : ℕ}
    (f : (Fin m → ℝ) →ᵃ[ℝ] (Fin n → ℝ))
    {S : Set (Fin m → ℝ)} (hS : IsPolytope S) :
    IsPolytope (f '' S) := by
  obtain ⟨T, rfl⟩ := hS
  refine ⟨T.image f, ?_⟩
  rw [Finset.coe_image, lf_hull_image]

private lemma lf_poly_convex {n : ℕ}
    {S : Set (Fin n → ℝ)} (hS : IsPolytope S) :
    Convex ℝ S := by
  obtain ⟨T, rfl⟩ := hS
  exact convex_convexHull ℝ _

private lemma lf_face_hull {n : ℕ}
    {P G : Set (Fin n → ℝ)} (hP : IsPolytope P) (hG : IsFace P G) :
    convexHull ℝ (P.extremePoints ℝ ∩ G) = G := by
  obtain ⟨hsub, _, g, hg, he⟩ := hG
  have hcv := lf_poly_convex hP
  have hzero (x) (hx : x ∈ G) : g x = 0 := by
    rw [he] at hx
    exact hx.2
  have hGcv : Convex ℝ G := by
    intro x hx y hy a b ha hb hab
    rw [he]
    refine ⟨hcv (hsub hx) (hsub hy) ha hb hab, ?_⟩
    rw [lf_scalar_mix g x y hab, hzero x hx, hzero y hy]
    ring
  let H := convexHull ℝ (P.extremePoints ℝ ∩ G)
  let T := {x ∈ P | g x = 0 → x ∈ H}
  have hT : Convex ℝ T := by
    intro x hx y hy a b ha hb hab
    refine ⟨hcv hx.1 hy.1 ha hb hab, ?_⟩
    intro hz
    rw [lf_scalar_mix g x y hab] at hz
    have hxg := hg x hx.1
    have hyg := hg y hy.1
    have hx0 : a * g x = 0 := by
      nlinarith [mul_nonneg ha hxg, mul_nonneg hb hyg]
    have hy0 : b * g y = 0 := by linarith
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      have hgy : g y = 0 := by simpa [hb1] using hy0
      simpa [ha0, hb1] using hy.2 hgy
    by_cases hb0 : b = 0
    · have ha1 : a = 1 := by linarith
      have hgx : g x = 0 := by simpa [ha1] using hx0
      simpa [hb0, ha1] using hx.2 hgx
    exact convex_convexHull ℝ _ (hx.2 ((mul_eq_zero.mp hx0).resolve_left ha0))
      (hy.2 ((mul_eq_zero.mp hy0).resolve_left hb0)) ha hb hab
  have hVT : P.extremePoints ℝ ⊆ T := by
    intro x hx
    refine ⟨hx.1, fun hz => subset_convexHull ℝ _ ⟨hx, ?_⟩⟩
    rw [he]
    exact ⟨hx.1, hz⟩
  have hPT := convexHull_min hVT hT
  rw [(polytope_vertices hP).2] at hPT
  exact Set.Subset.antisymm
    (convexHull_min Set.inter_subset_right hGcv)
    (fun x hx => (hPT (hsub hx)).2 (hzero x hx))

private lemma lf_face_poly {n : ℕ}
    {P G : Set (Fin n → ℝ)} (hP : IsPolytope P) (hG : IsFace P G) :
    IsPolytope G := by
  have hf := (polytope_vertices hP).1.inter_of_left G
  refine ⟨hf.toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset, lf_face_hull hP hG]

private lemma lf_face_vertices {n : ℕ}
    {P G : Set (Fin n → ℝ)} (hP : IsPolytope P) (hG : IsFace P G) :
    G.extremePoints ℝ ⊆ P.extremePoints ℝ := by
  have he := lf_face_hull hP hG
  have h : G.extremePoints ℝ ⊆ P.extremePoints ℝ ∩ G := by
    conv_lhs => rw [← he]
    exact extremePoints_convexHull_subset
  exact h.trans Set.inter_subset_left

private lemma lf_vertices_image_subset {m n : ℕ}
    (f : (Fin m → ℝ) →ᵃ[ℝ] (Fin n → ℝ))
    {S : Set (Fin m → ℝ)} (hS : IsPolytope S) :
    (f '' S).extremePoints ℝ ⊆ f '' (S.extremePoints ℝ) := by
  have he : convexHull ℝ (f '' (S.extremePoints ℝ)) = f '' S := by
    rw [lf_hull_image, (polytope_vertices hS).2]
  conv_lhs => rw [← he]
  exact extremePoints_convexHull_subset

private lemma lf_span_map {m n : ℕ}
    (f : (Fin m → ℝ) →ᵃ[ℝ] (Fin n → ℝ))
    {S : Set (Fin m → ℝ)} {T : Set (Fin n → ℝ)}
    (h : ∀ x ∈ S, f x ∈ T) :
    ∀ v ∈ vectorSpan ℝ S, f.linear v ∈ vectorSpan ℝ T := by
  have hle : vectorSpan ℝ S ≤ (vectorSpan ℝ T).comap f.linear := by
    change Submodule.span ℝ (S -ᵥ S) ≤ _
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, y, hy, rfl⟩
    change f.linear (x - y) ∈ vectorSpan ℝ T
    rw [lf_affine_diff]
    exact vsub_mem_vectorSpan ℝ (h x hx) (h y hy)
  exact fun _ hv => hle hv

private lemma lf_dim_le {m n : ℕ}
    (f : (Fin m → ℝ) →ᵃ[ℝ] (Fin n → ℝ))
    (r : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ))
    {S : Set (Fin m → ℝ)} {T : Set (Fin n → ℝ)}
    (hf : ∀ x ∈ S, f x ∈ T)
    (hr : ∀ x ∈ S, r (f x) = x) :
    affineDim S ≤ affineDim T := by
  let L := (f.linear.comp (vectorSpan ℝ S).subtype).codRestrict
    (vectorSpan ℝ T) (fun v => lf_span_map f hf v.val v.property)
  have hfix : vectorSpan ℝ S ≤
      LinearMap.ker (r.linear.comp f.linear - LinearMap.id) := by
    change Submodule.span ℝ (S -ᵥ S) ≤ _
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    change r.linear (f.linear (x - y)) - (x - y) = 0
    rw [lf_affine_diff, lf_affine_diff, hr x hx, hr y hy, sub_self]
  have hinj : Function.Injective L := by
    intro x y he
    have hxy : f.linear x.val = f.linear y.val := congrArg Subtype.val he
    have hx := LinearMap.mem_ker.mp (hfix x.property)
    have hy := LinearMap.mem_ker.mp (hfix y.property)
    change r.linear (f.linear x.val) - x.val = 0 at hx
    change r.linear (f.linear y.val) - y.val = 0 at hy
    apply Subtype.ext
    rw [← sub_eq_zero.mp hx, ← sub_eq_zero.mp hy, hxy]
  exact LinearMap.finrank_le_finrank_of_injective hinj

private lemma lf_full_of_dim {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : IsPolytope S) (hne : S.Nonempty) (hd : affineDim S = n) :
    IsFullDimPolytope S := by
  have ht : vectorSpan ℝ S = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    simpa [affineDim] using hd
  refine ⟨hS, ?_⟩
  apply (lf_poly_convex hS).interior_nonempty_iff_affineSpan_eq_top.mpr
  obtain ⟨x, hx⟩ := hne
  apply top_unique
  intro y _
  have hv : y - x ∈ (affineSpan ℝ S).direction := by
    rw [direction_affineSpan, ht]
    trivial
  have hy : y - x + x ∈ affineSpan ℝ S :=
    AffineSubspace.vadd_mem_of_mem_direction hv (subset_affineSpan ℝ S hx)
  rwa [sub_add_cancel] at hy

private lemma lf_nested_face {n : ℕ}
    {P G : Set (Fin n → ℝ)} (hP : IsPolytope P)
    (hG : IsFace P G) (h : (Fin n → ℝ) →ᵃ[ℝ] ℝ)
    (hh : ∀ x ∈ G, 0 ≤ h x) (hne : ∃ x ∈ G, h x = 0) :
    IsFace P {x ∈ G | h x = 0} := by
  obtain ⟨hsub, _, g, hg, he⟩ := hG
  obtain ⟨S, hS⟩ := hP
  have hSP : (S : Set (Fin n → ℝ)) ⊆ P := by
    rw [hS]
    exact subset_convexHull ℝ _
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ x : ↥S, 0 ≤ g x.val + ε * h x.val := by
    rw [Filter.eventually_all]
    intro x
    have hx := hSP x.property
    rcases (hg x.val hx).eq_or_lt with hz | hp
    · have hxG : x.val ∈ G := by
        rw [he]
        exact ⟨hx, hz.symm⟩
      filter_upwards [positive_small] with ε hε
      exact add_nonneg (hg _ hx) (mul_nonneg hε.le (hh _ hxG))
    · have hm : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
          0 < g x.val + ε * h x.val :=
        (small_linear_limit _ _).eventually (lt_mem_nhds hp)
      exact hm.mono fun _ hpos => hpos.le
  obtain ⟨ε, hε, hεS⟩ := (positive_small.and hev).exists
  let f := g + ε • h
  have hf : ∀ x ∈ P, 0 ≤ f x := by
    rw [hS]
    apply slack_nonneg_hull
    intro x hx
    exact hεS ⟨x, hx⟩
  refine ⟨fun _ hx => hsub hx.1, hne, g + f, ?_, ?_⟩
  · intro x hx
    exact add_nonneg (hg x hx) (hf x hx)
  · ext x
    constructor
    · rintro ⟨hx, hhx⟩
      have hgx : g x = 0 := by
        rw [he] at hx
        exact hx.2
      refine ⟨hsub hx, ?_⟩
      change g x + (g x + ε * h x) = 0
      rw [hgx, hhx]
      ring
    · rintro ⟨hx, hz⟩
      change g x + f x = 0 at hz
      have hgx : g x = 0 := by linarith [hg x hx, hf x hx]
      have hfx : f x = 0 := by linarith
      change g x + ε * h x = 0 at hfx
      rw [hgx, zero_add] at hfx
      exact ⟨by rw [he]; exact ⟨hx, hgx⟩,
        (mul_eq_zero.mp hfx).resolve_left hε.ne'⟩

private lemma lf_chart {n : ℕ} {G : Set (Fin n → ℝ)}
    (hne : G.Nonempty) :
    ∃ (e : (Fin (affineDim G) → ℝ) →ᵃ[ℝ] (Fin n → ℝ))
      (r : (Fin n → ℝ) →ᵃ[ℝ] (Fin (affineDim G) → ℝ)),
      (∀ x, r (e x) = x) ∧
      (∀ y ∈ affineSpan ℝ G, e (r y) = y) ∧
      (∀ x, e x ∈ affineSpan ℝ G) := by
  obtain ⟨o, ho⟩ := hne
  let S := vectorSpan ℝ G
  let A : (Fin (affineDim G) → ℝ) ≃ₗ[ℝ] ↥S :=
    (Module.finBasis ℝ S).equivFun.symm
  let L := S.subtype.comp A.toLinearMap
  have hi : Function.Injective L := by
    intro x y h
    exact A.injective (Subtype.ext h)
  obtain ⟨R, hR⟩ := LinearMap.exists_leftInverse_of_injective L
    (LinearMap.ker_eq_bot.mpr hi)
  have hRL (x) : R (L x) = x := by
    first
    | exact LinearMap.congr_fun hR x
    | exact hR x
  let e := L.toAffineMap + AffineMap.const ℝ _ o
  let r := R.toAffineMap - AffineMap.const ℝ _ (R o)
  have he (x) : e x = L x + o := rfl
  have hr (y) : r y = R (y - o) := by
    rw [map_sub]
    rfl
  have ho' := subset_affineSpan ℝ G ho
  refine ⟨e, r, ?_, ?_, ?_⟩
  · intro x
    rw [hr, he, add_sub_cancel_right, hRL]
  · intro y hy
    have hm : y - o ∈ S := by
      unfold S
      rw [← direction_affineSpan]
      exact (affineSpan ℝ G).vsub_mem_direction hy ho'
    let v : ↥S := ⟨y - o, hm⟩
    have hv : L (A.symm v) = y - o := by
      change (A (A.symm v)).val = y - o
      rw [A.apply_symm_apply]
    rw [he, hr, ← hv, hRL, hv, sub_add_cancel]
  · intro x
    have hm : L x ∈ (affineSpan ℝ G).direction := by
      rw [direction_affineSpan]
      exact (A x).property
    rw [he]
    exact AffineSubspace.vadd_mem_of_mem_direction hm ho'

private lemma lf_chart_rel {m n : ℕ}
    {G : Set (Fin n → ℝ)} {Q : Set (Fin m → ℝ)}
    (hm : 1 ≤ m) (hQ : IsFullDimPolytope Q)
    (e : (Fin m → ℝ) →ᵃ[ℝ] (Fin n → ℝ))
    (r : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ))
    (hre : ∀ x, r (e x) = x)
    (her : ∀ y ∈ affineSpan ℝ G, e (r y) = y)
    (hem : ∀ x, e x ∈ affineSpan ℝ G)
    (heQ : e '' Q = G) :
    relIlluminationNumber G = illuminationNumber Q := by
  let f : (Fin m → ℝ) ≃ₜ ↥(affineSpan ℝ G) :=
    { toFun := fun x => ⟨e x, hem x⟩
      invFun := fun y => r y.val
      left_inv := hre
      right_inv := fun y => Subtype.ext (her y.val y.property)
      continuous_toFun := e.continuous_of_finiteDimensional.subtype_mk _
      continuous_invFun :=
        r.continuous_of_finiteDimensional.comp continuous_subtype_val }
  have hfQ : f '' Q = (Subtype.val ⁻¹' G : Set ↥(affineSpan ℝ G)) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact heQ.subset ⟨x, hx, rfl⟩
    · intro hy
      obtain ⟨x, hx, hxy⟩ := heQ.symm.subset hy
      exact ⟨x, hx, Subtype.ext hxy⟩
  have hfront : intrinsicFrontier ℝ G = e '' frontier Q := by
    unfold intrinsicFrontier
    rw [← hfQ, ← f.image_frontier, Set.image_image]
    rfl
  have hint : intrinsicInterior ℝ G = e '' interior Q := by
    unfold intrinsicInterior
    rw [← hfQ, ← f.image_interior, Set.image_image]
    rfl
  have hinj : Function.Injective e := Function.LeftInverse.injective hre
  have hspan : ∀ v, e.linear v ∈ vectorSpan ℝ G := by
    intro v
    have ht : vectorSpan ℝ Q = ⊤ := by
      apply span_top_of_interior hQ.2
      intro x hx y hy
      exact vsub_mem_vectorSpan ℝ hx hy
    exact lf_span_map e (S := Q) (T := G)
      (fun x hx => heQ.subset ⟨x, hx, rfl⟩) v (by rw [ht]; trivial)
  have hfrontne : (frontier Q).Nonempty := by
    obtain ⟨x, hx⟩ := hQ.2
    have hc : IsCompact Q := by
      obtain ⟨S, he⟩ := hQ.1
      rw [he]
      exact S.finite_toSet.isCompact_convexHull ℝ
    let i : Fin m := ⟨0, hm⟩
    obtain ⟨y, hy, hmax⟩ := hc.exists_isMaxOn
      ⟨x, interior_subset hx⟩ (continuous_apply i).continuousOn
    refine ⟨y, subset_closure hy, ?_⟩
    intro hyi
    let g : ℝ → (Fin m → ℝ) := fun a j => y j + a
    have hg : Continuous g := by unfold g; fun_prop
    have h0 : g 0 = y := by funext j; simp [g]
    have hev : ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), g a ∈ Q := by
      apply hg.continuousAt
      rw [h0]
      exact mem_interior_iff_mem_nhds.mp hyi
    obtain ⟨a, ha, hga⟩ :=
      (positive_small.and (hev.filter_mono nhdsWithin_le_nhds)).exists
    have hle : y i + a ≤ y i := hmax hga
    linarith
  have hne : (intrinsicFrontier ℝ G).Nonempty := by
    rw [hfront]
    exact hfrontne.image e
  unfold relIlluminationNumber illuminationNumber minLights
  rw [if_pos hne]
  apply congrArg (fun S : Set ℕ => sInf S)
  ext k
  constructor
  · rintro ⟨U, hcard, _, hcov⟩
    refine ⟨U.image r.linear, Finset.card_image_le.trans hcard, ?_⟩
    intro x hx
    have hex : e x ∈ intrinsicFrontier ℝ G := by
      rw [hfront]
      exact ⟨x, hx, rfl⟩
    obtain ⟨v, hv, s, hs, hvx⟩ := hcov _ hex
    rw [hint] at hvx
    obtain ⟨y, hy, he⟩ := hvx
    have he' : y = x + s • r.linear v := by
      calc
        y = r (e y) := (hre y).symm
        _ = _ := by rw [he, lf_affine_add, hre, map_smul]
    have hmem : x + s • r.linear v ∈ interior Q := he' ▸ hy
    refine ⟨r.linear v, Finset.mem_image.mpr ⟨v, hv, rfl⟩, ?_, s, hs, hmem⟩
    intro hz
    rw [hz, smul_zero, add_zero] at hmem
    exact hx.2 hmem
  · rintro ⟨U, hcard, hcov⟩
    refine ⟨U.image e.linear, Finset.card_image_le.trans hcard, ?_, ?_⟩
    · intro v hv
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv
      exact hspan w
    · intro y hy
      rw [hfront] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      obtain ⟨v, hv, _, s, hs, hmem⟩ := hcov x hx
      refine ⟨e.linear v, Finset.mem_image.mpr ⟨v, hv, rfl⟩, s, hs, ?_⟩
      rw [hint]
      exact ⟨_, hmem, by rw [lf_affine_add, map_smul]⟩

private lemma lf_zero_dim {n : ℕ} {G : Set (Fin n → ℝ)}
    (hne : G.Nonempty) (hd : affineDim G = 0) :
    relIlluminationNumber G = 1 := by
  obtain ⟨x, hx⟩ := hne
  have ht : vectorSpan ℝ G = ⊥ := by
    by_contra h
    have hlt := Submodule.finrank_lt_finrank_of_lt
      (show (⊥ : Submodule ℝ (Fin n → ℝ)) < vectorSpan ℝ G from
        bot_lt_iff_ne_bot.mpr h)
    unfold affineDim at hd
    omega
  have he : G = {x} := by
    ext y
    constructor
    · intro hy
      have hm : y - x ∈ vectorSpan ℝ G := vsub_mem_vectorSpan ℝ hy hx
      rw [ht, Submodule.mem_bot] at hm
      exact sub_eq_zero.mp hm
    · intro hy
      rw [Set.mem_singleton_iff.mp hy]
      exact hx
  rw [he]
  simp [relIlluminationNumber]

private lemma lf_lift_face {m n : ℕ}
    {P G : Set (Fin n → ℝ)} (hP : IsPolytope P) (hG : IsFace P G)
    {Q F : Set (Fin m → ℝ)}
    (e : (Fin m → ℝ) →ᵃ[ℝ] (Fin n → ℝ))
    (r : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ))
    (hre : ∀ x, r (e x) = x) (heQ : e '' Q = G)
    (hF : IsFace Q F) :
    IsFace P (e '' F) := by
  obtain ⟨hsub, ⟨x, hx⟩, g, hg, he⟩ := hF
  have hnon : ∀ y ∈ G, 0 ≤ (g.comp r) y := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := heQ.symm.subset hy
    change 0 ≤ g (r (e z))
    rw [hre]
    exact hg z hz
  have hzero : g x = 0 := by
    have h := hx
    rw [he] at h
    exact h.2
  have hne : ∃ y ∈ G, (g.comp r) y = 0 := by
    refine ⟨e x, heQ.subset ⟨x, hsub hx, rfl⟩, ?_⟩
    change g (r (e x)) = 0
    rw [hre, hzero]
  have heq : e '' F = {y ∈ G | (g.comp r) y = 0} := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨heQ.subset ⟨z, hsub hz, rfl⟩, ?_⟩
      change g (r (e z)) = 0
      rw [hre]
      rw [he] at hz
      exact hz.2
    · rintro ⟨hy, hz⟩
      obtain ⟨z, hzQ, rfl⟩ := heQ.symm.subset hy
      change g (r (e z)) = 0 at hz
      rw [hre] at hz
      exact ⟨z, by rw [he]; exact ⟨hzQ, hz⟩, rfl⟩
  rw [heq]
  exact lf_nested_face hP hG (g.comp r) hnon hne

private lemma lf_image_dim {m n : ℕ}
    (e : (Fin m → ℝ) →ᵃ[ℝ] (Fin n → ℝ))
    (r : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ))
    (hre : ∀ x, r (e x) = x) (F : Set (Fin m → ℝ)) :
    affineDim (e '' F) = affineDim F := by
  apply le_antisymm
  · apply lf_dim_le r e
    · rintro _ ⟨x, hx, rfl⟩
      rwa [hre]
    · rintro _ ⟨x, _, rfl⟩
      rw [hre]
  · exact lf_dim_le e r (fun x hx => ⟨x, hx, rfl⟩) (fun x _ => hre x)

private lemma lf_chart_no_triangle {m n : ℕ}
    {P G : Set (Fin n → ℝ)} (hP : IsPolytope P)
    (hnt : HasNoTriangularTwoFace P) (hG : IsFace P G)
    {Q : Set (Fin m → ℝ)} (hQ : IsPolytope Q)
    (e : (Fin m → ℝ) →ᵃ[ℝ] (Fin n → ℝ))
    (r : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ))
    (hre : ∀ x, r (e x) = x) (heQ : e '' Q = G) :
    HasNoTriangularTwoFace Q := by
  intro F hF
  have hEF : IsTwoFace P (e '' F) :=
    ⟨lf_lift_face hP hG e r hre heQ hF.1,
      (lf_image_dim e r hre F).trans hF.2⟩
  have hpoly := lf_face_poly hQ hF.1
  have hf := (polytope_vertices hpoly).1
  have hi : Function.Injective e := Function.LeftInverse.injective hre
  calc
    4 ≤ ((e '' F).extremePoints ℝ).ncard := hnt _ hEF
    _ ≤ (e '' (F.extremePoints ℝ)).ncard :=
      Set.ncard_le_ncard (lf_vertices_image_subset e hpoly) (hf.image e)
    _ = _ := Set.ncard_image_of_injective _ hi

private lemma lf_facet_proportional {m : ℕ}
    {Q : Set (Fin m → ℝ)} (hQ : IsFullDimPolytope Q)
    (g f : (Fin m → ℝ) →ᵃ[ℝ] ℝ)
    (hg : IsNormalizedFacetSlack Q g)
    (hf : ∀ x ∈ Q, g x = 0 → f x = 0)
    {y : Fin m → ℝ} (hy : y ∈ Q) (hgy : g y = 1) :
    ∀ x, f x = f y * g x := by
  let B := {x ∈ Q | g x = 0}
  obtain ⟨o, ho, hgo⟩ := hg.2.1
  have hfo := hf o ho hgo
  have hker : vectorSpan ℝ B ≤ LinearMap.ker g.linear :=
    slack_span_ker g (fun _ hx => hx.2)
  have hkerf : vectorSpan ℝ B ≤ LinearMap.ker f.linear :=
    slack_span_ker f (fun x hx => hf x hx.1 hx.2)
  have hd : affineDim B + 1 = m := by
    exact hg.2.2.2.2.2.trans (full_affineDim hQ)
  have hne : LinearMap.ker g.linear ≠ ⊤ := by
    intro ht
    have hm : y - o ∈ LinearMap.ker g.linear := by rw [ht]; trivial
    rw [LinearMap.mem_ker, slack_diff, hgy, hgo] at hm
    norm_num at hm
  have hrev : LinearMap.ker g.linear ≤ vectorSpan ℝ B := by
    by_contra h
    have hlt := Submodule.finrank_lt_finrank_of_lt
      (show vectorSpan ℝ B < LinearMap.ker g.linear from ⟨hker, h⟩)
    have hle := (LinearMap.ker g.linear).finrank_le
    have heq : Module.finrank ℝ (LinearMap.ker g.linear) =
        Module.finrank ℝ (Fin m → ℝ) := by
      unfold affineDim at hd
      simp only [Module.finrank_pi, Fintype.card_fin] at hle ⊢
      omega
    exact hne (Submodule.eq_top_of_finrank_eq heq)
  intro x
  have hm : (x - o) - g x • (y - o) ∈ LinearMap.ker g.linear := by
    rw [LinearMap.mem_ker, map_sub, map_smul, slack_diff, slack_diff,
      hgo, hgy, smul_eq_mul]
    ring
  have hz := LinearMap.mem_ker.mp (hkerf (hrev hm))
  rw [map_sub, map_smul, slack_diff, slack_diff, hfo, smul_eq_mul] at hz
  linarith

private lemma lf_scaled_heights {S T : Set ℝ} {c : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1)
    (hS : ∀ x ∈ S, x ≤ 1)
    (hsub : ∀ x ∈ S, c * x ∈ T)
    (hfin : T.Finite)
    (hT : T.ncard ≤ 3 ∨
      ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧ (1 : ℝ) / 2 ≤ b ∧
        T ⊆ {0, a, b, 1}) :
    S.ncard ≤ 3 ∨
      ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧ (1 : ℝ) / 2 ≤ b ∧
        S ⊆ {0, a, b, 1} := by
  let f : ℝ → ℝ := fun x => c * x
  have hi : Function.Injective f := by
    intro x y he
    exact mul_left_cancel₀ hc.ne' he
  have hST : f '' S ⊆ T := by
    rintro _ ⟨x, hx, rfl⟩
    exact hsub x hx
  have hcard : S.ncard = (f '' S).ncard :=
    (Set.ncard_image_of_injective S hi).symm
  rcases hT with h3 | ⟨a, b, ha, hab, hb, hhalf, ht⟩
  · left
    rw [hcard]
    exact (Set.ncard_le_ncard hST hfin).trans h3
  · rcases hc1.eq_or_lt with he | hlt
    · right
      refine ⟨a, b, ha, hab, hb, hhalf, ?_⟩
      intro x hx
      have h := ht (hsub x hx)
      simpa [he] using h
    · left
      let U : Finset ℝ := {0, a, b}
      have hU : f '' S ⊆ (U : Set ℝ) := by
        rintro _ ⟨x, hx, rfl⟩
        have h := ht (hsub x hx)
        have hlt' : c * x < 1 := by
          exact lt_of_le_of_lt
            (by simpa using mul_le_mul_of_nonneg_left (hS x hx) hc.le) hlt
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
        rcases h with h | h | h | h
        · simp [U, f, h]
        · simp [U, f, h]
        · simp [U, f, h]
        · exact (hlt'.ne h).elim
      have hUc : U.card ≤ 3 := by
        have h₁ := Finset.card_insert_le (0 : ℝ) ({a, b} : Finset ℝ)
        have h₂ := Finset.card_insert_le a ({b} : Finset ℝ)
        have h₃ : ({b} : Finset ℝ).card = 1 := Finset.card_singleton _
        unfold U
        omega
      rw [hcard]
      exact (Set.ncard_le_ncard hU U.finite_toSet).trans (by simpa using hUc)

private lemma lf_chart_local {m n : ℕ}
    {P G : Set (Fin n → ℝ)} (hP : IsFullDimPolytope P)
    (hloc : LocalFour P) (hG : IsFace P G)
    {Q : Set (Fin m → ℝ)} (hQ : IsFullDimPolytope Q)
    (e : (Fin m → ℝ) →ᵃ[ℝ] (Fin n → ℝ))
    (r : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ))
    (hre : ∀ x, r (e x) = x) (heQ : e '' Q = G) :
    LocalFour Q := by
  intro B hB hbad g hg heB
  obtain ⟨F, hF, hFB, hnot⟩ := hbad
  have hi : Function.Injective e := Function.LeftInverse.injective hre
  have hEF : IsTwoFace P (e '' F) :=
    ⟨lf_lift_face hP.1 hG e r hre heQ hF.1,
      (lf_image_dim e r hre F).trans hF.2⟩
  have hEFbad : ¬ IsParallelogram (e '' F) := by
    rintro ⟨_, hpar⟩
    apply hnot
    refine ⟨hF.2, ?_⟩
    unfold IsParallelotopeFace at hpar ⊢
    rw [lf_image_dim e r hre F] at hpar
    obtain ⟨a, ha, haF⟩ := hpar
    have hcube : ∀ x ∈ unitCube (affineDim F), e (r (a x)) = a x := by
      intro x hx
      obtain ⟨y, _, hy⟩ := haF.subset ⟨x, hx, rfl⟩
      rw [← hy, hre]
    have hfix : ∀ x, e (r (a x)) = a x := by
      let f := e.comp (r.comp a)
      have h0 : (0 : Fin (affineDim F) → ℝ) ∈ unitCube (affineDim F) := by
        intro i
        simp
      have hlin : f.linear = a.linear := by
        have ht : vectorSpan ℝ (unitCube (affineDim F)) = ⊤ := by
          apply span_top_of_interior
          · exact ⟨fun _ => 1 / 2, cube_inside (by intro i; norm_num)⟩
          · intro x hx y hy
            exact vsub_mem_vectorSpan ℝ hx hy
        have hle : vectorSpan ℝ (unitCube (affineDim F)) ≤
            LinearMap.ker (f.linear - a.linear) := by
          change Submodule.span ℝ
            (unitCube (affineDim F) -ᵥ unitCube (affineDim F)) ≤ _
          apply Submodule.span_le.mpr
          rintro _ ⟨x, hx, y, hy, rfl⟩
          rw [SetLike.mem_coe, LinearMap.mem_ker]
          change f.linear (x - y) - a.linear (x - y) = 0
          rw [lf_affine_diff, lf_affine_diff]
          change (e (r (a x)) - e (r (a y))) - (a x - a y) = 0
          rw [hcube x hx, hcube y hy, sub_self]
        apply LinearMap.ext
        intro v
        have hm : v ∈ vectorSpan ℝ (unitCube (affineDim F)) := by
          rw [ht]
          trivial
        exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hle hm))
      intro x
      have hf0 : f 0 = a 0 := hcube 0 h0
      change f x = a x
      calc
        f x = f 0 + f.linear x := by rw [← lf_affine_add, zero_add]
        _ = a x := by rw [hf0, hlin, ← lf_affine_add, zero_add]
    refine ⟨r.comp a, ?_, ?_⟩
    · intro x y hxy
      apply ha
      change r (a x) = r (a y) at hxy
      rw [← hfix x, ← hfix y, hxy]
    · have he : r '' (e '' F) = F := by
        rw [Set.image_image]
        simp [hre]
      change (fun x => r (a x)) '' unitCube (affineDim F) = F
      rw [← Set.image_image, haF, he]
  obtain ⟨y, hy, hgy⟩ := hg.2.2.1
  have hey : e y ∈ P := hG.1 (heQ.subset ⟨y, hy, rfl⟩)
  have hny : e y ∉ e '' B := by
    rintro ⟨z, hz, he⟩
    have hzy := hi he
    subst z
    rw [← heB] at hz
    linarith [hz.2]
  obtain ⟨D, hD, hBD, hnyD⟩ :=
    facet_avoiding hP (lf_lift_face hP.1 hG e r hre heQ hB.1) hey hny
  obtain ⟨t, ht, heD⟩ := normalized_slack_exists hP hD
  have hfour := hloc D hD
    ⟨e '' F, hEF, (Set.image_mono hFB).trans hBD, hEFbad⟩ t ht heD
  have hc : 0 < t (e y) := by
    apply lt_of_le_of_ne (ht.1 _ hey).1
    intro he
    apply hnyD
    rw [← heD]
    exact ⟨hey, he.symm⟩
  have hf : ∀ x ∈ Q, g x = 0 → (t.comp e) x = 0 := by
    intro x hx hz
    have hxB : x ∈ B := by rw [← heB]; exact ⟨hx, hz⟩
    have hxD := hBD (show e x ∈ e '' B from ⟨x, hxB, rfl⟩)
    rw [← heD] at hxD
    exact hxD.2
  have hprop := lf_facet_proportional hQ g (t.comp e) hg hf hy hgy
  have hrG : r '' G = Q := by
    rw [← heQ, Set.image_image]
    simp [hre]
  have hverts : ∀ x ∈ Q.extremePoints ℝ, e x ∈ P.extremePoints ℝ := by
    intro x hx
    have hsub := lf_vertices_image_subset r (lf_face_poly hP.1 hG)
    rw [hrG] at hsub
    obtain ⟨z, hz, hzx⟩ := hsub hx
    have hzG := hz.1
    obtain ⟨u, hu, heu⟩ := heQ.symm.subset hzG
    have hfix : e (r z) = z := by rw [← heu, hre]
    rw [← hzx, hfix]
    exact lf_face_vertices hP.1 hG hz
  apply lf_scaled_heights (c := t (e y)) hc (ht.1 _ hey).2
    (T := t '' (P.extremePoints ℝ))
  · rintro _ ⟨x, hx, rfl⟩
    exact (hg.1 _ hx.1).2
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨e x, hverts x hx, hprop x⟩
  · exact (polytope_vertices hP.1).1.image t
  · exact hfour

private lemma lf_cube_face_parallel {m n : ℕ}
    (e : (Fin m → ℝ) →ᵃ[ℝ] (Fin n → ℝ))
    (r : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ))
    (hre : ∀ x, r (e x) = x)
    {F : Set (Fin n → ℝ)}
    (hF : IsFace (e '' unitCube m) F) :
    IsParallelotopeFace F := by
  obtain ⟨hsub, ⟨y, hy⟩, g, hg, he⟩ := hF
  obtain ⟨x₀, hx₀, rfl⟩ := hsub hy
  let f := g.comp e
  have hf (x) (hx : x ∈ unitCube m) : 0 ≤ f x :=
    hg _ ⟨x, hx, rfl⟩
  have hf₀ : f x₀ = 0 := by
    rw [he] at hy
    exact hy.2
  let d : Fin m → Fin m → ℝ := fun i j => if j = i then 1 else 0
  let I : Set (Fin m) := {i | f.linear (d i) = 0}
  have hstep (x z : Fin m → ℝ) (hx : x ∈ unitCube m)
      (hz : z ∈ unitCube m) (hfx : f x = 0) (i : Fin m) :
      0 ≤ (z i - x i) * f.linear (d i) := by
    have hm : x + (z i - x i) • d i ∈ unitCube m := by
      intro j
      change x j + (z i - x i) * d i j ∈ Set.Icc (0 : ℝ) 1
      by_cases hji : j = i
      · subst j
        rw [show d i i = 1 by simp [d], mul_one, add_sub_cancel]
        exact hz i
      · simpa [d, hji] using hx j
    have h := slack_diff f (x + (z i - x i) • d i) x
    rw [add_sub_cancel_left, map_smul, smul_eq_mul, hfx, sub_zero] at h
    rw [h]
    exact hf _ hm
  have hfixed (x : Fin m → ℝ) (hx : x ∈ unitCube m)
      (hfx : f x = 0) (i : Fin m) (hi : i ∉ I) :
      x i = x₀ i := by
    have h₁ := hstep x₀ x hx₀ hx hf₀ i
    have h₂ := hstep x x₀ hx hx₀ hfx i
    have hp : (x i - x₀ i) * f.linear (d i) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right hi)
  have hzero (x : Fin m → ℝ) (hx : ∀ i ∉ I, x i = x₀ i) :
      f x = 0 := by
    have hd : x - x₀ = ∑ i, (x i - x₀ i) • d i := by
      funext j
      simp [Finset.sum_apply, d, mul_ite]
    have h := slack_diff f x x₀
    rw [hd, map_sum, hf₀, sub_zero] at h
    rw [← h]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ I
    · have hz : f.linear (d i) = 0 := hi
      rw [map_smul, hz, smul_zero]
    · rw [hx i hi, sub_self, zero_smul, map_zero]
  let k := Fintype.card ↥I
  let a : Fin k ≃ ↥I := (Fintype.equivFin ↥I).symm
  let L : (Fin k → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun v i => if h : i ∈ I then v (a.symm ⟨i, h⟩) else 0
      map_add' := by
        intro v w
        funext i
        by_cases hi : i ∈ I <;> simp [hi]
      map_smul' := by
        intro c v
        funext i
        by_cases hi : i ∈ I <;> simp [hi] }
  let R : (Fin m → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun x j => x (a j).val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let c : Fin m → ℝ := fun i => if i ∈ I then 0 else x₀ i
  let u := L.toAffineMap + AffineMap.const ℝ _ c
  have hu (v : Fin k → ℝ) (i : Fin m) :
      u v i = if h : i ∈ I then v (a.symm ⟨i, h⟩) else x₀ i := by
    change L v i + c i = _
    by_cases hi : i ∈ I <;> simp [L, c, hi]
  have hru (v : Fin k → ℝ) : R (u v) = v := by
    funext j
    change u v (a j).val = v j
    rw [hu, dif_pos (a j).property]
    exact congrArg v (a.symm_apply_apply j)
  have hleft : ∀ v, (R.toAffineMap.comp r) ((e.comp u) v) = v := by
    intro v
    change R (r (e (u v))) = v
    rw [hre, hru]
  have himage : (e.comp u) '' unitCube k = F := by
    rw [he]
    apply Set.Subset.antisymm
    · rintro _ ⟨v, hv, rfl⟩
      have huc : u v ∈ unitCube m := by
        intro i
        rw [hu]
        split
        · exact hv _
        · exact hx₀ i
      refine ⟨⟨u v, huc, rfl⟩, ?_⟩
      change f (u v) = 0
      apply hzero
      intro i hi
      rw [hu, dif_neg hi]
    · rintro _ ⟨⟨x, hx, rfl⟩, hfx⟩
      refine ⟨R x, fun j => hx (a j).val, ?_⟩
      change e (u (R x)) = e x
      apply congrArg e
      funext i
      rw [hu]
      split
      · change x (a (a.symm _)).val = x i
        rw [a.apply_symm_apply]
      · rename_i hi
        exact (hfixed x hx hfx i hi).symm
  have ht : vectorSpan ℝ (unitCube k) = ⊤ := by
    apply span_top_of_interior
    · exact ⟨fun _ => 1 / 2, cube_inside (by intro i; norm_num)⟩
    · intro x hx z hz
      exact vsub_mem_vectorSpan ℝ hx hz
  have hdim : affineDim F = k := by
    have h := lf_image_dim (e.comp u) (R.toAffineMap.comp r) hleft (unitCube k)
    rw [himage] at h
    calc
      affineDim F = affineDim (unitCube k) := h
      _ = Module.finrank ℝ (⊤ : Submodule ℝ (Fin k → ℝ)) :=
        congrArg (fun S : Submodule ℝ (Fin k → ℝ) => Module.finrank ℝ S) ht
      _ = k := by simp
  unfold IsParallelotopeFace
  rw [hdim]
  exact ⟨e.comp u, Function.LeftInverse.injective hleft, himage⟩

private lemma face_model {n : ℕ}
    {P G : Set (Fin n → ℝ)}
    (hP : IsFullDimPolytope P) (hnt : HasNoTriangularTwoFace P)
    (hloc : LocalFour P) (hG : IsFace P G) :
    (affineDim G = 0 ∧ relIlluminationNumber G = 1) ∨
    (1 ≤ affineDim G ∧
      ∃ Q : Set (Fin (affineDim G) → ℝ),
        IsFullDimPolytope Q ∧ HasNoTriangularTwoFace Q ∧ LocalFour Q ∧
        relIlluminationNumber G = illuminationNumber Q ∧
        (IsParallelotope Q →
          ∀ F, IsTwoFace P F → F ⊆ G → IsParallelogram F)) := by
  by_cases hd : affineDim G = 0
  · exact Or.inl ⟨hd, lf_zero_dim hG.2.1 hd⟩
  have hm : 1 ≤ affineDim G := by omega
  obtain ⟨e, r, hre, her, hem⟩ := lf_chart hG.2.1
  let Q := r '' G
  have heQ : e '' Q = G := by
    apply Set.Subset.antisymm
    · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rwa [her y (subset_affineSpan ℝ G hy)]
    · intro y hy
      exact ⟨r y, ⟨y, hy, rfl⟩, her y (subset_affineSpan ℝ G hy)⟩
  have hpoly : IsPolytope Q := lf_poly_image r (lf_face_poly hP.1 hG)
  have hdim : affineDim Q = affineDim G := by
    have h := lf_image_dim e r hre Q
    rw [heQ] at h
    exact h.symm
  have hQ : IsFullDimPolytope Q :=
    lf_full_of_dim hpoly (hG.2.1.image r) hdim
  refine Or.inr ⟨hm, Q, hQ,
    lf_chart_no_triangle hP.1 hnt hG hpoly e r hre heQ,
    lf_chart_local hP hloc hG hQ e r hre heQ,
    lf_chart_rel hm hQ e r hre her hem heQ, ?_⟩
  rintro ⟨a, ha⟩ F hF hFG
  let f := e.comp a.toAffineMap
  let s := a.symm.toAffineMap.comp r
  have hsf : ∀ x, s (f x) = x := by
    intro x
    change a.symm (r (e (a x))) = x
    rw [hre, a.symm_apply_apply]
  have hf : f '' unitCube (affineDim G) = G := by
    change (fun x => e (a x)) '' unitCube (affineDim G) = G
    rw [← Set.image_image, ha, heQ]
  have hface : IsFace G F := by
    obtain ⟨_, hne, g, hg, he⟩ := hF.1
    refine ⟨hFG, hne, g, fun x hx => hg x (hG.1 hx), ?_⟩
    ext x
    constructor
    · intro hx
      refine ⟨hFG hx, ?_⟩
      rw [he] at hx
      exact hx.2
    · rintro ⟨hx, hz⟩
      rw [he]
      exact ⟨hG.1 hx, hz⟩
  refine ⟨hF.2, lf_cube_face_parallel f s hsf ?_⟩
  rwa [hf]

private lemma four_ncard {s : Set ℝ} {a b : ℝ}
    (hs : s ⊆ {0, a, b, 1}) :
    s.ncard ≤ 4 := by
  let T : Finset ℝ := {0, a, b, 1}
  have hsub : s ⊆ (T : Set ℝ) := by
    intro x hx
    simpa [T] using hs hx
  have hT : T.card ≤ 4 := by
    have h₁ := Finset.card_insert_le (0 : ℝ) ({a, b, 1} : Finset ℝ)
    have h₂ := Finset.card_insert_le a ({b, 1} : Finset ℝ)
    have h₃ := Finset.card_insert_le b ({1} : Finset ℝ)
    have h₄ : ({1} : Finset ℝ).card = 1 := Finset.card_singleton _
    unfold T
    omega
  exact (Set.ncard_le_ncard hsub T.finite_toSet).trans (by simpa using hT)

private lemma reverse_height_data {n : ℕ}
    {P : Set (Fin n → ℝ)} {t : (Fin n → ℝ) →ᵃ[ℝ] ℝ}
    (ht : IsNormalizedFacetSlack P t)
    {a b : ℝ} (hab : a < b) (hb : b < 1)
    (hvals : t '' (P.extremePoints ℝ) ⊆ {0, a, b, 1}) :
    let H : (Fin n → ℝ) →ᵃ[ℝ] ℝ := AffineMap.const ℝ _ (1 : ℝ) - t
    ((∀ y ∈ P, 0 ≤ H y) ∧ ∃ y ∈ P, H y = 0) ∧
    (∃ y ∈ P, 0 < H y) ∧
    (H '' (P.extremePoints ℝ)).ncard ≤ 4 ∧
    (0 ≤ b → ∀ v ∈ P.extremePoints ℝ, 0 < H v → 1 - b ≤ H v) ∧
    {y ∈ P | H y = 0} = {y ∈ P | t y = 1} := by
  let H : (Fin n → ℝ) →ᵃ[ℝ] ℝ := AffineMap.const ℝ _ (1 : ℝ) - t
  have hH (y) : H y = 1 - t y := rfl
  change ((∀ y ∈ P, 0 ≤ H y) ∧ ∃ y ∈ P, H y = 0) ∧
    (∃ y ∈ P, 0 < H y) ∧
    (H '' (P.extremePoints ℝ)).ncard ≤ 4 ∧
    (0 ≤ b → ∀ v ∈ P.extremePoints ℝ, 0 < H v → 1 - b ≤ H v) ∧
    {y ∈ P | H y = 0} = {y ∈ P | t y = 1}
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro y hy
    rw [hH]
    exact sub_nonneg.mpr (ht.1 y hy).2
  · obtain ⟨y, hy, he⟩ := ht.2.2.1
    exact ⟨y, hy, by rw [hH, he, sub_self]⟩
  · obtain ⟨y, hy, he⟩ := ht.2.1
    exact ⟨y, hy, by rw [hH, he, sub_zero]; norm_num⟩
  · apply four_ncard (a := 1 - b) (b := 1 - a)
    rintro _ ⟨y, hy, rfl⟩
    have h := hvals ⟨y, hy, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
    rcases h with h | h | h | h <;> rw [hH, h] <;> simp
  · intro hb0 v hv hpos
    have h := hvals ⟨v, hv, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rw [hH] at hpos ⊢
    rcases h with h | h | h | h <;> linarith
  · ext y
    simp only [Set.mem_setOf_eq, hH, sub_eq_zero]
    exact and_congr Iff.rfl eq_comm

private lemma opposite_dim_lower {n : ℕ} (hn : 1 ≤ n)
    {P : Set (Fin n → ℝ)} (hP : IsFullDimPolytope P)
    (hnt : HasNoTriangularTwoFace P)
    {t : (Fin n → ℝ) →ᵃ[ℝ] ℝ} (ht : IsNormalizedFacetSlack P t)
    {a b : ℝ} (hab : a < b) (hb : b < 1)
    (hvals : t '' (P.extremePoints ℝ) ⊆ {0, a, b, 1}) :
    n ≤ affineDim {y ∈ P | t y = 1} + 3 := by
  let H : (Fin n → ℝ) →ᵃ[ℝ] ℝ := AffineMap.const ℝ _ (1 : ℝ) - t
  obtain ⟨hmin, hnon, hcard, _, heq⟩ :=
    reverse_height_data ht hab hb hvals
  obtain ⟨L, _, _, _, hdim, hspan⟩ :=
    lemma_2_3_b_real (m := 3) hn hP hnt H hmin hnon hcard
  change vectorSpan ℝ L ≤ vectorSpan ℝ {y ∈ P | H y = 0} at hspan
  change {y ∈ P | H y = 0} = _ at heq
  rw [heq] at hspan
  have hle : affineDim L ≤ affineDim {y ∈ P | t y = 1} :=
    Submodule.finrank_mono hspan
  omega

private lemma upper_vertex_tangent {n : ℕ} (hn : 1 ≤ n)
    {P : Set (Fin n → ℝ)} (hP : IsFullDimPolytope P)
    (hnt : HasNoTriangularTwoFace P)
    {t : (Fin n → ℝ) →ᵃ[ℝ] ℝ} (ht : IsNormalizedFacetSlack P t)
    {a b : ℝ} (hab : a < b) (hb : b < 1)
    (hvals : t '' (P.extremePoints ℝ) ⊆ {0, a, b, 1})
    {x : Fin n → ℝ} (hx : x ∈ P.extremePoints ℝ)
    (hxheight : t x = b ∨ t x = 1) :
    let C := {y ∈ P | t y = 1}
    ∃ u ∈ C, ∀ y ∈ C, y - u ∈ tangentCone P x := by
  rcases hxheight with hxb | hx1
  · let H : (Fin n → ℝ) →ᵃ[ℝ] ℝ := AffineMap.const ℝ _ (1 : ℝ) - t
    obtain ⟨hmin, hnon, _, hleast, heq⟩ :=
      reverse_height_data ht hab hb hvals
    have hxH : H x = 1 - b := by
      change 1 - t x = 1 - b
      rw [hxb]
    have hb0 : 0 ≤ b := by
      rw [← hxb]
      exact (ht.1 x hx.1).1
    obtain ⟨u, hu, _⟩ :=
      lemma_2_3_a hn hP hnt H hmin hnon (sub_pos.mpr hb) (hleast hb0) hx hxH
    change {y ∈ P | H y = 0} = _ at heq
    have hu₁ : u ∈ {y ∈ P | H y = 0} := hu.1
    have hu₂ : ∀ y ∈ {y ∈ P | H y = 0}, y - u ∈ tangentCone P x :=
      hu.2.2.2
    rw [heq] at hu₁ hu₂
    exact ⟨u, hu₁, hu₂⟩
  · refine ⟨x, ⟨hx.1, hx1⟩, ?_⟩
    intro y hy
    exact ⟨1, y, by norm_num, hy.1, by simp⟩

private lemma convex_mix_interior {n : ℕ}
    {P : Set (Fin n → ℝ)} (hP : Convex ℝ P)
    {x y : Fin n → ℝ} (hx : x ∈ P) (hy : y ∈ interior P)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : a + b = 1) :
    a • x + b • y ∈ interior P := by
  let f : (Fin n → ℝ) → (Fin n → ℝ) := fun z => b⁻¹ • (z - a • x)
  have hf : Continuous f := by
    unfold f
    fun_prop
  have hopen : IsOpen (f ⁻¹' interior P) := isOpen_interior.preimage hf
  have hsub : f ⁻¹' interior P ⊆ P := by
    intro z hz
    have hm := hP hx (interior_subset hz) ha hb.le hab
    change a • x + b • (b⁻¹ • (z - a • x)) ∈ P at hm
    rwa [smul_smul, mul_inv_cancel₀ hb.ne', one_smul, add_sub_cancel] at hm
  apply interior_maximal hsub hopen
  change b⁻¹ • (a • x + b • y - a • x) ∈ interior P
  rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hb.ne', one_smul]
  exact hy

private lemma tangent_mix {n : ℕ}
    {P : Set (Fin n → ℝ)} (hP : Convex ℝ P)
    {x v w z : Fin n → ℝ} {s t ε : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hε : 0 < ε)
    (htan : s • v - (s * ε / t) • z ∈ tangentCone P x)
    (hint : x + t • w + z ∈ interior P) :
    ∃ a : ℝ, 0 < a ∧ x + a • (v + ε • w) ∈ interior P := by
  obtain ⟨l, y, hl, hy, he⟩ := htan
  let d := s * ε / t
  have hd : 0 < d := by unfold d; positivity
  have hdt : d * t = s * ε := by
    unfold d
    exact div_mul_cancel₀ _ ht.ne'
  have hsum : 0 < l + d := add_pos_of_nonneg_of_pos hl hd
  have hc := convex_mix_interior hP hy hint
    (div_nonneg hl hsum.le) (div_pos hd hsum)
    (by rw [← add_div, div_self hsum.ne'])
  have hdir :
      s • (v + ε • w) =
        l • (y - x) + d • ((x + t • w + z) - x) := by
    change s • v - d • z = l • (y - x) at he
    rw [← he, smul_add, smul_smul, ← hdt]
    module
  refine ⟨s / (l + d), div_pos hs hsum, ?_⟩
  have heq :
      x + (s / (l + d)) • (v + ε • w) =
        (l / (l + d)) • y + (d / (l + d)) • (x + t • w + z) := by
    calc
      _ = (l + d)⁻¹ • ((l + d) • x + s • (v + ε • w)) := by
        rw [smul_add (l + d)⁻¹, inv_smul_smul₀ hsum.ne', smul_smul,
          div_eq_mul_inv, mul_comm s]
      _ = _ := by
        rw [hdir]
        simp only [div_eq_mul_inv]
        module
  rw [heq]
  exact hc

private lemma relative_move {n : ℕ}
    {C : Set (Fin n → ℝ)} {x z : Fin n → ℝ}
    (hx : x ∈ intrinsicInterior ℝ C) (hz : z ∈ vectorSpan ℝ C) :
    ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), x + a • z ∈ intrinsicInterior ℝ C := by
  obtain ⟨p, hp, rfl⟩ := hx
  let S := affineSpan ℝ C
  have hdir : z ∈ S.direction := by
    unfold S
    rw [direction_affineSpan]
    exact hz
  let f : ℝ → ↥S := fun a =>
    ⟨a • z + p.val, by
      change (a • z) +ᵥ p.val ∈ S
      exact AffineSubspace.vadd_mem_of_mem_direction
        (S.direction.smul_mem a hdir) p.property⟩
  have hf : Continuous f := by
    exact (show Continuous (fun a : ℝ => a • z + p.val) by
      fun_prop).subtype_mk _
  have hf0 : f 0 = p := by
    apply Subtype.ext
    simp [f]
  let T : Set ↥S := Subtype.val ⁻¹' C
  have hm : ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), f a ∈ interior T := by
    have ho : IsOpen (f ⁻¹' interior T) := isOpen_interior.preimage hf
    apply ho.mem_nhds
    change f 0 ∈ interior T
    rw [hf0]
    exact hp
  filter_upwards [hm] with a ha
  refine ⟨f a, ha, ?_⟩
  exact add_comm _ _

private lemma relative_lamps {n : ℕ}
    {C : Set (Fin n → ℝ)} (hpos : 0 < relIlluminationNumber C) :
    ∃ V : Finset (Fin n → ℝ), V.card ≤ relIlluminationNumber C ∧
      ∀ u ∈ C, ∃ v ∈ V, ∃ s : ℝ, 0 < s ∧
        ∀ z ∈ vectorSpan ℝ C,
          ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), u + s • v - a • z ∈ C := by
  have hex : ∃ V : Finset (Fin n → ℝ),
      V.card ≤ relIlluminationNumber C ∧ V.Nonempty ∧
      (∀ v ∈ V, v ∈ vectorSpan ℝ C) ∧
      ∀ x ∈ intrinsicFrontier ℝ C, ∃ v ∈ V, RelIlluminates C v x := by
    by_cases hn : (intrinsicFrontier ℝ C).Nonempty
    · let M : Set ℕ := {m | ∃ V : Finset (Fin n → ℝ), V.card ≤ m ∧
        (∀ v ∈ V, v ∈ vectorSpan ℝ C) ∧
        ∀ x ∈ intrinsicFrontier ℝ C, ∃ v ∈ V, RelIlluminates C v x}
      have he : relIlluminationNumber C = sInf M := by
        unfold relIlluminationNumber
        rw [if_pos hn]
      have hm : M.Nonempty := by
        by_contra h
        have hem : M = ∅ := Set.not_nonempty_iff_eq_empty.mp h
        rw [he, hem] at hpos
        simp at hpos
      obtain ⟨V, hV, hspan, hcover⟩ := Nat.sInf_mem hm
      obtain ⟨x, hx⟩ := hn
      obtain ⟨v, hv, _⟩ := hcover x hx
      exact ⟨V, by rwa [he], ⟨v, hv⟩, hspan, hcover⟩
    · refine ⟨{0}, ?_, ⟨0, by simp⟩, ?_, ?_⟩
      · rw [Finset.card_singleton]
        exact hpos
      · intro v hv
        simp only [Finset.mem_singleton] at hv
        rw [hv]
        exact Submodule.zero_mem _
      · intro x hx
        exact (hn ⟨x, hx⟩).elim
  obtain ⟨V, hV, hne, hspan, hcover⟩ := hex
  refine ⟨V, hV, ?_⟩
  intro u hu
  have hit : ∃ v ∈ V, RelIlluminates C v u := by
    by_cases hf : u ∈ intrinsicFrontier ℝ C
    · exact hcover u hf
    · have hi : u ∈ intrinsicInterior ℝ C := by
        let p : ↥(affineSpan ℝ C) := ⟨u, subset_affineSpan ℝ C hu⟩
        have hp : p ∈ (Subtype.val ⁻¹' C : Set ↥(affineSpan ℝ C)) := hu
        refine ⟨p, ?_, rfl⟩
        by_contra h
        exact hf ⟨p, ⟨subset_closure hp, h⟩, rfl⟩
      obtain ⟨v, hv⟩ := hne
      have hm := relative_move hi (hspan v hv)
      obtain ⟨s, hs, hsi⟩ :=
        (positive_small.and (hm.filter_mono nhdsWithin_le_nhds)).exists
      exact ⟨v, hv, s, hs, hsi⟩
  obtain ⟨v, hv, s, hs, hi⟩ := hit
  refine ⟨v, hv, s, hs, ?_⟩
  intro z hz
  have hm := relative_move hi ((vectorSpan ℝ C).neg_mem hz)
  filter_upwards [hm] with a ha
  rw [smul_neg, ← sub_eq_add_neg] at ha
  exact intrinsicInterior_subset ha

private lemma lf_one_dim_parallel {P : Set (Fin 1 → ℝ)}
    (hP : IsFullDimPolytope P) :
    IsParallelotope P := by
  by_contra hnp
  have hz : IsZonotope P := by
    by_contra hnz
    obtain ⟨F, hF, _⟩ := bad_face_of_not_zonotope (by decide) hP hnz
    have hd := face_dim_le F
    rw [hF.2] at hd
    omega
  obtain ⟨k, t, e, hne, hnpar, rfl⟩ := hz
  obtain ⟨idx, A, hi, hA⟩ := generator_chart t e hP.2
  obtain ⟨_, _, p, q, hpq, _, _⟩ :=
    extra_generator t e hne hnpar hnp idx hi A hA
  exact hpq (Subsingleton.elim _ _)

private lemma lf_small_dim_lamps {q : ℕ} (hq : 1 ≤ q) (hq2 : q ≤ 2)
    {S : Set (Fin q → ℝ)} (hS : IsFullDimPolytope S)
    (hnp : ¬ IsParallelotope S) :
    ∃ U : Finset (Fin q → ℝ), U.card < 2 ^ q ∧
      IlluminatesSet S U S := by
  have he : q = 2 := by
    by_contra h
    have h1 : q = 1 := by omega
    subst q
    exact hnp (lf_one_dim_parallel hS)
  subst q
  have hbound := (lemma_2_2_a hS).1 hnp
  have hne : (frontier S).Nonempty := by
    obtain ⟨x, hx⟩ := hS.2
    have hc : IsCompact S := by
      obtain ⟨T, hT⟩ := hS.1
      rw [hT]
      exact T.finite_toSet.isCompact_convexHull ℝ
    obtain ⟨y, hy, hmax⟩ := hc.exists_isMaxOn
      ⟨x, interior_subset hx⟩ (continuous_apply (0 : Fin 2)).continuousOn
    refine ⟨y, subset_closure hy, ?_⟩
    intro hi
    let f : ℝ → (Fin 2 → ℝ) := fun a j => y j + a
    have hf : Continuous f := by unfold f; fun_prop
    have hf0 : f 0 = y := by funext j; simp [f]
    have hev : ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), f a ∈ S := by
      apply hf.continuousAt
      rw [hf0]
      exact mem_interior_iff_mem_nhds.mp hi
    obtain ⟨a, ha, hfa⟩ :=
      (positive_small.and (hev.filter_mono nhdsWithin_le_nhds)).exists
    have hle : y 0 + a ≤ y 0 := hmax hfa
    linarith
  let M : Set ℕ := {k | ∃ U : Finset (Fin 2 → ℝ),
    U.card ≤ k ∧ IlluminatesSet S U (frontier S)}
  have hM : M.Nonempty := by
    obtain ⟨z, hz⟩ := hS.2
    let V := (polytope_vertices hS.1).1.toFinset
    let U := V.image (fun x => z - x)
    have hcov : IlluminatesSet S U (frontier S) := by
      intro x hx
      have hxm : x ∈ S := by
        have h := hx.1
        rwa [(closed_polytope hS.1).closure_eq] at h
      let T : Set (Fin 2 → ℝ) :=
        {y ∈ S | ∃ v ∈ V, ∃ s : ℝ, 0 < s ∧ y + s • (z - v) ∈ interior S}
      have hcv : Convex ℝ T := by
        intro u hu v hv a b ha hb hab
        refine ⟨lf_poly_convex hS.1 hu.1 hv.1 ha hb hab, ?_⟩
        by_cases hb0 : b = 0
        · have ha1 : a = 1 := by linarith
          simpa [ha1, hb0] using hu.2
        obtain ⟨w, hw, s, hs, hi⟩ := hv.2
        have hbp := lt_of_le_of_ne hb (Ne.symm hb0)
        refine ⟨w, hw, b * s, mul_pos hbp hs, ?_⟩
        have heq : a • u + b • v + (b * s) • (z - w) =
            a • u + b • (v + s • (z - w)) := by
          rw [smul_add, smul_smul, add_assoc]
        rw [heq]
        exact convex_mix_interior (lf_poly_convex hS.1) hu.1 hi ha hbp hab
      have hsub : S.extremePoints ℝ ⊆ T := by
        intro v hv
        have hv' : v ∈ V := by simpa [V] using hv
        exact ⟨hv.1, v, hv', 1, by norm_num, by
          rw [one_smul, add_sub_cancel]; exact hz⟩
      have hST := convexHull_min hsub hcv
      rw [(polytope_vertices hS.1).2] at hST
      obtain ⟨v, hv, s, hs, hi⟩ := (hST hxm).2
      refine ⟨z - v, Finset.mem_image.mpr ⟨v, hv, rfl⟩, ?_, s, hs, hi⟩
      intro heq
      rw [heq, smul_zero, add_zero] at hi
      exact hx.2 hi
    exact ⟨U.card, U, le_rfl, hcov⟩
  obtain ⟨U, hcard, hcov⟩ := Nat.sInf_mem hM
  have hle : U.card ≤ illuminationNumber S := hcard
  obtain ⟨x, hx⟩ := hne
  obtain ⟨u, hu, hune, _⟩ := hcov x hx
  refine ⟨U, by norm_num; omega, ?_⟩
  intro y hy
  by_cases hi : y ∈ interior S
  · have hc : Continuous (fun a : ℝ => y + a • u) := by fun_prop
    have hm : ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), y + a • u ∈ interior S := by
      apply hc.continuousAt
      simpa using isOpen_interior.mem_nhds hi
    obtain ⟨a, ha, hmy⟩ :=
      (positive_small.and (hm.filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨u, hu, hune, a, ha, hmy⟩
  · exact hcov y ⟨subset_closure hy, hi⟩

private lemma lf_cube_except_corner {q : ℕ} (hq : 1 ≤ q)
    (τ : Fin q → Bool) :
    ∃ U : Finset (Fin q → ℝ), U.card < 2 ^ q ∧
      ∀ x ∈ unitCube q, x ≠ corner τ →
        ∃ v ∈ U, Illuminates (unitCube q) v x := by
  let D := (Finset.univ : Finset (Fin q → Bool)).erase τ
  let U := D.image signLight
  refine ⟨U, ?_, ?_⟩
  · have hd : D.card < (Finset.univ : Finset (Fin q → Bool)).card :=
      Finset.card_erase_lt_of_mem (Finset.mem_univ τ)
    exact lt_of_le_of_lt Finset.card_image_le
      (by simpa [Fintype.card_fun] using hd)
  · intro x hx hne
    let σ : Fin q → Bool := fun i =>
      if x i = corner τ i then τ i else !τ i
    have hστ : σ ≠ τ := by
      intro he
      apply hne
      funext i
      by_contra h
      have hi := congrFun he i
      cases ht : τ i <;> simp [σ, h, ht] at hi
    have hv : signLight σ ∈ U :=
      Finset.mem_image.mpr
        ⟨σ, Finset.mem_erase.mpr ⟨hστ, Finset.mem_univ _⟩, rfl⟩
    have hev : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
        ∀ i, 0 < x i + s * signLight σ i ∧
          x i + s * signLight σ i < 1 := by
      rw [Filter.eventually_all]
      intro i
      have hxi := hx i
      change 0 ≤ x i ∧ x i ≤ 1 at hxi
      have hpos : σ i = true → x i < 1 := by
        intro hs
        by_contra! h
        have he : x i = 1 := le_antisymm hxi.2 h
        cases ht : τ i <;> simp [σ, he, corner, ht] at hs
      have hneg : σ i = false → 0 < x i := by
        intro hs
        by_contra! h
        have he : x i = 0 := le_antisymm h hxi.1
        cases ht : τ i <;> simp [σ, he, corner, ht] at hs
      cases hs : σ i
      · have hl : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
            0 < x i + s * signLight σ i :=
          (small_linear_limit _ _).eventually (lt_mem_nhds (hneg hs))
        filter_upwards [positive_small, hl] with s hsp hsl
        refine ⟨hsl, ?_⟩
        simp only [signLight, hs, Bool.false_eq_true, if_false]
        linarith [hxi.2]
      · have hu : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
            x i + s * signLight σ i < 1 :=
          (small_linear_limit _ _).eventually (gt_mem_nhds (hpos hs))
        filter_upwards [positive_small, hu] with s hsp hsu
        refine ⟨?_, hsu⟩
        simp only [signLight, hs, if_true]
        linarith [hxi.1]
    obtain ⟨s, hs, hsi⟩ := (positive_small.and hev).exists
    exact ⟨_, hv, inward_ne_zero hq (signLight_inward σ), s, hs,
      cube_inside hsi⟩

private lemma lf_parallel_except_corner {q : ℕ} (hq : 1 ≤ q)
    (e : (Fin q → ℝ) ≃ᵃ[ℝ] (Fin q → ℝ)) (τ : Fin q → Bool) :
    ∃ U : Finset (Fin q → ℝ), U.card < 2 ^ q ∧
      ∀ x ∈ e '' unitCube q, x ≠ e (corner τ) →
        ∃ v ∈ U, Illuminates (e '' unitCube q) v x := by
  obtain ⟨U, hcard, hcov⟩ := lf_cube_except_corner hq τ
  let f : (Fin q → ℝ) ≃ₜ (Fin q → ℝ) :=
    { toEquiv := e.toEquiv
      continuous_toFun := affine_continuous e
      continuous_invFun := affine_continuous e.symm }
  have hi : e '' interior (unitCube q) = interior (e '' unitCube q) :=
    f.image_interior _
  refine ⟨U.image e.linear, lt_of_le_of_lt Finset.card_image_le hcard, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ hne
  obtain ⟨v, hv, hvne, s, hs, hmem⟩ :=
    hcov x hx (fun h => hne (congrArg e h))
  refine ⟨e.linear v, Finset.mem_image.mpr ⟨v, hv, rfl⟩, ?_, s, hs, ?_⟩
  · intro h
    apply hvne
    apply e.linear.injective
    simpa using h
  · rw [← hi]
    exact ⟨_, hmem, by rw [affine_add, map_smul]⟩

private lemma lf_projected_lift {n q : ℕ}
    {P : Set (Fin n → ℝ)} (hcv : Convex ℝ P)
    (π : (Fin n → ℝ) →ᵃ[ℝ] (Fin q → ℝ))
    (t : (Fin n → ℝ) →ᵃ[ℝ] ℝ) (b : ℝ)
    {S : Set (Fin q → ℝ)}
    (hsub : S ⊆ π '' {x ∈ P | t x = b})
    (hbase : ∃ p ∈ interior P, t p = b)
    {y : Fin q → ℝ} (hy : y ∈ interior S) :
    ∃ p ∈ interior P, t p = b ∧ π p = y := by
  obtain ⟨p, hp, htp⟩ := hbase
  let f : ℝ → (Fin q → ℝ) := fun a => y + a • (y - π p)
  have hc : Continuous f := by unfold f; fun_prop
  have hf0 : f 0 = y := by simp [f]
  have hev : ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), f a ∈ S := by
    apply hc.continuousAt
    rw [hf0]
    exact mem_interior_iff_mem_nhds.mp hy
  obtain ⟨a, ha, hfa⟩ :=
    (positive_small.and (hev.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨x, ⟨hx, htx⟩, hπx⟩ := hsub hfa
  let c := (1 + a)⁻¹
  let d := a / (1 + a)
  have hden : 0 < 1 + a := by linarith
  have hc0 : 0 ≤ c := (inv_pos.mpr hden).le
  have hd0 : 0 < d := div_pos ha hden
  have hcd : c + d = 1 := by
    unfold c d
    field_simp
  refine ⟨_, convex_mix_interior hcv hx hp hc0 hd0 hcd, ?_, ?_⟩
  · rw [lf_scalar_mix t x p hcd, htx, htp, ← add_mul, hcd, one_mul]
  · rw [lf_affine_mix π x p hcd, hπx]
    have hca : c * a = d := by
      unfold c d
      rw [div_eq_mul_inv, mul_comm]
    change c • (y + a • (y - π p)) + d • π p = y
    rw [smul_add, smul_smul, hca, smul_sub]
    calc
      _ = (c + d) • y := by module
      _ = y := by rw [hcd, one_smul]

private lemma lf_horizontal_lift {n q : ℕ}
    {P : Set (Fin n → ℝ)}
    (π : (Fin n → ℝ) →ᵃ[ℝ] (Fin q → ℝ))
    (t : (Fin n → ℝ) →ᵃ[ℝ] ℝ) (b : ℝ)
    (E : Submodule ℝ (Fin n → ℝ))
    (hker : ∀ z, π.linear z = 0 → t.linear z = 0 → z ∈ E)
    (hsurj : ∀ v, ∃ w, π.linear w = v ∧ t.linear w = 0)
    {S : Set (Fin q → ℝ)}
    (hlift : ∀ y ∈ interior S, ∃ p ∈ interior P, t p = b ∧ π p = y)
    (U : Finset (Fin q → ℝ)) :
    ∃ W : Finset (Fin n → ℝ), W.card ≤ U.card ∧
      ∀ x : Fin n → ℝ, t x = b →
        (∃ v ∈ U, Illuminates S v (π x)) →
        ∃ w ∈ W, w ≠ 0 ∧ ∃ z ∈ E,
          ∃ s : ℝ, 0 < s ∧ x + s • w + z ∈ interior P := by
  choose f hf ht using hsurj
  refine ⟨U.image f, Finset.card_image_le, ?_⟩
  rintro x htx ⟨v, hv, hvne, s, hs, hmem⟩
  obtain ⟨p, hp, htp, hπp⟩ := hlift _ hmem
  let z := p - x - s • f v
  have hz : z ∈ E := by
    apply hker
    · unfold z
      rw [map_sub, map_smul, lf_affine_diff, hf, hπp]
      abel
    · unfold z
      rw [map_sub, map_smul, slack_diff, ht, htp, htx]
      simp
  refine ⟨f v, Finset.mem_image.mpr ⟨v, hv, rfl⟩, ?_, z, hz, s, hs, ?_⟩
  · intro he
    apply hvne
    rw [← hf v, he, map_zero]
  · have he : x + s • f v + z = p := by unfold z; abel
    rwa [he]

private lemma lf_slice_interior {n : ℕ}
    {P : Set (Fin n → ℝ)} (hP : IsFullDimPolytope P)
    {t : (Fin n → ℝ) →ᵃ[ℝ] ℝ} (ht : IsNormalizedFacetSlack P t)
    {b : ℝ} (hb0 : 0 < b) (hb : b < 1) :
    ∃ p ∈ interior P, t p = b := by
  obtain ⟨p, hp⟩ := hP.2
  have hcv := lf_poly_convex hP.1
  rcases lt_trichotomy (t p) b with hlt | he | hgt
  · obtain ⟨x, hx, htx⟩ := ht.2.2.1
    let a := (b - t p) / (1 - t p)
    have hden : 0 < 1 - t p := by linarith
    have ha : 0 < a := div_pos (sub_pos.mpr hlt) hden
    have ha1 : a < 1 := by
      unfold a
      rw [div_lt_iff₀ hden]
      linarith
    have hab : a + (1 - a) = 1 := by ring
    refine ⟨_, convex_mix_interior hcv hx hp ha.le (sub_pos.mpr ha1) hab, ?_⟩
    rw [lf_scalar_mix t x p hab, htx]
    have hmul : a * (1 - t p) = b - t p :=
      div_mul_cancel₀ _ hden.ne'
    linarith
  · exact ⟨p, hp, he⟩
  · obtain ⟨x, hx, htx⟩ := ht.2.1
    let d := b / t p
    have hp0 : 0 < t p := hb0.trans hgt
    have hd : 0 < d := div_pos hb0 hp0
    have hd1 : d < 1 := by
      unfold d
      rw [div_lt_iff₀ hp0]
      linarith
    have hab : 1 - d + d = 1 := by ring
    refine ⟨_, convex_mix_interior hcv hx hp (sub_nonneg.mpr hd1.le) hd hab, ?_⟩
    rw [lf_scalar_mix t x p hab, htx, mul_zero, zero_add]
    exact div_mul_cancel₀ _ hp0.ne'

private lemma lf_horizontal_quotient {n q : ℕ}
    (K E : Submodule ℝ (Fin n → ℝ)) (hEK : E ≤ K)
    (hd : Module.finrank ℝ K = q + Module.finrank ℝ E) :
    ∃ L : (Fin n → ℝ) →ₗ[ℝ] (Fin q → ℝ),
      (∀ x ∈ K, L x = 0 ↔ x ∈ E) ∧
      ∀ y, ∃ x ∈ K, L x = y := by
  let D : Submodule ℝ ↥K := E.comap K.subtype
  let J : ↥D →ₗ[ℝ] ↥E :=
    (K.subtype.comp D.subtype).codRestrict E (fun x => x.property)
  have hi : Function.Injective J := by
    intro x y he
    have hv := congrArg (fun z : ↥E => z.val) he
    apply Subtype.ext
    apply Subtype.ext
    exact hv
  have hs : Function.Surjective J := by
    intro x
    exact ⟨⟨⟨x.val, hEK x.property⟩, x.property⟩, rfl⟩
  have hDE : Module.finrank ℝ D = Module.finrank ℝ E :=
    (LinearEquiv.ofBijective J ⟨hi, hs⟩).finrank_eq
  have hq : Module.finrank ℝ (↥K ⧸ D) = q := by
    have h := D.finrank_quotient_add_finrank
    omega
  have hex : Nonempty ((↥K ⧸ D) ≃ₗ[ℝ] (Fin q → ℝ)) := by
    rw [← hq]
    exact ⟨(Module.finBasis ℝ (↥K ⧸ D)).equivFun⟩
  obtain ⟨A⟩ := hex
  have hki : Function.Injective K.subtype := by
    intro x y h
    exact Subtype.ext h
  obtain ⟨R, hR⟩ := LinearMap.exists_leftInverse_of_injective K.subtype
    (LinearMap.ker_eq_bot.mpr hki)
  have hfix (x : ↥K) : R x.val = x := by
    first
    | exact LinearMap.congr_fun hR x
    | exact hR x
  let L := A.toLinearMap.comp (D.mkQ.comp R)
  have hL (x : ↥K) : L x.val = A (D.mkQ x) := by
    change A (D.mkQ (R x.val)) = _
    rw [hfix]
  refine ⟨L, ?_, ?_⟩
  · intro x hx
    let v : ↥K := ⟨x, hx⟩
    change L v.val = 0 ↔ v ∈ D
    rw [hL]
    constructor
    · intro hz
      have hm : v ∈ LinearMap.ker D.mkQ := by
        rw [LinearMap.mem_ker]
        apply A.injective
        rwa [map_zero]
      rwa [Submodule.ker_mkQ] at hm
    · intro hv
      have hm : v ∈ LinearMap.ker D.mkQ := by
        rwa [Submodule.ker_mkQ]
      rw [LinearMap.mem_ker] at hm
      rw [hm, map_zero]
  · intro y
    obtain ⟨x, hx⟩ := D.mkQ_surjective (A.symm y)
    exact ⟨x.val, x.property, by rw [hL, hx, A.apply_symm_apply]⟩

private lemma lf_bottom_kernel {n : ℕ}
    {P : Set (Fin n → ℝ)} (hP : IsFullDimPolytope P)
    {t : (Fin n → ℝ) →ᵃ[ℝ] ℝ} (ht : IsNormalizedFacetSlack P t) :
    vectorSpan ℝ {x ∈ P | t x = 0} = LinearMap.ker t.linear := by
  let B := {x ∈ P | t x = 0}
  have hle : vectorSpan ℝ B ≤ LinearMap.ker t.linear :=
    slack_span_ker t (fun _ hx => hx.2)
  have hd : affineDim B + 1 = n :=
    ht.2.2.2.2.2.trans (full_affineDim hP)
  have hne : LinearMap.ker t.linear ≠ ⊤ := by
    intro he
    obtain ⟨x, _, hx⟩ := ht.2.1
    obtain ⟨y, _, hy⟩ := ht.2.2.1
    have hm : y - x ∈ LinearMap.ker t.linear := by rw [he]; trivial
    rw [LinearMap.mem_ker, slack_diff, hy, hx] at hm
    norm_num at hm
  apply le_antisymm hle
  by_contra h
  have hlt := Submodule.finrank_lt_finrank_of_lt
    (show vectorSpan ℝ B < LinearMap.ker t.linear from ⟨hle, h⟩)
  have hupper := (LinearMap.ker t.linear).finrank_le
  apply hne
  apply Submodule.eq_top_of_finrank_eq
  unfold affineDim at hd
  simp only [Module.finrank_pi, Fintype.card_fin] at hupper ⊢
  omega

private lemma lf_projected_slice {n q : ℕ}
    {P : Set (Fin n → ℝ)} (hP : IsFullDimPolytope P)
    {t : (Fin n → ℝ) →ᵃ[ℝ] ℝ} (ht : IsNormalizedFacetSlack P t)
    {b : ℝ} (hb : b < 1) (hb0 : 0 ≤ b)
    (π : (Fin n → ℝ) →ᵃ[ℝ] (Fin q → ℝ))
    (hzero : ∀ x ∈ P, t x = 1 → π x = 0)
    (hR : (interior (π '' {x ∈ P | t x = 0})).Nonempty) :
    ∃ S : Set (Fin q → ℝ), IsFullDimPolytope S ∧
      (∀ x ∈ P.extremePoints ℝ, t x = b → π x ∈ S) ∧
      S ⊆ π '' {x ∈ P | t x = b} ∧
      ∀ y ∈ π '' {x ∈ P | t x = 0}, (1 - b) • y ∈ S := by
  let B := {x ∈ P | t x = 0}
  let V := {x ∈ P.extremePoints ℝ | t x = b}
  let f := (1 - b) • π
  let T := (π '' V) ∪ (f '' (B.extremePoints ℝ))
  let S := convexHull ℝ T
  have hB : IsPolytope B := lf_face_poly hP.1 ht.2.2.2.1
  have hV : V.Finite :=
    (polytope_vertices hP.1).1.subset (fun _ hx => hx.1)
  have hT : T.Finite :=
    (hV.image π).union ((polytope_vertices hB).1.image f)
  have hpoly : IsPolytope S := by
    refine ⟨hT.toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset]
  have hfB : f '' B ⊆ S := by
    conv_lhs => rw [← (polytope_vertices hB).2, ← lf_hull_image]
    exact convexHull_min
      (fun _ hx => subset_convexHull ℝ T (Or.inr hx))
      (convex_convexHull ℝ T)
  have hscaled : ∀ y ∈ π '' B, (1 - b) • y ∈ S := by
    rintro _ ⟨x, hx, rfl⟩
    exact hfB ⟨x, hx, rfl⟩
  have hpos : 0 < 1 - b := sub_pos.mpr hb
  have hint : (interior S).Nonempty := by
    obtain ⟨y, hy⟩ := hR
    let j : (Fin q → ℝ) → (Fin q → ℝ) := fun z => (1 - b)⁻¹ • z
    have hj : Continuous j := by unfold j; fun_prop
    have ho : IsOpen (j ⁻¹' interior (π '' B)) :=
      isOpen_interior.preimage hj
    have hsub : j ⁻¹' interior (π '' B) ⊆ S := by
      intro z hz
      have hm := hscaled (j z) (interior_subset hz)
      change (1 - b) • ((1 - b)⁻¹ • z) ∈ S at hm
      rwa [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul] at hm
    refine ⟨(1 - b) • y, interior_maximal hsub ho ?_⟩
    change (1 - b)⁻¹ • ((1 - b) • y) ∈ interior (π '' B)
    rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
    exact hy
  refine ⟨S, ⟨hpoly, hint⟩, ?_, ?_, hscaled⟩
  · intro x hx htx
    exact subset_convexHull ℝ T (Or.inl ⟨x, ⟨hx, htx⟩, rfl⟩)
  · have hcv := lf_poly_convex hP.1
    have hslice : Convex ℝ {x ∈ P | t x = b} := by
      intro x hx y hy c d hc hd hcd
      refine ⟨hcv hx.1 hy.1 hc hd hcd, ?_⟩
      rw [lf_scalar_mix t x y hcd, hx.2, hy.2, ← add_mul, hcd, one_mul]
    refine convexHull_min ?_ (lf_convex_image π hslice)
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact ⟨x, ⟨hx.1.1, hx.2⟩, rfl⟩
    · obtain ⟨o, ho, hto⟩ := ht.2.2.1
      have hmix : 1 - b + b = 1 := by ring
      refine ⟨_, ⟨hcv hx.1.1 ho hpos.le hb0 hmix, ?_⟩, ?_⟩
      · rw [lf_scalar_mix t x o hmix, hx.1.2, hto]
        ring
      · rw [lf_affine_mix π x o hmix, hzero o ho hto, smul_zero, add_zero]
        rfl

private lemma lf_quotient_chart {n : ℕ}
    {P : Set (Fin n → ℝ)} (hP : IsFullDimPolytope P)
    {t : (Fin n → ℝ) →ᵃ[ℝ] ℝ} (ht : IsNormalizedFacetSlack P t)
    {b : ℝ} (hb : b < 1) (hhalf : (1 : ℝ) / 2 ≤ b)
    (hdim : affineDim {y ∈ P | t y = 1} + 1 < n) :
    let C := {y ∈ P | t y = 1}
    let q := n - 1 - affineDim C
    ∃ (π : (Fin n → ℝ) →ᵃ[ℝ] (Fin q → ℝ))
      (S : Set (Fin q → ℝ)),
      IsFullDimPolytope S ∧
      (∀ x ∈ C, π x = 0) ∧
      (∀ z, π.linear z = 0 → t.linear z = 0 → z ∈ vectorSpan ℝ C) ∧
      (∀ v, ∃ w, π.linear w = v ∧ t.linear w = 0) ∧
      (∀ x ∈ P.extremePoints ℝ, t x = b → π x ∈ S) ∧
      S ⊆ π '' {x ∈ P | t x = b} ∧
      (∃ R : Set (Fin q → ℝ), (interior R).Nonempty ∧
        R ⊆ π '' {x ∈ P | t x = 0} ∧
        ∀ y ∈ R, (1 - b) • y ∈ S) := by
  let C := {y ∈ P | t y = 1}
  let B := {y ∈ P | t y = 0}
  let q := n - 1 - affineDim C
  change affineDim C + 1 < n at hdim
  have hB : IsFacet P B := ht.2.2.2
  have hdimB : affineDim B + 1 = n :=
    hB.2.2.trans (full_affineDim hP)
  have hK : vectorSpan ℝ B = LinearMap.ker t.linear :=
    lf_bottom_kernel hP ht
  have hCB : vectorSpan ℝ C ≤ vectorSpan ℝ B := by
    rw [hK]
    change Submodule.span ℝ (C -ᵥ C) ≤ _
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    change t.linear (x - y) = 0
    rw [slack_diff, hx.2, hy.2, sub_self]
  have hcount : Module.finrank ℝ (vectorSpan ℝ B) =
      q + Module.finrank ℝ (vectorSpan ℝ C) := by
    change affineDim B = q + affineDim C
    unfold q
    omega
  obtain ⟨L, hL, hsurj⟩ :=
    lf_horizontal_quotient (vectorSpan ℝ B) (vectorSpan ℝ C) hCB hcount
  obtain ⟨o, ho, hto⟩ := ht.2.2.1
  let π := L.toAffineMap - AffineMap.const ℝ _ (L o)
  have hπ (x) : π x = L x - L o := rfl
  have hlin (x) : π.linear x = L x := by
    have h := lf_affine_diff π x 0
    rw [sub_zero, hπ, hπ, sub_sub_sub_cancel_right, map_zero, sub_zero] at h
    exact h
  have hzero : ∀ x ∈ C, π x = 0 := by
    intro x hx
    have hm : x - o ∈ vectorSpan ℝ C :=
      vsub_mem_vectorSpan ℝ hx (show o ∈ C from ⟨ho, hto⟩)
    rw [hπ, ← map_sub]
    exact (hL _ (hCB hm)).mpr hm
  let R := π '' B
  have htop : vectorSpan ℝ R = ⊤ := by
    apply top_unique
    intro v _
    obtain ⟨w, hw, he⟩ := hsurj v
    have hm : π.linear w ∈ vectorSpan ℝ R :=
      lf_span_map π (S := B) (T := R) (fun x hx => ⟨x, hx, rfl⟩) w hw
    rwa [hlin, he] at hm
  have hR : IsFullDimPolytope R := by
    apply lf_full_of_dim (lf_poly_image π (lf_face_poly hP.1 hB.1))
      (hB.1.2.1.image π)
    change affineDim R = q
    calc
      affineDim R = Module.finrank ℝ (⊤ : Submodule ℝ (Fin q → ℝ)) :=
        congrArg (fun S : Submodule ℝ (Fin q → ℝ) => Module.finrank ℝ S) htop
      _ = q := by simp
  obtain ⟨S, hS, hverts, hsub, hscaled⟩ :=
    lf_projected_slice hP ht hb (by linarith) π
      (fun x hx htx => hzero x ⟨hx, htx⟩) hR.2
  refine ⟨π, S, hS, hzero, ?_, ?_, hverts, hsub,
    R, hR.2, Set.Subset.refl _, hscaled⟩
  · intro z hz htz
    have hm : z ∈ vectorSpan ℝ B := by
      rw [hK, LinearMap.mem_ker]
      exact htz
    rw [hlin] at hz
    exact (hL z hm).mp hz
  · intro v
    obtain ⟨w, hw, he⟩ := hsurj v
    rw [hK, LinearMap.mem_ker] at hw
    exact ⟨w, by rw [hlin, he], hw⟩

private lemma lf_avoid_midplanes {q : ℕ}
    {O : Set (Fin q → ℝ)} (ho : IsOpen O) (hne : O.Nonempty) :
    ∃ x ∈ O, ∀ i, x i ≠ 1 / 2 := by
  obtain ⟨x, hx⟩ := hne
  let f : ℝ → (Fin q → ℝ) := fun s i => x i + s
  have hf : Continuous f := by unfold f; fun_prop
  have hf0 : f 0 = x := by funext i; simp [f]
  have hm : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), f s ∈ O := by
    apply hf.continuousAt
    rw [hf0]
    exact ho.mem_nhds hx
  have hav : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), ∀ i, f s i ≠ 1 / 2 := by
    rw [Filter.eventually_all]
    intro i
    by_cases hi : x i < 1 / 2
    · have hlt : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), x i + s * 1 < 1 / 2 :=
        (small_linear_limit (x i) 1).eventually (gt_mem_nhds hi)
      filter_upwards [hlt] with s hs
      change x i + s ≠ 1 / 2
      linarith
    · filter_upwards [positive_small] with s hs
      change x i + s ≠ 1 / 2
      linarith
  obtain ⟨s, hs, ha⟩ :=
    ((hm.filter_mono nhdsWithin_le_nhds).and hav).exists
  exact ⟨f s, hs, ha⟩

private lemma lf_corner_target {q : ℕ}
    {b : ℝ} (hb : b < 1) (hhalf : (1 : ℝ) / 2 ≤ b)
    (e : (Fin q → ℝ) ≃ᵃ[ℝ] (Fin q → ℝ))
    {R : Set (Fin q → ℝ)} (hR : (interior R).Nonempty)
    (hsub : ∀ y ∈ R, (1 - b) • y ∈ e '' unitCube q) :
    ∃ (τ : Fin q → Bool) (y : Fin q → ℝ), y ∈ R ∧
      ((1 - b) / b) • (y - e (corner τ)) ∈ interior (e '' unitCube q) := by
  have hb0 : 0 < b := by linarith
  have hd : 0 < 1 - b := sub_pos.mpr hb
  let j : (Fin q → ℝ) → (Fin q → ℝ) := fun x => (1 - b)⁻¹ • e x
  let O := j ⁻¹' interior R
  have hj : Continuous j := by
    have hc : Continuous (fun _ : Fin q → ℝ => (1 - b)⁻¹) := continuous_const
    exact hc.smul (affine_continuous e)
  have ho : IsOpen O := isOpen_interior.preimage hj
  have hne : O.Nonempty := by
    obtain ⟨y, hy⟩ := hR
    refine ⟨e.symm ((1 - b) • y), ?_⟩
    change (1 - b)⁻¹ • e (e.symm ((1 - b) • y)) ∈ interior R
    rw [e.apply_symm_apply, smul_smul, inv_mul_cancel₀ hd.ne', one_smul]
    exact hy
  have hO : O ⊆ unitCube q := by
    intro x hx
    have hm : j x ∈ R := interior_subset hx
    obtain ⟨z, hz, he⟩ := hsub (j x) hm
    change e z = (1 - b) • ((1 - b)⁻¹ • e x) at he
    rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul] at he
    rwa [← e.injective he]
  obtain ⟨x, hx, hmid⟩ := lf_avoid_midplanes ho hne
  have hxi : x ∈ interior (unitCube q) := interior_maximal hO ho hx
  let τ := cubeBits x
  let u := b⁻¹ • (x - (1 - b) • corner τ)
  have hui : u ∈ interior (unitCube q) := by
    apply cube_inside
    intro i
    have hi := cube_inside_coord hxi i
    change 0 < b⁻¹ * (x i - (1 - b) * corner τ i) ∧
      b⁻¹ * (x i - (1 - b) * corner τ i) < 1
    rw [mul_comm b⁻¹, ← div_eq_mul_inv, lt_div_iff₀ hb0, div_lt_iff₀ hb0]
    by_cases hle : x i ≤ 1 / 2
    · have hτ : τ i = true := decide_eq_true hle
      have hci : corner τ i = 0 := by simp [corner, hτ]
      have hlt := lt_of_le_of_ne hle (hmid i)
      rw [hci]
      constructor <;> linarith
    · have hτ : ¬ τ i = true := fun he => hle (of_decide_eq_true he)
      have hci : corner τ i = 1 := by simp [corner, hτ]
      rw [hci]
      constructor <;> linarith
  have hux : (1 - b) • corner τ + b • u = x := by
    unfold u
    rw [smul_smul, mul_inv_cancel₀ hb0.ne', one_smul, add_sub_cancel]
  have hm : e x = (1 - b) • e (corner τ) + b • e u := by
    have h := lf_affine_mix e.toAffineMap (corner τ) u
      (show 1 - b + b = 1 by ring)
    rw [hux] at h
    exact h
  have hjx : (1 - b) • j x = e x := by
    unfold j
    rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
  have heq : ((1 - b) / b) • (j x - e (corner τ)) = e u := by
    calc
      _ = b⁻¹ • ((1 - b) • j x - (1 - b) • e (corner τ)) := by
        rw [← smul_sub, smul_smul, div_eq_mul_inv, mul_comm (1 - b)]
      _ = e u := by
        rw [hjx, hm, add_sub_cancel_left, smul_smul,
          inv_mul_cancel₀ hb0.ne', one_smul]
  let H : (Fin q → ℝ) ≃ₜ (Fin q → ℝ) :=
    { toEquiv := e.toEquiv
      continuous_toFun := affine_continuous e
      continuous_invFun := affine_continuous e.symm }
  have hi : e '' interior (unitCube q) = interior (e '' unitCube q) :=
    H.image_interior _
  refine ⟨τ, j x, interior_subset hx, ?_⟩
  rw [heq, ← hi]
  exact ⟨u, hui, rfl⟩

private lemma lf_near_interior {n : ℕ}
    {P : Set (Fin n → ℝ)} (hP : IsFullDimPolytope P)
    {y : Fin n → ℝ} (hy : y ∈ P)
    {A : (Fin n → ℝ) → Prop} (hA : ∀ᶠ x in 𝓝 y, A x) :
    ∃ p ∈ interior P, A p := by
  obtain ⟨z, hz⟩ := hP.2
  let f : ℝ → (Fin n → ℝ) := fun a => (1 - a) • y + a • z
  have hf : Continuous f := by unfold f; fun_prop
  have hf0 : f 0 = y := by simp [f]
  have hlim : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 y) := by
    have h := hf.continuousWithinAt (s := Set.Ioi 0) (x := 0)
    unfold ContinuousWithinAt at h
    rwa [hf0] at h
  have hsmall : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), a < 1 := by
    have h : ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), a < 1 := gt_mem_nhds zero_lt_one
    exact h.filter_mono nhdsWithin_le_nhds
  obtain ⟨a, ha, ha1, hfa⟩ :=
    (positive_small.and (hsmall.and (hlim.eventually hA))).exists
  exact ⟨f a, convex_mix_interior (lf_poly_convex hP.1) hy hz
    (sub_nonneg.mpr ha1.le) ha (by ring), hfa⟩

private lemma lf_shared_lamp {n q : ℕ}
    {P : Set (Fin n → ℝ)} (hP : IsFullDimPolytope P)
    {t : (Fin n → ℝ) →ᵃ[ℝ] ℝ} (ht : IsNormalizedFacetSlack P t)
    {b : ℝ} (hb : b < 1) (hhalf : (1 : ℝ) / 2 ≤ b)
    (π : (Fin n → ℝ) →ᵃ[ℝ] (Fin q → ℝ))
    (E : Submodule ℝ (Fin n → ℝ))
    (hker : ∀ z, π.linear z = 0 → t.linear z = 0 → z ∈ E)
    (hzero : ∀ x ∈ P, t x = 1 → π x = 0)
    (e : (Fin q → ℝ) ≃ᵃ[ℝ] (Fin q → ℝ))
    (hsub : e '' unitCube q ⊆ π '' {x ∈ P | t x = b})
    (hlift : ∀ y ∈ interior (e '' unitCube q),
      ∃ p ∈ interior P, t p = b ∧ π p = y)
    (hR : ∃ R : Set (Fin q → ℝ), (interior R).Nonempty ∧
      R ⊆ π '' {x ∈ P | t x = 0} ∧
      ∀ y ∈ R, (1 - b) • y ∈ e '' unitCube q) :
    ∃ (τ : Fin q → Bool) (w : Fin n → ℝ), w ≠ 0 ∧
      ∀ x ∈ P, (t x = b ∧ π x = e (corner τ)) ∨ t x = 1 →
        ∃ z ∈ E, ∃ s : ℝ, 0 < s ∧ x + s • w + z ∈ interior P := by
  obtain ⟨R, hRi, hRsub, hscaled⟩ := hR
  obtain ⟨τ, d, hd, hint⟩ := lf_corner_target hb hhalf e hRi hscaled
  obtain ⟨y, ⟨hy, hty⟩, hπy⟩ := hRsub hd
  have hc : corner τ ∈ unitCube q := by
    intro i
    cases h : τ i <;> simp [corner, h]
  obtain ⟨u, ⟨hu, htu⟩, hπu⟩ :=
    hsub (show e (corner τ) ∈ e '' unitCube q from ⟨corner τ, hc, rfl⟩)
  have hb0 : 0 < b := by linarith
  let f : (Fin n → ℝ) → (Fin q → ℝ) :=
    fun p => ((1 - b) / (b - t p)) • (π p - e (corner τ))
  have hfy : f y ∈ interior (e '' unitCube q) := by
    unfold f
    rw [hty, sub_zero, hπy]
    exact hint
  have hct : ContinuousAt t y := t.continuous_of_finiteDimensional.continuousAt
  have hcπ : ContinuousAt π y := π.continuous_of_finiteDimensional.continuousAt
  have hden : b - t y ≠ 0 := by rw [hty, sub_zero]; exact hb0.ne'
  have hdiv : ContinuousAt (fun p => (1 - b) / (b - t p)) y :=
    continuousAt_const.div (continuousAt_const.sub hct) hden
  have hcf : ContinuousAt f y :=
    hdiv.smul (hcπ.sub continuousAt_const)
  have hlt : ∀ᶠ p in 𝓝 y, t p < b :=
    hct.eventually (gt_mem_nhds (by rwa [hty] : t y < b))
  have hin : ∀ᶠ p in 𝓝 y, f p ∈ interior (e '' unitCube q) :=
    hcf.eventually (isOpen_interior.mem_nhds hfy)
  obtain ⟨p, hp, htp, hfp⟩ := lf_near_interior hP hy (hlt.and hin)
  let w := p - u
  have hw : w ≠ 0 := by
    intro he
    have hpu : p = u := sub_eq_zero.mp he
    rw [hpu, htu] at htp
    exact lt_irrefl _ htp
  refine ⟨τ, w, hw, ?_⟩
  intro x hx hheight
  rcases hheight with ⟨htx, hπx⟩ | htx
  · have hz : u - x ∈ E := by
      apply hker
      · rw [lf_affine_diff, hπu, hπx, sub_self]
      · rw [slack_diff, htu, htx, sub_self]
    refine ⟨u - x, hz, 1, by norm_num, ?_⟩
    have he : x + (1 : ℝ) • w + (u - x) = p := by
      unfold w
      rw [one_smul]
      abel
    rwa [he]
  · obtain ⟨v, hv, htv, hπv⟩ := hlift _ hfp
    let s := (1 - b) / (b - t p)
    have hs : 0 < s := div_pos (sub_pos.mpr hb) (sub_pos.mpr htp)
    have hsm : s * (b - t p) = 1 - b :=
      div_mul_cancel₀ _ (sub_pos.mpr htp).ne'
    let z := v - x - s • w
    have hz : z ∈ E := by
      apply hker
      · unfold z w
        rw [map_sub, map_smul, lf_affine_diff, lf_affine_diff,
          hπv, hzero x hx htx, hπu, sub_zero]
        change s • (π p - e (corner τ)) - s • (π p - e (corner τ)) = 0
        exact sub_self _
      · unfold z w
        rw [map_sub, map_smul, slack_diff, slack_diff,
          htv, htx, htu, smul_eq_mul]
        linarith
    refine ⟨z, hz, s, hs, ?_⟩
    have he : x + s • w + z = v := by unfold z; abel
    rwa [he]

private lemma quotient_lamps {n : ℕ} (hn : 3 ≤ n)
    {P : Set (Fin n → ℝ)} (hP : IsFullDimPolytope P)
    {t : (Fin n → ℝ) →ᵃ[ℝ] ℝ} (ht : IsNormalizedFacetSlack P t)
    {b : ℝ} (hb : b < 1) (hhalf : (1 : ℝ) / 2 ≤ b)
    (hdim : affineDim {y ∈ P | t y = 1} + 1 < n)
    (hlower : n ≤ affineDim {y ∈ P | t y = 1} + 3) :
    let C := {y ∈ P | t y = 1}
    ∃ W : Finset (Fin n → ℝ),
      W.card ≤ 2 ^ (n - 1 - affineDim C) ∧
      ∀ x ∈ P.extremePoints ℝ, t x = b ∨ t x = 1 →
        ∃ w ∈ W, w ≠ 0 ∧ ∃ z ∈ vectorSpan ℝ C,
          ∃ s : ℝ, 0 < s ∧ x + s • w + z ∈ interior P := by
  let C := {y ∈ P | t y = 1}
  let q := n - 1 - affineDim C
  change affineDim C + 1 < n at hdim
  change n ≤ affineDim C + 3 at hlower
  have hq : 1 ≤ q := by unfold q; omega
  have hq2 : q ≤ 2 := by unfold q; omega
  have hb0 : 0 < b := by linarith
  obtain ⟨π, S, hS, hzero, hker, hsurj, hverts, hsub, hR⟩ :=
    lf_quotient_chart hP ht hb hhalf hdim
  have hlift : ∀ y ∈ interior S, ∃ p ∈ interior P, t p = b ∧ π p = y := by
    intro y hy
    exact lf_projected_lift (lf_poly_convex hP.1) π t b hsub
      (lf_slice_interior hP ht hb0 hb) hy
  have hmain : ∃ (U : Finset (Fin q → ℝ)) (w : Fin n → ℝ),
      U.card < 2 ^ q ∧ w ≠ 0 ∧
      ∀ x ∈ P.extremePoints ℝ, t x = b ∨ t x = 1 →
        (t x = b ∧ ∃ v ∈ U, Illuminates S v (π x)) ∨
        (∃ z ∈ vectorSpan ℝ C, ∃ s : ℝ, 0 < s ∧
          x + s • w + z ∈ interior P) := by
    by_cases hpar : IsParallelotope S
    · obtain ⟨e, he⟩ := hpar
      have hsub' : e '' unitCube q ⊆ π '' {x ∈ P | t x = b} := by
        rwa [he]
      have hlift' : ∀ y ∈ interior (e '' unitCube q),
          ∃ p ∈ interior P, t p = b ∧ π p = y := by rwa [he]
      have hR' : ∃ R : Set (Fin q → ℝ), (interior R).Nonempty ∧
          R ⊆ π '' {x ∈ P | t x = 0} ∧
          ∀ y ∈ R, (1 - b) • y ∈ e '' unitCube q := by rwa [he]
      obtain ⟨τ, w, hw, hshared⟩ :=
        lf_shared_lamp hP ht hb hhalf π (vectorSpan ℝ C) hker
          (fun x hx hx1 => hzero x ⟨hx, hx1⟩) e hsub' hlift' hR'
      obtain ⟨U, hU, hcov⟩ := lf_parallel_except_corner hq e τ
      rw [he] at hcov
      refine ⟨U, w, hU, hw, ?_⟩
      intro x hx hheight
      rcases hheight with hxb | hx1
      · by_cases heq : π x = e (corner τ)
        · exact Or.inr (hshared x hx.1 (Or.inl ⟨hxb, heq⟩))
        · exact Or.inl ⟨hxb, hcov _ (hverts x hx hxb) heq⟩
      · exact Or.inr (hshared x hx.1 (Or.inr hx1))
    · obtain ⟨U, hU, hcov⟩ := lf_small_dim_lamps hq hq2 hS hpar
      obtain ⟨y, hy⟩ := hS.2
      obtain ⟨p, hp, htp, hπp⟩ := hlift y hy
      obtain ⟨o, ho, hto⟩ := ht.2.2.1
      let w := p - o
      have hw : w ≠ 0 := by
        intro hz
        have he : p = o := sub_eq_zero.mp hz
        rw [he, hto] at htp
        linarith
      refine ⟨U, w, hU, hw, ?_⟩
      intro x hx hheight
      rcases hheight with hxb | hx1
      · exact Or.inl ⟨hxb, hcov _ (hverts x hx hxb)⟩
      · right
        have hz : o - x ∈ vectorSpan ℝ C :=
          vsub_mem_vectorSpan ℝ (show o ∈ C from ⟨ho, hto⟩)
            (show x ∈ C from ⟨hx.1, hx1⟩)
        refine ⟨o - x, hz, 1, by norm_num, ?_⟩
        have he : x + (1 : ℝ) • w + (o - x) = p := by
          unfold w
          rw [one_smul]
          abel
        rwa [he]
  obtain ⟨U, w, hU, hw, hcov⟩ := hmain
  obtain ⟨V, hV, hhorizontal⟩ :=
    lf_horizontal_lift π t b (vectorSpan ℝ C) hker hsurj hlift U
  refine ⟨insert w V, ?_, ?_⟩
  · change (insert w V).card ≤ 2 ^ q
    have hcard := Finset.card_insert_le w V
    omega
  · intro x hx hheight
    rcases hcov x hx hheight with ⟨hxb, hhit⟩ | hhit
    · obtain ⟨v, hv, hvne, hz⟩ := hhorizontal x hxb hhit
      exact ⟨v, Finset.mem_insert_of_mem hv, hvne, hz⟩
    · exact ⟨w, Finset.mem_insert_self _ _, hw, hhit⟩

private lemma vertex_cover {n : ℕ}
    {P : Set (Fin n → ℝ)} (hP : IsPolytope P)
    {U : Finset (Fin n → ℝ)}
    (hU : IlluminatesSet P U (P.extremePoints ℝ)) :
    IlluminatesSet P U (frontier P) := by
  have hconv : Convex ℝ P := by
    obtain ⟨S, rfl⟩ := hP
    exact convex_convexHull ℝ _
  let T : Set (Fin n → ℝ) := {x | x ∈ P ∧ ∃ u ∈ U, Illuminates P u x}
  have hcv : Convex ℝ T := by
    intro x hx y hy a b ha hb hab
    refine ⟨hconv hx.1 hy.1 ha hb hab, ?_⟩
    by_cases hb0 : b = 0
    · have ha1 : a = 1 := by linarith
      simpa [hb0, ha1] using hx.2
    · obtain ⟨u, hu, hne, s, hs, hmem⟩ := hy.2
      have hbp := lt_of_le_of_ne hb (Ne.symm hb0)
      refine ⟨u, hu, hne, b * s, mul_pos hbp hs, ?_⟩
      have he : a • x + b • y + (b * s) • u =
          a • x + b • (y + s • u) := by
        rw [smul_add, smul_smul, add_assoc]
      rw [he]
      exact convex_mix_interior hconv hx.1 hmem ha hbp hab
  have hsub : P.extremePoints ℝ ⊆ T := fun x hx => ⟨hx.1, hU x hx⟩
  have hPT := convexHull_min hsub hcv
  rw [(polytope_vertices hP).2] at hPT
  intro x hx
  have hm := hx.1
  rw [(closed_polytope hP).closure_eq] at hm
  exact (hPT hm).2

private lemma full_lamp_minimum {n : ℕ} (hn : 1 ≤ n)
    {P : Set (Fin n → ℝ)} (hP : IsFullDimPolytope P) :
    ∃ U : Finset (Fin n → ℝ), U.card ≤ illuminationNumber P ∧
      U.Nonempty ∧ IlluminatesSet P U (frontier P) := by
  let i : Fin n := ⟨0, hn⟩
  have hstep (x : Fin n → ℝ) (hx : x ∈ interior P) :
      ∃ y ∈ interior P, x i < y i := by
    let f : ℝ → (Fin n → ℝ) := fun a j => x j + a
    have hf : Continuous f := by
      unfold f
      fun_prop
    have hf0 : f 0 = x := by
      funext j
      simp [f]
    have hm : ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), f a ∈ interior P := by
      have ho : IsOpen (f ⁻¹' interior P) := isOpen_interior.preimage hf
      apply ho.mem_nhds
      change f 0 ∈ interior P
      rwa [hf0]
    obtain ⟨a, ha, hfa⟩ :=
      (positive_small.and (hm.filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨f a, hfa, by dsimp [f]; linarith⟩
  obtain ⟨z, hz⟩ := hP.2
  obtain ⟨w, hw, hzw⟩ := hstep z hz
  have hne : w ≠ z := by
    intro he
    rw [he] at hzw
    exact lt_irrefl _ hzw
  let V := (polytope_vertices hP.1).1.toFinset
  let f : (Fin n → ℝ) → (Fin n → ℝ) :=
    fun x => (if x = z then w else z) - x
  have hcover : IlluminatesSet P (V.image f) (P.extremePoints ℝ) := by
    intro x hx
    have hxV : x ∈ V := by simpa [V] using hx
    refine ⟨f x, Finset.mem_image.mpr ⟨x, hxV, rfl⟩, ?_, 1, by norm_num, ?_⟩
    · unfold f
      by_cases he : x = z
      · subst x
        simpa using sub_ne_zero.mpr hne
      · simp only [if_neg he]
        exact sub_ne_zero.mpr (Ne.symm he)
    · unfold f
      rw [one_smul, add_sub_cancel]
      split
      · exact hw
      · exact hz
  let M : Set ℕ := {m | ∃ U : Finset (Fin n → ℝ), U.card ≤ m ∧
    IlluminatesSet P U (frontier P)}
  have hm : M.Nonempty :=
    ⟨_, V.image f, le_rfl, vertex_cover hP.1 hcover⟩
  obtain ⟨U, hU, hcov⟩ := Nat.sInf_mem hm
  have hcompact : IsCompact P := by
    obtain ⟨S, he⟩ := hP.1
    rw [he]
    exact S.finite_toSet.isCompact_convexHull ℝ
  obtain ⟨x, hx, hmax⟩ := hcompact.exists_isMaxOn
    ⟨z, interior_subset hz⟩ (continuous_apply i).continuousOn
  have hxf : x ∈ frontier P := by
    refine ⟨subset_closure hx, ?_⟩
    intro hxi
    obtain ⟨y, hy, hxy⟩ := hstep x hxi
    exact (not_lt_of_ge (hmax (interior_subset hy))) hxy
  obtain ⟨u, hu, _⟩ := hcov x hxf
  exact ⟨U, hU, ⟨u, hu⟩, hcov⟩

private lemma face_illumination_pos {n : ℕ}
    {P G : Set (Fin n → ℝ)}
    (hP : IsFullDimPolytope P) (hnt : HasNoTriangularTwoFace P)
    (hloc : LocalFour P) (hG : IsFace P G) :
    0 < relIlluminationNumber G := by
  rcases face_model hP hnt hloc hG with ⟨_, hrel⟩ |
    ⟨hd, Q, hQ, _, _, hrel, _⟩
  · rw [hrel]
    decide
  · obtain ⟨U, hU, hne, _⟩ := full_lamp_minimum hd hQ
    rw [hrel]
    exact lt_of_lt_of_le (Finset.card_pos.mpr hne) hU

private lemma eventual_lift {n : ℕ}
    {P C : Set (Fin n → ℝ)} (hconv : Convex ℝ P)
    {x u v w z : Fin n → ℝ} {s t : ℝ}
    (hw : w ≠ 0) (hs : 0 < s) (ht : 0 < t)
    (hrel : ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), u + s • v - a • z ∈ C)
    (htan : ∀ y ∈ C, y - u ∈ tangentCone P x)
    (hint : x + t • w + z ∈ interior P) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), Illuminates P (v + ε • w) x := by
  have hc : Continuous (fun ε : ℝ => s * ε / t) := by fun_prop
  have hlim : Tendsto (fun ε : ℝ => s * ε / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have h := hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)
    unfold ContinuousWithinAt at h
    simpa using h
  have hne : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), v + ε • w ≠ 0 := by
    by_cases hv : v = 0
    · filter_upwards [positive_small] with ε hε
      rw [hv, zero_add]
      exact smul_ne_zero hε.ne' hw
    · have hc' : Continuous (fun ε : ℝ => v + ε • w) := by fun_prop
      have hmem : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), v + ε • w ≠ 0 := by
        have ho : IsOpen {ε : ℝ | v + ε • w ≠ 0} :=
          isOpen_ne_fun hc' continuous_const
        apply ho.mem_nhds
        simpa using hv
      exact hmem.filter_mono nhdsWithin_le_nhds
  filter_upwards [positive_small, hne, hlim.eventually hrel] with ε hε hεne hm
  have htan' := htan _ hm
  have he : u + s • v - (s * ε / t) • z - u =
      s • v - (s * ε / t) • z := by abel
  rw [he] at htan'
  exact ⟨hεne, tangent_mix hconv hs ht hε htan' hint⟩

private lemma upper_layer_cover {n : ℕ} (hn : 3 ≤ n)
    {P : Set (Fin n → ℝ)} (hP : IsFullDimPolytope P)
    (hnt : HasNoTriangularTwoFace P)
    {t : (Fin n → ℝ) →ᵃ[ℝ] ℝ} (ht : IsNormalizedFacetSlack P t)
    {a b : ℝ} (hab : a < b) (hb : b < 1) (hhalf : (1 : ℝ) / 2 ≤ b)
    (hvals : t '' (P.extremePoints ℝ) ⊆ {0, a, b, 1})
    (hdim : affineDim {y ∈ P | t y = 1} + 1 < n)
    (hCpos : 0 < relIlluminationNumber {y ∈ P | t y = 1})
    (hCbound : relIlluminationNumber {y ∈ P | t y = 1} ≤
      2 ^ affineDim {y ∈ P | t y = 1}) :
    ∃ U : Finset (Fin n → ℝ), U.card ≤ 2 ^ (n - 1) ∧
      IlluminatesSet P U {x ∈ P.extremePoints ℝ | t x = b ∨ t x = 1} := by
  let C := {y ∈ P | t y = 1}
  have hlow := opposite_dim_lower (by omega) hP hnt ht hab hb hvals
  obtain ⟨V, hV, hrel⟩ := relative_lamps hCpos
  obtain ⟨W, hW, hquot⟩ := quotient_lamps hn hP ht hb hhalf hdim hlow
  have hconv : Convex ℝ P := by
    obtain ⟨S, he⟩ := hP.1
    rw [he]
    exact convex_convexHull ℝ _
  let U := fun ε : ℝ =>
    (V ×ˢ W).image (fun vw => vw.1 + ε • vw.2)
  have hcard (ε : ℝ) : (U ε).card ≤ 2 ^ (n - 1) := by
    have hk : affineDim C + (n - 1 - affineDim C) = n - 1 := by
      change affineDim C + 1 < n at hdim
      omega
    calc
      (U ε).card ≤ (V ×ˢ W).card := Finset.card_image_le
      _ = V.card * W.card := Finset.card_product _ _
      _ ≤ 2 ^ affineDim C * 2 ^ (n - 1 - affineDim C) :=
        Nat.mul_le_mul (hV.trans hCbound) hW
      _ = 2 ^ (n - 1) := by rw [← pow_add, hk]
  letI : Fintype ↥(P.extremePoints ℝ) := (polytope_vertices hP.1).1.fintype
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ x : ↥(P.extremePoints ℝ), t x.val = b ∨ t x.val = 1 →
        ∃ v ∈ U ε, Illuminates P v x.val := by
    rw [Filter.eventually_all]
    intro x
    by_cases hx : t x.val = b ∨ t x.val = 1
    · obtain ⟨u, hu, htan⟩ :=
        upper_vertex_tangent (by omega) hP hnt ht hab hb hvals x.property hx
      obtain ⟨v, hv, s, hs, hvs⟩ := hrel u hu
      obtain ⟨w, hw, hwne, z, hz, r, hr, hint⟩ := hquot x.val x.property hx
      have hl := eventual_lift hconv hwne hs hr (hvs z hz) htan hint
      filter_upwards [hl] with ε hε
      intro _
      exact ⟨v + ε • w, Finset.mem_image.mpr
        ⟨(v, w), Finset.mem_product.mpr ⟨hv, hw⟩, rfl⟩, hε⟩
    · exact Filter.Eventually.of_forall fun _ h => (hx h).elim
  obtain ⟨ε, hε⟩ := hev.exists
  refine ⟨U ε, hcard ε, ?_⟩
  intro x hx
  exact hε ⟨x, hx.1⟩ hx.2

private lemma first_layer_min {n : ℕ}
    {P : Set (Fin n → ℝ)} {t : (Fin n → ℝ) →ᵃ[ℝ] ℝ}
    {a b : ℝ} (hab : a < b) (hb : b < 1)
    (hvals : t '' (P.extremePoints ℝ) ⊆ {0, a, b, 1}) :
    ∀ x ∈ P.extremePoints ℝ, 0 < t x → a ≤ t x := by
  intro x hx hpos
  have h := hvals ⟨x, hx, rfl⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with h | h | h | h <;> linarith

private lemma two_halves {n : ℕ} (hn : 1 ≤ n) {i j : ℕ}
    (hi : i < 2 ^ (n - 1)) (hj : j ≤ 2 ^ (n - 1)) :
    i + j < 2 ^ n := by
  have he : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
    calc
      (2 : ℕ) ^ n = 2 ^ ((n - 1) + 1) := by rw [Nat.sub_add_cancel hn]
      _ = _ := by rw [pow_succ, mul_two]
  rw [he]
  omega

private lemma four_height_strict {n : ℕ} (hn : 3 ≤ n)
    {P : Set (Fin n → ℝ)} (hP : IsFullDimPolytope P)
    (hnt : HasNoTriangularTwoFace P)
    {t : (Fin n → ℝ) →ᵃ[ℝ] ℝ} (ht : IsNormalizedFacetSlack P t)
    (hfour : HasAtMostFourHeightsHalf P {x ∈ P | t x = 0})
    (hBbound : relIlluminationNumber {x ∈ P | t x = 0} < 2 ^ (n - 1))
    (hCpos : 0 < relIlluminationNumber {x ∈ P | t x = 1})
    (hCbound : relIlluminationNumber {x ∈ P | t x = 1} ≤
      2 ^ affineDim {x ∈ P | t x = 1}) :
    illuminationNumber P < 2 ^ n := by
  let B := {x ∈ P | t x = 0}
  let C := {x ∈ P | t x = 1}
  have hn1 : 1 ≤ n := by omega
  have hmin : (∀ y ∈ P, 0 ≤ t y) ∧ ∃ y ∈ P, t y = 0 :=
    ⟨fun y hy => (ht.1 y hy).1, ht.2.1⟩
  have hmax : (∀ y ∈ P, t y ≤ 1) ∧ ∃ y ∈ P, t y = 1 :=
    ⟨fun y hy => (ht.1 y hy).2, ht.2.2.1⟩
  have hdim : affineDim C < n := opposite_dim_lt ht
  have hCweak : relIlluminationNumber C ≤ 2 ^ (n - 1) := by
    apply hCbound.trans
    apply Nat.pow_le_pow_right (by decide)
    change affineDim C ≤ n - 1
    omega
  have heasy :
      (t '' (P.extremePoints ℝ)).ncard ≤ 3 ∨
      ((t '' (P.extremePoints ℝ)).ncard ≤ 4 ∧ IsFacet P C) →
      illuminationNumber P < 2 ^ n := by
    intro hh
    have h := lemma_2_3_c hn1 hP hnt t hmin hmax
      (by norm_num) ht.2.2.2 hh
    exact lt_of_le_of_lt h (two_halves hn1 hBbound hCweak)
  rcases hfour t ht rfl with hthree | ⟨a, b, ha, hab, hb, hhalf, hvals⟩
  · exact heasy (Or.inl hthree)
  by_cases hcf : IsFacet P C
  · exact heasy (Or.inr ⟨four_ncard hvals, hcf⟩)
  have hsmall : affineDim C + 1 < n := by
    by_contra! h
    apply hcf
    have hop := opposite_face ht
    refine ⟨hop.1, hop.2, ?_⟩
    rw [full_affineDim hP]
    change affineDim C + 1 = n
    omega
  obtain ⟨U, hU, hcoverU⟩ :=
    lemma_2_3_c_first_layer hn1 hP hnt t hmin hmax (by norm_num)
      ht.2.2.2 ha (hab.trans hb) (first_layer_min hab hb hvals)
  obtain ⟨V, hV, hcoverV⟩ :=
    upper_layer_cover hn hP hnt ht hab hb hhalf hvals hsmall hCpos hCbound
  have hcard : (U ∪ V).card < 2 ^ n := by
    exact lt_of_le_of_lt (Finset.card_union_le _ _)
      (two_halves hn1 (lt_of_le_of_lt hU hBbound) hV)
  have hboth : IlluminatesSet P (U ∪ V) (P.extremePoints ℝ) := by
    intro x hx
    have h := hvals ⟨x, hx, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h0 | ha' | hb' | h1
    · obtain ⟨u, hu, hit⟩ := hcoverU x (Or.inl ⟨hx.1, h0⟩)
      exact ⟨u, Finset.mem_union_left _ hu, hit⟩
    · obtain ⟨u, hu, hit⟩ := hcoverU x (Or.inr ⟨hx, ha'⟩)
      exact ⟨u, Finset.mem_union_left _ hu, hit⟩
    · obtain ⟨v, hv, hit⟩ := hcoverV x ⟨hx, Or.inl hb'⟩
      exact ⟨v, Finset.mem_union_right _ hv, hit⟩
    · obtain ⟨v, hv, hit⟩ := hcoverV x ⟨hx, Or.inr h1⟩
      exact ⟨v, Finset.mem_union_right _ hv, hit⟩
  exact lt_of_le_of_lt
    (illumination_le_of_cover le_rfl (vertex_cover hP.1 hboth)) hcard

private lemma face_inductive_bound {n : ℕ}
    {P G : Set (Fin n → ℝ)}
    (hP : IsFullDimPolytope P) (hnt : HasNoTriangularTwoFace P)
    (hloc : LocalFour P) (hG : IsFace P G) (hd : affineDim G < n)
    (ih : ∀ m < n, 1 ≤ m → ∀ Q : Set (Fin m → ℝ),
      IsFullDimPolytope Q → HasNoTriangularTwoFace Q →
      LocalFour Q → SharpBound Q) :
    relIlluminationNumber G ≤ 2 ^ affineDim G ∧
    (relIlluminationNumber G = 2 ^ affineDim G →
      ∀ F, IsTwoFace P F → F ⊆ G → IsParallelogram F) := by
  rcases face_model hP hnt hloc hG with ⟨hzero, hrel⟩ |
    ⟨hpos, Q, hQ, hntQ, hlocQ, hrel, hpar⟩
  · refine ⟨by simp [hzero, hrel], ?_⟩
    intro _ F hF hsub
    have hspan : vectorSpan ℝ F ≤ vectorSpan ℝ G :=
      vectorSpan_mono ℝ hsub
    have hle : affineDim F ≤ affineDim G := Submodule.finrank_mono hspan
    have he := hF.2
    omega
  · have hb := ih _ hd hpos Q hQ hntQ hlocQ
    rw [hrel]
    exact ⟨hb.1, fun he => hpar (hb.2.mp he)⟩

private lemma local_four_induction (n : ℕ) (hn : 1 ≤ n)
    (P : Set (Fin n → ℝ)) (hP : IsFullDimPolytope P)
    (hnt : HasNoTriangularTwoFace P) (hloc : LocalFour P) :
    SharpBound P := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hpar : IsParallelotope P
    · have he := parallelotope_illuminationNumber hn hpar
      exact ⟨he.le, fun _ => hpar, fun _ => he⟩
    apply sharp_of_strict hpar
    by_cases hz : IsZonotope P
    · exact nonparallelotope_zonotope_illuminationNumber hn hP hz hpar
    obtain ⟨F, hF, hbad⟩ := bad_face_of_not_zonotope hn hP hz
    have hn2 : 2 ≤ n := by
      have hle := face_dim_le F
      rw [hF.2] at hle
      exact hle
    by_cases he2 : n = 2
    · subst n
      have hu := (lemma_2_2_a hP).1 hpar
      norm_num
      omega
    have hn3 : 3 ≤ n := by omega
    obtain ⟨B, hB, hFB⟩ := bad_facet_exists hn3 hP hF
    have hfour := hloc B hB ⟨F, hF, hFB, hbad⟩
    obtain ⟨t, ht, heB⟩ := normalized_slack_exists hP hB
    have hdimB : affineDim B + 1 = n := by
      rw [hB.2.2, full_affineDim hP]
    have hBbound := face_inductive_bound hP hnt hloc hB.1 (by omega) ih
    have hBstrict : relIlluminationNumber B < 2 ^ (n - 1) := by
      have he : n - 1 = affineDim B := by omega
      rw [he]
      exact lt_of_le_of_ne hBbound.1
        (fun heq => hbad (hBbound.2 heq F hF hFB))
    have hCbound := face_inductive_bound hP hnt hloc
      (opposite_face ht).1 (opposite_dim_lt ht) ih
    apply four_height_strict hn3 hP hnt ht
    · rwa [heB]
    · rwa [heB]
    · exact face_illumination_pos hP hnt hloc (opposite_face ht).1
    · exact hCbound.1

/-- **Lemma 2.4(i):** If for every facet `B` containing a nonparallelogram `2`-face, `t_B`
satisfies the four-height `b ≥ 1/2` condition, then `I(P) ≤ 2^n` with equality iff `P` is a
parallelotope. -/
theorem lemma_2_4_i {n : ℕ} (hn : 1 ≤ n)
    {P : Set (Fin n → ℝ)} (hP : IsFullDimPolytope P) (hnt : HasNoTriangularTwoFace P)
    (h4 : ∀ B : Set (Fin n → ℝ), IsFacet P B →
      (∃ F : Set (Fin n → ℝ), IsTwoFace P F ∧ F ⊆ B ∧ ¬ IsParallelogram F) →
      HasAtMostFourHeightsHalf P B) :
    illuminationNumber P ≤ 2 ^ n ∧
    (illuminationNumber P = 2 ^ n ↔ IsParallelotope P) := by
  exact local_four_induction n hn P hP hnt h4

/-- **Lemma 2.4(ii):** If every `2`-face of `P` is a parallelogram or has `≥ 5` vertices, and
for every facet `B` containing a `2`-face with `≥ 5` vertices, `t_B` satisfies the four-height
`b ≥ 1/2` condition, then `I(P) ≤ 2^n` with equality iff `P` is a parallelotope. -/
theorem lemma_2_4_ii {n : ℕ} (hn : 1 ≤ n)
    {P : Set (Fin n → ℝ)} (hP : IsFullDimPolytope P) (hnt : HasNoTriangularTwoFace P)
    (h2f : ∀ F : Set (Fin n → ℝ), IsTwoFace P F →
      IsParallelogram F ∨ 5 ≤ (F.extremePoints ℝ).ncard)
    (h4 : ∀ B : Set (Fin n → ℝ), IsFacet P B →
      (∃ F : Set (Fin n → ℝ), IsTwoFace P F ∧ F ⊆ B ∧ 5 ≤ (F.extremePoints ℝ).ncard) →
      HasAtMostFourHeightsHalf P B) :
    illuminationNumber P ≤ 2 ^ n ∧
    (illuminationNumber P = 2 ^ n ↔ IsParallelotope P) := by
  apply lemma_2_4_i hn hP hnt
  intro B hB hbad
  obtain ⟨F, hF, hFB, hnp⟩ := hbad
  exact h4 B hB ⟨F, hF, hFB, (h2f F hF).resolve_left hnp⟩

end LatticeVolumesIllumination.Sec2
