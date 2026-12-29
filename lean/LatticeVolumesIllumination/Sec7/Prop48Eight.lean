-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LatticeVolumesIllumination.Sec5.FiveReflected

/-!
# Section 7.1: Forty-Eight Sums Give Eight Lights (Proposition 7.1)

Proves `proposition_7_1_proof`: for reflected six-point `F ⊂ int(K)` and finite `Y ⊂ ∂K`,
`|F + Y| ≤ 48 → m(Y) ≤ 8`. Uses `HenningYeoLinear4Uniform` (via `theorem_1_4_b_proof`) and
`StehlikTauCritical`.
-/

open Set Finset
open scoped Pointwise Classical

@[expose] public section

namespace LatticeVolumesIllumination.Sec7

/-! ### Elementary Euclidean dot product and squared distance -/

private def dot {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, x i * y i

private def sqDist {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (y i - x i) ^ 2

private lemma dot_comm {d : ℕ} (x y : Fin d → ℝ) : dot x y = dot y x := by
  simp only [dot, mul_comm]

private lemma dot_add_right {d : ℕ} (x y z : Fin d → ℝ) :
    dot x (y + z) = dot x y + dot x z := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma dot_sub_right {d : ℕ} (x y z : Fin d → ℝ) :
    dot x (y - z) = dot x y - dot x z := by
  simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma dot_smul_right {d : ℕ} (c : ℝ) (x y : Fin d → ℝ) :
    dot x (c • y) = c * dot x y := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma dot_add_left {d : ℕ} (x y z : Fin d → ℝ) :
    dot (x + y) z = dot x z + dot y z := by
  rw [dot_comm, dot_add_right, dot_comm z x, dot_comm z y]

private lemma dot_sub_left {d : ℕ} (x y z : Fin d → ℝ) :
    dot (x - y) z = dot x z - dot y z := by
  rw [dot_comm, dot_sub_right, dot_comm z x, dot_comm z y]

private lemma dot_smul_left {d : ℕ} (c : ℝ) (x y : Fin d → ℝ) :
    dot (c • x) y = c * dot x y := by
  rw [dot_comm, dot_smul_right, dot_comm]

private lemma dot_neg_left {d : ℕ} (x y : Fin d → ℝ) :
    dot (-x) y = -dot x y := by
  simp only [dot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

private lemma dot_neg_right {d : ℕ} (x y : Fin d → ℝ) :
    dot x (-y) = -dot x y := by
  rw [dot_comm, dot_neg_left, dot_comm]

private lemma dot_zero_left {d : ℕ} (y : Fin d → ℝ) : dot 0 y = 0 := by
  simp [dot]

private lemma dot_zero_right {d : ℕ} (x : Fin d → ℝ) : dot x 0 = 0 := by
  simp [dot]

private lemma dot_self_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ dot x x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private lemma dot_self_pos {d : ℕ} {x : Fin d → ℝ} (hx : x ≠ 0) : 0 < dot x x := by
  have hne : ∃ i : Fin d, x i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hx (funext h)
  obtain ⟨i, hi⟩ := hne
  have hpos : 0 < x i * x i := mul_self_pos.mpr hi
  have hle : x i * x i ≤ dot x x :=
    Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
  linarith

private lemma sqDist_eq_dot {d : ℕ} (x y : Fin d → ℝ) :
    sqDist x y = dot (y - x) (y - x) := by
  simp only [sqDist, dot, Pi.sub_apply, sq]

private lemma sqDist_nonneg {d : ℕ} (x y : Fin d → ℝ) : 0 ≤ sqDist x y :=
  Finset.sum_nonneg fun i _ => sq_nonneg _

private lemma sqDist_pos {d : ℕ} {x y : Fin d → ℝ} (hxy : x ≠ y) : 0 < sqDist x y := by
  rw [sqDist_eq_dot]
  exact dot_self_pos (sub_ne_zero.mpr hxy.symm)

private lemma nsmul_eq_real_smul {d : ℕ} (n : ℕ) (x : Fin d → ℝ) :
    n • x = (n : ℝ) • x := by
  ext i
  simp

private lemma eq_of_card_le_one {α : Type*} {s : Finset α} (hs : s.card ≤ 1)
    {a b : α} (ha : a ∈ s) (hb : b ∈ s) : a = b := by
  by_contra hne
  have hsub : ({a, b} : Finset α) ⊆ s := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact ha
    · rw [Finset.mem_singleton.mp hx']; exact hb
  have hcard : ({a, b} : Finset α).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
  have := Finset.card_le_card hsub
  omega

private lemma continuous_finset_sum' {α ι β : Type*} [TopologicalSpace α]
    [NormedAddCommGroup β]
    (s : Finset ι) {f : ι → α → β} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using (continuous_const : Continuous (fun _ : α => (0 : β)))
  | @insert a s ha ih =>
    have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : Continuous (fun x => ∑ i ∈ s, f i x) :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = f a + fun x => ∑ i ∈ s, f i x := by
      ext x
      simp only [Finset.sum_insert ha, Pi.add_apply]
    rw [h1]
    exact hfa.add hfs

private lemma continuous_dot_left {d : ℕ} (y : Fin d → ℝ) :
    Continuous (fun x : Fin d → ℝ => dot x y) := by
  unfold dot
  exact continuous_finset_sum' _ fun i _ => (continuous_apply i).mul continuous_const

private lemma continuous_dot_right {d : ℕ} (x : Fin d → ℝ) :
    Continuous (fun y : Fin d → ℝ => dot x y) := by
  unfold dot
  exact continuous_finset_sum' _ fun i _ => continuous_const.mul (continuous_apply i)

private lemma continuous_sqDist_right {d : ℕ} (x : Fin d → ℝ) :
    Continuous (fun y : Fin d → ℝ => sqDist x y) := by
  unfold sqDist
  exact continuous_finset_sum' _ fun i _ => ((continuous_apply i).sub continuous_const).pow 2

/-! ### Convex body, interior, closure, and illumination helpers -/

private lemma frontier_subset_body {d : ℕ} {K : Set (Fin d → ℝ)} (hK : IsConvexBody K) :
    frontier K ⊆ K :=
  fun _ hx => hK.2.1.isClosed.closure_eq ▸ hx.1

private lemma convex_combo_mem_interior {d : ℕ} {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {x y : Fin d → ℝ} (hx : x ∈ K) (hy : y ∈ interior K) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (1 - t) • x + t • y ∈ interior K := by
  rcases Metric.isOpen_iff.mp isOpen_interior y hy with ⟨r, hr, hball⟩
  have hballK : Metric.ball y r ⊆ K := hball.trans interior_subset
  refine mem_interior.mpr ⟨Metric.ball ((1 - t) • x + t • y) (t * r), ?_,
    Metric.isOpen_ball, Metric.mem_ball_self (mul_pos ht0 hr)⟩
  intro z hz
  let w : Fin d → ℝ := y + t⁻¹ • (z - ((1 - t) • x + t • y))
  have hw_ball : w ∈ Metric.ball y r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : w - y = t⁻¹ • (z - ((1 - t) • x + t • y)) := by
      simp [w]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht0)]
    have hz' : ‖z - ((1 - t) • x + t • y)‖ < t * r := by
      simpa [Metric.mem_ball, dist_eq_norm] using hz
    calc t⁻¹ * ‖z - ((1 - t) • x + t • y)‖
        < t⁻¹ * (t * r) := mul_lt_mul_of_pos_left hz' (inv_pos.mpr ht0)
      _ = r := inv_mul_cancel_left₀ ht0.ne' r
  have hz_eq : z = (1 - t) • x + t • w := by
    ext i
    simp only [w, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp [ht0.ne']
    ring
  rw [hz_eq]
  exact hK.1 hx (hballK hw_ball) (by linarith) (le_of_lt ht0) (by ring)

private lemma interior_convex {d : ℕ} {K : Set (Fin d → ℝ)} (hK : IsConvexBody K) :
    Convex ℝ (interior K) := by
  intro x hx y hy a b ha hb hab
  by_cases hb0 : b = 0
  · have ha1 : a = 1 := by linarith
    simpa [ha1, hb0] using hx
  · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    have hb_le : b ≤ 1 := by linarith
    have ha_eq : a = 1 - b := by linarith
    rw [ha_eq]
    exact convex_combo_mem_interior hK (interior_subset hx) hy hb_pos hb_le

private lemma closure_interior_eq {d : ℕ} {K : Set (Fin d → ℝ)} (hK : IsConvexBody K) :
    closure (interior K) = K := by
  apply Set.Subset.antisymm
  · exact (closure_mono interior_subset).trans hK.2.1.isClosed.closure_eq.subset
  · intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨u₀, hu₀⟩ := hK.2.2
    let t : ℝ := min 1 (ε / (2 * (‖u₀ - x‖ + 1)))
    have hden : 0 < ‖u₀ - x‖ + 1 := by positivity
    have ht0 : 0 < t := lt_min zero_lt_one (div_pos hε (by linarith))
    have ht1 : t ≤ 1 := min_le_left _ _
    have ht2 : t ≤ ε / (2 * (‖u₀ - x‖ + 1)) := min_le_right _ _
    refine ⟨(1 - t) • x + t • u₀, convex_combo_mem_interior hK hx hu₀ ht0 ht1, ?_⟩
    have hsub : x - ((1 - t) • x + t • u₀) = -(t • (u₀ - x)) := by
      ext i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      ring
    rw [dist_eq_norm, hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
    have hmul : t * (2 * (‖u₀ - x‖ + 1)) ≤ ε := (le_div_iff₀ (by linarith)).mp ht2
    have hnorm_nn : 0 ≤ ‖u₀ - x‖ := norm_nonneg _
    nlinarith

private lemma illuminates_of_add_mem_interior {d : ℕ} {K : Set (Fin d → ℝ)}
    {x v : Fin d → ℝ} (hx : x ∈ frontier K) (hmem : x + v ∈ interior K) :
    Illuminates K v x :=
  ⟨fun hv => hx.2 (by simpa [hv] using hmem), 1, zero_lt_one, by simpa using hmem⟩

private lemma illuminates_of_reflected_sum {d : ℕ} {K : Set (Fin d → ℝ)}
    {p f y : Fin d → ℝ} (hy : y ∈ frontier K) (hp : p - f ∈ interior K) :
    Illuminates K (p - (f + y)) y := by
  apply illuminates_of_add_mem_interior hy
  have h : y + (p - (f + y)) = p - f := by
    ext i
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [h]
  exact hp

private lemma minLights_empty {d : ℕ} (K : Set (Fin d → ℝ)) :
    minLights K (∅ : Set (Fin d → ℝ)) = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact Nat.sInf_le ⟨∅, le_rfl, fun x hx => False.elim hx⟩

private lemma minLights_set_nonempty {d : ℕ} {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {X : Finset (Fin d → ℝ)} (hX : (X : Set (Fin d → ℝ)) ⊆ frontier K) :
    {n : ℕ | ∃ U : Finset (Fin d → ℝ), U.card ≤ n ∧ IlluminatesSet K U (X : Set (Fin d → ℝ))}.Nonempty := by
  obtain ⟨u₀, hu₀⟩ := hK.2.2
  refine ⟨(X.image (fun x => u₀ - x)).card, X.image (fun x => u₀ - x), le_rfl, ?_⟩
  intro x hx
  refine ⟨u₀ - x, Finset.mem_image_of_mem _ hx, ?_⟩
  apply illuminates_of_add_mem_interior (hX hx)
  have h : x + (u₀ - x) = u₀ := by
    ext i
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [h]
  exact hu₀

private lemma exists_minLights_cover {d : ℕ} {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {X : Finset (Fin d → ℝ)} (hX : (X : Set (Fin d → ℝ)) ⊆ frontier K) :
    ∃ U : Finset (Fin d → ℝ), U.card ≤ minLights K (X : Set (Fin d → ℝ)) ∧
      IlluminatesSet K U (X : Set (Fin d → ℝ)) :=
  Nat.sInf_mem (minLights_set_nonempty hK hX)

private lemma minLights_le_of_cover {d : ℕ} {K : Set (Fin d → ℝ)}
    {X : Set (Fin d → ℝ)} {U : Finset (Fin d → ℝ)}
    (hU : IlluminatesSet K U X) :
    minLights K X ≤ U.card :=
  Nat.sInf_le ⟨U, le_rfl, hU⟩

private lemma minLights_mono {d : ℕ} {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {X₁ X₂ : Finset (Fin d → ℝ)} (hsub : X₁ ⊆ X₂)
    (hX₂ : (X₂ : Set (Fin d → ℝ)) ⊆ frontier K) :
    minLights K (X₁ : Set (Fin d → ℝ)) ≤ minLights K (X₂ : Set (Fin d → ℝ)) := by
  obtain ⟨U, hUcard, hU⟩ := exists_minLights_cover hK hX₂
  exact (minLights_le_of_cover fun x hx => hU x (hsub hx)).trans hUcard

private lemma minLights_pos_of_nonempty {d : ℕ} {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {X : Finset (Fin d → ℝ)} (hXne : X.Nonempty)
    (hX : (X : Set (Fin d → ℝ)) ⊆ frontier K) :
    1 ≤ minLights K (X : Set (Fin d → ℝ)) := by
  obtain ⟨U, hUcard, hU⟩ := exists_minLights_cover hK hX
  obtain ⟨x, hx⟩ := hXne
  obtain ⟨u, hu, _⟩ := hU x hx
  have hpos : 1 ≤ U.card := Finset.card_pos.mpr ⟨u, hu⟩
  omega

private lemma minLights_union_le {d : ℕ} {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {X₁ X₂ : Finset (Fin d → ℝ)}
    (hX₁ : (X₁ : Set (Fin d → ℝ)) ⊆ frontier K)
    (hX₂ : (X₂ : Set (Fin d → ℝ)) ⊆ frontier K) :
    minLights K ((X₁ ∪ X₂ : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ≤
      minLights K (X₁ : Set (Fin d → ℝ)) + minLights K (X₂ : Set (Fin d → ℝ)) := by
  obtain ⟨U₁, hU₁card, hU₁⟩ := exists_minLights_cover hK hX₁
  obtain ⟨U₂, hU₂card, hU₂⟩ := exists_minLights_cover hK hX₂
  have hcov : IlluminatesSet K (U₁ ∪ U₂) ((X₁ ∪ X₂ : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · obtain ⟨u, hu, hil⟩ := hU₁ x hx1
      exact ⟨u, Finset.mem_union_left _ hu, hil⟩
    · obtain ⟨u, hu, hil⟩ := hU₂ x hx2
      exact ⟨u, Finset.mem_union_right _ hu, hil⟩
  calc minLights K ((X₁ ∪ X₂ : Finset (Fin d → ℝ)) : Set (Fin d → ℝ))
      ≤ (U₁ ∪ U₂).card := minLights_le_of_cover hcov
    _ ≤ U₁.card + U₂.card := Finset.card_union_le U₁ U₂
    _ ≤ minLights K (X₁ : Set (Fin d → ℝ)) + minLights K (X₂ : Set (Fin d → ℝ)) :=
        Nat.add_le_add hU₁card hU₂card

/-! ### Finite convex hull, Euclidean separation, and generic perturbation -/

private def finsetConvexHull {d : ℕ} (S : Finset (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  {x | ∃ w : (Fin d → ℝ) → ℝ,
    (∀ s ∈ S, 0 ≤ w s) ∧ (∑ s ∈ S, w s = 1) ∧ ∑ s ∈ S, w s • s = x}

private lemma mem_finsetConvexHull_of_mem {d : ℕ} {S : Finset (Fin d → ℝ)} {s : Fin d → ℝ}
    (hs : s ∈ S) : s ∈ finsetConvexHull S := by
  refine ⟨fun y => if y = s then 1 else 0, ?_, ?_, ?_⟩
  · intro y _
    dsimp only
    split_ifs <;> norm_num
  · simp [Finset.sum_ite_eq', hs]
  · have h : ∀ y ∈ S, (if y = s then (1 : ℝ) else 0) • y = if y = s then y else 0 := by
      intro y _
      split_ifs <;> simp
    rw [Finset.sum_congr rfl h, Finset.sum_ite_eq', if_pos hs]

private lemma convex_finsetConvexHull {d : ℕ} (S : Finset (Fin d → ℝ)) :
    Convex ℝ (finsetConvexHull S) := by
  rintro x ⟨wx, hwx0, hwx1, hwx⟩ y ⟨wy, hwy0, hwy1, hwy⟩ a b ha hb hab
  refine ⟨fun s => a * wx s + b * wy s, ?_, ?_, ?_⟩
  · intro s hs
    exact add_nonneg (mul_nonneg ha (hwx0 s hs)) (mul_nonneg hb (hwy0 s hs))
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hwx1, hwy1]
    linarith
  · calc ∑ s ∈ S, (a * wx s + b * wy s) • s
        = ∑ s ∈ S, (a • (wx s • s) + b • (wy s • s)) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [add_smul, mul_smul, mul_smul]
      _ = a • (∑ s ∈ S, wx s • s) + b • (∑ s ∈ S, wy s • s) := by
          rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]
      _ = a • x + b • y := by rw [hwx, hwy]

private lemma isCompact_finsetConvexHull {d : ℕ} (S : Finset (Fin d → ℝ)) :
    IsCompact (finsetConvexHull S) := by
  let simpSet : Set (S → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i : S, w i = 1}
  have hcl : IsClosed simpSet := by
    have h1 : IsClosed {w : S → ℝ | ∀ i, 0 ≤ w i} := by
      have : {w : S → ℝ | ∀ i, 0 ≤ w i} = ⋂ i : S, {w : S → ℝ | 0 ≤ w i} := by
        ext w; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {w : S → ℝ | ∑ i : S, w i = 1} :=
      isClosed_eq (continuous_finset_sum' _ fun i _ => continuous_apply i) continuous_const
    exact h1.inter h2
  have hsub : simpSet ⊆ Metric.closedBall (0 : S → ℝ) 1 := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (hw.1 i)]
    calc w i ≤ ∑ j : S, w j := Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
      _ = 1 := hw.2
  have hcomp : IsCompact simpSet := (isCompact_closedBall (0 : S → ℝ) 1).of_isClosed_subset hcl hsub
  let φ : (S → ℝ) → (Fin d → ℝ) := fun w => ∑ i : S, w i • i.1
  have hcont : Continuous φ := by
    change Continuous (fun w : S → ℝ => ∑ i : S, w i • i.1)
    exact continuous_finset_sum' _ fun i _ => (continuous_apply i).smul continuous_const
  have himg : φ '' simpSet = finsetConvexHull S := by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      let w' : (Fin d → ℝ) → ℝ := fun y => if hy : y ∈ S then w ⟨y, hy⟩ else 0
      refine ⟨w', ?_, ?_, ?_⟩
      · intro s hs
        simpa [w', hs] using hw.1 ⟨s, hs⟩
      · rw [← Finset.sum_coe_sort S w']
        have h : ∀ i : S, w' i.1 = w i := fun i => by simp [w', i.2]
        simp_rw [h]
        exact hw.2
      · rw [← Finset.sum_coe_sort S (fun y => w' y • y)]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [w', i.2]
    · rintro ⟨w, hw0, hw1, hwx⟩
      refine ⟨fun i : S => w i.1, ⟨fun i => hw0 i.1 i.2, ?_⟩, ?_⟩
      · exact (Finset.sum_coe_sort S w).trans hw1
      · exact (Finset.sum_coe_sort S (fun y => w y • y)).trans hwx
  rw [← himg]
  exact hcomp.image hcont

private lemma not_mem_finsetConvexHull_erase_of_critical {d : ℕ}
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {Z : Finset (Fin d → ℝ)} (hZ : (Z : Set (Fin d → ℝ)) ⊆ frontier K)
    (hcrit : IsCriticalSet K Z) {z : Fin d → ℝ} (hz : z ∈ Z) :
    z ∉ finsetConvexHull (Z.erase z) := by
  rintro ⟨w, hw0, hw1, hwz⟩
  have hex_pos : ∃ y₀ ∈ Z.erase z, 0 < w y₀ := by
    by_contra h
    push_neg at h
    have hzero : ∑ y ∈ Z.erase z, w y = 0 :=
      Finset.sum_eq_zero fun y hy => le_antisymm (h y hy) (hw0 y hy)
    linarith
  obtain ⟨y₀, hy₀, hwy₀_pos⟩ := hex_pos
  have hwy₀_le : w y₀ ≤ 1 := by
    calc w y₀ ≤ ∑ y ∈ Z.erase z, w y := Finset.single_le_sum hw0 hy₀
      _ = 1 := hw1
  have hwy₀_lt : w y₀ < 1 := by
    by_contra hge
    have hwy₀_eq : w y₀ = 1 := le_antisymm hwy₀_le (not_lt.mp hge)
    have hrest_sum : ∑ y ∈ (Z.erase z).erase y₀, w y = 0 := by
      have hsplit := Finset.add_sum_erase (Z.erase z) w hy₀
      linarith
    have hrest_zero : ∀ y ∈ (Z.erase z).erase y₀, w y = 0 := by
      intro y hy
      have hle : w y ≤ ∑ x ∈ (Z.erase z).erase y₀, w x :=
        Finset.single_le_sum (fun x hx => hw0 x (Finset.mem_of_mem_erase hx)) hy
      linarith [hw0 y (Finset.mem_of_mem_erase hy)]
    have hz_eq_y₀ : z = y₀ := by
      rw [← hwz, ← Finset.add_sum_erase (Z.erase z) (fun y => w y • y) hy₀]
      have hsz : ∑ y ∈ (Z.erase z).erase y₀, w y • y = 0 :=
        Finset.sum_eq_zero fun y hy => by simp [hrest_zero y hy]
      simp [hsz, hwy₀_eq]
    exact (Finset.mem_erase.mp hy₀).1 hz_eq_y₀.symm
  have hZerase : ((Z.erase z : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ⊆ frontier K := by
    intro y hy
    exact hZ (Finset.mem_of_mem_erase hy)
  obtain ⟨U, hUcard, hU⟩ := exists_minLights_cover hK hZerase
  obtain ⟨u, hu, hu_ne, s, hs_pos, hys_int⟩ := hU y₀ hy₀
  have hrem_pos : 0 < 1 - w y₀ := by linarith
  have hrem_sum : ∑ y ∈ (Z.erase z).erase y₀, w y = 1 - w y₀ := by
    have hsplit := Finset.add_sum_erase (Z.erase z) w hy₀
    linarith
  let q : Fin d → ℝ := (1 - w y₀)⁻¹ • ∑ y ∈ (Z.erase z).erase y₀, w y • y
  have hqK : q ∈ K := by
    have hq_eq : q = ∑ y ∈ (Z.erase z).erase y₀, ((1 - w y₀)⁻¹ * w y) • y := by
      simp only [q, Finset.smul_sum, smul_smul]
    rw [hq_eq]
    apply hK.1.sum_mem
    · intro y hy
      exact mul_nonneg (inv_nonneg.mpr hrem_pos.le) (hw0 y (Finset.mem_of_mem_erase hy))
    · rw [← Finset.mul_sum, hrem_sum, inv_mul_cancel₀ hrem_pos.ne']
    · intro y hy
      exact frontier_subset_body hK (hZ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)))
  have hcombo : z + (w y₀ * s) • u = (1 - w y₀) • q + w y₀ • (y₀ + s • u) := by
    have hsplit : z = w y₀ • y₀ + ∑ y ∈ (Z.erase z).erase y₀, w y • y :=
      hwz.symm.trans (Finset.add_sum_erase (Z.erase z) (fun y => w y • y) hy₀).symm
    have hq_cancel : (1 - w y₀) • q = ∑ y ∈ (Z.erase z).erase y₀, w y • y := by
      simp only [q, smul_smul, mul_inv_cancel₀ hrem_pos.ne', one_smul]
    rw [hsplit, hq_cancel]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have huz : Illuminates K u z := by
    refine ⟨hu_ne, w y₀ * s, mul_pos hwy₀_pos hs_pos, ?_⟩
    rw [hcombo]
    exact convex_combo_mem_interior hK hqK hys_int hwy₀_pos hwy₀_le
  have hcovZ : IlluminatesSet K U (Z : Set (Fin d → ℝ)) := by
    intro y hy
    by_cases hyz : y = z
    · exact ⟨u, hu, hyz ▸ huz⟩
    · exact hU y (Finset.mem_erase.mpr ⟨hyz, hy⟩)
  have hle : minLights K (Z : Set (Fin d → ℝ)) ≤ minLights K ((Z : Set (Fin d → ℝ)) \ {z}) := by
    calc minLights K (Z : Set (Fin d → ℝ))
        ≤ U.card := minLights_le_of_cover hcovZ
      _ ≤ minLights K ((Z.erase z : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := hUcard
      _ = minLights K ((Z : Set (Fin d → ℝ)) \ {z}) := by rw [Finset.coe_erase]
  exact not_lt.mpr hle (hcrit z hz)

private lemma nearest_point_sep {d : ℕ} {C : Set (Fin d → ℝ)} (hC : Convex ℝ C)
    {y w₀ : Fin d → ℝ} (hw₀ : w₀ ∈ C) (hmin : ∀ w ∈ C, sqDist y w₀ ≤ sqDist y w) :
    ∀ w ∈ C, 0 ≤ dot (w₀ - y) (w - w₀) := by
  intro w hw
  by_contra hlt
  push_neg at hlt
  set a : ℝ := dot (w₀ - y) (w - w₀)
  set b : ℝ := sqDist w₀ w
  have hb : 0 ≤ b := sqDist_nonneg w₀ w
  let t : ℝ := min 1 ((-a) / (b + 1))
  have ht0 : 0 < t := lt_min zero_lt_one (div_pos (by linarith) (by linarith))
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht2 : t ≤ (-a) / (b + 1) := min_le_right _ _
  have hmem : (1 - t) • w₀ + t • w ∈ C := hC hw₀ hw (by linarith) (le_of_lt ht0) (by ring)
  have hexp : sqDist y ((1 - t) • w₀ + t • w) = sqDist y w₀ + 2 * t * a + t ^ 2 * b := by
    simp only [sqDist, a, b, dot, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have htb : t * (b + 1) ≤ -a := (le_div_iff₀ (by linarith)).mp ht2
  have hlt_dist : sqDist y ((1 - t) • w₀ + t • w) < sqDist y w₀ := by
    rw [hexp]
    nlinarith
  exact not_lt.mpr (hmin _ hmem) hlt_dist

private lemma exists_strict_max_of_not_mem_finsetConvexHull {d : ℕ}
    {S : Finset (Fin d → ℝ)} {z : Fin d → ℝ} (hz : z ∉ finsetConvexHull S) :
    ∃ v : Fin d → ℝ, ∀ w ∈ S, dot v w < dot v z := by
  by_cases hS : S.Nonempty
  · obtain ⟨s₀, hs₀⟩ := hS
    have hCne : (finsetConvexHull S).Nonempty := ⟨s₀, mem_finsetConvexHull_of_mem hs₀⟩
    obtain ⟨w₀, hw₀, hmin⟩ :=
      (isCompact_finsetConvexHull S).exists_isMinOn hCne (continuous_sqDist_right z).continuousOn
    have hne : w₀ ≠ z := fun heq => hz (heq ▸ hw₀)
    refine ⟨z - w₀, fun w hw => ?_⟩
    have hsep := nearest_point_sep (convex_finsetConvexHull S) hw₀ (fun x hx => hmin hx)
      w (mem_finsetConvexHull_of_mem hw)
    have h1 : dot (z - w₀) (w - w₀) ≤ 0 := by
      have hneg : z - w₀ = -(w₀ - z) := by ext i; simp
      rw [hneg, dot_neg_left]
      linarith
    have h2 : dot (z - w₀) w ≤ dot (z - w₀) w₀ := by
      rw [dot_sub_right] at h1
      linarith
    have h3 : 0 < dot (z - w₀) (z - w₀) := dot_self_pos (sub_ne_zero.mpr hne.symm)
    rw [dot_sub_right] at h3
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    exact ⟨0, by simp⟩

private lemma exists_sep_open_convex {d : ℕ}
    {U T : Set (Fin d → ℝ)}
    (hUo : IsOpen U) (hUc : Convex ℝ U) (hUne : U.Nonempty)
    (hTc : Convex ℝ T) (hTne : T.Nonempty)
    (hdisj : Disjoint U T) :
    ∃ (v : Fin d → ℝ) (c : ℝ), v ≠ 0 ∧
      (∀ u ∈ U, c < dot v u) ∧ (∀ t ∈ T, dot v t ≤ c) := by
  let S : Set (Fin d → ℝ) := {x | ∃ u ∈ U, ∃ t ∈ T, x = u - t}
  obtain ⟨u₀, hu₀⟩ := hUne
  obtain ⟨t₀, ht₀⟩ := hTne
  have hx₀S : u₀ - t₀ ∈ S := ⟨u₀, hu₀, t₀, ht₀, rfl⟩
  set x₀ : Fin d → ℝ := u₀ - t₀
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    rintro x ⟨u, hu, t, ht, rfl⟩
    rcases Metric.isOpen_iff.mp hUo u hu with ⟨r, hr, hball⟩
    refine ⟨r, hr, fun y hy => ?_⟩
    refine ⟨y + t, hball ?_, t, ht, by ext i; simp⟩
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    have hsub : y + t - u = y - (u - t) := by ext i; simp; ring
    rw [hsub]
    exact hy
  have hS_conv : Convex ℝ S := by
    rintro _ ⟨u₁, hu₁, t₁, ht₁, rfl⟩ _ ⟨u₂, hu₂, t₂, ht₂, rfl⟩ a b ha hb hab
    refine ⟨a • u₁ + b • u₂, hUc hu₁ hu₂ ha hb hab, a • t₁ + b • t₂, hTc ht₁ ht₂ ha hb hab, ?_⟩
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have h0_not_S : (0 : Fin d → ℝ) ∉ S := by
    rintro ⟨u, hu, t, ht, h0⟩
    have hut : u = t := sub_eq_zero.mp h0.symm
    exact Set.disjoint_left.mp hdisj hu (hut ▸ ht)
  have hy_not_cl : ∀ n : ℕ, -(((n + 1 : ℕ) : ℝ)⁻¹ • x₀) ∉ closure S := by
    intro n hy
    set α : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹
    have hα : 0 < α := inv_pos.mpr (by positivity)
    rcases Metric.isOpen_iff.mp hS_open x₀ hx₀S with ⟨r, hr, hball⟩
    have hdist : ∃ s ∈ S, dist (-(α • x₀)) s < α * r :=
      Metric.mem_closure_iff.mp hy (α * r) (mul_pos hα hr)
    obtain ⟨s, hs, hds⟩ := hdist
    let z : Fin d → ℝ := x₀ + α⁻¹ • (-(α • x₀) - s)
    have hzS : z ∈ S := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : z - x₀ = α⁻¹ • (-(α • x₀) - s) := by simp [z]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα)]
      rw [dist_eq_norm] at hds
      calc α⁻¹ * ‖-(α • x₀) - s‖ < α⁻¹ * (α * r) := mul_lt_mul_of_pos_left hds (inv_pos.mpr hα)
        _ = r := inv_mul_cancel_left₀ hα.ne' r
    set lam : ℝ := α / (1 + α)
    have hlam0 : 0 ≤ lam := by positivity
    have h1lam0 : 0 ≤ 1 - lam := by
      have : lam < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      linarith
    have hzero : lam • z + (1 - lam) • s = 0 := by
      ext i
      simp only [z, lam, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply,
        smul_eq_mul]
      field_simp [hα.ne', (show (1 : ℝ) + α ≠ 0 by linarith)]
      ring
    exact h0_not_S (hzero ▸ hS_conv hzS hs hlam0 h1lam0 (by ring))
  have hex_unit : ∀ n : ℕ, ∃ v : Fin d → ℝ,
      dot v v = 1 ∧ ∀ x ∈ S, dot v (-(((n + 1 : ℕ) : ℝ)⁻¹ • x₀)) < dot v x := by
    intro n
    set y : Fin d → ℝ := -(((n + 1 : ℕ) : ℝ)⁻¹ • x₀)
    set D : ℝ := sqDist y x₀
    let B : Set (Fin d → ℝ) := closure S ∩ Metric.closedBall y (D + 1)
    have hB_comp : IsCompact B :=
      (isCompact_closedBall y (D + 1)).inter_left isClosed_closure
    have hx₀_B : x₀ ∈ B := by
      refine ⟨subset_closure hx₀S, ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm,
        pi_norm_le_iff_of_nonneg (by linarith [sqDist_nonneg y x₀])]
      intro i
      rw [Real.norm_eq_abs, Pi.sub_apply]
      have hsq : (x₀ i - y i) ^ 2 ≤ D :=
        Finset.single_le_sum (fun j _ => sq_nonneg (x₀ j - y j)) (Finset.mem_univ i)
      nlinarith [sq_abs (x₀ i - y i), sq_nonneg (|x₀ i - y i| - 1), abs_nonneg (x₀ i - y i)]
    obtain ⟨w₀, hw₀B, hminB⟩ :=
      hB_comp.exists_isMinOn ⟨x₀, hx₀_B⟩ (continuous_sqDist_right y).continuousOn
    have hmin_all : ∀ w ∈ closure S, sqDist y w₀ ≤ sqDist y w := by
      intro w hw
      by_cases hle : sqDist y w ≤ D
      · apply hminB
        refine ⟨hw, ?_⟩
        rw [Metric.mem_closedBall, dist_eq_norm,
          pi_norm_le_iff_of_nonneg (by linarith [sqDist_nonneg y x₀])]
        intro i
        rw [Real.norm_eq_abs, Pi.sub_apply]
        have hsq : (w i - y i) ^ 2 ≤ sqDist y w :=
          Finset.single_le_sum (fun j _ => sq_nonneg (w j - y j)) (Finset.mem_univ i)
        nlinarith [sq_abs (w i - y i), sq_nonneg (|w i - y i| - 1), abs_nonneg (w i - y i)]
      · exact (hminB hx₀_B).trans (le_of_lt (not_le.mp hle))
    have hne : w₀ ≠ y := by
      intro heq
      have hy_cl : y ∈ closure S := heq ▸ hw₀B.1
      exact hy_not_cl n hy_cl
    have hpos : 0 < sqDist y w₀ := sqDist_pos hne.symm
    set r : ℝ := Real.sqrt (sqDist y w₀)
    have hr : 0 < r := Real.sqrt_pos.mpr hpos
    refine ⟨r⁻¹ • (w₀ - y), ?_, ?_⟩
    · rw [dot_smul_left, dot_smul_right, ← sqDist_eq_dot]
      have hr2 : r * r = sqDist y w₀ := Real.mul_self_sqrt (le_of_lt hpos)
      field_simp [hr.ne']
      linarith
    · intro x hx
      have hsep := nearest_point_sep hS_conv.closure hw₀B.1 hmin_all x (subset_closure hx)
      have hdot_pos : 0 < dot (w₀ - y) (w₀ - y) := dot_self_pos (sub_ne_zero.mpr hne)
      have hlt : dot (w₀ - y) y < dot (w₀ - y) x := by
        rw [dot_sub_right] at hsep hdot_pos
        linarith
      rw [dot_smul_left, dot_smul_left]
      exact mul_lt_mul_of_pos_left hlt (inv_pos.mpr hr)
  choose vseq hv_unit hv_sep using hex_unit
  let sphere : Set (Fin d → ℝ) := {v | dot v v = 1}
  have hsphere_comp : IsCompact sphere := by
    have hcl : IsClosed sphere := by
      change IsClosed {v : Fin d → ℝ | ∑ i : Fin d, v i * v i = 1}
      exact isClosed_eq
        (continuous_finset_sum' _ fun i _ => (continuous_apply i).mul (continuous_apply i))
        continuous_const
    have hsub : sphere ⊆ Metric.closedBall (0 : Fin d → ℝ) 1 := by
      intro v hv
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Real.norm_eq_abs]
      have hsq : v i * v i ≤ 1 := by
        calc v i * v i ≤ dot v v :=
              Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
          _ = 1 := hv
      nlinarith [sq_abs (v i)]
    exact (isCompact_closedBall (0 : Fin d → ℝ) 1).of_isClosed_subset hcl hsub
  obtain ⟨v, hv_sph, φ, hφ_mono, hφ_tend⟩ := hsphere_comp.tendsto_subseq hv_unit
  have hv_ne : v ≠ 0 := by
    intro h0
    have : dot v v = 0 := by rw [h0, dot_zero_left]
    linarith [show dot v v = 1 from hv_sph]
  have hS_nonneg : ∀ x ∈ S, 0 ≤ dot v x := by
    intro x hx
    by_contra hlt
    push_neg at hlt
    set δ : ℝ := -(dot v x) / 2 with hδ_def
    have hδ : 0 < δ := by linarith
    have htend : Filter.Tendsto (fun k => dot (vseq (φ k)) x) Filter.atTop (nhds (dot v x)) :=
      (continuous_dot_left x).continuousAt.tendsto.comp hφ_tend
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp htend δ hδ
    set C : ℝ := ∑ i : Fin d, |x₀ i|
    have hC_nn : 0 ≤ C := Finset.sum_nonneg fun i _ => abs_nonneg _
    let k : ℕ := max K₁ (Nat.ceil (C / δ) + 1)
    have hk1 : K₁ ≤ k := le_max_left _ _
    have hk2 : Nat.ceil (C / δ) + 1 ≤ k := le_max_right _ _
    have hlt_k : dot (vseq (φ k)) x < -δ := by
      have hd := hK₁ k hk1
      rw [Real.dist_eq, abs_lt] at hd
      linarith
    have hge_k : -(((φ k + 1 : ℕ) : ℝ)⁻¹ * C) ≤ dot (vseq (φ k)) x := by
      have hsep_k := hv_sep (φ k) x hx
      rw [dot_neg_right, dot_smul_right] at hsep_k
      have habs : |dot (vseq (φ k)) x₀| ≤ C := by
        calc |dot (vseq (φ k)) x₀|
            ≤ ∑ i : Fin d, |vseq (φ k) i * x₀ i| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin d, |x₀ i| := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [abs_mul]
              have hvle : |vseq (φ k) i| ≤ 1 := by
                have hsq : vseq (φ k) i * vseq (φ k) i ≤ 1 := by
                  calc vseq (φ k) i * vseq (φ k) i
                      ≤ dot (vseq (φ k)) (vseq (φ k)) :=
                        Finset.single_le_sum (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
                    _ = 1 := hv_unit (φ k)
                nlinarith [sq_abs (vseq (φ k) i)]
              nlinarith [abs_nonneg (x₀ i)]
      have hpos_le : dot (vseq (φ k)) x₀ ≤ C := (abs_le.mp habs).2
      have hinv_pos : 0 < ((φ k + 1 : ℕ) : ℝ)⁻¹ := inv_pos.mpr (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hpos_le hinv_pos.le
      linarith
    have hφk_ge : k ≤ φ k := hφ_mono.id_le k
    have hstep : C / δ ≤ ((φ k + 1 : ℕ) : ℝ) := by
      have h1 : C / δ ≤ (Nat.ceil (C / δ) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (C / δ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : Nat.ceil (C / δ) ≤ k)
      have h3 : (k : ℝ) ≤ ((φ k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ φ k + 1)
      linarith
    have hbound : ((φ k + 1 : ℕ) : ℝ)⁻¹ * C ≤ δ := by
      have hpos_φ : 0 < ((φ k + 1 : ℕ) : ℝ) := by positivity
      rw [inv_mul_le_iff₀ hpos_φ]
      exact (div_le_iff₀ hδ).mp hstep |> fun h => by linarith
    linarith
  have hS_pos : ∀ x ∈ S, 0 < dot v x := by
    intro x hx
    rcases Metric.isOpen_iff.mp hS_open x hx with ⟨r, hr, hball⟩
    let δ : ℝ := r / (2 * (‖v‖ + 1))
    have hδ : 0 < δ := div_pos hr (by positivity)
    have hmem : x - δ • v ∈ S := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : x - δ • v - x = -(δ • v) := by ext i; simp
      rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
      have hden : 0 < ‖v‖ + 1 := by positivity
      have h1 : δ * (2 * (‖v‖ + 1)) = r := div_mul_cancel₀ r (by linarith)
      nlinarith [norm_nonneg v]
    have hnn := hS_nonneg _ hmem
    rw [dot_sub_right, dot_smul_right, hv_sph] at hnn
    linarith
  let c : ℝ := sSup ((dot v) '' T)
  have hTimg_ne : ((dot v) '' T).Nonempty := ⟨dot v t₀, t₀, ht₀, rfl⟩
  have hTimg_bdd : BddAbove ((dot v) '' T) := by
    refine ⟨dot v u₀, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have hp := hS_pos (u₀ - t) ⟨u₀, hu₀, t, ht, rfl⟩
    rw [dot_sub_right] at hp
    linarith
  refine ⟨v, c, hv_ne, ?_, ?_⟩
  · intro u hu
    rcases Metric.isOpen_iff.mp hUo u hu with ⟨r, hr, hball⟩
    let δ : ℝ := r / (2 * (‖v‖ + 1))
    have hδ : 0 < δ := div_pos hr (by positivity)
    have hmem : u - δ • v ∈ U := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : u - δ • v - u = -(δ • v) := by ext i; simp
      rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
      have hden : 0 < ‖v‖ + 1 := by positivity
      have h1 : δ * (2 * (‖v‖ + 1)) = r := div_mul_cancel₀ r (by linarith)
      nlinarith [norm_nonneg v]
    have hle : c ≤ dot v (u - δ • v) := by
      apply csSup_le hTimg_ne
      rintro _ ⟨t, ht, rfl⟩
      have hp := hS_pos ((u - δ • v) - t) ⟨u - δ • v, hmem, t, ht, rfl⟩
      rw [dot_sub_right] at hp
      linarith
    rw [dot_sub_right, dot_smul_right, hv_sph] at hle
    linarith
  · intro t ht
    exact le_csSup hTimg_bdd ⟨t, ht, rfl⟩

private lemma exists_nonzero_dot_avoiding {d : ℕ} (D : Finset (Fin d → ℝ))
    (hD : ∀ x ∈ D, x ≠ 0) :
    ∃ w : Fin d → ℝ, ∀ x ∈ D, dot w x ≠ 0 := by
  induction D using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert x₀ D' hx₀ ih =>
    have hD' : ∀ x ∈ D', x ≠ 0 := fun x hx => hD x (Finset.mem_insert_of_mem hx)
    obtain ⟨w₁, hw₁⟩ := ih hD'
    let w₂ : Fin d → ℝ := x₀
    have hw₂_x₀ : dot w₂ x₀ ≠ 0 := (dot_self_pos (hD x₀ (Finset.mem_insert_self _ _))).ne'
    let bad : (Fin d → ℝ) → ℝ := fun x => -(dot w₁ x) / dot w₂ x
    let t : ℝ := 1 + ∑ x ∈ insert x₀ D', |bad x|
    refine ⟨w₁ + t • w₂, fun x hx => ?_⟩
    rw [dot_add_left, dot_smul_left]
    by_cases h2 : dot w₂ x = 0
    · have hne : x ≠ x₀ := fun heq => hw₂_x₀ (heq ▸ h2)
      have hx' : x ∈ D' := (Finset.mem_insert.mp hx).resolve_left hne
      rw [h2, mul_zero, add_zero]
      exact hw₁ x hx'
    · intro hzero
      have ht_eq : t = bad x := by
        simp only [bad]
        field_simp [h2]
        linarith
      have hle : bad x ≤ ∑ y ∈ insert x₀ D', |bad y| :=
        (le_abs_self (bad x)).trans
          (Finset.single_le_sum (fun y _ => abs_nonneg (bad y)) hx)
      linarith

private lemma generic_perturbation {d : ℕ} (v₀ : Fin d → ℝ)
    (A D : Finset (Fin d → ℝ))
    (hA : ∀ a ∈ A, 0 < dot v₀ a)
    (hD : ∀ x ∈ D, x ≠ 0) :
    ∃ v : Fin d → ℝ, (∀ a ∈ A, 0 < dot v a) ∧ (∀ x ∈ D, dot v x ≠ 0) := by
  obtain ⟨w, hw⟩ := exists_nonzero_dot_avoiding D hD
  let sA : ℝ := ∑ a ∈ A, (|dot w a| + 1) / dot v₀ a
  let sD : ℝ := ∑ x ∈ D, if dot v₀ x = 0 then 0 else (|dot w x| + 1) / |dot v₀ x|
  have hsA_nn : 0 ≤ sA :=
    Finset.sum_nonneg fun a ha => div_nonneg (by positivity) (le_of_lt (hA a ha))
  have hsD_nn : 0 ≤ sD := by
    refine Finset.sum_nonneg fun x _ => ?_
    split_ifs
    · exact le_rfl
    · positivity
  let denom : ℝ := 1 + sA + sD
  have hdenom_pos : 0 < denom := by linarith
  let ε : ℝ := 1 / denom
  have hε_pos : 0 < ε := div_pos zero_lt_one hdenom_pos
  refine ⟨v₀ + ε • w, ?_, ?_⟩
  · intro a ha
    rw [dot_add_left, dot_smul_left]
    have hterm : (|dot w a| + 1) / dot v₀ a ≤ sA :=
      Finset.single_le_sum (f := fun b => (|dot w b| + 1) / dot v₀ b)
        (fun b hb => div_nonneg (add_nonneg (abs_nonneg _) zero_le_one) (le_of_lt (hA b hb))) ha
    have hlt_den : (|dot w a| + 1) / dot v₀ a < denom := by linarith
    have hmul : |dot w a| + 1 < denom * dot v₀ a := (div_lt_iff₀ (hA a ha)).mp hlt_den
    have hε_lt : ε * |dot w a| < dot v₀ a := by
      simp only [ε, one_div]
      rw [inv_mul_lt_iff₀ hdenom_pos]
      linarith
    have hge : -(ε * |dot w a|) ≤ ε * dot w a := by
      have := neg_abs_le (dot w a)
      nlinarith
    linarith
  · intro x hx
    rw [dot_add_left, dot_smul_left]
    by_cases h0 : dot v₀ x = 0
    · rw [h0, zero_add]
      exact mul_ne_zero hε_pos.ne' (hw x hx)
    · have hterm : (|dot w x| + 1) / |dot v₀ x| ≤ sD := by
        have h1 := Finset.single_le_sum (f := fun y =>
          if dot v₀ y = 0 then (0 : ℝ) else (|dot w y| + 1) / |dot v₀ y|)
          (fun y _ => by split_ifs <;> positivity) hx
        simpa [h0] using h1
      have hlt_den : (|dot w x| + 1) / |dot v₀ x| < denom := by linarith
      have habs_pos : 0 < |dot v₀ x| := abs_pos.mpr h0
      have hmul : |dot w x| + 1 < denom * |dot v₀ x| := (div_lt_iff₀ habs_pos).mp hlt_den
      have hε_lt : ε * |dot w x| < |dot v₀ x| := by
        simp only [ε, one_div]
        rw [inv_mul_lt_iff₀ hdenom_pos]
        linarith
      intro hzero
      have heq : |dot v₀ x| = ε * |dot w x| := by
        have h1 : dot v₀ x = -(ε * dot w x) := by linarith
        rw [h1, abs_neg, abs_mul, abs_of_pos hε_pos]
      linarith

/-! ### Step 1: Reduction to critical connected-overlap pieces -/

private lemma list_sum_le_sum {α : Type*} (L : List α) (f g : α → ℕ)
    (h : ∀ x ∈ L, f x ≤ g x) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L' ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (ih fun x hx => h x (List.mem_cons_of_mem a hx))

private lemma list_sum_eq_iff {α : Type*} (L : List α) (f g : α → ℕ)
    (hle : ∀ x ∈ L, f x ≤ g x) (heq : (L.map f).sum = (L.map g).sum) :
    ∀ x ∈ L, f x = g x := by
  induction L with
  | nil => intro _ hx; cases hx
  | cons a L' ih =>
    simp only [List.map_cons, List.sum_cons] at heq
    have ha := hle a (List.mem_cons_self ..)
    have hL' : (L'.map f).sum ≤ (L'.map g).sum :=
      list_sum_le_sum L' f g fun x hx => hle x (List.mem_cons_of_mem a hx)
    have ha_eq : f a = g a := by omega
    have hL'_eq : (L'.map f).sum = (L'.map g).sum := by omega
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ha_eq
    · exact ih (fun y hy => hle y (List.mem_cons_of_mem a hy)) hL'_eq x hx'

private lemma list_pairwise_disjoint_card_le {α : Type*} [DecidableEq α]
    (L : List (Finset α)) (S : Finset α)
    (hpw : L.Pairwise Disjoint) (hsub : ∀ A ∈ L, A ⊆ S) :
    (L.map Finset.card).sum ≤ S.card := by
  induction L generalizing S with
  | nil => simp
  | cons A L' ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [List.pairwise_cons] at hpw
    have hA : A ⊆ S := hsub A (List.mem_cons_self ..)
    have hL'sub : ∀ B ∈ L', B ⊆ S \ A := by
      intro B hB x hx
      exact Finset.mem_sdiff.mpr ⟨hsub B (List.mem_cons_of_mem A hB) hx,
        Finset.disjoint_right.mp (hpw.1 B hB) hx⟩
    have hih := ih (S \ A) hpw.2 hL'sub
    have hcard : A.card + (S \ A).card = S.card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hA]
    omega

private lemma decompose_critical_connected {d : ℕ}
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {F : Finset (Fin d → ℝ)} :
    ∀ (n : ℕ) (Y : Finset (Fin d → ℝ)), Y.card = n →
      (Y : Set (Fin d → ℝ)) ⊆ frontier K →
      ∃ Ls : List (Finset (Fin d → ℝ)),
        (∀ Z ∈ Ls, Z ⊆ Y ∧ Z.Nonempty ∧ IsCriticalSet K Z ∧ (overlapGraph F Z).Connected) ∧
        Ls.Pairwise (fun Z₁ Z₂ => Disjoint (F + Z₁) (F + Z₂)) ∧
        minLights K (Y : Set (Fin d → ℝ)) ≤
          (Ls.map (fun (Z : Finset (Fin d → ℝ)) => minLights K (Z : Set (Fin d → ℝ)))).sum := by
  intro n
  refine Nat.strong_induction_on n fun n ih => ?_
  intro Y hYcard hY
  by_cases hYne : Y.Nonempty
  · let cand := Y.powerset.filter
      (fun Z : Finset (Fin d → ℝ) =>
        minLights K (Z : Set (Fin d → ℝ)) = minLights K (Y : Set (Fin d → ℝ)))
    have hcand_ne : cand.Nonempty :=
      ⟨Y, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self Y, rfl⟩⟩
    obtain ⟨Z, hZcand, hZmin⟩ := Finset.exists_min_image cand Finset.card hcand_ne
    have hZsub : Z ⊆ Y := Finset.mem_powerset.mp (Finset.mem_filter.mp hZcand).1
    have hZm : minLights K (Z : Set (Fin d → ℝ)) = minLights K (Y : Set (Fin d → ℝ)) :=
      (Finset.mem_filter.mp hZcand).2
    have hZfront : (Z : Set (Fin d → ℝ)) ⊆ frontier K := fun z hz => hY (hZsub hz)
    have hZne : Z.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hpos := minLights_pos_of_nonempty hK hYne hY
      rw [hempty, Finset.coe_empty, minLights_empty] at hZm
      omega
    have hZcrit : IsCriticalSet K Z := by
      intro z hz
      have hle : minLights K ((Z : Set (Fin d → ℝ)) \ {z}) ≤ minLights K (Z : Set (Fin d → ℝ)) := by
        rw [← Finset.coe_erase]
        exact minLights_mono hK (Finset.erase_subset z Z) hZfront
      refine lt_of_le_of_ne hle fun heq => ?_
      have hmem : Z.erase z ∈ cand := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset z Z).trans hZsub), ?_⟩
        rw [Finset.coe_erase, heq, hZm]
      have hge := hZmin (Z.erase z) hmem
      have hlt : (Z.erase z).card < Z.card := Finset.card_erase_lt_of_mem hz
      omega
    by_cases hconn : (overlapGraph F Z).Connected
    · refine ⟨[Z], ?_, ?_, ?_⟩
      · intro W hW
        rw [List.mem_singleton.mp hW]
        exact ⟨hZsub, hZne, hZcrit, hconn⟩
      · simp
      · simp [hZm]
    · haveI : Nonempty Z := hZne.coe_sort
      have hnotpre : ¬ (overlapGraph F Z).Preconnected := fun hpre => hconn ⟨hpre⟩
      unfold SimpleGraph.Preconnected at hnotpre
      push_neg at hnotpre
      obtain ⟨u, v, huv⟩ := hnotpre
      let Z₁ := Z.filter (fun z => ∃ hz : z ∈ Z, (overlapGraph F Z).Reachable u ⟨z, hz⟩)
      let Z₂ := Z \ Z₁
      have hu_Z₁ : u.1 ∈ Z₁ :=
        Finset.mem_filter.mpr ⟨u.2, u.2, SimpleGraph.Reachable.refl u⟩
      have hv_Z₂ : v.1 ∈ Z₂ := by
        refine Finset.mem_sdiff.mpr ⟨v.2, fun hv1 => ?_⟩
        obtain ⟨_, hz, hreach⟩ := Finset.mem_filter.mp hv1
        exact huv hreach
      have hZ₁sub : Z₁ ⊆ Z := Finset.filter_subset _ _
      have hZ₂sub : Z₂ ⊆ Z := Finset.sdiff_subset
      have hZ₁union : Z₁ ∪ Z₂ = Z := Finset.union_sdiff_of_subset hZ₁sub
      have hZcard_sum : Z₁.card + Z₂.card = Z.card := by
        rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, hZ₁union]
      have hZ₁_lt : Z₁.card < n := by
        have h1 : 1 ≤ Z₂.card := Finset.card_pos.mpr ⟨v.1, hv_Z₂⟩
        have h2 : Z.card ≤ n := hYcard ▸ Finset.card_le_card hZsub
        omega
      have hZ₂_lt : Z₂.card < n := by
        have h1 : 1 ≤ Z₁.card := Finset.card_pos.mpr ⟨u.1, hu_Z₁⟩
        have h2 : Z.card ≤ n := hYcard ▸ Finset.card_le_card hZsub
        omega
      have hdisj_FZ : Disjoint (F + Z₁) (F + Z₂) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_add.mp hx1 with ⟨f₁, hf₁, z₁, hz₁, rfl⟩
        rcases Finset.mem_add.mp hx2 with ⟨f₂, hf₂, z₂, hz₂, hxeq⟩
        have hz₁Z : z₁ ∈ Z := hZ₁sub hz₁
        have hz₂Z : z₂ ∈ Z := hZ₂sub hz₂
        have hne : (⟨z₁, hz₁Z⟩ : Z) ≠ ⟨z₂, hz₂Z⟩ := by
          intro heq
          have : z₁ = z₂ := congrArg Subtype.val heq
          exact (Finset.mem_sdiff.mp hz₂).2 (this ▸ hz₁)
        have hadj : (overlapGraph F Z).Adj ⟨z₁, hz₁Z⟩ ⟨z₂, hz₂Z⟩ := by
          refine ⟨hne, ⟨f₁ + z₁, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hf₁, ?_⟩⟩⟩
          exact Finset.mem_image.mpr ⟨f₂, hf₂, hxeq⟩
        have hreach1 : (overlapGraph F Z).Reachable u ⟨z₁, hz₁Z⟩ := by
          obtain ⟨_, _, hr⟩ := Finset.mem_filter.mp hz₁
          exact hr
        have hreach2 : (overlapGraph F Z).Reachable u ⟨z₂, hz₂Z⟩ :=
          hreach1.trans hadj.reachable
        exact (Finset.mem_sdiff.mp hz₂).2 (Finset.mem_filter.mpr ⟨hz₂Z, hz₂Z, hreach2⟩)
      obtain ⟨Ls₁, hLs₁_prop, hLs₁_pw, hLs₁_sum⟩ :=
        ih Z₁.card hZ₁_lt Z₁ rfl (fun z hz => hZfront (hZ₁sub hz))
      obtain ⟨Ls₂, hLs₂_prop, hLs₂_pw, hLs₂_sum⟩ :=
        ih Z₂.card hZ₂_lt Z₂ rfl (fun z hz => hZfront (hZ₂sub hz))
      refine ⟨Ls₁ ++ Ls₂, ?_, ?_, ?_⟩
      · intro W hW
        rcases List.mem_append.mp hW with h1 | h2
        · obtain ⟨hsub, hne, hcr, hco⟩ := hLs₁_prop W h1
          exact ⟨hsub.trans (hZ₁sub.trans hZsub), hne, hcr, hco⟩
        · obtain ⟨hsub, hne, hcr, hco⟩ := hLs₂_prop W h2
          exact ⟨hsub.trans (hZ₂sub.trans hZsub), hne, hcr, hco⟩
      · rw [List.pairwise_append]
        refine ⟨hLs₁_pw, hLs₂_pw, fun W₁ hW₁ W₂ hW₂ => ?_⟩
        have h1 : F + W₁ ⊆ F + Z₁ := by
          intro x hx
          rcases Finset.mem_add.mp hx with ⟨f, hf, w, hw, rfl⟩
          exact Finset.add_mem_add hf ((hLs₁_prop W₁ hW₁).1 hw)
        have h2 : F + W₂ ⊆ F + Z₂ := by
          intro x hx
          rcases Finset.mem_add.mp hx with ⟨f, hf, w, hw, rfl⟩
          exact Finset.add_mem_add hf ((hLs₂_prop W₂ hW₂).1 hw)
        exact hdisj_FZ.mono h1 h2
      · rw [List.map_append, List.sum_append]
        have hmu := minLights_union_le hK (fun z hz => hZfront (hZ₁sub hz))
          (fun z hz => hZfront (hZ₂sub hz))
        rw [hZ₁union, hZm] at hmu
        omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hYne
    subst hYne
    refine ⟨[], ?_, List.Pairwise.nil, ?_⟩
    · intro _ h; cases h
    · simp [minLights_empty]

/-! ### Step 2: Piece bounds (Stehlík, private outputs, and `16 h ≤ 3 s`) -/

private def isPriv {d : ℕ} (F Z : Finset (Fin d → ℝ)) (f z : Fin d → ℝ) : Prop :=
  ∀ f' ∈ F, ∀ w ∈ Z, f' + w = f + z → w = z

private noncomputable def privFor {d : ℕ} (F Z : Finset (Fin d → ℝ)) (f : Fin d → ℝ) :
    Finset (Fin d → ℝ) :=
  Z.filter (fun z => isPriv F Z f z)

private noncomputable def privOf {d : ℕ} (F Z : Finset (Fin d → ℝ)) (z : Fin d → ℝ) :
    Finset (Fin d → ℝ) :=
  F.filter (fun f => isPriv F Z f z)

private lemma sum_privFor_eq_sum_privOf {d : ℕ} (F Z : Finset (Fin d → ℝ)) :
    ∑ f ∈ F, (privFor F Z f).card = ∑ z ∈ Z, (privOf F Z z).card := by
  simp only [privFor, privOf, Finset.card_filter]
  exact Finset.sum_comm

private lemma stehlik_bound {d : ℕ}
    (hSt : StehlikTauCritical)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {F Z : Finset (Fin d → ℝ)}
    (hZne : Z.Nonempty)
    (hZ : (Z : Set (Fin d → ℝ)) ⊆ frontier K)
    (hrefl : SatisfiesReflection K F)
    (hcrit : IsCriticalSet K Z)
    (hconn : (overlapGraph F Z).Connected) :
    2 * minLights K (Z : Set (Fin d → ℝ)) ≤ Z.card + 1 := by
  let illumSubsets : Finset (Finset (Fin d → ℝ)) :=
    Z.powerset.filter (fun P => P.Nonempty ∧ ∃ u : Fin d → ℝ, ∀ z ∈ P, Illuminates K u z)
  let N : ℕ := illumSubsets.card
  let eP : ↥illumSubsets ≃ Fin N := Fintype.equivFinOfCardEq (Fintype.card_coe illumSubsets)
  let edgeOf : (Fin d → ℝ) → Finset (Fin N) :=
    fun z => Finset.univ.filter (fun i : Fin N => z ∈ (eP.symm i).1)
  let E : Finset (Finset (Fin N)) := Z.image edgeOf
  have hsingleton_mem : ∀ z ∈ Z, ({z} : Finset (Fin d → ℝ)) ∈ illumSubsets := by
    intro z hz
    obtain ⟨u₀, hu₀⟩ := hK.2.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hz),
      Finset.singleton_nonempty z, u₀ - z, fun w hw => ?_⟩
    rw [Finset.mem_singleton.mp hw]
    apply illuminates_of_add_mem_interior (hZ hz)
    have h : z + (u₀ - z) = u₀ := by ext i; simp
    rw [h]
    exact hu₀
  have hedge_ne : ∀ z ∈ Z, (edgeOf z).Nonempty := by
    intro z hz
    let i : Fin N := eP ⟨{z}, hsingleton_mem z hz⟩
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩⟩
    simp [i]
  have htau_eq : ∀ W : Finset (Fin d → ℝ), W ⊆ Z →
      hypergraphTau (W.image edgeOf) = minLights K (W : Set (Fin d → ℝ)) := by
    intro W hW
    have hWfront : (W : Set (Fin d → ℝ)) ⊆ frontier K := fun z hz => hZ (hW hz)
    apply le_antisymm
    · obtain ⟨U, hUcard, hU⟩ := exists_minLights_cover hK hWfront
      let Ugood := U.filter (fun u => (Z.filter (fun z => Illuminates K u z)).Nonempty)
      have hPmem : ∀ u ∈ Ugood, Z.filter (fun z => Illuminates K u z) ∈ illumSubsets := by
        intro u hu
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
          (Finset.mem_filter.mp hu).2, u, fun z hz => (Finset.mem_filter.mp hz).2⟩
      let T : Finset (Fin N) := Ugood.attach.image (fun u => eP ⟨Z.filter (fun z => Illuminates K u.1 z), hPmem u.1 u.2⟩)
      have hTcard : T.card ≤ minLights K (W : Set (Fin d → ℝ)) := by
        calc T.card ≤ Ugood.attach.card := Finset.card_image_le
          _ = Ugood.card := Finset.card_attach
          _ ≤ U.card := Finset.card_filter_le _ _
          _ ≤ minLights K (W : Set (Fin d → ℝ)) := hUcard
      refine Nat.sInf_le ⟨T, hTcard, fun e he => ?_⟩
      rcases Finset.mem_image.mp he with ⟨z, hzW, rfl⟩
      obtain ⟨u, huU, hil⟩ := hU z hzW
      have hu_good : u ∈ Ugood :=
        Finset.mem_filter.mpr ⟨huU, ⟨z, Finset.mem_filter.mpr ⟨hW hzW, hil⟩⟩⟩
      let i : Fin N := eP ⟨Z.filter (fun w => Illuminates K u w), hPmem u hu_good⟩
      refine ⟨i, Finset.mem_inter.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩⟩⟩
      · exact Finset.mem_image.mpr ⟨⟨u, hu_good⟩, Finset.mem_attach _ _, rfl⟩
      · simpa [i] using Finset.mem_filter.mpr ⟨hW hzW, hil⟩
    · have hset_ne : {k : ℕ | ∃ T : Finset (Fin N), T.card ≤ k ∧
          ∀ e ∈ W.image edgeOf, (T ∩ e).Nonempty}.Nonempty := by
        refine ⟨(Finset.univ : Finset (Fin N)).card, Finset.univ, le_rfl, fun e he => ?_⟩
        rcases Finset.mem_image.mp he with ⟨z, hzW, rfl⟩
        simpa using hedge_ne z (hW hzW)
      obtain ⟨T, hTcard, hT⟩ := Nat.sInf_mem hset_ne
      have hex_u : ∀ i : Fin N, ∃ u : Fin d → ℝ, ∀ z ∈ (eP.symm i).1, Illuminates K u z :=
        fun i => (Finset.mem_filter.mp (eP.symm i).2).2.2
      let uOf : Fin N → (Fin d → ℝ) := fun i => Classical.choose (hex_u i)
      let U : Finset (Fin d → ℝ) := T.image uOf
      have hUcov : IlluminatesSet K U (W : Set (Fin d → ℝ)) := by
        intro z hzW
        obtain ⟨i, hi⟩ := hT (edgeOf z) (Finset.mem_image_of_mem edgeOf hzW)
        have hiT : i ∈ T := (Finset.mem_inter.mp hi).1
        have hiz : z ∈ (eP.symm i).1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
        exact ⟨uOf i, Finset.mem_image_of_mem uOf hiT, Classical.choose_spec (hex_u i) z hiz⟩
      calc minLights K (W : Set (Fin d → ℝ))
          ≤ U.card := minLights_le_of_cover hUcov
        _ ≤ T.card := Finset.card_image_le
        _ ≤ hypergraphTau (W.image edgeOf) := hTcard
  have hno_sub : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, edgeOf z₁ ⊆ edgeOf z₂ → z₁ = z₂ := by
    intro z₁ hz₁ z₂ hz₂ hsub
    by_contra hne
    have hZ2front : ((Z.erase z₂ : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ⊆ frontier K :=
      fun z hz => hZ (Finset.mem_of_mem_erase hz)
    obtain ⟨U, hUcard, hU⟩ := exists_minLights_cover hK hZ2front
    obtain ⟨u, huU, hil1⟩ := hU z₁ (Finset.mem_erase.mpr ⟨hne, hz₁⟩)
    let P := Z.filter (fun z => Illuminates K u z)
    have hPmem : P ∈ illumSubsets :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
        ⟨z₁, Finset.mem_filter.mpr ⟨hz₁, hil1⟩⟩, u, fun z hz => (Finset.mem_filter.mp hz).2⟩
    let i : Fin N := eP ⟨P, hPmem⟩
    have hi1 : i ∈ edgeOf z₁ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      simpa [i, P] using Finset.mem_filter.mpr ⟨hz₁, hil1⟩
    have hi2 : i ∈ edgeOf z₂ := hsub hi1
    have hil2 : Illuminates K u z₂ := by
      have hz2P : z₂ ∈ (eP.symm i).1 := (Finset.mem_filter.mp hi2).2
      have : z₂ ∈ P := by simpa [i] using hz2P
      exact (Finset.mem_filter.mp this).2
    have hcovZ : IlluminatesSet K U (Z : Set (Fin d → ℝ)) := by
      intro z hz
      by_cases hzz : z = z₂
      · exact ⟨u, huU, hzz ▸ hil2⟩
      · exact hU z (Finset.mem_erase.mpr ⟨hzz, hz⟩)
    have hle : minLights K (Z : Set (Fin d → ℝ)) ≤ minLights K ((Z : Set (Fin d → ℝ)) \ {z₂}) := by
      calc minLights K (Z : Set (Fin d → ℝ))
          ≤ U.card := minLights_le_of_cover hcovZ
        _ ≤ minLights K ((Z.erase z₂ : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := hUcard
        _ = minLights K ((Z : Set (Fin d → ℝ)) \ {z₂}) := by rw [Finset.coe_erase]
    exact not_lt.mpr hle (hcrit z₂ hz₂)
  have hinj : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, edgeOf z₁ = edgeOf z₂ → z₁ = z₂ :=
    fun z₁ hz₁ z₂ hz₂ heq => hno_sub z₁ hz₁ z₂ hz₂ (le_of_eq heq)
  have hEne : E.Nonempty := hZne.image edgeOf
  have hE_ne_mem : ∀ e ∈ E, e.Nonempty := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨z, hz, rfl⟩
    exact hedge_ne z hz
  have hE_antichain : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ⊆ e₂ → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ hsub
    rcases Finset.mem_image.mp he₁ with ⟨z₁, hz₁, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨z₂, hz₂, rfl⟩
    rw [hno_sub z₁ hz₁ z₂ hz₂ hsub]
  have hE_conn : (hypergraphEdgeGraph E).Connected := by
    obtain ⟨p, hp⟩ := hrefl
    haveI : Nonempty E := hEne.coe_sort
    refine ⟨fun a b => ?_⟩
    rcases Finset.mem_image.mp a.2 with ⟨za, hza, ha_eq⟩
    rcases Finset.mem_image.mp b.2 with ⟨zb, hzb, hb_eq⟩
    have hwalk : (overlapGraph F Z).Reachable ⟨za, hza⟩ ⟨zb, hzb⟩ :=
      hconn.preconnected ⟨za, hza⟩ ⟨zb, hzb⟩
    obtain ⟨w⟩ := hwalk
    have hmap : ∀ {u v : Z} (w : (overlapGraph F Z).Walk u v),
        (hypergraphEdgeGraph E).Reachable
          ⟨edgeOf u.1, Finset.mem_image_of_mem edgeOf u.2⟩
          ⟨edgeOf v.1, Finset.mem_image_of_mem edgeOf v.2⟩ := by
      intro u v w
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons u v w hadj _ ih =>
        have hadjE : (hypergraphEdgeGraph E).Adj
            ⟨edgeOf u.1, Finset.mem_image_of_mem edgeOf u.2⟩
            ⟨edgeOf v.1, Finset.mem_image_of_mem edgeOf v.2⟩ := by
          refine ⟨?_, ?_⟩
          · intro heq
            have h1 : edgeOf u.1 = edgeOf v.1 := congrArg Subtype.val heq
            exact hadj.1 (Subtype.ext (hinj u.1 u.2 v.1 v.2 h1))
          · obtain ⟨x, hx⟩ := hadj.2
            rcases Finset.mem_image.mp (Finset.mem_inter.mp hx).1 with ⟨f₁, hf₁, hfx₁⟩
            rcases Finset.mem_image.mp (Finset.mem_inter.mp hx).2 with ⟨f₂, hf₂, hfx₂⟩
            let P : Finset (Fin d → ℝ) := {u.1, v.1}
            have hPmem : P ∈ illumSubsets := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
                ⟨u.1, Finset.mem_insert_self _ _⟩, p - x, fun z hz => ?_⟩
              · intro z hz
                rcases Finset.mem_insert.mp hz with rfl | hz'
                · exact u.2
                · rw [Finset.mem_singleton.mp hz']; exact v.2
              · rcases Finset.mem_insert.mp hz with rfl | hz'
                · rw [← hfx₁]; exact illuminates_of_reflected_sum (hZ u.2) (hp f₁ hf₁)
                · rw [Finset.mem_singleton.mp hz', ← hfx₂]
                  exact illuminates_of_reflected_sum (hZ v.2) (hp f₂ hf₂)
            let i : Fin N := eP ⟨P, hPmem⟩
            refine ⟨i, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩⟩⟩
            · simpa [i, P] using Finset.mem_insert_self u.1 {v.1}
            · simpa [i, P] using Finset.mem_insert_of_mem (Finset.mem_singleton_self v.1)
        exact hadjE.reachable.trans ih
    have ha' : a = ⟨edgeOf za, Finset.mem_image_of_mem edgeOf hza⟩ := Subtype.ext ha_eq.symm
    have hb' : b = ⟨edgeOf zb, Finset.mem_image_of_mem edgeOf hzb⟩ := Subtype.ext hb_eq.symm
    rw [ha', hb']
    exact hmap w
  have hE_crit : ∀ e ∈ E, hypergraphTau (E.erase e) < hypergraphTau E := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨z, hz, rfl⟩
    have herase : E.erase (edgeOf z) = (Z.erase z).image edgeOf := by
      ext e'
      simp only [Finset.mem_erase, Finset.mem_image, E]
      constructor
      · rintro ⟨hne, ⟨w, hw, rfl⟩⟩
        exact ⟨w, ⟨fun h => hne (h ▸ rfl), hw⟩, rfl⟩
      · rintro ⟨w, ⟨hne, hw⟩, rfl⟩
        exact ⟨fun heq => hne (hinj w hw z hz heq), ⟨w, hw, rfl⟩⟩
    rw [herase, htau_eq (Z.erase z) (Finset.erase_subset z Z), htau_eq Z Finset.Subset.rfl,
      Finset.coe_erase]
    exact hcrit z hz
  have hres := hSt N E hEne hE_ne_mem hE_antichain hE_conn hE_crit
  rw [htau_eq Z Finset.Subset.rfl, Finset.card_image_of_injOn (fun a ha b hb => hinj a ha b hb)] at hres
  exact hres

private lemma exists_exposed_private_output {d : ℕ}
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {F Z : Finset (Fin d → ℝ)}
    (hZ : (Z : Set (Fin d → ℝ)) ⊆ frontier K)
    (hFne : F.Nonempty)
    (hcrit : IsCriticalSet K Z) :
    ∀ z ∈ Z, ∃ f ∈ F, isPriv F Z f z ∧
      ∃ v : Fin d → ℝ, ∀ f' ∈ F, f' ≠ f → dot v f' < dot v f := by
  intro z hz
  have hnot := not_mem_finsetConvexHull_erase_of_critical hK hZ hcrit hz
  obtain ⟨v₀, hv₀⟩ := exists_strict_max_of_not_mem_finsetConvexHull hnot
  let A : Finset (Fin d → ℝ) := (Z.erase z).image (fun w => z - w)
  let D : Finset (Fin d → ℝ) := ((F ×ˢ F).filter (fun p => p.1 ≠ p.2)).image (fun p => p.1 - p.2)
  have hA : ∀ a ∈ A, 0 < dot v₀ a := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨w, hw, rfl⟩
    rw [dot_sub_right]
    linarith [hv₀ w hw]
  have hD : ∀ x ∈ D, x ≠ 0 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    exact sub_ne_zero.mpr (Finset.mem_filter.mp hp).2
  obtain ⟨v, hvA, hvD⟩ := generic_perturbation v₀ A D hA hD
  obtain ⟨f, hfF, hfmax⟩ := Finset.exists_max_image F (fun g => dot v g) hFne
  have hf_strict : ∀ f' ∈ F, f' ≠ f → dot v f' < dot v f := by
    intro f' hf' hne
    have hle := hfmax f' hf'
    have hdiff_ne : dot v (f' - f) ≠ 0 := by
      apply hvD
      exact Finset.mem_image.mpr ⟨(f', f),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hf', hfF⟩, hne⟩, rfl⟩
    rw [dot_sub_right] at hdiff_ne
    exact lt_of_le_of_ne hle (sub_ne_zero.mp hdiff_ne)
  have hz_strict : ∀ w ∈ Z, w ≠ z → dot v w < dot v z := by
    intro w hw hne
    have hp := hvA (z - w) (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hne, hw⟩))
    rw [dot_sub_right] at hp
    linarith
  refine ⟨f, hfF, ?_, v, hf_strict⟩
  intro f' hf' w hw heq
  by_contra hne
  have h1 : dot v f' ≤ dot v f := hfmax f' hf'
  have h2 : dot v w < dot v z := hz_strict w hw hne
  have hsum : dot v (f' + w) = dot v (f + z) := congrArg (dot v) heq
  rw [dot_add_right, dot_add_right] at hsum
  linarith

private lemma privFor_add_five_mul_le {d : ℕ}
    (hHY : HenningYeoLinear4Uniform) (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {F Z : Finset (Fin d → ℝ)}
    (hZ : (Z : Set (Fin d → ℝ)) ⊆ frontier K)
    (hF : (F : Set (Fin d → ℝ)) ⊆ interior K)
    (hcard : F.card = 6) (hrefl : SatisfiesReflection K F)
    {f : Fin d → ℝ} (hf : f ∈ F) :
    (privFor F Z f).card + 5 * minLights K (Z : Set (Fin d → ℝ)) ≤ (F + Z).card := by
  let Sf := (privFor F Z f).image (fun z => f + z)
  have hSf_card : Sf.card = (privFor F Z f).card :=
    Finset.card_image_of_injective _ (add_right_injective f)
  have hSf_sub : Sf ⊆ F + Z := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
    exact Finset.add_mem_add hf (Finset.mem_filter.mp hz).1
  have hFe_sub : F.erase f + Z ⊆ F + Z := by
    intro x hx
    rcases Finset.mem_add.mp hx with ⟨f', hf', z, hz, rfl⟩
    exact Finset.add_mem_add (Finset.mem_of_mem_erase hf') hz
  have hdisj : Disjoint Sf (F.erase f + Z) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨z, hz, rfl⟩
    rcases Finset.mem_add.mp hx2 with ⟨f', hf', w, hw, heq⟩
    have hwz : w = z := (Finset.mem_filter.mp hz).2 f' (Finset.mem_of_mem_erase hf') w hw heq
    subst hwz
    exact (Finset.mem_erase.mp hf').1 (add_right_cancel heq)
  have hcard_union : (privFor F Z f).card + (F.erase f + Z).card ≤ (F + Z).card := by
    rw [← hSf_card, ← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset hSf_sub hFe_sub)
  have hFe_card : (F.erase f).card = 5 := by
    have := Finset.card_erase_of_mem hf
    omega
  have hFe_int : ((F.erase f : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ⊆ interior K :=
    fun g hg => hF (Finset.mem_of_mem_erase hg)
  have hFe_refl : SatisfiesReflection K (F.erase f) := by
    obtain ⟨p, hp⟩ := hrefl
    exact ⟨p, fun g hg => hp g (Finset.mem_of_mem_erase hg)⟩
  have h5 := Sec5.theorem_1_4_b_proof hHY hd hK hZ hFe_int (by omega) hFe_refl
  rw [hFe_card] at h5
  omega

private lemma piece_main_ineq {d : ℕ}
    (hHY : HenningYeoLinear4Uniform) (hSt : StehlikTauCritical) (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {F Z : Finset (Fin d → ℝ)}
    (hZne : Z.Nonempty)
    (hZ : (Z : Set (Fin d → ℝ)) ⊆ frontier K)
    (hF : (F : Set (Fin d → ℝ)) ⊆ interior K)
    (hcard : F.card = 6) (hrefl : SatisfiesReflection K F)
    (hcrit : IsCriticalSet K Z)
    (hconn : (overlapGraph F Z).Connected) :
    5 * minLights K (Z : Set (Fin d → ℝ)) ≤ (F + Z).card ∧
    16 * minLights K (Z : Set (Fin d → ℝ)) ≤ 3 * (F + Z).card := by
  have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
  have ⟨f₀, hf₀⟩ := hFne
  have h5 : 5 * minLights K (Z : Set (Fin d → ℝ)) ≤ (F + Z).card := by
    have := privFor_add_five_mul_le hHY hd hK hZ hF hcard hrefl hf₀
    omega
  set h := minLights K (Z : Set (Fin d → ℝ))
  set s := (F + Z).card
  set q := s - 5 * h
  have hq_def : 5 * h + q = s := by omega
  have hPf : ∀ f ∈ F, (privFor F Z f).card ≤ q := by
    intro f hf
    have := privFor_add_five_mul_le hHY hd hK hZ hF hcard hrefl hf
    omega
  have hpz : ∀ z ∈ Z, 1 ≤ (privOf F Z z).card := by
    intro z hz
    obtain ⟨f, hfF, hpriv, _⟩ := exists_exposed_private_output hK hZ hFne hcrit z hz
    exact Finset.card_pos.mpr ⟨f, Finset.mem_filter.mpr ⟨hfF, hpriv⟩⟩
  have hZ_le_6q : Z.card ≤ 6 * q := by
    calc Z.card = ∑ _z ∈ Z, 1 := by simp
      _ ≤ ∑ z ∈ Z, (privOf F Z z).card := Finset.sum_le_sum hpz
      _ = ∑ f ∈ F, (privFor F Z f).card := (sum_privFor_eq_sum_privOf F Z).symm
      _ ≤ ∑ _f ∈ F, q := Finset.sum_le_sum hPf
      _ = F.card * q := by rw [Finset.sum_const, smul_eq_mul]
      _ = 6 * q := by rw [hcard]
  have hst := stehlik_bound hSt hK hZne hZ hrefl hcrit hconn
  refine ⟨h5, ?_⟩
  omega

/-! ### Step 4: Excluding a critical connected piece with `h = 3, s = 16` -/

private lemma incompatible_disjoint_translates {d : ℕ}
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {q₁ q₂ : Fin d → ℝ}
    (hq₁ : q₁ ∈ frontier K) (hq₂ : q₂ ∈ frontier K)
    (hne : q₁ ≠ q₂) (hincomp : ¬ AreCompatible K q₁ q₂) :
    ∀ x₁ ∈ interior K, ∀ x₂ ∈ interior K, x₁ + q₁ ≠ x₂ + q₂ := by
  let C₁ : Set (Fin d → ℝ) := {u | ∃ s : ℝ, 0 < s ∧ q₁ + s • u ∈ interior K}
  let C₂ : Set (Fin d → ℝ) := {u | ∃ s : ℝ, 0 < s ∧ q₂ + s • u ∈ interior K}
  have hC_open : ∀ q : Fin d → ℝ, IsOpen {u | ∃ s : ℝ, 0 < s ∧ q + s • u ∈ interior K} := by
    intro q
    rw [Metric.isOpen_iff]
    rintro u ⟨s, hs, hmem⟩
    rcases Metric.isOpen_iff.mp isOpen_interior (q + s • u) hmem with ⟨r, hr, hball⟩
    refine ⟨r / s, div_pos hr hs, fun u' hu' => ⟨s, hs, hball ?_⟩⟩
    rw [Metric.mem_ball, dist_eq_norm] at hu' ⊢
    have hsub : q + s • u' - (q + s • u) = s • (u' - u) := by
      ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    exact (lt_div_iff₀' hs).mp hu'
  have hC_conv : ∀ q ∈ K, Convex ℝ {u | ∃ s : ℝ, 0 < s ∧ q + s • u ∈ interior K} := by
    intro q hqK
    rintro u₁ ⟨s₁, hs₁, hm₁⟩ u₂ ⟨s₂, hs₂, hm₂⟩ a b ha hb hab
    let s : ℝ := min s₁ s₂
    have hs : 0 < s := lt_min hs₁ hs₂
    have h1 : q + s • u₁ ∈ interior K := by
      have hratio0 : 0 < s / s₁ := div_pos hs hs₁
      have hratio1 : s / s₁ ≤ 1 := (div_le_one hs₁).mpr (min_le_left _ _)
      have heq : q + s • u₁ = (1 - s / s₁) • q + (s / s₁) • (q + s₁ • u₁) := by
        ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [hs₁.ne']; ring
      rw [heq]
      exact convex_combo_mem_interior hK hqK hm₁ hratio0 hratio1
    have h2 : q + s • u₂ ∈ interior K := by
      have hratio0 : 0 < s / s₂ := div_pos hs hs₂
      have hratio1 : s / s₂ ≤ 1 := (div_le_one hs₂).mpr (min_le_right _ _)
      have heq : q + s • u₂ = (1 - s / s₂) • q + (s / s₂) • (q + s₂ • u₂) := by
        ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [hs₂.ne']; ring
      rw [heq]
      exact convex_combo_mem_interior hK hqK hm₂ hratio0 hratio1
    refine ⟨s, hs, ?_⟩
    have heq : q + s • (a • u₁ + b • u₂) = a • (q + s • u₁) + b • (q + s • u₂) := by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have := congrArg (· * q i) hab
      linarith [mul_add a (s * u₁ i) (s * u₂ i)]
    rw [heq]
    exact interior_convex hK h1 h2 ha hb hab
  obtain ⟨u₀, hu₀⟩ := hK.2.2
  have hC₁_ne : C₁.Nonempty := ⟨u₀ - q₁, 1, zero_lt_one, by
    have : q₁ + (1 : ℝ) • (u₀ - q₁) = u₀ := by ext i; simp
    rw [this]; exact hu₀⟩
  have hC₂_ne : C₂.Nonempty := ⟨u₀ - q₂, 1, zero_lt_one, by
    have : q₂ + (1 : ℝ) • (u₀ - q₂) = u₀ := by ext i; simp
    rw [this]; exact hu₀⟩
  have hdisj : Disjoint C₂ C₁ := by
    rw [Set.disjoint_left]
    intro u hu2 hu1
    have hu_ne : u ≠ 0 := by
      intro h0
      rcases hu1 with ⟨s, _, hm⟩
      exact hq₁.2 (by simpa [h0] using hm)
    exact hincomp ⟨hne, u, ⟨hu_ne, hu1⟩, ⟨hu_ne, hu2⟩⟩
  obtain ⟨v, c, hv_ne, hC₂_gt, hC₁_le⟩ :=
    exists_sep_open_convex (hC_open q₂) (hC_conv q₂ (frontier_subset_body hK hq₂)) hC₂_ne
      (hC_conv q₁ (frontier_subset_body hK hq₁)) hC₁_ne hdisj
  have hC₁_cone : ∀ u ∈ C₁, ∀ t : ℝ, 0 < t → t • u ∈ C₁ := by
    rintro u ⟨s, hs, hm⟩ t ht
    refine ⟨s / t, div_pos hs ht, ?_⟩
    have : q₁ + (s / t) • (t • u) = q₁ + s • u := by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [ht.ne']
    rw [this]; exact hm
  have hC₂_cone : ∀ u ∈ C₂, ∀ t : ℝ, 0 < t → t • u ∈ C₂ := by
    rintro u ⟨s, hs, hm⟩ t ht
    refine ⟨s / t, div_pos hs ht, ?_⟩
    have : q₂ + (s / t) • (t • u) = q₂ + s • u := by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [ht.ne']
    rw [this]; exact hm
  have hC₁_neg : ∀ u ∈ C₁, dot v u < 0 := by
    have hC₁_nonpos : ∀ u ∈ C₁, dot v u ≤ 0 := by
      intro u hu
      by_contra hpos
      push_neg at hpos
      let t : ℝ := (|c| + 1) / dot v u
      have ht : 0 < t := div_pos (by positivity) hpos
      have hle := hC₁_le (t • u) (hC₁_cone u hu t ht)
      rw [dot_smul_right] at hle
      have hmul : t * dot v u = |c| + 1 := div_mul_cancel₀ _ hpos.ne'
      linarith [le_abs_self c]
    intro u hu
    rcases Metric.isOpen_iff.mp (hC_open q₁) u hu with ⟨r, hr, hball⟩
    let δ : ℝ := r / (2 * (‖v‖ + 1))
    have hδ : 0 < δ := div_pos hr (by positivity)
    have hmem : u + δ • v ∈ C₁ := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : u + δ • v - u = δ • v := by ext i; simp
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
      have h1 : δ * (2 * (‖v‖ + 1)) = r := div_mul_cancel₀ r (by positivity)
      nlinarith [norm_nonneg v]
    have hle := hC₁_nonpos _ hmem
    rw [dot_add_right, dot_smul_right] at hle
    have hvpos : 0 < dot v v := dot_self_pos hv_ne
    nlinarith
  have hC₂_pos : ∀ u ∈ C₂, 0 < dot v u := by
    have hc_nonpos : c ≤ 0 := by
      obtain ⟨u, hu⟩ := hC₁_ne
      by_contra hc_pos
      push_neg at hc_pos
      have hne_zero : dot v u < 0 := hC₁_neg u hu
      obtain ⟨w, hw⟩ := hC₂_ne
      by_cases hvw : 0 < dot v w
      · let t : ℝ := c / (2 * dot v w)
        have ht : 0 < t := div_pos hc_pos (by linarith)
        have hgt := hC₂_gt (t • w) (hC₂_cone w hw t ht)
        rw [dot_smul_right] at hgt
        have hmul : t * dot v w = c / 2 := by
          simp only [t]; field_simp [hvw.ne']
        linarith
      · push_neg at hvw
        have hgt := hC₂_gt w hw
        linarith
    have hC₂_nonneg : ∀ u ∈ C₂, 0 ≤ dot v u := by
      intro u hu
      by_contra hneg
      push_neg at hneg
      let t : ℝ := (|c| + 1) / (-dot v u)
      have ht : 0 < t := div_pos (by positivity) (by linarith)
      have hgt := hC₂_gt (t • u) (hC₂_cone u hu t ht)
      rw [dot_smul_right] at hgt
      have hmul : t * (-dot v u) = |c| + 1 := div_mul_cancel₀ _ (by linarith)
      linarith [neg_abs_le c]
    intro u hu
    rcases Metric.isOpen_iff.mp (hC_open q₂) u hu with ⟨r, hr, hball⟩
    let δ : ℝ := r / (2 * (‖v‖ + 1))
    have hδ : 0 < δ := div_pos hr (by positivity)
    have hmem : u - δ • v ∈ C₂ := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : u - δ • v - u = -(δ • v) := by ext i; simp
      rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
      have h1 : δ * (2 * (‖v‖ + 1)) = r := div_mul_cancel₀ r (by positivity)
      nlinarith [norm_nonneg v]
    have hge := hC₂_nonneg _ hmem
    rw [dot_sub_right, dot_smul_right] at hge
    have hvpos : 0 < dot v v := dot_self_pos hv_ne
    nlinarith
  intro x₁ hx₁ x₂ hx₂ heq
  have h1 : dot v (x₁ - q₂) > 0 := by
    apply hC₂_pos
    refine ⟨1, zero_lt_one, ?_⟩
    have : q₂ + (1 : ℝ) • (x₁ - q₂) = x₁ := by ext i; simp
    rw [this]; exact hx₁
  have h2 : dot v (x₂ - q₁) < 0 := by
    apply hC₁_neg
    refine ⟨1, zero_lt_one, ?_⟩
    have : q₁ + (1 : ℝ) • (x₂ - q₁) = x₂ := by ext i; simp
    rw [this]; exact hx₂
  rw [dot_sub_right] at h1 h2
  have hdot_eq := congrArg (dot v) heq
  rw [dot_add_right, dot_add_right] at hdot_eq
  linarith

private lemma convex_sep_injection {d : ℕ}
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {q t₁ t₂ a₁ a₂ : Fin d → ℝ}
    (hq : q ∈ frontier K)
    (ht₁ : t₁ ∈ interior K) (ht₂ : t₂ ∈ interior K)
    (ha₁ : a₁ ∈ frontier K) (ha₂ : a₂ ∈ frontier K)
    (hmiss : ¬ Illuminates K (t₁ - q) a₁)
    (hhit : Illuminates K (t₂ - q) a₁) :
    t₁ + a₁ ≠ t₂ + a₂ := by
  let R : Set (Fin d → ℝ) := {x | ∃ s : ℝ, 0 < s ∧ x = a₁ + s • (t₁ - q)}
  have hR_ne : R.Nonempty := ⟨a₁ + (t₁ - q), 1, zero_lt_one, by simp⟩
  have hR_conv : Convex ℝ R := by
    rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩ α β hα hβ hαβ
    refine ⟨α * s₁ + β * s₂, ?_, ?_⟩
    · by_cases hα0 : α = 0
      · have hβ1 : β = 1 := by linarith
        simpa [hα0, hβ1] using hs₂
      · exact add_pos_of_pos_of_nonneg
          (mul_pos (lt_of_le_of_ne hα (Ne.symm hα0)) hs₁) (mul_nonneg hβ hs₂.le)
    · ext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      have hα_eq : α = 1 - β := by linarith
      rw [hα_eq]
      ring
  have hdisj : Disjoint (interior K) R := by
    rw [Set.disjoint_left]
    rintro x hx ⟨s, hs, rfl⟩
    have hne : t₁ - q ≠ 0 := fun h0 => hq.2 (sub_eq_zero.mp h0 ▸ ht₁)
    exact hmiss ⟨hne, s, hs, hx⟩
  obtain ⟨v, c, _, hU_gt, hR_le⟩ :=
    exists_sep_open_convex isOpen_interior (interior_convex hK) hK.2.2 hR_conv hR_ne hdisj
  have hK_ge : ∀ x ∈ K, c ≤ dot v x := by
    have hsub : closure (interior K) ⊆ {x | c ≤ dot v x} :=
      closure_minimal (fun u hu => le_of_lt (hU_gt u hu))
        (isClosed_le continuous_const (continuous_dot_right v))
    rw [closure_interior_eq hK] at hsub
    exact hsub
  have hdir_le : dot v (t₁ - q) ≤ 0 := by
    by_contra hpos
    push_neg at hpos
    let s : ℝ := (|c - dot v a₁| + 1) / dot v (t₁ - q)
    have hs : 0 < s := div_pos (by positivity) hpos
    have hle := hR_le (a₁ + s • (t₁ - q)) ⟨s, hs, rfl⟩
    rw [dot_add_right, dot_smul_right] at hle
    have hmul : s * dot v (t₁ - q) = |c - dot v a₁| + 1 := div_mul_cancel₀ _ hpos.ne'
    linarith [le_abs_self (c - dot v a₁)]
  have ha₁_le : dot v a₁ ≤ c := by
    by_contra hgt
    push_neg at hgt
    set δ : ℝ := dot v a₁ - c
    let s : ℝ := δ / (2 * (|dot v (t₁ - q)| + 1))
    have hs : 0 < s := div_pos (by linarith) (by positivity)
    have hle := hR_le (a₁ + s • (t₁ - q)) ⟨s, hs, rfl⟩
    rw [dot_add_right, dot_smul_right] at hle
    have h1 : s * (2 * (|dot v (t₁ - q)| + 1)) = δ := div_mul_cancel₀ δ (by positivity)
    have h2 : -(s * |dot v (t₁ - q)|) ≤ s * dot v (t₁ - q) := by
      nlinarith [neg_abs_le (dot v (t₁ - q))]
    nlinarith [abs_nonneg (dot v (t₁ - q))]
  have ha₁_eq : dot v a₁ = c :=
    le_antisymm ha₁_le (hK_ge a₁ (frontier_subset_body hK ha₁))
  have ha₂_ge : dot v a₁ ≤ dot v a₂ :=
    ha₁_eq ▸ hK_ge a₂ (frontier_subset_body hK ha₂)
  obtain ⟨_, s, hs, hmem⟩ := hhit
  have hgt := hU_gt _ hmem
  rw [dot_add_right, dot_smul_right, ha₁_eq] at hgt
  have hdir2_pos : 0 < dot v (t₂ - q) := by nlinarith
  rw [dot_sub_right] at hdir_le hdir2_pos
  intro heq
  have hdot := congrArg (dot v) heq
  rw [dot_add_right, dot_add_right] at hdot
  linarith

private lemma all_pairs_compatible_of_h3_s16 {d : ℕ}
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {F Z : Finset (Fin d → ℝ)}
    (hZ : (Z : Set (Fin d → ℝ)) ⊆ frontier K)
    (hF : (F : Set (Fin d → ℝ)) ⊆ interior K)
    (hcard : F.card = 6)
    (hm3 : minLights K (Z : Set (Fin d → ℝ)) = 3)
    (hs16 : (F + Z).card = 16) :
    ∀ q₁ ∈ Z, ∀ q₂ ∈ Z, q₁ ≠ q₂ → AreCompatible K q₁ q₂ := by
  intro q₁ hq₁ q₂ hq₂ hne
  by_contra hincomp
  let eZ : Fin Z.card ≃ Z := (Fintype.equivFinOfCardEq (Fintype.card_coe Z)).symm
  let missed : (Fin d → ℝ) → Finset (Fin Z.card) := fun t =>
    Finset.univ.filter (fun i => ¬ Illuminates K (t - q₁) (eZ i).1 ∧ ¬ Illuminates K (t - q₂) (eZ i).1)
  have hmissed_ne : ∀ t ∈ F, (missed t).Nonempty := by
    intro t _
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    let U : Finset (Fin d → ℝ) := {t - q₁, t - q₂}
    have hcov : IlluminatesSet K U (Z : Set (Fin d → ℝ)) := by
      intro z hz
      let i : Fin Z.card := eZ.symm ⟨z, hz⟩
      have hnot : i ∉ missed t := by simp [hempty]
      simp only [missed, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or,
        not_not] at hnot
      have hzi : (eZ i).1 = z := by simp [i]
      rw [hzi] at hnot
      rcases hnot with h1 | h2
      · exact ⟨t - q₁, Finset.mem_insert_self _ _, h1⟩
      · exact ⟨t - q₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), h2⟩
    have hUcard : U.card ≤ 2 := by
      calc U.card ≤ ({t - q₂} : Finset (Fin d → ℝ)).card + 1 := Finset.card_insert_le _ _
        _ = 2 := by simp
    have hle := (minLights_le_of_cover hcov).trans hUcard
    omega
  let aOf : (Fin d → ℝ) → (Fin d → ℝ) := fun t =>
    if ht : (missed t).Nonempty then (eZ ((missed t).min' ht)).1 else 0
  have haOf_mem : ∀ t ∈ F, aOf t ∈ Z := by
    intro t ht
    simp only [aOf, dif_pos (hmissed_ne t ht)]
    exact (eZ _).2
  have haOf_miss1 : ∀ t ∈ F, ¬ Illuminates K (t - q₁) (aOf t) := by
    intro t ht
    simp only [aOf, dif_pos (hmissed_ne t ht)]
    exact (Finset.mem_filter.mp (Finset.min'_mem (missed t) (hmissed_ne t ht))).2.1
  have haOf_miss2 : ∀ t ∈ F, ¬ Illuminates K (t - q₂) (aOf t) := by
    intro t ht
    simp only [aOf, dif_pos (hmissed_ne t ht)]
    exact (Finset.mem_filter.mp (Finset.min'_mem (missed t) (hmissed_ne t ht))).2.2
  let S₁ := F.image (· + q₁)
  let S₂ := F.image (· + q₂)
  let S₃ := F.image (fun t => t + aOf t)
  have hS₁_card : S₁.card = 6 := by
    rw [Finset.card_image_of_injective _ (add_left_injective q₁), hcard]
  have hS₂_card : S₂.card = 6 := by
    rw [Finset.card_image_of_injective _ (add_left_injective q₂), hcard]
  have hS₃_card : S₃.card = 6 := by
    rw [← hcard]
    apply Finset.card_image_of_injOn
    intro t₁ ht₁ t₂ ht₂ heq
    dsimp only at heq
    have hne1 := hmissed_ne t₁ ht₁
    have hne2 := hmissed_ne t₂ ht₂
    set i₁ := (missed t₁).min' hne1
    set i₂ := (missed t₂).min' hne2
    have ha₁_eq : aOf t₁ = (eZ i₁).1 := by simp [aOf, hne1, i₁]
    have ha₂_eq : aOf t₂ = (eZ i₂).1 := by simp [aOf, hne2, i₂]
    rcases lt_trichotomy i₁ i₂ with hlt | hi_eq | hgt
    · exfalso
      have hnot2 : i₁ ∉ missed t₂ := fun hm => not_le.mpr hlt (Finset.min'_le _ _ hm)
      simp only [missed, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or,
        not_not] at hnot2
      rw [← ha₁_eq] at hnot2
      rcases hnot2 with hit1 | hit2
      · exact convex_sep_injection hK (hZ hq₁) (hF ht₁) (hF ht₂) (hZ (haOf_mem t₁ ht₁))
          (hZ (haOf_mem t₂ ht₂)) (haOf_miss1 t₁ ht₁) hit1 heq
      · exact convex_sep_injection hK (hZ hq₂) (hF ht₁) (hF ht₂) (hZ (haOf_mem t₁ ht₁))
          (hZ (haOf_mem t₂ ht₂)) (haOf_miss2 t₁ ht₁) hit2 heq
    · have ha_eq : aOf t₁ = aOf t₂ := by rw [ha₁_eq, ha₂_eq, hi_eq]
      rw [ha_eq] at heq
      exact add_right_cancel heq
    · exfalso
      have hnot1 : i₂ ∉ missed t₁ := fun hm => not_le.mpr hgt (Finset.min'_le _ _ hm)
      simp only [missed, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or,
        not_not] at hnot1
      rw [← ha₂_eq] at hnot1
      rcases hnot1 with hit1 | hit2
      · exact convex_sep_injection hK (hZ hq₁) (hF ht₂) (hF ht₁) (hZ (haOf_mem t₂ ht₂))
          (hZ (haOf_mem t₁ ht₁)) (haOf_miss1 t₂ ht₂) hit1 heq.symm
      · exact convex_sep_injection hK (hZ hq₂) (hF ht₂) (hF ht₁) (hZ (haOf_mem t₂ ht₂))
          (hZ (haOf_mem t₁ ht₁)) (haOf_miss2 t₂ ht₂) hit2 heq.symm
  have hS₁_sub : S₁ ⊆ F + Z := fun x hx => by
    rcases Finset.mem_image.mp hx with ⟨f, hf, rfl⟩; exact Finset.add_mem_add hf hq₁
  have hS₂_sub : S₂ ⊆ F + Z := fun x hx => by
    rcases Finset.mem_image.mp hx with ⟨f, hf, rfl⟩; exact Finset.add_mem_add hf hq₂
  have hS₃_sub : S₃ ⊆ F + Z := fun x hx => by
    rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩; exact Finset.add_mem_add ht (haOf_mem t ht)
  have hd12 : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨f₁, hf₁, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨f₂, hf₂, heq⟩
    exact incompatible_disjoint_translates hK (hZ hq₁) (hZ hq₂) hne hincomp
      f₁ (hF hf₁) f₂ (hF hf₂) heq.symm
  have hd31 : Disjoint S₃ S₁ := by
    rw [Finset.disjoint_left]
    intro x hx3 hx1
    rcases Finset.mem_image.mp hx3 with ⟨t, ht, rfl⟩
    rcases Finset.mem_image.mp hx1 with ⟨f, hf, heq⟩
    apply haOf_miss1 t ht
    apply illuminates_of_add_mem_interior (hZ (haOf_mem t ht))
    have : aOf t + (t - q₁) = f := by
      have := congrArg (· - q₁) heq.symm
      ext i
      have hi := congrFun this i
      simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢
      linarith
    rw [this]; exact hF hf
  have hd32 : Disjoint S₃ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx3 hx2
    rcases Finset.mem_image.mp hx3 with ⟨t, ht, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨f, hf, heq⟩
    apply haOf_miss2 t ht
    apply illuminates_of_add_mem_interior (hZ (haOf_mem t ht))
    have : aOf t + (t - q₂) = f := by
      have := congrArg (· - q₂) heq.symm
      ext i
      have hi := congrFun this i
      simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢
      linarith
    rw [this]; exact hF hf
  have h18 : 18 ≤ (F + Z).card := by
    have hsub : S₁ ∪ S₂ ∪ S₃ ⊆ F + Z :=
      Finset.union_subset (Finset.union_subset hS₁_sub hS₂_sub) hS₃_sub
    have hdisj123 : Disjoint (S₁ ∪ S₂) S₃ :=
      Finset.disjoint_union_left.mpr ⟨hd31.symm, hd32.symm⟩
    have hcard_u : (S₁ ∪ S₂ ∪ S₃).card = 18 := by
      rw [Finset.card_union_of_disjoint hdisj123, Finset.card_union_of_disjoint hd12,
        hS₁_card, hS₂_card, hS₃_card]
    exact hcard_u ▸ Finset.card_le_card hsub
  omega

private noncomputable def sumDeg {d : ℕ} (F Z : Finset (Fin d → ℝ)) (x : Fin d → ℝ) : ℕ :=
  (Z.filter (fun z => ∃ f ∈ F, f + z = x)).card

private noncomputable def heads {d : ℕ} (F Z : Finset (Fin d → ℝ)) (f b : Fin d → ℝ) :
    Finset (Fin d → ℝ) :=
  Z.filter (fun a => b ≠ a ∧ f + a - b ∈ F)

private lemma sum_heads_eq_sum_deg {d : ℕ} (F Z : Finset (Fin d → ℝ)) :
    ∑ f ∈ F, ∑ b ∈ Z, (heads F Z f b).card =
      ∑ x ∈ F + Z, sumDeg F Z x * (sumDeg F Z x - 1) := by
  have hLHS : ∑ f ∈ F, ∑ b ∈ Z, (heads F Z f b).card =
      ∑ b ∈ Z, ∑ a ∈ Z, (F.filter (fun f => b ≠ a ∧ f + a - b ∈ F)).card := by
    simp only [heads, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact Finset.sum_comm
  have hRHS : ∑ x ∈ F + Z, sumDeg F Z x * (sumDeg F Z x - 1) =
      ∑ b ∈ Z, ∑ a ∈ Z, ((F + Z).filter (fun x =>
        b ≠ a ∧ (∃ f₁ ∈ F, f₁ + b = x) ∧ (∃ f₂ ∈ F, f₂ + a = x))).card := by
    have hstep : ∀ x ∈ F + Z, sumDeg F Z x * (sumDeg F Z x - 1) =
        ∑ b ∈ Z, ∑ a ∈ Z, if b ≠ a ∧ (∃ f₁ ∈ F, f₁ + b = x) ∧ (∃ f₂ ∈ F, f₂ + a = x)
          then 1 else 0 := by
      intro x _
      let Zx := Z.filter (fun z => ∃ f ∈ F, f + z = x)
      have h1 : Zx.card * (Zx.card - 1) = ∑ b ∈ Zx, (Zx.erase b).card := by
        have : ∀ b ∈ Zx, (Zx.erase b).card = Zx.card - 1 := fun b hb => Finset.card_erase_of_mem hb
        rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
      rw [show sumDeg F Z x = Zx.card from rfl, h1]
      have h2 : ∀ b ∈ Zx, (Zx.erase b).card = ∑ a ∈ Z,
          if b ≠ a ∧ (∃ f₂ ∈ F, f₂ + a = x) then 1 else 0 := by
        intro b _
        have heq : Zx.erase b = Z.filter (fun a => b ≠ a ∧ (∃ f₂ ∈ F, f₂ + a = x)) := by
          ext a
          simp only [Zx, Finset.mem_erase, Finset.mem_filter]
          constructor
          · rintro ⟨hne, haZ, hf⟩
            exact ⟨haZ, hne.symm, hf⟩
          · rintro ⟨haZ, hne, hf⟩
            exact ⟨hne.symm, haZ, hf⟩
        rw [heq, Finset.card_filter]
      rw [Finset.sum_congr rfl h2]
      rw [show Zx = Z.filter (fun b => ∃ f₁ ∈ F, f₁ + b = x) from rfl, Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs with hb
      · refine Finset.sum_congr rfl fun a _ => ?_
        simp [hb]
      · symm
        refine Finset.sum_eq_zero fun a _ => ?_
        simp [hb]
    rw [Finset.sum_congr rfl hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.card_filter]
  rw [hLHS, hRHS]
  refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun a ha => ?_
  refine Finset.card_bij (fun f _ => f + a) ?_ ?_ ?_
  · intro f hf
    obtain ⟨hfF, hne, hfab⟩ := Finset.mem_filter.mp hf
    refine Finset.mem_filter.mpr ⟨Finset.add_mem_add hfF ha, hne,
      ⟨f + a - b, hfab, sub_add_cancel (f + a) b⟩, ⟨f, hfF, rfl⟩⟩
  · intro f₁ _ f₂ _ heq
    exact add_right_cancel heq
  · intro x hx
    obtain ⟨_, hne, ⟨f₁, hf₁, hf₁b⟩, ⟨f₂, hf₂, hf₂a⟩⟩ := Finset.mem_filter.mp hx
    refine ⟨f₂, Finset.mem_filter.mpr ⟨hf₂, hne, ?_⟩, hf₂a⟩
    have : f₂ + a - b = f₁ := by
      rw [hf₂a, ← hf₁b, add_sub_cancel_right]
    rw [this]; exact hf₁

private lemma collision_ineq {d : ℕ}
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {F Z : Finset (Fin d → ℝ)}
    (hZ : (Z : Set (Fin d → ℝ)) ⊆ frontier K)
    (hcard : F.card = 6)
    (hcrit : IsCriticalSet K Z) :
    26 * Z.card ≤ 6 * (F + Z).card + ∑ f ∈ F, ∑ b ∈ Z, (heads F Z f b).card := by
  have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
  have hsum_deg : ∑ x ∈ F + Z, sumDeg F Z x = 6 * Z.card := by
    simp only [sumDeg, Finset.card_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ z ∈ Z, ∑ x ∈ F + Z, (if ∃ f ∈ F, f + z = x then (1 : ℕ) else 0) = 6 := by
      intro z hz
      rw [← Finset.card_filter]
      have heq : (F + Z).filter (fun x => ∃ f ∈ F, f + z = x) = F.image (· + z) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨_, f, hf, rfl⟩; exact ⟨f, hf, rfl⟩
        · rintro ⟨f, hf, rfl⟩; exact ⟨Finset.add_mem_add hf hz, f, hf, rfl⟩
      rw [heq, Finset.card_image_of_injective _ (add_left_injective z), hcard]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]
  have hN1 : Z.card ≤ ((F + Z).filter (fun x => sumDeg F Z x = 1)).card := by
    have hex := exists_exposed_private_output hK hZ hFne hcrit
    let fOf : (Fin d → ℝ) → (Fin d → ℝ) := fun z =>
      if hz : z ∈ Z then Classical.choose (hex z hz) else 0
    have hfOf_mem : ∀ z ∈ Z, fOf z ∈ F := fun z hz => by
      simp only [fOf, dif_pos hz]; exact (Classical.choose_spec (hex z hz)).1
    have hfOf_priv : ∀ z ∈ Z, isPriv F Z (fOf z) z := fun z hz => by
      simp only [fOf, dif_pos hz]; exact (Classical.choose_spec (hex z hz)).2.1
    refine Finset.card_le_card_of_injOn (fun z => fOf z + z) ?_ ?_
    · intro z hz
      refine Finset.mem_filter.mpr ⟨Finset.add_mem_add (hfOf_mem z hz) hz, ?_⟩
      have heq : Z.filter (fun w => ∃ f' ∈ F, f' + w = fOf z + z) = {z} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hw, f', hf', heq⟩; exact hfOf_priv z hz f' hf' w hw heq
        · intro hwz; rw [hwz]; exact ⟨hz, fOf z, hfOf_mem z hz, rfl⟩
      simp [sumDeg, heq]
    · intro z₁ hz₁ z₂ hz₂ heq
      exact (hfOf_priv z₁ hz₁ (fOf z₂) (hfOf_mem z₂ hz₂) z₂ hz₂ heq.symm).symm
  have hpointwise : ∀ x ∈ F + Z,
      4 * sumDeg F Z x + (if sumDeg F Z x = 1 then 2 else 0) ≤
        6 + sumDeg F Z x * (sumDeg F Z x - 1) := by
    intro x hx
    rcases Finset.mem_add.mp hx with ⟨f, hf, z, hz, rfl⟩
    have hpos : 1 ≤ sumDeg F Z (f + z) :=
      Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, f, hf, rfl⟩⟩
    generalize sumDeg F Z (f + z) = m at hpos ⊢
    rcases eq_or_lt_of_le hpos with rfl | hge2
    · simp
    · have hne1 : m ≠ 1 := by omega
      rw [if_neg hne1, add_zero]
      have hge2' : 2 ≤ m := hge2
      rcases eq_or_lt_of_le hge2' with rfl | hge3
      · norm_num
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
        have hmul : (k + 3) * (k + 3 - 1) = k * k + 5 * k + 6 := by
          have hsub : k + 3 - 1 = k + 2 := by omega
          rw [hsub]; ring
        rw [hmul]
        omega
  have hsum_le := Finset.sum_le_sum hpointwise
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_deg,
    Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    ← sum_heads_eq_sum_deg] at hsum_le
  have hN1_sum : ∑ x ∈ F + Z, (if sumDeg F Z x = 1 then (2 : ℕ) else 0) =
      2 * ((F + Z).filter (fun x => sumDeg F Z x = 1)).card := by
    rw [Finset.card_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  rw [hN1_sum] at hsum_le
  omega

private lemma exclude_h3_s16 {d : ℕ}
    (hHY : HenningYeoLinear4Uniform) (hSt : StehlikTauCritical) (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {F Z : Finset (Fin d → ℝ)}
    (hZne : Z.Nonempty)
    (hZ : (Z : Set (Fin d → ℝ)) ⊆ frontier K)
    (hF : (F : Set (Fin d → ℝ)) ⊆ interior K)
    (hcard : F.card = 6) (hrefl : SatisfiesReflection K F)
    (hcrit : IsCriticalSet K Z)
    (hconn : (overlapGraph F Z).Connected)
    (hm3 : minLights K (Z : Set (Fin d → ℝ)) = 3)
    (hs16 : (F + Z).card = 16) : False := by
  have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
  have hPf_le1 : ∀ f ∈ F, (privFor F Z f).card ≤ 1 := by
    intro f hf
    have := privFor_add_five_mul_le hHY hd hK hZ hF hcard hrefl hf
    omega
  have hpz_ge1 : ∀ z ∈ Z, 1 ≤ (privOf F Z z).card := by
    intro z hz
    obtain ⟨f, hfF, hpriv, _⟩ := exists_exposed_private_output hK hZ hFne hcrit z hz
    exact Finset.card_pos.mpr ⟨f, Finset.mem_filter.mpr ⟨hfF, hpriv⟩⟩
  have hZ_le6 : Z.card ≤ 6 := by
    calc Z.card = ∑ _z ∈ Z, 1 := by simp
      _ ≤ ∑ z ∈ Z, (privOf F Z z).card := Finset.sum_le_sum hpz_ge1
      _ = ∑ f ∈ F, (privFor F Z f).card := (sum_privFor_eq_sum_privOf F Z).symm
      _ ≤ ∑ _f ∈ F, 1 := Finset.sum_le_sum hPf_le1
      _ = F.card := by simp
      _ = 6 := hcard
  have hZ_ge5 : 5 ≤ Z.card := by
    have := stehlik_bound hSt hK hZne hZ hrefl hcrit hconn
    omega
  have hcompat := all_pairs_compatible_of_h3_s16 hK hZ hF hcard hm3 hs16
  have hheads_bound : ∀ f ∈ F, ∀ b ∈ Z, (heads F Z f b).card + 4 ≤ Z.card := by
    intro f hf b hb
    by_contra hgt
    let S := insert b (heads F Z f b)
    have hSsub : S ⊆ Z := Finset.insert_subset hb (Finset.filter_subset _ _)
    have hb_not_h : b ∉ heads F Z f b := fun h => (Finset.mem_filter.mp h).2.1 rfl
    have hScard : S.card = (heads F Z f b).card + 1 := Finset.card_insert_of_notMem hb_not_h
    have hS_illum : ∀ z ∈ S, Illuminates K (f - b) z := by
      intro z hz
      rcases Finset.mem_insert.mp hz with hzb | hzh
      · rw [hzb]
        apply illuminates_of_add_mem_interior (hZ hb)
        have : b + (f - b) = f := by ext i; simp
        rw [this]; exact hF hf
      · obtain ⟨hzZ, _, hfz⟩ := Finset.mem_filter.mp hzh
        apply illuminates_of_add_mem_interior (hZ hzZ)
        have : z + (f - b) = f + z - b := by
          ext i
          simp only [Pi.add_apply, Pi.sub_apply]
          ring
        rw [this]; exact hF hfz
    have hrem_card : (Z \ S).card ≤ 2 := by
      have hsum : S.card + (Z \ S).card = Z.card := by
        rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hSsub]
      omega
    have hrem_illum : ∃ v : Fin d → ℝ, ∀ z ∈ Z \ S, Illuminates K v z := by
      rcases (Z \ S).eq_empty_or_nonempty with hempty | ⟨w₁, hw₁⟩
      · exact ⟨0, by simp [hempty]⟩
      · rcases ((Z \ S).erase w₁).eq_empty_or_nonempty with he1 | ⟨w₂, hw₂⟩
        · obtain ⟨u₀, hu₀⟩ := hK.2.2
          refine ⟨u₀ - w₁, fun z hz => ?_⟩
          have hzw : z = w₁ := by
            by_contra hne
            have : z ∈ (Z \ S).erase w₁ := Finset.mem_erase.mpr ⟨hne, hz⟩
            simp [he1] at this
          rw [hzw]
          apply illuminates_of_add_mem_interior (hZ (Finset.mem_sdiff.mp hw₁).1)
          have : w₁ + (u₀ - w₁) = u₀ := by ext i; simp
          rw [this]; exact hu₀
        · have hw₂_ne : w₂ ≠ w₁ := (Finset.mem_erase.mp hw₂).1
          have hw₂_mem : w₂ ∈ Z \ S := Finset.mem_of_mem_erase hw₂
          obtain ⟨_, v, hv1, hv2⟩ := hcompat w₁ (Finset.mem_sdiff.mp hw₁).1
            w₂ (Finset.mem_sdiff.mp hw₂_mem).1 hw₂_ne.symm
          refine ⟨v, fun z hz => ?_⟩
          by_cases h1 : z = w₁
          · exact h1 ▸ hv1
          · by_cases h2 : z = w₂
            · exact h2 ▸ hv2
            · exfalso
              have h3 : ({w₁, w₂, z} : Finset (Fin d → ℝ)) ⊆ Z \ S := by
                intro x hx
                rcases Finset.mem_insert.mp hx with rfl | hx'
                · exact hw₁
                · rcases Finset.mem_insert.mp hx' with rfl | hx''
                  · exact hw₂_mem
                  · rw [Finset.mem_singleton.mp hx'']; exact hz
              have hc3 : ({w₁, w₂, z} : Finset (Fin d → ℝ)).card = 3 := by
                rw [Finset.card_insert_of_notMem (by simp [hw₂_ne.symm, Ne.symm h1]),
                  Finset.card_insert_of_notMem (by simp [Ne.symm h2]), Finset.card_singleton]
              have := Finset.card_le_card h3
              omega
    obtain ⟨v, hv⟩ := hrem_illum
    let U : Finset (Fin d → ℝ) := {f - b, v}
    have hcov : IlluminatesSet K U (Z : Set (Fin d → ℝ)) := by
      intro z hz
      by_cases hzS : z ∈ S
      · exact ⟨f - b, Finset.mem_insert_self _ _, hS_illum z hzS⟩
      · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
          hv z (Finset.mem_sdiff.mpr ⟨hz, hzS⟩)⟩
    have hUcard : U.card ≤ 2 := by
      calc U.card ≤ ({v} : Finset (Fin d → ℝ)).card + 1 := Finset.card_insert_le _ _
        _ = 2 := by simp
    have hle := (minLights_le_of_cover hcov).trans hUcard
    omega
  have hcoll := collision_ineq hK hZ hcard hcrit
  rw [hs16] at hcoll
  rcases (by omega : Z.card = 5 ∨ Z.card = 6) with h5 | h6
  · have hbound : ∑ f ∈ F, ∑ b ∈ Z, (heads F Z f b).card ≤ 30 := by
      calc ∑ f ∈ F, ∑ b ∈ Z, (heads F Z f b).card
          ≤ ∑ _f ∈ F, ∑ _b ∈ Z, 1 := Finset.sum_le_sum fun f hf =>
            Finset.sum_le_sum fun b hb => by have := hheads_bound f hf b hb; omega
        _ = F.card * Z.card := by simp [Finset.sum_const]
        _ = 30 := by rw [hcard, h5]
    omega
  · have hex := exists_exposed_private_output hK hZ hFne hcrit
    let fOf : (Fin d → ℝ) → (Fin d → ℝ) := fun z =>
      if hz : z ∈ Z then Classical.choose (hex z hz) else 0
    have hfOf_spec : ∀ z ∈ Z, fOf z ∈ F ∧ isPriv F Z (fOf z) z ∧
        ∃ v : Fin d → ℝ, ∀ f' ∈ F, f' ≠ fOf z → dot v f' < dot v (fOf z) := by
      intro z hz
      simp only [fOf, dif_pos hz]
      exact Classical.choose_spec (hex z hz)
    have hfOf_inj : Set.InjOn fOf (Z : Set (Fin d → ℝ)) := by
      intro z₁ hz₁ z₂ hz₂ heq
      have h1 : z₁ ∈ privFor F Z (fOf z₁) :=
        Finset.mem_filter.mpr ⟨hz₁, (hfOf_spec z₁ hz₁).2.1⟩
      have h2 : z₂ ∈ privFor F Z (fOf z₁) :=
        Finset.mem_filter.mpr ⟨hz₂, heq.symm ▸ (hfOf_spec z₂ hz₂).2.1⟩
      exact eq_of_card_le_one (hPf_le1 (fOf z₁) (hfOf_spec z₁ hz₁).1) h1 h2
    have himg_eq : Z.image fOf = F := by
      apply Finset.eq_of_subset_of_card_le
      · intro f hf
        rcases Finset.mem_image.mp hf with ⟨z, hz, rfl⟩
        exact (hfOf_spec z hz).1
      · rw [Finset.card_image_of_injOn hfOf_inj, h6, hcard]
    have hper_f : ∀ f ∈ F, ∑ b ∈ Z, (heads F Z f b).card ≤ 9 := by
      intro f hf
      have hf_img : f ∈ Z.image fOf := himg_eq.symm ▸ hf
      rcases Finset.mem_image.mp hf_img with ⟨zf, hzf, rfl⟩
      obtain ⟨_, _, v₀, hv₀⟩ := hfOf_spec zf hzf
      let A := (F.erase (fOf zf)).image (fun f' => fOf zf - f')
      let D := ((Z ×ˢ Z).filter (fun p => p.1 ≠ p.2)).image (fun p => p.1 - p.2)
      have hA : ∀ a ∈ A, 0 < dot v₀ a := by
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨f', hf', rfl⟩
        rw [dot_sub_right]
        linarith [hv₀ f' (Finset.mem_of_mem_erase hf') (Finset.mem_erase.mp hf').1]
      have hD : ∀ x ∈ D, x ≠ 0 := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
        exact sub_ne_zero.mpr (Finset.mem_filter.mp hp).2
      obtain ⟨v, hvA, hvD⟩ := generic_perturbation v₀ A D hA hD
      have hf_strict : ∀ f' ∈ F, f' ≠ fOf zf → dot v f' < dot v (fOf zf) := by
        intro f' hf' hne
        have hp := hvA (fOf zf - f') (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hne, hf'⟩))
        rw [dot_sub_right] at hp
        linarith
      have hZ_inj : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ → dot v z₁ ≠ dot v z₂ := by
        intro z₁ hz₁ z₂ hz₂ hne
        have hnz := hvD (z₁ - z₂) (Finset.mem_image.mpr ⟨(z₁, z₂),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz₁, hz₂⟩, hne⟩, rfl⟩)
        rw [dot_sub_right] at hnz
        exact sub_ne_zero.mp hnz
      let rk : (Fin d → ℝ) → ℕ := fun b => (Z.filter (fun a => dot v a < dot v b)).card
      have hle_min : ∀ b ∈ Z, (heads F Z (fOf zf) b).card ≤ min 2 (rk b) := by
        intro b hb
        refine le_min (by have := hheads_bound (fOf zf) hf b hb; omega) ?_
        apply Finset.card_le_card
        intro a ha
        obtain ⟨haZ, hba, hfab⟩ := Finset.mem_filter.mp ha
        refine Finset.mem_filter.mpr ⟨haZ, ?_⟩
        have hne_f : fOf zf + a - b ≠ fOf zf := by
          intro heq
          apply hba
          ext i
          have hi := congrFun heq i
          simp only [Pi.add_apply, Pi.sub_apply] at hi
          linarith
        have hlt := hf_strict _ hfab hne_f
        rw [dot_sub_right, dot_add_right] at hlt
        linarith
      have hrk_inj : ∀ b₁ ∈ Z, ∀ b₂ ∈ Z, rk b₁ = rk b₂ → b₁ = b₂ := by
        intro b₁ hb₁ b₂ hb₂ heq
        dsimp only [rk] at heq
        by_contra hne
        have hvne := hZ_inj b₁ hb₁ b₂ hb₂ hne
        rcases lt_or_gt_of_ne hvne with hlt | hgt
        · have hsub : Z.filter (fun a => dot v a < dot v b₁) ⊆
              Z.filter (fun a => dot v a < dot v b₂) := fun a ha =>
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1,
              lt_trans (Finset.mem_filter.mp ha).2 hlt⟩
          have hne_set : Z.filter (fun a => dot v a < dot v b₁) ≠
              Z.filter (fun a => dot v a < dot v b₂) := by
            intro heq'
            have hmem : b₁ ∈ Z.filter (fun a => dot v a < dot v b₁) :=
              heq'.symm ▸ Finset.mem_filter.mpr ⟨hb₁, hlt⟩
            exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
          have := Finset.card_lt_card (lt_of_le_of_ne hsub hne_set)
          omega
        · have hsub : Z.filter (fun a => dot v a < dot v b₂) ⊆
              Z.filter (fun a => dot v a < dot v b₁) := fun a ha =>
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1,
              lt_trans (Finset.mem_filter.mp ha).2 hgt⟩
          have hne_set : Z.filter (fun a => dot v a < dot v b₂) ≠
              Z.filter (fun a => dot v a < dot v b₁) := by
            intro heq'
            have hmem : b₂ ∈ Z.filter (fun a => dot v a < dot v b₂) :=
              heq'.symm ▸ Finset.mem_filter.mpr ⟨hb₂, hgt⟩
            exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
          have := Finset.card_lt_card (lt_of_le_of_ne hsub hne_set)
          omega
      have hrk_img : Z.image rk = Finset.range 6 := by
        apply Finset.eq_of_subset_of_card_le
        · intro k hk
          rcases Finset.mem_image.mp hk with ⟨b, hb, rfl⟩
          rw [Finset.mem_range, ← h6]
          have hne_set : Z.filter (fun a => dot v a < dot v b) ≠ Z := by
            intro heq'
            have hmem : b ∈ Z.filter (fun a => dot v a < dot v b) := heq'.symm ▸ hb
            exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
          exact Finset.card_lt_card (lt_of_le_of_ne (Finset.filter_subset _ _) hne_set)
        · rw [Finset.card_range, Finset.card_image_of_injOn (fun a ha b hb => hrk_inj a ha b hb), h6]
      calc ∑ b ∈ Z, (heads F Z (fOf zf) b).card
          ≤ ∑ b ∈ Z, min 2 (rk b) := Finset.sum_le_sum hle_min
        _ = ∑ k ∈ Z.image rk, min 2 k := by
            rw [Finset.sum_image (fun a ha b hb => hrk_inj a ha b hb)]
        _ = ∑ k ∈ Finset.range 6, min 2 k := by rw [hrk_img]
        _ = 9 := by
            simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
            norm_num
    have hbound : ∑ f ∈ F, ∑ b ∈ Z, (heads F Z f b).card ≤ 54 := by
      calc ∑ f ∈ F, ∑ b ∈ Z, (heads F Z f b).card
          ≤ ∑ _f ∈ F, 9 := Finset.sum_le_sum hper_f
        _ = F.card * 9 := by rw [Finset.sum_const, smul_eq_mul]
        _ = 54 := by rw [hcard]
    omega

/-! ### Step 5: Excluding a critical connected piece with `h = 9, s = 48` -/

private lemma sum_range_sub_succ {d : ℕ} (g : ℕ → (Fin d → ℝ)) (k : ℕ) :
    ∑ m ∈ Finset.range k, (g m - g (m + 1)) = g 0 - g k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply]
    ring

private lemma walk_diff_linear_comb {d : ℕ}
    {F Z : Finset (Fin d → ℝ)}
    (hconn : (overlapGraph F Z).Connected)
    {z₀ f : Fin d → ℝ} (hz₀ : z₀ ∈ Z) :
    ∀ z ∈ Z, ∃ c : (Fin d → ℝ) → ℝ, ∑ g ∈ F, c g • (g - f) = z - z₀ := by
  intro z hz
  obtain ⟨w⟩ := hconn.preconnected ⟨z₀, hz₀⟩ ⟨z, hz⟩
  have hwalk : ∀ {u v : Z} (w : (overlapGraph F Z).Walk u v),
      ∃ c : (Fin d → ℝ) → ℝ, ∑ g ∈ F, c g • (g - f) = v.1 - u.1 := by
    intro u v w
    induction w with
    | nil =>
      exact ⟨fun _ => 0, by simp⟩
    | @cons u v w hadj _ ih =>
      obtain ⟨c, hc⟩ := ih
      obtain ⟨x, hx⟩ := hadj.2
      rcases Finset.mem_image.mp (Finset.mem_inter.mp hx).1 with ⟨f₁, hf₁, hfx₁⟩
      rcases Finset.mem_image.mp (Finset.mem_inter.mp hx).2 with ⟨f₂, hf₂, hfx₂⟩
      refine ⟨fun g => c g + (if g = f₁ then 1 else 0) - (if g = f₂ then 1 else 0), ?_⟩
      have h1 : ∑ g ∈ F, (if g = f₁ then (1 : ℝ) else 0) • (g - f) = f₁ - f := by
        have h : ∀ g ∈ F, (if g = f₁ then (1 : ℝ) else 0) • (g - f) =
            if g = f₁ then g - f else 0 := fun g _ => by split_ifs <;> simp
        rw [Finset.sum_congr rfl h, Finset.sum_ite_eq', if_pos hf₁]
      have h2 : ∑ g ∈ F, (if g = f₂ then (1 : ℝ) else 0) • (g - f) = f₂ - f := by
        have h : ∀ g ∈ F, (if g = f₂ then (1 : ℝ) else 0) • (g - f) =
            if g = f₂ then g - f else 0 := fun g _ => by split_ifs <;> simp
        rw [Finset.sum_congr rfl h, Finset.sum_ite_eq', if_pos hf₂]
      have hsum : ∑ g ∈ F, (c g + (if g = f₁ then (1 : ℝ) else 0) -
            (if g = f₂ then 1 else 0)) • (g - f) =
          (∑ g ∈ F, c g • (g - f)) +
          (∑ g ∈ F, (if g = f₁ then (1 : ℝ) else 0) • (g - f)) -
          (∑ g ∈ F, (if g = f₂ then (1 : ℝ) else 0) • (g - f)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [sub_smul, add_smul]
      rw [hsum, hc, h1, h2]
      ext i
      have hxi : f₁ i + u.1 i = f₂ i + v.1 i := by
        have := hfx₁.trans hfx₂.symm
        simpa [Pi.add_apply] using congrFun this i
      simp only [Pi.add_apply, Pi.sub_apply]
      linarith
  exact hwalk w

private lemma single_private_step_mem_K {d : ℕ}
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {F Z : Finset (Fin d → ℝ)}
    (hZ : (Z : Set (Fin d → ℝ)) ⊆ frontier K)
    (hcard : F.card = 6)
    (hcrit : IsCriticalSet K Z)
    {f z : Fin d → ℝ} (hf : f ∈ F) (hz : z ∈ Z)
    (hpriv : isPriv F Z f z) (huniq : (privOf F Z z).card = 1) :
    ∀ g ∈ F, z + ((1 : ℝ) / 6) • (g - f) ∈ K := by
  have hnext : ∀ g ∈ F, g ≠ f → ∃ g' ∈ F, z + (g - g') ∈ Z.erase z := by
    intro g hg hgf
    have hnotpriv : ¬ isPriv F Z g z := by
      intro hpg
      have h1 : f ∈ privOf F Z z := Finset.mem_filter.mpr ⟨hf, hpriv⟩
      have h2 : g ∈ privOf F Z z := Finset.mem_filter.mpr ⟨hg, hpg⟩
      exact hgf (eq_of_card_le_one (le_of_eq huniq) h2 h1)
    unfold isPriv at hnotpriv
    push_neg at hnotpriv
    obtain ⟨g', hg'F, w, hwZ, heq, hwne⟩ := hnotpriv
    refine ⟨g', hg'F, ?_⟩
    have hweq : z + (g - g') = w := by
      ext i
      have hi := congrFun heq i
      simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢
      linarith
    rw [hweq]
    exact Finset.mem_erase.mpr ⟨hwne, hwZ⟩
  let next : (Fin d → ℝ) → (Fin d → ℝ) := fun g =>
    if h : g ∈ F ∧ g ≠ f then Classical.choose (hnext g h.1 h.2) else f
  have hnext_spec : ∀ g ∈ F, g ≠ f → next g ∈ F ∧ z + (g - next g) ∈ Z.erase z := by
    intro g hg hgf
    simp only [next, dif_pos (And.intro hg hgf)]
    exact Classical.choose_spec (hnext g hg hgf)
  intro g hg
  by_cases hgf : g = f
  · subst hgf
    simpa using frontier_subset_body hK (hZ hz)
  · let iter : ℕ → (Fin d → ℝ) :=
      fun k => @Nat.rec (fun _ => Fin d → ℝ) g (fun _ cur => if cur = f then f else next cur) k
    have hiter_zero : iter 0 = g := rfl
    have hiter_succ : ∀ k, iter (k + 1) = if iter k = f then f else next (iter k) := fun _ => rfl
    have hiter_mem : ∀ k, iter k ∈ F := by
      intro k
      induction k with
      | zero => exact hg
      | succ k ih =>
        rw [hiter_succ]
        split_ifs with h
        · exact hf
        · exact (hnext_spec _ ih h).1
    have hhits : ∃ k ≤ F.card, iter k = f := by
      by_contra hno
      push_neg at hno
      have hmaps : ∀ k ∈ Finset.range (F.card + 1), iter k ∈ F := fun k _ => hiter_mem k
      have hlt : F.card < (Finset.range (F.card + 1)).card := by simp
      obtain ⟨a, ha, b, hb, hab, hiter_eq⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
      have ha_le : a ≤ F.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hb_le : b ≤ F.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      have hex_pair : ∃ i j : ℕ, i < j ∧ j ≤ F.card ∧ iter i = iter j := by
        rcases lt_or_gt_of_ne hab with h1 | h2
        · exact ⟨a, b, h1, hb_le, hiter_eq⟩
        · exact ⟨b, a, h2, ha_le, hiter_eq.symm⟩
      obtain ⟨i, j, hij, hj_le, heq_ij⟩ := hex_pair
      let L : ℕ := j - i
      have hL_pos : 0 < L := Nat.sub_pos_of_lt hij
      have hL_real : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
      let w : ℕ → (Fin d → ℝ) := fun r => z + (iter (i + r) - iter (i + (r + 1)))
      have hw_mem : ∀ r ∈ Finset.range L, w r ∈ Z.erase z := by
        intro r hr
        have hir_lt : i + r < j := by
          have := Finset.mem_range.mp hr
          omega
        have hnef : iter (i + r) ≠ f := hno (i + r) (by omega)
        have hstep : iter (i + (r + 1)) = next (iter (i + r)) := by
          rw [show i + (r + 1) = (i + r) + 1 by omega, hiter_succ, if_neg hnef]
        rw [show w r = z + (iter (i + r) - iter (i + (r + 1))) from rfl, hstep]
        exact (hnext_spec _ (hiter_mem (i + r)) hnef).2
      have hsum_w : ∑ r ∈ Finset.range L, w r = (L : ℝ) • z := by
        have hsplit : ∑ r ∈ Finset.range L, w r =
            (∑ _r ∈ Finset.range L, z) +
            ∑ r ∈ Finset.range L, (iter (i + r) - iter (i + (r + 1))) := by
          simp only [w, Finset.sum_add_distrib]
        rw [hsplit, Finset.sum_const, Finset.card_range, nsmul_eq_real_smul,
          sum_range_sub_succ (fun r => iter (i + r)) L]
        have hijL : i + L = j := Nat.add_sub_of_le (le_of_lt hij)
        rw [add_zero, hijL, heq_ij, sub_self, add_zero]
      let wt : (Fin d → ℝ) → ℝ := fun y =>
        (L : ℝ)⁻¹ * ∑ r ∈ Finset.range L, if w r = y then (1 : ℝ) else 0
      have hz_hull : z ∈ finsetConvexHull (Z.erase z) := by
        refine ⟨wt, ?_, ?_, ?_⟩
        · intro y _
          refine mul_nonneg (inv_nonneg.mpr hL_real.le) (Finset.sum_nonneg fun r _ => ?_)
          split_ifs <;> norm_num
        · simp only [wt, ← Finset.mul_sum]
          rw [Finset.sum_comm]
          have hinner : ∀ r ∈ Finset.range L,
              ∑ y ∈ Z.erase z, (if w r = y then (1 : ℝ) else 0) = 1 := by
            intro r hr
            rw [Finset.sum_ite_eq, if_pos (hw_mem r hr)]
          rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            mul_one, inv_mul_cancel₀ hL_real.ne']
        · have hsmul : ∑ y ∈ Z.erase z, wt y • y =
              (L : ℝ)⁻¹ • ∑ y ∈ Z.erase z, ∑ r ∈ Finset.range L,
                (if w r = y then (1 : ℝ) else 0) • y := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            simp only [wt, mul_smul, Finset.sum_smul]
          rw [hsmul, Finset.sum_comm]
          have hinner : ∀ r ∈ Finset.range L,
              ∑ y ∈ Z.erase z, (if w r = y then (1 : ℝ) else 0) • y = w r := by
            intro r hr
            have h1 : ∀ y ∈ Z.erase z, (if w r = y then (1 : ℝ) else 0) • y =
                if w r = y then y else 0 := fun y _ => by split_ifs <;> simp
            rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq, if_pos (hw_mem r hr)]
          rw [Finset.sum_congr rfl hinner, hsum_w, smul_smul, inv_mul_cancel₀ hL_real.ne', one_smul]
      exact not_mem_finsetConvexHull_erase_of_critical hK hZ hcrit hz hz_hull
    let k : ℕ := Nat.find hhits
    have hk_spec : k ≤ F.card ∧ iter k = f := Nat.find_spec hhits
    have hk_min : ∀ m < k, iter m ≠ f := by
      intro m hm hmf
      have := hk_spec.1
      exact Nat.find_min hhits hm ⟨by omega, hmf⟩
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      have hgf' : g = f := by
        rw [← hiter_zero, ← hk0]
        exact hk_spec.2
      exact hgf hgf'
    have hk_real : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
    have hk_le6 : (k : ℝ) ≤ 6 := by
      have : k ≤ 6 := hcard ▸ hk_spec.1
      exact_mod_cast this
    have havgK : z + (k : ℝ)⁻¹ • (g - f) ∈ K := by
      have heq : z + (k : ℝ)⁻¹ • (g - f) =
          ∑ m ∈ Finset.range k, (k : ℝ)⁻¹ • (z + (iter m - iter (m + 1))) := by
        rw [← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_real_smul, sum_range_sub_succ iter k, hiter_zero, hk_spec.2, smul_add,
          smul_smul, inv_mul_cancel₀ hk_real.ne', one_smul]
      rw [heq]
      apply hK.1.sum_mem
      · intro _ _; exact inv_nonneg.mpr hk_real.le
      · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hk_real.ne']
      · intro m hm
        have hm_lt : m < k := Finset.mem_range.mp hm
        have hstep : iter (m + 1) = next (iter m) := by
          rw [hiter_succ, if_neg (hk_min m hm_lt)]
        rw [hstep]
        have hmem := (hnext_spec _ (hiter_mem m) (hk_min m hm_lt)).2
        exact frontier_subset_body hK (hZ (Finset.mem_of_mem_erase hmem))
    have hcombo : z + ((1 : ℝ) / 6) • (g - f) =
        (1 - (k : ℝ) / 6) • z + ((k : ℝ) / 6) • (z + (k : ℝ)⁻¹ • (g - f)) := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp [hk_real.ne'] <;> ring
    rw [hcombo]
    exact hK.1 (frontier_subset_body hK (hZ hz)) havgK (by linarith) (by positivity) (by ring)

private lemma single_private_group_illuminated {d : ℕ}
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {F Z A : Finset (Fin d → ℝ)}
    (hZ : (Z : Set (Fin d → ℝ)) ⊆ frontier K)
    (hcard : F.card = 6)
    (hcrit : IsCriticalSet K Z)
    (hconn : (overlapGraph F Z).Connected)
    {f : Fin d → ℝ} (hf : f ∈ F)
    (hAsub : A ⊆ Z) (hAne : A.Nonempty)
    (hA : ∀ z ∈ A, isPriv F Z f z ∧ (privOf F Z z).card = 1) :
    ∃ u : Fin d → ℝ, ∀ z ∈ A, Illuminates K u z := by
  obtain ⟨z₀, hz₀A⟩ := hAne
  have hz₀Z : z₀ ∈ Z := hAsub hz₀A
  obtain ⟨a, ha⟩ := hK.2.2
  have hex_c : ∀ z ∈ A, ∃ c : (Fin d → ℝ) → ℝ, ∑ g ∈ F, c g • (g - f) = z - z₀ :=
    fun z hz => walk_diff_linear_comb hconn hz₀Z z (hAsub hz)
  let cOf : (Fin d → ℝ) → (Fin d → ℝ) → ℝ := fun z =>
    if hz : z ∈ A then Classical.choose (hex_c z hz) else fun _ => 0
  have hcOf_eq : ∀ z ∈ A, ∑ g ∈ F, cOf z g • (g - f) = z - z₀ := by
    intro z hz
    simp only [cOf, dif_pos hz]
    exact Classical.choose_spec (hex_c z hz)
  let M : ℝ := 1 + ∑ z ∈ A, ∑ g ∈ F, |cOf z g|
  have hM_ge1 : 1 ≤ M := by
    have : 0 ≤ ∑ z ∈ A, ∑ g ∈ F, |cOf z g| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp only [M]
    linarith
  let ε : ℝ := 1 / (24 * M)
  have hε_pos : 0 < ε := div_pos zero_lt_one (by linarith)
  have hε_le : ε ≤ 1 / 24 := by
    simp only [ε]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  let b : Fin d → ℝ := ((1 : ℝ) / 6) • ∑ g ∈ F, g
  let u : Fin d → ℝ := (b - f) + (2 * ε) • (a - z₀)
  refine ⟨u, fun z hzA => ?_⟩
  have hzZ : z ∈ Z := hAsub hzA
  have hstepK : ∀ g ∈ F, z + ((1 : ℝ) / 6) • (g - f) ∈ K :=
    single_private_step_mem_K hK hZ hcard hcrit hf hzZ (hA z hzA).1 (hA z hzA).2
  let S_c : ℝ := ∑ h ∈ F, cOf z h
  let w : (Fin d → ℝ) → ℝ := fun g =>
    (1 : ℝ) / 6 + 2 * ε * cOf z g - (if g = f then 2 * ε * S_c else 0)
  have hw0 : ∀ g ∈ F, 0 ≤ w g := by
    intro g hg
    have hcg_le : |cOf z g| ≤ M := by
      have h1 : |cOf z g| ≤ ∑ h ∈ F, |cOf z h| :=
        Finset.single_le_sum (fun h _ => abs_nonneg (cOf z h)) hg
      have h2 : ∑ h ∈ F, |cOf z h| ≤ ∑ z' ∈ A, ∑ h ∈ F, |cOf z' h| :=
        Finset.single_le_sum (f := fun z' => ∑ h ∈ F, |cOf z' h|)
          (fun z' _ => Finset.sum_nonneg fun h _ => abs_nonneg (cOf z' h)) hzA
      dsimp only [M]
      linarith
    have hSc_le : |S_c| ≤ M := by
      have h1 : |S_c| ≤ ∑ h ∈ F, |cOf z h| := Finset.abs_sum_le_sum_abs _ _
      have h2 : ∑ h ∈ F, |cOf z h| ≤ ∑ z' ∈ A, ∑ h ∈ F, |cOf z' h| :=
        Finset.single_le_sum (f := fun z' => ∑ h ∈ F, |cOf z' h|)
          (fun z' _ => Finset.sum_nonneg fun h _ => abs_nonneg (cOf z' h)) hzA
      dsimp only [M]
      linarith
    have hεM : 2 * ε * M = 1 / 12 := by
      simp only [ε]
      field_simp [(by linarith : M ≠ 0)] <;> ring
    have hterm1 : -(1 / 12 : ℝ) ≤ 2 * ε * cOf z g := by
      have := (abs_le.mp hcg_le).1
      nlinarith
    have hterm2 : (if g = f then 2 * ε * S_c else 0) ≤ 1 / 12 := by
      split_ifs
      · have := (abs_le.mp hSc_le).2
        nlinarith
      · norm_num
    simp only [w]
    linarith
  have hw1 : ∑ g ∈ F, w g = 1 := by
    simp only [w, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      hcard, nsmul_eq_mul, Nat.cast_ofNat, ← Finset.mul_sum, Finset.sum_ite_eq', if_pos hf]
    simp only [S_c]
    ring
  let p₁ : Fin d → ℝ := ∑ g ∈ F, w g • (z + ((1 : ℝ) / 6) • (g - f))
  have hp₁K : p₁ ∈ K := hK.1.sum_mem hw0 hw1 hstepK
  have hp₁_eq : p₁ = z + ((1 : ℝ) / 6) • ((b - f) + (2 * ε) • (z - z₀)) := by
    have hF6 : (F.card : ℝ) = 6 := by exact_mod_cast hcard
    have hwg : ∑ g ∈ F, w g • (g - f) = (b - f) + (2 * ε) • (z - z₀) := by
      have hsplit : ∑ g ∈ F, w g • (g - f) =
          ((1 : ℝ) / 6) • (∑ g ∈ F, (g - f)) +
          (2 * ε) • (∑ g ∈ F, cOf z g • (g - f)) -
          ∑ g ∈ F, (if g = f then 2 * ε * S_c else 0) • (g - f) := by
        rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun g _ => ?_
        simp only [w, sub_smul, add_smul, smul_smul]
      have hzero : ∑ g ∈ F, (if g = f then 2 * ε * S_c else 0) • (g - f) = 0 :=
        Finset.sum_eq_zero fun g _ => by split_ifs with h <;> simp [h]
      have hbf : ((1 : ℝ) / 6) • ∑ g ∈ F, (g - f) = b - f := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_real_smul, hF6, smul_sub]
        simp only [b, smul_smul]
        rw [show (1 : ℝ) / 6 * 6 = 1 by norm_num, one_smul]
      rw [hsplit, hzero, sub_zero, hbf, hcOf_eq z hzA]
    have hsplit2 : p₁ = (∑ g ∈ F, w g) • z + ((1 : ℝ) / 6) • ∑ g ∈ F, w g • (g - f) := by
      dsimp only [p₁]
      rw [Finset.sum_smul, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [smul_add, smul_smul, smul_smul, mul_comm]
    rw [hsplit2, hw1, one_smul, hwg]
  have h1eps_pos : 0 < 1 - ε / 6 := by linarith
  have hhalf_pos : 0 < (1 : ℝ) / 2 - ε / 6 := by linarith
  let q : Fin d → ℝ :=
    ((1 / 2) / (1 - ε / 6)) • p₁ + (((1 / 2) - ε / 6) / (1 - ε / 6)) • z
  have hqK : q ∈ K := by
    apply hK.1 hp₁K (frontier_subset_body hK (hZ hzZ))
    · exact div_nonneg (by norm_num) h1eps_pos.le
    · exact div_nonneg hhalf_pos.le h1eps_pos.le
    · rw [← add_div, show (1 : ℝ) / 2 + (1 / 2 - ε / 6) = 1 - ε / 6 by ring,
        div_self h1eps_pos.ne']
  have hmem_int : (1 - ε / 6) • q + (ε / 6) • a ∈ interior K :=
    convex_combo_mem_interior hK hqK ha (by linarith) (by linarith)
  have heq_u : z + ((1 : ℝ) / 12) • u = (1 - ε / 6) • q + (ε / 6) • a := by
    have hc1 : (1 - ε / 6) * ((1 / 2) / (1 - ε / 6)) = (1 : ℝ) / 2 := by
      rw [mul_comm, div_mul_cancel₀ _ h1eps_pos.ne']
    have hc2 : (1 - ε / 6) * (((1 / 2) - ε / 6) / (1 - ε / 6)) = (1 : ℝ) / 2 - ε / 6 := by
      rw [mul_comm, div_mul_cancel₀ _ h1eps_pos.ne']
    have hq_cancel : (1 - ε / 6) • q = ((1 : ℝ) / 2) • p₁ + ((1 : ℝ) / 2 - ε / 6) • z := by
      dsimp only [q]
      rw [smul_add, smul_smul, smul_smul, hc1, hc2]
    rw [hq_cancel, hp₁_eq]
    ext i
    simp only [u, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hu_ne : u ≠ 0 := by
    intro h0
    have hz_int : z ∈ interior K := by
      have := hmem_int
      rw [← heq_u, h0, smul_zero, add_zero] at this
      exact this
    exact (hZ hzZ).2 hz_int
  exact ⟨hu_ne, (1 : ℝ) / 12, by norm_num, heq_u ▸ hmem_int⟩

private lemma exclude_h9_s48 {d : ℕ}
    (hHY : HenningYeoLinear4Uniform) (hSt : StehlikTauCritical) (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {F Z : Finset (Fin d → ℝ)}
    (hZne : Z.Nonempty)
    (hZ : (Z : Set (Fin d → ℝ)) ⊆ frontier K)
    (hF : (F : Set (Fin d → ℝ)) ⊆ interior K)
    (hcard : F.card = 6) (hrefl : SatisfiesReflection K F)
    (hcrit : IsCriticalSet K Z)
    (hconn : (overlapGraph F Z).Connected)
    (hm9 : minLights K (Z : Set (Fin d → ℝ)) = 9)
    (hs48 : (F + Z).card = 48) : False := by
  have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
  have hPf_le3 : ∀ f ∈ F, (privFor F Z f).card ≤ 3 := by
    intro f hf
    have := privFor_add_five_mul_le hHY hd hK hZ hF hcard hrefl hf
    omega
  have hpz_ge1 : ∀ z ∈ Z, 1 ≤ (privOf F Z z).card := by
    intro z hz
    obtain ⟨f, hfF, hpriv, _⟩ := exists_exposed_private_output hK hZ hFne hcrit z hz
    exact Finset.card_pos.mpr ⟨f, Finset.mem_filter.mpr ⟨hfF, hpriv⟩⟩
  have hZ_ge17 : 17 ≤ Z.card := by
    have := stehlik_bound hSt hK hZne hZ hrefl hcrit hconn
    omega
  have hsum_le18 : ∑ z ∈ Z, (privOf F Z z).card ≤ 18 := by
    calc ∑ z ∈ Z, (privOf F Z z).card
        = ∑ f ∈ F, (privFor F Z f).card := (sum_privFor_eq_sum_privOf F Z).symm
      _ ≤ ∑ _f ∈ F, 3 := Finset.sum_le_sum hPf_le3
      _ = F.card * 3 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 18 := by rw [hcard]
  let A : Finset (Fin d → ℝ) := Z.filter (fun z => (privOf F Z z).card = 1)
  let R : Finset (Fin d → ℝ) := Z \ A
  have hR_card : R.card ≤ 1 := by
    have hsplit : ∑ z ∈ Z, (privOf F Z z).card =
        (∑ z ∈ A, (privOf F Z z).card) + ∑ z ∈ R, (privOf F Z z).card := by
      have hdisj : Disjoint A R := Finset.disjoint_sdiff
      have hunion : A ∪ R = Z := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
      rw [← Finset.sum_union hdisj, hunion]
    have hA_sum : ∑ z ∈ A, (privOf F Z z).card = A.card := by
      have h1 : ∀ z ∈ A, (privOf F Z z).card = 1 := fun z hz => (Finset.mem_filter.mp hz).2
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
    have hR_sum : 2 * R.card ≤ ∑ z ∈ R, (privOf F Z z).card := by
      calc 2 * R.card = ∑ _z ∈ R, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ z ∈ R, (privOf F Z z).card := by
            refine Finset.sum_le_sum fun z hz => ?_
            have hzZ : z ∈ Z := (Finset.mem_sdiff.mp hz).1
            have hne1 : (privOf F Z z).card ≠ 1 := fun h1 =>
              (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨hzZ, h1⟩)
            have hge1 := hpz_ge1 z hzZ
            omega
    have hAR_card : A.card + R.card = Z.card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    omega
  let Af : (Fin d → ℝ) → Finset (Fin d → ℝ) := fun f => A.filter (fun z => isPriv F Z f z)
  have hex_u : ∀ f ∈ F, (Af f).Nonempty → ∃ u : Fin d → ℝ, ∀ z ∈ Af f, Illuminates K u z := by
    intro f hf hne
    refine single_private_group_illuminated hK hZ hcard hcrit hconn hf
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) hne ?_
    intro z hz
    exact ⟨(Finset.mem_filter.mp hz).2, (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2⟩
  let Fnonempty := F.filter (fun f => (Af f).Nonempty)
  let uOf : (Fin d → ℝ) → (Fin d → ℝ) := fun f =>
    if h : f ∈ F ∧ (Af f).Nonempty then Classical.choose (hex_u f h.1 h.2) else 0
  let UA : Finset (Fin d → ℝ) := Fnonempty.image uOf
  have hUA_card : UA.card ≤ 6 := by
    calc UA.card ≤ Fnonempty.card := Finset.card_image_le
      _ ≤ F.card := Finset.card_filter_le _ _
      _ = 6 := hcard
  have hUA_cov : IlluminatesSet K UA (A : Set (Fin d → ℝ)) := by
    intro z hzA
    have hzZ : z ∈ Z := (Finset.mem_filter.mp hzA).1
    have h1 : (privOf F Z z).card = 1 := (Finset.mem_filter.mp hzA).2
    obtain ⟨f, hf⟩ := Finset.card_pos.mp (by omega : 0 < (privOf F Z z).card)
    have hfF : f ∈ F := (Finset.mem_filter.mp hf).1
    have hpriv : isPriv F Z f z := (Finset.mem_filter.mp hf).2
    have hzAf : z ∈ Af f := Finset.mem_filter.mpr ⟨hzA, hpriv⟩
    have hneAf : (Af f).Nonempty := ⟨z, hzAf⟩
    have hf_in : f ∈ Fnonempty := Finset.mem_filter.mpr ⟨hfF, hneAf⟩
    refine ⟨uOf f, Finset.mem_image_of_mem uOf hf_in, ?_⟩
    simp only [uOf, dif_pos (And.intro hfF hneAf)]
    exact Classical.choose_spec (hex_u f hfF hneAf) z hzAf
  obtain ⟨u₀, hu₀⟩ := hK.2.2
  let UR : Finset (Fin d → ℝ) := R.image (fun z => u₀ - z)
  have hUR_card : UR.card ≤ 1 := Finset.card_image_le.trans hR_card
  have hUR_cov : IlluminatesSet K UR (R : Set (Fin d → ℝ)) := by
    intro z hzR
    refine ⟨u₀ - z, Finset.mem_image_of_mem _ hzR, ?_⟩
    apply illuminates_of_add_mem_interior (hZ (Finset.mem_sdiff.mp hzR).1)
    have : z + (u₀ - z) = u₀ := by ext i; simp
    rw [this]; exact hu₀
  have hcovZ : IlluminatesSet K (UA ∪ UR) (Z : Set (Fin d → ℝ)) := by
    intro z hzZ
    by_cases hzA : z ∈ A
    · obtain ⟨u, hu, hil⟩ := hUA_cov z hzA
      exact ⟨u, Finset.mem_union_left _ hu, hil⟩
    · obtain ⟨u, hu, hil⟩ := hUR_cov z (Finset.mem_sdiff.mpr ⟨hzZ, hzA⟩)
      exact ⟨u, Finset.mem_union_right _ hu, hil⟩
  have hle7 : minLights K (Z : Set (Fin d → ℝ)) ≤ 7 := by
    calc minLights K (Z : Set (Fin d → ℝ))
        ≤ (UA ∪ UR).card := minLights_le_of_cover hcovZ
      _ ≤ UA.card + UR.card := Finset.card_union_le UA UR
      _ ≤ 6 + 1 := Nat.add_le_add hUA_card hUR_card
      _ = 7 := by norm_num
  omega

private lemma list_map_mul_sum {α : Type*} (L : List α) (c : ℕ) (f : α → ℕ) :
    (L.map (fun x => c * f x)).sum = c * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a L' ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private lemma list_le_sum_of_mem {L : List ℕ} {a : ℕ} (ha : a ∈ L) : a ≤ L.sum := by
  induction L with
  | nil => cases ha
  | cons x L' ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | ha'
    · omega
    · have := ih ha'
      omega

private lemma list_map_const_sum {α : Type*} (L : List α) (c : ℕ) (f : α → ℕ)
    (h : ∀ x ∈ L, f x = c) :
    (L.map f).sum = c * L.length := by
  induction L with
  | nil => simp
  | cons a L' ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have ha := h a (List.mem_cons_self ..)
    have hih := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    rw [ha, hih]
    ring

/-! ### Main Theorem: Proposition 7.1 -/

/-- **Proposition 7.1:** `|F + Y| ≤ 48 → m(Y) ≤ 8` for reflected six-point `F ⊂ int(K)`. -/
theorem proposition_7_1_proof
    (hHY : HenningYeoLinear4Uniform) (hSt : StehlikTauCritical)
    {d : ℕ} (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {Y F : Finset (Fin d → ℝ)}
    (hY : (Y : Set (Fin d → ℝ)) ⊆ frontier K)
    (hF : (F : Set (Fin d → ℝ)) ⊆ interior K)
    (hcard : F.card = 6) (hrefl : SatisfiesReflection K F)
    (h48 : (F + Y).card ≤ 48) :
    minLights K (Y : Set (Fin d → ℝ)) ≤ 8 := by
  by_contra hgt
  have hm9 : 9 ≤ minLights K (Y : Set (Fin d → ℝ)) := by omega
  obtain ⟨Ls, hLs_prop, hLs_pw, hLs_sum⟩ :=
    decompose_critical_connected hK Y.card Y rfl hY
  have hsum_s : (Ls.map (fun Z => (F + Z).card)).sum ≤ (F + Y).card := by
    have hmap : (Ls.map (fun Z => (F + Z).card)).sum =
        ((Ls.map (fun Z => F + Z)).map Finset.card).sum := by
      rw [List.map_map]
      rfl
    rw [hmap]
    apply list_pairwise_disjoint_card_le
    · rw [List.pairwise_map]
      exact hLs_pw
    · intro S hS
      rcases List.mem_map.mp hS with ⟨Z, hZ, rfl⟩
      intro x hx
      rcases Finset.mem_add.mp hx with ⟨f, hf, z, hz, rfl⟩
      exact Finset.add_mem_add hf ((hLs_prop Z hZ).1 hz)
  have hpiece : ∀ Z ∈ Ls,
      16 * minLights K (Z : Set (Fin d → ℝ)) ≤ 3 * (F + Z).card := by
    intro Z hZ
    obtain ⟨hZsub, hZne, hZcrit, hZconn⟩ := hLs_prop Z hZ
    exact (piece_main_ineq hHY hSt hd hK hZne (fun z hz => hY (hZsub hz))
      hF hcard hrefl hZcrit hZconn).2
  have hsum_16 : (Ls.map (fun (Z : Finset (Fin d → ℝ)) => 16 * minLights K (Z : Set (Fin d → ℝ)))).sum =
      16 * (Ls.map (fun (Z : Finset (Fin d → ℝ)) => minLights K (Z : Set (Fin d → ℝ)))).sum :=
    list_map_mul_sum Ls 16 (fun (Z : Finset (Fin d → ℝ)) => minLights K (Z : Set (Fin d → ℝ)))
  have hsum_3 : (Ls.map (fun Z => 3 * (F + Z).card)).sum =
      3 * (Ls.map (fun Z => (F + Z).card)).sum :=
    list_map_mul_sum Ls 3 (fun Z => (F + Z).card)
  have hsum_ineq : (Ls.map (fun (Z : Finset (Fin d → ℝ)) => 16 * minLights K (Z : Set (Fin d → ℝ)))).sum ≤
      (Ls.map (fun Z => 3 * (F + Z).card)).sum :=
    list_sum_le_sum Ls (fun (Z : Finset (Fin d → ℝ)) => 16 * minLights K (Z : Set (Fin d → ℝ)))
      (fun Z => 3 * (F + Z).card) hpiece
  have hH_eq9 : (Ls.map (fun (Z : Finset (Fin d → ℝ)) => minLights K (Z : Set (Fin d → ℝ)))).sum = 9 := by
    omega
  have hsum_eq : (Ls.map (fun (Z : Finset (Fin d → ℝ)) => 16 * minLights K (Z : Set (Fin d → ℝ)))).sum =
      (Ls.map (fun Z => 3 * (F + Z).card)).sum := by
    omega
  have hall_eq : ∀ Z ∈ Ls, 16 * minLights K (Z : Set (Fin d → ℝ)) = 3 * (F + Z).card :=
    list_sum_eq_iff Ls (fun (Z : Finset (Fin d → ℝ)) => 16 * minLights K (Z : Set (Fin d → ℝ)))
      (fun Z => 3 * (F + Z).card) hpiece hsum_eq
  have hall_le9 : ∀ Z ∈ Ls, minLights K (Z : Set (Fin d → ℝ)) ≤ 9 := by
    intro Z hZ
    have hmem : minLights K (Z : Set (Fin d → ℝ)) ∈
        Ls.map (fun (W : Finset (Fin d → ℝ)) => minLights K (W : Set (Fin d → ℝ))) :=
      List.mem_map_of_mem hZ
    have hle := list_le_sum_of_mem hmem
    omega
  have hex_3_or_9 : ∃ Z ∈ Ls,
      minLights K (Z : Set (Fin d → ℝ)) = 3 ∨ minLights K (Z : Set (Fin d → ℝ)) = 9 := by
    by_contra hnone
    push_neg at hnone
    have hall6 : ∀ Z ∈ Ls, minLights K (Z : Set (Fin d → ℝ)) = 6 := by
      intro Z hZ
      obtain ⟨hZsub, hZne, _, _⟩ := hLs_prop Z hZ
      have hpos := minLights_pos_of_nonempty hK hZne (fun z hz => hY (hZsub hz))
      have heq := hall_eq Z hZ
      have hle := hall_le9 Z hZ
      have hne3 := (hnone Z hZ).1
      have hne9 := (hnone Z hZ).2
      omega
    have hsum6 : (Ls.map (fun (Z : Finset (Fin d → ℝ)) => minLights K (Z : Set (Fin d → ℝ)))).sum =
        6 * Ls.length :=
      list_map_const_sum Ls 6 (fun (Z : Finset (Fin d → ℝ)) => minLights K (Z : Set (Fin d → ℝ))) hall6
    omega
  obtain ⟨Z, hZ, h3 | h9⟩ := hex_3_or_9
  · obtain ⟨hZsub, hZne, hZcrit, hZconn⟩ := hLs_prop Z hZ
    have hs16 : (F + Z).card = 16 := by
      have := hall_eq Z hZ
      omega
    exact exclude_h3_s16 hHY hSt hd hK hZne (fun z hz => hY (hZsub hz)) hF hcard hrefl
      hZcrit hZconn h3 hs16
  · obtain ⟨hZsub, hZne, hZcrit, hZconn⟩ := hLs_prop Z hZ
    have hs48 : (F + Z).card = 48 := by
      have := hall_eq Z hZ
      omega
    exact exclude_h9_s48 hHY hSt hd hK hZne (fun z hz => hY (hZsub hz)) hF hcard hrefl
      hZcrit hZconn h9 hs48

end LatticeVolumesIllumination.Sec7
