-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LatticeVolumesIllumination.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 5 (Intro): Tilings and Doubling Modulo `2Λ` (Lemma 5.1)

Proves Lemma 5.1(a), (b), (c):
- (a) Reflection + tiling `S = F - f₀` of `Γ = ⟨F - F⟩` implies `|F + Y| ≥ |F| m(Y)`.
- (b) Doubling modulo `2Λ`: `|F + Y| ≤ ∑_{a ∈ Λ/2Λ} N((t + y₀ + a)/2) ≤ 2^r M`, and
  strict inequality `< 2^r M` forces `m(Y) ≤ 2^r - 1` when `|F + Y| ≥ M m(Y)`.
- (c) Every nonempty affinely independent `F` tiles `⟨F - F⟩`; every nonempty open lattice
  section `F = (t + Λ) ∩ int(K)` with `|F| ≤ 4` or lying on at most two parallel lines tiles
  `⟨F - F⟩`.
-/

open Set Finset
open scoped Pointwise Classical

@[expose] public section

namespace LatticeVolumesIllumination.Sec5

/-! ### Helper lemmas for `diffGroup`, convexity, and `minLights` -/

private lemma addSubgroup_closure_le {G : Type*} [AddCommGroup G] {s : Set G}
    {K : AddSubgroup G} (hs : s ⊆ (K : Set G)) : AddSubgroup.closure s ≤ K := by
  intro x hx
  rw [AddSubgroup.mem_closure] at hx
  exact hx K hs

private lemma sub_mem_diffGroup {G : Type*} [AddCommGroup G] {S : Set G} {a b : G}
    (ha : a ∈ S) (hb : b ∈ S) : a - b ∈ diffGroup S :=
  AddSubgroup.subset_closure ⟨a, ha, b, hb, rfl⟩

private lemma diffGroup_le_of_coset {G : Type*} [AddCommGroup G] {S : Set G}
    {Λ : AddSubgroup G} {t : G} (h : ∀ x ∈ S, x - t ∈ Λ) :
    diffGroup S ≤ Λ := by
  refine addSubgroup_closure_le ?_
  rintro _ ⟨a, ha, b, hb, rfl⟩
  have heq : a - b = (a - t) - (b - t) := by abel
  rw [heq]
  exact Λ.sub_mem (h a ha) (h b hb)

private lemma zsmul_eq_intCast_smul {d : ℕ} (k : ℤ) (x : Fin d → ℝ) :
    k • x = (k : ℝ) • x := by
  ext j
  simp [zsmul_eq_mul]

private lemma intCast_smul_mem_addSubgroup {d : ℕ} {A : AddSubgroup (Fin d → ℝ)}
    {x : Fin d → ℝ} (hx : x ∈ A) (k : ℤ) : (k : ℝ) • x ∈ A := by
  rw [← zsmul_eq_intCast_smul]
  exact A.zsmul_mem hx k

private lemma midpoint_mem_interior {d : ℕ} {K : Set (Fin d → ℝ)} (hconv : Convex ℝ K)
    {f y : Fin d → ℝ} (hf : f ∈ interior K) (hy : y ∈ K) :
    (2 : ℝ)⁻¹ • (f + y) ∈ interior K := by
  let g : (Fin d → ℝ) → (Fin d → ℝ) := fun z => (2 : ℝ) • z - y
  have hg_cont : Continuous g := (continuous_const_smul (2 : ℝ)).sub continuous_const
  have hW_open : IsOpen (g ⁻¹' interior K) := isOpen_interior.preimage hg_cont
  have hW_sub : g ⁻¹' interior K ⊆ K := by
    intro z hz
    have hcomb : (2 : ℝ)⁻¹ • g z + (2 : ℝ)⁻¹ • y ∈ K :=
      hconv (interior_subset hz) hy (by norm_num) (by norm_num) (by norm_num)
    have heq : (2 : ℝ)⁻¹ • g z + (2 : ℝ)⁻¹ • y = z := by
      ext j
      simp only [g, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    rwa [heq] at hcomb
  have hmem : (2 : ℝ)⁻¹ • (f + y) ∈ g ⁻¹' interior K := by
    change g ((2 : ℝ)⁻¹ • (f + y)) ∈ interior K
    have heq : g ((2 : ℝ)⁻¹ • (f + y)) = f := by
      ext j
      simp only [g, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    rwa [heq]
  exact interior_maximal hW_sub hW_open hmem

private lemma interior_convex {d : ℕ} {K : Set (Fin d → ℝ)} (hconv : Convex ℝ K) :
    Convex ℝ (interior K) := by
  intro x hx y hy a b ha hb hab
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by linarith
    subst ha0
    rw [hb1]
    simpa using hy
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have ha_ne : a ≠ 0 := ne_of_gt ha_pos
    let g : (Fin d → ℝ) → (Fin d → ℝ) := fun z => a⁻¹ • (z - b • y)
    have hg_cont : Continuous g := (continuous_id.sub continuous_const).const_smul a⁻¹
    have hW_open : IsOpen (g ⁻¹' interior K) := isOpen_interior.preimage hg_cont
    have hW_sub : g ⁻¹' interior K ⊆ K := by
      intro z hz
      have hcomb : a • g z + b • y ∈ K := hconv (interior_subset hz) (interior_subset hy) ha hb hab
      have heq : a • g z + b • y = z := by
        ext j
        simp only [g, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        calc a * (a⁻¹ * (z j - b * y j)) + b * y j
            = (a * a⁻¹) * (z j - b * y j) + b * y j := by ring
          _ = 1 * (z j - b * y j) + b * y j := by rw [mul_inv_cancel₀ ha_ne]
          _ = z j := by ring
      rwa [heq] at hcomb
    have hmem : a • x + b • y ∈ g ⁻¹' interior K := by
      change g (a • x + b • y) ∈ interior K
      have heq : g (a • x + b • y) = x := by
        ext j
        simp only [g, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        calc a⁻¹ * (a * x j + b * y j - b * y j)
            = (a⁻¹ * a) * x j := by ring
          _ = 1 * x j := by rw [inv_mul_cancel₀ ha_ne]
          _ = x j := by ring
      rwa [heq]
    exact interior_maximal hW_sub hW_open hmem

private lemma minLights_le_card {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K X : Set E} {U : Finset E} (hU : IlluminatesSet K U X) :
    minLights K X ≤ U.card :=
  Nat.sInf_le ⟨U, le_rfl, hU⟩

private lemma exists_minLights_cover {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsConvexBody K) {X : Finset E} (hX : (X : Set E) ⊆ frontier K) :
    ∃ U : Finset E, U.card ≤ minLights K (X : Set E) ∧ IlluminatesSet K U (X : Set E) := by
  obtain ⟨x₀, hx₀⟩ := hK.2.2
  have hne : {n : ℕ | ∃ U : Finset E, U.card ≤ n ∧ IlluminatesSet K U (X : Set E)}.Nonempty := by
    refine ⟨(X.image (fun y => x₀ - y)).card, X.image (fun y => x₀ - y), le_rfl, ?_⟩
    intro y hy
    refine ⟨x₀ - y, Finset.mem_image.mpr ⟨y, hy, rfl⟩, ?_, 1, zero_lt_one, ?_⟩
    · intro h0
      have hyx : y = x₀ := (sub_eq_zero.mp h0).symm
      exact (hX hy).2 (hyx ▸ hx₀)
    · rw [one_smul]
      have heq : y + (x₀ - y) = x₀ := by abel
      rwa [heq]
  exact Nat.sInf_mem hne

private lemma minLights_biUnion_le {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E]
    {K : Set E} (hK : IsConvexBody K) (I : Finset ι) (g : ι → Finset E)
    (hg : ∀ i ∈ I, (g i : Set E) ⊆ frontier K) :
    minLights K ((I.biUnion g : Finset E) : Set E) ≤ ∑ i ∈ I, minLights K (g i : Set E) := by
  let U : ι → Finset E := fun i =>
    if hi : i ∈ I then Classical.choose (exists_minLights_cover hK (hg i hi)) else ∅
  have hU_spec : ∀ i (hi : i ∈ I),
      (U i).card ≤ minLights K (g i : Set E) ∧ IlluminatesSet K (U i) (g i : Set E) := by
    intro i hi
    simp only [U, dif_pos hi]
    exact Classical.choose_spec (exists_minLights_cover hK (hg i hi))
  have hillum : IlluminatesSet K (I.biUnion U) ((I.biUnion g : Finset E) : Set E) := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_biUnion] at hx
    obtain ⟨i, hi, hxi⟩ := hx
    obtain ⟨u, hu, hill⟩ := (hU_spec i hi).2 x hxi
    exact ⟨u, Finset.mem_biUnion.mpr ⟨i, hi, hu⟩, hill⟩
  calc minLights K ((I.biUnion g : Finset E) : Set E)
      ≤ (I.biUnion U).card := minLights_le_card hillum
    _ ≤ ∑ i ∈ I, (U i).card := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ I, minLights K (g i : Set E) :=
        Finset.sum_le_sum fun i hi => (hU_spec i hi).1

private lemma lemma_5_1_a_single_coset {d : ℕ}
    {K : Set (Fin d → ℝ)} {Y F : Finset (Fin d → ℝ)}
    (hY : (Y : Set (Fin d → ℝ)) ⊆ frontier K)
    {f₀ y₀ : Fin d → ℝ}
    (hcoset : ∀ y ∈ Y, y - y₀ ∈ diffGroup (F : Set (Fin d → ℝ)))
    (hrefl : SatisfiesReflection K F)
    (htile : TilesAddGroup (F.image (· - f₀)) (diffGroup (F : Set (Fin d → ℝ)))) :
    F.card * minLights K (Y : Set (Fin d → ℝ)) ≤ (F + Y).card := by
  set Γ := diffGroup (F : Set (Fin d → ℝ))
  set S := F.image (· - f₀)
  obtain ⟨hSΓ, B, hBΓ, huniq⟩ := htile
  obtain ⟨p, hp⟩ := hrefl
  have hScard : S.card = F.card :=
    Finset.card_image_of_injective F fun a b h => by
      simpa using congrArg (· + f₀) h
  let C : (Fin d → ℝ) → Finset (Fin d → ℝ) :=
    fun s₀ => (F + Y).filter (fun x => ∃ b ∈ B, x = f₀ + y₀ - s₀ - b)
  have hdisj : (S : Set (Fin d → ℝ)).PairwiseDisjoint C := by
    intro s₁ hs₁ s₂ hs₂ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_
    rw [Finset.mem_filter] at hx₁ hx₂
    obtain ⟨b₁, hb₁, h1⟩ := hx₁.2
    obtain ⟨b₂, hb₂, h2⟩ := hx₂.2
    have hsum : s₁ + b₁ = s₂ + b₂ := by
      have heq : f₀ + y₀ - s₁ - b₁ = f₀ + y₀ - s₂ - b₂ := h1.symm.trans h2
      have := congrArg (fun z => f₀ + y₀ - z) heq
      simpa [sub_sub] using this
    have hγ : s₁ + b₁ ∈ Γ := Γ.add_mem (hSΓ s₁ hs₁) (hBΓ hb₁)
    have hpair : ((s₁, b₁) : (Fin d → ℝ) × (Fin d → ℝ)) = (s₂, b₂) :=
      (huniq (s₁ + b₁) hγ).unique ⟨hs₁, hb₁, rfl⟩ ⟨hs₂, hb₂, hsum.symm⟩
    exact hne (congrArg Prod.fst hpair)
  have hbound_s : ∀ s₀ ∈ S, minLights K (Y : Set (Fin d → ℝ)) ≤ (C s₀).card := by
    intro s₀ hs₀
    let U := (C s₀).image (fun x => p - x)
    have hill : IlluminatesSet K U (Y : Set (Fin d → ℝ)) := by
      intro y hy
      have hy' : y ∈ Y := hy
      have hγ : -s₀ + y₀ - y ∈ Γ := by
        have heq : -s₀ + y₀ - y = -s₀ + -(y - y₀) := by abel
        rw [heq]
        exact Γ.add_mem (Γ.neg_mem (hSΓ s₀ hs₀)) (Γ.neg_mem (hcoset y hy'))
      obtain ⟨⟨s, b⟩, ⟨hsS, hbB, hsb⟩, _⟩ := huniq (-s₀ + y₀ - y) hγ
      obtain ⟨f, hfF, hfs⟩ := Finset.mem_image.mp hsS
      let x := f + y
      have hx_mem : x ∈ C s₀ := by
        refine Finset.mem_filter.mpr ⟨Finset.add_mem_add hfF hy', b, hbB, ?_⟩
        have h1 : (f - f₀) + b = -s₀ + y₀ - y := by rwa [hfs]
        have := congrArg (fun z => z + (f₀ + y - b)) h1
        simpa [x] using (show f + y = f₀ + y₀ - s₀ - b by
          have hzero : (f + y) - (f₀ + y₀ - s₀ - b) = ((f - f₀) + b) - (-s₀ + y₀ - y) := by abel
          rw [h1, sub_self] at hzero
          exact sub_eq_zero.mp hzero)
      refine ⟨p - x, Finset.mem_image.mpr ⟨x, hx_mem, rfl⟩, ?_, 1, zero_lt_one, ?_⟩
      · intro h0
        have hpx : p = f + y := sub_eq_zero.mp h0
        have hypf : y = p - f := by rw [hpx]; abel
        exact (hY hy).2 (hypf ▸ hp f hfF)
      · rw [one_smul]
        have heq : y + (p - x) = p - f := by simp only [x]; abel
        rw [heq]
        exact hp f hfF
    exact (minLights_le_card hill).trans Finset.card_image_le
  calc F.card * minLights K (Y : Set (Fin d → ℝ))
      = S.card * minLights K (Y : Set (Fin d → ℝ)) := by rw [hScard]
    _ = ∑ _s₀ ∈ S, minLights K (Y : Set (Fin d → ℝ)) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ s₀ ∈ S, (C s₀).card := Finset.sum_le_sum hbound_s
    _ = (S.biUnion C).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (F + Y).card := Finset.card_le_card (Finset.biUnion_subset.mpr fun s₀ _ => Finset.filter_subset _ _)

/-- **Lemma 5.1(a):** If `F ⊂ int(K)` satisfies the reflection hypothesis and `S = F - f₀`
tiles `⟨F - F⟩`, then `|F + Y| ≥ |F| m(Y)` for every finite `Y ⊂ ∂K`. -/
theorem lemma_5_1_a {d : ℕ} (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {Y F : Finset (Fin d → ℝ)}
    (hY : (Y : Set (Fin d → ℝ)) ⊆ frontier K)
    (hF : (F : Set (Fin d → ℝ)) ⊆ interior K)
    {f₀ : Fin d → ℝ} (hf₀ : f₀ ∈ F)
    (hrefl : SatisfiesReflection K F)
    (htile : TilesAddGroup (F.image (· - f₀)) (diffGroup (F : Set (Fin d → ℝ)))) :
    F.card * minLights K (Y : Set (Fin d → ℝ)) ≤ (F + Y).card := by
  let _ := hd; let _ := hF; let _ := hf₀
  set Γ := diffGroup (F : Set (Fin d → ℝ))
  let slice : (Fin d → ℝ) → Finset (Fin d → ℝ) := fun y => Y.filter (fun z => z - y ∈ Γ)
  let P : Finset (Finset (Fin d → ℝ)) := Y.image slice
  have hP_sub : ∀ A ∈ P, A ⊆ Y := by
    intro A hA
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hA
    exact Finset.filter_subset _ Y
  have hP_biUnion : P.biUnion id = Y := by
    ext y
    simp only [Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨A, hA, hyA⟩
      exact hP_sub A hA hyA
    · intro hy
      refine ⟨slice y, Finset.mem_image.mpr ⟨y, hy, rfl⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨hy, by rw [sub_self]; exact Γ.zero_mem⟩
  have hP_disj : (P : Set (Finset (Fin d → ℝ))).PairwiseDisjoint (fun A => F + A) := by
    intro A₁ hA₁ A₂ hA₂ hne
    obtain ⟨y₁, _, rfl⟩ := Finset.mem_image.mp hA₁
    obtain ⟨y₂, _, rfl⟩ := Finset.mem_image.mp hA₂
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_
    obtain ⟨f₁, hf₁, z₁, hz₁, h1⟩ := Finset.mem_add.mp hx₁
    obtain ⟨f₂, hf₂, z₂, hz₂, h2⟩ := Finset.mem_add.mp hx₂
    rw [Finset.mem_filter] at hz₁ hz₂
    have hz12 : z₁ - z₂ ∈ Γ := by
      have heq : z₁ - z₂ = f₂ - f₁ := by
        have hsum : f₁ + z₁ = f₂ + z₂ := h1.trans h2.symm
        have h0 : (z₁ - z₂) - (f₂ - f₁) = (f₁ + z₁) - (f₂ + z₂) := by abel
        rw [hsum, sub_self] at h0
        exact sub_eq_zero.mp h0
      rw [heq]
      exact sub_mem_diffGroup hf₂ hf₁
    have hy12 : y₁ - y₂ ∈ Γ := by
      have heq : y₁ - y₂ = (z₂ - y₂) - (z₁ - y₁) + (z₁ - z₂) := by abel
      rw [heq]
      exact Γ.add_mem (Γ.sub_mem hz₂.2 hz₁.2) hz12
    apply hne
    ext z
    simp only [slice, Finset.mem_filter]
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
    · have heq : z - y₂ = (z - y₁) + (y₁ - y₂) := by abel
      rw [heq]; exact Γ.add_mem h hy12
    · have heq : z - y₁ = (z - y₂) - (y₁ - y₂) := by abel
      rw [heq]; exact Γ.sub_mem h hy12
  have hmin : minLights K (Y : Set (Fin d → ℝ)) ≤ ∑ A ∈ P, minLights K (A : Set (Fin d → ℝ)) := by
    rw [← hP_biUnion]
    exact minLights_biUnion_le hK P id fun A hA =>
      (Finset.coe_subset.mpr (hP_sub A hA)).trans hY
  have hsingle : ∀ A ∈ P, F.card * minLights K (A : Set (Fin d → ℝ)) ≤ (F + A).card := by
    intro A hA
    obtain ⟨y₀, _, rfl⟩ := Finset.mem_image.mp hA
    exact lemma_5_1_a_single_coset (f₀ := f₀) (y₀ := y₀)
      ((Finset.coe_subset.mpr (Finset.filter_subset _ Y)).trans hY)
      (fun z hz => (Finset.mem_filter.mp hz).2) hrefl htile
  calc F.card * minLights K (Y : Set (Fin d → ℝ))
      ≤ F.card * ∑ A ∈ P, minLights K (A : Set (Fin d → ℝ)) := Nat.mul_le_mul_left _ hmin
    _ = ∑ A ∈ P, F.card * minLights K (A : Set (Fin d → ℝ)) := Finset.mul_sum _ _ _
    _ ≤ ∑ A ∈ P, (F + A).card := Finset.sum_le_sum hsingle
    _ = (P.biUnion (fun A => F + A)).card := (Finset.card_biUnion hP_disj).symm
    _ ≤ (F + Y).card := by
        refine Finset.card_le_card (Finset.biUnion_subset.mpr fun A hA x hx => ?_)
        obtain ⟨f, hf, z, hz, rfl⟩ := Finset.mem_add.mp hx
        exact Finset.add_mem_add hf (hP_sub A hA hz)

/-! ### Helper lemmas for rank-`r` lattices and open sections -/

private lemma mem_span_range_int_iff {d r : ℕ} {v : Fin r → (Fin d → ℝ)} {x : Fin d → ℝ} :
    x ∈ Submodule.span ℤ (Set.range v) ↔ ∃ c : Fin r → ℤ, ∑ i : Fin r, (c i : ℝ) • v i = x := by
  constructor
  · intro hx
    let M : Submodule ℤ (Fin d → ℝ) :=
      { carrier := {y | ∃ c : Fin r → ℤ, ∑ i : Fin r, (c i : ℝ) • v i = y}
        zero_mem' := ⟨0, by simp⟩
        add_mem' := by
          rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
          refine ⟨c₁ + c₂, ?_⟩
          simp [add_smul, Finset.sum_add_distrib]
        smul_mem' := by
          rintro k _ ⟨c, rfl⟩
          refine ⟨fun i => k * c i, ?_⟩
          rw [zsmul_eq_intCast_smul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Int.cast_mul, mul_smul] }
    have hle : Submodule.span ℤ (Set.range v) ≤ M := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      refine ⟨fun j => if j = i then 1 else 0, ?_⟩
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    exact hle hx
  · rintro ⟨c, rfl⟩
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [← zsmul_eq_intCast_smul]
    exact Submodule.smul_mem _ (c i) (Submodule.subset_span ⟨i, rfl⟩)

private lemma exists_norm_lower_bound_of_indep {d r : ℕ} (hr : 0 < r)
    {v : Fin r → (Fin d → ℝ)} (hv : LinearIndependent ℝ v) :
    ∃ m : ℝ, 0 < m ∧ ∀ a : Fin r → ℝ, m * ‖a‖ ≤ ‖∑ i : Fin r, a i • v i‖ := by
  let f : (Fin r → ℝ) → (Fin d → ℝ) := fun a => ∑ i : Fin r, a i • v i
  have hf_cont : Continuous f := by
    have hsum : ∀ s : Finset (Fin r), Continuous (fun a : Fin r → ℝ => ∑ i ∈ s, a i • v i) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simpa using (continuous_const : Continuous (fun _ : Fin r → ℝ => (0 : Fin d → ℝ)))
      | insert i s hi ih =>
        have hstep : (fun a : Fin r → ℝ => ∑ j ∈ insert i s, a j • v j) =
            fun a : Fin r → ℝ => a i • v i + ∑ j ∈ s, a j • v j :=
          funext fun a => Finset.sum_insert hi
        rw [hstep]
        exact ((continuous_apply i).smul continuous_const).add ih
    exact hsum Finset.univ
  have hs_comp : IsCompact (Metric.sphere (0 : Fin r → ℝ) 1) := isCompact_sphere 0 1
  have hs_ne : (Metric.sphere (0 : Fin r → ℝ) 1).Nonempty := by
    let e₀ : Fin r → ℝ := fun i => if i = ⟨0, hr⟩ then 1 else 0
    have he₀ : ‖e₀‖ = 1 := by
      refine le_antisymm ?_ ?_
      · exact (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr fun i => by
          by_cases h : i = ⟨0, hr⟩ <;> simp [e₀, h]
      · calc (1 : ℝ) = ‖e₀ ⟨0, hr⟩‖ := by simp [e₀]
          _ ≤ ‖e₀‖ := norm_le_pi_norm e₀ ⟨0, hr⟩
    exact ⟨e₀, by rw [Metric.mem_sphere, dist_zero_right]; exact he₀⟩
  obtain ⟨a₀, ha₀_mem, ha₀_min⟩ := hs_comp.exists_isMinOn hs_ne hf_cont.norm.continuousOn
  have ha₀_norm : ‖a₀‖ = 1 := by
    rw [Metric.mem_sphere, dist_zero_right] at ha₀_mem
    exact ha₀_mem
  have ha₀_ne : a₀ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at ha₀_norm; norm_num at ha₀_norm
  have hfa₀_ne : f a₀ ≠ 0 := by
    intro h0
    apply ha₀_ne
    funext i
    exact Fintype.linearIndependent_iff.mp hv a₀ h0 i
  refine ⟨‖f a₀‖, norm_pos_iff.mpr hfa₀_ne, fun a => ?_⟩
  by_cases ha : a = 0
  · subst ha; simp [f]
  · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    let u : Fin r → ℝ := ‖a‖⁻¹ • a
    have hu_norm : ‖u‖ = 1 := by
      simp only [u, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha_pos),
        inv_mul_cancel₀ (ne_of_gt ha_pos)]
    have hu_mem : u ∈ Metric.sphere (0 : Fin r → ℝ) 1 := by
      rw [Metric.mem_sphere, dist_zero_right]; exact hu_norm
    have hmin : ‖f a₀‖ ≤ ‖f u‖ := ha₀_min hu_mem
    have hfu : f u = ‖a‖⁻¹ • f a := by
      simp only [f, u, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]
    rw [hfu, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha_pos)] at hmin
    have hmul := mul_le_mul_of_nonneg_right hmin (le_of_lt ha_pos)
    calc ‖f a₀‖ * ‖a‖ ≤ ‖a‖⁻¹ * ‖f a‖ * ‖a‖ := hmul
      _ = (‖a‖⁻¹ * ‖a‖) * ‖f a‖ := by ring
      _ = ‖f a‖ := by rw [inv_mul_cancel₀ (ne_of_gt ha_pos), one_mul]

private lemma finite_lattice_ball {d r : ℕ} {Λ : AddSubgroup (Fin d → ℝ)}
    (hΛ : IsRankRLattice r Λ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ B : Finset (Fin d → ℝ), {a : Fin d → ℝ | a ∈ Λ ∧ ‖a‖ ≤ R} ⊆ (B : Set (Fin d → ℝ)) := by
  obtain ⟨v, hv_ind, hΛ_eq⟩ := hΛ
  by_cases hr0 : r = 0
  · subst hr0
    refine ⟨{0}, fun a ⟨haΛ, _⟩ => ?_⟩
    have ha_span : a ∈ Submodule.span ℤ (Set.range v) := (Set.ext_iff.mp hΛ_eq a).mp haΛ
    obtain ⟨c, rfl⟩ := mem_span_range_int_iff.mp ha_span
    simp
  · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
    obtain ⟨m, hm_pos, hm_bound⟩ := exists_norm_lower_bound_of_indep hr_pos hv_ind
    let N : ℕ := Nat.ceil (R / m)
    let box : Finset (Fin r → ℤ) := Fintype.piFinset fun _ : Fin r => Finset.Icc (-(N : ℤ)) (N : ℤ)
    refine ⟨box.image (fun c : Fin r → ℤ => ∑ i : Fin r, (c i : ℝ) • v i), ?_⟩
    intro a ⟨haΛ, haR⟩
    have ha_span : a ∈ Submodule.span ℤ (Set.range v) := (Set.ext_iff.mp hΛ_eq a).mp haΛ
    obtain ⟨c, hc⟩ := mem_span_range_int_iff.mp ha_span
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨c, Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_, hc⟩
    have h1 : m * ‖fun j => (c j : ℝ)‖ ≤ R := by
      calc m * ‖fun j => (c j : ℝ)‖ ≤ ‖∑ j : Fin r, (c j : ℝ) • v j‖ := hm_bound (fun j => (c j : ℝ))
        _ = ‖a‖ := by rw [hc]
        _ ≤ R := haR
    have h2 : ‖fun j => (c j : ℝ)‖ ≤ (N : ℝ) := by
      have hdiv : ‖fun j => (c j : ℝ)‖ ≤ R / m := (le_div_iff₀' hm_pos).mpr h1
      exact hdiv.trans (Nat.le_ceil _)
    have h3 : |(c i : ℝ)| ≤ (N : ℝ) := by
      calc |(c i : ℝ)| = ‖(c i : ℝ)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fun j => (c j : ℝ)‖ := norm_le_pi_norm (fun j => (c j : ℝ)) i
        _ ≤ (N : ℝ) := h2
    have h4 := abs_le.mp h3
    constructor
    · exact Int.cast_le.mp (by simpa using h4.1)
    · exact Int.cast_le.mp (by simpa using h4.2)

private lemma openSection_finite_and_bounded {d r : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {Λ : AddSubgroup (Fin d → ℝ)} (hΛ : IsRankRLattice r Λ) :
    ∃ B : ℕ, ∀ x : Fin d → ℝ,
      (openSection (interior K) Λ x).Finite ∧ (openSection (interior K) Λ x).ncard ≤ B := by
  obtain ⟨R₀, hR₀⟩ := hK.2.1.isBounded.subset_closedBall 0
  let R : ℝ := max R₀ 0
  have hR_nonneg : 0 ≤ R := le_max_right R₀ 0
  have hK_norm : ∀ z ∈ K, ‖z‖ ≤ R := by
    intro z hz
    have h1 : dist z 0 ≤ R₀ := hR₀ hz
    rw [dist_zero_right] at h1
    exact h1.trans (le_max_left R₀ 0)
  obtain ⟨Bset, hBset⟩ := finite_lattice_ball hΛ (by linarith : 0 ≤ 2 * R)
  refine ⟨Bset.card, fun x => ?_⟩
  by_cases hne : (openSection (interior K) Λ x).Nonempty
  · obtain ⟨z₀, hz₀⟩ := hne
    have hinj : Set.InjOn (fun z => z - z₀) (openSection (interior K) Λ x) :=
      fun a _ b _ h => by simpa using congrArg (· + z₀) h
    have himg : (fun z => z - z₀) '' openSection (interior K) Λ x ⊆ (Bset : Set (Fin d → ℝ)) := by
      rintro _ ⟨z, hz, rfl⟩
      apply hBset
      refine ⟨?_, ?_⟩
      · dsimp only
        have heq : z - z₀ = (z - x) - (z₀ - x) := by abel
        rw [heq]
        exact Λ.sub_mem hz.2 hz₀.2
      · dsimp only
        have h1 : ‖z‖ ≤ R := hK_norm z (interior_subset hz.1)
        have h2 : ‖z₀‖ ≤ R := hK_norm z₀ (interior_subset hz₀.1)
        calc ‖z - z₀‖ ≤ ‖z‖ + ‖z₀‖ := norm_sub_le z z₀
          _ ≤ R + R := add_le_add h1 h2
          _ = 2 * R := by ring
    have hfin_img : ((fun z => z - z₀) '' openSection (interior K) Λ x).Finite :=
      (Finset.finite_toSet Bset).subset himg
    have hfin : (openSection (interior K) Λ x).Finite := hfin_img.of_finite_image hinj
    refine ⟨hfin, ?_⟩
    have hcard_eq : (openSection (interior K) Λ x).ncard = hfin.toFinset.card := by
      rw [← Set.ncard_coe_finset hfin.toFinset, Set.Finite.coe_toFinset]
    have himg_fin : hfin.toFinset.image (fun z => z - z₀) ⊆ Bset := by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      exact Finset.mem_coe.mp (himg ⟨z, hfin.mem_toFinset.mp hz, rfl⟩)
    calc (openSection (interior K) Λ x).ncard
        = hfin.toFinset.card := hcard_eq
      _ = (hfin.toFinset.image (fun z => z - z₀)).card :=
            (Finset.card_image_of_injective _ fun a b h => by simpa using congrArg (· + z₀) h).symm
      _ ≤ Bset.card := Finset.card_le_card himg_fin
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    exact ⟨Set.finite_empty, by simp⟩

/-- **Lemma 5.1(b):** Doubling modulo `2Λ`: for `Y ⊆ y₀ + Λ` in `∂K` with rank-`r` lattice `Λ`,
maximum open section size `M`, and any open section `F = (t + Λ) ∩ int(K)`,
`|F + Y| ≤ 2^r M`. Moreover, if `F` is maximal (`|F| = M`), `|F + Y| ≥ M m(Y)`, and some
half-coset `((t + y₀ + a)/2 + Λ) ∩ int(K)` (`a ∈ Λ`) has `< M` points, then `m(Y) ≤ 2^r - 1`. -/
theorem lemma_5_1_b {d r : ℕ} (hd : 1 ≤ d) (hr : r ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {Y F : Finset (Fin d → ℝ)} (hYne : Y.Nonempty)
    (hY : (Y : Set (Fin d → ℝ)) ⊆ frontier K)
    {Λ : AddSubgroup (Fin d → ℝ)} (hΛ : IsRankRLattice r Λ)
    {y₀ t : Fin d → ℝ} (hcoset : ∀ y ∈ Y, y - y₀ ∈ Λ)
    (hF : (F : Set (Fin d → ℝ)) = openSection (interior K) Λ t) :
    let M := maxOpenSectionSize (interior K) Λ
    (F + Y).card ≤ 2 ^ r * M ∧
    ((∃ a ∈ Λ, (openSection (interior K) Λ ((2 : ℝ)⁻¹ • (t + y₀ + a))).ncard < M) →
      (F + Y).card < 2 ^ r * M) ∧
    (F.card = M → M * minLights K (Y : Set (Fin d → ℝ)) ≤ (F + Y).card →
      minLights K (Y : Set (Fin d → ℝ)) ≤ 2 ^ r ∧
      ((∃ a ∈ Λ, (openSection (interior K) Λ ((2 : ℝ)⁻¹ • (t + y₀ + a))).ncard < M) →
        minLights K (Y : Set (Fin d → ℝ)) + 1 ≤ 2 ^ r)) := by
  let _ := hd; let _ := hr; let _ := hYne
  dsimp only
  set M := maxOpenSectionSize (interior K) Λ
  obtain ⟨B, hB⟩ := openSection_finite_and_bounded hK hΛ
  have hBdd : BddAbove {k : ℕ | ∃ x : Fin d → ℝ, (openSection (interior K) Λ x).ncard = k} :=
    ⟨B, by rintro _ ⟨x, rfl⟩; exact (hB x).2⟩
  have hle_M : ∀ x : Fin d → ℝ, (openSection (interior K) Λ x).ncard ≤ M :=
    fun x => le_csSup hBdd ⟨x, rfl⟩
  have hM_pos : 0 < M := by
    obtain ⟨x₀, hx₀⟩ := hK.2.2
    have hx₀_mem : x₀ ∈ openSection (interior K) Λ x₀ := ⟨hx₀, by rw [sub_self]; exact Λ.zero_mem⟩
    have h1 : 1 ≤ (openSection (interior K) Λ x₀).ncard := by
      have hsub : (({x₀} : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ⊆ openSection (interior K) Λ x₀ := by
        intro z hz
        rw [Finset.coe_singleton, Set.mem_singleton_iff] at hz
        rwa [hz]
      calc 1 = ({x₀} : Finset (Fin d → ℝ)).card := rfl
        _ = (({x₀} : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)).ncard := (Set.ncard_coe_finset _).symm
        _ ≤ (openSection (interior K) Λ x₀).ncard := Set.ncard_le_ncard hsub (hB x₀).1
    exact lt_of_lt_of_le Nat.zero_lt_one (h1.trans (hle_M x₀))
  obtain ⟨v, hv_ind, hΛ_eq⟩ := hΛ
  have hΛ_iff : ∀ a : Fin d → ℝ, a ∈ Λ ↔ ∃ c : Fin r → ℤ, ∑ i : Fin r, (c i : ℝ) • v i = a :=
    fun a => (Set.ext_iff.mp hΛ_eq a).trans mem_span_range_int_iff
  let rep : (Fin r → Bool) → (Fin d → ℝ) :=
    fun ε => ∑ i : Fin r, (if ε i then (1 : ℝ) else 0) • v i
  have hhalf_diff : ∀ (a : Fin d → ℝ) (c : Fin r → ℤ),
      (∑ i : Fin r, (c i : ℝ) • v i = a) →
      (2 : ℝ)⁻¹ • (a - rep (fun i => decide (c i % 2 = 1))) ∈ Λ := by
    intro a c hc
    rw [hΛ_iff]
    refine ⟨fun i => c i / 2, ?_⟩
    have hsub : a - rep (fun i => decide (c i % 2 = 1)) =
        (2 : ℝ) • ∑ i : Fin r, ((c i / 2 : ℤ) : ℝ) • v i := by
      rw [← hc, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hint : c i - (if decide (c i % 2 = 1) then (1 : ℤ) else 0) = 2 * (c i / 2) := by
        by_cases h1 : c i % 2 = 1 <;> simp [h1] <;> omega
      have hreal : (c i : ℝ) - (if decide (c i % 2 = 1) then (1 : ℝ) else 0) =
          (2 : ℝ) * ((c i / 2 : ℤ) : ℝ) := by
        have := congrArg (Int.cast (R := ℝ)) hint
        by_cases h1 : c i % 2 = 1 <;> simp [h1] at this ⊢ <;> linarith
      rw [← sub_smul, hreal, mul_smul]
    rw [hsub]
    ext j
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hsection_eq : ∀ (a : Fin d → ℝ) (c : Fin r → ℤ),
      (∑ i : Fin r, (c i : ℝ) • v i = a) →
      openSection (interior K) Λ ((2 : ℝ)⁻¹ • (t + y₀ + rep (fun i => decide (c i % 2 = 1)))) =
      openSection (interior K) Λ ((2 : ℝ)⁻¹ • (t + y₀ + a)) := by
    intro a c hc
    have hw : (2 : ℝ)⁻¹ • (a - rep (fun i => decide (c i % 2 = 1))) ∈ Λ := hhalf_diff a c hc
    ext x
    simp only [openSection, Set.mem_setOf_eq]
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
    · have heq : x - (2 : ℝ)⁻¹ • (t + y₀ + a) =
          (x - (2 : ℝ)⁻¹ • (t + y₀ + rep (fun i => decide (c i % 2 = 1)))) -
          (2 : ℝ)⁻¹ • (a - rep (fun i => decide (c i % 2 = 1))) := by
        ext j; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [heq]; exact Λ.sub_mem h hw
    · have heq : x - (2 : ℝ)⁻¹ • (t + y₀ + rep (fun i => decide (c i % 2 = 1))) =
          (x - (2 : ℝ)⁻¹ • (t + y₀ + a)) +
          (2 : ℝ)⁻¹ • (a - rep (fun i => decide (c i % 2 = 1))) := by
        ext j; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [heq]; exact Λ.add_mem h hw
  have hFY_prop : ∀ z ∈ F + Y, (2 : ℝ)⁻¹ • z ∈ interior K ∧ z - (t + y₀) ∈ Λ := by
    intro z hz
    obtain ⟨f, hf, y, hy, rfl⟩ := Finset.mem_add.mp hz
    have hf_sec : f ∈ openSection (interior K) Λ t := by
      have : f ∈ (F : Set (Fin d → ℝ)) := hf
      rwa [hF] at this
    have hyK : y ∈ K := hK.2.1.isClosed.frontier_subset (hY hy)
    refine ⟨midpoint_mem_interior hK.1 hf_sec.1 hyK, ?_⟩
    have heq : f + y - (t + y₀) = (f - t) + (y - y₀) := by abel
    rw [heq]
    exact Λ.add_mem hf_sec.2 (hcoset y hy)
  let parityOf : (Fin d → ℝ) → (Fin r → Bool) := fun z =>
    if hz : z - (t + y₀) ∈ Λ then
      fun i => decide ((Classical.choose ((hΛ_iff _).mp hz)) i % 2 = 1)
    else fun _ => false
  let part : (Fin r → Bool) → Finset (Fin d → ℝ) :=
    fun ε => (F + Y).filter (fun z => parityOf z = ε)
  have hpart_biUnion : (Finset.univ : Finset (Fin r → Bool)).biUnion part = F + Y := by
    ext z
    simp [part]
  have hpart_disj : ((Finset.univ : Finset (Fin r → Bool)) : Set (Fin r → Bool)).PairwiseDisjoint part := by
    intro ε₁ _ ε₂ _ hne
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => ?_
    rw [Finset.mem_filter] at hz₁ hz₂
    exact hne (hz₁.2.symm.trans hz₂.2)
  have hcard_sum : (F + Y).card = ∑ ε : Fin r → Bool, (part ε).card := by
    rw [← hpart_biUnion, Finset.card_biUnion hpart_disj]
  have hpart_le : ∀ ε : Fin r → Bool,
      (part ε).card ≤ (openSection (interior K) Λ ((2 : ℝ)⁻¹ • (t + y₀ + rep ε))).ncard := by
    intro ε
    have hinj_half : Function.Injective (fun z : Fin d → ℝ => (2 : ℝ)⁻¹ • z) := by
      intro a b hab
      have h2 := congrArg ((2 : ℝ) • ·) hab
      ext j
      have hj := congrFun h2 j
      simp only [Pi.smul_apply, smul_eq_mul] at hj
      linarith
    have hsub : (((part ε).image (fun z => (2 : ℝ)⁻¹ • z) : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ⊆
        openSection (interior K) Λ ((2 : ℝ)⁻¹ • (t + y₀ + rep ε)) := by
      intro w hw
      rw [Finset.mem_coe, Finset.mem_image] at hw
      obtain ⟨z, hz, rfl⟩ := hw
      rw [Finset.mem_filter] at hz
      have hprop := hFY_prop z hz.1
      have hpar : parityOf z = ε := hz.2
      simp only [parityOf, dif_pos hprop.2] at hpar
      refine ⟨hprop.1, ?_⟩
      have hwΛ : (2 : ℝ)⁻¹ • ((z - (t + y₀)) - rep ε) ∈ Λ := by
        rw [← hpar]
        exact hhalf_diff (z - (t + y₀)) _ (Classical.choose_spec ((hΛ_iff _).mp hprop.2))
      have heq : (2 : ℝ)⁻¹ • z - (2 : ℝ)⁻¹ • (t + y₀ + rep ε) =
          (2 : ℝ)⁻¹ • ((z - (t + y₀)) - rep ε) := by
        ext j; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rwa [heq]
    calc (part ε).card
        = ((part ε).image (fun z => (2 : ℝ)⁻¹ • z)).card :=
            (Finset.card_image_of_injective _ hinj_half).symm
      _ = (((part ε).image (fun z => (2 : ℝ)⁻¹ • z) : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)).ncard :=
            (Set.ncard_coe_finset _).symm
      _ ≤ (openSection (interior K) Λ ((2 : ℝ)⁻¹ • (t + y₀ + rep ε))).ncard :=
            Set.ncard_le_ncard hsub (hB _).1
  have hsum_M : ∑ _ε : Fin r → Bool, M = 2 ^ r * M := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      smul_eq_mul]
  have hle_main : (F + Y).card ≤ 2 ^ r * M := by
    rw [hcard_sum, ← hsum_M]
    exact Finset.sum_le_sum fun ε _ => (hpart_le ε).trans (hle_M _)
  have hlt_main : (∃ a ∈ Λ, (openSection (interior K) Λ ((2 : ℝ)⁻¹ • (t + y₀ + a))).ncard < M) →
      (F + Y).card < 2 ^ r * M := by
    rintro ⟨a, haΛ, ha_lt⟩
    obtain ⟨c, hc⟩ := (hΛ_iff a).mp haΛ
    let ε₀ : Fin r → Bool := fun i => decide (c i % 2 = 1)
    have hε₀_lt : (part ε₀).card < M := by
      have heq := hsection_eq a c hc
      exact lt_of_le_of_lt (hpart_le ε₀) (heq.symm ▸ ha_lt)
    rw [hcard_sum, ← hsum_M]
    exact Finset.sum_lt_sum (fun ε _ => (hpart_le ε).trans (hle_M _))
      ⟨ε₀, Finset.mem_univ ε₀, hε₀_lt⟩
  refine ⟨hle_main, hlt_main, fun _ hbound => ?_⟩
  refine ⟨?_, fun hlt_ex => ?_⟩
  · have hmul : M * minLights K (Y : Set (Fin d → ℝ)) ≤ M * 2 ^ r := by
      calc M * minLights K (Y : Set (Fin d → ℝ)) ≤ (F + Y).card := hbound
        _ ≤ 2 ^ r * M := hle_main
        _ = M * 2 ^ r := Nat.mul_comm _ _
    exact Nat.le_of_mul_le_mul_left hmul hM_pos
  · have hmul : M * minLights K (Y : Set (Fin d → ℝ)) < M * 2 ^ r := by
      calc M * minLights K (Y : Set (Fin d → ℝ)) ≤ (F + Y).card := hbound
        _ < 2 ^ r * M := hlt_main hlt_ex
        _ = M * 2 ^ r := Nat.mul_comm _ _
    exact Nat.lt_of_mul_lt_mul_left hmul

/-! ### Helper lemmas for tiling homomorphisms and affine dimension -/

private lemma tilesAddGroup_of_hom_inj {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Fintype H] {S : Finset G} {Γ : AddSubgroup G}
    (hSΓ : ∀ s ∈ S, s ∈ Γ)
    (hcard : S.card = Fintype.card H)
    (φ : Γ →+ H)
    (hinj : ∀ s₁ ∈ S, ∀ s₂ ∈ S, ∀ (hs₁ : s₁ ∈ Γ) (hs₂ : s₂ ∈ Γ),
      φ ⟨s₁, hs₁⟩ = φ ⟨s₂, hs₂⟩ → s₁ = s₂) :
    TilesAddGroup S Γ := by
  refine ⟨hSΓ, {b : G | ∃ hb : b ∈ Γ, φ ⟨b, hb⟩ = 0}, fun _ ⟨hb, _⟩ => hb, ?_⟩
  let f : G → H := fun s => if hs : s ∈ Γ then φ ⟨s, hs⟩ else 0
  have hf_injOn : Set.InjOn f (S : Set G) := by
    intro s₁ hs₁ s₂ hs₂ hfeq
    have hs₁' : s₁ ∈ S := hs₁
    have hs₂' : s₂ ∈ S := hs₂
    have hg₁ := hSΓ s₁ hs₁'
    have hg₂ := hSΓ s₂ hs₂'
    simp only [f, dif_pos hg₁, dif_pos hg₂] at hfeq
    exact hinj s₁ hs₁' s₂ hs₂' hg₁ hg₂ hfeq
  have hf_surj : S.image f = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_image_of_injOn hf_injOn, hcard]
  intro γ hγ
  have hmem : φ ⟨γ, hγ⟩ ∈ S.image f := by
    rw [hf_surj]; exact Finset.mem_univ _
  obtain ⟨s, hsS, hfs⟩ := Finset.mem_image.mp hmem
  have hsΓ : s ∈ Γ := hSΓ s hsS
  simp only [f, dif_pos hsΓ] at hfs
  refine ⟨(s, γ - s), ⟨hsS, ⟨Γ.sub_mem hγ hsΓ, ?_⟩, by
    dsimp only
    rw [sub_eq_add_neg, add_comm γ (-s), ← add_assoc, add_neg_cancel, zero_add]⟩, ?_⟩
  · have hsub : (⟨γ - s, Γ.sub_mem hγ hsΓ⟩ : Γ) = ⟨γ, hγ⟩ - ⟨s, hsΓ⟩ := rfl
    rw [hsub, map_sub, hfs, sub_self]
  · rintro ⟨s', b'⟩ ⟨hs'S, ⟨hb'Γ, hφb'⟩, hsum⟩
    have hs'Γ : s' ∈ Γ := hSΓ s' hs'S
    have hadd : (⟨s', hs'Γ⟩ : Γ) + ⟨b', hb'Γ⟩ = ⟨γ, hγ⟩ := Subtype.ext hsum
    have hφs' : φ ⟨s', hs'Γ⟩ = φ ⟨s, hsΓ⟩ := by
      have := congrArg φ hadd
      rw [map_add, hφb', add_zero] at this
      rw [this, hfs]
    have hs_eq : s' = s := hinj s' hs'S s hsS hs'Γ hsΓ hφs'
    subst hs_eq
    exact Prod.ext rfl (by rw [← hsum]; abel)

private lemma natCast_inj_zmod_of_lt {n a b : ℕ} (ha : a < n) (hb : b < n)
    (h : (a : ZMod n) = (b : ZMod n)) : a = b := by
  haveI : NeZero n := ⟨by omega⟩
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
  exact hv

private lemma vectorSpan_eq_span_erase_image {d : ℕ} {F : Finset (Fin d → ℝ)}
    {f₀ : Fin d → ℝ} (hf₀ : f₀ ∈ F) :
    vectorSpan ℝ (F : Set (Fin d → ℝ)) =
      Submodule.span ℝ (((F.erase f₀).image (· - f₀) : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
  set S' := (F.erase f₀).image (· - f₀)
  rw [vectorSpan_def]
  refine le_antisymm ?_ ?_
  · refine Submodule.span_le.mpr ?_
    rintro x hx
    rw [Set.mem_vsub] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    rw [vsub_eq_sub]
    have hmem : ∀ c ∈ F, c - f₀ ∈ Submodule.span ℝ (S' : Set (Fin d → ℝ)) := by
      intro c hc
      by_cases hcf : c = f₀
      · subst hcf; rw [sub_self]; exact Submodule.zero_mem _
      · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨c, Finset.mem_erase.mpr ⟨hcf, hc⟩, rfl⟩))
    have heq : a - b = (a - f₀) - (b - f₀) := by abel
    rw [heq]
    exact Submodule.sub_mem _ (hmem a ha) (hmem b hb)
  · refine Submodule.span_le.mpr ?_
    intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    have haF : a ∈ (F : Set (Fin d → ℝ)) := Finset.mem_of_mem_erase ha
    exact Submodule.subset_span (Set.vsub_mem_vsub haF hf₀)

private def finsetLinComb {d : ℕ} (T : Finset (Fin d → ℝ)) : (T → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun := fun c => ∑ i : T, c i • (i : Fin d → ℝ)
  map_add' := fun c₁ c₂ => by
    change ∑ i : T, (c₁ i + c₂ i) • (i : Fin d → ℝ) =
      (∑ i : T, c₁ i • (i : Fin d → ℝ)) + ∑ i : T, c₂ i • (i : Fin d → ℝ)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => add_smul (c₁ i) (c₂ i) (i : Fin d → ℝ)
  map_smul' := fun a c => by
    change ∑ i : T, (a * c i) • (i : Fin d → ℝ) = a • ∑ i : T, c i • (i : Fin d → ℝ)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => mul_smul a (c i) (i : Fin d → ℝ)

private lemma linearMap_finset_span_range {d : ℕ} (T : Finset (Fin d → ℝ)) :
    LinearMap.range (finsetLinComb T) = Submodule.span ℝ (T : Set (Fin d → ℝ)) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨c, rfl⟩
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (c i) (Submodule.subset_span i.2)
  · refine Submodule.span_le.mpr ?_
    intro x hx
    refine ⟨fun j => if j = (⟨x, hx⟩ : T) then 1 else 0, ?_⟩
    change ∑ j : T, (if j = (⟨x, hx⟩ : T) then (1 : ℝ) else 0) • (j : Fin d → ℝ) = x
    rw [Finset.sum_eq_single (⟨x, hx⟩ : T)]
    · simp
    · intro j _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma finrank_span_finset_le_card {d : ℕ} (T : Finset (Fin d → ℝ)) :
    Module.finrank ℝ (Submodule.span ℝ (T : Set (Fin d → ℝ))) ≤ T.card := by
  have hr : LinearMap.range (finsetLinComb T) = Submodule.span ℝ (T : Set (Fin d → ℝ)) :=
    linearMap_finset_span_range T
  have hsum := LinearMap.finrank_range_add_finrank_ker (finsetLinComb T)
  rw [hr, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hsum
  omega

private lemma linearIndependent_of_finrank_span_eq_card {d : ℕ} {T : Finset (Fin d → ℝ)}
    (h : Module.finrank ℝ (Submodule.span ℝ (T : Set (Fin d → ℝ))) = T.card) :
    LinearIndependent ℝ (Subtype.val : T → (Fin d → ℝ)) := by
  have hr : LinearMap.range (finsetLinComb T) = Submodule.span ℝ (T : Set (Fin d → ℝ)) :=
    linearMap_finset_span_range T
  have hsum := LinearMap.finrank_range_add_finrank_ker (finsetLinComb T)
  rw [hr, h, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hsum
  have hker0 : Module.finrank ℝ (LinearMap.ker (finsetLinComb T)) = 0 := by omega
  have hker_bot : LinearMap.ker (finsetLinComb T) = ⊥ := Submodule.finrank_eq_zero.mp hker0
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hmem : c ∈ LinearMap.ker (finsetLinComb T) := hc
  rw [hker_bot, Submodule.mem_bot] at hmem
  exact congrFun hmem i

/-- **Lemma 5.1(c) (affinely independent):** Every nonempty affinely independent finite set `F`
in `ℝ^d` tiles `⟨F - F⟩` after translating any `f₀ ∈ F` to `0`. -/
theorem lemma_5_1_c_affInd {d : ℕ} {F : Finset (Fin d → ℝ)}
    {f₀ : Fin d → ℝ} (hf₀ : f₀ ∈ F)
    (hind : affineDim (F : Set (Fin d → ℝ)) + 1 = F.card) :
    TilesAddGroup (F.image (· - f₀)) (diffGroup (F : Set (Fin d → ℝ))) := by
  set Γ := diffGroup (F : Set (Fin d → ℝ))
  set S := F.image (· - f₀)
  set S' := (F.erase f₀).image (· - f₀)
  have hS'_card : S'.card = F.card - 1 := by
    rw [Finset.card_image_of_injective _ (fun a b h => by simpa using congrArg (· + f₀) h),
      Finset.card_erase_of_mem hf₀]
  have hfinrank : Module.finrank ℝ (Submodule.span ℝ (S' : Set (Fin d → ℝ))) = S'.card := by
    rw [← vectorSpan_eq_span_erase_image hf₀]
    change affineDim (F : Set (Fin d → ℝ)) = S'.card
    omega
  have hv_ind : LinearIndependent ℝ (Subtype.val : S' → (Fin d → ℝ)) :=
    linearIndependent_of_finrank_span_eq_card hfinrank
  have hex : ∀ γ : Γ, ∃ c : S' → ℤ, ∑ i : S', (c i : ℝ) • (i : Fin d → ℝ) = γ.1 := by
    intro γ
    let H : AddSubgroup (Fin d → ℝ) :=
      { carrier := {x | ∃ c : S' → ℤ, ∑ i : S', (c i : ℝ) • (i : Fin d → ℝ) = x}
        zero_mem' := ⟨0, by simp⟩
        add_mem' := by
          rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
          exact ⟨c₁ + c₂, by simp [add_smul, Finset.sum_add_distrib]⟩
        neg_mem' := by
          rintro _ ⟨c, rfl⟩
          exact ⟨-c, by simp [Finset.sum_neg_distrib]⟩ }
    have hle : Γ ≤ H := by
      refine addSubgroup_closure_le ?_
      rintro _ ⟨a, ha, b, hb, rfl⟩
      have hmem : ∀ x ∈ F, x - f₀ ∈ H := by
        intro x hx
        by_cases hxf : x = f₀
        · subst hxf; rw [sub_self]; exact H.zero_mem
        · have hxS' : x - f₀ ∈ S' := Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxf, hx⟩, rfl⟩
          refine ⟨fun j => if j = ⟨x - f₀, hxS'⟩ then 1 else 0, ?_⟩
          rw [Finset.sum_eq_single ⟨x - f₀, hxS'⟩]
          · simp
          · intro j _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
      have heq : a - b = (a - f₀) - (b - f₀) := by abel
      rw [heq]
      exact H.sub_mem (hmem a ha) (hmem b hb)
    exact hle γ.2
  have huniq_c : ∀ c₁ c₂ : S' → ℤ,
      (∑ i : S', (c₁ i : ℝ) • (i : Fin d → ℝ)) = (∑ i : S', (c₂ i : ℝ) • (i : Fin d → ℝ)) →
      c₁ = c₂ := by
    intro c₁ c₂ h
    have h0 : ∑ i : S', ((c₁ i - c₂ i : ℤ) : ℝ) • (i : Fin d → ℝ) = 0 := by
      have hsub : (∑ i : S', (c₁ i : ℝ) • (i : Fin d → ℝ)) -
          (∑ i : S', (c₂ i : ℝ) • (i : Fin d → ℝ)) = 0 := sub_eq_zero.mpr h
      rw [← Finset.sum_sub_distrib] at hsub
      convert hsub using 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Int.cast_sub, sub_smul]
    have hzero := Fintype.linearIndependent_iff.mp hv_ind (fun i => ((c₁ i - c₂ i : ℤ) : ℝ)) h0
    funext i
    exact sub_eq_zero.mp (Int.cast_eq_zero.mp (hzero i))
  let coord : Γ → (S' → ℤ) := fun γ => Classical.choose (hex γ)
  have hcoord : ∀ γ : Γ, ∑ i : S', (coord γ i : ℝ) • (i : Fin d → ℝ) = γ.1 :=
    fun γ => Classical.choose_spec (hex γ)
  have hcoord_zero : coord 0 = 0 := huniq_c _ _ (by rw [hcoord]; simp)
  have hcoord_add : ∀ γ₁ γ₂ : Γ, coord (γ₁ + γ₂) = coord γ₁ + coord γ₂ := by
    intro γ₁ γ₂
    refine huniq_c _ _ ?_
    rw [hcoord, AddSubgroup.coe_add, ← hcoord γ₁, ← hcoord γ₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [add_smul]
  have hcoord_basis : ∀ (i : S') (hi : i.1 ∈ Γ),
      coord ⟨i.1, hi⟩ = fun j => if j = i then 1 else 0 := by
    intro i hi
    refine huniq_c _ _ ?_
    rw [hcoord, Finset.sum_eq_single i]
    · simp
    · intro j _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ i) h
  let e : S' ≃ Fin (Fintype.card S') := Fintype.equivFin S'
  haveI : NeZero F.card := ⟨Finset.card_ne_zero.mpr ⟨f₀, hf₀⟩⟩
  let φ : Γ →+ ZMod F.card :=
    { toFun := fun γ => ∑ i : S', (coord γ i : ZMod F.card) * (((e i).val + 1 : ℕ) : ZMod F.card)
      map_zero' := by simp [hcoord_zero]
      map_add' := fun γ₁ γ₂ => by simp [hcoord_add, add_mul, Finset.sum_add_distrib] }
  have hSΓ : ∀ s ∈ S, s ∈ Γ := by
    intro s hs
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hs
    exact sub_mem_diffGroup hf hf₀
  have hScard : S.card = Fintype.card (ZMod F.card) := by
    rw [ZMod.card, Finset.card_image_of_injective _ (fun a b h => by simpa using congrArg (· + f₀) h)]
  have hφ_val : ∀ (f : Fin d → ℝ) (hf : f ∈ F) (hs : f - f₀ ∈ Γ),
      ∃ k : ℕ, k < F.card ∧ φ ⟨f - f₀, hs⟩ = (k : ZMod F.card) ∧
        (k = 0 ↔ f = f₀) ∧
        ∀ (i : S'), f - f₀ = i.1 → k = (e i).val + 1 := by
    intro f hf hs
    by_cases hff : f = f₀
    · refine ⟨0, Finset.card_pos.mpr ⟨f₀, hf₀⟩, ?_, ⟨fun _ => hff, fun _ => rfl⟩, ?_⟩
      · have h0 : (⟨f - f₀, hs⟩ : Γ) = 0 := Subtype.ext (show f - f₀ = 0 by rw [hff, sub_self])
        rw [h0, map_zero, Nat.cast_zero]
      · intro i hi
        exfalso
        obtain ⟨a, ha, hai⟩ := Finset.mem_image.mp i.2
        have h0 : a - f₀ = 0 := by rw [hai, ← hi, hff, sub_self]
        exact (Finset.mem_erase.mp ha).1 (sub_eq_zero.mp h0)
    · have hsS' : f - f₀ ∈ S' := Finset.mem_image.mpr ⟨f, Finset.mem_erase.mpr ⟨hff, hf⟩, rfl⟩
      let i₀ : S' := ⟨f - f₀, hsS'⟩
      have hlt : (e i₀).val + 1 < F.card := by
        have h1 : (e i₀).val < Fintype.card S' := (e i₀).isLt
        have h2 : Fintype.card S' = S'.card := Fintype.card_coe S'
        have hpos : 1 ≤ F.card := Finset.card_pos.mpr ⟨f₀, hf₀⟩
        omega
      refine ⟨(e i₀).val + 1, hlt, ?_, ⟨fun h => absurd h (Nat.succ_ne_zero _), fun h => absurd h hff⟩, ?_⟩
      · simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        have hcb := hcoord_basis i₀ hs
        rw [hcb, Finset.sum_eq_single i₀]
        · simp
        · intro j _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      · intro i hi
        have hieq : i = i₀ := Subtype.ext hi.symm
        rw [hieq]
  refine tilesAddGroup_of_hom_inj hSΓ hScard φ ?_
  intro s₁ hs₁ s₂ hs₂ hg₁ hg₂ hφeq
  obtain ⟨f₁, hf₁, rfl⟩ := Finset.mem_image.mp hs₁
  obtain ⟨f₂, hf₂, rfl⟩ := Finset.mem_image.mp hs₂
  obtain ⟨k₁, hk₁_lt, hk₁_eq, hk₁_zero, hk₁_idx⟩ := hφ_val f₁ hf₁ hg₁
  obtain ⟨k₂, hk₂_lt, hk₂_eq, hk₂_zero, hk₂_idx⟩ := hφ_val f₂ hf₂ hg₂
  have hk_eq : k₁ = k₂ := natCast_inj_zmod_of_lt hk₁_lt hk₂_lt (hk₁_eq.symm.trans (hφeq.trans hk₂_eq))
  by_cases hf10 : f₁ = f₀
  · have h1 : k₁ = 0 := hk₁_zero.mpr hf10
    have h2 : f₂ = f₀ := hk₂_zero.mp (hk_eq ▸ h1)
    rw [hf10, h2]
  · have hf20 : f₂ ≠ f₀ := fun h => hf10 (hk₁_zero.mp (hk_eq.trans (hk₂_zero.mpr h)))
    have h1S' : f₁ - f₀ ∈ S' := Finset.mem_image.mpr ⟨f₁, Finset.mem_erase.mpr ⟨hf10, hf₁⟩, rfl⟩
    have h2S' : f₂ - f₀ ∈ S' := Finset.mem_image.mpr ⟨f₂, Finset.mem_erase.mpr ⟨hf20, hf₂⟩, rfl⟩
    have hi1 := hk₁_idx ⟨f₁ - f₀, h1S'⟩ rfl
    have hi2 := hk₂_idx ⟨f₂ - f₀, h2S'⟩ rfl
    have he_eq : e ⟨f₁ - f₀, h1S'⟩ = e ⟨f₂ - f₀, h2S'⟩ := Fin.ext (by omega)
    exact congrArg Subtype.val (e.injective he_eq)

/-! ### Helper lemmas for discrete rank-1 and rank-2 subgroups and Lemma 5.1(c) -/

private lemma line_interval_mem_openSection {d : ℕ} {K : Set (Fin d → ℝ)}
    (hconv : Convex ℝ K) {Λ : AddSubgroup (Fin d → ℝ)} {t p₀ v : Fin d → ℝ}
    (hvΛ : v ∈ Λ) {k₁ k₂ k : ℤ}
    (hk₁ : p₀ + (k₁ : ℝ) • v ∈ openSection (interior K) Λ t)
    (hk₂ : p₀ + (k₂ : ℝ) • v ∈ openSection (interior K) Λ t)
    (h1 : k₁ ≤ k) (h2 : k ≤ k₂) :
    p₀ + (k : ℝ) • v ∈ openSection (interior K) Λ t := by
  by_cases hkeq1 : k = k₁
  · subst hkeq1; exact hk₁
  · by_cases hkeq2 : k = k₂
    · subst hkeq2; exact hk₂
    · have hk1_lt : k₁ < k := lt_of_le_of_ne h1 (Ne.symm hkeq1)
      have hk2_lt : k < k₂ := lt_of_le_of_ne h2 hkeq2
      have hD_pos : (0 : ℝ) < ((k₂ - k₁ : ℤ) : ℝ) := by
        exact_mod_cast (by omega : (0 : ℤ) < k₂ - k₁)
      have hD_ne : ((k₂ - k₁ : ℤ) : ℝ) ≠ 0 := ne_of_gt hD_pos
      let α : ℝ := ((k₂ - k : ℤ) : ℝ) / ((k₂ - k₁ : ℤ) : ℝ)
      let β : ℝ := ((k - k₁ : ℤ) : ℝ) / ((k₂ - k₁ : ℤ) : ℝ)
      have hα : 0 ≤ α :=
        div_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ k₂ - k)) (le_of_lt hD_pos)
      have hβ : 0 ≤ β :=
        div_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ k - k₁)) (le_of_lt hD_pos)
      have hαβ : α + β = 1 := by
        simp only [α, β, ← add_div]
        have hnum : ((k₂ - k : ℤ) : ℝ) + ((k - k₁ : ℤ) : ℝ) = ((k₂ - k₁ : ℤ) : ℝ) := by
          push_cast; ring
        rw [hnum, div_self hD_ne]
      have hcomb : α • (p₀ + (k₁ : ℝ) • v) + β • (p₀ + (k₂ : ℝ) • v) = p₀ + (k : ℝ) • v := by
        ext j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        refine mul_right_cancel₀ hD_ne ?_
        calc (α * (p₀ j + (k₁ : ℝ) * v j) + β * (p₀ j + (k₂ : ℝ) * v j)) * ((k₂ - k₁ : ℤ) : ℝ)
            = (α * ((k₂ - k₁ : ℤ) : ℝ)) * (p₀ j + (k₁ : ℝ) * v j) +
              (β * ((k₂ - k₁ : ℤ) : ℝ)) * (p₀ j + (k₂ : ℝ) * v j) := by ring
          _ = ((k₂ - k : ℤ) : ℝ) * (p₀ j + (k₁ : ℝ) * v j) +
              ((k - k₁ : ℤ) : ℝ) * (p₀ j + (k₂ : ℝ) * v j) := by
                simp only [α, β, div_mul_cancel₀ _ hD_ne]
          _ = (p₀ j + (k : ℝ) * v j) * ((k₂ - k₁ : ℤ) : ℝ) := by push_cast; ring
      refine ⟨?_, ?_⟩
      · rw [← hcomb]
        exact interior_convex hconv hk₁.1 hk₂.1 hα hβ hαβ
      · have heq : p₀ + (k : ℝ) • v - t = (p₀ + (k₁ : ℝ) • v - t) + ((k - k₁ : ℤ) : ℝ) • v := by
          ext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
        rw [heq]
        exact Λ.add_mem hk₁.2 (intCast_smul_mem_addSubgroup hvΛ (k - k₁))

private lemma exists_cyclic_gen_of_rankR_line {d r : ℕ} {Λ A : AddSubgroup (Fin d → ℝ)}
    (hΛ : IsRankRLattice r Λ) (hAΛ : A ≤ Λ) {u : Fin d → ℝ}
    (huA : u ∈ A) (hu_ne : u ≠ 0)
    (hAline : ∀ a ∈ A, a ∈ Submodule.span ℝ ({u} : Set (Fin d → ℝ))) :
    ∃ v ∈ A, v ≠ 0 ∧ (∃ c : ℝ, 0 < c ∧ v = c • u) ∧ ∀ a ∈ A, ∃ k : ℤ, a = (k : ℝ) • v := by
  let T : Set ℝ := {x : ℝ | x • u ∈ A ∧ 0 < x ∧ x ≤ 1}
  have h1T : (1 : ℝ) ∈ T := ⟨by simpa using huA, zero_lt_one, le_rfl⟩
  obtain ⟨Bset, hBset⟩ := finite_lattice_ball hΛ (norm_nonneg u)
  have hT_fin : T.Finite := by
    have hinj : Set.InjOn (fun x : ℝ => x • u) T := fun x _ y _ h => smul_left_injective ℝ hu_ne h
    have himg : (fun x : ℝ => x • u) '' T ⊆ (Bset : Set (Fin d → ℝ)) := by
      rintro _ ⟨x, ⟨hxA, hx0, hx1⟩, rfl⟩
      apply hBset
      refine ⟨hAΛ hxA, ?_⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hx0]
      exact mul_le_of_le_one_left (norm_nonneg u) hx1
    exact ((Finset.finite_toSet Bset).subset himg).of_finite_image hinj
  have hT_ne : hT_fin.toFinset.Nonempty := ⟨1, hT_fin.mem_toFinset.mpr h1T⟩
  let x₀ : ℝ := hT_fin.toFinset.min' hT_ne
  have hx₀T : x₀ ∈ T := hT_fin.mem_toFinset.mp (Finset.min'_mem _ hT_ne)
  obtain ⟨hx₀A, hx₀_pos, hx₀_le1⟩ := hx₀T
  refine ⟨x₀ • u, hx₀A, smul_ne_zero (ne_of_gt hx₀_pos) hu_ne, ⟨x₀, hx₀_pos, rfl⟩, fun a ha => ?_⟩
  obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.mp (hAline a ha)
  let q : ℤ := ⌊y / x₀⌋
  let rem : ℝ := y - (q : ℝ) * x₀
  have hrem_nonneg : 0 ≤ rem := by
    have h1 : (q : ℝ) ≤ y / x₀ := Int.floor_le (y / x₀)
    have h2 : (q : ℝ) * x₀ ≤ y := (le_div_iff₀ hx₀_pos).mp h1
    linarith
  have hrem_lt : rem < x₀ := by
    have h1 : y / x₀ < (q : ℝ) + 1 := Int.lt_floor_add_one (y / x₀)
    have h2 : y < ((q : ℝ) + 1) * x₀ := (div_lt_iff₀ hx₀_pos).mp h1
    linarith
  have hremA : rem • u ∈ A := by
    have heq : rem • u = a - (q : ℝ) • (x₀ • u) := by
      rw [← hy, smul_smul, ← sub_smul]
    rw [heq]
    exact A.sub_mem ha (intCast_smul_mem_addSubgroup hx₀A q)
  have hrem0 : rem = 0 := by
    by_contra hne
    have hpos : 0 < rem := lt_of_le_of_ne hrem_nonneg (Ne.symm hne)
    have hmemT : rem ∈ T := ⟨hremA, hpos, le_of_lt (lt_of_lt_of_le hrem_lt hx₀_le1)⟩
    have hmin : x₀ ≤ rem := Finset.min'_le _ _ (hT_fin.mem_toFinset.mpr hmemT)
    linarith
  refine ⟨q, ?_⟩
  have hy_eq : y = (q : ℝ) * x₀ := by linarith
  rw [← hy, hy_eq, mul_smul]

private lemma exists_rank2_basis {d r : ℕ} {Λ Γ : AddSubgroup (Fin d → ℝ)}
    (hΛ : IsRankRLattice r Λ) (hΓΛ : Γ ≤ Λ) {w₁ w₂ : Fin d → ℝ}
    (hw₁Γ : w₁ ∈ Γ) (hw₂Γ : w₂ ∈ Γ)
    (hlind : ∀ a b : ℝ, a • w₁ + b • w₂ = 0 → a = 0 ∧ b = 0)
    (hΓspan : ∀ γ ∈ Γ, γ ∈ Submodule.span ℝ ({w₁, w₂} : Set (Fin d → ℝ))) :
    ∃ u₁ u₂ : Fin d → ℝ, u₁ ∈ Γ ∧ u₂ ∈ Γ ∧
      (∀ a b : ℝ, a • u₁ + b • u₂ = 0 → a = 0 ∧ b = 0) ∧
      ∀ γ ∈ Γ, ∃ a b : ℤ, γ = (a : ℝ) • u₁ + (b : ℝ) • u₂ := by
  have hw₁_ne : w₁ ≠ 0 := fun h => by
    have := hlind 1 0 (by simp [h])
    norm_num at this
  let Γ₁ : AddSubgroup (Fin d → ℝ) :=
    { carrier := {a | a ∈ Γ ∧ a ∈ Submodule.span ℝ ({w₁} : Set (Fin d → ℝ))}
      zero_mem' := ⟨Γ.zero_mem, Submodule.zero_mem _⟩
      add_mem' := fun ha hb => ⟨Γ.add_mem ha.1 hb.1, Submodule.add_mem _ ha.2 hb.2⟩
      neg_mem' := fun ha => ⟨Γ.neg_mem ha.1, Submodule.neg_mem _ ha.2⟩ }
  have hΓ₁Λ : Γ₁ ≤ Λ := fun a ha => hΓΛ ha.1
  have hw₁Γ₁ : w₁ ∈ Γ₁ := ⟨hw₁Γ, Submodule.subset_span rfl⟩
  obtain ⟨u₁, hu₁Γ₁, hu₁_ne, ⟨c₀, hc₀_pos, hu₁_eq⟩, hu₁_gen⟩ :=
    exists_cyclic_gen_of_rankR_line hΛ hΓ₁Λ hw₁Γ₁ hw₁_ne (fun _ ha => ha.2)
  have hu₁Γ : u₁ ∈ Γ := hu₁Γ₁.1
  have hlind_u : ∀ a b : ℝ, a • u₁ + b • w₂ = 0 → a = 0 ∧ b = 0 := by
    intro a b h
    have h' : (a * c₀) • w₁ + b • w₂ = 0 := by rwa [hu₁_eq, smul_smul] at h
    obtain ⟨h1, h2⟩ := hlind (a * c₀) b h'
    exact ⟨(mul_eq_zero.mp h1).resolve_right (ne_of_gt hc₀_pos), h2⟩
  let V := Submodule.span ℝ ({u₁, w₂} : Set (Fin d → ℝ))
  have hspan_eq : Submodule.span ℝ ({w₁, w₂} : Set (Fin d → ℝ)) ≤ V := by
    refine Submodule.span_le.mpr ?_
    rintro x (hx | hx)
    · rw [hx]
      have hw₁_eq : w₁ = c₀⁻¹ • u₁ := by
        rw [hu₁_eq, smul_smul, inv_mul_cancel₀ (ne_of_gt hc₀_pos), one_smul]
      rw [hw₁_eq]
      exact Submodule.smul_mem _ c₀⁻¹ (Submodule.subset_span (Or.inl rfl))
    · rw [hx]
      exact Submodule.subset_span (Or.inr rfl)
  have hΓV : ∀ γ ∈ Γ, γ ∈ V := fun γ hγ => hspan_eq (hΓspan γ hγ)
  have hex_pair : ∀ x ∈ V, ∃ p : ℝ × ℝ, p.1 • u₁ + p.2 • w₂ = x := by
    let M : Submodule ℝ (Fin d → ℝ) :=
      { carrier := {x | ∃ p : ℝ × ℝ, p.1 • u₁ + p.2 • w₂ = x}
        zero_mem' := ⟨(0, 0), by simp⟩
        add_mem' := by
          rintro _ _ ⟨⟨a₁, b₁⟩, rfl⟩ ⟨⟨a₂, b₂⟩, rfl⟩
          exact ⟨(a₁ + a₂, b₁ + b₂), by ext j; simp; ring⟩
        smul_mem' := by
          rintro s _ ⟨⟨a, b⟩, rfl⟩
          exact ⟨(s * a, s * b), by ext j; simp; ring⟩ }
    have hle : V ≤ M := by
      refine Submodule.span_le.mpr ?_
      rintro x (rfl | rfl)
      · exact ⟨(1, 0), by simp⟩
      · exact ⟨(0, 1), by simp⟩
    exact fun x hx => hle hx
  let α : (Fin d → ℝ) → ℝ := fun x => if hx : x ∈ V then (Classical.choose (hex_pair x hx)).1 else 0
  let β : (Fin d → ℝ) → ℝ := fun x => if hx : x ∈ V then (Classical.choose (hex_pair x hx)).2 else 0
  have hpair_eq : ∀ x ∈ V, α x • u₁ + β x • w₂ = x := by
    intro x hx
    simp only [α, β, dif_pos hx]
    exact Classical.choose_spec (hex_pair x hx)
  have hpair_uniq : ∀ (x : Fin d → ℝ) (a b : ℝ), a • u₁ + b • w₂ = x → a = α x ∧ b = β x := by
    intro x a b hab
    have hxV : x ∈ V := by
      rw [← hab]
      exact Submodule.add_mem _ (Submodule.smul_mem _ a (Submodule.subset_span (Or.inl rfl)))
        (Submodule.smul_mem _ b (Submodule.subset_span (Or.inr rfl)))
    have h0 : (a - α x) • u₁ + (b - β x) • w₂ = 0 := by
      have hdiff : (a • u₁ + b • w₂) - (α x • u₁ + β x • w₂) = 0 := by
        rw [hab, hpair_eq x hxV, sub_self]
      convert hdiff using 1
      ext j; simp; ring
    obtain ⟨h1, h2⟩ := hlind_u (a - α x) (b - β x) h0
    exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩
  let T₂ : Set ℝ := {b : ℝ | ∃ a ∈ Γ, β a = b ∧ 0 < b ∧ b ≤ 1}
  have h1T₂ : (1 : ℝ) ∈ T₂ := by
    have hβw₂ : β w₂ = 1 := (hpair_uniq w₂ 0 1 (by simp)).2.symm
    exact ⟨w₂, hw₂Γ, hβw₂, zero_lt_one, le_rfl⟩
  obtain ⟨Bset, hBset⟩ := finite_lattice_ball hΛ (add_nonneg (norm_nonneg u₁) (norm_nonneg w₂))
  have hT₂_fin : T₂.Finite := by
    have hsub : T₂ ⊆ β '' (Bset : Set (Fin d → ℝ)) := by
      rintro b ⟨a, haΓ, hβa, hb0, hb1⟩
      have haV : a ∈ V := hΓV a haΓ
      let q : ℤ := ⌊α a⌋
      let a' : Fin d → ℝ := a - (q : ℝ) • u₁
      have ha'Γ : a' ∈ Γ := Γ.sub_mem haΓ (intCast_smul_mem_addSubgroup hu₁Γ q)
      have ha'_eq : (α a - (q : ℝ)) • u₁ + b • w₂ = a' := by
        have h1 := hpair_eq a haV
        rw [hβa] at h1
        ext j
        have h1j := congrFun h1 j
        simp only [a', Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1j ⊢
        rw [← h1j]
        ring
      have hβa' : β a' = b := (hpair_uniq a' (α a - (q : ℝ)) b ha'_eq).2.symm
      have hfrac0 : 0 ≤ α a - (q : ℝ) := sub_nonneg.mpr (Int.floor_le (α a))
      have hfrac1 : α a - (q : ℝ) ≤ 1 := by
        have := Int.lt_floor_add_one (α a); linarith
      have ha'_norm : ‖a'‖ ≤ ‖u₁‖ + ‖w₂‖ := by
        rw [← ha'_eq]
        calc ‖(α a - (q : ℝ)) • u₁ + b • w₂‖
            ≤ ‖(α a - (q : ℝ)) • u₁‖ + ‖b • w₂‖ := norm_add_le _ _
          _ = |α a - (q : ℝ)| * ‖u₁‖ + |b| * ‖w₂‖ := by simp [norm_smul]
          _ = (α a - (q : ℝ)) * ‖u₁‖ + b * ‖w₂‖ := by
                rw [abs_of_nonneg hfrac0, abs_of_pos hb0]
          _ ≤ 1 * ‖u₁‖ + 1 * ‖w₂‖ :=
                add_le_add (mul_le_mul_of_nonneg_right hfrac1 (norm_nonneg u₁))
                  (mul_le_mul_of_nonneg_right hb1 (norm_nonneg w₂))
          _ = ‖u₁‖ + ‖w₂‖ := by ring
      exact ⟨a', hBset ⟨hΓΛ ha'Γ, ha'_norm⟩, hβa'⟩
    exact ((Finset.finite_toSet Bset).image β).subset hsub
  have hT₂_ne : hT₂_fin.toFinset.Nonempty := ⟨1, hT₂_fin.mem_toFinset.mpr h1T₂⟩
  let b₀ : ℝ := hT₂_fin.toFinset.min' hT₂_ne
  have hb₀T₂ : b₀ ∈ T₂ := hT₂_fin.mem_toFinset.mp (Finset.min'_mem _ hT₂_ne)
  obtain ⟨u₂, hu₂Γ, hβu₂, hb₀_pos, hb₀_le1⟩ := hb₀T₂
  have hlind_u12 : ∀ a b : ℝ, a • u₁ + b • u₂ = 0 → a = 0 ∧ b = 0 := by
    intro a b h
    have hu₂_eq := hpair_eq u₂ (hΓV u₂ hu₂Γ)
    rw [hβu₂] at hu₂_eq
    have h' : (a + b * α u₂) • u₁ + (b * b₀) • w₂ = 0 := by
      have : a • u₁ + b • (α u₂ • u₁ + b₀ • w₂) = 0 := by rwa [hu₂_eq]
      convert this using 1
      ext j; simp; ring
    obtain ⟨h1, h2⟩ := hlind_u (a + b * α u₂) (b * b₀) h'
    have hb0 : b = 0 := (mul_eq_zero.mp h2).resolve_right (ne_of_gt hb₀_pos)
    subst hb0
    exact ⟨by simpa using h1, rfl⟩
  refine ⟨u₁, u₂, hu₁Γ, hu₂Γ, hlind_u12, fun a haΓ => ?_⟩
  let q₂ : ℤ := ⌊β a / b₀⌋
  let a₁ : Fin d → ℝ := a - (q₂ : ℝ) • u₂
  have ha₁Γ : a₁ ∈ Γ := Γ.sub_mem haΓ (intCast_smul_mem_addSubgroup hu₂Γ q₂)
  have ha₁_coords : (α a - (q₂ : ℝ) * α u₂) • u₁ + (β a - (q₂ : ℝ) * b₀) • w₂ = a₁ := by
    have h1 := hpair_eq a (hΓV a haΓ)
    have h2 := hpair_eq u₂ (hΓV u₂ hu₂Γ)
    rw [hβu₂] at h2
    ext j
    have h1j := congrFun h1 j
    have h2j := congrFun h2 j
    simp only [a₁, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1j h2j ⊢
    rw [← h1j, ← h2j]
    ring
  have hβa₁ : β a₁ = β a - (q₂ : ℝ) * b₀ := (hpair_uniq a₁ _ _ ha₁_coords).2.symm
  have hrem_nonneg : 0 ≤ β a₁ := by
    have h1 : (q₂ : ℝ) ≤ β a / b₀ := Int.floor_le (β a / b₀)
    have h2 : (q₂ : ℝ) * b₀ ≤ β a := (le_div_iff₀ hb₀_pos).mp h1
    linarith
  have hrem_lt : β a₁ < b₀ := by
    have h1 : β a / b₀ < (q₂ : ℝ) + 1 := Int.lt_floor_add_one (β a / b₀)
    have h2 : β a < ((q₂ : ℝ) + 1) * b₀ := (div_lt_iff₀ hb₀_pos).mp h1
    linarith
  have hβa₁_zero : β a₁ = 0 := by
    by_contra hne
    have hpos : 0 < β a₁ := lt_of_le_of_ne hrem_nonneg (Ne.symm hne)
    have hmemT₂ : β a₁ ∈ T₂ := ⟨a₁, ha₁Γ, rfl, hpos, le_of_lt (lt_of_lt_of_le hrem_lt hb₀_le1)⟩
    have hmin : b₀ ≤ β a₁ := Finset.min'_le _ _ (hT₂_fin.mem_toFinset.mpr hmemT₂)
    linarith
  have ha₁_line : a₁ ∈ Submodule.span ℝ ({w₁} : Set (Fin d → ℝ)) := by
    have h1 := hpair_eq a₁ (hΓV a₁ ha₁Γ)
    rw [hβa₁_zero, zero_smul, add_zero] at h1
    rw [← h1, hu₁_eq, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  obtain ⟨q₁, hq₁⟩ := hu₁_gen a₁ ⟨ha₁Γ, ha₁_line⟩
  refine ⟨q₁, q₂, ?_⟩
  have heq : a = a₁ + (q₂ : ℝ) • u₂ := by simp only [a₁]; abel
  rw [heq, hq₁]

private lemma zmod2_intCast_eq_zero_iff {a : ℤ} (ha : (a : ZMod 2) = 0) :
    ∃ k : ℤ, a = 2 * k := by
  have hmod : a = 2 * (a / 2) + a % 2 := by omega
  have hrem : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases hrem with h0 | h1
  · exact ⟨a / 2, by omega⟩
  · exfalso
    have h2z : (2 : ZMod 2) = 0 := by decide
    have h1eq : (a : ZMod 2) = 1 := by
      rw [hmod, h1]
      push_cast
      rw [h2z]
      simp
    rw [ha] at h1eq
    exact (by decide : (0 : ZMod 2) ≠ 1) h1eq

/-- **Lemma 5.1(c) (small open lattice section):** Every nonempty open lattice section
`F = (t + Λ) ∩ int(K)` with `|F| ≤ 4` tiles `⟨F - F⟩` after translating `f₀ ∈ F` to `0`. -/
theorem lemma_5_1_c_card_le_four {d r : ℕ} (hd : 1 ≤ d) (hr : r ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {Λ : AddSubgroup (Fin d → ℝ)} (hΛ : IsRankRLattice r Λ)
    {t : Fin d → ℝ} {F : Finset (Fin d → ℝ)}
    (hF : (F : Set (Fin d → ℝ)) = openSection (interior K) Λ t)
    {f₀ : Fin d → ℝ} (hf₀ : f₀ ∈ F) (hcard : F.card ≤ 4) :
    TilesAddGroup (F.image (· - f₀)) (diffGroup (F : Set (Fin d → ℝ))) := by
  let _ := hd; let _ := hr
  set Γ := diffGroup (F : Set (Fin d → ℝ))
  set S := F.image (· - f₀)
  have hF_iff : ∀ x : Fin d → ℝ, x ∈ F ↔ x ∈ openSection (interior K) Λ t := by
    intro x
    rw [← Finset.mem_coe, hF]
  have hΓΛ : Γ ≤ Λ := diffGroup_le_of_coset fun x hx => ((hF_iff x).mp hx).2
  have hSΓ : ∀ s ∈ S, s ∈ Γ := by
    intro s hs
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hs
    exact sub_mem_diffGroup hf hf₀
  have hScard_eq : S.card = F.card :=
    Finset.card_image_of_injective F fun a b h => by simpa using congrArg (· + f₀) h
  have hdim_le : affineDim (F : Set (Fin d → ℝ)) + 1 ≤ F.card := by
    have h1 : affineDim (F : Set (Fin d → ℝ)) ≤ ((F.erase f₀).image (· - f₀)).card := by
      change Module.finrank ℝ (vectorSpan ℝ (F : Set (Fin d → ℝ))) ≤ _
      rw [vectorSpan_eq_span_erase_image hf₀]
      exact finrank_span_finset_le_card _
    have h2 : ((F.erase f₀).image (· - f₀)).card = F.card - 1 := by
      rw [Finset.card_image_of_injective _ (fun a b h => by simpa using congrArg (· + f₀) h),
        Finset.card_erase_of_mem hf₀]
    have hpos : 1 ≤ F.card := Finset.card_pos.mpr ⟨f₀, hf₀⟩
    omega
  by_cases hind : affineDim (F : Set (Fin d → ℝ)) + 1 = F.card
  · exact lemma_5_1_c_affInd hf₀ hind
  · have hcard_ge2 : 2 ≤ F.card := by omega
    have hdim_pos : 1 ≤ affineDim (F : Set (Fin d → ℝ)) := by
      have herase_pos : 0 < (F.erase f₀).card := by
        rw [Finset.card_erase_of_mem hf₀]; omega
      obtain ⟨f₁, hf₁⟩ := Finset.card_pos.mp herase_pos
      have hf₁_ne : f₁ ≠ f₀ := (Finset.mem_erase.mp hf₁).1
      have hf₁F : f₁ ∈ F := Finset.mem_of_mem_erase hf₁
      have hv_mem : f₁ - f₀ ∈ vectorSpan ℝ (F : Set (Fin d → ℝ)) :=
        vsub_mem_vectorSpan ℝ hf₁F hf₀
      have hne_bot : vectorSpan ℝ (F : Set (Fin d → ℝ)) ≠ ⊥ := by
        intro hbot
        rw [hbot, Submodule.mem_bot] at hv_mem
        exact hf₁_ne (sub_eq_zero.mp hv_mem)
      by_contra h0
      have hdim0 : Module.finrank ℝ (vectorSpan ℝ (F : Set (Fin d → ℝ))) = 0 := by
        change affineDim (F : Set (Fin d → ℝ)) = 0; omega
      exact hne_bot (Submodule.finrank_eq_zero.mp hdim0)
    have hcases : affineDim (F : Set (Fin d → ℝ)) = 1 ∨
        (affineDim (F : Set (Fin d → ℝ)) = 2 ∧ F.card = 4) := by omega
    rcases hcases with hdim1 | ⟨hdim2, hcard4⟩
    · -- Case 1: `affineDim F = 1` (collinear open section)
      have herase_pos : 0 < (F.erase f₀).card := by
        rw [Finset.card_erase_of_mem hf₀]; omega
      obtain ⟨f₁, hf₁⟩ := Finset.card_pos.mp herase_pos
      have hf₁_ne : f₁ ≠ f₀ := (Finset.mem_erase.mp hf₁).1
      have hf₁F : f₁ ∈ F := Finset.mem_of_mem_erase hf₁
      let u : Fin d → ℝ := f₁ - f₀
      have hu_ne : u ≠ 0 := sub_ne_zero.mpr hf₁_ne
      let L : Submodule ℝ (Fin d → ℝ) := Submodule.span ℝ ({u} : Set (Fin d → ℝ))
      have hL_le : L ≤ vectorSpan ℝ (F : Set (Fin d → ℝ)) :=
        Submodule.span_le.mpr (by rintro x rfl; exact vsub_mem_vectorSpan ℝ hf₁F hf₀)
      have hL_finrank : Module.finrank ℝ L = 1 := by
        have hle1 : Module.finrank ℝ L ≤ 1 := by
          have : L = Submodule.span ℝ (({u} : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := by simp [L]
          rw [this]; exact finrank_span_finset_le_card {u}
        have hne_bot : L ≠ ⊥ := by
          intro hbot
          have huL : u ∈ L := Submodule.subset_span rfl
          rw [hbot, Submodule.mem_bot] at huL
          exact hu_ne huL
        have hpos : 0 < Module.finrank ℝ L := by
          by_contra h0
          exact hne_bot (Submodule.finrank_eq_zero.mp (by omega))
        omega
      have hL_eq : L = vectorSpan ℝ (F : Set (Fin d → ℝ)) :=
        Submodule.eq_of_le_of_finrank_eq hL_le (by rw [hL_finrank]; exact hdim1.symm)
      let A : AddSubgroup (Fin d → ℝ) :=
        { carrier := {a | a ∈ Λ ∧ a ∈ L}
          zero_mem' := ⟨Λ.zero_mem, Submodule.zero_mem L⟩
          add_mem' := fun ha hb => ⟨Λ.add_mem ha.1 hb.1, Submodule.add_mem L ha.2 hb.2⟩
          neg_mem' := fun ha => ⟨Λ.neg_mem ha.1, Submodule.neg_mem L ha.2⟩ }
      have hΓA : Γ ≤ A := by
        refine addSubgroup_closure_le ?_
        rintro _ ⟨a, ha, b, hb, rfl⟩
        refine ⟨hΓΛ (sub_mem_diffGroup ha hb), ?_⟩
        rw [hL_eq]
        exact vsub_mem_vectorSpan ℝ ha hb
      have hAΛ : A ≤ Λ := fun _ ha => ha.1
      have hAline : ∀ a ∈ A, a ∈ L := fun _ ha => ha.2
      have huA : u ∈ A := hΓA (sub_mem_diffGroup hf₁F hf₀)
      obtain ⟨v, hvA, hv_ne, _, hv_gen⟩ :=
        exists_cyclic_gen_of_rankR_line hΛ hAΛ huA hu_ne hAline
      have hv_uniq : ∀ k₁ k₂ : ℤ, (k₁ : ℝ) • v = (k₂ : ℝ) • v → k₁ = k₂ := fun k₁ k₂ h =>
        Int.cast_injective (smul_left_injective ℝ hv_ne h)
      let kOf : (Fin d → ℝ) → ℤ := fun x =>
        if hx : x - f₀ ∈ A then Classical.choose (hv_gen (x - f₀) hx) else 0
      have hkOf_eq : ∀ x ∈ F, x = f₀ + (kOf x : ℝ) • v := by
        intro x hx
        have hxA : x - f₀ ∈ A := hΓA (sub_mem_diffGroup hx hf₀)
        have hspec : x - f₀ = (kOf x : ℝ) • v := by
          simp only [kOf, dif_pos hxA]
          exact Classical.choose_spec (hv_gen (x - f₀) hxA)
        rw [← hspec]; abel
      let K_set : Finset ℤ := F.image kOf
      have hK_card : K_set.card = F.card := by
        refine Finset.card_image_of_injOn fun x₁ hx₁ x₂ hx₂ h => ?_
        rw [hkOf_eq x₁ hx₁, hkOf_eq x₂ hx₂, h]
      have hK_ne : K_set.Nonempty := Finset.card_pos.mp (by omega)
      let k_min : ℤ := K_set.min' hK_ne
      let k_max : ℤ := K_set.max' hK_ne
      have hK_eq_Icc : K_set = Finset.Icc k_min k_max := by
        refine Finset.Subset.antisymm
          (fun k hk => Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hk, Finset.le_max' _ _ hk⟩) ?_
        intro k hk
        rw [Finset.mem_Icc] at hk
        obtain ⟨x_min, hx_minF, hxmin_k⟩ := Finset.mem_image.mp (Finset.min'_mem K_set hK_ne)
        obtain ⟨x_max, hx_maxF, hxmax_k⟩ := Finset.mem_image.mp (Finset.max'_mem K_set hK_ne)
        have hmin_sec : f₀ + (k_min : ℝ) • v ∈ openSection (interior K) Λ t := by
          dsimp only [k_min]
          rw [← hxmin_k, ← hkOf_eq x_min hx_minF]; exact (hF_iff x_min).mp hx_minF
        have hmax_sec : f₀ + (k_max : ℝ) • v ∈ openSection (interior K) Λ t := by
          dsimp only [k_max]
          rw [← hxmax_k, ← hkOf_eq x_max hx_maxF]; exact (hF_iff x_max).mp hx_maxF
        have hkF : f₀ + (k : ℝ) • v ∈ F :=
          (hF_iff _).mpr (line_interval_mem_openSection hK.1 hvA.1 hmin_sec hmax_sec hk.1 hk.2)
        have hkOf_val : kOf (f₀ + (k : ℝ) • v) = k := by
          have h1 := hkOf_eq (f₀ + (k : ℝ) • v) hkF
          have h2 : (kOf (f₀ + (k : ℝ) • v) : ℝ) • v = (k : ℝ) • v := by
            have := congrArg (· - f₀) h1.symm
            simpa using this
          exact hv_uniq _ _ h2
        exact Finset.mem_image.mpr ⟨f₀ + (k : ℝ) • v, hkF, hkOf_val⟩
      have hspan_bound : k_max - k_min < (F.card : ℤ) := by
        have hle : k_min ≤ k_max := Finset.min'_le _ _ (Finset.max'_mem K_set hK_ne)
        let n_span : ℕ := (k_max - k_min + 1).toNat
        have hn_eq : (n_span : ℤ) = k_max - k_min + 1 := Int.toNat_of_nonneg (by omega)
        let g : Fin n_span → ℤ := fun i => k_min + (i.val : ℤ)
        have hg_inj : Function.Injective g := fun i j h => Fin.ext (by simp only [g] at h; omega)
        have hg_sub : Finset.univ.image g ⊆ K_set := by
          intro k hk
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
          rw [hK_eq_Icc, Finset.mem_Icc]
          have hi : i.val < n_span := i.isLt
          dsimp only [g]
          omega
        have hcard_le : n_span ≤ F.card := by
          calc n_span = (Finset.univ : Finset (Fin n_span)).card := by simp
            _ = (Finset.univ.image g).card := (Finset.card_image_of_injective _ hg_inj).symm
            _ ≤ K_set.card := Finset.card_le_card hg_sub
            _ = F.card := hK_card
        omega
      let coordΓ : Γ → ℤ := fun γ => Classical.choose (hv_gen γ.1 (hΓA γ.2))
      have hcoordΓ : ∀ γ : Γ, γ.1 = (coordΓ γ : ℝ) • v :=
        fun γ => Classical.choose_spec (hv_gen γ.1 (hΓA γ.2))
      have hcoordΓ_zero : coordΓ 0 = 0 := hv_uniq _ _ (by rw [← hcoordΓ 0]; simp)
      have hcoordΓ_add : ∀ γ₁ γ₂ : Γ, coordΓ (γ₁ + γ₂) = coordΓ γ₁ + coordΓ γ₂ := fun γ₁ γ₂ =>
        hv_uniq _ _ (by
          rw [← hcoordΓ (γ₁ + γ₂), AddSubgroup.coe_add, hcoordΓ γ₁, hcoordΓ γ₂,
            Int.cast_add, add_smul])
      haveI : NeZero F.card := ⟨by omega⟩
      let φ : Γ →+ ZMod F.card :=
        { toFun := fun γ => (coordΓ γ : ZMod F.card)
          map_zero' := by simp [hcoordΓ_zero]
          map_add' := fun γ₁ γ₂ => by simp [hcoordΓ_add] }
      refine tilesAddGroup_of_hom_inj hSΓ (by rw [hScard_eq, ZMod.card]) φ ?_
      intro s₁ hs₁ s₂ hs₂ hg₁ hg₂ hφeq
      obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hs₁
      obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hs₂
      have hc1 : coordΓ ⟨x₁ - f₀, hg₁⟩ = kOf x₁ := by
        refine hv_uniq _ _ ?_
        rw [← hcoordΓ ⟨x₁ - f₀, hg₁⟩]
        have h1 := hkOf_eq x₁ hx₁
        have := congrArg (· - f₀) h1
        simpa using this
      have hc2 : coordΓ ⟨x₂ - f₀, hg₂⟩ = kOf x₂ := by
        refine hv_uniq _ _ ?_
        rw [← hcoordΓ ⟨x₂ - f₀, hg₂⟩]
        have h2 := hkOf_eq x₂ hx₂
        have := congrArg (· - f₀) h2
        simpa using this
      have h1_mem : kOf x₁ ∈ Finset.Icc k_min k_max :=
        hK_eq_Icc ▸ Finset.mem_image.mpr ⟨x₁, hx₁, rfl⟩
      have h2_mem : kOf x₂ ∈ Finset.Icc k_min k_max :=
        hK_eq_Icc ▸ Finset.mem_image.mpr ⟨x₂, hx₂, rfl⟩
      rw [Finset.mem_Icc] at h1_mem h2_mem
      simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hc1, hc2] at hφeq
      have hsub_zmod : ((kOf x₁ - k_min : ℤ) : ZMod F.card) =
          ((kOf x₂ - k_min : ℤ) : ZMod F.card) := by
        push_cast; rw [hφeq]
      let n₁ : ℕ := (kOf x₁ - k_min).toNat
      let n₂ : ℕ := (kOf x₂ - k_min).toNat
      have hn₁_eq : (n₁ : ℤ) = kOf x₁ - k_min := Int.toNat_of_nonneg (by omega)
      have hn₂_eq : (n₂ : ℤ) = kOf x₂ - k_min := Int.toNat_of_nonneg (by omega)
      have hn_zmod : (n₁ : ZMod F.card) = (n₂ : ZMod F.card) := by
        have h1 : ((n₁ : ℤ) : ZMod F.card) = (n₁ : ZMod F.card) := by simp
        have h2 : ((n₂ : ℤ) : ZMod F.card) = (n₂ : ZMod F.card) := by simp
        rw [← h1, ← h2, hn₁_eq, hn₂_eq, hsub_zmod]
      have hn_eq : n₁ = n₂ := natCast_inj_zmod_of_lt (by omega) (by omega) hn_zmod
      have hk_eq : kOf x₁ = kOf x₂ := by omega
      have hx_eq : x₁ = x₂ := by rw [hkOf_eq x₁ hx₁, hkOf_eq x₂ hx₂, hk_eq]
      rw [hx_eq]
    · -- Case 2: `affineDim F = 2` and `F.card = 4`
      by_cases hcol : ∃ p₁ ∈ F, ∃ p₂ ∈ F, ∃ p₃ ∈ F,
          p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ ∃ c : ℝ, p₃ - p₁ = c • (p₂ - p₁)
      · -- Subcase 2a: some 3 points of `F` are collinear
        obtain ⟨p₁, hp₁F, p₂, hp₂F, p₃, hp₃F, h12, h13, h23, c_col, hc_col⟩ := hcol
        let u : Fin d → ℝ := p₂ - p₁
        have hu_ne : u ≠ 0 := sub_ne_zero.mpr h12.symm
        let L : Submodule ℝ (Fin d → ℝ) := Submodule.span ℝ ({u} : Set (Fin d → ℝ))
        let A : AddSubgroup (Fin d → ℝ) :=
          { carrier := {a | a ∈ Λ ∧ a ∈ L}
            zero_mem' := ⟨Λ.zero_mem, Submodule.zero_mem L⟩
            add_mem' := fun ha hb => ⟨Λ.add_mem ha.1 hb.1, Submodule.add_mem L ha.2 hb.2⟩
            neg_mem' := fun ha => ⟨Λ.neg_mem ha.1, Submodule.neg_mem L ha.2⟩ }
        have hAΛ : A ≤ Λ := fun _ ha => ha.1
        have hAline : ∀ a ∈ A, a ∈ L := fun _ ha => ha.2
        have huA : u ∈ A := ⟨hΓΛ (sub_mem_diffGroup hp₂F hp₁F), Submodule.subset_span rfl⟩
        obtain ⟨v, hvA, hv_ne, _, hv_gen⟩ :=
          exists_cyclic_gen_of_rankR_line hΛ hAΛ huA hu_ne hAline
        have hv_uniq : ∀ k₁ k₂ : ℤ, (k₁ : ℝ) • v = (k₂ : ℝ) • v → k₁ = k₂ := fun k₁ k₂ h =>
          Int.cast_injective (smul_left_injective ℝ hv_ne h)
        let F_line : Finset (Fin d → ℝ) := F.filter (fun x => x - p₁ ∈ L)
        have hp₁_line : p₁ ∈ F_line :=
          Finset.mem_filter.mpr ⟨hp₁F, by rw [sub_self]; exact Submodule.zero_mem L⟩
        have hp₂_line : p₂ ∈ F_line :=
          Finset.mem_filter.mpr ⟨hp₂F, Submodule.subset_span rfl⟩
        have hp₃_line : p₃ ∈ F_line :=
          Finset.mem_filter.mpr ⟨hp₃F, by
            rw [hc_col]; exact Submodule.smul_mem L c_col (Submodule.subset_span rfl)⟩
        have hFline_ge3 : 3 ≤ F_line.card := by
          have hsub : ({p₁, p₂, p₃} : Finset (Fin d → ℝ)) ⊆ F_line := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact hp₁_line
            · exact hp₂_line
            · exact hp₃_line
          have h3card : ({p₁, p₂, p₃} : Finset (Fin d → ℝ)).card = 3 := by
            have heq : ({p₁, p₂, p₃} : Finset (Fin d → ℝ)) = {p₁} ∪ ({p₂} ∪ {p₃}) := by
              ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
            rw [heq,
              Finset.card_union_of_disjoint (Finset.disjoint_left.mpr (by
                rintro a ha; simp at ha ⊢; subst ha; exact ⟨h12, h13⟩)),
              Finset.card_union_of_disjoint (Finset.disjoint_left.mpr (by
                rintro a ha; simp at ha ⊢; subst ha; exact h23)),
              Finset.card_singleton, Finset.card_singleton, Finset.card_singleton]
          exact h3card ▸ Finset.card_le_card hsub
        have hFline_le4 : F_line.card ≤ 4 :=
          (Finset.card_le_card (Finset.filter_subset _ F)).trans (le_of_eq hcard4)
        have hFline_ne4 : F_line.card ≠ 4 := by
          intro h4
          have hEq : F_line = F :=
            Finset.eq_of_subset_of_card_le (Finset.filter_subset _ F) (by omega)
          have hvs_le : vectorSpan ℝ (F : Set (Fin d → ℝ)) ≤ L := by
            rw [vectorSpan_def]
            refine Submodule.span_le.mpr ?_
            rintro x hx
            rw [Set.mem_vsub] at hx
            obtain ⟨a, ha, b, hb, rfl⟩ := hx
            rw [vsub_eq_sub]
            have haF : a ∈ F_line := by rw [hEq]; exact Finset.mem_coe.mp ha
            have hbF : b ∈ F_line := by rw [hEq]; exact Finset.mem_coe.mp hb
            have haL : a - p₁ ∈ L := (Finset.mem_filter.mp haF).2
            have hbL : b - p₁ ∈ L := (Finset.mem_filter.mp hbF).2
            have heq : a - b = (a - p₁) - (b - p₁) := by abel
            rw [heq]; exact Submodule.sub_mem L haL hbL
          have hfinL : Module.finrank ℝ L ≤ 1 := by
            have : L = Submodule.span ℝ (({u} : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := by simp [L]
            rw [this]; exact finrank_span_finset_le_card {u}
          have hdim_le1 : affineDim (F : Set (Fin d → ℝ)) ≤ 1 :=
            (Submodule.finrank_mono hvs_le).trans hfinL
          omega
        have hFline_card : F_line.card = 3 := by omega
        let kOf : (Fin d → ℝ) → ℤ := fun x =>
          if hx : x - p₁ ∈ A then Classical.choose (hv_gen (x - p₁) hx) else 0
        have hkOf_eq : ∀ x ∈ F_line, x = p₁ + (kOf x : ℝ) • v := by
          intro x hx
          have hxF : x ∈ F := (Finset.mem_filter.mp hx).1
          have hxL : x - p₁ ∈ L := (Finset.mem_filter.mp hx).2
          have hxA : x - p₁ ∈ A := ⟨hΓΛ (sub_mem_diffGroup hxF hp₁F), hxL⟩
          have hspec : x - p₁ = (kOf x : ℝ) • v := by
            simp only [kOf, dif_pos hxA]
            exact Classical.choose_spec (hv_gen (x - p₁) hxA)
          rw [← hspec]; abel
        let K_set : Finset ℤ := F_line.image kOf
        have hK_card : K_set.card = 3 := by
          rw [← hFline_card]
          refine Finset.card_image_of_injOn fun x₁ hx₁ x₂ hx₂ h => ?_
          rw [hkOf_eq x₁ hx₁, hkOf_eq x₂ hx₂, h]
        have hK_ne : K_set.Nonempty := Finset.card_pos.mp (by omega)
        let k_min : ℤ := K_set.min' hK_ne
        let k_max : ℤ := K_set.max' hK_ne
        have hK_eq_Icc : K_set = Finset.Icc k_min k_max := by
          refine Finset.Subset.antisymm
            (fun k hk => Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hk, Finset.le_max' _ _ hk⟩) ?_
          intro k hk
          rw [Finset.mem_Icc] at hk
          obtain ⟨x_min, hx_minL, hxmin_k⟩ := Finset.mem_image.mp (Finset.min'_mem K_set hK_ne)
          obtain ⟨x_max, hx_maxL, hxmax_k⟩ := Finset.mem_image.mp (Finset.max'_mem K_set hK_ne)
          have hmin_sec : p₁ + (k_min : ℝ) • v ∈ openSection (interior K) Λ t := by
            dsimp only [k_min]
            rw [← hxmin_k, ← hkOf_eq x_min hx_minL]
            exact (hF_iff x_min).mp (Finset.mem_filter.mp hx_minL).1
          have hmax_sec : p₁ + (k_max : ℝ) • v ∈ openSection (interior K) Λ t := by
            dsimp only [k_max]
            rw [← hxmax_k, ← hkOf_eq x_max hx_maxL]
            exact (hF_iff x_max).mp (Finset.mem_filter.mp hx_maxL).1
          have hkF : p₁ + (k : ℝ) • v ∈ F :=
            (hF_iff _).mpr (line_interval_mem_openSection hK.1 hvA.1 hmin_sec hmax_sec hk.1 hk.2)
          have hk_line : p₁ + (k : ℝ) • v ∈ F_line := by
            refine Finset.mem_filter.mpr ⟨hkF, ?_⟩
            have heq : p₁ + (k : ℝ) • v - p₁ = (k : ℝ) • v := by abel
            rw [heq]
            exact Submodule.smul_mem L (k : ℝ) hvA.2
          have hkOf_val : kOf (p₁ + (k : ℝ) • v) = k := by
            have h1 := hkOf_eq (p₁ + (k : ℝ) • v) hk_line
            have h2 : (kOf (p₁ + (k : ℝ) • v) : ℝ) • v = (k : ℝ) • v := by
              have := congrArg (· - p₁) h1.symm
              simpa using this
            exact hv_uniq _ _ h2
          exact Finset.mem_image.mpr ⟨p₁ + (k : ℝ) • v, hk_line, hkOf_val⟩
        have hkmax_eq : k_max = k_min + 2 := by
          have hle : k_min ≤ k_max := Finset.min'_le _ _ (Finset.max'_mem K_set hK_ne)
          have h1 : ¬ (k_max ≤ k_min + 1) := by
            intro hle1
            have hsub : K_set ⊆ {k_min, k_min + 1} := by
              intro k hk
              rw [hK_eq_Icc, Finset.mem_Icc] at hk
              simp only [Finset.mem_insert, Finset.mem_singleton]
              omega
            have hle2 : K_set.card ≤ 2 := by
              have heq : ({k_min, k_min + 1} : Finset ℤ) = {k_min} ∪ {k_min + 1} := by ext x; simp
              have h2card : ({k_min, k_min + 1} : Finset ℤ).card = 2 := by
                rw [heq, Finset.card_union_of_disjoint
                  (Finset.disjoint_left.mpr (by intro a ha; simp at ha ⊢; omega)),
                  Finset.card_singleton, Finset.card_singleton]
              exact h2card ▸ Finset.card_le_card hsub
            omega
          have h2 : ¬ (k_min + 3 ≤ k_max) := by
            intro hge3
            have hsub : ({k_min, k_min + 1, k_min + 2, k_min + 3} : Finset ℤ) ⊆ K_set := by
              intro k hk
              rw [hK_eq_Icc, Finset.mem_Icc]
              simp only [Finset.mem_insert, Finset.mem_singleton] at hk
              omega
            have h4card : ({k_min, k_min + 1, k_min + 2, k_min + 3} : Finset ℤ).card = 4 := by
              have heq : ({k_min, k_min + 1, k_min + 2, k_min + 3} : Finset ℤ) =
                  {k_min} ∪ ({k_min + 1} ∪ ({k_min + 2} ∪ {k_min + 3})) := by
                ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
              rw [heq,
                Finset.card_union_of_disjoint
                  (Finset.disjoint_left.mpr (by intro a ha; simp at ha ⊢; omega)),
                Finset.card_union_of_disjoint
                  (Finset.disjoint_left.mpr (by intro a ha; simp at ha ⊢; omega)),
                Finset.card_union_of_disjoint
                  (Finset.disjoint_left.mpr (by intro a ha; simp at ha ⊢; omega)),
                Finset.card_singleton, Finset.card_singleton,
                Finset.card_singleton, Finset.card_singleton]
            have hge4 : 4 ≤ K_set.card := h4card ▸ Finset.card_le_card hsub
            omega
          omega
        let p : Fin d → ℝ := p₁ + (k_min : ℝ) • v
        have hmem_Fline : ∀ j : ℤ, 0 ≤ j → j ≤ 2 → p + (j : ℝ) • v ∈ F_line := by
          intro j hj0 hj2
          have hkj : k_min + j ∈ K_set := by
            rw [hK_eq_Icc, Finset.mem_Icc]; omega
          obtain ⟨x, hxL, hxk⟩ := Finset.mem_image.mp hkj
          have heq : x = p + (j : ℝ) • v := by
            rw [hkOf_eq x hxL, hxk]
            simp only [p]
            ext i; simp; push_cast; ring
          rwa [← heq]
        have hpF : p ∈ F := by
          have := (Finset.mem_filter.mp (hmem_Fline 0 le_rfl (by omega))).1
          simpa using this
        have hpvF : p + v ∈ F := by
          have := (Finset.mem_filter.mp (hmem_Fline 1 (by omega) (by omega))).1
          simpa using this
        have hp2vF : p + (2 : ℝ) • v ∈ F := by
          have := (Finset.mem_filter.mp (hmem_Fline 2 (by omega) le_rfl)).1
          simpa using this
        have hsdiff_card : (F \ F_line).card = 1 := by
          have hunion : (F \ F_line) ∪ F_line = F :=
            Finset.sdiff_union_of_subset (Finset.filter_subset _ F)
          have hdisj_sdiff : Disjoint (F \ F_line) F_line :=
            Finset.disjoint_left.mpr fun x hx₁ hx₂ => (Finset.mem_sdiff.mp hx₁).2 hx₂
          have hsum := Finset.card_union_of_disjoint hdisj_sdiff
          rw [hunion] at hsum
          omega
        obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hsdiff_card
        have hq_mem : q ∈ F \ F_line := by rw [hq_eq]; exact Finset.mem_singleton_self q
        have hqF : q ∈ F := (Finset.mem_sdiff.mp hq_mem).1
        have hq_not_line : q ∉ F_line := (Finset.mem_sdiff.mp hq_mem).2
        have hF_cases : ∀ x ∈ F, x = p ∨ x = p + v ∨ x = p + (2 : ℝ) • v ∨ x = q := by
          intro x hxF
          by_cases hxL : x ∈ F_line
          · have hkx : kOf x ∈ Finset.Icc k_min k_max :=
              hK_eq_Icc ▸ Finset.mem_image.mpr ⟨x, hxL, rfl⟩
            rw [Finset.mem_Icc, hkmax_eq] at hkx
            have hx_eq := hkOf_eq x hxL
            have h3 : kOf x = k_min ∨ kOf x = k_min + 1 ∨ kOf x = k_min + 2 := by omega
            rcases h3 with hk0 | hk1 | hk2
            · left; rw [hx_eq, hk0]
            · right; left; rw [hx_eq, hk1]; simp only [p]; ext i; simp; ring
            · right; right; left; rw [hx_eq, hk2]; simp only [p]; ext i; simp; ring
          · right; right; right
            have hxq : x ∈ F \ F_line := Finset.mem_sdiff.mpr ⟨hxF, hxL⟩
            rw [hq_eq, Finset.mem_singleton] at hxq
            exact hxq
        let w : Fin d → ℝ := q - p
        have hvw_ind : ∀ a b : ℝ, a • v + b • w = 0 → a = 0 ∧ b = 0 := by
          intro a b hab
          by_cases hb0 : b = 0
          · subst hb0
            simp only [zero_smul, add_zero] at hab
            exact ⟨(smul_eq_zero.mp hab).resolve_right hv_ne, rfl⟩
          · exfalso
            have hwL : w ∈ L := by
              have hweq : w = (-(b⁻¹ * a)) • v := by
                have h1 : b • w = (-a) • v := by
                  have h0 : b • w + a • v = 0 := by rw [add_comm]; exact hab
                  have := eq_neg_of_add_eq_zero_left h0
                  simpa using this
                have h2 := congrArg (b⁻¹ • ·) h1
                rw [smul_smul, inv_mul_cancel₀ hb0, one_smul, smul_smul] at h2
                simpa [mul_neg] using h2
              rw [hweq]
              exact Submodule.smul_mem L _ hvA.2
            have hpL : p - p₁ ∈ L := by
              have heq : p - p₁ = (k_min : ℝ) • v := by simp only [p]; abel
              rw [heq]; exact Submodule.smul_mem L _ hvA.2
            have hqL : q - p₁ ∈ L := by
              have heq : q - p₁ = w + (p - p₁) := by simp only [w]; abel
              rw [heq]; exact Submodule.add_mem L hwL hpL
            exact hq_not_line (Finset.mem_filter.mpr ⟨hqF, hqL⟩)
        have hΓ_vw : ∀ γ : Γ, ∃ ab : ℤ × ℤ, (ab.1 : ℝ) • v + (ab.2 : ℝ) • w = γ.1 := by
          intro γ
          let H : AddSubgroup (Fin d → ℝ) :=
            { carrier := {x | ∃ ab : ℤ × ℤ, (ab.1 : ℝ) • v + (ab.2 : ℝ) • w = x}
              zero_mem' := ⟨(0, 0), by simp⟩
              add_mem' := by
                rintro _ _ ⟨⟨a₁, b₁⟩, rfl⟩ ⟨⟨a₂, b₂⟩, rfl⟩
                exact ⟨(a₁ + a₂, b₁ + b₂), by ext j; simp; ring⟩
              neg_mem' := by
                rintro _ ⟨⟨a, b⟩, rfl⟩
                exact ⟨(-a, -b), by ext j; simp; ring⟩ }
          have hle : Γ ≤ H := by
            refine addSubgroup_closure_le ?_
            rintro _ ⟨a, ha, b, hb, rfl⟩
            have hmem : ∀ x ∈ F, x - p ∈ H := by
              intro x hx
              rcases hF_cases x hx with hx_eq | hx_eq | hx_eq | hx_eq
              · rw [hx_eq]; exact ⟨(0, 0), by simp⟩
              · rw [hx_eq]; exact ⟨(1, 0), by simp⟩
              · rw [hx_eq]; exact ⟨(2, 0), by ext j; simp⟩
              · rw [hx_eq]; exact ⟨(0, 1), by simp [w]⟩
            have heq : a - b = (a - p) - (b - p) := by abel
            rw [heq]; exact H.sub_mem (hmem a ha) (hmem b hb)
          exact hle γ.2
        have hvw_uniq : ∀ ab₁ ab₂ : ℤ × ℤ,
            (ab₁.1 : ℝ) • v + (ab₁.2 : ℝ) • w = (ab₂.1 : ℝ) • v + (ab₂.2 : ℝ) • w →
            ab₁ = ab₂ := by
          intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
          have h0 : ((a₁ - a₂ : ℤ) : ℝ) • v + ((b₁ - b₂ : ℤ) : ℝ) • w = 0 := by
            have hdiff : ((a₁ : ℝ) • v + (b₁ : ℝ) • w) - ((a₂ : ℝ) • v + (b₂ : ℝ) • w) = 0 :=
              sub_eq_zero.mpr h
            convert hdiff using 1
            ext j; simp; ring
          obtain ⟨h1, h2⟩ := hvw_ind _ _ h0
          exact Prod.ext (sub_eq_zero.mp (Int.cast_eq_zero.mp h1))
            (sub_eq_zero.mp (Int.cast_eq_zero.mp h2))
        let coord : Γ → ℤ × ℤ := fun γ => Classical.choose (hΓ_vw γ)
        have hcoord : ∀ γ : Γ, ((coord γ).1 : ℝ) • v + ((coord γ).2 : ℝ) • w = γ.1 :=
          fun γ => Classical.choose_spec (hΓ_vw γ)
        have hcoord_zero : coord 0 = (0, 0) := hvw_uniq _ _ (by rw [hcoord]; simp)
        have hcoord_add : ∀ γ₁ γ₂ : Γ,
            coord (γ₁ + γ₂) = ((coord γ₁).1 + (coord γ₂).1, (coord γ₁).2 + (coord γ₂).2) := by
          intro γ₁ γ₂
          refine hvw_uniq _ _ ?_
          rw [hcoord, AddSubgroup.coe_add, ← hcoord γ₁, ← hcoord γ₂]
          ext j; simp; ring
        let φ : Γ →+ ZMod 4 :=
          { toFun := fun γ => ((coord γ).1 : ZMod 4) + 3 * ((coord γ).2 : ZMod 4)
            map_zero' := by simp [hcoord_zero]
            map_add' := fun γ₁ γ₂ => by simp [hcoord_add]; ring }
        have hcoord_of : ∀ (x : Fin d → ℝ) (hx : x ∈ F) (a b : ℤ),
            (a : ℝ) • v + (b : ℝ) • w = x - p →
            φ ⟨x - p, sub_mem_diffGroup hx hpF⟩ = (a : ZMod 4) + 3 * (b : ZMod 4) := by
          intro x hx a b hab
          have hc : coord ⟨x - p, sub_mem_diffGroup hx hpF⟩ = (a, b) :=
            hvw_uniq _ _ (by rw [hcoord, hab])
          simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hc]
        have hφ_p : φ ⟨p - p, sub_mem_diffGroup hpF hpF⟩ = 0 := by
          rw [hcoord_of p hpF 0 0 (by ext j; simp)]; decide
        have hφ_pv : φ ⟨p + v - p, sub_mem_diffGroup hpvF hpF⟩ = 1 := by
          rw [hcoord_of (p + v) hpvF 1 0 (by ext j; simp)]; decide
        have hφ_p2v : φ ⟨p + (2 : ℝ) • v - p, sub_mem_diffGroup hp2vF hpF⟩ = 2 := by
          rw [hcoord_of (p + (2 : ℝ) • v) hp2vF 2 0 (by ext j; simp)]; decide
        have hφ_q : φ ⟨q - p, sub_mem_diffGroup hqF hpF⟩ = 3 := by
          rw [hcoord_of q hqF 0 1 (by ext j; simp [w])]; decide
        refine tilesAddGroup_of_hom_inj hSΓ (by rw [hScard_eq, hcard4, ZMod.card]) φ ?_
        intro s₁ hs₁ s₂ hs₂ hg₁ hg₂ hφeq
        obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hs₁
        obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hs₂
        have hrel : ∀ (x : Fin d → ℝ) (hx : x ∈ F) (hg : x - f₀ ∈ Γ),
            φ ⟨x - f₀, hg⟩ = φ ⟨x - p, sub_mem_diffGroup hx hpF⟩ - φ ⟨f₀ - p, sub_mem_diffGroup hf₀ hpF⟩ := by
          intro x hx hg
          have hsub : (⟨x - f₀, hg⟩ : Γ) = ⟨x - p, sub_mem_diffGroup hx hpF⟩ - ⟨f₀ - p, sub_mem_diffGroup hf₀ hpF⟩ := by
            apply Subtype.ext; change x - f₀ = (x - p) - (f₀ - p); abel
          rw [hsub, map_sub]
        rw [hrel x₁ hx₁ hg₁, hrel x₂ hx₂ hg₂] at hφeq
        have hφp : φ ⟨x₁ - p, sub_mem_diffGroup hx₁ hpF⟩ = φ ⟨x₂ - p, sub_mem_diffGroup hx₂ hpF⟩ := by
          simpa using congrArg (· + φ ⟨f₀ - p, sub_mem_diffGroup hf₀ hpF⟩) hφeq
        have hx_eq : x₁ = x₂ := by
          rcases hF_cases x₁ hx₁ with hx₁' | hx₁' | hx₁' | hx₁' <;>
          rcases hF_cases x₂ hx₂ with hx₂' | hx₂' | hx₂' | hx₂' <;>
          (subst x₁; subst x₂;
           first
           | rfl
           | (simp only [hφ_p, hφ_pv, hφ_p2v, hφ_q] at hφp; exact absurd hφp (by decide)))
        rw [hx_eq]
      · -- Subcase 2b: no 3 distinct points of `F` are collinear
        have herase1 : (F.erase f₀).card = 3 := by rw [Finset.card_erase_of_mem hf₀, hcard4]
        obtain ⟨f₁, hf₁e⟩ := Finset.card_pos.mp (by omega : 0 < (F.erase f₀).card)
        have hf₁F : f₁ ∈ F := Finset.mem_of_mem_erase hf₁e
        have hf₁0 : f₁ ≠ f₀ := (Finset.mem_erase.mp hf₁e).1
        have herase2 : ((F.erase f₀).erase f₁).card = 2 := by
          rw [Finset.card_erase_of_mem hf₁e, herase1]
        obtain ⟨f₂, hf₂e⟩ := Finset.card_pos.mp (by omega : 0 < ((F.erase f₀).erase f₁).card)
        have hf₂_1 : f₂ ≠ f₁ := (Finset.mem_erase.mp hf₂e).1
        have hf₂_e0 : f₂ ∈ F.erase f₀ := Finset.mem_of_mem_erase hf₂e
        have hf₂F : f₂ ∈ F := Finset.mem_of_mem_erase hf₂_e0
        have hf₂0 : f₂ ≠ f₀ := (Finset.mem_erase.mp hf₂_e0).1
        let w₁ : Fin d → ℝ := f₁ - f₀
        let w₂ : Fin d → ℝ := f₂ - f₀
        have hw₁Γ : w₁ ∈ Γ := sub_mem_diffGroup hf₁F hf₀
        have hw₂Γ : w₂ ∈ Γ := sub_mem_diffGroup hf₂F hf₀
        have hlind : ∀ a b : ℝ, a • w₁ + b • w₂ = 0 → a = 0 ∧ b = 0 := by
          intro a b hab
          by_cases hb0 : b = 0
          · subst hb0
            simp only [zero_smul, add_zero] at hab
            exact ⟨(smul_eq_zero.mp hab).resolve_right (sub_ne_zero.mpr hf₁0), rfl⟩
          · exfalso
            apply hcol
            refine ⟨f₀, hf₀, f₁, hf₁F, f₂, hf₂F, hf₁0.symm, hf₂0.symm, hf₂_1.symm, -(b⁻¹ * a), ?_⟩
            have h1 : b • w₂ = (-a) • w₁ := by
              have h0 : b • w₂ + a • w₁ = 0 := by rw [add_comm]; exact hab
              simpa using eq_neg_of_add_eq_zero_left h0
            have h2 := congrArg (b⁻¹ • ·) h1
            rw [smul_smul, inv_mul_cancel₀ hb0, one_smul, smul_smul] at h2
            simpa [w₁, w₂, mul_neg] using h2
        have hspan_eq : Submodule.span ℝ ({w₁, w₂} : Set (Fin d → ℝ)) =
            vectorSpan ℝ (F : Set (Fin d → ℝ)) := by
          have hle : Submodule.span ℝ ({w₁, w₂} : Set (Fin d → ℝ)) ≤
              vectorSpan ℝ (F : Set (Fin d → ℝ)) := by
            refine Submodule.span_le.mpr ?_
            rintro x (rfl | rfl)
            · exact vsub_mem_vectorSpan ℝ hf₁F hf₀
            · exact vsub_mem_vectorSpan ℝ hf₂F hf₀
          have hfin2 : Module.finrank ℝ (Submodule.span ℝ ({w₁, w₂} : Set (Fin d → ℝ))) = 2 := by
            let g : (Fin 2 → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
              { toFun := fun c => c 0 • w₁ + c 1 • w₂
                map_add' := fun c₁ c₂ => by ext j; simp; ring
                map_smul' := fun s c => by ext j; simp; ring }
            have hrg : LinearMap.range g = Submodule.span ℝ ({w₁, w₂} : Set (Fin d → ℝ)) := by
              refine le_antisymm ?_ ?_
              · rintro _ ⟨c, rfl⟩
                exact Submodule.add_mem _
                  (Submodule.smul_mem _ (c 0) (Submodule.subset_span (Or.inl rfl)))
                  (Submodule.smul_mem _ (c 1) (Submodule.subset_span (Or.inr rfl)))
              · refine Submodule.span_le.mpr ?_
                rintro x (rfl | rfl)
                · exact ⟨![1, 0], by simp [g]⟩
                · exact ⟨![0, 1], by simp [g]⟩
            have hker : LinearMap.ker g = ⊥ := by
              rw [Submodule.eq_bot_iff]
              intro c hc
              obtain ⟨h0, h1⟩ := hlind (c 0) (c 1) hc
              funext i
              match i with
              | ⟨0, _⟩ => exact h0
              | ⟨1, _⟩ => exact h1
              | ⟨n + 2, hn⟩ => omega
            have hker0 : Module.finrank ℝ (LinearMap.ker g) = 0 :=
              Submodule.finrank_eq_zero.mpr hker
            have hsum := LinearMap.finrank_range_add_finrank_ker g
            rw [hrg, hker0, add_zero,
              Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hsum
            exact hsum
          exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hfin2]; exact hdim2.symm)
        have hΓspan : ∀ γ ∈ Γ, γ ∈ Submodule.span ℝ ({w₁, w₂} : Set (Fin d → ℝ)) := by
          rw [hspan_eq]
          intro γ hγ
          have hle : Γ ≤ (vectorSpan ℝ (F : Set (Fin d → ℝ))).toAddSubgroup := by
            refine addSubgroup_closure_le ?_
            rintro _ ⟨a, ha, b, hb, rfl⟩
            exact vsub_mem_vectorSpan ℝ ha hb
          exact hle hγ
        obtain ⟨u₁, u₂, hu₁Γ, hu₂Γ, hu_ind, hu_gen⟩ :=
          exists_rank2_basis hΛ hΓΛ hw₁Γ hw₂Γ hlind hΓspan
        have hu_uniq : ∀ ab₁ ab₂ : ℤ × ℤ,
            (ab₁.1 : ℝ) • u₁ + (ab₁.2 : ℝ) • u₂ = (ab₂.1 : ℝ) • u₁ + (ab₂.2 : ℝ) • u₂ →
            ab₁ = ab₂ := by
          intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
          have h0 : ((a₁ - a₂ : ℤ) : ℝ) • u₁ + ((b₁ - b₂ : ℤ) : ℝ) • u₂ = 0 := by
            have hdiff : ((a₁ : ℝ) • u₁ + (b₁ : ℝ) • u₂) - ((a₂ : ℝ) • u₁ + (b₂ : ℝ) • u₂) = 0 :=
              sub_eq_zero.mpr h
            convert hdiff using 1
            ext j; simp; ring
          obtain ⟨h1, h2⟩ := hu_ind _ _ h0
          exact Prod.ext (sub_eq_zero.mp (Int.cast_eq_zero.mp h1))
            (sub_eq_zero.mp (Int.cast_eq_zero.mp h2))
        let coord : Γ → ℤ × ℤ := fun γ =>
          (Classical.choose (hu_gen γ.1 γ.2), Classical.choose (Classical.choose_spec (hu_gen γ.1 γ.2)))
        have hcoord : ∀ γ : Γ, ((coord γ).1 : ℝ) • u₁ + ((coord γ).2 : ℝ) • u₂ = γ.1 :=
          fun γ => (Classical.choose_spec (Classical.choose_spec (hu_gen γ.1 γ.2))).symm
        have hcoord_zero : coord 0 = (0, 0) := hu_uniq _ _ (by rw [hcoord]; simp)
        have hcoord_add : ∀ γ₁ γ₂ : Γ,
            coord (γ₁ + γ₂) = ((coord γ₁).1 + (coord γ₂).1, (coord γ₁).2 + (coord γ₂).2) := by
          intro γ₁ γ₂
          refine hu_uniq _ _ ?_
          rw [hcoord, AddSubgroup.coe_add, ← hcoord γ₁, ← hcoord γ₂]
          ext j; simp; ring
        let φ : Γ →+ ZMod 2 × ZMod 2 :=
          { toFun := fun γ => (((coord γ).1 : ZMod 2), ((coord γ).2 : ZMod 2))
            map_zero' := by simp [hcoord_zero]
            map_add' := fun γ₁ γ₂ => by simp [hcoord_add] }
        have hcard_z22 : S.card = Fintype.card (ZMod 2 × ZMod 2) := by
          rw [hScard_eq, hcard4, Fintype.card_prod, ZMod.card]
        refine tilesAddGroup_of_hom_inj hSΓ hcard_z22 φ ?_
        intro s₁ hs₁ s₂ hs₂ hg₁ hg₂ hφeq
        obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hs₁
        obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hs₂
        by_contra hne_s
        have hne : x₁ ≠ x₂ := fun h => hne_s (by rw [h])
        have hdiff_mem : x₁ - x₂ ∈ Γ := sub_mem_diffGroup hx₁ hx₂
        have hφ_diff : φ ⟨x₁ - x₂, hdiff_mem⟩ = 0 := by
          have hsub : (⟨x₁ - x₂, hdiff_mem⟩ : Γ) = ⟨x₁ - f₀, hg₁⟩ - ⟨x₂ - f₀, hg₂⟩ := by
            apply Subtype.ext; change x₁ - x₂ = (x₁ - f₀) - (x₂ - f₀); abel
          rw [hsub, map_sub, hφeq, sub_self]
        have h1_z2 : ((coord ⟨x₁ - x₂, hdiff_mem⟩).1 : ZMod 2) = 0 := congrArg Prod.fst hφ_diff
        have h2_z2 : ((coord ⟨x₁ - x₂, hdiff_mem⟩).2 : ZMod 2) = 0 := congrArg Prod.snd hφ_diff
        obtain ⟨a', ha'⟩ := zmod2_intCast_eq_zero_iff h1_z2
        obtain ⟨b', hb'⟩ := zmod2_intCast_eq_zero_iff h2_z2
        let w_mid : Fin d → ℝ := (a' : ℝ) • u₁ + (b' : ℝ) • u₂
        have hw_mid_Λ : w_mid ∈ Λ :=
          Λ.add_mem (intCast_smul_mem_addSubgroup (hΓΛ hu₁Γ) a')
            (intCast_smul_mem_addSubgroup (hΓΛ hu₂Γ) b')
        have hdiff_2w : x₁ - x₂ = (2 : ℝ) • w_mid := by
          have hc : ((coord ⟨x₁ - x₂, hdiff_mem⟩).1 : ℝ) • u₁ +
              ((coord ⟨x₁ - x₂, hdiff_mem⟩).2 : ℝ) • u₂ = x₁ - x₂ := hcoord ⟨x₁ - x₂, hdiff_mem⟩
          rw [ha', hb'] at hc
          rw [← hc]
          ext j; simp only [w_mid, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
        let m : Fin d → ℝ := (2 : ℝ)⁻¹ • (x₁ + x₂)
        have hm_eq : m = x₂ + w_mid := by
          ext j
          have hj := congrFun hdiff_2w j
          simp only [m, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
          linarith
        have hx₁_sec := (hF_iff x₁).mp hx₁
        have hx₂_sec := (hF_iff x₂).mp hx₂
        have hmF : m ∈ F := by
          refine (hF_iff m).mpr ⟨midpoint_mem_interior hK.1 hx₁_sec.1 (interior_subset hx₂_sec.1), ?_⟩
          rw [hm_eq]
          have heq : x₂ + w_mid - t = (x₂ - t) + w_mid := by abel
          rw [heq]
          exact Λ.add_mem hx₂_sec.2 hw_mid_Λ
        have hm_ne1 : m ≠ x₁ := by
          intro h
          apply hne
          ext j
          have hj := congrFun h j
          simp only [m, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj
          linarith
        have hm_ne2 : m ≠ x₂ := by
          intro h
          apply hne
          ext j
          have hj := congrFun h j
          simp only [m, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj
          linarith
        apply hcol
        refine ⟨x₂, hx₂, x₁, hx₁, m, hmF, hne.symm, hm_ne2.symm, hm_ne1.symm, (2 : ℝ)⁻¹, ?_⟩
        ext j
        simp only [m, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring

end LatticeVolumesIllumination.Sec5
