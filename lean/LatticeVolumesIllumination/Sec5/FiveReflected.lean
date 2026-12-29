-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LatticeVolumesIllumination.Sec5.TileDoubling
public import LatticeVolumesIllumination.Sec5.PlanarSumset
import Mathlib.Tactic

/-!
# Section 5.2: Five Reflected Inputs (Theorem 1.4(b))

Proves `theorem_1_4_b_proof` using `theorem_1_4_a_planar_proof`, `lemma_5_1_a`,
`lemma_5_1_c_affInd`, and `HenningYeoLinear4Uniform`.
-/

open Set Finset
open scoped Pointwise Classical

@[expose] public section

namespace LatticeVolumesIllumination.Sec5

section Coordinates

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [DecidableEq E]

private noncomputable def synthesis {ι : Type} [Fintype ι] (v : ι → E) :
    (ι → ℝ) →ₗ[ℝ] E where
  toFun c := ∑ i, c i • v i
  map_add' := by
    intro c d
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' := by
    intro a c
    simp [Finset.smul_sum, mul_smul]

private noncomputable def unitCoeff {ι : Type} [DecidableEq ι] (i : ι) :
    ι → ℝ :=
  fun j => if j = i then 1 else 0

private lemma synthesis_unit {ι : Type} [Fintype ι] [DecidableEq ι]
    (v : ι → E) (i : ι) :
    synthesis v (unitCoeff i) = v i := by
  change (∑ j, (if j = i then (1 : ℝ) else 0) • v j) = v i
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

private lemma directions_le {F : Finset E} {b : E} (hb : b ∈ F)
    {P : Submodule ℝ E} (h : ∀ x ∈ F, x - b ∈ P) :
    vectorSpan ℝ (F : Set E) ≤ P := by
  rw [vectorSpan_eq_span_vsub_set_right ℝ (show b ∈ (F : Set E) from hb)]
  apply Submodule.span_le.mpr
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

private lemma affineDim_card_bound {F : Finset E} {b : E} (hb : b ∈ F) :
    affineDim (F : Set E) + 1 ≤ F.card := by
  let T := F.erase b
  let v : T → E := fun x => x.1 - b
  let L := synthesis v
  have hr : vectorSpan ℝ (F : Set E) ≤ LinearMap.range L := by
    apply directions_le hb
    intro x hx
    by_cases hxb : x = b
    · subst x
      rw [sub_self]
      exact Submodule.zero_mem _
    · let i : T := ⟨x, Finset.mem_erase.mpr ⟨hxb, hx⟩⟩
      exact ⟨unitCoeff i, synthesis_unit v i⟩
  have hle := Submodule.finrank_mono hr
  change affineDim (F : Set E) ≤ Module.finrank ℝ (LinearMap.range L) at hle
  have hdim := LinearMap.finrank_range_add_finrank_ker L
  have hdom : Module.finrank ℝ (T → ℝ) = T.card := by
    simp
  rw [hdom] at hdim
  have hT : T.card = F.card - 1 := Finset.card_erase_of_mem hb
  have hpos : 0 < F.card := Finset.card_pos.mpr ⟨b, hb⟩
  omega

private lemma tile_of_coordinates {F : Finset E} {b : E}
    (hb : b ∈ F) (hdim : 3 ≤ affineDim (F : Set E))
    (L : (Fin 3 → ℝ) →ₗ[ℝ] E)
    (w : (Fin 3 → ℝ) →ₗ[ℝ] ℝ)
    (e : Fin 5 → (Fin 3 → ℝ))
    (hS : F.image (· - b) = Finset.univ.image (fun i => L (e i)))
    (hw : ∀ i : Fin 5, w (e i) = (i.val : ℝ)) :
    TilesAddGroup (F.image (· - b)) (diffGroup (F : Set E)) := by
  let S := F.image (· - b)
  let Γ := diffGroup (F : Set E)
  have hrep : ∀ s ∈ S, ∃ i : Fin 5, L (e i) = s := by
    intro s hs
    change s ∈ F.image (· - b) at hs
    rw [hS] at hs
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hs
    exact ⟨i, hi⟩
  have hmem : ∀ i : Fin 5, L (e i) ∈ S := by
    intro i
    change L (e i) ∈ F.image (· - b)
    rw [hS]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hr : vectorSpan ℝ (F : Set E) ≤ LinearMap.range L := by
    apply directions_le hb
    intro x hx
    obtain ⟨i, hi⟩ := hrep (x - b) (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    exact ⟨e i, hi⟩
  have hle := Submodule.finrank_mono hr
  change affineDim (F : Set E) ≤ Module.finrank ℝ (LinearMap.range L) at hle
  have hdimL := LinearMap.finrank_range_add_finrank_ker L
  have hdom : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by simp
  rw [hdom] at hdimL
  have hk : LinearMap.ker L = ⊥ := by
    apply Submodule.finrank_eq_zero.mp
    omega
  have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp hk
  let H : AddSubgroup E :=
    { carrier := {x | ∃ v : Fin 3 → ℝ, L v = x ∧ ∃ n : ℤ, w v = (n : ℝ)}
      zero_mem' := by
        exact ⟨0, map_zero L, 0, by simp⟩
      add_mem' := by
        rintro x y ⟨v, hv, n, hn⟩ ⟨u, hu, m, hm⟩
        refine ⟨v + u, by rw [map_add, hv, hu], n + m, ?_⟩
        rw [map_add, hn, hm, Int.cast_add]
      neg_mem' := by
        rintro x ⟨v, hv, n, hn⟩
        refine ⟨-v, by rw [map_neg, hv], -n, ?_⟩
        rw [map_neg, hn, Int.cast_neg] }
  have hSH : ∀ s ∈ S, s ∈ H := by
    intro s hs
    obtain ⟨i, hi⟩ := hrep s hs
    exact ⟨e i, hi, (i.val : ℤ), by simpa using hw i⟩
  have hΓH : Γ ≤ H := by
    change AddSubgroup.closure _ ≤ H
    intro t ht
    induction ht using AddSubgroup.closure_induction with
    | mem t ht =>
      obtain ⟨x, hx, y, hy, rfl⟩ := ht
      rw [show x - y = (x - b) - (y - b) by abel]
      exact H.sub_mem
        (hSH _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
        (hSH _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩))
    | zero => exact H.zero_mem
    | add x y _ _ hx hy => exact H.add_mem hx hy
    | neg x _ hx => exact H.neg_mem hx
  have hSΓ : ∀ s ∈ S, s ∈ Γ := by
    intro s hs
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
    exact AddSubgroup.subset_closure ⟨x, hx, b, hb, rfl⟩
  let B : Set E :=
    {x | x ∈ Γ ∧ ∃ u : Fin 3 → ℝ, L u = x ∧ ∃ m : ℤ, w u = 5 * (m : ℝ)}
  refine ⟨hSΓ, B, fun _ hx => hx.1, ?_⟩
  intro γ hγ
  obtain ⟨v, hv, n, hn⟩ :
      ∃ v : Fin 3 → ℝ, L v = γ ∧ ∃ n : ℤ, w v = (n : ℝ) :=
    hΓH hγ
  let i : Fin 5 := ⟨(n % 5).toNat, by omega⟩
  have hi : (i.val : ℤ) = n % 5 := by
    dsimp [i]
    omega
  have hB : γ - L (e i) ∈ B := by
    refine ⟨Γ.sub_mem hγ (hSΓ _ (hmem i)), v - e i, ?_, n / 5, ?_⟩
    · rw [map_sub, hv]
    · rw [map_sub, hn, hw]
      have h : n - (i.val : ℤ) = 5 * (n / 5) := by omega
      exact_mod_cast h
  refine ⟨(L (e i), γ - L (e i)), ⟨hmem i, hB, by dsimp; abel⟩, ?_⟩
  rintro ⟨x, y⟩ ⟨hx, ⟨_, u, hu, m, hm⟩, hxy⟩
  change x + y = γ at hxy
  change L u = y at hu
  obtain ⟨j, hj⟩ := hrep x hx
  have hvu : e j + u = v := by
    apply hinj
    rw [map_add, hj, hu, hv, hxy]
  have hreal : (j.val : ℝ) + 5 * (m : ℝ) = (n : ℝ) := by
    rw [← hw j, ← hm, ← map_add, hvu, hn]
  have hint : (j.val : ℤ) + 5 * m = n := by
    exact_mod_cast hreal
  have hji : j = i := by
    apply Fin.ext
    omega
  subst j
  apply Prod.ext
  · exact hj.symm
  · change y = γ - L (e i)
    rw [hj, ← hxy]
    abel

private lemma tile_ordered {F : Finset E} {b : E}
    (hb : b ∈ F) (hdim : 3 ≤ affineDim (F : Set E))
    (L : (Fin 3 → ℝ) →ₗ[ℝ] E)
    (w : (Fin 3 → ℝ) →ₗ[ℝ] ℝ)
    (r s t u : Fin 3 → ℝ)
    (hS : F.image (· - b) = {0, L r, L s, L t, L u})
    (hr : w r = 1) (hs : w s = 2) (ht : w t = 3) (hu : w u = 4) :
    TilesAddGroup (F.image (· - b)) (diffGroup (F : Set E)) := by
  apply tile_of_coordinates hb hdim L w ![0, r, s, t, u]
  · have hall : (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} := by
      decide
    rw [hS, hall]
    simp only [Finset.image_insert, Finset.image_singleton]
    change ({0, L r, L s, L t, L u} : Finset E) = {L 0, L r, L s, L t, L u}
    rw [map_zero]
  · intro i
    have hall : ∀ j : Fin 5, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by
      decide
    rcases hall i with rfl | rfl | rfl | rfl | rfl
    · change w 0 = ((0 : ℕ) : ℝ)
      simp
    · change w r = ((1 : ℕ) : ℝ)
      simpa using hr
    · change w s = ((2 : ℕ) : ℝ)
      simpa using hs
    · change w t = ((3 : ℕ) : ℝ)
      simpa using ht
    · change w u = ((4 : ℕ) : ℝ)
      simpa using hu

private lemma tile_two_shapes {F : Finset E} {a b q u t : E}
    (hb : b ∈ F) (hdim : 3 ≤ affineDim (F : Set E))
    (hF : F = {b, a, q, u, t})
    (hrel : q - b = (a - b) + (a - b) ∨ q - b = (a - b) + (u - b)) :
    TilesAddGroup (F.image (· - b)) (diffGroup (F : Set E)) := by
  let v : Fin 3 → E := ![a - b, u - b, t - b]
  let L := synthesis v
  let r : Fin 3 → ℝ := unitCoeff (0 : Fin 3)
  let s : Fin 3 → ℝ := unitCoeff (1 : Fin 3)
  let z : Fin 3 → ℝ := unitCoeff (2 : Fin 3)
  have hr : L r = a - b := synthesis_unit v 0
  have hs : L s = u - b := synthesis_unit v 1
  have hz : L z = t - b := synthesis_unit v 2
  have him : F.image (· - b) = {0, a - b, q - b, u - b, t - b} := by
    rw [hF]
    simp only [Finset.image_insert, Finset.image_singleton, sub_self]
  rcases hrel with hrel | hrel
  · let c : Fin 3 → ℝ := ![1, 3, 4]
    let w := synthesis c
    have hwr : w r = 1 := synthesis_unit c 0
    have hws : w s = 3 := synthesis_unit c 1
    have hwz : w z = 4 := synthesis_unit c 2
    refine tile_ordered hb hdim L w r (r + r) s z ?_ hwr ?_ hws hwz
    · rw [him, map_add, hr, hs, hz, hrel]
    · rw [map_add, hwr]
      norm_num
  · let c : Fin 3 → ℝ := ![1, 2, 4]
    let w := synthesis c
    have hwr : w r = 1 := synthesis_unit c 0
    have hws : w s = 2 := synthesis_unit c 1
    have hwz : w z = 4 := synthesis_unit c 2
    refine tile_ordered hb hdim L w r s (r + s) z ?_ hwr hws ?_ hwz
    · rw [him, map_add, hr, hs, hz, hrel]
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    · rw [map_add, hwr, hws]
      norm_num

private lemma tile_relation {F : Finset E} {a b c q : E}
    (hcard : F.card = 5) (hdim : 3 ≤ affineDim (F : Set E))
    (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F) (hq : q ∈ F)
    (hab : a ≠ b) (hqb : q ≠ b) (hqa : q ≠ a)
    (hcb : c ≠ b) (hcq : c ≠ q)
    (hrel : q - b = (a - b) + (c - b)) :
    TilesAddGroup (F.image (· - b)) (diffGroup (F : Set E)) := by
  have ha' : a ∈ F.erase b := Finset.mem_erase.mpr ⟨hab, ha⟩
  have hq' : q ∈ (F.erase b).erase a :=
    Finset.mem_erase.mpr ⟨hqa, Finset.mem_erase.mpr ⟨hqb, hq⟩⟩
  let T := ((F.erase b).erase a).erase q
  have hT : T.card = 2 := by
    dsimp [T]
    rw [Finset.card_erase_of_mem hq', Finset.card_erase_of_mem ha',
      Finset.card_erase_of_mem hb, hcard]
  obtain ⟨u, t, _, hut⟩ := Finset.card_eq_two.mp hT
  have hfull : F = insert b (insert a (insert q T)) := by
    dsimp [T]
    rw [Finset.insert_erase hq', Finset.insert_erase ha', Finset.insert_erase hb]
  rw [hut] at hfull
  by_cases hca : c = a
  · subst c
    exact tile_two_shapes hb hdim hfull (Or.inl hrel)
  have hcT : c ∈ T :=
    Finset.mem_erase.mpr ⟨hcq, Finset.mem_erase.mpr
      ⟨hca, Finset.mem_erase.mpr ⟨hcb, hc⟩⟩⟩
  rw [hut] at hcT
  simp only [Finset.mem_insert, Finset.mem_singleton] at hcT
  rcases hcT with hcu | hct
  · subst c
    exact tile_two_shapes hb hdim hfull (Or.inr hrel)
  · subst c
    have hfull' : F = {b, a, q, t, u} := by
      rw [hfull]
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    exact tile_two_shapes hb hdim hfull' (Or.inr hrel)

private lemma tile_repeated_difference {F : Finset E}
    (hcard : F.card = 5) (hdim : 3 ≤ affineDim (F : Set E))
    (h : ¬ HasDistinctNonzeroDiffs F) :
    ∃ b ∈ F, TilesAddGroup (F.image (· - b)) (diffGroup (F : Set E)) := by
  have hex : ∃ a ∈ F, ∃ b ∈ F, ∃ q ∈ F, ∃ c ∈ F,
      a ≠ b ∧ a - b = q - c ∧ ¬ (a = q ∧ b = c) := by
    by_contra hn
    apply h
    intro a ha b hb q hq c hc hab he
    by_contra hne
    exact hn ⟨a, ha, b, hb, q, hq, c, hc, hab, he, hne⟩
  obtain ⟨a, ha, b, hb, q, hq, c, hc, hab, he, hne⟩ := hex
  have haq : a ≠ q := by
    intro e
    apply hne
    refine ⟨e, ?_⟩
    rw [← e] at he
    simpa using congrArg (fun x : E => a - x) he
  have hbc : b ≠ c := by
    intro e
    apply hne
    refine ⟨?_, e⟩
    rw [← e] at he
    simpa using congrArg (fun x : E => x + b) he
  have hqc : q ≠ c := by
    intro e
    apply hab
    apply sub_eq_zero.mp
    rw [he, e, sub_self]
  by_cases hqb : q = b
  · subst q
    have hac : a ≠ c := by
      intro e
      subst c
      apply hab
      have hzero : (2 : ℝ) • (a - b) = 0 := by
        rw [two_smul]
        calc
          a - b + (a - b) = b - a + (a - b) :=
            congrArg (fun x : E => x + (a - b)) he
          _ = 0 := by abel
      exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_left (by norm_num))
    have hrel : c - a = (b - a) + (b - a) := by
      calc
        c - a = -(b - c) - (a - b) := by abel
        _ = (b - a) + (b - a) := by rw [← he]; abel
    exact ⟨a, ha, tile_relation hcard hdim hb ha hb hc
      hab.symm hac.symm hbc.symm hab.symm hbc hrel⟩
  · have hrel : q - b = (a - b) + (c - b) := by
      rw [he]
      abel
    exact ⟨b, hb, tile_relation hcard hdim ha hb hc hq
      hab hqb haq.symm hbc.symm hqc.symm hrel⟩

end Coordinates

section Reduction

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

private lemma finite_terminal {α : Type} [DecidableEq α]
    (R : α → α → Prop)
    (htrans : ∀ a b c, R a b → R b c → R a c)
    (F : Finset α) (hF : F.Nonempty) :
    ∃ a ∈ F, ∀ b ∈ F, R a b → R b a := by
  induction F using Finset.induction_on with
  | empty =>
    simp at hF
  | insert a s _ ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨b, hb, hmin⟩ := ih hs
      by_cases hba : R b a
      · refine ⟨a, Finset.mem_insert_self _ _, ?_⟩
        intro c hc hac
        rcases Finset.mem_insert.mp hc with rfl | hc
        · exact hac
        · exact htrans _ _ _ (hmin c hc (htrans _ _ _ hba hac)) hba
      · refine ⟨b, Finset.mem_insert_of_mem hb, ?_⟩
        intro c hc hbc
        rcases Finset.mem_insert.mp hc with rfl | hc
        · exact (hba hbc).elim
        · exact hmin c hc hbc
    · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst s
      refine ⟨a, by simp, ?_⟩
      intro b hb hab
      simp at hb
      subst b
      exact hab

private def reaches (K : Set E) (z a b : E) : Prop :=
  ∃ t : ℝ, 0 < t ∧ z + t • (a - b) ∈ K

private lemma reaches_trans {K : Set E} (hK : Convex ℝ K) (z : E) :
    ∀ a b c, reaches K z a b → reaches K z b c → reaches K z a c := by
  rintro a b c ⟨s, hs, h₁⟩ ⟨t, ht, h₂⟩
  let x := t / (s + t)
  let y := s / (s + t)
  have hx : 0 < x := div_pos ht (add_pos hs ht)
  have hy : 0 < y := div_pos hs (add_pos hs ht)
  have hxy : x + y = 1 := by
    dsimp [x, y]
    rw [← add_div, add_comm t s, div_self (ne_of_gt (add_pos hs ht))]
  have he : x * s = y * t := by
    dsimp [x, y]
    ring
  have hm := hK h₁ h₂ hx.le hy.le hxy
  refine ⟨x * s, mul_pos hx hs, ?_⟩
  rw [smul_add, smul_add, smul_smul, smul_smul, ← he,
    add_add_add_comm, ← add_smul, hxy, one_smul, ← smul_add,
    sub_add_sub_cancel] at hm
  exact hm

private lemma combo_interior_right {K : Set E} (hK : Convex ℝ K)
    {x y : E} (hx : x ∈ K) (hy : y ∈ interior K)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : a + b = 1) :
    a • x + b • y ∈ interior K := by
  let f : E → E := fun z => b⁻¹ • (z - a • x)
  have hf : Continuous f := by
    dsimp [f]
    fun_prop
  have ho : IsOpen (f ⁻¹' interior K) := isOpen_interior.preimage hf
  have hsub : f ⁻¹' interior K ⊆ K := by
    intro z hz
    change f z ∈ interior K at hz
    have hm := hK hx (interior_subset hz) ha hb.le hab
    simpa [f, smul_smul, hb.ne'] using hm
  apply interior_maximal hsub ho
  change f (a • x + b • y) ∈ interior K
  simpa [f, smul_smul, hb.ne'] using hy

private lemma illuminate_back {K : Set E} (hK : Convex ℝ K)
    {z w u : E} (hback : ∃ t : ℝ, 0 < t ∧ z + t • (z - w) ∈ K)
    (hu : Illuminates K u w) :
    Illuminates K u z := by
  obtain ⟨t, ht, hpoint⟩ := hback
  obtain ⟨hne, s, hs, hint⟩ := hu
  let a := 1 / (1 + t)
  let b := t / (1 + t)
  have ha : 0 < a := div_pos one_pos (add_pos one_pos ht)
  have hb : 0 < b := div_pos ht (add_pos one_pos ht)
  have hab : a + b = 1 := by
    dsimp [a, b]
    rw [← add_div, div_self (ne_of_gt (add_pos one_pos ht))]
  have hat : a * t = b := by
    dsimp [a, b]
    ring
  have hm := combo_interior_right hK hpoint hint ha.le hb hab
  have hz : a • z + b • z = z := by
    rw [← add_smul, hab, one_smul]
  refine ⟨hne, b * s, mul_pos hb hs, ?_⟩
  rw [smul_add, smul_add, smul_smul, smul_smul, hat, smul_sub] at hm
  have he : a • z + (b • z - b • w) + (b • w + (b * s) • u) =
      z + (b * s) • u := by
    calc
      a • z + (b • z - b • w) + (b • w + (b * s) • u) =
          (a • z + b • z) + (b * s) • u := by abel
      _ = z + (b * s) • u := by rw [hz]
  rwa [he] at hm

private noncomputable def outputRow (F : Finset E) (z : E) : Finset E :=
  F.image (· + z)

private def hasPrivateOutput (F Y : Finset E) (z : E) : Prop :=
  ∃ x ∈ outputRow F z, ∀ w ∈ Y, w ≠ z → x ∉ outputRow F w

private lemma erase_without_private {K : Set E} (hK : IsConvexBody K)
    {F Y : Finset E} (hF : F.Nonempty)
    (hY : (Y : Set E) ⊆ frontier K) {z : E}
    (hno : ¬ hasPrivateOutput F Y z)
    (U : Finset E) (hU : IlluminatesSet K U (↑(Y.erase z) : Set E)) :
    IlluminatesSet K U (Y : Set E) := by
  obtain ⟨f, hf, hterminal⟩ :=
    finite_terminal (reaches K z) (reaches_trans hK.1 z) F hF
  have hex : ∃ w ∈ Y, w ≠ z ∧ f + z ∈ outputRow F w := by
    by_contra hn
    apply hno
    refine ⟨f + z, Finset.mem_image.mpr ⟨f, hf, rfl⟩, ?_⟩
    intro w hw hwz hx
    exact hn ⟨w, hw, hwz, hx⟩
  obtain ⟨w, hw, hwz, hx⟩ := hex
  obtain ⟨g, hg, he⟩ := Finset.mem_image.mp hx
  have hwK : w ∈ K := by
    have hwc : w ∈ closure K := (hY hw).1
    rwa [hK.2.1.isClosed.closure_eq] at hwc
  have hew : w = z + (f - g) := by
    calc
      w = (g + w) - g := by abel
      _ = z + (f - g) := by rw [he]; abel
  have hfg : reaches K z f g := by
    refine ⟨1, one_pos, ?_⟩
    rw [one_smul, ← hew]
    exact hwK
  have hgf := hterminal g hg hfg
  have hback : ∃ t : ℝ, 0 < t ∧ z + t • (z - w) ∈ K := by
    have hdiff : z - w = g - f := by rw [hew]; abel
    rw [hdiff]
    exact hgf
  intro y hy
  by_cases hyz : y = z
  · subst y
    obtain ⟨u, hu, hul⟩ := hU w (Finset.mem_erase.mpr ⟨hwz, hw⟩)
    exact ⟨u, hu, illuminate_back hK.1 hback hul⟩
  · exact hU y (Finset.mem_erase.mpr ⟨hyz, hy⟩)

private lemma reduce_outputs {K : Set E} (hK : IsConvexBody K)
    {F : Finset E} (hF : F.Nonempty) (Y : Finset E)
    (hY : (Y : Set E) ⊆ frontier K) :
    ∃ Z ⊆ Y, (∀ z ∈ Z, hasPrivateOutput F Z z) ∧
      ∀ U : Finset E, IlluminatesSet K U (Z : Set E) →
        IlluminatesSet K U (Y : Set E) := by
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    by_cases h : ∀ z ∈ Y, hasPrivateOutput F Y z
    · exact ⟨Y, Finset.Subset.refl _, h, fun _ hu => hu⟩
    · obtain ⟨z, hz⟩ := not_forall.mp h
      obtain ⟨hz, hno⟩ := not_imp.mp hz
      have hsub : Y.erase z ⊆ Y := Finset.erase_subset _ _
      have hY' : (↑(Y.erase z) : Set E) ⊆ frontier K := by
        intro y hy
        exact hY (hsub hy)
      obtain ⟨Z, hZ, hp, ht⟩ :=
        ih (Y.erase z) (Finset.erase_ssubset hz) hY'
      refine ⟨Z, fun _ hx => hsub (hZ hx), hp, ?_⟩
      intro U hU
      exact erase_without_private hK hF hY hno U (ht U hU)

end Reduction

section Hypergraph

private lemma finite_transversal (hHY : HenningYeoLinear4Uniform)
    {α : Type} [DecidableEq α] (V Z : Finset α) (R : α → Finset α)
    (hR : ∀ z ∈ Z, R z ⊆ V ∧ (R z).card = 4)
    (hlin : ∀ z ∈ Z, ∀ w ∈ Z, z ≠ w →
      ∀ x ∈ R z, x ∈ R w → ∀ y ∈ R z, y ∈ R w → x = y) :
    ∃ X : Finset α, (∀ z ∈ Z, (X ∩ R z).Nonempty) ∧
      5 * X.card ≤ V.card + Z.card := by
  let e : (↥V) ≃ Fin V.card := Fintype.equivFinOfCardEq (by simp)
  let g : Fin V.card → α := fun i => (e.symm i).1
  have hg : Function.Injective g := by
    intro i j hij
    apply e.symm.injective
    exact Subtype.ext hij
  let code : α → Finset (Fin V.card) :=
    fun z => Finset.univ.filter (fun i => g i ∈ R z)
  have hcode : ∀ z i, i ∈ code z ↔ g i ∈ R z := by
    intro z i
    simp [code]
  have hdecode : ∀ z ∈ Z, (code z).image g = R z := by
    intro z hz
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact (hcode z i).mp hi
    · intro hx
      let a : V := ⟨x, (hR z hz).1 hx⟩
      have he : g (e a) = x := by
        simp [g, a]
      refine Finset.mem_image.mpr ⟨e a, (hcode _ _).mpr ?_, he⟩
      rwa [he]
  have hunif : ∀ A ∈ Z.image code, A ⊆ Finset.univ ∧ A.card = 4 := by
    intro A hA
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hA
    refine ⟨Finset.subset_univ _, ?_⟩
    calc
      (code z).card = ((code z).image g).card :=
        (Finset.card_image_of_injective _ hg).symm
      _ = (R z).card := by rw [hdecode z hz]
      _ = 4 := (hR z hz).2
  have hlinear : ∀ A ∈ Z.image code, ∀ B ∈ Z.image code,
      A ≠ B → (A ∩ B).card ≤ 1 := by
    intro A hA B hB hne
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hB
    have hzw : z ≠ w := fun h => hne (congrArg code h)
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨hiz, hiw⟩ := Finset.mem_inter.mp hi
    obtain ⟨hjz, hjw⟩ := Finset.mem_inter.mp hj
    apply hg
    exact hlin z hz w hw hzw (g i) ((hcode _ _).mp hiz)
      ((hcode _ _).mp hiw) (g j) ((hcode _ _).mp hjz) ((hcode _ _).mp hjw)
  obtain ⟨T, _, hhit, hsize⟩ :=
    hHY V.card Finset.univ (Z.image code) hunif hlinear
  refine ⟨T.image g, ?_, ?_⟩
  · intro z hz
    obtain ⟨i, hi⟩ := hhit (code z) (Finset.mem_image.mpr ⟨z, hz, rfl⟩)
    obtain ⟨hiT, hiz⟩ := Finset.mem_inter.mp hi
    exact ⟨g i, Finset.mem_inter.mpr
      ⟨Finset.mem_image.mpr ⟨i, hiT, rfl⟩, (hcode _ _).mp hiz⟩⟩
  · have hT : (T.image g).card ≤ T.card := Finset.card_image_le
    have hE : (Z.image code).card ≤ Z.card := Finset.card_image_le
    rw [Finset.card_univ, Fintype.card_fin] at hsize
    omega

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

private lemma rows_linear {F : Finset E} (hF : HasDistinctNonzeroDiffs F)
    {z w : E} (hzw : z ≠ w)
    {x y : E} (hxz : x ∈ outputRow F z) (hxw : x ∈ outputRow F w)
    (hyz : y ∈ outputRow F z) (hyw : y ∈ outputRow F w) :
    x = y := by
  obtain ⟨a, ha, hax⟩ := Finset.mem_image.mp hxz
  obtain ⟨b, hb, hbx⟩ := Finset.mem_image.mp hxw
  obtain ⟨c, hc, hcy⟩ := Finset.mem_image.mp hyz
  obtain ⟨q, hq, hqy⟩ := Finset.mem_image.mp hyw
  by_contra hxy
  have hac : a ≠ c := by
    intro e
    apply hxy
    rw [← hax, ← hcy, e]
  have he : a - c = b - q := by
    calc
      a - c = (a + z) - (c + z) := by abel
      _ = x - y := by rw [hax, hcy]
      _ = (b + w) - (q + w) := by rw [hbx, hqy]
      _ = b - q := by abel
  obtain ⟨hab, _⟩ := hF a ha c hc b hb q hq hac he
  subst b
  exact hzw (add_left_cancel (hax.trans hbx.symm))

private lemma row_subset_sum {F Z : Finset E} {z : E} (hz : z ∈ Z) :
    outputRow F z ⊆ F + Z := by
  intro x hx
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_add.mpr ⟨f, hf, z, hz, rfl⟩

private lemma private_transversal (hHY : HenningYeoLinear4Uniform)
    {F Z : Finset E} (hcard : F.card = 5)
    (hdiff : HasDistinctNonzeroDiffs F)
    (hpriv : ∀ z ∈ Z, hasPrivateOutput F Z z) :
    ∃ X : Finset E, (∀ z ∈ Z, (X ∩ outputRow F z).Nonempty) ∧
      5 * X.card ≤ (F + Z).card := by
  have hex : ∀ z : E, ∃ x : E, z ∈ Z →
      x ∈ outputRow F z ∧ ∀ w ∈ Z, w ≠ z → x ∉ outputRow F w := by
    intro z
    by_cases hz : z ∈ Z
    · obtain ⟨x, hx, hp⟩ := hpriv z hz
      exact ⟨x, fun _ => ⟨hx, hp⟩⟩
    · exact ⟨0, fun h => (hz h).elim⟩
  choose p hp using hex
  let P := Z.image p
  let V := (F + Z) \ P
  let R : E → Finset E := fun z => (outputRow F z).erase (p z)
  have hp_inj : Set.InjOn p (Z : Set E) := by
    intro z hz w hw he
    by_contra hzw
    have hm := (hp w hw).1
    rw [← he] at hm
    exact (hp z hz).2 w hw (fun h => hzw h.symm) hm
  have hPcard : P.card = Z.card := Finset.card_image_of_injOn hp_inj
  have hPsub : P ⊆ F + Z := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    exact row_subset_sum hz (hp z hz).1
  have hVcard : V.card + Z.card = (F + Z).card := by
    have hle := Finset.card_le_card hPsub
    dsimp [V]
    rw [Finset.card_sdiff_of_subset hPsub, ← hPcard]
    omega
  have hR : ∀ z ∈ Z, R z ⊆ V ∧ (R z).card = 4 := by
    intro z hz
    constructor
    · intro x hx
      obtain ⟨hne, hrow⟩ := Finset.mem_erase.mp hx
      apply Finset.mem_sdiff.mpr
      refine ⟨row_subset_sum hz hrow, ?_⟩
      intro hxP
      obtain ⟨w, hw, he⟩ := Finset.mem_image.mp hxP
      by_cases hwz : w = z
      · subst w
        exact hne he.symm
      · rw [← he] at hrow
        exact (hp w hw).2 z hz (fun h => hwz h.symm) hrow
    · have hrow : (outputRow F z).card = 5 := by
        unfold outputRow
        rw [Finset.card_image_of_injective _ (show Function.Injective
          (fun f : E => f + z) from fun _ _ h => add_right_cancel h), hcard]
      dsimp [R]
      rw [Finset.card_erase_of_mem (hp z hz).1, hrow]
  have hlin : ∀ z ∈ Z, ∀ w ∈ Z, z ≠ w →
      ∀ x ∈ R z, x ∈ R w → ∀ y ∈ R z, y ∈ R w → x = y := by
    intro z _ w _ hzw x hxz hxw y hyz hyw
    exact rows_linear hdiff hzw
      (Finset.mem_erase.mp hxz).2 (Finset.mem_erase.mp hxw).2
      (Finset.mem_erase.mp hyz).2 (Finset.mem_erase.mp hyw).2
  obtain ⟨X, hhit, hsize⟩ := finite_transversal hHY V Z R hR hlin
  refine ⟨X, ?_, by omega⟩
  intro z hz
  obtain ⟨x, hx⟩ := hhit z hz
  obtain ⟨hxX, hxR⟩ := Finset.mem_inter.mp hx
  exact ⟨x, Finset.mem_inter.mpr ⟨hxX, (Finset.mem_erase.mp hxR).2⟩⟩

private lemma reflected_cover {K : Set E} {F Z X : Finset E}
    (hZ : (Z : Set E) ⊆ frontier K)
    (hrefl : SatisfiesReflection K F)
    (hhit : ∀ z ∈ Z, (X ∩ outputRow F z).Nonempty) :
    ∃ U : Finset E, U.card ≤ X.card ∧ IlluminatesSet K U (Z : Set E) := by
  obtain ⟨p, hp⟩ := hrefl
  refine ⟨X.image (p - ·), Finset.card_image_le, ?_⟩
  intro z hz
  obtain ⟨x, hx⟩ := hhit z hz
  obtain ⟨hxX, hxrow⟩ := Finset.mem_inter.mp hx
  obtain ⟨f, hf, he⟩ := Finset.mem_image.mp hxrow
  have hint : z + (p - x) ∈ interior K := by
    rw [← he, show z + (p - (f + z)) = p - f by abel]
    exact hp f hf
  have hn : p - x ≠ 0 := by
    intro hzero
    rw [hzero, add_zero] at hint
    exact (hZ hz).2 hint
  refine ⟨p - x, Finset.mem_image.mpr ⟨x, hxX, rfl⟩, hn, 1, one_pos, ?_⟩
  rwa [one_smul]

private lemma five_distinct_differences (hHY : HenningYeoLinear4Uniform)
    {K : Set E} (hK : IsConvexBody K) {Y F : Finset E}
    (hY : (Y : Set E) ⊆ frontier K)
    (hcard : F.card = 5) (hrefl : SatisfiesReflection K F)
    (hdiff : HasDistinctNonzeroDiffs F) :
    F.card * minLights K (Y : Set E) ≤ (F + Y).card := by
  have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨Z, hZY, hpriv, htransfer⟩ := reduce_outputs hK hFne Y hY
  obtain ⟨X, hhit, hsize⟩ := private_transversal hHY hcard hdiff hpriv
  have hZ : (Z : Set E) ⊆ frontier K := by
    intro z hz
    exact hY (hZY hz)
  obtain ⟨U, hUcard, hU⟩ := reflected_cover hZ hrefl hhit
  have hmin : minLights K (Y : Set E) ≤ X.card := by
    unfold minLights
    apply Nat.sInf_le
    exact ⟨U, hUcard, htransfer U hU⟩
  have hsum : F + Z ⊆ F + Y := by
    intro x hx
    obtain ⟨f, hf, z, hz, rfl⟩ := Finset.mem_add.mp hx
    exact Finset.mem_add.mpr ⟨f, hf, z, hZY hz, rfl⟩
  have hsumcard := Finset.card_le_card hsum
  rw [hcard]
  omega

end Hypergraph

/-- **Theorem 1.4(b):** For any finite `F ⊂ int(K)` with `|F| ≤ 5` satisfying the reflection
hypothesis in `K`, `|F + Y| ≥ |F| m(Y)`. Uses `HenningYeoLinear4Uniform`. -/
theorem theorem_1_4_b_proof (hHY : HenningYeoLinear4Uniform)
    {d : ℕ} (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {Y F : Finset (Fin d → ℝ)}
    (hY : (Y : Set (Fin d → ℝ)) ⊆ frontier K)
    (hF : (F : Set (Fin d → ℝ)) ⊆ interior K)
    (hcard : F.card ≤ 5) (hrefl : SatisfiesReflection K F) :
    F.card * minLights K (Y : Set (Fin d → ℝ)) ≤ (F + Y).card := by
  by_cases hplanar : affineDim (F : Set (Fin d → ℝ)) ≤ 2
  · exact theorem_1_4_a_planar_proof hd hK hY hF hplanar (by omega)
  by_cases hne : F.Nonempty
  · obtain ⟨b, hb⟩ := hne
    by_cases hind : affineDim (F : Set (Fin d → ℝ)) + 1 = F.card
    · exact lemma_5_1_a hd hK hY hF hb hrefl (lemma_5_1_c_affInd hb hind)
    have hbound := affineDim_card_bound hb
    have hdim : 3 ≤ affineDim (F : Set (Fin d → ℝ)) := by omega
    have hfive : F.card = 5 := by omega
    by_cases hdiff : HasDistinctNonzeroDiffs F
    · exact five_distinct_differences hHY hK hY hfive hrefl hdiff
    · obtain ⟨f₀, hf₀, htile⟩ := tile_repeated_difference hfive hdim hdiff
      exact lemma_5_1_a hd hK hY hF hf₀ hrefl htile
  · have hempty := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hempty, Finset.card_empty, zero_mul]
    exact Nat.zero_le _

end LatticeVolumesIllumination.Sec5
