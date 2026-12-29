-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LatticeVolumesIllumination.Defs
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic

/-!
# Section 5.1 (Standalone Hexagon Bound): `|F + Z| ≥ 18`

Proves the standalone planar bound from Theorem 1.4(a): for any six points `F ⊂ ℝ²` and the
six vertices `Z` of a convex hexagon, `|F + Z| ≥ 18`.
-/

open Set Finset
open scoped Pointwise Classical

@[expose] public section

namespace LatticeVolumesIllumination.Sec5

private abbrev Plane := Fin 2 → ℝ

private def IsHex (Z : Finset Plane) : Prop :=
  (Z : Set Plane) = (convexHull ℝ (Z : Set Plane)).extremePoints ℝ

private def NoAP (S : Finset Plane) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + z = y + y → x = y

private noncomputable def diffFiber (S : Finset Plane) (v : Plane) : Finset Plane :=
  S.filter fun x => x - v ∈ S

private noncomputable def diffMult (S : Finset Plane) (v : Plane) : ℕ :=
  (diffFiber S v).card

private noncomputable def sumFiber (A B : Finset Plane) (x : Plane) : Finset Plane :=
  A.filter fun a => x - a ∈ B

private noncomputable def sumMult (A B : Finset Plane) (x : Plane) : ℕ :=
  (sumFiber A B x).card

private noncomputable def energy (A B : Finset Plane) : ℕ :=
  ∑ x ∈ A + B, sumMult A B x ^ 2

private lemma mem_diffFiber {S : Finset Plane} {v x : Plane} :
    x ∈ diffFiber S v ↔ x ∈ S ∧ x - v ∈ S := by
  simp [diffFiber]

private lemma mem_sumFiber {A B : Finset Plane} {x a : Plane} :
    a ∈ sumFiber A B x ↔ a ∈ A ∧ x - a ∈ B := by
  simp [sumFiber]

private lemma diffMult_zero (S : Finset Plane) :
    diffMult S 0 = S.card := by
  simp [diffMult, diffFiber]

private lemma diffMult_le (S : Finset Plane) (v : Plane) :
    diffMult S v ≤ S.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

private lemma sumMult_le_left (A B : Finset Plane) (x : Plane) :
    sumMult A B x ≤ A.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

private lemma sumMult_pos {A B : Finset Plane} {x : Plane}
    (hx : x ∈ A + B) : 0 < sumMult A B x := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
  apply Finset.card_pos.mpr
  exact ⟨a, mem_sumFiber.mpr ⟨ha, by simpa using hb⟩⟩

private lemma diffMult_pos {S : Finset Plane} {v : Plane}
    (hv : v ∈ S - S) : 0 < diffMult S v := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.mp hv
  apply Finset.card_pos.mpr
  exact ⟨a, mem_diffFiber.mpr ⟨ha, by simpa using hb⟩⟩

private lemma diffMult_eq_zero {S : Finset Plane} {v : Plane}
    (hv : v ∉ S - S) : diffMult S v = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨hx₁, hx₂⟩ := mem_diffFiber.mp hx
  exact hv (Finset.mem_sub.mpr ⟨x, hx₁, x - v, hx₂, by abel⟩)

private lemma sumMult_eq_zero {A B : Finset Plane} {x : Plane}
    (hx : x ∉ A + B) : sumMult A B x = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨ha₁, ha₂⟩ := mem_sumFiber.mp ha
  exact hx (Finset.mem_add.mpr ⟨a, ha₁, x - a, ha₂, by abel⟩)

private lemma card_eq_sum_fiber {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β)
    (hf : ∀ a ∈ s, f a ∈ t) :
    s.card = ∑ b ∈ t, (s.filter fun a => f a = b).card := by
  classical
  calc
    s.card = ∑ a ∈ s, ∑ b ∈ t, if f a = b then 1 else 0 := by
      have h : ∀ a ∈ s, (∑ b ∈ t, if f a = b then 1 else 0 : ℕ) = 1 := by
        intro a ha
        rw [Finset.sum_ite_eq, if_pos (hf a ha)]
      rw [Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul, mul_one]
    _ = ∑ b ∈ t, (s.filter fun a => f a = b).card := by
      rw [Finset.sum_comm]
      simp only [Finset.card_filter]

private lemma weighted_fibers {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β)
    (hf : ∀ a ∈ s, f a ∈ t) (g : β → ℕ) :
    (∑ b ∈ t, (s.filter fun a => f a = b).card * g b) =
      ∑ a ∈ s, g (f a) := by
  classical
  calc
    _ = ∑ b ∈ t, ∑ a ∈ s, if f a = b then g b else 0 := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [← Finset.sum_filter]
      simp
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a ha
      simp [hf a ha]

private lemma sum_pair_fiber (A B : Finset Plane) (x : Plane) :
    ((A ×ˢ B).filter fun p => p.1 + p.2 = x).card = sumMult A B x := by
  unfold sumMult
  apply Finset.card_bij (fun p _ => p.1)
  · intro p hp
    obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
    exact mem_sumFiber.mpr ⟨ha, by rw [← he]; simpa using hb⟩
  · intro p hp q hq he
    obtain ⟨_, hp'⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, hq'⟩ := Finset.mem_filter.mp hq
    apply Prod.ext he
    exact add_left_cancel ((congrArg (fun a => a + p.2) he.symm).trans
      (hp'.trans hq'.symm))
  · intro a ha
    obtain ⟨ha, hb⟩ := mem_sumFiber.mp ha
    exact ⟨(a, x - a), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨ha, hb⟩, by dsimp; abel⟩, rfl⟩

private lemma diff_pair_fiber (S : Finset Plane) (v : Plane) :
    ((S ×ˢ S).filter fun p => p.1 - p.2 = v).card = diffMult S v := by
  unfold diffMult
  apply Finset.card_bij (fun p _ => p.1)
  · intro p hp
    obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
    exact mem_diffFiber.mpr ⟨ha, by rw [← he]; simpa using hb⟩
  · intro p hp q hq he
    obtain ⟨_, hp'⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, hq'⟩ := Finset.mem_filter.mp hq
    apply Prod.ext he
    have h : p.1 - p.2 = p.1 - q.2 := by rw [hp', he, hq']
    exact sub_right_inj.mp h
  · intro a ha
    obtain ⟨ha, hb⟩ := mem_diffFiber.mp ha
    exact ⟨(a, a - v), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨ha, hb⟩, by dsimp; abel⟩, rfl⟩

private lemma sum_sumMult (A B : Finset Plane) :
    (∑ x ∈ A + B, sumMult A B x) = A.card * B.card := by
  have h := card_eq_sum_fiber (A ×ˢ B) (A + B) (fun p => p.1 + p.2)
    (by
      intro p hp
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
      exact Finset.mem_add.mpr ⟨_, ha, _, hb, rfl⟩)
  simpa only [Finset.card_product, sum_pair_fiber] using h.symm

private lemma sum_diffMult_on (S D : Finset Plane) (hD : S - S ⊆ D) :
    (∑ v ∈ D, diffMult S v) = S.card * S.card := by
  have h := card_eq_sum_fiber (S ×ˢ S) D (fun p => p.1 - p.2)
    (by
      intro p hp
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
      exact hD (Finset.mem_sub.mpr ⟨_, ha, _, hb, rfl⟩))
  simpa only [Finset.card_product, diff_pair_fiber] using h.symm

private lemma weighted_diffMult (S D : Finset Plane) (hD : S - S ⊆ D)
    (g : Plane → ℕ) :
    (∑ v ∈ D, diffMult S v * g v) =
      ∑ a ∈ S, ∑ b ∈ S, g (a - b) := by
  have h := weighted_fibers (S ×ˢ S) D (fun p => p.1 - p.2)
    (by
      intro p hp
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
      exact hD (Finset.mem_sub.mpr ⟨_, ha, _, hb, rfl⟩)) g
  simpa only [diff_pair_fiber, Finset.sum_product] using h

private lemma weighted_sumMult (A B : Finset Plane) (g : Plane → ℕ) :
    (∑ x ∈ A + B, sumMult A B x * g x) =
      ∑ a ∈ A, ∑ b ∈ B, g (a + b) := by
  have h := weighted_fibers (A ×ˢ B) (A + B) (fun p => p.1 + p.2)
    (by
      intro p hp
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
      exact Finset.mem_add.mpr ⟨_, ha, _, hb, rfl⟩) g
  simpa only [sum_pair_fiber, Finset.sum_product] using h

private lemma energy_eq_diff (A B D : Finset Plane) (hD : A - A ⊆ D) :
    energy A B = ∑ v ∈ D, diffMult A v * diffMult B v := by
  unfold energy
  simp only [sq]
  rw [weighted_sumMult, weighted_diffMult A D hD]
  apply Finset.sum_congr rfl
  intro a ha
  unfold sumMult sumFiber diffMult diffFiber
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c hc
  have hbij :
      (∑ b ∈ B, if a + b - c ∈ B then 1 else 0 : ℕ) =
        ∑ b ∈ B, if b - (a - c) ∈ B then 1 else 0 := by
    rw [← Finset.card_filter, ← Finset.card_filter]
    apply Finset.card_bij (fun b _ => a + b - c)
    · intro y hy
      obtain ⟨hy, hy'⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hy', by
        rw [show a + y - c - (a - c) = y by abel]
        exact hy⟩
    · intro y hy z hz hyz
      exact add_left_cancel (sub_left_inj.mp hyz)
    · intro y hy
      obtain ⟨hy, hy'⟩ := Finset.mem_filter.mp hy
      refine ⟨y - (a - c), Finset.mem_filter.mpr ⟨hy', ?_⟩, by abel⟩
      rw [show a + (y - (a - c)) - c = y by abel]
      exact hy
  exact hbij

private lemma energy_eq_self (S D : Finset Plane) (hD : S - S ⊆ D) :
    energy S S = ∑ v ∈ D, diffMult S v ^ 2 := by
  simpa only [sq] using energy_eq_diff S S D hD

private lemma hex_exposing {Z : Finset Plane} (hhex : IsHex Z)
    {z : Plane} (hz : z ∈ Z) :
    ∃ l : Plane →L[ℝ] ℝ, ∀ w ∈ Z, w ≠ z → l w < l z := by
  let T : Set Plane := ↑(Z.erase z)
  have hT : T ⊆ (Z : Set Plane) := by
    intro x hx
    exact (Finset.mem_erase.mp hx).2
  have hzT : z ∉ T := by simp [T]
  have hsep : z ∉ convexHull ℝ T := by
    intro h
    have heq : convexHull ℝ (Z : Set Plane) = convexHull ℝ T := by
      apply Set.Subset.antisymm
      · apply convexHull_min
        · intro x hx
          by_cases hzx : x = z
          · exact hzx.symm ▸ h
          · exact subset_convexHull ℝ T (Finset.mem_erase.mpr ⟨hzx, hx⟩)
        · exact convex_convexHull ℝ T
      · exact convexHull_mono hT
    have he : z ∈ (convexHull ℝ T).extremePoints ℝ := by
      rw [← heq, ← show (Z : Set Plane) =
        (convexHull ℝ (Z : Set Plane)).extremePoints ℝ from hhex]
      exact hz
    exact hzT (extremePoints_convexHull_subset he)
  have hc : IsCompact (convexHull ℝ T) :=
    (Z.erase z).finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  obtain ⟨l, r, hl, hr⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ T) hc.isClosed hsep
  refine ⟨l, ?_⟩
  intro w hw hne
  exact lt_trans (hl w (subset_convexHull ℝ T
    (Finset.mem_erase.mpr ⟨hne, hw⟩))) hr

private lemma hex_noAP {Z : Finset Plane} (hhex : IsHex Z) : NoAP Z := by
  intro x hx y hy z hz he
  by_contra hxy
  have hzy : z ≠ y := by
    intro h
    subst z
    exact hxy (add_right_cancel he)
  obtain ⟨l, hl⟩ := hex_exposing hhex hy
  have h₁ := hl x hx hxy
  have h₂ := hl z hz hzy
  have h₃ := congrArg l he
  simp only [map_add] at h₃
  linarith

private lemma private_output {F Z : Finset Plane} (hF : F.Nonempty)
    (hhex : IsHex Z) {z : Plane} (hz : z ∈ Z) :
    ∃ f ∈ F, sumMult F Z (f + z) = 1 := by
  obtain ⟨l, hl⟩ := hex_exposing hhex hz
  obtain ⟨f, hf, hmax⟩ := Finset.exists_max_image F l hF
  refine ⟨f, hf, ?_⟩
  unfold sumMult
  apply Finset.card_eq_one.mpr
  refine ⟨f, ?_⟩
  ext g
  rw [mem_sumFiber, Finset.mem_singleton]
  constructor
  · rintro ⟨hg, hw⟩
    by_contra hne
    have hwne : f + z - g ≠ z := by
      intro he
      apply hne
      have h := sub_eq_iff_eq_add.mp he
      exact (add_right_cancel (h.trans (add_comm z g))).symm
    have hlw := hl _ hw hwne
    have hgf := hmax g hg
    simp only [map_sub, map_add] at hlw
    linarith
  · rintro rfl
    exact ⟨hf, by simpa using hz⟩

private noncomputable def privateOutputs (F Z : Finset Plane) : Finset Plane :=
  (F + Z).filter fun x => sumMult F Z x = 1

private lemma private_outputs_ge {F Z : Finset Plane} (hF : F.Nonempty)
    (hhex : IsHex Z) :
    Z.card ≤ (privateOutputs F Z).card := by
  choose f hf hpriv using fun z : Z => private_output hF hhex z.property
  have hinj : Function.Injective (fun z : Z => f z + z.val) := by
    intro z w he
    change f z + z.val = f w + w.val at he
    have hcard : (sumFiber F Z (f z + z.val)).card = 1 := hpriv z
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
    have hz : f z ∈ sumFiber F Z (f z + z.val) :=
      mem_sumFiber.mpr ⟨hf z, by simpa using z.property⟩
    have hw : f w ∈ sumFiber F Z (f z + z.val) := by
      rw [he]
      exact mem_sumFiber.mpr ⟨hf w, by simpa using w.property⟩
    rw [ha, Finset.mem_singleton] at hz hw
    have hfw : f z = f w := hz.trans hw.symm
    apply Subtype.ext
    exact add_left_cancel (show f z + z.val = f z + w.val by
      calc
        _ = f w + w.val := he
        _ = _ := by rw [hfw])
  have hsub : (Finset.univ.image fun z : Z => f z + z.val) ⊆
      privateOutputs F Z := by
    intro x hx
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_add.mpr ⟨_, hf z, _, z.property, rfl⟩, hpriv z⟩
  have h := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj] at h
  simpa using h

private lemma mult_ineq (d : ℕ) :
    5 * d + (if d = 1 then 2 else 0) + (if d = 6 then 12 else 0) ≤
      d ^ 2 + 6 := by
  by_cases h₁ : d = 1
  · simp [h₁]
  by_cases h₆ : d = 6
  · simp [h₆]
  simp only [if_neg h₁, if_neg h₆, add_zero]
  by_cases h : d ≤ 2
  · interval_cases d <;> norm_num
  · have h₃ : 3 ≤ d := by omega
    nlinarith [Nat.mul_le_mul (show 2 ≤ d by omega) h₃]

private noncomputable def fullOutputs (F Z : Finset Plane) : Finset Plane :=
  (F + Z).filter fun x => sumMult F Z x = 6

private lemma collision_ineq {F Z : Finset Plane}
    (hF : F.card = 6) (hZ : Z.card = 6) (hhex : IsHex Z) :
    192 + 12 * (fullOutputs F Z).card ≤ energy F Z + 6 * (F + Z).card := by
  have hpriv := private_outputs_ge
    (Finset.card_pos.mp (show 0 < F.card by omega)) hhex
  have hs := Finset.sum_le_sum
    (s := F + Z) (fun x _ => mult_ineq (sumMult F Z x))
  have h₁ :
      (∑ x ∈ F + Z, if sumMult F Z x = 1 then 2 else 0 : ℕ) =
        2 * (privateOutputs F Z).card := by
    rw [← Finset.sum_filter]
    simp [privateOutputs, Nat.mul_comm]
  have h₆ :
      (∑ x ∈ F + Z, if sumMult F Z x = 6 then 12 else 0 : ℕ) =
        12 * (fullOutputs F Z).card := by
    rw [← Finset.sum_filter]
    simp [fullOutputs, Nat.mul_comm]
  simp only [Finset.sum_add_distrib] at hs
  rw [h₁, h₆, ← Finset.mul_sum, sum_sumMult, hF, hZ] at hs
  rw [Finset.sum_const, smul_eq_mul] at hs
  change 5 * (6 * 6) + 2 * (privateOutputs F Z).card +
    12 * (fullOutputs F Z).card ≤ energy F Z + (F + Z).card * 6 at hs
  omega

private lemma small_sum_energy {F Z : Finset Plane}
    (hF : F.card = 6) (hZ : Z.card = 6) (hhex : IsHex Z)
    (hs : (F + Z).card ≤ 17) :
    90 + 12 * (fullOutputs F Z).card ≤ energy F Z := by
  have h := collision_ineq hF hZ hhex
  omega

private lemma full_output_of_reflection {F Z : Finset Plane}
    (hF : F.card = 6) {x : Plane} (hx : ∀ f ∈ F, x - f ∈ Z) :
    0 < (fullOutputs F Z).card := by
  have hfil : sumFiber F Z x = F := by
    ext f
    exact mem_sumFiber.trans ⟨fun h => h.1, fun h => ⟨h, hx f h⟩⟩
  have hm : sumMult F Z x = 6 := by rw [sumMult, hfil, hF]
  obtain ⟨f, hf⟩ := Finset.card_pos.mp (show 0 < F.card by omega)
  exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr
    ⟨Finset.mem_add.mpr ⟨f, hf, x - f, hx f hf, by abel⟩, hm⟩⟩

private lemma three_of_card_gt_two {α : Type*} [DecidableEq α] {S : Finset α}
    (hS : 2 < S.card) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have h' : 1 < (S.erase a).card := by
    rw [Finset.card_erase_of_mem ha]
    omega
  obtain ⟨b, hb, c, hc, hbc⟩ := Finset.one_lt_card.mp h'
  obtain ⟨hba, hb⟩ := Finset.mem_erase.mp hb
  obtain ⟨hca, hc⟩ := Finset.mem_erase.mp hc
  exact ⟨a, ha, b, hb, c, hc, hba.symm, hca.symm, hbc⟩

private noncomputable def crossMap (v : Plane) : Plane →ₗ[ℝ] ℝ where
  toFun x := v 0 * x 1 - v 1 * x 0
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' a x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private lemma crossMap_self (v : Plane) : crossMap v v = 0 := by
  change v 0 * v 1 - v 1 * v 0 = 0
  ring

private lemma crossMap_kernel {v x y : Plane} (hv : v ≠ 0)
    (h : crossMap v x = crossMap v y) :
    ∃ t : ℝ, x = y + t • v := by
  change v 0 * x 1 - v 1 * x 0 = v 0 * y 1 - v 1 * y 0 at h
  by_cases hv₀ : v 0 = 0
  · have hv₁ : v 1 ≠ 0 := by
      intro h₁
      apply hv
      funext i
      fin_cases i
      · exact hv₀
      · exact h₁
    refine ⟨(x 1 - y 1) / v 1, ?_⟩
    funext i
    fin_cases i
    · change x 0 = y 0 + (x 1 - y 1) / v 1 * v 0
      rw [hv₀, mul_zero, add_zero]
      apply mul_left_cancel₀ hv₁
      rw [hv₀] at h
      linarith
    · change x 1 = y 1 + (x 1 - y 1) / v 1 * v 1
      rw [div_mul_cancel₀ _ hv₁]
      ring
  · refine ⟨(x 0 - y 0) / v 0, ?_⟩
    funext i
    fin_cases i
    · change x 0 = y 0 + (x 0 - y 0) / v 0 * v 0
      rw [div_mul_cancel₀ _ hv₀]
      ring
    · change x 1 = y 1 + (x 0 - y 0) / v 0 * v 1
      field_simp
      <;> linarith

private lemma scalar_between {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (1 - t) * a + t * c = b := by
  by_cases hac : a = c
  · refine ⟨0, le_rfl, zero_le_one, ?_⟩
    linarith
  have hp : 0 < c - a :=
    sub_pos.mpr (lt_of_le_of_ne (hab.trans hbc) hac)
  refine ⟨(b - a) / (c - a), div_nonneg (by linarith) hp.le,
    (div_le_one hp).mpr (by linarith), ?_⟩
  field_simp
  <;> ring

private lemma strict_mix {a b c t : ℝ} (ha : a < c) (hb : b < c)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (1 - t) * a + t * b < c := by
  by_cases h : t = 1
  · simpa [h] using hb
  have h₁ := mul_lt_mul_of_pos_left ha (sub_pos.mpr (lt_of_le_of_ne ht' h))
  have h₂ := mul_le_mul_of_nonneg_left hb.le ht
  linarith

private lemma parallel_chords_middle {Z : Finset Plane} (hhex : IsHex Z)
    {v a b c : Plane} (hv : v ≠ 0)
    (ha : a ∈ diffFiber Z v) (hb : b ∈ diffFiber Z v)
    (hc : c ∈ diffFiber Z v)
    (hab : a ≠ b) (hcb : c ≠ b)
    (h₁ : crossMap v a ≤ crossMap v b)
    (h₂ : crossMap v b ≤ crossMap v c) : False := by
  obtain ⟨ha, ha'⟩ := mem_diffFiber.mp ha
  obtain ⟨hb, hb'⟩ := mem_diffFiber.mp hb
  obtain ⟨hc, hc'⟩ := mem_diffFiber.mp hc
  obtain ⟨t, ht, ht', he⟩ := scalar_between h₁ h₂
  let q := (1 - t) • a + t • c
  have hq : crossMap v q = crossMap v b := by
    simp only [q, map_add, map_smul, smul_eq_mul]
    exact he
  obtain ⟨u, hu⟩ := crossMap_kernel hv hq
  obtain ⟨l, hl⟩ := hex_exposing hhex hb
  obtain ⟨m, hm⟩ := hex_exposing hhex hb'
  have hvl : 0 < l v := by
    have h := hl _ hb' (by
      intro e
      exact hv (sub_eq_self.mp e))
    rw [map_sub] at h
    linarith
  have hvm : m v < 0 := by
    have h := hm _ hb (by
      intro e
      exact hv (sub_eq_self.mp e.symm))
    rw [map_sub] at h
    linarith
  have hlq : l q < l b := by
    simp only [q, map_add, map_smul, smul_eq_mul]
    exact strict_mix (hl a ha hab) (hl c hc hcb) ht ht'
  have hmq : m (q - v) < m (b - v) := by
    have h₃ := hm _ ha' (fun e => hab (sub_left_inj.mp e))
    have h₄ := hm _ hc' (fun e => hcb (sub_left_inj.mp e))
    have h₅ := strict_mix h₃ h₄ ht ht'
    simp only [map_sub, q, map_add, map_smul, smul_eq_mul] at h₅ ⊢
    linarith
  rw [hu, map_add, map_smul, smul_eq_mul] at hlq
  rw [hu, map_sub, map_add, map_smul, smul_eq_mul, map_sub] at hmq
  have hu₁ : u < 0 := by
    by_contra! h
    linarith [mul_nonneg h hvl.le]
  have hu₂ : 0 < u * m v := mul_pos_of_neg_of_neg hu₁ hvm
  linarith

private lemma parallel_chord_bound {Z : Finset Plane} (hhex : IsHex Z)
    {v : Plane} (hv : v ≠ 0) : diffMult Z v ≤ 2 := by
  by_contra! h
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :=
    three_of_card_gt_two (S := diffFiber Z v) h
  rcases le_total (crossMap v a) (crossMap v b) with h₁ | h₁
  · rcases le_total (crossMap v b) (crossMap v c) with h₂ | h₂
    · exact parallel_chords_middle hhex hv ha hb hc hab hbc.symm h₁ h₂
    · rcases le_total (crossMap v a) (crossMap v c) with h₃ | h₃
      · exact parallel_chords_middle hhex hv ha hc hb hac hbc h₃ h₂
      · exact parallel_chords_middle hhex hv hc ha hb hac.symm hab.symm h₃ h₁
  · rcases le_total (crossMap v a) (crossMap v c) with h₂ | h₂
    · exact parallel_chords_middle hhex hv hb ha hc hab.symm hac.symm h₁ h₂
    · rcases le_total (crossMap v b) (crossMap v c) with h₃ | h₃
      · exact parallel_chords_middle hhex hv hb hc ha hbc hac h₃ h₂
      · exact parallel_chords_middle hhex hv hc hb ha hbc.symm hab h₃ h₁

private def BoundedDiff (S : Finset Plane) : Prop :=
  ∀ v : Plane, v ≠ 0 → diffMult S v ≤ 2

private lemma hex_boundedDiff {Z : Finset Plane} (hhex : IsHex Z) :
    BoundedDiff Z :=
  fun _ hv => parallel_chord_bound hhex hv

private lemma noAP_disjoint {S : Finset Plane} (hS : NoAP S)
    {v : Plane} (hv : v ≠ 0) :
    Disjoint (diffFiber S v) ((diffFiber S v).image fun x => x - v) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hx'
  obtain ⟨hx₁, hx₂⟩ := mem_diffFiber.mp hx
  obtain ⟨hy₁, hy₂⟩ := mem_diffFiber.mp hy
  have h : y = x := hS y hy₁ x hx₁ (x - v) hx₂ (by
    rw [← he]
    abel)
  subst y
  exact hv (sub_eq_self.mp he)

private lemma sub_right_injective (v : Plane) :
    Function.Injective (fun x : Plane => x - v) := by
  intro x y h
  exact sub_left_inj.mp h

private lemma noAP_twice_diff_le {S : Finset Plane} (hS : NoAP S)
    {v : Plane} (hv : v ≠ 0) :
    2 * diffMult S v ≤ S.card := by
  let A := diffFiber S v
  let B := A.image fun x => x - v
  have hsub : A ∪ B ⊆ S := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (mem_diffFiber.mp hx).1
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact (mem_diffFiber.mp hy).2
  have h := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint (noAP_disjoint hS hv)] at h
  have hB : B.card = A.card := Finset.card_image_of_injective _ (sub_right_injective v)
  change A.card + B.card ≤ S.card at h
  rw [hB] at h
  change 2 * A.card ≤ S.card
  rw [two_mul]
  exact h

private lemma three_pairs_partition {S : Finset Plane} (hS : NoAP S)
    (hc : S.card = 6) {v : Plane} (hv : v ≠ 0)
    (hr : 3 ≤ diffMult S v) :
    ∃ T : Finset Plane, T.card = 3 ∧
      Disjoint T (T.image fun x => x - v) ∧
      S = T ∪ (T.image fun x => x - v) := by
  let T := diffFiber S v
  have hle := noAP_twice_diff_le hS hv
  have hT : T.card = 3 := by
    change diffMult S v = 3
    omega
  have hd : Disjoint T (T.image fun x => x - v) := noAP_disjoint hS hv
  refine ⟨T, hT, hd, ?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (mem_diffFiber.mp hx).1
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact (mem_diffFiber.mp hy).2
  · rw [Finset.card_union_of_disjoint hd,
      Finset.card_image_of_injective _ (sub_right_injective v), hT, hc]

private lemma noAP_subset {S T : Finset Plane} (hS : NoAP S) (hT : T ⊆ S) :
    NoAP T := by
  intro x hx y hy z hz
  exact hS x (hT hx) y (hT hy) z (hT hz)

private lemma triple_diff_card {T : Finset Plane} (hT : T.card = 3)
    (hap : NoAP T) : (T - T).card = 7 := by
  have hne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha⟩ := hne
  have h₀ : (0 : Plane) ∈ T - T :=
    Finset.mem_sub.mpr ⟨a, ha, a, ha, sub_self _⟩
  have hsum := sum_diffMult_on T (T - T) (Finset.Subset.refl _)
  have hones : ∀ v ∈ (T - T).erase 0, diffMult T v = 1 := by
    intro v hv
    obtain ⟨hne, hv⟩ := Finset.mem_erase.mp hv
    have h₁ := diffMult_pos hv
    have h₂ := noAP_twice_diff_le hap hne
    omega
  rw [← Finset.add_sum_erase _ _ h₀, diffMult_zero,
    Finset.sum_congr rfl hones, Finset.sum_const, smul_eq_mul,
    Finset.card_erase_of_mem h₀, hT] at hsum
  omega

private lemma four_in_triple {T : Finset Plane} (hT : T.card = 3)
    {a b c d : Plane} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hd : d ∈ T) :
    a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d := by
  by_contra! h
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := h
  have hs : ({a, b, c, d} : Finset Plane) ⊆ T := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hle := Finset.card_le_card hs
  simp [hab, hac, had, hbc, hbd, hcd, hT] at hle

private lemma triple_separation_one {S T : Finset Plane} {v : Plane}
    (hap : NoAP S) (hT : T.card = 3)
    (h₁ : ∀ x ∈ T, x ∈ S) (h₂ : ∀ x ∈ T, x - v ∈ S)
    (hd : Disjoint T (T.image fun x => x - v))
    {a b c d : Plane} (ha : a ∈ T) (hb : b ∈ T)
    (hc : c ∈ T) (he : d ∈ T) :
    a + b ≠ c + d - v := by
  have hdis : ∀ x ∈ T, ∀ y ∈ T, x ≠ y - v := by
    intro x hx y hy h
    exact Finset.disjoint_left.mp hd hx (Finset.mem_image.mpr ⟨y, hy, h.symm⟩)
  intro h
  rcases four_in_triple hT ha hb hc he with hab | hac | had | hbc | hbd | hcd
  · subst b
    have heq : c + (d - v) = a + a := by rw [h]; abel
    have he' := hap c (h₁ c hc) a (h₁ a ha) (d - v) (h₂ d he) heq
    have hda : a = d - v := by
      rw [he'] at heq
      exact (add_left_cancel heq).symm
    exact hdis a ha d he hda
  · subst c
    exact hdis b hb d he (add_left_cancel
      (show a + b = a + (d - v) by rw [h]; abel))
  · subst d
    exact hdis b hb c hc (add_left_cancel
      (show a + b = a + (c - v) by rw [h]; abel))
  · subst c
    exact hdis a ha d he (add_right_cancel
      (show a + b = (d - v) + b by rw [h]; abel))
  · subst d
    exact hdis a ha c hc (add_right_cancel
      (show a + b = (c - v) + b by rw [h]; abel))
  · subst d
    have heq : a + (b - v) = (c - v) + (c - v) := by
      calc
        _ = a + b - v := by abel
        _ = _ := by rw [h]; abel
    exact hdis a ha c hc
      (hap a (h₁ a ha) (c - v) (h₂ c hc) (b - v) (h₂ b hb) heq)

private lemma triple_separation_two {S T : Finset Plane} {v : Plane}
    (hap : NoAP S) (hT : T.card = 3)
    (h₁ : ∀ x ∈ T, x ∈ S) (h₂ : ∀ x ∈ T, x - v ∈ S)
    (hd : Disjoint T (T.image fun x => x - v))
    {a b c d : Plane} (ha : a ∈ T) (hb : b ∈ T)
    (hc : c ∈ T) (he : d ∈ T) :
    a + b ≠ (c - v) + (d - v) := by
  have hdis : ∀ x ∈ T, ∀ y ∈ T, x ≠ y - v := by
    intro x hx y hy h
    exact Finset.disjoint_left.mp hd hx (Finset.mem_image.mpr ⟨y, hy, h.symm⟩)
  have hmid : ∀ x ∈ T, ∀ y ∈ T, y ≠ x - v - v := by
    intro x hx y hy h
    have heq : y + x = (x - v) + (x - v) := by rw [h]; abel
    exact hdis y hy x hx
      (hap y (h₁ y hy) (x - v) (h₂ x hx) x (h₁ x hx) heq)
  intro h
  rcases four_in_triple hT ha hb hc he with hab | hac | had | hbc | hbd | hcd
  · subst b
    exact hdis a ha c hc
      (hap (c - v) (h₂ c hc) a (h₁ a ha) (d - v) (h₂ d he) h.symm).symm
  · subst c
    exact hmid d he b hb (add_left_cancel
      (show a + b = a + (d - v - v) by rw [h]; abel))
  · subst d
    exact hmid c hc b hb (add_left_cancel
      (show a + b = a + (c - v - v) by rw [h]; abel))
  · subst c
    exact hmid d he a ha (add_right_cancel
      (show a + b = (d - v - v) + b by rw [h]; abel))
  · subst d
    exact hmid c hc a ha (add_right_cancel
      (show a + b = (c - v - v) + b by rw [h]; abel))
  · subst d
    exact hdis a ha c hc
      (hap a (h₁ a ha) (c - v) (h₂ c hc) b (h₁ b hb) h)

private lemma large_diff_support {S : Finset Plane} (hc : S.card = 6)
    (hap : NoAP S) {v : Plane} (hv : v ≠ 0)
    (hr : 3 ≤ diffMult S v) : 21 ≤ (S - S).card := by
  obtain ⟨T, hT, hd, he⟩ := three_pairs_partition hap hc hv hr
  have h₁ : ∀ x ∈ T, x ∈ S := by
    intro x hx
    rw [he]
    exact Finset.mem_union_left _ hx
  have h₂ : ∀ x ∈ T, x - v ∈ S := by
    intro x hx
    rw [he]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  let D := T - T
  let L := D.image fun x => x - v
  let R := D.image fun x => x + v
  have hD : D.card = 7 := triple_diff_card hT (noAP_subset hap h₁)
  have hL : L.card = 7 := by
    rw [show L = D.image (fun x => x - v) from rfl,
      Finset.card_image_of_injective _ (sub_right_injective v), hD]
  have hR : R.card = 7 := by
    have hinj : Function.Injective (fun x : Plane => x + v) :=
      fun _ _ h => add_right_cancel h
    rw [show R = D.image (fun x => x + v) from rfl,
      Finset.card_image_of_injective _ hinj, hD]
  have hdL : Disjoint D L := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hx'
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.mp hx
    obtain ⟨c, hc', d, hd', rfl⟩ := Finset.mem_sub.mp hy
    apply triple_separation_one hap hT h₁ h₂ hd ha hd' hc' hb
    calc
      a + d = (a - b) + (b + d) := by abel
      _ = c + b - v := by rw [← hxy]; abel
  have hdR : Disjoint D R := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hx'
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.mp hx
    obtain ⟨c, hc', d, hd', rfl⟩ := Finset.mem_sub.mp hy
    apply triple_separation_one hap hT h₁ h₂ hd hc' hb ha hd'
    calc
      c + b = (c - d + v) + (b + d - v) := by abel
      _ = a + d - v := by rw [hxy]; abel
  have hLR : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp hx'
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.mp hy
    obtain ⟨c, hc', d, hd', rfl⟩ := Finset.mem_sub.mp hz
    apply triple_separation_two hap hT h₁ h₂ hd hc' hb ha hd'
    calc
      c + b = (c - d + v) + (b + d - v) := by abel
      _ = (a - v) + (d - v) := by rw [heq]; abel
  have hsub : D ∪ L ∪ R ⊆ S - S := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.mp hx
        exact Finset.mem_sub.mpr ⟨a, h₁ a ha, b, h₁ b hb, rfl⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.mp hy
        exact Finset.mem_sub.mpr ⟨a - v, h₂ a ha, b, h₁ b hb, by abel⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.mp hy
      exact Finset.mem_sub.mpr ⟨a, h₁ a ha, b - v, h₂ b hb, by abel⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdR, hLR⟩),
    Finset.card_union_of_disjoint hdL, hD, hL, hR] at hcard
  exact hcard

private lemma large_support_energy {F Z : Finset Plane}
    (hF : F.card = 6) (hZ : Z.card = 6) (hb : BoundedDiff Z)
    (hlarge : 21 ≤ (F - F).card) :
    energy F Z ≤ 86 := by
  let D := F - F
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < F.card by omega)
  have h₀ : (0 : Plane) ∈ D :=
    Finset.mem_sub.mpr ⟨a, ha, a, ha, sub_self _⟩
  let E := D.erase 0
  have hE : 20 ≤ E.card := by
    rw [show E = D.erase 0 from rfl, Finset.card_erase_of_mem h₀]
    change 20 ≤ (F - F).card - 1
    omega
  have hf : (∑ v ∈ E, diffMult F v) = 30 := by
    have h := sum_diffMult_on F D (Finset.Subset.refl _)
    rw [← Finset.add_sum_erase _ _ h₀, diffMult_zero, hF] at h
    change 6 + (∑ v ∈ E, diffMult F v) = 6 * 6 at h
    omega
  have hz : (∑ v ∈ E, diffMult Z v) ≤ 30 := by
    let U := D ∪ (Z - Z)
    have hU : Z - Z ⊆ U := Finset.subset_union_right
    have hzero : (0 : Plane) ∈ U := Finset.mem_union_left _ h₀
    have hsub : E ⊆ U.erase 0 := by
      intro v hv
      obtain ⟨hne, hv⟩ := Finset.mem_erase.mp hv
      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_union_left _ hv⟩
    have hl := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := diffMult Z) (fun _ _ _ => Nat.zero_le _)
    have h := sum_diffMult_on Z U hU
    rw [← Finset.add_sum_erase _ _ hzero, diffMult_zero, hZ] at h
    omega
  have hpoint : ∀ v ∈ E, diffMult F v * diffMult Z v + 2 ≤
      2 * diffMult F v + diffMult Z v := by
    intro v hv
    obtain ⟨hne, hv⟩ := Finset.mem_erase.mp hv
    have h₁ := diffMult_pos (S := F) hv
    have h₂ := hb v hne
    nlinarith
  have hs := Finset.sum_le_sum hpoint
  simp only [Finset.sum_add_distrib] at hs
  rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum, hf] at hs
  rw [energy_eq_diff F Z D (Finset.Subset.refl _),
    ← Finset.add_sum_erase _ _ h₀, diffMult_zero, diffMult_zero, hF, hZ]
  change 6 * 6 + (∑ v ∈ E, diffMult F v * diffMult Z v) ≤ 86
  omega

private lemma case2b {F Z : Finset Plane} (hF : F.card = 6) (hZ : Z.card = 6)
    (hhex : IsHex Z) (hap : NoAP F) (hunb : ¬ BoundedDiff F) :
    18 ≤ (F + Z).card := by
  unfold BoundedDiff at hunb
  push_neg at hunb
  obtain ⟨v, hv, hr⟩ := hunb
  have hsupp := large_diff_support hF hap hv (by omega)
  have he := large_support_energy hF hZ (hex_boundedDiff hhex) hsupp
  by_contra! hs
  have h := small_sum_energy hF hZ hhex (by omega)
  omega

private noncomputable def centerFiber (S : Finset Plane) (m : Plane) : Finset Plane :=
  sumFiber S S m

private def HasCenter (S : Finset Plane) : Prop :=
  ∃ m : Plane, ∀ x ∈ S, m - x ∈ S

private lemma mem_centerFiber {S : Finset Plane} {m x : Plane} :
    x ∈ centerFiber S m ↔ x ∈ S ∧ m - x ∈ S :=
  mem_sumFiber

private lemma centerFiber_subset (S : Finset Plane) (m : Plane) :
    centerFiber S m ⊆ S :=
  Finset.filter_subset _ _

private lemma centerFiber_partner {S : Finset Plane} {m x : Plane}
    (hx : x ∈ centerFiber S m) : m - x ∈ centerFiber S m := by
  obtain ⟨hx, hx'⟩ := mem_centerFiber.mp hx
  exact mem_centerFiber.mpr ⟨hx', by simpa using hx⟩

private lemma double_injective : Function.Injective (fun x : Plane => x + x) := by
  intro x y h
  funext i
  have he := congrFun h i
  simp only [Pi.add_apply] at he
  linarith

private lemma centerFiber_fixed {S : Finset Plane} (hap : NoAP S)
    {x : Plane} (hx : x ∈ S) :
    centerFiber S (x + x) = {x} := by
  ext y
  rw [mem_centerFiber, Finset.mem_singleton]
  constructor
  · rintro ⟨hy, hy'⟩
    exact hap y hy x hx _ hy' (by abel)
  · rintro rfl
    exact ⟨hx, by simpa using hx⟩

private lemma centerFiber_diagonal {S : Finset Plane} (hap : NoAP S)
    {m : Plane} (hm : m ∈ S.image (fun x => x + x)) :
    (centerFiber S m).card = 1 := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm
  rw [centerFiber_fixed hap hx, Finset.card_singleton]

private lemma centerFiber_no_fixed {S : Finset Plane} (hap : NoAP S)
    {m x : Plane} (hm : 2 ≤ (centerFiber S m).card)
    (hx : x ∈ centerFiber S m) : m - x ≠ x := by
  intro he
  have he' : m = x + x := sub_eq_iff_eq_add.mp he
  have h := (mem_centerFiber.mp hx).1
  rw [he', centerFiber_fixed hap h, Finset.card_singleton] at hm
  omega

private lemma centerFiber_even {S : Finset Plane} (hap : NoAP S)
    {m : Plane} (hm : 2 ≤ (centerFiber S m).card) :
    Even (centerFiber S m).card := by
  let U := centerFiber S m
  let key := fun x : Plane => toLex (x 0, x 1)
  have hinj : Function.Injective key := by
    intro x y he
    have h : (x 0, x 1) = (y 0, y 1) := congrArg ofLex he
    funext i
    fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  let L := U.filter fun x => key x < key (m - x)
  let R := U.filter fun x => key (m - x) < key x
  have hsub : L ∪ R = U := by
    ext x
    simp only [L, R, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      have hne : key (m - x) ≠ key x :=
        fun he => centerFiber_no_fixed hap hm hx (hinj he)
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inr ⟨hx, h⟩
      · exact Or.inl ⟨hx, h⟩
  have hd : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact lt_asymm (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have he : L.card = R.card := by
    apply Finset.card_bij (fun x _ => m - x)
    · intro x hx
      obtain ⟨hx, hlt⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨centerFiber_partner hx, by simpa using hlt⟩
    · intro x hx y hy he
      exact sub_right_inj.mp he
    · intro x hx
      obtain ⟨hx, hlt⟩ := Finset.mem_filter.mp hx
      exact ⟨m - x, Finset.mem_filter.mpr
        ⟨centerFiber_partner hx, by simpa using hlt⟩, by simp⟩
  refine ⟨L.card, ?_⟩
  change U.card = _
  rw [← hsub, Finset.card_union_of_disjoint hd, he]

private lemma centerFiber_card_cases {S : Finset Plane} (hc : S.card = 6)
    (hap : NoAP S) (m : Plane) :
    (centerFiber S m).card ≤ 2 ∨ (centerFiber S m).card = 4 ∨
      (centerFiber S m).card = 6 := by
  have hle := Finset.card_le_card (centerFiber_subset S m)
  by_cases h : (centerFiber S m).card ≤ 2
  · exact Or.inl h
  obtain ⟨k, hk⟩ := centerFiber_even hap (show 2 ≤ (centerFiber S m).card by omega)
  omega

private lemma hasCenter_of_card {S : Finset Plane} (hc : S.card = 6)
    {m : Plane} (hm : (centerFiber S m).card = 6) :
    HasCenter S := by
  have he := Finset.eq_of_subset_of_card_le (centerFiber_subset S m)
    (show S.card ≤ (centerFiber S m).card by omega)
  refine ⟨m, ?_⟩
  intro x hx
  have h : x ∈ centerFiber S m := by rw [he]; exact hx
  exact (mem_centerFiber.mp h).2

private lemma centerFiber_of_center {S : Finset Plane} {m : Plane}
    (hm : ∀ x ∈ S, m - x ∈ S) : centerFiber S m = S := by
  ext x
  exact mem_centerFiber.trans ⟨fun h => h.1, fun h => ⟨h, hm x h⟩⟩

private lemma center_side_unique {S : Finset Plane} (hb : BoundedDiff S)
    {m n a b : Plane}
    (ha : a ∈ centerFiber S m) (hb' : b ∈ centerFiber S m)
    (ha' : a ∈ centerFiber S n) (hb'' : b ∈ centerFiber S n)
    (hab : a ≠ b) (hm : a + b ≠ m) (hn : a + b ≠ n) :
    m = n := by
  by_contra hmn
  have hv : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hx : a ∈ diffFiber S (a - b) := by
    exact mem_diffFiber.mpr ⟨(mem_centerFiber.mp ha).1,
      by simpa using (mem_centerFiber.mp hb').1⟩
  have hy : m - b ∈ diffFiber S (a - b) := by
    refine mem_diffFiber.mpr ⟨(mem_centerFiber.mp hb').2, ?_⟩
    rw [show m - b - (a - b) = m - a by abel]
    exact (mem_centerFiber.mp ha).2
  have hz : n - b ∈ diffFiber S (a - b) := by
    refine mem_diffFiber.mpr ⟨(mem_centerFiber.mp hb'').2, ?_⟩
    rw [show n - b - (a - b) = n - a by abel]
    exact (mem_centerFiber.mp ha').2
  have hxy : a ≠ m - b := by
    intro h
    exact hm (by rw [h]; abel)
  have hxz : a ≠ n - b := by
    intro h
    exact hn (by rw [h]; abel)
  have hyz : m - b ≠ n - b := fun h => hmn (sub_left_inj.mp h)
  have hsub : ({a, m - b, n - b} : Finset Plane) ⊆ diffFiber S (a - b) := by
    intro x hx'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
    rcases hx' with rfl | rfl | rfl <;> assumption
  have hle := Finset.card_le_card hsub
  have hcard : ({a, m - b, n - b} : Finset Plane).card = 3 := by
    simp [hxy, hxz, hyz]
  rw [hcard] at hle
  have hbound := hb (a - b) hv
  unfold diffMult at hbound
  omega

private lemma center_inter_le_two {S : Finset Plane} (hb : BoundedDiff S)
    {m n : Plane} (hmn : m ≠ n) :
    (centerFiber S m ∩ centerFiber S n).card ≤ 2 := by
  by_contra! h
  obtain ⟨a, ha, b, hb', c, hc, hab, hac, hbc⟩ := three_of_card_gt_two h
  obtain ⟨ha₁, ha₂⟩ := Finset.mem_inter.mp ha
  obtain ⟨hb₁, hb₂⟩ := Finset.mem_inter.mp hb'
  obtain ⟨hc₁, hc₂⟩ := Finset.mem_inter.mp hc
  have hp : ∀ x y : Plane, x ∈ centerFiber S m → y ∈ centerFiber S m →
      x ∈ centerFiber S n → y ∈ centerFiber S n → x ≠ y →
      x + y = m ∨ x + y = n := by
    intro x y hx hy hx' hy' hxy
    by_contra! h'
    exact hmn (center_side_unique hb hx hy hx' hy' hxy h'.1 h'.2)
  have h₁ := hp a b ha₁ hb₁ ha₂ hb₂ hab
  have h₂ := hp a c ha₁ hc₁ ha₂ hc₂ hac
  have h₃ := hp b c hb₁ hc₁ hb₂ hc₂ hbc
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;>
    rcases h₃ with h₃ | h₃
  all_goals
    first
    | exact hbc (add_left_cancel (h₁.trans h₂.symm))
    | exact hab (add_right_cancel (h₂.trans h₃.symm))
    | exact hac (add_right_cancel (h₁.trans (h₃.symm.trans (add_comm b c))))

private lemma centered_other_fiber {S : Finset Plane} (hb : BoundedDiff S)
    {m : Plane} (hm : ∀ x ∈ S, m - x ∈ S) {n : Plane} (hne : n ≠ m) :
    (centerFiber S n).card ≤ 2 := by
  have h := center_inter_le_two hb hne
  rw [centerFiber_of_center hm,
    Finset.inter_eq_left.mpr (centerFiber_subset S n)] at h
  exact h

private lemma center_energy_bound {S : Finset Plane} (hc : S.card = 6)
    (hap : NoAP S) (hb : BoundedDiff S) (hs : HasCenter S) :
    energy S S ≤ 90 := by
  obtain ⟨m, hm⟩ := hs
  let D := S.image fun x => x + x
  have hD : D.card = 6 := by
    rw [show D = S.image (fun x => x + x) from rfl,
      Finset.card_image_of_injective _ double_injective, hc]
  have hsub : D ⊆ S + S := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_add.mpr ⟨y, hy, y, hy, rfl⟩
  have hdiag : ∀ x ∈ S + S, sumMult S S x ^ 2 + (if x ∈ D then 1 else 0) ≤
      2 * sumMult S S x + (if x = m then 24 else 0) := by
    intro x hx
    by_cases hd : x ∈ D
    · have h : sumMult S S x = 1 := centerFiber_diagonal hap hd
      rw [h, if_pos hd]
      omega
    rw [if_neg hd, add_zero]
    by_cases he : x = m
    · subst x
      have h : sumMult S S m = 6 := by
        change (centerFiber S m).card = 6
        rw [centerFiber_of_center hm, hc]
      simp [h]
    · have h : sumMult S S x ≤ 2 := centered_other_fiber hb hm he
      rw [if_neg he, add_zero]
      nlinarith
  have hsum := Finset.sum_le_sum hdiag
  have hfilter : ((S + S).filter fun x => x ∈ D) = D := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun hx => hx.2, fun hx => ⟨hsub hx, hx⟩⟩
  have h₁ : (∑ x ∈ S + S, if x ∈ D then 1 else 0 : ℕ) = 6 := by
    rw [← Finset.sum_filter, hfilter]
    simp [hD]
  have h₂ : (∑ x ∈ S + S, if x = m then 24 else 0 : ℕ) ≤ 24 := by
    simp only [Finset.sum_ite_eq']
    split <;> omega
  simp only [Finset.sum_add_distrib] at hsum
  rw [h₁, ← Finset.mul_sum, sum_sumMult, hc] at hsum
  unfold energy
  omega

private noncomputable def largeCenters (S : Finset Plane) : Finset Plane :=
  (S + S).filter fun m => (centerFiber S m).card = 4

private lemma center_sum_four {S : Finset Plane} {m : Plane}
    (hm : (centerFiber S m).card = 4) :
    (∑ x ∈ centerFiber S m, x) = m + m := by
  let U := centerFiber S m
  have hperm : (∑ x ∈ U, (m - x)) = ∑ x ∈ U, x := by
    apply Finset.sum_bij (fun x _ => m - x)
    · intro x hx
      exact centerFiber_partner hx
    · intro x hx y hy he
      exact sub_right_inj.mp he
    · intro x hx
      exact ⟨m - x, centerFiber_partner hx, by simp⟩
    · intro x hx
      rfl
  have hU : U.card = 4 := hm
  rw [Finset.sum_sub_distrib, Finset.sum_const, hU] at hperm
  change (∑ x ∈ U, x) = m + m
  have he := sub_eq_iff_eq_add.mp hperm
  apply double_injective
  change (∑ x ∈ U, x) + (∑ x ∈ U, x) = (m + m) + (m + m)
  rw [← he]
  simp only [show (4 : ℕ) = 1 + 1 + 1 + 1 from rfl, add_smul, one_smul]
  abel

private lemma large_center_pair {S : Finset Plane} (hc : S.card = 6)
    (hb : BoundedDiff S) {m n : Plane} (hm : m ∈ largeCenters S)
    (hn : n ∈ largeCenters S) (hmn : m ≠ n) :
    centerFiber S m ∪ centerFiber S n = S ∧
    (centerFiber S m ∩ centerFiber S n).card = 2 ∧
    ((∑ x ∈ centerFiber S m ∩ centerFiber S n, x) = m ∨
      (∑ x ∈ centerFiber S m ∩ centerFiber S n, x) = n) := by
  have hm' := (Finset.mem_filter.mp hm).2
  have hn' := (Finset.mem_filter.mp hn).2
  have hsub : centerFiber S m ∪ centerFiber S n ⊆ S :=
    Finset.union_subset (centerFiber_subset S m) (centerFiber_subset S n)
  have hle := Finset.card_le_card hsub
  have hle' := center_inter_le_two hb hmn
  have hcard := Finset.card_union_add_card_inter (centerFiber S m) (centerFiber S n)
  have hi : (centerFiber S m ∩ centerFiber S n).card = 2 := by omega
  refine ⟨Finset.eq_of_subset_of_card_le hsub (by omega), hi, ?_⟩
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp hi
  have ha : a ∈ centerFiber S m ∩ centerFiber S n := by rw [he]; simp
  have hb' : b ∈ centerFiber S m ∩ centerFiber S n := by rw [he]; simp
  obtain ⟨ha₁, ha₂⟩ := Finset.mem_inter.mp ha
  obtain ⟨hb₁, hb₂⟩ := Finset.mem_inter.mp hb'
  rw [he, Finset.sum_pair hab]
  by_contra! h
  exact hmn (center_side_unique hb ha₁ hb₁ ha₂ hb₂ hab h.1 h.2)

private lemma three_large_centers_impossible {S : Finset Plane} (hc : S.card = 6)
    (hb : BoundedDiff S) {m n p : Plane}
    (hm : m ∈ largeCenters S) (hn : n ∈ largeCenters S)
    (hp : p ∈ largeCenters S) (hmn : m ≠ n) (hmp : m ≠ p) (hnp : n ≠ p) :
    False := by
  obtain ⟨hmnU, hmnI, hmnS⟩ := large_center_pair hc hb hm hn hmn
  obtain ⟨hmpU, hmpI, hmpS⟩ := large_center_pair hc hb hm hp hmp
  obtain ⟨hnpU, hnpI, hnpS⟩ := large_center_pair hc hb hn hp hnp
  let A := centerFiber S m
  let B := centerFiber S n
  let C := centerFiber S p
  have hA : A.card = 4 := (Finset.mem_filter.mp hm).2
  have hB : B.card = 4 := (Finset.mem_filter.mp hn).2
  have hC : C.card = 4 := (Finset.mem_filter.mp hp).2
  have hpartition : ∀ U V W : Finset Plane, U ⊆ S → V ∪ W = S →
      U.card = 4 → (U ∩ V).card = 2 → (U ∩ W).card = 2 →
      (∑ x ∈ U ∩ V, x) + (∑ x ∈ U ∩ W, x) = ∑ x ∈ U, x := by
    intro U V W hU hVW hcard hUV hUW
    have he : U ∩ V ∪ U ∩ W = U := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        have hx' : x ∈ V ∪ W := by rw [hVW]; exact hU hx
        rcases Finset.mem_union.mp hx' with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, h⟩
    have hct := Finset.card_union_add_card_inter (U ∩ V) (U ∩ W)
    rw [he, hcard, hUV, hUW] at hct
    have hdis : Disjoint (U ∩ V) (U ∩ W) := by
      rw [Finset.disjoint_iff_inter_eq_empty]
      apply Finset.card_eq_zero.mp
      omega
    rw [← Finset.sum_union hdis, he]
  have ha := hpartition A B C (centerFiber_subset S m) hnpU hA hmnI hmpI
  have hb' := hpartition B A C (centerFiber_subset S n) hmpU hB
    (by rw [Finset.inter_comm]; exact hmnI) hnpI
  have hc' := hpartition C A B (centerFiber_subset S p) hmnU hC
    (by rw [Finset.inter_comm]; exact hmpI)
    (by rw [Finset.inter_comm]; exact hnpI)
  change (∑ x ∈ A ∩ B, x) = m ∨ (∑ x ∈ A ∩ B, x) = n at hmnS
  change (∑ x ∈ A ∩ C, x) = m ∨ (∑ x ∈ A ∩ C, x) = p at hmpS
  change (∑ x ∈ B ∩ C, x) = n ∨ (∑ x ∈ B ∩ C, x) = p at hnpS
  rw [Finset.inter_comm B A] at hb'
  rw [Finset.inter_comm C A, Finset.inter_comm C B] at hc'
  have hsumA : (∑ x ∈ A, x) = m + m := center_sum_four hA
  have hsumB : (∑ x ∈ B, x) = n + n := center_sum_four hB
  have hsumC : (∑ x ∈ C, x) = p + p := center_sum_four hC
  rw [hsumA] at ha
  rw [hsumB] at hb'
  rw [hsumC] at hc'
  rcases hmnS with h₁ | h₁
  · rw [h₁] at ha hb'
    have h₂ := add_left_cancel ha
    rw [h₂] at hc'
    rcases hnpS with h₃ | h₃
    · rw [h₃] at hb'
      exact hmn (add_right_cancel hb')
    · rw [h₃] at hc'
      exact hmp (add_right_cancel hc')
  · rw [h₁] at ha hb'
    have h₃ := add_left_cancel hb'
    rw [h₃] at hc'
    rcases hmpS with h₂ | h₂
    · rw [h₂] at ha
      exact hmn (add_right_cancel ha).symm
    · rw [h₂] at hc'
      exact hnp (add_left_cancel hc')

private lemma large_centers_le_two {S : Finset Plane} (hc : S.card = 6)
    (hb : BoundedDiff S) : (largeCenters S).card ≤ 2 := by
  by_contra! h
  obtain ⟨m, hm, n, hn, p, hp, hmn, hmp, hnp⟩ := three_of_card_gt_two h
  exact three_large_centers_impossible hc hb hm hn hp hmn hmp hnp

private lemma noncenter_energy_bound {S : Finset Plane} (hc : S.card = 6)
    (hap : NoAP S) (hb : BoundedDiff S) (hs : ¬ HasCenter S) :
    energy S S ≤ 88 := by
  have hlarge := large_centers_le_two hc hb
  have hpoint : ∀ m ∈ S + S, sumMult S S m ^ 2 ≤
      2 * sumMult S S m + (if (centerFiber S m).card = 4 then 8 else 0) := by
    intro m hm
    change (centerFiber S m).card ^ 2 ≤ 2 * (centerFiber S m).card + _
    rcases centerFiber_card_cases hc hap m with h | h | h
    · have hne : (centerFiber S m).card ≠ 4 := by omega
      rw [if_neg hne, add_zero]
      nlinarith
    · norm_num [h]
    · exact (hs (hasCenter_of_card hc h)).elim
  have hsum := Finset.sum_le_sum hpoint
  have h₈ : (∑ m ∈ S + S, if (centerFiber S m).card = 4 then 8 else 0 : ℕ) =
      8 * (largeCenters S).card := by
    rw [← Finset.sum_filter]
    simp [largeCenters, Nat.mul_comm]
  rw [Finset.sum_add_distrib, h₈, ← Finset.mul_sum, sum_sumMult, hc] at hsum
  unfold energy
  omega

private lemma parallelogram_bound {S : Finset Plane} (hc : S.card = 6)
    (hap : NoAP S) (hb : BoundedDiff S) :
    energy S S ≤ 90 ∧ (energy S S = 90 → HasCenter S) := by
  by_cases hs : HasCenter S
  · exact ⟨center_energy_bound hc hap hb hs, fun _ => hs⟩
  · have h := noncenter_energy_bound hc hap hb hs
    exact ⟨by omega, fun he => by omega⟩

private lemma square_product_ineq (a b : ℕ) :
    2 * (a * b) ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]

private lemma square_product_strict (a b : ℕ) (hne : a ≠ b) :
    2 * (a * b) < a ^ 2 + b ^ 2 := by
  rcases lt_or_gt_of_ne hne with h | h
  · nlinarith
  · nlinarith

private lemma equal_energy_diff {F Z : Finset Plane}
    (h₁ : energy F F ≤ 90) (h₂ : energy Z Z ≤ 90)
    (h₃ : 90 ≤ energy F Z) :
    energy F Z = 90 ∧ energy F F = 90 ∧ energy Z Z = 90 ∧
      ∀ v : Plane, diffMult F v = diffMult Z v := by
  let D := (F - F) ∪ (Z - Z)
  have hf : F - F ⊆ D := Finset.subset_union_left
  have hz : Z - Z ⊆ D := Finset.subset_union_right
  have he₁ := energy_eq_self F D hf
  have he₂ := energy_eq_self Z D hz
  have he₃ := energy_eq_diff F Z D hf
  have hle : 2 * energy F Z ≤ energy F F + energy Z Z := by
    rw [he₁, he₂, he₃, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ => square_product_ineq _ _
  have h₄ : energy F Z = 90 := by omega
  have h₅ : energy F F = 90 := by omega
  have h₆ : energy Z Z = 90 := by omega
  refine ⟨h₄, h₅, h₆, ?_⟩
  intro v
  by_cases hv : v ∈ D
  · by_contra hne
    have hlt : 2 * energy F Z < energy F F + energy Z Z := by
      rw [he₁, he₂, he₃, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_lt_sum
      · intro w hw
        exact square_product_ineq _ _
      · exact ⟨v, hv, square_product_strict _ _ hne⟩
    omega
  · have hf' : v ∉ F - F := fun h => hv (hf h)
    have hz' : v ∉ Z - Z := fun h => hv (hz h)
    rw [diffMult_eq_zero hf', diffMult_eq_zero hz']

private lemma diff_support_transfer {F Z : Finset Plane}
    (he : ∀ v : Plane, diffMult F v = diffMult Z v) :
    F - F = Z - Z := by
  ext v
  constructor
  · intro hv
    by_contra h
    have hp := diffMult_pos hv
    rw [he, diffMult_eq_zero h] at hp
    omega
  · intro hv
    by_contra h
    have hp := diffMult_pos hv
    rw [← he, diffMult_eq_zero h] at hp
    omega

private lemma centered_extreme_match {F Z : Finset Plane}
    (hhex : IsHex Z) {c d : Plane}
    (hc : ∀ f ∈ F, c - f ∈ F) (hd : ∀ z ∈ Z, d - z ∈ Z)
    (he : F - F = Z - Z) {z : Plane} (hz : z ∈ Z) :
    ∃ f ∈ F, f - (c - f) = z - (d - z) := by
  obtain ⟨l, hl⟩ := hex_exposing hhex hz
  have hmax : ∀ w ∈ Z, l w ≤ l z := by
    intro w hw
    by_cases hwz : w = z
    · exact le_of_eq (congrArg l hwz)
    · exact (hl w hw hwz).le
  have hmin : ∀ w ∈ Z, l (d - z) ≤ l w := by
    intro w hw
    have h := hmax _ (hd w hw)
    rw [map_sub] at h ⊢
    linarith
  have hbound : ∀ v ∈ Z - Z, l v ≤ l (z - (d - z)) := by
    intro v hv
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_sub.mp hv
    rw [map_sub, map_sub]
    exact sub_le_sub (hmax x hx) (hmin y hy)
  have huniq : ∀ v ∈ Z - Z, l v = l (z - (d - z)) → v = z - (d - z) := by
    intro v hv hv'
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_sub.mp hv
    have hx' : x = z := by
      by_contra hne
      have h₁ := hl x hx hne
      have h₂ := hmin y hy
      rw [map_sub, map_sub] at hv'
      linarith
    have hy' : d - y = z := by
      by_contra hne
      have h₁ := hl _ (hd y hy) hne
      have h₂ := hmax x hx
      simp only [map_sub] at h₁ hv'
      linarith
    rw [hx', ← hy']
    simp
  have hmem : z - (d - z) ∈ F - F := by
    rw [he]
    exact Finset.mem_sub.mpr ⟨z, hz, _, hd z hz, rfl⟩
  obtain ⟨f, hf, g, hg, hfg⟩ := Finset.mem_sub.mp hmem
  have h₁ : f - (c - f) ∈ Z - Z := by
    rw [← he]
    exact Finset.mem_sub.mpr ⟨_, hf, _, hc f hf, rfl⟩
  have h₂ : (c - g) - g ∈ Z - Z := by
    rw [← he]
    exact Finset.mem_sub.mpr ⟨_, hc g hg, _, hg, rfl⟩
  refine ⟨f, hf, huniq _ h₁ ?_⟩
  have h₃ := hbound _ h₁
  have h₄ := hbound _ h₂
  have h₅ := congrArg l hfg
  simp only [map_sub] at h₃ h₄ h₅ ⊢
  linarith

private lemma centered_full_output {F Z : Finset Plane}
    (hF : F.card = 6) (hZ : Z.card = 6) (hhex : IsHex Z)
    (hc : HasCenter F) (hd : HasCenter Z) (he : F - F = Z - Z) :
    0 < (fullOutputs F Z).card := by
  obtain ⟨c, hc⟩ := hc
  obtain ⟨d, hd⟩ := hd
  obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (show 0 < Z.card by omega)
  obtain ⟨f₀, hf₀, he₀⟩ := centered_extreme_match hhex hc hd he hz₀
  let x := f₀ + (d - z₀)
  have hxx : x + x = c + d := by
    unfold x
    calc
      _ = (f₀ - (c - f₀)) + (c + d + d - (z₀ + z₀)) := by abel
      _ = _ := by rw [he₀]; abel
  have hm : ∀ z ∈ Z, x - z ∈ F := by
    intro z hz
    obtain ⟨f, hf, hfe⟩ := centered_extreme_match hhex hc hd he (hd z hz)
    have h2 : (f + z) + (f + z) = c + d := by
      calc
        _ = (f - (c - f)) + (c + z + z) := by abel
        _ = _ := by rw [hfe]; abel
    have hx : f + z = x := double_injective (h2.trans hxx.symm)
    rw [← hx, add_sub_cancel_right]
    exact hf
  let U := Z.image fun z => x - z
  have hsub : U ⊆ F := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    exact hm z hz
  have hcard : U.card = 6 := by
    have hinj : Function.Injective (fun z : Plane => x - z) := by
      intro a b hab
      exact sub_right_inj.mp hab
    rw [show U = Z.image (fun z => x - z) from rfl,
      Finset.card_image_of_injective _ hinj, hZ]
  have heq := Finset.eq_of_subset_of_card_le hsub (show F.card ≤ U.card by omega)
  apply full_output_of_reflection hF (x := x)
  intro f hf
  rw [← heq] at hf
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hf
  simpa using hz

private lemma case2a {F Z : Finset Plane} (hF : F.card = 6) (hZ : Z.card = 6)
    (hhex : IsHex Z) (hap : NoAP F) (hb : BoundedDiff F) :
    18 ≤ (F + Z).card := by
  by_contra! hs
  have henergy := small_sum_energy hF hZ hhex (by omega)
  obtain ⟨hf, hf'⟩ := parallelogram_bound hF hap hb
  obtain ⟨hz, hz'⟩ := parallelogram_bound hZ (hex_noAP hhex) (hex_boundedDiff hhex)
  obtain ⟨he, he₁, he₂, hdiff⟩ := equal_energy_diff hf hz (by omega)
  have hfull := centered_full_output hF hZ hhex (hf' he₁) (hz' he₂)
    (diff_support_transfer hdiff)
  omega

private lemma case2 {F Z : Finset Plane} (hF : F.card = 6) (hZ : Z.card = 6)
    (hhex : IsHex Z) (hap : NoAP F) :
    18 ≤ (F + Z).card := by
  by_cases hb : BoundedDiff F
  · exact case2a hF hZ hhex hap hb
  · exact case2b hF hZ hhex hap hb

private noncomputable def row (h : Plane →ₗ[ℝ] ℝ) (S : Finset Plane) (t : ℝ) :
    Finset Plane :=
  S.filter fun x => h x = t

private noncomputable def levels (h : Plane →ₗ[ℝ] ℝ) (S : Finset Plane) :
    Finset ℝ :=
  S.image h

private lemma mem_row {h : Plane →ₗ[ℝ] ℝ} {S : Finset Plane}
    {t : ℝ} {x : Plane} :
    x ∈ row h S t ↔ x ∈ S ∧ h x = t := by
  simp [row]

private lemma row_subset (h : Plane →ₗ[ℝ] ℝ) (S : Finset Plane) (t : ℝ) :
    row h S t ⊆ S :=
  Finset.filter_subset _ _

private lemma row_nonempty {h : Plane →ₗ[ℝ] ℝ} {S : Finset Plane} {t : ℝ}
    (ht : t ∈ levels h S) : (row h S t).Nonempty := by
  obtain ⟨x, hx, he⟩ := Finset.mem_image.mp ht
  exact ⟨x, mem_row.mpr ⟨hx, he⟩⟩

private lemma sum_row_card (h : Plane →ₗ[ℝ] ℝ) (S : Finset Plane) :
    (∑ t ∈ levels h S, (row h S t).card) = S.card := by
  exact (card_eq_sum_fiber S (levels h S) h
    (fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩)).symm

private lemma row_add_subset (h : Plane →ₗ[ℝ] ℝ) (A B : Finset Plane)
    (a b : ℝ) :
    row h A a + row h B b ⊆ row h (A + B) (a + b) := by
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp hx
  obtain ⟨hy, hy'⟩ := mem_row.mp hy
  obtain ⟨hz, hz'⟩ := mem_row.mp hz
  exact mem_row.mpr ⟨Finset.mem_add.mpr ⟨y, hy, z, hz, rfl⟩,
    by rw [map_add, hy', hz']⟩

private lemma row_extreme_middle {Z : Finset Plane} (hhex : IsHex Z)
    {a b c v : Plane} (ha : a ∈ Z) (hb : b ∈ Z) (hc : c ∈ Z)
    (hab : a ≠ b) (hcb : c ≠ b) {r s : ℝ}
    (hra : a = b + r • v) (hsc : c = b + s • v)
    (hr : r ≤ 0) (hs : 0 ≤ s) : False := by
  obtain ⟨l, hl⟩ := hex_exposing hhex hb
  have h₁ := hl a ha hab
  have h₂ := hl c hc hcb
  rw [hra, map_add, map_smul, smul_eq_mul] at h₁
  rw [hsc, map_add, map_smul, smul_eq_mul] at h₂
  rcases le_total (l v) 0 with h | h
  · linarith [mul_nonneg_of_nonpos_of_nonpos hr h]
  · linarith [mul_nonneg hs h]

private lemma axis_coordinate {v : Plane} (hv : v ≠ 0) :
    ∃ k : Plane →ₗ[ℝ] ℝ, k v = 1 ∧
      ∀ x y : Plane, crossMap v x = crossMap v y →
        x = y + (k x - k y) • v := by
  have hex : ∃ i : Fin 2, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨i, hi⟩ := hex
  let k : Plane →ₗ[ℝ] ℝ :=
    { toFun := fun x => x i / v i
      map_add' := by
        intro x y
        simp only [Pi.add_apply, add_div]
      map_smul' := by
        intro a x
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  have hk : k v = 1 := div_self hi
  refine ⟨k, hk, ?_⟩
  intro x y hxy
  obtain ⟨t, ht⟩ := crossMap_kernel hv hxy
  have he : k x - k y = t := by
    rw [ht, map_add, map_smul, hk, smul_eq_mul]
    ring
  rw [he]
  exact ht

private lemma hex_row_le_two {Z : Finset Plane} (hhex : IsHex Z)
    {v : Plane} (hv : v ≠ 0) (t : ℝ) :
    (row (crossMap v) Z t).card ≤ 2 := by
  obtain ⟨k, hk, he⟩ := axis_coordinate hv
  let R := row (crossMap v) Z t
  by_contra! h
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :=
    three_of_card_gt_two (S := R) h
  have hmid : ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, x ≠ y → z ≠ y →
      k x ≤ k y → k y ≤ k z → False := by
    intro x hx y hy z hz hxy hzy h₁ h₂
    obtain ⟨hx, hx'⟩ := mem_row.mp hx
    obtain ⟨hy, hy'⟩ := mem_row.mp hy
    obtain ⟨hz, hz'⟩ := mem_row.mp hz
    exact row_extreme_middle hhex hx hy hz hxy hzy
      (he x y (hx'.trans hy'.symm)) (he z y (hz'.trans hy'.symm))
      (sub_nonpos.mpr h₁) (sub_nonneg.mpr h₂)
  rcases le_total (k a) (k b) with h₁ | h₁
  · rcases le_total (k b) (k c) with h₂ | h₂
    · exact hmid a ha b hb c hc hab hbc.symm h₁ h₂
    · rcases le_total (k a) (k c) with h₃ | h₃
      · exact hmid a ha c hc b hb hac hbc h₃ h₂
      · exact hmid c hc a ha b hb hac.symm hab.symm h₃ h₁
  · rcases le_total (k a) (k c) with h₂ | h₂
    · exact hmid b hb a ha c hc hab.symm hac.symm h₁ h₂
    · rcases le_total (k b) (k c) with h₃ | h₃
      · exact hmid b hb c hc a ha hbc hac h₃ h₂
      · exact hmid c hc b hb a ha hbc.symm hab h₃ h₁

private lemma hex_levels_ge_three {Z : Finset Plane} (hZ : Z.card = 6)
    (hhex : IsHex Z) {v : Plane} (hv : v ≠ 0) :
    3 ≤ (levels (crossMap v) Z).card := by
  have h := Finset.sum_le_sum (s := levels (crossMap v) Z)
    (fun t _ => hex_row_le_two hhex hv t)
  rw [sum_row_card, hZ, Finset.sum_const, smul_eq_mul] at h
  omega

private lemma card_add_ge_left (A B : Finset Plane) (hb : B.Nonempty) :
    A.card ≤ (A + B).card := by
  obtain ⟨b, hb⟩ := hb
  have hsub : A.image (fun x => x + b) ⊆ A + B := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_add.mpr ⟨a, ha, b, hb, rfl⟩
  have h := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun _ _ he => add_right_cancel he)] at h
  exact h

private lemma card_add_double (A : Finset Plane) (ha : A.Nonempty)
    {b c : Plane} (hne : b ≠ c) :
    A.card + 1 ≤ (A + ({b, c} : Finset Plane)).card := by
  have hv : c - b ≠ 0 := sub_ne_zero.mpr hne.symm
  obtain ⟨k, hk, _⟩ := axis_coordinate hv
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image A k ha
  let U := A.image fun x => x + b
  have hnot : a + c ∉ U := by
    intro h
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp h
    have h₁ := congrArg k he
    have h₂ := hmax x hx
    rw [map_sub] at hk
    simp only [map_add] at h₁
    linarith
  have hsub : insert (a + c) U ⊆ A + ({b, c} : Finset Plane) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_add.mpr ⟨a, ha, c, by simp, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_add.mpr ⟨y, hy, b, by simp, rfl⟩
  have h := Finset.card_le_card hsub
  have hU : U.card = A.card :=
    Finset.card_image_of_injective _ (fun _ _ he => add_right_cancel he)
  rw [Finset.card_insert_of_notMem hnot, hU] at h
  exact h

private lemma row_sum_bound {A B : Finset Plane} (ha : A.Nonempty)
    (hb : B.Nonempty) (hb₂ : B.card ≤ 2) :
    A.card + B.card ≤ (A + B).card + 1 := by
  have hpos := Finset.card_pos.mpr hb
  by_cases h : B.card = 2
  · obtain ⟨b, c, hne, rfl⟩ := Finset.card_eq_two.mp h
    have h' := card_add_double A ha hne
    omega
  · have h' := card_add_ge_left A B hb
    omega

private lemma sum_rows_main {F Z : Finset Plane} (hZ : Z.card = 6)
    (hhex : IsHex Z) {v : Plane} (hv : v ≠ 0)
    {a : ℝ} (ha : a ∈ levels (crossMap v) F) :
    let h := crossMap v
    6 + ((row h F a).card - 1) * (levels h Z).card ≤
      ∑ t ∈ levels h Z, (row h F a + row h Z t).card := by
  let h := crossMap v
  have hpos := Finset.card_pos.mpr (row_nonempty ha)
  have hpoint : ∀ t ∈ levels h Z,
      (row h Z t).card + ((row h F a).card - 1) ≤
        (row h F a + row h Z t).card := by
    intro t ht
    have he := row_sum_bound (row_nonempty ha) (row_nonempty ht)
      (hex_row_le_two hhex hv t)
    change 0 < (row h F a).card at hpos
    change (row h F a).card + (row h Z t).card ≤
      (row h F a + row h Z t).card + 1 at he
    omega
  have hsum := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib, sum_row_card, hZ, Finset.sum_const,
    smul_eq_mul, Nat.mul_comm] at hsum
  exact hsum

private lemma outer_rows_bonus {F Z : Finset Plane} (hF : F.card = 6)
    (hZ : Z.card = 6) (h : Plane →ₗ[ℝ] ℝ)
    {a : ℝ} (ha : a ∈ levels h F) (b : ℕ)
    (hb : b = 0 ∨ (b = 1 ∧ ∀ t ∈ levels h Z, (row h Z t).card = 2)) :
    (∑ t ∈ levels h Z, (row h F a + row h Z t).card) +
      ((6 - (row h F a).card) + ((levels h F).erase a).card * b) ≤
      (F + Z).card := by
  let Y := levels h Z
  let X := levels h F
  have hyne : Y.Nonempty := by
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < Z.card by omega)
    exact ⟨h z, Finset.mem_image.mpr ⟨z, hz, rfl⟩⟩
  let lo := Y.min' hyne
  let hi := Y.max' hyne
  have hlo : lo ∈ Y := Finset.min'_mem _ _
  have hhi : hi ∈ Y := Finset.max'_mem _ _
  have hmin : ∀ t ∈ Y, lo ≤ t := fun t ht => Finset.min'_le _ _ ht
  have hmax : ∀ t ∈ Y, t ≤ hi := fun t ht => Finset.le_max' _ _ ht
  let g := fun x : ℝ => if x < a then x + lo else x + hi
  let M := Y.image fun t => a + t
  let O := (X.erase a).image g
  have hginj : Function.Injective g := by
    intro x y he
    have hle := hmin hi hhi
    unfold g at he
    split_ifs at he <;> linarith
  have hdis : Disjoint M O := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hu'
    obtain ⟨hne, hx⟩ := Finset.mem_erase.mp hx
    have h₁ := hmin t ht
    have h₂ := hmax t ht
    unfold g at he
    rcases lt_or_gt_of_ne hne with hxa | hxa
    · rw [if_pos hxa] at he
      linarith
    · rw [if_neg (not_lt.mpr hxa.le)] at he
      linarith
  have hlevel : ∀ x ∈ X, ∀ y ∈ Y, x + y ∈ levels h (F + Z) := by
    intro x hx y hy
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨f + z, Finset.mem_add.mpr
      ⟨f, hf, z, hz, rfl⟩, map_add h f z⟩
  have hsub : M ∪ O ⊆ levels h (F + Z) := by
    intro u hu
    rcases Finset.mem_union.mp hu with hu | hu
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
      exact hlevel a ha t ht
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      have hx' := (Finset.mem_erase.mp hx).2
      unfold g
      split
      · exact hlevel x hx' lo hlo
      · exact hlevel x hx' hi hhi
  let cost := fun u => (row h (F + Z) u).card
  have hmain : (∑ t ∈ Y, (row h F a + row h Z t).card) ≤
      ∑ u ∈ M, cost u := by
    unfold M
    rw [Finset.sum_image (fun _ _ _ _ he => add_left_cancel he)]
    exact Finset.sum_le_sum fun t _ => Finset.card_le_card (row_add_subset h F Z a t)
  have houter : (6 - (row h F a).card) + (X.erase a).card * b ≤
      ∑ u ∈ O, cost u := by
    unfold O
    rw [Finset.sum_image hginj.injOn]
    have hsum := sum_row_card h F
    rw [← Finset.add_sum_erase _ _ ha, hF] at hsum
    have he : 6 - (row h F a).card =
        ∑ x ∈ X.erase a, (row h F x).card := by
      change (row h F a).card + (∑ x ∈ X.erase a, (row h F x).card) = 6 at hsum
      omega
    have hc : (X.erase a).card * b = ∑ _x ∈ X.erase a, b := by
      rw [Finset.sum_const, smul_eq_mul]
    rw [he, hc, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x hx
    have hrow : ∀ y ∈ Y, (row h F x).card + b ≤ cost (x + y) := by
      intro y hy
      apply le_trans _ (Finset.card_le_card (row_add_subset h F Z x y))
      rcases hb with hb | ⟨hb, hd⟩
      · rw [hb, add_zero]
        exact card_add_ge_left _ _ (row_nonempty hy)
      · have hxy := row_sum_bound
          (row_nonempty (Finset.mem_erase.mp hx).2) (row_nonempty hy)
          (hd y hy).le
        rw [hd y hy] at hxy
        omega
    unfold g
    split
    · exact hrow lo hlo
    · exact hrow hi hhi
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := cost) (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_union hdis] at hle
  have htotal : (∑ t ∈ levels h (F + Z), cost t) = (F + Z).card :=
    sum_row_card h (F + Z)
  rw [htotal] at hle
  exact le_trans (Nat.add_le_add hmain houter) hle

private lemma outer_rows_bound {F Z : Finset Plane} (hF : F.card = 6)
    (hZ : Z.card = 6) (h : Plane →ₗ[ℝ] ℝ)
    {a : ℝ} (ha : a ∈ levels h F) :
    (∑ t ∈ levels h Z, (row h F a + row h Z t).card) +
      (6 - (row h F a).card) ≤ (F + Z).card := by
  simpa using outer_rows_bonus hF hZ h ha 0 (Or.inl rfl)

private lemma horizontal_baseline {F Z : Finset Plane}
    (hF : F.card = 6) (hZ : Z.card = 6) (hhex : IsHex Z)
    {v : Plane} (hv : v ≠ 0) {a : ℝ} (ha : a ∈ levels (crossMap v) F) :
    let h := crossMap v
    6 + ((row h F a).card - 1) * (levels h Z).card +
      (6 - (row h F a).card) ≤ (F + Z).card := by
  have hm := sum_rows_main hZ hhex hv ha
  have ho := outer_rows_bound hF hZ (crossMap v) ha
  exact le_trans (Nat.add_le_add_right hm _) ho

private lemma horizontal_many_levels {F Z : Finset Plane}
    (hF : F.card = 6) (hZ : Z.card = 6) (hhex : IsHex Z)
    {v : Plane} (hv : v ≠ 0) {a : ℝ} (ha : a ∈ levels (crossMap v) F)
    (hrow : 3 ≤ (row (crossMap v) F a).card)
    (hlev : 5 ≤ (levels (crossMap v) Z).card) :
    18 ≤ (F + Z).card := by
  have h := horizontal_baseline hF hZ hhex hv ha
  dsimp only at h
  have hm := Nat.mul_le_mul_left ((row (crossMap v) F a).card - 1) hlev
  omega

private lemma horizontal_four_large {F Z : Finset Plane}
    (hF : F.card = 6) (hZ : Z.card = 6) (hhex : IsHex Z)
    {v : Plane} (hv : v ≠ 0) {a : ℝ} (ha : a ∈ levels (crossMap v) F)
    (hrow : 4 ≤ (row (crossMap v) F a).card)
    (hlev : (levels (crossMap v) Z).card = 4) :
    18 ≤ (F + Z).card := by
  have h := horizontal_baseline hF hZ hhex hv ha
  dsimp only at h
  rw [hlev] at h
  omega

private lemma horizontal_three_large {F Z : Finset Plane}
    (hF : F.card = 6) (hZ : Z.card = 6) (hhex : IsHex Z)
    {v : Plane} (hv : v ≠ 0) {a : ℝ} (ha : a ∈ levels (crossMap v) F)
    (hrow : 5 ≤ (row (crossMap v) F a).card)
    (hlev : (levels (crossMap v) Z).card = 3) :
    18 ≤ (F + Z).card := by
  have h := horizontal_baseline hF hZ hhex hv ha
  dsimp only at h
  rw [hlev] at h
  omega

private lemma three_levels_all_double {Z : Finset Plane}
    (hZ : Z.card = 6) (hhex : IsHex Z)
    {v : Plane} (hv : v ≠ 0) (hlev : (levels (crossMap v) Z).card = 3) :
    ∀ t ∈ levels (crossMap v) Z, (row (crossMap v) Z t).card = 2 := by
  intro t ht
  have hle := hex_row_le_two hhex hv t
  by_contra hne
  have hlt : (row (crossMap v) Z t).card < 2 := by omega
  have h := Finset.sum_lt_sum
    (s := levels (crossMap v) Z) (f := fun u => (row (crossMap v) Z u).card)
    (g := fun _ => 2)
    (fun u _ => hex_row_le_two hhex hv u) ⟨t, ht, hlt⟩
  rw [sum_row_card, hZ, Finset.sum_const, smul_eq_mul, hlev] at h
  omega

private lemma four_levels_double_count {Z : Finset Plane}
    (hZ : Z.card = 6) (hhex : IsHex Z)
    {v : Plane} (hv : v ≠ 0) (hlev : (levels (crossMap v) Z).card = 4) :
    ((levels (crossMap v) Z).filter fun t =>
      (row (crossMap v) Z t).card = 2).card = 2 := by
  let Y := levels (crossMap v) Z
  let r := fun t => (row (crossMap v) Z t).card
  have hpoint : ∀ t ∈ Y, r t = 1 + if r t = 2 then 1 else 0 := by
    intro t ht
    have h₁ : 0 < r t := Finset.card_pos.mpr (row_nonempty ht)
    have h₂ : r t ≤ 2 := hex_row_le_two hhex hv t
    split <;> omega
  have hsum := Finset.sum_congr (s₁ := Y) rfl hpoint
  rw [Finset.sum_add_distrib, ← Finset.card_filter, Finset.sum_const,
    smul_eq_mul, mul_one] at hsum
  have hs : (∑ t ∈ Y, r t) = 6 := (sum_row_card (crossMap v) Z).trans hZ
  have hy : Y.card = 4 := hlev
  change (∑ t ∈ Y, r t) = Y.card + (Y.filter fun t => r t = 2).card at hsum
  rw [hs, hy] at hsum
  change (Y.filter fun t => r t = 2).card = 2
  omega

private lemma ap_three_row {F : Finset Plane} {p v : Plane} (hv : v ≠ 0)
    (hp : p ∈ F) (hp' : p + v ∈ F) (hp'' : p + v + v ∈ F) :
    3 ≤ (row (crossMap v) F (crossMap v p)).card := by
  have h₀ : p ≠ p + v := by
    intro he
    exact hv (add_left_cancel (show p + v = p + 0 by simpa using he.symm))
  have h₁ : p + v ≠ p + v + v := by
    intro he
    exact hv (add_left_cancel (show p + v + v = p + v + 0 by simpa using he.symm))
  have h₂ : p ≠ p + v + v := by
    intro he
    have hh : v + v = (0 : Plane) + 0 := by
      apply add_left_cancel (a := p)
      calc
        p + (v + v) = p + v + v := by abel
        _ = p := he.symm
        _ = p + (0 + 0) := by simp
    exact hv (double_injective hh)
  have hsub : ({p, p + v, p + v + v} : Finset Plane) ⊆
      row (crossMap v) F (crossMap v p) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact mem_row.mpr ⟨hp, rfl⟩
    · exact mem_row.mpr ⟨hp', by simp [map_add, crossMap_self]⟩
    · exact mem_row.mpr ⟨hp'', by simp [map_add, crossMap_self]⟩
  have hc : ({p, p + v, p + v + v} : Finset Plane).card = 3 := by
    simp [h₀, h₁, h₂]
  exact hc ▸ Finset.card_le_card hsub

private lemma ap_row_eq {F : Finset Plane} {p v : Plane} (hv : v ≠ 0)
    (hp : p ∈ F) (hp' : p + v ∈ F) (hp'' : p + v + v ∈ F)
    (hc : (row (crossMap v) F (crossMap v p)).card = 3) :
    row (crossMap v) F (crossMap v p) = {p, p + v, p + v + v} := by
  let A : Finset Plane := {p, p + v, p + v + v}
  have hsub : A ⊆ row (crossMap v) F (crossMap v p) := by
    intro x hx
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact mem_row.mpr ⟨hp, rfl⟩
    · exact mem_row.mpr ⟨hp', by simp [map_add, crossMap_self]⟩
    · exact mem_row.mpr ⟨hp'', by simp [map_add, crossMap_self]⟩
  have hA : 3 ≤ A.card := by
    have h := ap_three_row (F := A) (p := p) hv
      (by simp [A]) (by simp [A]) (by simp [A])
    exact le_trans h (Finset.card_le_card (row_subset _ _ _))
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

private lemma tight_step {A : Finset Plane} {k : Plane →ₗ[ℝ] ℝ}
    {u w b c : Plane} (hu : u ∈ A) (hw : w ∈ A) (hwu : w ≠ u)
    (hmin : ∀ x ∈ A, k u ≤ k x)
    (hnext : ∀ x ∈ A, x ≠ u → k w ≤ k x)
    (hbc : k b < k c)
    (htight : (A + ({b, c} : Finset Plane)).card ≤ A.card + 1) :
    c - b = w - u := by
  let U := A.image fun x => x + c
  have hnot : u + b ∉ U := by
    intro h
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp h
    have he' := congrArg k he
    simp only [map_add] at he'
    linarith [hmin x hx]
  have hsub : insert (u + b) U ⊆ A + ({b, c} : Finset Plane) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with hx | hx
    · rw [hx]
      exact Finset.mem_add.mpr ⟨u, hu, b, by simp, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_add.mpr ⟨y, hy, c, by simp, rfl⟩
  have hcard : U.card = A.card :=
    Finset.card_image_of_injective _ (fun _ _ e => add_right_cancel e)
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_insert_of_notMem hnot, hcard]
    exact htight)
  have hmem : w + b ∈ insert (u + b) U := by
    rw [heq]
    exact Finset.mem_add.mpr ⟨w, hw, b, by simp, rfl⟩
  rcases Finset.mem_insert.mp hmem with he | he
  · exact (hwu (add_right_cancel he)).elim
  obtain ⟨x, hx, he⟩ := Finset.mem_image.mp he
  have hxu : x = u := by
    by_contra h
    have he' := congrArg k he
    simp only [map_add] at he'
    linarith [hnext x hx h]
  subst x
  calc
    c - b = (u + c) - (u + b) := by abel
    _ = w - u := by rw [he]; abel

private lemma ordered_row_pair {h k : Plane →ₗ[ℝ] ℝ}
    (hinj : ∀ x y : Plane, h x = h y → k x = k y → x = y)
    {Z : Finset Plane} {t : ℝ} (hc : (row h Z t).card = 2) :
    ∃ b c : Plane, row h Z t = {b, c} ∧ k b < k c := by
  obtain ⟨b, c, hne, he⟩ := Finset.card_eq_two.mp hc
  have hb : b ∈ row h Z t := by rw [he]; simp
  have hc' : c ∈ row h Z t := by rw [he]; simp
  have hne' : k b ≠ k c := fun e =>
    hne (hinj b c ((mem_row.mp hb).2.trans (mem_row.mp hc').2.symm) e)
  rcases lt_or_gt_of_ne hne' with hk | hk
  · exact ⟨b, c, he, hk⟩
  · exact ⟨c, b, he.trans (Finset.pair_comm _ _), hk⟩

private lemma tight_gap_exists {A : Finset Plane} (hc : A.card = 3)
    (k : Plane →ₗ[ℝ] ℝ) :
    ∃ d : Plane, d ≠ 0 ∧ ∀ b c : Plane, k b < k c →
      (A + ({b, c} : Finset Plane)).card ≤ 4 → c - b = d := by
  obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image A k
    (Finset.card_pos.mp (by omega))
  have hne : (A.erase u).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hu, hc]
    decide
  obtain ⟨w, hw, hnext⟩ := Finset.exists_min_image (A.erase u) k hne
  obtain ⟨hwu, hw⟩ := Finset.mem_erase.mp hw
  refine ⟨w - u, sub_ne_zero.mpr hwu, ?_⟩
  intro b c hbc ht
  exact tight_step hu hw hwu hmin
    (fun x hx hxu => hnext x (Finset.mem_erase.mpr ⟨hxu, hx⟩))
    hbc (by omega)

private lemma three_common_large {A B Z : Finset Plane}
    {h k : Plane →ₗ[ℝ] ℝ}
    (hinj : ∀ x y : Plane, h x = h y → k x = k y → x = y)
    (ha : A.card = 3) (hb : B.card = 3)
    (hy : (levels h Z).card = 3)
    (hd : ∀ t ∈ levels h Z, (row h Z t).card = 2)
    (hchord : BoundedDiff Z)
    (hs : (∑ t ∈ levels h Z, (A + row h Z t).card) +
      (∑ t ∈ levels h Z, (B + row h Z t).card) ≤ 26) :
    ∃ t ∈ levels h Z, 5 ≤ (A + row h Z t).card ∧
      5 ≤ (B + row h Z t).card := by
  obtain ⟨d, hd0, hda⟩ := tight_gap_exists ha k
  obtain ⟨e, he0, heb⟩ := tight_gap_exists hb k
  have hna : A.Nonempty := Finset.card_pos.mp (by omega)
  have hnb : B.Nonempty := Finset.card_pos.mp (by omega)
  have hlow : ∀ t ∈ levels h Z,
      4 ≤ (A + row h Z t).card ∧ 4 ≤ (B + row h Z t).card := by
    intro t ht
    have h₁ := row_sum_bound hna (row_nonempty ht) (hd t ht).le
    have h₂ := row_sum_bound hnb (row_nonempty ht) (hd t ht).le
    rw [ha, hd t ht] at h₁
    rw [hb, hd t ht] at h₂
    omega
  have hcommon : ∃ t ∈ levels h Z, (A + row h Z t).card ≤ 4 ∧
      (B + row h Z t).card ≤ 4 := by
    by_contra! hn
    have hpoint : ∀ t ∈ levels h Z,
        9 ≤ (A + row h Z t).card + (B + row h Z t).card := by
      intro t ht
      obtain ⟨h₁, h₂⟩ := hlow t ht
      specialize hn t ht
      omega
    have hl := Finset.sum_le_sum hpoint
    rw [Finset.sum_const, smul_eq_mul, hy, Finset.sum_add_distrib] at hl
    omega
  obtain ⟨t, ht, htA, htB⟩ := hcommon
  obtain ⟨b, c, heq, hbc⟩ := ordered_row_pair hinj (hd t ht)
  rw [heq] at htA htB
  have hde := (hda b c hbc htA).symm.trans (heb b c hbc htB)
  subst e
  by_contra! hn
  have hsub : levels h Z ⊆ (diffFiber Z d).image h := by
    intro s hst
    obtain ⟨x, y, hxy, hlt⟩ := ordered_row_pair hinj (hd s hst)
    have hx : x ∈ row h Z s := by rw [hxy]; simp
    have hy' : y ∈ row h Z s := by rw [hxy]; simp
    have hgap : y - x = d := by
      by_cases hA : (A + row h Z s).card ≤ 4
      · rw [hxy] at hA
        exact hda x y hlt hA
      · have hB := hn s hst (by omega)
        rw [hxy] at hB
        exact heb x y hlt (by omega)
    refine Finset.mem_image.mpr ⟨y, mem_diffFiber.mpr
      ⟨(mem_row.mp hy').1, ?_⟩, (mem_row.mp hy').2⟩
    rw [← hgap, sub_sub_cancel]
    exact (mem_row.mp hx).1
  have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
  have hbound := hchord d hd0
  unfold diffMult at hbound
  omega

private lemma double_row_total {A Z : Finset Plane}
    {h : Plane →ₗ[ℝ] ℝ}
    (ha : A.card = 3) (hy : (levels h Z).card = 3)
    (hd : ∀ t ∈ levels h Z, (row h Z t).card = 2)
    {t : ℝ} (ht : t ∈ levels h Z) (ht' : 5 ≤ (A + row h Z t).card) :
    13 ≤ ∑ s ∈ levels h Z, (A + row h Z s).card := by
  have hna : A.Nonempty := Finset.card_pos.mp (by omega)
  have hlow : ∀ s ∈ levels h Z, 4 ≤ (A + row h Z s).card := by
    intro s hs
    have hl := row_sum_bound hna (row_nonempty hs) (hd s hs).le
    rw [ha, hd s hs] at hl
    omega
  have hl := Finset.sum_lt_sum hlow ⟨t, ht, ht'⟩
  rw [Finset.sum_const, smul_eq_mul, hy] at hl
  omega

private lemma two_row_path {F Z : Finset Plane} {h : Plane →ₗ[ℝ] ℝ}
    {a b t : ℝ} (hab : a < b)
    (ha : (row h F a).card = 3) (hb : (row h F b).card = 3)
    (hy : (levels h Z).card = 3)
    (hd : ∀ s ∈ levels h Z, (row h Z s).card = 2)
    (ht : t ∈ levels h Z)
    (hta : 5 ≤ (row h F a + row h Z t).card)
    (htb : 5 ≤ (row h F b + row h Z t).card) :
    18 ≤ (F + Z).card := by
  let Y := levels h Z
  let L := Y.filter fun s => s ≤ t
  let R := Y.filter fun s => t ≤ s
  let P := L.image fun s => a + s
  let Q := R.image fun s => b + s
  let cost := fun x => (row h (F + Z) x).card
  have hL : L ⊆ Y := Finset.filter_subset _ _
  have hR : R ⊆ Y := Finset.filter_subset _ _
  have hLt : t ∈ L := Finset.mem_filter.mpr ⟨ht, le_rfl⟩
  have hRt : t ∈ R := Finset.mem_filter.mpr ⟨ht, le_rfl⟩
  have hunion : L ∪ R = Y := by
    ext s
    simp only [L, R, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
    · intro hs
      rcases le_total s t with hst | hst
      · exact Or.inl ⟨hs, hst⟩
      · exact Or.inr ⟨hs, hst⟩
  have hinter : L ∩ R = {t} := by
    ext s
    rw [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨hs, hs'⟩
      exact le_antisymm (Finset.mem_filter.mp hs).2 (Finset.mem_filter.mp hs').2
    · rintro rfl
      exact ⟨hLt, hRt⟩
  have hsize := Finset.card_union_add_card_inter L R
  rw [hunion, hinter, Finset.card_singleton] at hsize
  have hY : Y.card = 3 := hy
  have hdis : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨w, hw, he⟩ := Finset.mem_image.mp hx'
    have hu' := (Finset.mem_filter.mp hu).2
    have hw' := (Finset.mem_filter.mp hw).2
    linarith
  have hblock : ∀ (x : ℝ) (U : Finset ℝ), (row h F x).card = 3 →
      U ⊆ Y → t ∈ U → 5 ≤ (row h F x + row h Z t).card →
      4 * U.card + 1 ≤ ∑ s ∈ U.image (fun s => x + s), cost s := by
    intro x U hx hU htu htx
    rw [Finset.sum_image (fun _ _ _ _ e => add_left_cancel e)]
    have hnx : (row h F x).Nonempty := Finset.card_pos.mp (by omega)
    have hpoint : ∀ s ∈ U, 4 ≤ cost (x + s) := by
      intro s hs
      have h₁ := row_sum_bound hnx (row_nonempty (hU hs)) (hd s (hU hs)).le
      have h₂ := Finset.card_le_card (row_add_subset h F Z x s)
      rw [hx, hd s (hU hs)] at h₁
      unfold cost
      omega
    have hstrict : 4 < cost (x + t) :=
      lt_of_lt_of_le htx (Finset.card_le_card (row_add_subset h F Z x t))
    have hl := Finset.sum_lt_sum hpoint ⟨t, htu, hstrict⟩
    rw [Finset.sum_const, smul_eq_mul] at hl
    omega
  have hp : 4 * L.card + 1 ≤ ∑ s ∈ P, cost s :=
    hblock a L ha hL hLt hta
  have hq : 4 * R.card + 1 ≤ ∑ s ∈ Q, cost s :=
    hblock b R hb hR hRt htb
  have hlevel : ∀ x : ℝ, (row h F x).card = 3 →
      ∀ s ∈ Y, x + s ∈ levels h (F + Z) := by
    intro x hx s hs
    obtain ⟨f, hf⟩ := Finset.card_pos.mp (show 0 < (row h F x).card by omega)
    obtain ⟨z, hz⟩ := row_nonempty hs
    obtain ⟨hf, hf'⟩ := mem_row.mp hf
    obtain ⟨hz, hz'⟩ := mem_row.mp hz
    exact Finset.mem_image.mpr ⟨f + z,
      Finset.mem_add.mpr ⟨f, hf, z, hz, rfl⟩, by rw [map_add, hf', hz']⟩
  have hsub : P ∪ Q ⊆ levels h (F + Z) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
      exact hlevel a ha s (hL hs)
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
      exact hlevel b hb s (hR hs)
  have hl := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := cost) (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_union hdis] at hl
  have htot : (∑ s ∈ levels h (F + Z), cost s) = (F + Z).card :=
    sum_row_card h (F + Z)
  rw [htot] at hl
  omega

private lemma horizontal_three_small {F Z : Finset Plane}
    (hF : F.card = 6) (hZ : Z.card = 6) (hhex : IsHex Z)
    {p v : Plane} (hv : v ≠ 0)
    (hp : p ∈ F) (hp' : p + v ∈ F) (hp'' : p + v + v ∈ F)
    (hrow : (row (crossMap v) F (crossMap v p)).card ≤ 4)
    (hlev : (levels (crossMap v) Z).card = 3)
    (hdbl : ∀ t ∈ levels (crossMap v) Z, (row (crossMap v) Z t).card = 2)
    (hchord : BoundedDiff Z) :
    18 ≤ (F + Z).card := by
  let h := crossMap v
  let a := h p
  let X := levels h F
  let Y := levels h Z
  let C := fun x => ∑ t ∈ Y, (row h F x + row h Z t).card
  have ha : a ∈ X := Finset.mem_image.mpr ⟨p, hp, rfl⟩
  have hy : Y.card = 3 := hlev
  have hd : ∀ t ∈ Y, (row h Z t).card = 2 := hdbl
  have h₀ : 3 ≤ (row h F a).card := ap_three_row hv hp hp' hp''
  change (row h F a).card ≤ 4 at hrow
  obtain ⟨k, hk, he⟩ := axis_coordinate hv
  have hinj : ∀ x y : Plane, h x = h y → k x = k y → x = y := by
    intro x y hxy hxy'
    have e := he x y hxy
    rw [hxy', sub_self, zero_smul, add_zero] at e
    exact e
  by_contra! hs
  have houter : ∀ x ∈ X, C x + ((6 - (row h F x).card) +
      (X.erase x).card) ≤ (F + Z).card := by
    intro x hx
    have hl := outer_rows_bonus hF hZ h hx 1 (Or.inr ⟨rfl, hd⟩)
    rw [mul_one] at hl
    exact hl
  have hsum := sum_row_card h F
  rw [← Finset.add_sum_erase _ _ ha, hF] at hsum
  change (row h F a).card + (∑ x ∈ X.erase a, (row h F x).card) = 6 at hsum
  have hother : (X.erase a).Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty] at hsum
    omega
  have hpos := Finset.card_pos.mpr hother
  have hmain : 6 + ((row h F a).card - 1) * 3 ≤ C a := by
    have hl := sum_rows_main hZ hhex hv ha
    dsimp only at hl
    rw [hlev] at hl
    exact hl
  have hoa := houter a ha
  have hca : (row h F a).card = 3 := by omega
  have hCa : 13 ≤ C a := by
    by_contra! hn
    have hcc : C a + C a ≤ 26 := by omega
    obtain ⟨t, ht, hta, _⟩ :=
      three_common_large hinj hca hca hy hd hchord hcc
    exact (not_le.mpr hn) (double_row_total hca hy hd ht hta)
  have hsingle : (X.erase a).card = 1 := by omega
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hsingle
  have hbm : b ∈ X.erase a := by rw [hb]; simp
  obtain ⟨hba, hbx⟩ := Finset.mem_erase.mp hbm
  rw [hb, Finset.sum_singleton] at hsum
  have hcb : (row h F b).card = 3 := by omega
  have hob := houter b hbx
  have hcount : (X.erase b).card = 1 := by
    rw [Finset.card_erase_of_mem hbx]
    rw [Finset.card_erase_of_mem ha] at hsingle
    exact hsingle
  have hcc : C a + C b ≤ 26 := by omega
  obtain ⟨t, ht, hta, htb⟩ :=
    three_common_large hinj hca hcb hy hd hchord hcc
  rcases lt_or_gt_of_ne hba with hlt | hlt
  · exact (not_le.mpr hs) (two_row_path hlt hcb hca hy hd ht htb hta)
  · exact (not_le.mpr hs) (two_row_path hlt hca hcb hy hd ht hta htb)

private lemma block_card (h : Plane →ₗ[ℝ] ℝ) (F Z : Finset Plane) (a : ℝ) :
    (row h F a + Z).card =
      ∑ t ∈ levels h Z, (row h F a + row h Z t).card := by
  let A := row h F a
  have hm : ∀ x ∈ A + Z, h x - a ∈ levels h Z := by
    intro x hx
    obtain ⟨f, hf, z, hz, rfl⟩ := Finset.mem_add.mp hx
    have hf' := (mem_row.mp hf).2
    exact Finset.mem_image.mpr ⟨z, hz, by rw [map_add, hf']; ring⟩
  have he := card_eq_sum_fiber (A + Z) (levels h Z) (fun x => h x - a) hm
  refine he.trans (Finset.sum_congr rfl ?_)
  intro t ht
  have hfilt : ((A + Z).filter fun x => h x - a = t) = A + row h Z t := by
    ext x
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hx, hx'⟩
      obtain ⟨f, hf, z, hz, rfl⟩ := Finset.mem_add.mp hx
      rw [map_add, (mem_row.mp hf).2] at hx'
      exact Finset.mem_add.mpr ⟨f, hf, z, mem_row.mpr ⟨hz, by linarith⟩, rfl⟩
    · intro hx
      obtain ⟨f, hf, z, hz, rfl⟩ := Finset.mem_add.mp hx
      obtain ⟨hz, hz'⟩ := mem_row.mp hz
      exact ⟨Finset.mem_add.mpr ⟨f, hf, z, hz, rfl⟩,
        by rw [map_add, (mem_row.mp hf).2, hz']; ring⟩
  exact congrArg Finset.card hfilt

private lemma ap_row_card {F : Finset Plane} {p v : Plane} (hv : v ≠ 0)
    (hp : p ∈ F) (hp' : p + v ∈ F) (hp'' : p + v + v ∈ F)
    (hrow : row (crossMap v) F (crossMap v p) = {p, p + v, p + v + v}) :
    (row (crossMap v) F (crossMap v p)).card = 3 := by
  have hl := ap_three_row hv hp hp' hp''
  have hu : (row (crossMap v) F (crossMap v p)).card ≤ 3 := by
    rw [hrow]
    have h₁ := Finset.card_insert_le p ({p + v, p + v + v} : Finset Plane)
    have h₂ := Finset.card_insert_le (p + v) ({p + v + v} : Finset Plane)
    rw [Finset.card_singleton] at h₂
    omega
  omega

private lemma four_row_shape {F Z : Finset Plane}
    (hF : F.card = 6) (hZ : Z.card = 6) (hhex : IsHex Z)
    {p v : Plane} (hv : v ≠ 0)
    (hp : p ∈ F) (hp' : p + v ∈ F) (hp'' : p + v + v ∈ F)
    (hrow : row (crossMap v) F (crossMap v p) = {p, p + v, p + v + v})
    (hlev : (levels (crossMap v) Z).card = 4)
    (hs : (F + Z).card = 17) :
    let h := crossMap v
    (row h F (h p) + Z).card = 14 ∧
    ∀ t ∈ levels h Z, ∃ u ∈ row h Z t, ∀ z ∈ row h Z t, z = u ∨ z = u + v := by
  let h := crossMap v
  let A := row h F (h p)
  let Y := levels h Z
  have ha : h p ∈ levels h F := Finset.mem_image.mpr ⟨p, hp, rfl⟩
  have hA : A.card = 3 := ap_row_card hv hp hp' hp'' hrow
  have hY : Y.card = 4 := hlev
  have hupper : (∑ t ∈ Y, (A + row h Z t).card) ≤ 14 := by
    have hl := outer_rows_bound hF hZ h ha
    change (∑ t ∈ Y, (A + row h Z t).card) + (6 - A.card) ≤ (F + Z).card at hl
    omega
  have hpoint : ∀ t ∈ Y, (row h Z t).card + 2 ≤ (A + row h Z t).card := by
    intro t ht
    have hna : A.Nonempty := Finset.card_pos.mp (by omega)
    have hl := row_sum_bound hna (row_nonempty ht) (hex_row_le_two hhex hv t)
    rw [hA] at hl
    omega
  have hbase : (∑ t ∈ Y, ((row h Z t).card + 2)) = 14 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hY]
    have he : (∑ t ∈ Y, (row h Z t).card) = 6 := (sum_row_card h Z).trans hZ
    rw [he]
  have heq : (∑ t ∈ Y, (A + row h Z t).card) = 14 := by
    have hl := Finset.sum_le_sum hpoint
    omega
  refine ⟨(block_card h F Z (h p)).trans heq, ?_⟩
  intro t ht
  have htight : (A + row h Z t).card ≤ (row h Z t).card + 2 := by
    by_contra! hn
    have hl := Finset.sum_lt_sum hpoint ⟨t, ht, hn⟩
    omega
  have hc : (row h Z t).card ≤ 2 := hex_row_le_two hhex hv t
  have hpos : 0 < (row h Z t).card := Finset.card_pos.mpr (row_nonempty ht)
  by_cases hc₂ : (row h Z t).card = 2
  · obtain ⟨k, hk, hker⟩ := axis_coordinate hv
    have hinj : ∀ x y : Plane, h x = h y → k x = k y → x = y := by
      intro x y hxy hxy'
      have e := hker x y hxy
      rw [hxy', sub_self, zero_smul, add_zero] at e
      exact e
    obtain ⟨b, c, hbc, hlt⟩ := ordered_row_pair hinj hc₂
    have hAe : A = {p, p + v, p + v + v} := hrow
    have hpA : p ∈ A := by rw [hAe]; simp
    have hpA' : p + v ∈ A := by rw [hAe]; simp
    have hne : p + v ≠ p := by
      intro e
      have e' := congrArg k e
      rw [map_add, hk] at e'
      linarith
    have hmin : ∀ x ∈ A, k p ≤ k x := by
      intro x hx
      rw [hAe] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx | hx
      · exact le_of_eq (congrArg k hx.symm)
      · simp only [hx, map_add, hk]
        linarith
      · simp only [hx, map_add, hk]
        linarith
    have hnext : ∀ x ∈ A, x ≠ p → k (p + v) ≤ k x := by
      intro x hx hxp
      rw [hAe] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx | hx
      · exact (hxp hx).elim
      · rw [hx]
      · simp only [hx, map_add, hk]
        linarith
    rw [hc₂, hbc] at htight
    have hgap := tight_step hpA hpA' hne hmin hnext hlt (by omega)
    have hcv : c = b + v := by
      have e : c - b = v := hgap.trans (by abel)
      calc
        c = (c - b) + b := by abel
        _ = _ := by rw [e]; abel
    refine ⟨b, by rw [hbc]; simp, ?_⟩
    intro z hz
    rw [hbc, hcv] at hz
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hz
  · have hc₁ : (row h Z t).card = 1 := by omega
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hc₁
    refine ⟨u, by rw [hu]; simp, ?_⟩
    intro z hz
    left
    rw [hu, Finset.mem_singleton] at hz
    exact hz

private lemma nearest_outer_height {a x y l u t : ℝ}
    (hx : x ≠ a) (hy : y ≠ a)
    (hnear : |x - a| ≤ |y - a|)
    (hl : l ≤ t) (hu : t ≤ u)
    (he : x + t = y + (if y < a then l else u)) :
    y = x ∧ t = (if x < a then l else u) := by
  rcases lt_or_gt_of_ne hx with hx | hx <;>
    rcases lt_or_gt_of_ne hy with hy | hy
  · rw [if_pos hy] at he
    rw [if_pos hx]
    rw [abs_of_neg (sub_neg.mpr hx), abs_of_neg (sub_neg.mpr hy)] at hnear
    constructor <;> linarith
  · rw [if_neg (not_lt.mpr hy.le)] at he
    exfalso
    linarith
  · rw [if_pos hy] at he
    exfalso
    linarith
  · rw [if_neg (not_lt.mpr hy.le)] at he
    rw [if_neg (not_lt.mpr hx.le)]
    rw [abs_of_pos (sub_pos.mpr hx), abs_of_pos (sub_pos.mpr hy)] at hnear
    constructor <;> linarith

set_option maxHeartbeats 1000000 in
private lemma forced_outer_shift {F Z : Finset Plane}
    (hF : F.card = 6) (hZ : Z.card = 6)
    {h : Plane →ₗ[ℝ] ℝ} {p v : Plane}
    (hrow : row h F (h p) = {p, p + v, p + v + v})
    (hA : (row h F (h p)).card = 3)
    (hmain : (row h F (h p) + Z).card = 14)
    (hs : (F + Z).card = 17) :
    ∃ r q : Plane, h r ≠ 0 ∧ q ∈ Z ∧
      (∀ z ∈ Z, h z = h q → z = q) ∧
      ∀ z ∈ Z, h z ≠ h q → ∃ w ∈ Z, ∃ j : ℤ,
        0 ≤ j ∧ j ≤ 2 ∧ r + z = w + j • v := by
  let A := row h F (h p)
  let U := F \ A
  have hsub : A ⊆ F := row_subset _ _ _
  have hAc : A.card = 3 := hA
  have hUc : U.card = 3 := by
    unfold U
    rw [Finset.card_sdiff_of_subset hsub, hF, hAc]
  have hne : ∀ x ∈ U, h x ≠ h p := by
    intro x hx he
    obtain ⟨hx, hx'⟩ := Finset.mem_sdiff.mp hx
    exact hx' (mem_row.mpr ⟨hx, he⟩)
  have hZn : Z.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨l, hl, hmin⟩ := Finset.exists_min_image Z h hZn
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image Z h hZn
  let b := fun x : Plane => if h x < h p then l else u
  have hb : ∀ x : Plane, b x ∈ Z := by
    intro x
    unfold b
    split <;> assumption
  have hbh : ∀ x : Plane, h (b x) = if h x < h p then h l else h u := by
    intro x
    unfold b
    split <;> rfl
  have hsep : ∀ x ∈ U, ∀ z ∈ Z, h (x + b x) ≠ h p + h z := by
    intro x hx z hz he
    rw [map_add, hbh] at he
    rcases lt_or_gt_of_ne (hne x hx) with hlt | hlt
    · rw [if_pos hlt] at he
      linarith [hmin z hz]
    · rw [if_neg (not_lt.mpr hlt.le)] at he
      linarith [hmax z hz]
  let g := fun x : Plane => x + b x
  have hinj : Function.Injective g := by
    intro x y he
    change x + b x = y + b y at he
    have hh := congrArg h he
    simp only [map_add, hbh] at hh
    have hxy : h x = h y := by
      have hlu := hmin u hu
      split_ifs at hh <;> linarith
    have hbe : b x = b y := by unfold b; rw [hxy]
    rw [hbe] at he
    exact add_right_cancel he
  let O := U.image g
  have hOc : O.card = 3 := by
    unfold O
    rw [Finset.card_image_of_injective _ hinj, hUc]
  have hdis : Disjoint (A + Z) O := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
    obtain ⟨a, ha, z, hz, he⟩ := Finset.mem_add.mp hx
    apply hsep y hy z hz
    change h (g y) = _
    rw [← he, map_add, (mem_row.mp ha).2]
  have hall : (A + Z) ∪ O = F + Z := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨a, ha, z, hz, rfl⟩ := Finset.mem_add.mp hx
        exact Finset.mem_add.mpr ⟨a, hsub ha, z, hz, rfl⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_add.mpr ⟨y, (Finset.mem_sdiff.mp hy).1, b y, hb y, rfl⟩
    · have hM : (A + Z).card = 14 := hmain
      rw [Finset.card_union_of_disjoint hdis, hM, hOc, hs]
  obtain ⟨f, hf, hnear⟩ := Finset.exists_min_image U
    (fun x => |h x - h p|) (Finset.card_pos.mp (by omega))
  have hfn := hne f hf
  have hkey : ∀ x ∈ U, h x = h f → ∀ z ∈ Z, ∀ y ∈ U,
      x + z = g y → h y = h f ∧ h z = h (b f) := by
    intro x hx hxf z hz y hy he
    have he' := congrArg h he
    change h (x + z) = h (y + b y) at he'
    rw [map_add, map_add, hxf, hbh] at he'
    rw [hbh]
    exact nearest_outer_height hfn (hne y hy) (hnear y hy)
      (hmin z hz) (hmax z hz) he'
  have hcover : ∀ x ∈ U, ∀ z ∈ Z, x + z ∈ (A + Z) ∪ O := by
    intro x hx z hz
    rw [hall]
    exact Finset.mem_add.mpr ⟨x, (Finset.mem_sdiff.mp hx).1, z, hz, rfl⟩
  have htop : ∀ z ∈ Z, h z = h (b f) → z = b f := by
    intro z hz hzt
    by_contra hneq
    obtain ⟨k, hk, _⟩ := axis_coordinate (sub_ne_zero.mpr hneq)
    let Q := U.filter fun x => h x = h f
    have hQ : Q.Nonempty := ⟨f, Finset.mem_filter.mpr ⟨hf, rfl⟩⟩
    obtain ⟨x, hx, hmaxQ⟩ := Finset.exists_max_image Q k hQ
    obtain ⟨hxU, hxf⟩ := Finset.mem_filter.mp hx
    rcases Finset.mem_union.mp (hcover x hxU z hz) with hm | ho
    · obtain ⟨a, ha, w, hw, he⟩ := Finset.mem_add.mp hm
      apply hsep f hf w hw
      have e := congrArg h he
      rw [map_add, map_add, (mem_row.mp ha).2, hxf, hzt] at e
      rw [map_add]
      exact e.symm
    · obtain ⟨y, hy, he⟩ := Finset.mem_image.mp ho
      have hyf := (hkey x hxU hxf z hz y hy he.symm).1
      have hyQ : y ∈ Q := Finset.mem_filter.mpr ⟨hy, hyf⟩
      have hbe : b y = b f := by unfold b; rw [hyf]
      have e := congrArg k he
      change k (y + b y) = k (x + z) at e
      rw [map_add, map_add, hbe] at e
      rw [map_sub] at hk
      linarith [hmaxQ y hyQ]
  refine ⟨f - p, b f, ?_, hb f, htop, ?_⟩
  · rw [map_sub]
    exact sub_ne_zero.mpr hfn
  intro z hz hzt
  rcases Finset.mem_union.mp (hcover f hf z hz) with hm | ho
  · obtain ⟨a, ha, w, hw, he⟩ := Finset.mem_add.mp hm
    change a ∈ row h F (h p) at ha
    rw [hrow] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    refine ⟨w, hw, ?_⟩
    rcases ha with ha | ha | ha <;> rw [ha] at he
    · refine ⟨0, by norm_num, by norm_num, ?_⟩
      rw [zero_smul, add_zero]
      calc
        f - p + z = (f + z) - p := by abel
        _ = w := by rw [← he]; abel
    · refine ⟨1, by norm_num, by norm_num, ?_⟩
      rw [one_smul]
      calc
        f - p + z = (f + z) - p := by abel
        _ = w + v := by rw [← he]; abel
    · refine ⟨2, by norm_num, by norm_num, ?_⟩
      rw [show (2 : ℤ) = 1 + 1 by norm_num, add_smul, one_smul]
      calc
        f - p + z = (f + z) - p := by abel
        _ = w + (v + v) := by rw [← he]; abel
  · obtain ⟨y, hy, he⟩ := Finset.mem_image.mp ho
    exact (hzt (hkey f hf rfl z hz y hy he.symm).2).elim

private lemma four_level_chain {Y : Finset ℝ} {D T : ℝ}
    (hc : Y.card = 4) (hD : D ≠ 0)
    (hstep : ∀ t ∈ Y, t ≠ T → t + D ∈ Y) :
    ∃ a : ℝ, Y = {a, a + D, a + D + D, a + D + D + D} ∧
      a + D + D + D = T := by
  have hex : ∃ a ∈ Y, a ≠ T ∧ a + D ≠ T ∧ a + D + D ≠ T := by
    by_contra! hn
    have hsub : Y ⊆ ({T, T - D, T - D - D} : Finset ℝ) := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases h₁ : a = T
      · exact Or.inl h₁
      by_cases h₂ : a + D = T
      · exact Or.inr (Or.inl (by linarith))
      have h₃ := hn a ha h₁ h₂
      exact Or.inr (Or.inr (by linarith))
    have hl := Finset.card_le_card hsub
    have h₁ := Finset.card_insert_le T ({T - D, T - D - D} : Finset ℝ)
    have h₂ := Finset.card_insert_le (T - D) ({T - D - D} : Finset ℝ)
    rw [Finset.card_singleton] at h₂
    omega
  obtain ⟨a, ha, h₀, h₁, h₂⟩ := hex
  have ha₁ := hstep a ha h₀
  have ha₂ := hstep _ ha₁ h₁
  have ha₃ := hstep _ ha₂ h₂
  have hn₁ : a ≠ a + D := by intro e; apply hD; linarith
  have hn₂ : a ≠ a + D + D := by intro e; apply hD; linarith
  have hn₃ : a ≠ a + D + D + D := by intro e; apply hD; linarith
  have hn₄ : a + D ≠ a + D + D := by intro e; apply hD; linarith
  have hn₅ : a + D ≠ a + D + D + D := by intro e; apply hD; linarith
  have hn₆ : a + D + D ≠ a + D + D + D := by intro e; apply hD; linarith
  have he : Y = {a, a + D, a + D + D, a + D + D + D} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    · simp [hc, hn₁, hn₂, hn₃, hn₄, hn₅, hn₆]
  refine ⟨a, he, ?_⟩
  by_contra hn
  have hm := hstep _ ha₃ hn
  rw [he] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with e | e | e | e <;> apply hD <;> linarith

private lemma row_shift_index {Z : Finset Plane}
    {h : Plane →ₗ[ℝ] ℝ} {v r q x y : Plane}
    (hv : v ≠ 0) (hv0 : h v = 0)
    (hx : x ∈ Z) (hy : y ∈ Z) (hxt : h x ≠ h q)
    (hxy : h x + h r = h y)
    (hshape : ∀ z ∈ Z, h z = h y → z = y ∨ z = y + v)
    (hmove : ∀ z ∈ Z, h z ≠ h q → ∃ w ∈ Z, ∃ j : ℤ,
        0 ≤ j ∧ j ≤ 2 ∧ r + z = w + j • v) :
    ∃ i : ℤ, 0 ≤ i ∧ i ≤ 3 ∧ r + x = y + i • v ∧
      (x + v ∈ Z → y + v ∉ Z → i ≤ 1) := by
  have hrep : ∀ z ∈ Z, h z = h x →
      ∃ i : ℤ, 0 ≤ i ∧ i ≤ 3 ∧ r + z = y + i • v ∧
        (y + v ∉ Z → i ≤ 2) := by
    intro z hz hzx
    obtain ⟨w, hw, j, hj₀, hj₂, he⟩ :=
      hmove z hz (by rw [hzx]; exact hxt)
    have hw' : h w = h y := by
      have e := congrArg h he
      simp only [map_add, map_zsmul, hv0, smul_zero, add_zero] at e
      linarith
    rcases hshape w hw hw' with hew | hew
    · subst w
      exact ⟨j, hj₀, by omega, he, fun _ => hj₂⟩
    · subst w
      refine ⟨j + 1, by omega, by omega, ?_, fun hn => (hn hw).elim⟩
      rw [he, add_smul, one_smul]
      abel
  obtain ⟨i, hi, hi', he, _⟩ := hrep x hx rfl
  refine ⟨i, hi, hi', he, ?_⟩
  intro hxv hyv
  obtain ⟨j, hj, hj', he', hj₂⟩ :=
    hrep (x + v) hxv (by rw [map_add, hv0, add_zero])
  obtain ⟨k, hk, _⟩ := axis_coordinate hv
  have e₁ := congrArg k he
  have e₂ := congrArg k he'
  simp only [map_add, map_zsmul] at e₁ e₂
  simp only [zsmul_eq_mul, hk, mul_one] at e₁ e₂
  have e : (i : ℝ) + 1 = (j : ℝ) := by linarith
  have e' : i + 1 = j := by exact_mod_cast e
  specialize hj₂ hyv
  omega

set_option maxHeartbeats 800000 in
private lemma middle_row_indices {Z : Finset Plane} (hhex : IsHex Z)
    {h : Plane →ₗ[ℝ] ℝ} {v r x y z : Plane} {i j : ℤ}
    (hv : v ≠ 0) (hv0 : h v = 0)
    (hx : x ∈ Z) (hy : y ∈ Z) (hz : z ∈ Z)
    (hxy : h x ≠ h y) (hzy : h z ≠ h y)
    (hi : r + x = y + i • v) (hj : r + y = z + j • v) :
    (y + v ∈ Z → i = j + 1 ∧ x + v ∉ Z ∧ z + v ∉ Z) ∧
    (x + v ∈ Z → z + v ∈ Z → i < j - 2 ∨ j < i) := by
  have hxne : x ≠ y := fun e => hxy (congrArg h e)
  have hzne : z ≠ y := fun e => hzy (congrArg h e)
  have hxvne : x + v ≠ y := by
    intro e
    have e' := congrArg h e
    rw [map_add, hv0, add_zero] at e'
    exact hxy e'
  have hzvne : z + v ≠ y := by
    intro e
    have e' := congrArg h e
    rw [map_add, hv0, add_zero] at e'
    exact hzy e'
  have hlin : ∀ l : Plane →L[ℝ] ℝ,
      l x + l z = l y + l y + ((i : ℝ) - (j : ℝ)) * l v := by
    intro l
    have e₁ := congrArg l hi
    have e₂ := congrArg l hj
    simp only [map_add, map_zsmul] at e₁ e₂
    simp only [zsmul_eq_mul] at e₁ e₂
    linarith
  obtain ⟨l, hl⟩ := hex_exposing hhex hy
  have hlx := hl x hx hxne
  have hlz := hl z hz hzne
  have hlow : ((i : ℝ) - (j : ℝ)) * l v < 0 := by
    linarith [hlin l]
  constructor
  · intro hyv
    have hvne : y + v ≠ y := by
      intro e
      exact hv (add_left_cancel (show y + v = y + 0 by simpa using e))
    have hlv : l v < 0 := by
      have hl' := hl _ hyv hvne
      rw [map_add] at hl'
      linarith
    have hij : (j : ℝ) < i := by
      by_contra! hn
      have hm := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hn) hlv.le
      linarith
    obtain ⟨m, hm⟩ := hex_exposing hhex hyv
    have hmv : 0 < m v := by
      have hm' := hm _ hy hvne.symm
      rw [map_add] at hm'
      linarith
    have hmx : m x < m y + m v := by
      have hm' := hm x hx (by
        intro e
        have e' := congrArg h e
        rw [map_add, hv0, add_zero] at e'
        exact hxy e')
      rwa [map_add] at hm'
    have hmz : m z < m y + m v := by
      have hm' := hm z hz (by
        intro e
        have e' := congrArg h e
        rw [map_add, hv0, add_zero] at e'
        exact hzy e')
      rwa [map_add] at hm'
    have hupper : (i : ℝ) - j < 2 := by
      apply lt_of_mul_lt_mul_right _ hmv.le
      linarith [hlin m]
    have hij' : j < i := by exact_mod_cast hij
    have hupper' : i - j < 2 := by exact_mod_cast hupper
    have he : i = j + 1 := by omega
    have he' : (i : ℝ) - j = 1 := by
      rw [he]
      push_cast
      ring
    have hmrel := hlin m
    rw [he', one_mul] at hmrel
    refine ⟨he, ?_, ?_⟩
    · intro hxv
      have hm' := hm _ hxv (fun e => hxne (add_right_cancel e))
      rw [map_add, map_add] at hm'
      linarith
    · intro hzv
      have hm' := hm _ hzv (fun e => hzne (add_right_cancel e))
      rw [map_add, map_add] at hm'
      linarith
  · intro hxv hzv
    have hlx' := hl _ hxv hxvne
    have hlz' := hl _ hzv hzvne
    rw [map_add] at hlx' hlz'
    have hhigh : ((i : ℝ) - j + 2) * l v < 0 := by
      linarith [hlin l]
    by_contra! hn
    have h₁ : (j : ℝ) - 2 ≤ i := by exact_mod_cast hn.1
    have h₂ : (i : ℝ) ≤ j := by exact_mod_cast hn.2
    rcases le_total (l v) 0 with hv' | hv'
    · have hm := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h₂) hv'
      linarith
    · have hm := mul_nonneg (show 0 ≤ (i : ℝ) - j + 2 by linarith) hv'
      linarith

set_option maxHeartbeats 1200000 in
private lemma four_shift_impossible {Z : Finset Plane} (hhex : IsHex Z)
    {h : Plane →ₗ[ℝ] ℝ} {v r q : Plane}
    (hv : v ≠ 0) (hv0 : h v = 0) (hr : h r ≠ 0)
    (hlev : (levels h Z).card = 4)
    (hdbl : ((levels h Z).filter fun t => (row h Z t).card = 2).card = 2)
    (hshape : ∀ t ∈ levels h Z, ∃ u ∈ row h Z t,
      ∀ z ∈ row h Z t, z = u ∨ z = u + v)
    (htop : ∀ z ∈ Z, h z = h q → z = q)
    (hmove : ∀ z ∈ Z, h z ≠ h q → ∃ w ∈ Z, ∃ j : ℤ,
        0 ≤ j ∧ j ≤ 2 ∧ r + z = w + j • v) : False := by
  let Y := levels h Z
  let D := h r
  have hD : D ≠ 0 := hr
  have hstep : ∀ t ∈ Y, t ≠ h q → t + D ∈ Y := by
    intro t ht htq
    obtain ⟨x, hx⟩ := row_nonempty ht
    obtain ⟨hx, hxt⟩ := mem_row.mp hx
    obtain ⟨w, hw, j, _, _, he⟩ := hmove x hx (by rw [hxt]; exact htq)
    have e := congrArg h he
    simp only [map_add, map_zsmul, hv0, smul_zero, add_zero, hxt] at e
    refine Finset.mem_image.mpr ⟨w, hw, ?_⟩
    unfold D
    linarith
  obtain ⟨a, hY, hT⟩ := four_level_chain hlev hD hstep
  let b := a + D
  let c := b + D
  let d := c + D
  have hdq : d = h q := hT
  have hYe : Y = {a, b, c, d} := hY
  have ha : a ∈ Y := by rw [hYe]; simp
  have hb : b ∈ Y := by rw [hYe]; simp
  have hc : c ∈ Y := by rw [hYe]; simp
  have hd : d ∈ Y := by rw [hYe]; simp
  have hab : a ≠ b := by unfold b; intro e; apply hD; linarith
  have hbc : b ≠ c := by unfold c; intro e; apply hD; linarith
  have hcd : c ≠ d := by unfold d; intro e; apply hD; linarith
  have had : a ≠ d := by unfold d c b; intro e; apply hD; linarith
  have hbd : b ≠ d := by unfold d c; intro e; apply hD; linarith
  obtain ⟨x, hx, sx⟩ := hshape a ha
  obtain ⟨y, hy, sy⟩ := hshape b hb
  obtain ⟨z, hz, sz⟩ := hshape c hc
  obtain ⟨w, hw, sw⟩ := hshape d hd
  obtain ⟨hxZ, hxa⟩ := mem_row.mp hx
  obtain ⟨hyZ, hyb⟩ := mem_row.mp hy
  obtain ⟨hzZ, hzc⟩ := mem_row.mp hz
  obtain ⟨hwZ, hwd⟩ := mem_row.mp hw
  have hwv : w + v ∉ Z := by
    intro hm
    have e₁ := htop w hwZ (hwd.trans hdq)
    have e₂ := htop (w + v) hm (by rw [map_add, hv0, add_zero, hwd, hdq])
    exact hv (add_left_cancel (show w + v = w + 0 by
      rw [add_zero]; exact e₂.trans e₁.symm))
  have hxy : h x ≠ h y := by rw [hxa, hyb]; exact hab
  have hyz : h y ≠ h z := by rw [hyb, hzc]; exact hbc
  have hzw : h z ≠ h w := by rw [hzc, hwd]; exact hcd
  obtain ⟨i, hi₀, hi₃, hi, hix⟩ := row_shift_index hv hv0 hxZ hyZ
    (by rw [hxa, ← hdq]; exact had)
    (by rw [hxa, hyb])
    (fun u hu e => sy u (mem_row.mpr ⟨hu, e.trans hyb⟩)) hmove
  obtain ⟨j, hj₀, hj₃, hj, hjy⟩ := row_shift_index hv hv0 hyZ hzZ
    (by rw [hyb, ← hdq]; exact hbd)
    (by rw [hyb, hzc])
    (fun u hu e => sz u (mem_row.mpr ⟨hu, e.trans hzc⟩)) hmove
  obtain ⟨k, hk₀, hk₃, hk, hkz⟩ := row_shift_index hv hv0 hzZ hwZ
    (by rw [hzc, ← hdq]; exact hcd)
    (by rw [hzc, hwd])
    (fun u hu e => sw u (mem_row.mpr ⟨hu, e.trans hwd⟩)) hmove
  have hm₁ := middle_row_indices hhex hv hv0 hxZ hyZ hzZ hxy hyz.symm hi hj
  have hm₂ := middle_row_indices hhex hv hv0 hyZ hzZ hwZ hyz hzw.symm hj hk
  have hdouble : ∀ (t : ℝ) (u : Plane), u ∈ row h Z t →
      (∀ s ∈ row h Z t, s = u ∨ s = u + v) →
      (row h Z t).card = 2 → u + v ∈ Z := by
    intro t u hu hsu hc'
    by_contra hn
    have hsub : row h Z t ⊆ {u} := by
      intro s hs
      rcases hsu s hs with e | e
      · exact Finset.mem_singleton.mpr e
      · exact (hn (e ▸ (mem_row.mp hs).1)).elim
    have hl := Finset.card_le_card hsub
    rw [Finset.card_singleton, hc'] at hl
    omega
  let J := Y.filter fun t => (row h Z t).card = 2
  have hJ : J.card = 2 := hdbl
  have hcases : ∀ t ∈ J,
      (t = a ∧ x + v ∈ Z) ∨ (t = b ∧ y + v ∈ Z) ∨ (t = c ∧ z + v ∈ Z) := by
    intro t ht
    obtain ⟨ht, ht'⟩ := Finset.mem_filter.mp ht
    rw [hYe] at ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨rfl, hdouble _ _ hx sx ht'⟩
    · exact Or.inr (Or.inl ⟨rfl, hdouble _ _ hy sy ht'⟩)
    · exact Or.inr (Or.inr ⟨rfl, hdouble _ _ hz sz ht'⟩)
    · exact (hwv (hdouble _ _ hw sw ht')).elim
  have hnotone : ∀ t : ℝ, ¬ J ⊆ {t} := by
    intro t hsub
    have hl := Finset.card_le_card hsub
    rw [hJ, Finset.card_singleton] at hl
    omega
  have hyv : y + v ∉ Z := by
    intro h
    obtain ⟨_, hxv, hzv⟩ := hm₁.1 h
    apply hnotone b
    intro t ht
    rcases hcases t ht with ⟨_, he⟩ | ⟨he, _⟩ | ⟨_, he⟩
    · exact (hxv he).elim
    · exact Finset.mem_singleton.mpr he
    · exact (hzv he).elim
  have hxv : x + v ∈ Z := by
    by_contra hn
    apply hnotone c
    intro t ht
    rcases hcases t ht with ⟨_, he⟩ | ⟨_, he⟩ | ⟨he, _⟩
    · exact (hn he).elim
    · exact (hyv he).elim
    · exact Finset.mem_singleton.mpr he
  have hzv : z + v ∈ Z := by
    by_contra hn
    apply hnotone a
    intro t ht
    rcases hcases t ht with ⟨he, _⟩ | ⟨_, he⟩ | ⟨_, he⟩
    · exact Finset.mem_singleton.mpr he
    · exact (hyv he).elim
    · exact (hn he).elim
  have hi₁ := hix hxv hyv
  have hk₁ := hkz hzv hwv
  have hjk := (hm₂.1 hzv).1
  have hbad := hm₁.2 hxv hzv
  omega

private lemma horizontal_four_tight {F Z : Finset Plane}
    (hF : F.card = 6) (hZ : Z.card = 6) (hhex : IsHex Z)
    {p v : Plane} (hv : v ≠ 0)
    (hp : p ∈ F) (hp' : p + v ∈ F) (hp'' : p + v + v ∈ F)
    (hrow : row (crossMap v) F (crossMap v p) = {p, p + v, p + v + v})
    (hlev : (levels (crossMap v) Z).card = 4)
    (hdbl : ((levels (crossMap v) Z).filter fun t =>
      (row (crossMap v) Z t).card = 2).card = 2)
    (hs : (F + Z).card = 17) :
    False := by
  have hA := ap_row_card hv hp hp' hp'' hrow
  obtain ⟨hmain, hshape⟩ := four_row_shape hF hZ hhex hv hp hp' hp'' hrow hlev hs
  obtain ⟨r, q, hr, hq, htop, hmove⟩ :=
    forced_outer_shift hF hZ hrow hA hmain hs
  exact four_shift_impossible hhex hv (crossMap_self v) hr hlev hdbl hshape htop hmove

private lemma case1_horizontal {F Z : Finset Plane} (hF : F.card = 6)
    (hZ : Z.card = 6) (hhex : IsHex Z)
    {p v : Plane} (hv : v ≠ 0)
    (hp : p ∈ F) (hp' : p + v ∈ F) (hp'' : p + v + v ∈ F) :
    18 ≤ (F + Z).card := by
  have ha : crossMap v p ∈ levels (crossMap v) F :=
    Finset.mem_image.mpr ⟨p, hp, rfl⟩
  have hrow := ap_three_row hv hp hp' hp''
  have hlev := hex_levels_ge_three hZ hhex hv
  by_cases h₅ : 5 ≤ (levels (crossMap v) Z).card
  · exact horizontal_many_levels hF hZ hhex hv ha hrow h₅
  by_cases h₄ : (levels (crossMap v) Z).card = 4
  · by_cases hr : 4 ≤ (row (crossMap v) F (crossMap v p)).card
    · exact horizontal_four_large hF hZ hhex hv ha hr h₄
    have hr₃ : (row (crossMap v) F (crossMap v p)).card = 3 := by omega
    have heq := ap_row_eq hv hp hp' hp'' hr₃
    have hdbl := four_levels_double_count hZ hhex hv h₄
    have hbase := horizontal_baseline hF hZ hhex hv ha
    dsimp only at hbase
    rw [hr₃, h₄] at hbase
    by_contra! hs
    exact horizontal_four_tight hF hZ hhex hv hp hp' hp'' heq h₄ hdbl (by omega)
  have h₃ : (levels (crossMap v) Z).card = 3 := by omega
  by_cases hr : 5 ≤ (row (crossMap v) F (crossMap v p)).card
  · exact horizontal_three_large hF hZ hhex hv ha hr h₃
  exact horizontal_three_small hF hZ hhex hv hp hp' hp'' (by omega) h₃
    (three_levels_all_double hZ hhex hv h₃) (hex_boundedDiff hhex)

private lemma case1 {F Z : Finset Plane} (hF : F.card = 6) (hZ : Z.card = 6)
    (hhex : IsHex Z) (hap : ¬ NoAP F) :
    18 ≤ (F + Z).card := by
  unfold NoAP at hap
  push_neg at hap
  obtain ⟨x, hx, y, hy, z, hz, he, hne⟩ := hap
  let v := y - x
  have hv : v ≠ 0 := sub_ne_zero.mpr hne.symm
  have h₁ : x + v = y := by unfold v; abel
  have h₂ : x + v + v = z := by
    unfold v
    calc
      _ = y + y - x := by abel
      _ = _ := by rw [← he]; abel
  exact case1_horizontal hF hZ hhex hv hx (h₁.symm ▸ hy) (h₂.symm ▸ hz)

/-- **Theorem 1.4(a) (standalone planar hexagon bound):** For any six planar points `F ⊂ ℝ²` and
the six vertices `Z` of a convex hexagon, `|F + Z| ≥ 18`. -/
theorem theorem_1_4_a_hexagon_proof {F Z : Finset (Fin 2 → ℝ)}
    (hF : F.card = 6) (hZ : Z.card = 6)
    (hhex : (Z : Set (Fin 2 → ℝ)) = (convexHull ℝ (Z : Set (Fin 2 → ℝ))).extremePoints ℝ) :
    18 ≤ (F + Z).card := by
  by_cases hap : NoAP F
  · exact case2 hF hZ hhex hap
  · exact case1 hF hZ hhex hap

end LatticeVolumesIllumination.Sec5
