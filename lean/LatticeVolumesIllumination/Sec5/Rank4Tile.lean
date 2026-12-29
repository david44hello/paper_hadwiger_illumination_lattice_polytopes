-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LatticeVolumesIllumination.Defs
import Mathlib.Tactic

/-!
# Section 5.3 (Part 1): Cyclic Tilings Outside Balanced Triangles (Theorem 5.2)

Proves `theorem_5_2`: every six-point set `F ⊂ ℝ^d` of affine dimension `4` either lies in the
balanced-triangles class or satisfies `TilesAddGroup (F.image (· - f₆)) (diffGroup F)` via a
surjective homomorphism onto `ZMod (6 * k)` for an explicit `k ≥ 1`.
-/

open Set Finset
open scoped Pointwise Classical

@[expose] public section

namespace LatticeVolumesIllumination.Sec5

private abbrev Six := Fin 6

private lemma sum_six {A : Type*} [AddCommMonoid A] (v : Six → A) :
    ∑ i, v i = v 0 + v 1 + v 2 + v 3 + v 4 + v 5 := by
  simp [Fin.sum_univ_succ, add_assoc]

private noncomputable def reorder (p : Six → Six) (h : ∀ i j, p i = p j → i = j) :
    Equiv.Perm Six :=
  Equiv.ofBijective p (Finite.injective_iff_bijective.mp (fun i j => h i j))

private def total {A : Type*} [AddCommGroup A] (v : Six → A) :
    (Six → ℤ) →+ A where
  toFun a := ∑ i, a i • v i
  map_zero' := by simp
  map_add' := by
    intro a b
    simp [add_smul, Finset.sum_add_distrib]

private def Reln {A : Type*} [AddCommGroup A] (v : Six → A) (a : Six → ℤ) : Prop :=
  (∑ i, a i) = 0 ∧ total v a = 0

private def mark (i : Six) : Six → ℤ := fun j => if i = j then 1 else 0

private lemma mark_sum (i : Six) : ∑ j, mark i j = 1 := by
  simp [mark]

private lemma mark_total {A : Type*} [AddCommGroup A] (v : Six → A) (i : Six) :
    total v (mark i) = v i := by
  simp [total, mark, ite_smul]

private lemma reln_neg {A : Type*} [AddCommGroup A] {v : Six → A}
    {a : Six → ℤ} (h : Reln v a) : Reln v (-a) := by
  constructor
  · simp only [Pi.neg_apply, Finset.sum_neg_distrib, h.1, neg_zero]
  · rw [map_neg, h.2, neg_zero]

private lemma reln_sub_multiple {A : Type*} [AddCommGroup A] {v : Six → A}
    {a b : Six → ℤ} (ha : Reln v a) (hb : Reln v b) (m : ℤ) :
    Reln v (b - m • a) := by
  constructor
  · simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_sub_distrib,
      ← Finset.smul_sum, ha.1, hb.1, smul_zero, sub_zero]
  · rw [map_sub, map_zsmul, ha.2, hb.2, smul_zero, sub_zero]

private lemma representations {A : Type*} [AddCommGroup A]
    {F : Finset A} (v : Six → A)
    (hv : ∀ y, y ∈ F ↔ ∃ i, v i = y) :
    ∀ g : diffGroup (F : Set A),
      ∃ a : Six → ℤ, (∑ i, a i) = 0 ∧ total v a = g.val := by
  let H : AddSubgroup A :=
    { carrier := {y | ∃ a : Six → ℤ, (∑ i, a i) = 0 ∧ total v a = y}
      zero_mem' := ⟨0, by simp, map_zero _⟩
      add_mem' := by
        rintro x y ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a + b, by simp [Finset.sum_add_distrib, ha, hb], map_add _ _ _⟩
      neg_mem' := by
        rintro x ⟨a, ha, rfl⟩
        exact ⟨-a, by simp [Finset.sum_neg_distrib, ha], map_neg _ _⟩ }
  have hle : diffGroup (F : Set A) ≤ H := by
    unfold diffGroup
    rw [AddSubgroup.closure_le]
    rintro x ⟨y, hy, z, hz, rfl⟩
    obtain ⟨i, rfl⟩ := (hv y).mp hy
    obtain ⟨j, rfl⟩ := (hv z).mp hz
    refine ⟨mark i - mark j, ?_, ?_⟩
    · simp only [Pi.sub_apply, Finset.sum_sub_distrib, mark_sum, sub_self]
    · rw [map_sub, mark_total, mark_total]
  intro g
  exact hle g.property

private def Success {d : ℕ} (F : Finset (Fin d → ℝ)) (f₆ : Fin d → ℝ) : Prop :=
  ∃ (k : ℕ) (φ : diffGroup (F : Set (Fin d → ℝ)) →+ ZMod (6 * k)),
    1 ≤ k ∧ Function.Surjective φ ∧
    TilesAddGroup (F.image (· - f₆)) (diffGroup (F : Set (Fin d → ℝ))) ∧
    ∃ B : Set (ZMod (6 * k)),
      ∀ γ ∈ diffGroup (F : Set (Fin d → ℝ)),
        ∃! p : (Fin d → ℝ) × (Fin d → ℝ),
          p.1 ∈ F.image (· - f₆) ∧
          (∃ hγ : p.2 ∈ diffGroup (F : Set (Fin d → ℝ)), φ ⟨p.2, hγ⟩ ∈ B) ∧
          p.1 + p.2 = γ

private lemma lift_coloring {d : ℕ} {F : Finset (Fin d → ℝ)}
    {f₆ : Fin d → ℝ} (hf₆ : f₆ ∈ F) (v : Six → (Fin d → ℝ))
    (hv : ∀ y, y ∈ F ↔ ∃ i, v i = y)
    (a : Six → ℤ) (hgen : ∀ b, Reln v b → ∃ m : ℤ, b = m • a)
    (k : ℕ) (hk : 1 ≤ k) (c : Six → ZMod (6 * k))
    (hc : total c a = 0)
    (hone : ∃ i j, c i - c j = 1)
    (B : Set (ZMod (6 * k)))
    (hB : ∀ z, ∃! i, z - c i ∈ B) :
    Success F f₆ := by
  let Γ := diffGroup (F : Set (Fin d → ℝ))
  haveI : NeZero (6 * k) := ⟨by omega⟩
  have hrep : ∀ g : Γ, ∃ b : Six → ℤ, (∑ i, b i) = 0 ∧ total v b = g.val :=
    representations v hv
  choose w hw₁ hw₂ using hrep
  have hvan : ∀ b, Reln v b → total c b = 0 := by
    intro b hb
    obtain ⟨m, rfl⟩ := hgen b hb
    rw [map_zsmul, hc, smul_zero]
  have heq : ∀ b b' : Six → ℤ,
      (∑ i, b i) = 0 → (∑ i, b' i) = 0 →
      total v b = total v b' → total c b = total c b' := by
    intro b b' hb hb' he
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply hvan
    constructor
    · simp only [Pi.sub_apply, Finset.sum_sub_distrib, hb, hb', sub_zero]
    · rw [map_sub, he, sub_self]
  let φ : Γ →+ ZMod (6 * k) :=
    { toFun := fun g => total c (w g)
      map_zero' := by
        apply hvan
        exact ⟨hw₁ 0, hw₂ 0⟩
      map_add' := by
        intro x y
        rw [← map_add]
        apply heq _ _ (hw₁ (x + y))
        · simp [Finset.sum_add_distrib, hw₁]
        · rw [hw₂, map_add, hw₂, hw₂]
          rfl }
  have hmem (i j : Six) : v i - v j ∈ Γ := by
    apply AddSubgroup.subset_closure
    exact ⟨v i, (hv _).mpr ⟨i, rfl⟩, v j, (hv _).mpr ⟨j, rfl⟩, rfl⟩
  let step (i j : Six) : Γ := ⟨v i - v j, hmem i j⟩
  have hstep (i j : Six) : φ (step i j) = c i - c j := by
    change total c (w (step i j)) = _
    rw [← mark_total c i, ← mark_total c j, ← map_sub]
    apply heq _ _ (hw₁ _)
    · simp only [Pi.sub_apply, Finset.sum_sub_distrib, mark_sum, sub_self]
    · rw [hw₂, map_sub, mark_total, mark_total]
  have hsurj : Function.Surjective φ := by
    obtain ⟨i, j, hij⟩ := hone
    intro z
    refine ⟨z.val • step i j, ?_⟩
    rw [map_nsmul, hstep, hij, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  refine ⟨k, φ, hk, hsurj, ?_⟩
  obtain ⟨j, hj⟩ := (hv _).mp hf₆
  let C : Set (Fin d → ℝ) := {y | ∃ hy : y ∈ Γ, φ ⟨y, hy⟩ ∈ B}
  have huniq : ∀ γ ∈ Γ, ∃! p : (Fin d → ℝ) × (Fin d → ℝ),
      p.1 ∈ F.image (· - f₆) ∧ p.2 ∈ C ∧ p.1 + p.2 = γ := by
    intro γ hγ
    let g : Γ := ⟨γ, hγ⟩
    have hres (i : Six) : φ (g - step i j) = φ g + c j - c i := by
      rw [map_sub, hstep]
      abel
    obtain ⟨i, hi, hui⟩ := hB (φ g + c j)
    refine ⟨((step i j).val, (g - step i j).val), ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · apply Finset.mem_image.mpr
        exact ⟨v i, (hv _).mpr ⟨i, rfl⟩, by rw [← hj]⟩
      · refine ⟨(g - step i j).property, ?_⟩
        change φ (g - step i j) ∈ B
        rwa [hres]
      · change (step i j).val + (γ - (step i j).val) = γ
        abel
    · rintro ⟨s, b⟩ ⟨hs, hb, hsb⟩
      change s + b = γ at hsb
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨l, rfl⟩ := (hv _).mp hy
      obtain ⟨hbΓ, hbB⟩ := hb
      have hval : b = γ - (step l j).val := by
        change b = γ - (v l - v j)
        rw [hj, ← hsb]
        abel
      have he : (⟨b, hbΓ⟩ : Γ) = g - step l j := Subtype.ext hval
      rw [he, hres] at hbB
      have hli := hui l hbB
      subst l
      apply Prod.ext
      · change v i - f₆ = v i - v j
        rw [hj]
      · exact hval
  refine ⟨?_, B, huniq⟩
  constructor
  · intro s hs
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨i, rfl⟩ := (hv _).mp hy
    rw [← hj]
    exact hmem i j
  exact ⟨C, fun _ ⟨hy, _⟩ => hy, huniq⟩

private def grid (r k : ℕ) (i : Six) : ℕ :=
  i.val % r + r * k * (i.val / r)

private lemma grid_tiling (r q k : ℕ) (hr : 0 < r) (hrq : r * q = 6)
    (hk : 1 ≤ k) :
    ∃ B : Set (ZMod (6 * k)), ∀ z : ZMod (6 * k),
      ∃! i : Six, z - (grid r k i : ZMod (6 * k)) ∈ B := by
  haveI : NeZero (6 * k) := ⟨by omega⟩
  let code (i : Six) (j : Fin k) := grid r k i + r * j.val
  have hcode (i : Six) (j : Fin k) :
      code i j = i.val % r + r * (j.val + k * (i.val / r)) := by
    unfold code grid
    ring
  have hbound (i : Six) (j : Fin k) : code i j < 6 * k := by
    have hi : i.val / r < q := by
      apply (Nat.div_lt_iff_lt_mul hr).mpr
      rw [Nat.mul_comm q r, hrq]
      exact i.isLt
    have hj := Nat.mul_le_mul_left r j.isLt
    rw [Nat.mul_succ] at hj
    have hm := Nat.mod_lt i.val hr
    calc
      code i j = i.val % r + r * j.val + r * k * (i.val / r) := by
        unfold code grid
        omega
      _ < r * k + r * k * (i.val / r) := by omega
      _ = r * k * (i.val / r + 1) := by ring
      _ ≤ r * k * q := Nat.mul_le_mul_left _ hi
      _ = 6 * k := by rw [← hrq]; ring
  let e : Six × Fin k → ZMod (6 * k) := fun t => (code t.1 t.2 : ℕ)
  have hinj : Function.Injective e := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ he
    have hn := congrArg ZMod.val he
    change (code i j : ZMod (6 * k)).val = (code i' j' : ZMod (6 * k)).val at hn
    rw [ZMod.val_natCast_of_lt (hbound i j), ZMod.val_natCast_of_lt (hbound i' j')] at hn
    rw [hcode, hcode] at hn
    have hrem := congrArg (fun n : ℕ => n % r) hn
    simp only [Nat.add_mul_mod_self_left, Nat.mod_mod] at hrem
    rw [hrem] at hn
    have hquot := Nat.mul_left_cancel hr (Nat.add_left_cancel hn)
    have hj := congrArg (fun n : ℕ => n % k) hquot
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt,
      Nat.mod_eq_of_lt j'.isLt] at hj
    rw [hj] at hquot
    have hdiv := Nat.mul_left_cancel hk (Nat.add_left_cancel hquot)
    have hi : i.val = i'.val := by
      calc
        i.val = i.val % r + r * (i.val / r) := (Nat.mod_add_div _ _).symm
        _ = i'.val % r + r * (i'.val / r) := by rw [hrem, hdiv]
        _ = i'.val := Nat.mod_add_div _ _
    exact Prod.ext (Fin.ext hi) (Fin.ext hj)
  have hcard : Fintype.card (Six × Fin k) = Fintype.card (ZMod (6 * k)) := by
    simp [Six, ZMod.card]
  have he : Function.Bijective e :=
    (Fintype.bijective_iff_injective_and_card e).mpr ⟨hinj, hcard⟩
  let B : Set (ZMod (6 * k)) := Set.range (fun j : Fin k => (r * j.val : ℕ))
  refine ⟨B, ?_⟩
  intro z
  obtain ⟨⟨i, j⟩, rfl⟩ := he.2 z
  refine ⟨i, ?_, ?_⟩
  · refine ⟨j, ?_⟩
    change ((r * j.val : ℕ) : ZMod (6 * k)) =
      ((grid r k i + r * j.val : ℕ) : ZMod (6 * k)) - ↑(grid r k i)
    rw [Nat.cast_add]
    abel
  · rintro i' ⟨j', hj'⟩
    have h : e (i', j') = e (i, j) := by
      change ((grid r k i' + r * j'.val : ℕ) : ZMod (6 * k)) = _
      rw [Nat.cast_add, add_comm]
      exact eq_sub_iff_add_eq.mp hj'
    exact congrArg Prod.fst (hinj h)

private lemma grid_success {d : ℕ} {F : Finset (Fin d → ℝ)}
    {f₆ : Fin d → ℝ} (hf₆ : f₆ ∈ F) (v : Six → (Fin d → ℝ))
    (hv : ∀ y, y ∈ F ↔ ∃ i, v i = y)
    (a : Six → ℤ) (hgen : ∀ b, Reln v b → ∃ m : ℤ, b = m • a)
    (p : Equiv.Perm Six) (r q k : ℕ) (hr : 2 ≤ r) (hrq : r * q = 6)
    (hk : 1 ≤ k)
    (hd : (6 * (k : ℤ)) ∣ ∑ i, a (p i) * (grid r k i : ℤ)) :
    Success F f₆ := by
  haveI : NeZero (6 * k) := ⟨by omega⟩
  let c : Six → ZMod (6 * k) := fun i => ↑(grid r k (p.symm i))
  have hc : total c a = 0 := by
    change ∑ i, a i • c i = 0
    rw [← Equiv.sum_comp p (fun i => a i • c i)]
    have hz : ((∑ i, a (p i) * (grid r k i : ℤ) : ℤ) : ZMod (6 * k)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      exact hd
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, c,
      Equiv.symm_apply_apply, zsmul_eq_mul] using hz
  have hone : ∃ i j, c i - c j = 1 := by
    refine ⟨p 1, p 0, ?_⟩
    have h1 : grid r k 1 = 1 := by
      change 1 % r + r * k * (1 / r) = 1
      rw [Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
      simp
    have h0 : grid r k 0 = 0 := by simp [grid]
    simp [c, h1, h0]
  obtain ⟨B, hB⟩ := grid_tiling r q k (by omega) hrq hk
  apply lift_coloring hf₆ v hv a hgen k hk c hc hone B
  intro z
  obtain ⟨i, hi, hui⟩ := hB z
  refine ⟨p i, by simpa [c] using hi, ?_⟩
  intro j hj
  have he := hui (p.symm j) hj
  exact (p.symm_apply_eq).mp he

private structure Block (a b c d e f : ℤ) : Prop where
  sum : a + b + c + d + e + f = 0
  two : ∀ k : ℕ, 1 ≤ k →
    ¬ (6 * (k : ℤ)) ∣ (a + b + c + 2 * (k : ℤ) * (b + 2*c + e + 2*f))
  three : ∀ k : ℕ, 1 ≤ k →
    ¬ (6 * (k : ℤ)) ∣ (a + b - c - d + 3 * (k : ℤ) * (b + d + f))
  sparse : c = 0 → d = 0 → e = 0 → f = 0 → False
  triangles : b = -a → d = -c → f = -e →
    (c = a ∨ c = -a) → (e = a ∨ e = -a) → False

private def Stuck (x : Six → ℤ) : Prop :=
  ∀ p : Equiv.Perm Six,
    Block (x (p 0)) (x (p 1)) (x (p 2)) (x (p 3)) (x (p 4)) (x (p 5))

private lemma here {x : Six → ℤ} (h : Stuck x) :
    Block (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  h (Equiv.refl _)

private lemma move {x : Six → ℤ} (h : Stuck x) (p : Equiv.Perm Six) :
    Stuck (x ∘ p) :=
  fun q => h (q.trans p)

private lemma forbid_step (s t δ : ℤ) (k : ℕ)
    (hs : s = δ * (2 * (k : ℤ)))
    (h : ¬ (6 * (k : ℤ)) ∣ s + 2 * (k : ℤ) * t) :
    (δ + t) % 3 ≠ 0 := by
  intro hm
  apply h
  refine ⟨(δ + t) / 3, ?_⟩
  have hdiv : δ + t = 3 * ((δ + t) / 3) := by omega
  calc
    s + 2 * (k : ℤ) * t = 2 * (k : ℤ) * (δ + t) := by rw [hs]; ring
    _ = 6 * (k : ℤ) * ((δ + t) / 3) := by
      conv_lhs => rw [hdiv]
      ring

private lemma force_mod_three (s t u : ℤ) (hs : s ≠ 0) (he : s % 2 = 0)
    (htu : t + u = 0)
    (ht : ∀ k : ℕ, 1 ≤ k → ¬ (6 * (k : ℤ)) ∣ s + 2 * (k : ℤ) * t)
    (hu : ∀ k : ℕ, 1 ≤ k → ¬ (6 * (k : ℤ)) ∣ s + 2 * (k : ℤ) * u) :
    t % 3 = 0 := by
  let k := (s / 2).natAbs
  have hk : 1 ≤ k := by unfold k; omega
  by_cases hp : 0 < s
  · have hsk : s = 1 * (2 * (k : ℤ)) := by unfold k; omega
    have h₁ := forbid_step s t 1 k hsk (ht k hk)
    have h₂ := forbid_step s u 1 k hsk (hu k hk)
    omega
  · have hsk : s = -1 * (2 * (k : ℤ)) := by unfold k; omega
    have h₁ := forbid_step s t (-1) k hsk (ht k hk)
    have h₂ := forbid_step s u (-1) k hsk (hu k hk)
    omega

private lemma even_triple {x : Six → ℤ} (h : Stuck x)
    (he : (x 0 + x 1 + x 2) % 2 = 0) :
    x 0 + x 1 + x 2 = 0 := by
  let a := x 0
  let b := x 1
  let c := x 2
  let d := x 3
  let e := x 4
  let f := x 5
  have h₀ : Block a b c d e f := here h
  have h₁ : Block c b a f e d := h (reorder ![2,1,0,5,4,3] (by decide))
  have h₂ : Block b c a d e f := h (reorder ![1,2,0,3,4,5] (by decide))
  have h₃ : Block a c b f e d := h (reorder ![0,2,1,5,4,3] (by decide))
  change (a + b + c) % 2 = 0 at he
  change a + b + c = 0
  by_contra hn
  have hs := h₀.sum
  have ht : (b + 2*c + e + 2*f) % 3 = 0 := by
    apply force_mod_three (a+b+c) _ (b + 2*a + e + 2*d) hn he
    · omega
    · exact h₀.two
    · intro k hk
      rw [show a+b+c = c+b+a by ring]
      exact h₁.two k hk
  have hu : (c + 2*a + e + 2*f) % 3 = 0 := by
    apply force_mod_three (a+b+c) _ (c + 2*b + e + 2*d) hn he
    · omega
    · intro k hk
      rw [show a+b+c = b+c+a by ring]
      exact h₂.two k hk
    · intro k hk
      rw [show a+b+c = a+c+b by ring]
      exact h₃.two k hk
  have hk := h₀.two 1 (by decide)
  norm_num at hk
  omega

private lemma mixed_fourth {x : Six → ℤ} (h : Stuck x)
    (ha : x 0 % 2 = 1) (hb : x 1 % 2 = 1) (hc : x 2 % 2 = 0) :
    x 3 = x 2 ∨ (x 0 = x 1 ∧ x 3 = x 0) := by
  have ht := even_triple h (by omega)
  by_cases hd : x 3 % 2 = 0
  · have hu : x 0 + x 1 + x 3 = 0 := by
      apply even_triple (move h (reorder ![0,1,3,2,4,5] (by decide)))
      change (x 0 + x 1 + x 3) % 2 = 0
      omega
    omega
  · have hu : x 0 + x 3 + x 2 = 0 := by
      apply even_triple (move h (reorder ![0,3,2,1,4,5] (by decide)))
      change (x 0 + x 3 + x 2) % 2 = 0
      omega
    have hw : x 1 + x 3 + x 2 = 0 := by
      apply even_triple (move h (reorder ![1,3,2,0,4,5] (by decide)))
      change (x 1 + x 3 + x 2) % 2 = 0
      omega
    omega

private lemma mixed_impossible {x : Six → ℤ} (h : Stuck x)
    (ha : x 0 % 2 = 1) (hb : x 1 % 2 = 1) (hc : x 2 % 2 = 0) :
    False := by
  have ht := even_triple h (by omega)
  have hd := mixed_fourth h ha hb hc
  have he : x 4 = x 2 ∨ (x 0 = x 1 ∧ x 4 = x 0) :=
    mixed_fourth (move h (reorder ![0,1,2,4,3,5] (by decide))) ha hb hc
  have hf : x 5 = x 2 ∨ (x 0 = x 1 ∧ x 5 = x 0) :=
    mixed_fourth (move h (reorder ![0,1,2,5,3,4] (by decide))) ha hb hc
  have hs := (here h).sum
  by_cases hab : x 0 = x 1
  · have hk := (here h).two 1 (by decide)
    norm_num at hk
    rcases he with he | ⟨_, he⟩ <;> rcases hf with hf | ⟨_, hf⟩ <;> omega
  · apply (here h).sparse <;> omega

private lemma first_odd_even_impossible {x : Six → ℤ} (h : Stuck x)
    (ha : x 0 % 2 = 1) (hc : x 2 % 2 = 0) : False := by
  have hb : x 1 % 2 ≠ 1 := fun hb => mixed_impossible h ha hb hc
  have hd : x 3 % 2 ≠ 1 := fun hd =>
    mixed_impossible (move h (reorder ![0,3,2,1,4,5] (by decide))) ha hd hc
  have he : x 4 % 2 ≠ 1 := fun he =>
    mixed_impossible (move h (reorder ![0,4,2,3,1,5] (by decide))) ha he hc
  have hf : x 5 % 2 ≠ 1 := fun hf =>
    mixed_impossible (move h (reorder ![0,5,2,3,4,1] (by decide))) ha hf hc
  have hs := (here h).sum
  omega

private lemma all_odd {x : Six → ℤ} (h : Stuck x) (ho : ∃ i, x i % 2 = 1) :
    ∀ i, x i % 2 = 1 := by
  obtain ⟨j, hj⟩ := ho
  let p := Equiv.swap (0 : Six) j
  have hp : (x ∘ p) 0 % 2 = 1 := by simpa [p] using hj
  intro i
  by_contra hi
  let l := p.symm i
  have hl : (x ∘ p) l % 2 = 0 := by
    have : x i % 2 = 0 := by omega
    simpa [l] using this
  have hne : (0 : Six) ≠ l := by
    intro he
    rw [← he] at hl
    omega
  let q := Equiv.swap (2 : Six) l
  have hq₀ : q 0 = 0 := by
    exact Equiv.swap_apply_of_ne_of_ne (by decide) hne
  have hq₂ : q 2 = l := Equiv.swap_apply_left _ _
  apply first_odd_even_impossible (move (move h p) q)
  · simp only [Function.comp_apply, hq₀]
    exact hp
  · simp only [Function.comp_apply, hq₂]
    exact hl

private lemma odd_difference (s t : ℤ) (hs : s % 3 = 0) (ht : t % 2 = 1)
    (h : ∀ k : ℕ, 1 ≤ k → ¬ (6 * (k : ℤ)) ∣ s + 3 * (k : ℤ) * t) :
    s = 0 := by
  by_contra hn
  let k := (s / 3).natAbs
  have hk : 1 ≤ k := by unfold k; omega
  apply h k hk
  by_cases hp : 0 < s
  · refine ⟨(t+1)/2, ?_⟩
    have hsk : s = 3 * (k : ℤ) := by unfold k; omega
    have hdiv : t + 1 = 2 * ((t+1)/2) := by omega
    calc
      s + 3 * (k : ℤ) * t = 3 * (k : ℤ) * (t+1) := by rw [hsk]; ring
      _ = 6 * (k : ℤ) * ((t+1)/2) := by
        conv_lhs => rw [hdiv]
        ring
  · refine ⟨(t-1)/2, ?_⟩
    have hsk : s = -(3 * (k : ℤ)) := by unfold k; omega
    have hdiv : t - 1 = 2 * ((t-1)/2) := by omega
    calc
      s + 3 * (k : ℤ) * t = 3 * (k : ℤ) * (t-1) := by rw [hsk]; ring
      _ = 6 * (k : ℤ) * ((t-1)/2) := by
        conv_lhs => rw [hdiv]
        ring

private lemma odd_pair {x : Six → ℤ} (h : Stuck x) (ho : ∀ i, x i % 2 = 1)
    (p : Equiv.Perm Six)
    (hm : (x (p 0) + x (p 1) - x (p 2) - x (p 3)) % 3 = 0) :
    x (p 0) + x (p 1) = x (p 2) + x (p 3) := by
  have h₁ := ho (p 1)
  have h₂ := ho (p 3)
  have h₃ := ho (p 5)
  have hz := odd_difference _ _ hm (by omega) (h p).three
  omega

private lemma opposite_constraints {x : Six → ℤ}
    (h : Stuck x) (ho : ∀ i, x i % 2 = 1)
    (hab : x 1 = -x 0) (hcd : x 3 = -x 2) :
    ((x 0 - x 2) % 3 = 0 → x 0 = x 2) ∧
    ((x 0 + x 2) % 3 = 0 → x 0 = -x 2) := by
  constructor
  · intro hm
    have he : x 0 + x 3 = x 1 + x 2 := by
      apply odd_pair h ho (reorder ![0,3,1,2,4,5] (by decide))
      change (x 0 + x 3 - x 1 - x 2) % 3 = 0
      omega
    omega
  · intro hm
    have he : x 0 + x 2 = x 1 + x 3 := by
      apply odd_pair h ho (reorder ![0,2,1,3,4,5] (by decide))
      change (x 0 + x 2 - x 1 - x 3) % 3 = 0
      omega
    omega

private lemma nonzero_mod_three_sum (a b : ℤ)
    (ha : a % 3 ≠ 0) (hb : b % 3 ≠ 0) (hne : (a - b) % 3 ≠ 0) :
    (a + b) % 3 = 0 := by
  have ha' : a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb' : b % 3 = 1 ∨ b % 3 = 2 := by omega
  rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb' <;> omega

private lemma opposite_nonzero_mod {x : Six → ℤ}
    (h : Stuck x) (ho : ∀ i, x i % 2 = 1)
    (hab : x 1 = -x 0) (hcd : x 3 = -x 2) (hef : x 5 = -x 4) :
    x 0 % 3 ≠ 0 := by
  intro hz
  have ha := ho 0
  obtain ⟨hac, hac'⟩ := opposite_constraints h ho hab hcd
  let p := reorder ![0,1,4,5,2,3] (by decide)
  have hae : ((x 0 - x 4) % 3 = 0 → x 0 = x 4) ∧
      ((x 0 + x 4) % 3 = 0 → x 0 = -x 4) :=
    opposite_constraints (move h p) (fun i => ho (p i)) hab hef
  obtain ⟨hae₁, hae₂⟩ := hae
  let q := reorder ![2,3,4,5,0,1] (by decide)
  have hce : ((x 2 - x 4) % 3 = 0 → x 2 = x 4) ∧
      ((x 2 + x 4) % 3 = 0 → x 2 = -x 4) :=
    opposite_constraints (move h q) (fun i => ho (q i)) hcd hef
  obtain ⟨hce₁, hce₂⟩ := hce
  have hc : x 2 % 3 ≠ 0 := by
    intro hc
    have := hac (by omega)
    have := hac' (by omega)
    omega
  have he : x 4 % 3 ≠ 0 := by
    intro he
    have := hae₁ (by omega)
    have := hae₂ (by omega)
    omega
  have hcases : x 2 = x 4 ∨ x 2 = -x 4 := by
    by_cases hm : (x 2 - x 4) % 3 = 0
    · exact Or.inl (hce₁ hm)
    · exact Or.inr (hce₂ (nonzero_mod_three_sum _ _ hc he hm))
  rcases hcases with hsame | hopp
  · have heq : x 0 + x 2 = x 1 + x 4 := by
      apply odd_pair h ho (reorder ![0,2,1,4,3,5] (by decide))
      change (x 0 + x 2 - x 1 - x 4) % 3 = 0
      omega
    omega
  · have heq : x 0 + x 2 = x 1 + x 5 := by
      apply odd_pair h ho (reorder ![0,2,1,5,3,4] (by decide))
      change (x 0 + x 2 - x 1 - x 5) % 3 = 0
      omega
    omega

private lemma opposite_equal {x : Six → ℤ}
    (h : Stuck x) (ho : ∀ i, x i % 2 = 1)
    (hab : x 1 = -x 0) (hcd : x 3 = -x 2) (hef : x 5 = -x 4) :
    x 2 = x 0 ∨ x 2 = -x 0 := by
  have ha := opposite_nonzero_mod h ho hab hcd hef
  let p := reorder ![2,3,0,1,4,5] (by decide)
  have hc : x 2 % 3 ≠ 0 :=
    opposite_nonzero_mod (move h p) (fun i => ho (p i)) hcd hab hef
  obtain ⟨h₁, h₂⟩ := opposite_constraints h ho hab hcd
  by_cases hm : (x 0 - x 2) % 3 = 0
  · exact Or.inl (h₁ hm).symm
  · have he := h₂ (nonzero_mod_three_sum _ _ ha hc hm)
    omega

private lemma opposite_impossible {x : Six → ℤ}
    (h : Stuck x) (ho : ∀ i, x i % 2 = 1)
    (hab : x 1 = -x 0) (hcd : x 3 = -x 2) (hef : x 5 = -x 4) :
    False := by
  have hc := opposite_equal h ho hab hcd hef
  let p := reorder ![0,1,4,5,2,3] (by decide)
  have he : x 4 = x 0 ∨ x 4 = -x 0 :=
    opposite_equal (move h p) (fun i => ho (p i)) hab hef hcd
  exact (here h).triangles hab hcd hef hc he

private lemma four_residues (a b c d : ℤ) :
    a % 3 = b % 3 ∨ a % 3 = c % 3 ∨ a % 3 = d % 3 ∨
    b % 3 = c % 3 ∨ b % 3 = d % 3 ∨ c % 3 = d % 3 := by
  omega

private lemma matched_impossible {x : Six → ℤ}
    (h : Stuck x) (ho : ∀ i, x i % 2 = 1)
    (hab : x 0 % 3 = x 1 % 3) (hcd : x 2 % 3 = x 3 % 3) :
    False := by
  have he : x 0 + x 2 = x 1 + x 3 := by
    apply odd_pair h ho (reorder ![0,2,1,3,4,5] (by decide))
    change (x 0 + x 2 - x 1 - x 3) % 3 = 0
    omega
  have hs := (here h).sum
  have he' : x 0 + x 2 = x 4 + x 5 := by
    apply odd_pair h ho (reorder ![0,2,4,5,1,3] (by decide))
    change (x 0 + x 2 - x 4 - x 5) % 3 = 0
    omega
  let p := reorder ![0,2,1,3,4,5] (by decide)
  apply opposite_impossible (move h p) (fun i => ho (p i))
  · change x 2 = -x 0
    omega
  · change x 3 = -x 1
    omega
  · change x 5 = -x 4
    omega

private lemma first_match_impossible {x : Six → ℤ}
    (h : Stuck x) (ho : ∀ i, x i % 2 = 1)
    (hab : x 0 % 3 = x 1 % 3) : False := by
  rcases four_residues (x 2) (x 3) (x 4) (x 5) with
    h₁ | h₂ | h₃ | h₄ | h₅ | h₆
  · exact matched_impossible h ho hab h₁
  · let p := reorder ![0,1,2,4,3,5] (by decide)
    exact matched_impossible (move h p) (fun i => ho (p i)) hab h₂
  · let p := reorder ![0,1,2,5,3,4] (by decide)
    exact matched_impossible (move h p) (fun i => ho (p i)) hab h₃
  · let p := reorder ![0,1,3,4,2,5] (by decide)
    exact matched_impossible (move h p) (fun i => ho (p i)) hab h₄
  · let p := reorder ![0,1,3,5,2,4] (by decide)
    exact matched_impossible (move h p) (fun i => ho (p i)) hab h₅
  · let p := reorder ![0,1,4,5,2,3] (by decide)
    exact matched_impossible (move h p) (fun i => ho (p i)) hab h₆

private lemma stuck_impossible {x : Six → ℤ} (h : Stuck x)
    (hodd : ∃ i, x i % 2 = 1) : False := by
  have ho := all_odd h hodd
  rcases four_residues (x 0) (x 1) (x 2) (x 3) with
    h₁ | h₂ | h₃ | h₄ | h₅ | h₆
  · exact first_match_impossible h ho h₁
  · let p := reorder ![0,2,1,3,4,5] (by decide)
    exact first_match_impossible (move h p) (fun i => ho (p i)) h₂
  · let p := reorder ![0,3,1,2,4,5] (by decide)
    exact first_match_impossible (move h p) (fun i => ho (p i)) h₃
  · let p := reorder ![1,2,0,3,4,5] (by decide)
    exact first_match_impossible (move h p) (fun i => ho (p i)) h₄
  · let p := reorder ![1,3,0,2,4,5] (by decide)
    exact first_match_impossible (move h p) (fun i => ho (p i)) h₅
  · let p := reorder ![2,3,0,1,4,5] (by decide)
    exact first_match_impossible (move h p) (fun i => ho (p i)) h₆

private noncomputable def realMap {d : ℕ} (v : Six → (Fin d → ℝ)) :
    (Six → ℝ) →ₗ[ℝ] ℝ × (Fin d → ℝ) where
  toFun a := (∑ i, a i, ∑ i, a i • (v i - v 0))
  map_add' := by
    intro a b
    apply Prod.ext
    · change (∑ i, (a i + b i)) = (∑ i, a i) + ∑ i, b i
      rw [Finset.sum_add_distrib]
    · change (∑ i, (a i + b i) • (v i - v 0)) =
        (∑ i, a i • (v i - v 0)) + ∑ i, b i • (v i - v 0)
      simp only [add_smul, Finset.sum_add_distrib]
  map_smul' := by
    intro r a
    apply Prod.ext
    · change (∑ i, r * a i) = r * ∑ i, a i
      rw [Finset.mul_sum]
    · change (∑ i, (r * a i) • (v i - v 0)) = r • ∑ i, a i • (v i - v 0)
      simp only [Finset.smul_sum, mul_smul]

private def realVec (a : Six → ℤ) : Six → ℝ := fun i => a i

private lemma realMap_reln {d : ℕ} (v : Six → (Fin d → ℝ)) (a : Six → ℤ) :
    realVec a ∈ LinearMap.ker (realMap v) ↔ Reln v a := by
  rw [LinearMap.mem_ker]
  change ((∑ i, (a i : ℝ)), ∑ i, (a i : ℝ) • (v i - v 0)) =
    ((0 : ℝ), (0 : Fin d → ℝ)) ↔ _
  rw [Prod.mk.injEq, ← Int.cast_sum, Int.cast_eq_zero]
  unfold Reln
  apply and_congr_right
  intro ha
  simp only [Int.cast_smul_eq_zsmul, smul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_smul, ha, zero_smul, sub_zero]
  rfl

private lemma positive_finrank {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {S : Submodule ℝ V} {z : V}
    (hz : z ∈ S) (hne : z ≠ 0) : 0 < Module.finrank ℝ S := by
  letI : Nontrivial S :=
    ⟨⟨⟨z, hz⟩, 0, fun he => hne (congrArg Subtype.val he)⟩⟩
  exact Module.finrank_pos

private lemma small_kernel {d : ℕ} {F : Finset (Fin d → ℝ)}
    (v : Six → (Fin d → ℝ)) (hv : ∀ y, y ∈ F ↔ ∃ i, v i = y)
    (hdim : affineDim (F : Set (Fin d → ℝ)) = 4) :
    Module.finrank ℝ (LinearMap.ker (realMap v)) ≤ 1 := by
  let L := realMap v
  let R := LinearMap.range L
  let g : R →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun z => z.val.2
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hcol (i : Six) : ((1 : ℝ), v i - v 0) ∈ R := by
    refine ⟨fun j => if i = j then (1 : ℝ) else 0, ?_⟩
    change ((∑ j : Six, if i = j then (1 : ℝ) else 0),
      ∑ j : Six, (if i = j then (1 : ℝ) else 0) • (v j - v 0)) = _
    simp [ite_smul]
  have hmem (i : Six) : v i - v 0 ∈ LinearMap.range g :=
    ⟨⟨(1, v i - v 0), hcol i⟩, rfl⟩
  have hle : vectorSpan ℝ (F : Set (Fin d → ℝ)) ≤ LinearMap.range g := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y, hy, z, hz, rfl⟩
    obtain ⟨i, rfl⟩ := (hv y).mp hy
    obtain ⟨j, rfl⟩ := (hv z).mp hz
    change v i - v j ∈ LinearMap.range g
    rw [show v i - v j = (v i - v 0) - (v j - v 0) by abel]
    exact (LinearMap.range g).sub_mem (hmem i) (hmem j)
  have hfour := Submodule.finrank_mono hle
  unfold affineDim at hdim
  rw [hdim] at hfour
  let z : R := ⟨(1, v 0 - v 0), hcol 0⟩
  have hz : z ∈ LinearMap.ker g := by
    rw [LinearMap.mem_ker]
    change v 0 - v 0 = 0
    exact sub_self _
  have hn : z ≠ 0 := by
    intro he
    have he' := congrArg (fun t : R => t.val.1) he
    change (1 : ℝ) = 0 at he'
    exact one_ne_zero he'
  have hpos := positive_finrank hz hn
  have hg := g.finrank_range_add_finrank_ker
  have hL := L.finrank_range_add_finrank_ker
  have hd : Module.finrank ℝ (Six → ℝ) = 6 := by simp [Six]
  rw [hd] at hL
  change Module.finrank ℝ R + Module.finrank ℝ (LinearMap.ker (realMap v)) = 6 at hL
  omega

private lemma coordinate_kernel {K : Submodule ℝ (Six → ℝ)}
    (hK : Module.finrank ℝ K ≤ 1)
    {a b : Six → ℝ} (ha : a ∈ K) (hb : b ∈ K)
    (i : Six) (hai : a i ≠ 0) (hbi : b i = 0) : b = 0 := by
  let q : K →ₗ[ℝ] ℝ :=
    { toFun := fun z => z.val i
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hmem : a i ∈ LinearMap.range q := ⟨⟨a, ha⟩, rfl⟩
  have hp := positive_finrank hmem hai
  have hq := q.finrank_range_add_finrank_ker
  by_contra hn
  have hz : (⟨b, hb⟩ : K) ∈ LinearMap.ker q := by
    rw [LinearMap.mem_ker]
    exact hbi
  have hne : (⟨b, hb⟩ : K) ≠ 0 :=
    fun he => hn (congrArg Subtype.val he)
  have hp' := positive_finrank hz hne
  omega

private lemma primitive_relation {d : ℕ} {F : Finset (Fin d → ℝ)}
    (v : Six → (Fin d → ℝ)) (hv : ∀ y, y ∈ F ↔ ∃ i, v i = y)
    (hdim : affineDim (F : Set (Fin d → ℝ)) = 4) :
    ∃ a : Six → ℤ, Reln v a ∧
      (∀ b, Reln v b → ∃ m : ℤ, b = m • a) ∧
      (a = 0 ∨ ∃ i, a i % 2 = 1) := by
  have hK := small_kernel v hv hdim
  let P : ℕ → Prop := fun n =>
    0 < n ∧ ∃ a : Six → ℤ, Reln v a ∧ ∃ i, a i = (n : ℤ)
  by_cases hex : ∃ n, P n
  · let n := Nat.find hex
    have hn : P n := Nat.find_spec hex
    obtain ⟨hnpos, a, ha, i, hai⟩ := hn
    have hap : 0 < a i := by omega
    have hmin (b : Six → ℤ) (hb : Reln v b) (hp : 0 < b i) :
        a i ≤ b i := by
      have hw : P (b i).toNat :=
        ⟨by omega, b, hb, i, by omega⟩
      have hle : n ≤ (b i).toNat := Nat.find_min' hex hw
      omega
    refine ⟨a, ha, ?_, Or.inr ?_⟩
    · intro b hb
      let m := b i / a i
      let t := b - m • a
      have ht : Reln v t := reln_sub_multiple ha hb m
      have hti : t i = b i % a i := by
        change b i - m * a i = b i % a i
        unfold m
        rw [Int.emod_def, mul_comm (b i / a i)]
      have hnonneg := Int.emod_nonneg (b i) (ne_of_gt hap)
      have hlt := Int.emod_lt_of_pos (b i) hap
      have hzero : t i = 0 := by
        by_contra hne
        have hle := hmin t ht (by omega)
        omega
      have hreal : realVec t = 0 := by
        apply coordinate_kernel hK ((realMap_reln v a).mpr ha)
          ((realMap_reln v t).mpr ht) i
        · change (a i : ℝ) ≠ 0
          exact_mod_cast (ne_of_gt hap)
        · simp [realVec, hzero]
      have htz : t = 0 := by
        funext j
        have hj := congrFun hreal j
        change (t j : ℝ) = 0 at hj
        exact_mod_cast hj
      exact ⟨m, sub_eq_zero.mp htz⟩
    · by_contra hnodd
      push_neg at hnodd
      let b : Six → ℤ := fun j => a j / 2
      have hdouble (j : Six) : a j = 2 * b j := by
        have hj := hnodd j
        unfold b
        omega
      have hreal : realVec b = (2 : ℝ)⁻¹ • realVec a := by
        funext j
        change (b j : ℝ) = (2 : ℝ)⁻¹ * (a j : ℝ)
        rw [hdouble j, Int.cast_mul]
        norm_num
        ring
      have hb : Reln v b := by
        apply (realMap_reln v b).mp
        rw [hreal]
        exact (LinearMap.ker (realMap v)).smul_mem _ ((realMap_reln v a).mpr ha)
      have hi := hdouble i
      have hle := hmin b hb (by omega)
      omega
  · refine ⟨0, ⟨by simp, map_zero _⟩, ?_, Or.inl rfl⟩
    have hnonpos (b : Six → ℤ) (hb : Reln v b) (i : Six) : b i ≤ 0 := by
      by_contra hp
      apply hex
      exact ⟨(b i).toNat, by omega, b, hb, i, by omega⟩
    intro b hb
    refine ⟨0, ?_⟩
    rw [zero_smul]
    funext i
    have h₁ := hnonpos b hb i
    have h₂ := hnonpos (-b) (reln_neg hb) i
    change -b i ≤ 0 at h₂
    change b i = 0
    omega

private lemma cancel_integer {d : ℕ} {a : ℤ} (ha : a ≠ 0)
    {v : Fin d → ℝ} (hv : a • v = 0) : v = 0 := by
  have hcast : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  have he : (a : ℝ) • v = 0 := by
    rw [Int.cast_smul_eq_zsmul]
    exact hv
  exact (smul_eq_zero.mp he).resolve_left hcast

private lemma set_six {A : Type*} {F : Finset A} (v : Six → A)
    (hv : ∀ y, y ∈ F ↔ ∃ i, v i = y) :
    (F : Set A) = {v 0, v 1, v 2, v 3, v 4, v 5} := by
  ext y
  change y ∈ F ↔ _
  rw [hv]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩

private lemma sparse_relation {d : ℕ} {v : Six → (Fin d → ℝ)}
    (hv : Function.Injective v) {x : Six → ℤ} (hx : Reln v x)
    (hne : x ≠ 0)
    (hc : x 2 = 0) (hd : x 3 = 0) (he : x 4 = 0) (hf : x 5 = 0) :
    False := by
  have hs := hx.1
  rw [sum_six] at hs
  have hb : x 1 = -x 0 := by omega
  have ha : x 0 ≠ 0 := by
    intro hz
    apply hne
    funext i
    fin_cases i <;> simp [hz, hb, hc, hd, he, hf]
  have hr := hx.2
  change (∑ i, x i • v i) = 0 at hr
  rw [sum_six] at hr
  simp only [hb, hc, hd, he, hf, zero_smul, add_zero, neg_smul] at hr
  have heq : v 0 = v 1 := by
    apply sub_eq_zero.mp
    apply cancel_integer ha
    rw [smul_sub, sub_eq_add_neg]
    exact hr
  exact (by decide : (0 : Six) ≠ 1) (hv heq)

private lemma balanced_relation {d : ℕ} {F : Finset (Fin d → ℝ)}
    (hcard : F.card = 6) (v : Six → (Fin d → ℝ))
    (hv : ∀ y, y ∈ F ↔ ∃ i, v i = y) {x : Six → ℤ}
    (hx : Reln v x) (hne : x ≠ 0)
    (hb : x 1 = -x 0) (hd : x 3 = -x 2) (hf : x 5 = -x 4)
    (hc : x 2 = x 0 ∨ x 2 = -x 0) (he : x 4 = x 0 ∨ x 4 = -x 0) :
    IsBalancedTriangles F := by
  have ha : x 0 ≠ 0 := by
    intro hz
    have hc' : x 2 = 0 := by omega
    have he' : x 4 = 0 := by omega
    apply hne
    funext i
    fin_cases i <;> simp [hb, hd, hf, hz, hc', he']
  have hr := hx.2
  change (∑ i, x i • v i) = 0 at hr
  rw [sum_six] at hr
  have hs := set_six v hv
  rcases hc with hc | hc <;> rcases he with he | he
  · refine ⟨hcard, v 0, v 2, v 4, v 1, v 3, v 5, ?_, ?_⟩
    · rw [hs]
      ext y
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    · apply sub_eq_zero.mp
      apply cancel_integer ha
      simp only [hb, hd, hf, hc, he, neg_smul] at hr
      simp only [smul_sub, smul_add]
      rw [← hr]
      abel
  · refine ⟨hcard, v 0, v 2, v 5, v 1, v 3, v 4, ?_, ?_⟩
    · rw [hs]
      ext y
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    · apply sub_eq_zero.mp
      apply cancel_integer ha
      simp only [hb, hd, hf, hc, he, neg_smul, neg_neg] at hr
      simp only [smul_sub, smul_add]
      rw [← hr]
      abel
  · refine ⟨hcard, v 0, v 3, v 4, v 1, v 2, v 5, ?_, ?_⟩
    · rw [hs]
      ext y
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    · apply sub_eq_zero.mp
      apply cancel_integer ha
      simp only [hb, hd, hf, hc, he, neg_smul, neg_neg] at hr
      simp only [smul_sub, smul_add]
      rw [← hr]
      abel
  · refine ⟨hcard, v 0, v 3, v 5, v 1, v 2, v 4, ?_, ?_⟩
    · rw [hs]
      ext y
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    · apply sub_eq_zero.mp
      apply cancel_integer ha
      simp only [hb, hd, hf, hc, he, neg_smul, neg_neg] at hr
      simp only [smul_sub, smul_add]
      rw [← hr]
      abel

private lemma grid_two_sum (a : Six → ℤ) (p : Equiv.Perm Six) (k : ℕ) :
    (∑ i, a (((reorder ![3,0,4,1,5,2] (by decide)).trans p) i) *
      (grid 2 k i : ℤ)) =
    a (p 0) + a (p 1) + a (p 2) +
      2 * (k : ℤ) * (a (p 1) + 2*a (p 2) + a (p 4) + 2*a (p 5)) := by
  rw [sum_six]
  change
    a (p 3) * (↑(0 + 2*k*0 : ℕ) : ℤ) +
    a (p 0) * (↑(1 + 2*k*0 : ℕ) : ℤ) +
    a (p 4) * (↑(0 + 2*k*1 : ℕ) : ℤ) +
    a (p 1) * (↑(1 + 2*k*1 : ℕ) : ℤ) +
    a (p 5) * (↑(0 + 2*k*2 : ℕ) : ℤ) +
    a (p 2) * (↑(1 + 2*k*2 : ℕ) : ℤ) = _
  push_cast
  ring

private lemma grid_three_sum (a : Six → ℤ) (p : Equiv.Perm Six) (k : ℕ)
    (hs : a (p 0) + a (p 1) + a (p 2) + a (p 3) + a (p 4) + a (p 5) = 0) :
    (∑ i, a (((reorder ![2,4,0,3,5,1] (by decide)).trans p) i) *
      (grid 3 k i : ℤ)) =
    a (p 0) + a (p 1) - a (p 2) - a (p 3) +
      3 * (k : ℤ) * (a (p 1) + a (p 3) + a (p 5)) := by
  rw [sum_six]
  change
    a (p 2) * (↑(0 + 3*k*0 : ℕ) : ℤ) +
    a (p 4) * (↑(1 + 3*k*0 : ℕ) : ℤ) +
    a (p 0) * (↑(2 + 3*k*0 : ℕ) : ℤ) +
    a (p 3) * (↑(0 + 3*k*1 : ℕ) : ℤ) +
    a (p 5) * (↑(1 + 3*k*1 : ℕ) : ℤ) +
    a (p 1) * (↑(2 + 3*k*1 : ℕ) : ℤ) = _
  push_cast
  linear_combination hs

private lemma make_stuck {d : ℕ} {F : Finset (Fin d → ℝ)}
    (hcard : F.card = 6) {f₆ : Fin d → ℝ} (hf₆ : f₆ ∈ F)
    (v : Six → (Fin d → ℝ)) (hv : ∀ y, y ∈ F ↔ ∃ i, v i = y)
    (hinj : Function.Injective v) (a : Six → ℤ)
    (ha : Reln v a) (hne : a ≠ 0)
    (hgen : ∀ b, Reln v b → ∃ m : ℤ, b = m • a)
    (hbal : ¬ IsBalancedTriangles F) (htile : ¬ Success F f₆) :
    Stuck a := by
  intro p
  let w := v ∘ p
  let x := a ∘ p
  have hw : ∀ y, y ∈ F ↔ ∃ i, w i = y := by
    intro y
    rw [hv y]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨p.symm i, by simp [w]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨p i, rfl⟩
  have hwinj : Function.Injective w := hinj.comp p.injective
  have hx : Reln w x := by
    constructor
    · change (∑ i, a (p i)) = 0
      exact (Equiv.sum_comp p a).trans ha.1
    · change (∑ i, a (p i) • v (p i)) = 0
      exact (Equiv.sum_comp p (fun i => a i • v i)).trans ha.2
  have hxne : x ≠ 0 := by
    intro hzero
    apply hne
    funext i
    have he := congrFun hzero (p.symm i)
    simpa [x] using he
  have hs : a (p 0) + a (p 1) + a (p 2) + a (p 3) + a (p 4) + a (p 5) = 0 := by
    have h := hx.1
    rw [sum_six] at h
    exact h
  refine ⟨hs, ?_, ?_, ?_, ?_⟩
  · intro k hk hd
    apply htile
    apply grid_success hf₆ v hv a hgen
      ((reorder ![3,0,4,1,5,2] (by decide)).trans p) 2 3 k
      (by decide) (by decide) hk
    rw [grid_two_sum]
    exact hd
  · intro k hk hd
    apply htile
    apply grid_success hf₆ v hv a hgen
      ((reorder ![2,4,0,3,5,1] (by decide)).trans p) 3 2 k
      (by decide) (by decide) hk
    rw [grid_three_sum a p k hs]
    exact hd
  · exact sparse_relation hwinj hx hxne
  · intro hb hd hf hc he
    exact hbal (balanced_relation hcard w hw hx hxne hb hd hf hc he)

/-- **Theorem 5.2 (Cyclic tilings outside balanced triangles):** For any six-point set `F` of
affine dimension `4` in `ℝ^d` and `f₆ ∈ F`, either `F` is in the balanced-triangles class or
`S = F - f₆` tiles `Γ = ⟨F - F⟩` via a surjective homomorphism onto `ZMod (6 * k)` for some `k ≥ 1`. -/
theorem theorem_5_2_proof {d : ℕ} {F : Finset (Fin d → ℝ)}
    (hcard : F.card = 6) (hdim : affineDim (F : Set (Fin d → ℝ)) = 4)
    {f₆ : Fin d → ℝ} (hf₆ : f₆ ∈ F) :
    IsBalancedTriangles F ∨
    ∃ (k : ℕ) (φ : diffGroup (F : Set (Fin d → ℝ)) →+ ZMod (6 * k)),
      1 ≤ k ∧ Function.Surjective φ ∧
      TilesAddGroup (F.image (· - f₆)) (diffGroup (F : Set (Fin d → ℝ))) ∧
      ∃ B : Set (ZMod (6 * k)),
        ∀ γ ∈ diffGroup (F : Set (Fin d → ℝ)),
          ∃! p : (Fin d → ℝ) × (Fin d → ℝ),
            p.1 ∈ F.image (· - f₆) ∧
            (∃ hγ : p.2 ∈ diffGroup (F : Set (Fin d → ℝ)), φ ⟨p.2, hγ⟩ ∈ B) ∧
            p.1 + p.2 = γ := by
  classical
  change IsBalancedTriangles F ∨ Success F f₆
  let e : Six ≃ ↥F := Fintype.equivOfCardEq (by simp [Six, hcard])
  let v : Six → (Fin d → ℝ) := fun i => (e i).val
  have hv : ∀ y, y ∈ F ↔ ∃ i, v i = y := by
    intro y
    constructor
    · intro hy
      refine ⟨e.symm ⟨y, hy⟩, ?_⟩
      simp [v]
    · rintro ⟨i, rfl⟩
      exact (e i).property
  have hinj : Function.Injective v := by
    intro i j he
    exact e.injective (Subtype.ext he)
  obtain ⟨a, ha, hgen, hcase⟩ := primitive_relation v hv hdim
  rcases hcase with hzero | hodd
  · right
    apply grid_success hf₆ v hv a hgen (Equiv.refl _) 2 3 1
      (by decide) (by decide) (by decide)
    simp [hzero]
  · by_cases hbal : IsBalancedTriangles F
    · exact Or.inl hbal
    right
    by_contra htile
    have hne : a ≠ 0 := by
      intro hz
      obtain ⟨i, hi⟩ := hodd
      simp [hz] at hi
    exact stuck_impossible
      (make_stuck hcard hf₆ v hv hinj a ha hne hgen hbal htile) hodd

end LatticeVolumesIllumination.Sec5
