-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LatticeVolumesIllumination.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Section 5.3 (Part 2): Non-Tiling of Balanced Triangles (Theorem 5.3)

Proves `theorem_5_3_proof` by a finite counting argument using the reflected
cover of a tiling and the commuting sums of the three shifts in each triangle.
-/

open Set Finset
open scoped Pointwise Classical

@[expose] public section

namespace LatticeVolumesIllumination.Sec5

section

variable {G : Type*} [AddCommGroup G]

private lemma reflected_cover {S : Finset G} {Γ : AddSubgroup G} {B : Set G}
    (hS : ∀ s ∈ S, s ∈ Γ) (h0 : (0 : G) ∈ S)
    (h : ∀ x ∈ Γ, ∃! s : G, s ∈ S ∧ x - s ∈ B)
    (y : G) (hy : y ∈ Γ) :
    ∃ t ∈ S, y + t ∈ B := by
  have hex (t : ↥S) : ∃ s : ↥S, y + t.val - s.val ∈ B := by
    obtain ⟨s, ⟨hs, hb⟩, _⟩ := h _ (Γ.add_mem hy (hS _ t.property))
    exact ⟨⟨s, hs⟩, hb⟩
  let f : ↥S → ↥S := fun t => Classical.choose (hex t)
  have hf (t : ↥S) : y + t.val - (f t).val ∈ B :=
    Classical.choose_spec (hex t)
  have hinj : Function.Injective f := by
    intro t u he
    have ht := hf t
    have hu := hf u
    rw [he] at ht
    have hz : y + t.val + u.val - (f u).val ∈ Γ :=
      Γ.sub_mem
        (Γ.add_mem (Γ.add_mem hy (hS _ t.property)) (hS _ u.property))
        (hS _ (f u).property)
    apply Subtype.ext
    apply (h _ hz).unique
    · refine ⟨t.property, ?_⟩
      rw [show y + t.val + u.val - (f u).val - t.val =
        y + u.val - (f u).val by abel]
      exact hu
    · refine ⟨u.property, ?_⟩
      rw [show y + t.val + u.val - (f u).val - u.val =
        y + t.val - (f u).val by abel]
      exact ht
  obtain ⟨t, ht⟩ := (Finite.surjective_of_injective hinj) (⟨0, h0⟩ : ↥S)
  refine ⟨t.val, t.property, ?_⟩
  have hb := hf t
  rw [ht] at hb
  simpa only [sub_zero] using hb

private lemma tiling_data [DecidableEq G] {S : Finset G} {Γ : AddSubgroup G}
    (p : Fin 6 → G) (hS : Finset.univ.image p = S)
    (hcard : S.card = 6) (h0 : (0 : G) ∈ S)
    (htile : TilesAddGroup S Γ) :
    (∀ i, p i ∈ Γ) ∧
      ∃ g : G → ℕ,
        (∀ x ∈ Γ, (∑ i, g (x - p i)) = 1) ∧
        (∀ y ∈ Γ, ∃ i, g (y + p i) = 1) := by
  obtain ⟨hmem, B, _, hrep⟩ := htile
  have hreps (x : G) (hx : x ∈ Γ) :
      ∃! s : G, s ∈ S ∧ x - s ∈ B := by
    obtain ⟨⟨s, b⟩, ⟨hs, hb, he⟩, hu⟩ := hrep x hx
    change s + b = x at he
    refine ⟨s, ⟨hs, ?_⟩, ?_⟩
    · rw [show x - s = b by rw [← he]; abel]
      exact hb
    · rintro t ⟨ht, hbt⟩
      have he' : t + (x - t) = x := by abel
      exact congrArg Prod.fst (hu (t, x - t) ⟨ht, hbt, he'⟩)
  have hinj : Set.InjOn p (↑(Finset.univ : Finset (Fin 6))) := by
    apply Finset.card_image_iff.mp
    rw [hS, hcard]
    simp
  let g : G → ℕ := fun x => if x ∈ B then 1 else 0
  refine ⟨?_, g, ?_, ?_⟩
  · intro i
    apply hmem
    rw [← hS]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  · intro x hx
    obtain ⟨s, ⟨hs, hb⟩, hu⟩ := hreps x hx
    calc
      (∑ i, g (x - p i)) =
          ∑ t ∈ Finset.univ.image p, g (x - t) := by
            rw [Finset.sum_image hinj]
      _ = 1 := by
        rw [hS, Finset.sum_eq_single_of_mem s hs]
        · simp [g, hb]
        · intro t ht hne
          have hbt : x - t ∉ B := fun h' => hne (hu t ⟨ht, h'⟩)
          simp [g, hbt]
  · intro y hy
    obtain ⟨t, ht, hb⟩ := reflected_cover hmem h0 hreps y hy
    rw [← hS] at ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨i, by simp [g, hb]⟩

private def tri (a b c : G) (g : G → ℕ) (x : G) : ℕ :=
  g (x - a) + g (x - b) + g (x - c)

private lemma tri_comm (a b c u v w : G) (g : G → ℕ) (x : G) :
    tri a b c (tri u v w g) x = tri u v w (tri a b c g) x := by
  have swap (r s : G) : x - r - s = x - s - r := by abel
  simp only [tri]
  rw [swap a u, swap a v, swap a w,
      swap b u, swap b v, swap b w,
      swap c u, swap c v, swap c w]
  ac_rfl

private lemma tri_lower {a b c x y : G} (g : G → ℕ)
    (hxy : x = y + (a + b + c))
    (h : g (y + a) = 1 ∨ g (y + b) = 1 ∨ g (y + c) = 1) :
    2 ≤ tri a b c (tri a b c g) x := by
  subst x
  simp only [tri]
  rw [show y + (a + b + c) - b - c = y + a by abel,
      show y + (a + b + c) - c - b = y + a by abel,
      show y + (a + b + c) - a - c = y + b by abel,
      show y + (a + b + c) - c - a = y + b by abel,
      show y + (a + b + c) - a - b = y + c by abel,
      show y + (a + b + c) - b - a = y + c by abel]
  omega

private lemma tri_row_sum {Γ : AddSubgroup G} {A B : G → ℕ}
    (h : ∀ x ∈ Γ, A x + B x = 1)
    {a b c : G} (ha : a ∈ Γ) (hb : b ∈ Γ) (hc : c ∈ Γ)
    (x : G) (hx : x ∈ Γ) :
    tri a b c A x + tri a b c B x = 3 := by
  have h₁ := h _ (Γ.sub_mem hx ha)
  have h₂ := h _ (Γ.sub_mem hx hb)
  have h₃ := h _ (Γ.sub_mem hx hc)
  simp only [tri]
  omega

private lemma triangle_obstruction (Γ : AddSubgroup G)
    (a b c u v w : G)
    (ha : a ∈ Γ) (hb : b ∈ Γ) (hc : c ∈ Γ)
    (hu : u ∈ Γ) (hv : v ∈ Γ) (hw : w ∈ Γ)
    (hbal : a + b + c = u + v + w)
    (g : G → ℕ)
    (hp : ∀ x ∈ Γ, tri a b c g x + tri u v w g x = 1)
    (hcover : ∀ y ∈ Γ,
      (g (y + a) = 1 ∨ g (y + b) = 1 ∨ g (y + c) = 1) ∨
      (g (y + u) = 1 ∨ g (y + v) = 1 ∨ g (y + w) = 1)) :
    False := by
  let A := tri a b c g
  let B := tri u v w g
  have hab : ∀ x ∈ Γ, A x + B x = 1 := hp
  have bounds (x : G) (hx : x ∈ Γ) :
      2 ≤ tri a b c A x ∧ tri u v w A x ≤ 1 := by
    have hr := tri_row_sum hab ha hb hc x hx
    have hs := tri_row_sum hab hu hv hw x hx
    have he : tri a b c B x = tri u v w A x :=
      tri_comm a b c u v w g x
    let y := x - (a + b + c)
    have hy : y ∈ Γ :=
      Γ.sub_mem hx (Γ.add_mem (Γ.add_mem ha hb) hc)
    have hxy : x = y + (a + b + c) :=
      (sub_add_cancel x (a + b + c)).symm
    rcases hcover y hy with h | h
    · have h₂ : 2 ≤ tri a b c A x := tri_lower g hxy h
      constructor <;> omega
    · have hxy' : x = y + (u + v + w) :=
        hxy.trans (congrArg (fun z => y + z) hbal)
      have h₂ : 2 ≤ tri u v w B x := tri_lower g hxy' h
      constructor <;> omega
  have h₁ := (bounds _ (Γ.sub_mem Γ.zero_mem ha)).2
  have h₂ := (bounds _ (Γ.sub_mem Γ.zero_mem hb)).2
  have h₃ := (bounds _ (Γ.sub_mem Γ.zero_mem hc)).2
  have h₄ := (bounds _ (Γ.sub_mem Γ.zero_mem hu)).1
  have h₅ := (bounds _ (Γ.sub_mem Γ.zero_mem hv)).1
  have h₆ := (bounds _ (Γ.sub_mem Γ.zero_mem hw)).1
  have he :
      tri u v w A (0 - a) + tri u v w A (0 - b) + tri u v w A (0 - c) =
      tri a b c A (0 - u) + tri a b c A (0 - v) + tri a b c A (0 - w) :=
    tri_comm a b c u v w A 0
  omega

private lemma sum_six (v : Fin 6 → ℕ) :
    (∑ i, v i) = v 0 + v 1 + v 2 + (v 3 + v 4 + v 5) := by
  simp [Fin.sum_univ_succ, add_assoc] <;> rfl

end

/-- **Theorem 5.3 (Non-tiling of balanced triangles):** A balanced-triangles six-point set `F`
in `ℝ^d` (translated so `0 ∈ S = F - f₀`) does not tile `Γ = ⟨F - F⟩` by translations, even
with a nonperiodic complement. -/
theorem theorem_5_3_proof {d : ℕ} {F : Finset (Fin d → ℝ)}
    (hbal : IsBalancedTriangles F) {f₀ : Fin d → ℝ} (hf₀ : f₀ ∈ F) :
    ¬ TilesAddGroup (F.image (· - f₀)) (diffGroup (F : Set (Fin d → ℝ))) := by
  intro ht
  obtain ⟨hcard, a₁, a₂, a₃, b₁, b₂, b₃, hF, heq⟩ := hbal
  let q : Fin 6 → (Fin d → ℝ) := ![a₁, a₂, a₃, b₁, b₂, b₃]
  have hq : Finset.univ.image q = F := by
    apply Finset.ext
    intro x
    rw [Finset.mem_image]
    change (∃ i ∈ (Finset.univ : Finset (Fin 6)), q i = x) ↔
      x ∈ (F : Set (Fin d → ℝ))
    rw [hF]
    simp only [Finset.mem_univ, true_and, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
  let S := F.image (· - f₀)
  let p : Fin 6 → (Fin d → ℝ) := fun i => q i - f₀
  have hS : Finset.univ.image p = S := by
    change Finset.univ.image p = F.image (· - f₀)
    rw [← hq, Finset.image_image] <;> rfl
  have hsub : Function.Injective (fun x : Fin d → ℝ => x - f₀) := by
    intro x y h
    have h' := congrArg (fun z : Fin d → ℝ => z + f₀) h
    simpa only [sub_add_cancel] using h'
  have hScard : S.card = 6 :=
    (Finset.card_image_of_injective F hsub).trans hcard
  have h0 : (0 : Fin d → ℝ) ∈ S := by
    change 0 ∈ F.image (· - f₀)
    exact Finset.mem_image.mpr ⟨f₀, hf₀, sub_self f₀⟩
  obtain ⟨hm, g, hsum, hcov⟩ := tiling_data p hS hScard h0 ht
  refine triangle_obstruction (diffGroup (F : Set (Fin d → ℝ)))
    (p 0) (p 1) (p 2) (p 3) (p 4) (p 5)
    (hm 0) (hm 1) (hm 2) (hm 3) (hm 4) (hm 5) ?_ g ?_ ?_
  · change a₁ - f₀ + (a₂ - f₀) + (a₃ - f₀) =
      b₁ - f₀ + (b₂ - f₀) + (b₃ - f₀)
    calc
      _ = (a₁ + a₂ + a₃) - (f₀ + f₀ + f₀) := by abel
      _ = (b₁ + b₂ + b₃) - (f₀ + f₀ + f₀) := by rw [heq]
      _ = _ := by abel
  · intro x hx
    have h := hsum x hx
    rw [sum_six] at h
    exact h
  · intro y hy
    obtain ⟨i, hi⟩ := hcov y hy
    fin_cases i
    · exact Or.inl (Or.inl hi)
    · exact Or.inl (Or.inr (Or.inl hi))
    · exact Or.inl (Or.inr (Or.inr hi))
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr (Or.inl hi))
    · exact Or.inr (Or.inr (Or.inr hi))

end LatticeVolumesIllumination.Sec5
