-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LatticeVolumesIllumination.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Section 7.2: The Linear-Overlap Bound `3 |F + Y| > 17 m(Y)` (Proposition 7.2)

Proves `proposition_7_2_proof`: for reflected six-point `F ⊂ int(K)` and nonempty finite
`Y ⊂ ∂K` with `|(F + y) ∩ (F + z)| ≤ 1` for all distinct `y, z ∈ Y`,
`17 m(Y) < 3 |F + Y|`. Uses `StehlikTauCritical`.
-/

open Set Finset
open scoped Pointwise Classical

@[expose] public section

namespace LatticeVolumesIllumination.Sec7

noncomputable section

set_option maxHeartbeats 800000

private abbrev V (d : ℕ) := Fin d → ℝ

variable {d : ℕ} {K : Set (Fin d → ℝ)} {F Z W : Finset (Fin d → ℝ)}

private abbrev lights (K : Set (V d)) (Z : Finset (V d)) :=
  minLights K (Z : Set (V d))

private abbrev outs (F Z : Finset (V d)) := (F + Z).card

private def row (F : Finset (V d)) (z : V d) : Finset (V d) :=
  F.image (· + z)

private def bucket (F Z : Finset (V d)) (x : V d) : Finset (V d) :=
  Z.filter fun z => x ∈ row F z

private def priv (F Z : Finset (V d)) (z : V d) : Finset (V d) :=
  (row F z).filter fun x => (bucket F Z x).card = 1

private abbrev pcount (F Z : Finset (V d)) (z : V d) :=
  (priv F Z z).card

private def lowRow (F Z : Finset (V d)) (z : V d) : Finset (V d) :=
  (row F z).filter fun x => (bucket F Z x).card ≤ 2

private def heavy (F Z : Finset (V d)) : Finset (V d) :=
  Z.filter fun z => 2 ≤ pcount F Z z

private def level (F Z : Finset (V d)) (a : ℕ) : Finset (V d) :=
  (F + Z).filter fun x => (bucket F Z x).card = a

private def LinearRows (F Z : Finset (V d)) : Prop :=
  ∀ y ∈ Z, ∀ z ∈ Z, y ≠ z → (row F y ∩ row F z).card ≤ 1

private def Isolated (F Z : Finset (V d)) (z : V d) : Prop :=
  z ∈ Z ∧ ∀ y ∈ Z, y ≠ z → Disjoint (row F z) (row F y)

private def GoodProper (K : Set (V d)) (F Z : Finset (V d)) : Prop :=
  ∀ W : Finset (V d), W ⊆ Z → W.card < Z.card → W.Nonempty →
    17 * lights K W < 3 * outs F W

private def Bad (K : Set (V d)) (F Z : Finset (V d)) : Prop :=
  Z.Nonempty ∧ 3 * outs F Z ≤ 17 * lights K Z

private lemma mem_row {z x : V d} :
    x ∈ row F z ↔ ∃ f ∈ F, f + z = x := by
  simp only [row, Finset.mem_image]

private lemma mem_bucket {x z : V d} :
    z ∈ bucket F Z x ↔ z ∈ Z ∧ x ∈ row F z := by
  simp only [bucket, Finset.mem_filter]

private lemma bucket_sub (F Z : Finset (V d)) (x : V d) :
    bucket F Z x ⊆ Z :=
  Finset.filter_subset _ _

private lemma row_card (F : Finset (V d)) (z : V d) :
    (row F z).card = F.card := by
  unfold row
  apply Finset.card_image_of_injective
  intro a b hab
  exact add_right_cancel hab

private lemma row_sub {z : V d} (hz : z ∈ Z) :
    row F z ⊆ F + Z := by
  intro x hx
  obtain ⟨f, hf, rfl⟩ := mem_row.mp hx
  exact Finset.mem_add.mpr ⟨f, hf, z, hz, rfl⟩

private lemma mem_out_iff {x : V d} :
    x ∈ F + Z ↔ ∃ z ∈ Z, x ∈ row F z := by
  constructor
  · intro hx
    obtain ⟨f, hf, z, hz, rfl⟩ := Finset.mem_add.mp hx
    exact ⟨z, hz, mem_row.mpr ⟨f, hf, rfl⟩⟩
  · rintro ⟨z, hz, hx⟩
    exact row_sub hz hx

private lemma bucket_pos {x : V d} (hx : x ∈ F + Z) :
    0 < (bucket F Z x).card := by
  obtain ⟨z, hz, hzx⟩ := mem_out_iff.mp hx
  exact Finset.card_pos.mpr ⟨z, mem_bucket.mpr ⟨hz, hzx⟩⟩

private lemma outs_mono (F : Finset (V d)) (h : W ⊆ Z) :
    outs F W ≤ outs F Z := by
  apply Finset.card_le_card
  intro x hx
  obtain ⟨z, hz, hzx⟩ := mem_out_iff.mp hx
  exact mem_out_iff.mpr ⟨z, h hz, hzx⟩

private lemma linear_sub (hl : LinearRows F Z) (h : W ⊆ Z) :
    LinearRows F W := by
  intro y hy z hz hne
  exact hl y (h hy) z (h hz) hne

private lemma bucket_mono (F : Finset (V d)) (h : W ⊆ Z) (x : V d) :
    bucket F W x ⊆ bucket F Z x := by
  intro z hz
  obtain ⟨hz, hx⟩ := mem_bucket.mp hz
  exact mem_bucket.mpr ⟨h hz, hx⟩

private lemma priv_mono (h : W ⊆ Z) {z : V d} (hz : z ∈ W) :
    priv F Z z ⊆ priv F W z := by
  intro x hx
  obtain ⟨hrow, hc⟩ := Finset.mem_filter.mp hx
  have hle := Finset.card_le_card (bucket_mono F h x)
  have hp := bucket_pos (F := F) (Z := W) (row_sub hz hrow)
  exact Finset.mem_filter.mpr ⟨hrow, by omega⟩

private lemma priv_pos_sub
    (hp : ∀ z ∈ Z, 1 ≤ pcount F Z z) (h : W ⊆ Z) :
    ∀ z ∈ W, 1 ≤ pcount F W z := by
  intro z hz
  exact le_trans (hp z (h hz)) (Finset.card_le_card (priv_mono h hz))

private lemma bucket_inter_le_one
    (hl : LinearRows F Z) {x y : V d} (hne : x ≠ y) :
    (bucket F Z x ∩ bucket F Z y).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  by_contra hab
  obtain ⟨hax, hay⟩ := Finset.mem_inter.mp ha
  obtain ⟨hbx, hby⟩ := Finset.mem_inter.mp hb
  obtain ⟨haZ, hax⟩ := mem_bucket.mp hax
  obtain ⟨_, hay⟩ := mem_bucket.mp hay
  obtain ⟨hbZ, hbx⟩ := mem_bucket.mp hbx
  obtain ⟨_, hby⟩ := mem_bucket.mp hby
  have hc := hl a haZ b hbZ hab
  exact hne (Finset.card_le_one.mp hc
    x (Finset.mem_inter.mpr ⟨hax, hbx⟩)
    y (Finset.mem_inter.mpr ⟨hay, hby⟩))

private lemma lights_empty (K : Set (V d)) :
    lights K ∅ = 0 := by
  apply Nat.eq_zero_of_le_zero
  unfold lights minLights
  apply Nat.sInf_le
  refine ⟨∅, by simp, ?_⟩
  intro x hx
  simp at hx

private lemma finite_cover_exists
    (hK : IsConvexBody K) (hZ : (Z : Set (V d)) ⊆ frontier K) :
    ∃ D : Finset (V d), IlluminatesSet K D (Z : Set (V d)) := by
  obtain ⟨q, hq⟩ := hK.2.2
  refine ⟨Z.image (fun z => q - z), ?_⟩
  intro z hz
  refine ⟨q - z, Finset.mem_image.mpr ⟨z, hz, rfl⟩, ?_, 1, by norm_num, ?_⟩
  · intro heq
    have hqz : q = z := sub_eq_zero.mp heq
    exact (hZ hz).2 (hqz ▸ hq)
  · simpa [add_comm] using hq

private lemma lights_attained
    (hK : IsConvexBody K) (hZ : (Z : Set (V d)) ⊆ frontier K) :
    ∃ D : Finset (V d), D.card ≤ lights K Z ∧
      IlluminatesSet K D (Z : Set (V d)) := by
  let S : Set ℕ := {n | ∃ U : Finset (V d), U.card ≤ n ∧
    IlluminatesSet K U (Z : Set (V d))}
  obtain ⟨D, hD⟩ := finite_cover_exists hK hZ
  have hne : S.Nonempty := ⟨D.card, D, le_rfl, hD⟩
  exact Nat.sInf_mem hne

private lemma lights_le_of_cover {D : Finset (V d)}
    (hD : IlluminatesSet K D (Z : Set (V d))) :
    lights K Z ≤ D.card := by
  unfold lights minLights
  exact Nat.sInf_le ⟨D, le_rfl, hD⟩

private lemma frontier_sub (hZ : (Z : Set (V d)) ⊆ frontier K)
    (h : W ⊆ Z) : (W : Set (V d)) ⊆ frontier K := by
  intro x hx
  exact hZ (h hx)

private lemma lights_union_le
    (hK : IsConvexBody K)
    {A B : Finset (V d)}
    (ha : (A : Set (V d)) ⊆ frontier K)
    (hb : (B : Set (V d)) ⊆ frontier K) :
    lights K (A ∪ B) ≤ lights K A + lights K B := by
  obtain ⟨D, hD, hd⟩ := lights_attained hK ha
  obtain ⟨E, hE, he⟩ := lights_attained hK hb
  have hc : IlluminatesSet K (D ∪ E) ((A ∪ B : Finset (V d)) : Set (V d)) := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨u, hu, hi⟩ := hd z hz
      exact ⟨u, Finset.mem_union.mpr (Or.inl hu), hi⟩
    · obtain ⟨u, hu, hi⟩ := he z hz
      exact ⟨u, Finset.mem_union.mpr (Or.inr hu), hi⟩
  exact le_trans (lights_le_of_cover hc)
    (le_trans (Finset.card_union_le D E) (Nat.add_le_add hD hE))

private lemma reflected_light
    (hZ : (Z : Set (V d)) ⊆ frontier K)
    {q : V d} (hq : ∀ f ∈ F, q - f ∈ interior K)
    {x z : V d} (hz : z ∈ bucket F Z x) :
    Illuminates K (q - x) z := by
  obtain ⟨hzZ, hx⟩ := mem_bucket.mp hz
  obtain ⟨f, hf, rfl⟩ := mem_row.mp hx
  have heq : z + (q - (f + z)) = q - f := by
    rw [sub_add_eq_sub_sub, add_comm, sub_add_cancel]
  refine ⟨?_, 1, by norm_num, ?_⟩
  · intro hzero
    rw [hzero, add_zero] at heq
    exact (hZ hzZ).2 (heq.symm ▸ hq f hf)
  · rw [one_smul, heq]
    exact hq f hf

private lemma lights_delete_bucket
    (hK : IsConvexBody K) (hZ : (Z : Set (V d)) ⊆ frontier K)
    (hr : SatisfiesReflection K F) (x : V d) :
    lights K Z ≤ lights K (Z \ bucket F Z x) + 1 := by
  obtain ⟨q, hq⟩ := hr
  obtain ⟨D, hD, hd⟩ := lights_attained hK
    (frontier_sub hZ (Finset.sdiff_subset (s := Z) (t := bucket F Z x)))
  have hc : IlluminatesSet K (insert (q - x) D) (Z : Set (V d)) := by
    intro z hz
    by_cases hb : z ∈ bucket F Z x
    · exact ⟨q - x, Finset.mem_insert_self _ _, reflected_light hZ hq hb⟩
    · obtain ⟨u, hu, hi⟩ := hd z (Finset.mem_sdiff.mpr ⟨hz, hb⟩)
      exact ⟨u, Finset.mem_insert_of_mem hu, hi⟩
  have hi := Finset.card_insert_le (q - x) D
  exact le_trans (lights_le_of_cover hc) (by omega)

private lemma lights_delete_one
    (hK : IsConvexBody K) (hZ : (Z : Set (V d)) ⊆ frontier K)
    (z : V d) :
    lights K Z ≤ lights K (Z.erase z) + 1 := by
  obtain ⟨q, hq⟩ := hK.2.2
  obtain ⟨D, hD, hd⟩ := lights_attained hK
    (frontier_sub hZ (Finset.erase_subset z Z))
  have hc : IlluminatesSet K (insert (q - z) D) (Z : Set (V d)) := by
    intro y hy
    by_cases he : y = z
    · subst y
      refine ⟨q - z, Finset.mem_insert_self _ _, ?_, 1, by norm_num, ?_⟩
      · intro hz
        exact (hZ hy).2 ((sub_eq_zero.mp hz) ▸ hq)
      · simpa [add_comm] using hq
    · obtain ⟨u, hu, hi⟩ := hd y (Finset.mem_erase.mpr ⟨he, hy⟩)
      exact ⟨u, Finset.mem_insert_of_mem hu, hi⟩
  have hi := Finset.card_insert_le (q - z) D
  exact le_trans (lights_le_of_cover hc) (by omega)

private lemma incidence_swap (F Z : Finset (V d)) (c : V d → V d → ℕ) :
    (∑ z ∈ Z, ∑ x ∈ row F z, c z x) =
      ∑ x ∈ F + Z, ∑ z ∈ bucket F Z x, c z x := by
  calc
    _ = ∑ z ∈ Z, ∑ x ∈ F + Z, if x ∈ row F z then c z x else 0 := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [← Finset.sum_filter]
      have he : (F + Z).filter (fun x => x ∈ row F z) = row F z := by
        ext x
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨row_sub hz h, h⟩⟩
      rw [he]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x hx
      rw [← Finset.sum_filter]
      rfl

private lemma incidence_total (h6 : F.card = 6) (Z : Finset (V d)) :
    (∑ x ∈ F + Z, (bucket F Z x).card) = 6 * Z.card := by
  have h := incidence_swap F Z (fun _ _ => 1)
  simpa [row_card, h6, Nat.mul_comm] using h.symm

private lemma column_sum (F Z : Finset (V d)) (c : V d → ℕ) :
    (∑ z ∈ Z, ∑ x ∈ row F z, c x) =
      ∑ x ∈ F + Z, (bucket F Z x).card * c x := by
  simpa [smul_eq_mul] using incidence_swap F Z (fun _ x => c x)

private lemma sum_indicator {α : Type*} (S : Finset α) (P : α → Prop)
    [DecidablePred P] :
    (∑ x ∈ S, if P x then 1 else 0) = (S.filter P).card := by
  rw [← Finset.sum_filter]
  simp

private lemma private_total (F Z : Finset (V d)) :
    (∑ z ∈ Z, pcount F Z z) = (level F Z 1).card := by
  calc
    _ = ∑ z ∈ Z, ∑ x ∈ row F z,
          if (bucket F Z x).card = 1 then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [sum_indicator]
      rfl
    _ = ∑ x ∈ F + Z, (bucket F Z x).card *
          (if (bucket F Z x).card = 1 then 1 else 0) :=
      column_sum F Z (fun x => if (bucket F Z x).card = 1 then 1 else 0)
    _ = ∑ x ∈ F + Z, if (bucket F Z x).card = 1 then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      split_ifs with h <;> simp [*]
    _ = _ := by
      rw [sum_indicator]
      rfl

private lemma private_total_sub {T : Finset (V d)} (hT : T ⊆ Z) :
    (∑ z ∈ T, pcount F Z z) =
      ((F + T).filter fun x => (bucket F Z x).card = 1).card := by
  calc
    _ = ∑ z ∈ T, ∑ x ∈ row F z,
          if (bucket F Z x).card = 1 then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [sum_indicator]
      rfl
    _ = ∑ x ∈ F + T, (bucket F T x).card *
          (if (bucket F Z x).card = 1 then 1 else 0) :=
      column_sum F T (fun x => if (bucket F Z x).card = 1 then 1 else 0)
    _ = ∑ x ∈ F + T, if (bucket F Z x).card = 1 then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      by_cases he : (bucket F Z x).card = 1
      · have hle := Finset.card_le_card (bucket_mono F hT x)
        have hpos := bucket_pos hx
        have h1 : (bucket F T x).card = 1 := by omega
        simp [h1, he]
      · simp [he]
    _ = _ := sum_indicator _ _

private lemma loss_bound {T X : Finset (V d)}
    (hT : T ⊆ Z)
    (hX : ∀ x ∈ X, 2 ≤ (bucket F Z x).card ∧ bucket F Z x ⊆ T) :
    outs F (Z \ T) + X.card + (∑ z ∈ T, pcount F Z z) ≤ outs F Z := by
  let A := F + (Z \ T)
  let P := (F + T).filter fun x => (bucket F Z x).card = 1
  have ha : A ⊆ F + Z := by
    intro x hx
    obtain ⟨z, hz, hzx⟩ := mem_out_iff.mp hx
    exact mem_out_iff.mpr ⟨z, (Finset.mem_sdiff.mp hz).1, hzx⟩
  have hXsub : X ⊆ F + Z := by
    intro x hx
    have hp := (hX x hx).1
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < (bucket F Z x).card by omega)
    exact mem_out_iff.mpr ⟨z, (mem_bucket.mp hz).1, (mem_bucket.mp hz).2⟩
  have hPsub : P ⊆ F + Z := by
    intro x hx
    obtain ⟨z, hz, hzx⟩ := mem_out_iff.mp (Finset.mem_filter.mp hx).1
    exact mem_out_iff.mpr ⟨z, hT hz, hzx⟩
  have hax : Disjoint A X := by
    apply Finset.disjoint_left.mpr
    intro x hx hxX
    obtain ⟨z, hz, hzx⟩ := mem_out_iff.mp hx
    obtain ⟨hzZ, hzT⟩ := Finset.mem_sdiff.mp hz
    exact hzT ((hX x hxX).2 (mem_bucket.mpr ⟨hzZ, hzx⟩))
  have hap : Disjoint A P := by
    apply Finset.disjoint_left.mpr
    intro x hx hxP
    obtain ⟨z, hz, hzx⟩ := mem_out_iff.mp hx
    obtain ⟨hzZ, hzT⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨hxT, hc⟩ := Finset.mem_filter.mp hxP
    obtain ⟨y, hy, hyx⟩ := mem_out_iff.mp hxT
    have he : z = y := Finset.card_le_one.mp (le_of_eq hc)
      z (mem_bucket.mpr ⟨hzZ, hzx⟩) y (mem_bucket.mpr ⟨hT hy, hyx⟩)
    exact hzT (he.symm ▸ hy)
  have hxp : Disjoint X P := by
    apply Finset.disjoint_left.mpr
    intro x hx hxP
    have h1 := (Finset.mem_filter.mp hxP).2
    have h2 := (hX x hx).1
    omega
  have hu : (A ∪ X) ∪ P ⊆ F + Z :=
    Finset.union_subset (Finset.union_subset ha hXsub) hPsub
  have hc := Finset.card_le_card hu
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hap, hxp⟩),
    Finset.card_union_of_disjoint hax] at hc
  rw [private_total_sub hT]
  exact hc

private lemma loss_bucket (x : V d) (hx : 2 ≤ (bucket F Z x).card) :
    outs F (Z \ bucket F Z x) + 1 +
      (∑ z ∈ bucket F Z x, pcount F Z z) ≤ outs F Z := by
  have h := loss_bound (F := F) (Z := Z) (T := bucket F Z x)
    (X := {x}) (bucket_sub F Z x) (by
      intro y hy
      have he := Finset.mem_singleton.mp hy
      subst y
      exact ⟨hx, Finset.Subset.refl _⟩)
  simpa using h

private lemma loss_erase {z : V d} (hz : z ∈ Z) :
    outs F (Z.erase z) + pcount F Z z ≤ outs F Z := by
  have h := loss_bound (F := F) (Z := Z) (T := {z})
    (X := ∅) (Finset.singleton_subset_iff.mpr hz) (by simp)
  simpa [Finset.sdiff_singleton_eq_erase] using h

private lemma lower_private_sum
    (hp : ∀ z ∈ Z, 1 ≤ pcount F Z z)
    {T : Finset (V d)} (ht : T ⊆ Z) :
    T.card ≤ ∑ z ∈ T, pcount F Z z := by
  have h : (∑ _z ∈ T, (1 : ℕ)) ≤ ∑ z ∈ T, pcount F Z z :=
    Finset.sum_le_sum fun z hz => hp z (ht hz)
  simpa using h

private lemma lower_private_sum_at
    (hp : ∀ z ∈ Z, 1 ≤ pcount F Z z)
    {T : Finset (V d)} (ht : T ⊆ Z) {z : V d} (hz : z ∈ T) :
    T.card + pcount F Z z ≤ (∑ y ∈ T, pcount F Z y) + 1 := by
  have h := lower_private_sum hp
    (Finset.Subset.trans (Finset.erase_subset z T) ht)
  rw [Finset.card_erase_of_mem hz] at h
  have he := Finset.sum_erase_add _ (pcount F Z) hz
  have hpos := Finset.card_pos.mpr ⟨z, hz⟩
  omega

private lemma square_sum_row_bound
    (h6 : F.card = 6) (hl : LinearRows F Z) {z : V d} (hz : z ∈ Z) :
    (∑ x ∈ row F z, (bucket F Z x).card) ≤ Z.card + 5 := by
  have he :
      (∑ x ∈ row F z, (bucket F Z x).card) =
        ∑ y ∈ Z, (row F z ∩ row F y).card := by
    calc
      _ = ∑ x ∈ row F z, ∑ y ∈ Z, if x ∈ row F y then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [sum_indicator]
        rfl
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro y hy
        rw [sum_indicator]
        congr 1
  rw [he, ← Finset.sum_erase_add _ _ hz]
  have hle :
      (∑ y ∈ Z.erase z, (row F z ∩ row F y).card) ≤
        ∑ _y ∈ Z.erase z, (1 : ℕ) := by
    apply Finset.sum_le_sum
    intro y hy
    obtain ⟨hne, hyZ⟩ := Finset.mem_erase.mp hy
    exact hl z hz y hyZ hne.symm
  simp only [Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_erase_of_mem hz] at hle
  rw [Finset.inter_self, row_card, h6]
  have hpos := Finset.card_pos.mpr ⟨z, hz⟩
  exact le_trans (Nat.add_le_add hle (le_refl 6)) (by omega)

private lemma square_sum_bound (h6 : F.card = 6) (hl : LinearRows F Z) :
    (∑ x ∈ F + Z, (bucket F Z x).card * (bucket F Z x).card) ≤
      Z.card * (Z.card + 5) := by
  rw [← column_sum F Z (fun x => (bucket F Z x).card)]
  have h :
      (∑ z ∈ Z, ∑ x ∈ row F z, (bucket F Z x).card) ≤
        ∑ _z ∈ Z, (Z.card + 5) :=
    Finset.sum_le_sum fun z hz => square_sum_row_bound h6 hl hz
  simpa [smul_eq_mul] using h

private lemma pointwise_square_one (k : ℕ) :
    3 * k ≤ 2 + k * k := by
  by_cases hk : k ≤ 2
  · interval_cases k <;> decide
  · have hk' : 3 ≤ k := by omega
    nlinarith

private lemma pointwise_square_two (k : ℕ) :
    5 * k + (if k = 1 then 2 else 0) ≤ 6 + k * k := by
  by_cases hk : k ≤ 4
  · interval_cases k <;> decide
  · have hk' : 5 ≤ k := by omega
    rw [if_neg (by omega : k ≠ 1)]
    nlinarith

private lemma basic_six (h6 : F.card = 6) (hl : LinearRows F Z) :
    13 * Z.card ≤ 2 * outs F Z + Z.card * Z.card := by
  have h := Finset.sum_le_sum (s := F + Z)
    (fun x _ => pointwise_square_one (bucket F Z x).card)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    smul_eq_mul, incidence_total h6] at h
  have hs := square_sum_bound h6 hl
  unfold outs
  nlinarith

private lemma basic_thirteen (h6 : F.card = 6) (hl : LinearRows F Z)
    (hp : ∀ z ∈ Z, 1 ≤ pcount F Z z) :
    27 * Z.card ≤ 6 * outs F Z + Z.card * Z.card := by
  have h := Finset.sum_le_sum (s := F + Z)
    (fun x _ => pointwise_square_two (bucket F Z x).card)
  have hind :
      (∑ x ∈ F + Z, if (bucket F Z x).card = 1 then 2 else 0) =
        2 * (level F Z 1).card := by
    rw [← Finset.sum_filter]
    simp [level, smul_eq_mul, Nat.mul_comm]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    smul_eq_mul, incidence_total h6, hind] at h
  have hs := square_sum_bound h6 hl
  have ht := lower_private_sum hp (Finset.Subset.refl Z)
  rw [private_total] at ht
  unfold outs
  nlinarith

private lemma multiplicity_two_bound (h6 : F.card = 6)
    (hp : ∀ z ∈ Z, 1 ≤ pcount F Z z)
    (hm : ∀ x ∈ F + Z, (bucket F Z x).card ≤ 2) :
    7 * Z.card ≤ 2 * outs F Z := by
  have h :
      (∑ x ∈ F + Z, ((bucket F Z x).card +
        (if (bucket F Z x).card = 1 then 1 else 0))) ≤
        ∑ _x ∈ F + Z, (2 : ℕ) := by
    apply Finset.sum_le_sum
    intro x hx
    have hx1 := bucket_pos hx
    have hx2 := hm x hx
    split_ifs <;> omega
  rw [Finset.sum_add_distrib, incidence_total h6, sum_indicator] at h
  have ht := lower_private_sum hp (Finset.Subset.refl Z)
  rw [private_total] at ht
  simp only [Finset.sum_const, smul_eq_mul] at h
  change 6 * Z.card + (level F Z 1).card ≤ outs F Z * 2 at h
  omega

private lemma multiplicity_three_bound (h6 : F.card = 6)
    (hp : ∀ z ∈ Z, 1 ≤ pcount F Z z)
    (hm : ∀ x ∈ F + Z, (bucket F Z x).card ≤ 3) :
    7 * Z.card ≤ 2 * outs F Z + (level F Z 3).card := by
  have h :
      (∑ x ∈ F + Z, ((bucket F Z x).card +
        (if (bucket F Z x).card = 1 then 1 else 0))) ≤
      ∑ x ∈ F + Z, (2 + (if (bucket F Z x).card = 3 then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro x hx
    have hx1 := bucket_pos hx
    have hx2 := hm x hx
    split_ifs <;> omega
  simp only [Finset.sum_add_distrib, incidence_total h6, sum_indicator,
    Finset.sum_const, smul_eq_mul] at h
  have ht := lower_private_sum hp (Finset.Subset.refl Z)
  rw [private_total] at ht
  change 6 * Z.card + (level F Z 1).card ≤
    outs F Z * 2 + (level F Z 3).card at h
  omega

private lemma smallest_failure
    (hbad : Bad K F Z) :
    ∃ W : Finset (V d), W ⊆ Z ∧ Bad K F W ∧ GoodProper K F W := by
  let P : ℕ → Prop := fun n =>
    ∃ W : Finset (V d), W ⊆ Z ∧ Bad K F W ∧ W.card = n
  have hex : ∃ n, P n := ⟨Z.card, Z, Finset.Subset.refl _, hbad, rfl⟩
  obtain ⟨W, hw, hb, hc⟩ := Nat.find_spec hex
  refine ⟨W, hw, hb, ?_⟩
  intro A ha hlt hne
  by_contra hfail
  have hpa : P A.card :=
    ⟨A, Finset.Subset.trans ha hw, ⟨hne, le_of_not_gt hfail⟩, rfl⟩
  have hmin := Nat.find_min' hex hpa
  omega

private lemma critical_of_minimal
    (hb : Bad K F Z) (hg : GoodProper K F Z) (h6 : F.card = 6) :
    IsCriticalSet K Z := by
  intro z hz
  have hpos : 0 < lights K Z := by
    have hrow := Finset.card_le_card (row_sub (F := F) hz)
    rw [row_card, h6] at hrow
    have hf := hb.2
    unfold outs at hf
    omega
  have he : ((Z : Set (V d)) \ {z}) = ((Z.erase z : Finset (V d)) : Set (V d)) := by
    ext y
    simp [and_comm]
  rw [he]
  change lights K (Z.erase z) < lights K Z
  by_cases hne : (Z.erase z).Nonempty
  · have ha := hg (Z.erase z) (Finset.erase_subset z Z)
      (Finset.card_erase_lt_of_mem hz) hne
    have hm := outs_mono F (Finset.erase_subset z Z)
    have hf := hb.2
    omega
  · have heq : Z.erase z = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [heq, lights_empty]
    exact hpos

private def stepInto (S : Set (V d)) (z v : V d) : Prop :=
  ∃ t : ℝ, 0 < t ∧ z + t • v ∈ S

private lemma frontier_in_body (hK : IsConvexBody K)
    {z : V d} (hz : z ∈ frontier K) : z ∈ K := by
  have h := hz.1
  rwa [hK.2.1.isClosed.closure_eq] at h

private lemma interior_combination (hK : IsConvexBody K)
    {x y : V d} (hx : x ∈ interior K) (hy : y ∈ K)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    a • x + b • y ∈ interior K := by
  let w := a • x + b • y
  let U : Set (V d) := {v | x + a⁻¹ • (v - w) ∈ interior K}
  have hopen : IsOpen U := by
    have hi : Continuous (fun v : V d => v) := continuous_id
    have hw : Continuous (fun _ : V d => w) := continuous_const
    have ha' : Continuous (fun _ : V d => a⁻¹) := continuous_const
    have hx' : Continuous (fun _ : V d => x) := continuous_const
    have hcont : Continuous (fun v : V d => x + a⁻¹ • (v - w)) :=
      hx'.add (ha'.smul (hi.sub hw))
    exact isOpen_interior.preimage hcont
  have hsub : U ⊆ K := by
    intro v hv
    have hx' : x + a⁻¹ • (v - w) ∈ K := interior_subset hv
    have hm := hK.1 hx' hy ha.le hb.le hab
    have he : a • (x + a⁻¹ • (v - w)) + b • y = v := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
      unfold w
      abel
    rwa [he] at hm
  have hw : w ∈ U := by
    change x + a⁻¹ • (w - w) ∈ interior K
    simpa using hx
  exact interior_maximal hsub hopen hw

private lemma step_add_general {S : Set (V d)} {z u v : V d}
    (hcomb : ∀ x ∈ S, ∀ y ∈ K, ∀ a b : ℝ,
      0 < a → 0 < b → a + b = 1 → a • x + b • y ∈ S)
    (hu : stepInto S z u) (hv : stepInto K z v) :
    stepInto S z (u + v) := by
  obtain ⟨a, ha, hza⟩ := hu
  obtain ⟨b, hb, hzb⟩ := hv
  let c := b / (a + b)
  let e := a / (a + b)
  have hab := add_pos ha hb
  have hc : 0 < c := div_pos hb hab
  have he : 0 < e := div_pos ha hab
  have hce : c + e = 1 := by
    unfold c e
    rw [← add_div, add_comm b a, div_self hab.ne']
  have hmul : c * a = e * b := by
    unfold c e
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm b a]
  have hm := hcomb _ hza _ hzb c e hc he hce
  refine ⟨c * a, mul_pos hc ha, ?_⟩
  have heq :
      c • (z + a • u) + e • (z + b • v) =
        z + (c * a) • (u + v) := by
    rw [smul_add, smul_add, smul_smul, smul_smul, add_add_add_comm,
      ← add_smul, hce, one_smul, ← hmul, smul_add]
  rwa [heq] at hm

private lemma step_add (hK : IsConvexBody K) {z u v : V d}
    (hu : stepInto K z u) (hv : stepInto K z v) :
    stepInto K z (u + v) := by
  exact step_add_general
    (fun _ hx _ hy _ _ ha hb hab => hK.1 hx hy ha.le hb.le hab) hu hv

private lemma interior_step_add (hK : IsConvexBody K) {z u v : V d}
    (hu : stepInto (interior K) z u) (hv : stepInto K z v) :
    stepInto (interior K) z (u + v) := by
  exact step_add_general
    (fun _ hx _ hy _ _ ha hb hab =>
      interior_combination hK hx hy ha hb hab) hu hv

private lemma step_zero {z : V d} (hz : z ∈ K) :
    stepInto K z 0 := by
  exact ⟨1, zero_lt_one, by simpa using hz⟩

private lemma step_difference {z y : V d} (hy : y ∈ K) :
    stepInto K z (y - z) := by
  refine ⟨1, zero_lt_one, ?_⟩
  rw [one_smul, add_comm, sub_add_cancel]
  exact hy

private lemma interior_step_light {z u : V d} (hz : z ∈ frontier K)
    (hu : stepInto (interior K) z u) : Illuminates K u z := by
  refine ⟨?_, hu⟩
  intro he
  obtain ⟨t, _, ht⟩ := hu
  rw [he, smul_zero, add_zero] at ht
  exact hz.2 ht

private lemma light_transfer (hK : IsConvexBody K)
    {z y u : V d} (hback : stepInto K z (z - y))
    (hu : Illuminates K u y) : Illuminates K u z := by
  obtain ⟨hne, t, ht, hmem⟩ := hu
  have hfront : stepInto (interior K) z (y - z + t • u) := by
    refine ⟨1, zero_lt_one, ?_⟩
    rw [one_smul, ← add_assoc, add_comm z (y - z), sub_add_cancel]
    exact hmem
  have h := interior_step_add hK hfront hback
  rw [show y - z + t • u + (z - y) = t • u by abel] at h
  obtain ⟨s, hs, hsu⟩ := h
  exact ⟨hne, s * t, mul_pos hs ht, by rwa [mul_smul]⟩

private lemma critical_erase_lt (hc : IsCriticalSet K Z)
    {z : V d} (hz : z ∈ Z) :
    lights K (Z.erase z) < lights K Z := by
  have he : ((Z : Set (V d)) \ {z}) =
      ((Z.erase z : Finset (V d)) : Set (V d)) := by
    ext y
    simp [and_comm]
  have h := hc z hz
  rw [he] at h
  exact h

private lemma critical_no_reverse (hK : IsConvexBody K)
    (hZ : (Z : Set (V d)) ⊆ frontier K) (hc : IsCriticalSet K Z)
    {z y : V d} (hz : z ∈ Z) (hy : y ∈ Z) (hne : y ≠ z) :
    ¬ stepInto K z (z - y) := by
  intro hback
  obtain ⟨D, hd, hcov⟩ := lights_attained hK
    (frontier_sub hZ (Finset.erase_subset z Z))
  have hcov' : IlluminatesSet K D (Z : Set (V d)) := by
    intro v hv
    by_cases he : v = z
    · subst v
      obtain ⟨u, hu, hyu⟩ := hcov y (Finset.mem_erase.mpr ⟨hne, hy⟩)
      exact ⟨u, hu, light_transfer hK hback hyu⟩
    · exact hcov v (Finset.mem_erase.mpr ⟨he, hv⟩)
  exact (not_le_of_gt (critical_erase_lt hc hz))
    (le_trans (lights_le_of_cover hcov') hd)

private lemma step_trans (hK : IsConvexBody K) {z a b c : V d}
    (hab : stepInto K z (a - b)) (hbc : stepInto K z (b - c)) :
    stepInto K z (a - c) := by
  have h := step_add hK hab hbc
  rwa [show a - b + (b - c) = a - c by abel] at h

private lemma row_sink (hK : IsConvexBody K)
    (hZ : (Z : Set (V d)) ⊆ frontier K) (hc : IsCriticalSet K Z)
    {z : V d} (hz : z ∈ Z) {S : Finset (V d)}
    {g : V d} (hg : g ∈ S) :
    ∃ f ∈ S, stepInto K z (g - f) ∧
      ∀ k ∈ S, ∀ y ∈ Z, f + z = k + y → y = z := by
  let R := fun a : V d => S.filter fun b => stepInto K z (a - b)
  have hrefl : ∀ a ∈ S, a ∈ R a := by
    intro a ha
    refine Finset.mem_filter.mpr ⟨ha, ?_⟩
    rw [sub_self]
    exact step_zero (frontier_in_body hK (hZ hz))
  obtain ⟨f, hf, hmin⟩ := Finset.exists_min_image (R g)
    (fun a => (R a).card) ⟨g, hrefl g hg⟩
  obtain ⟨hfS, hgf⟩ := Finset.mem_filter.mp hf
  refine ⟨f, hfS, hgf, ?_⟩
  intro k hk y hy he
  by_contra hne
  have hfk : stepInto K z (f - k) := by
    have heq : f - k = y - z := by
      apply sub_eq_sub_iff_add_eq_add.mpr
      simpa only [add_comm y k] using he
    rw [heq]
    exact step_difference (frontier_in_body hK (hZ hy))
  have hkR : k ∈ R g :=
    Finset.mem_filter.mpr ⟨hk, step_trans hK hgf hfk⟩
  have hss : R k ⊂ R f := by
    constructor
    · intro a ha
      obtain ⟨haS, hka⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨haS, step_trans hK hfk hka⟩
    · intro hsub
      have hkf := (Finset.mem_filter.mp (hsub (hrefl f hfS))).2
      have heq : k - f = z - y := by
        apply sub_eq_sub_iff_add_eq_add.mpr
        simpa only [add_comm z f] using he.symm
      rw [heq] at hkf
      exact critical_no_reverse hK hZ hc hz hy hne hkf
  exact (not_le_of_gt (Finset.card_lt_card hss)) (hmin k hkR)

private lemma sink_private {z f : V d} (hz : z ∈ Z) (hf : f ∈ F)
    (hs : ∀ k ∈ F, ∀ y ∈ Z, f + z = k + y → y = z) :
    f + z ∈ priv F Z z := by
  have hrow : f + z ∈ row F z := mem_row.mpr ⟨f, hf, rfl⟩
  refine Finset.mem_filter.mpr ⟨hrow, ?_⟩
  have hsub : bucket F Z (f + z) ⊆ {z} := by
    intro y hy
    obtain ⟨hyZ, hyx⟩ := mem_bucket.mp hy
    obtain ⟨k, hk, he⟩ := mem_row.mp hyx
    exact Finset.mem_singleton.mpr (hs k hk y hyZ he.symm)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_singleton] at hle
  have hpos := bucket_pos (row_sub hz hrow)
  omega

private lemma exposed_row_bounds
    (hK : IsConvexBody K)
    (hZ : (Z : Set (V d)) ⊆ frontier K)
    (hc : IsCriticalSet K Z) (h6 : F.card = 6) :
    (∀ z ∈ Z, 1 ≤ pcount F Z z) ∧
    (∀ z ∈ Z, 2 ≤ (lowRow F Z z).card) := by
  have hall : ∀ z ∈ Z, 1 ≤ pcount F Z z ∧
      2 ≤ (lowRow F Z z).card := by
    intro z hz
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < F.card by omega)
    obtain ⟨f, hf, _, hsf⟩ := row_sink hK hZ hc hz ha
    have hpriv := sink_private hz hf hsf
    have hp : 1 ≤ pcount F Z z := Finset.card_pos.mpr ⟨_, hpriv⟩
    refine ⟨hp, ?_⟩
    have hfc := Finset.card_erase_of_mem hf
    obtain ⟨b, hb⟩ := Finset.card_pos.mp
      (show 0 < (F.erase f).card by omega)
    obtain ⟨g, hg, _, hsg⟩ := row_sink hK hZ hc hz hb
    obtain ⟨hgf, hgF⟩ := Finset.mem_erase.mp hg
    have hsub : bucket F Z (g + z) ⊆ {z, g + z - f} := by
      intro y hy
      obtain ⟨hyZ, hyx⟩ := mem_bucket.mp hy
      obtain ⟨k, hk, he⟩ := mem_row.mp hyx
      by_cases hkf : k = f
      · subst k
        apply Finset.mem_insert.mpr
        right
        apply Finset.mem_singleton.mpr
        rw [← he, add_comm f y, add_sub_cancel_right]
      · exact Finset.mem_insert.mpr
          (Or.inl (hsg k (Finset.mem_erase.mpr ⟨hkf, hk⟩) y hyZ he.symm))
    have hle := Finset.card_le_card hsub
    have hpair := Finset.card_insert_le z ({g + z - f} : Finset (V d))
    rw [Finset.card_singleton] at hpair
    have hlowg : g + z ∈ lowRow F Z z :=
      Finset.mem_filter.mpr ⟨mem_row.mpr ⟨g, hgF, rfl⟩, by omega⟩
    obtain ⟨hrowf, hf1⟩ := Finset.mem_filter.mp hpriv
    have hlowf : f + z ∈ lowRow F Z z :=
      Finset.mem_filter.mpr ⟨hrowf, by omega⟩
    by_contra h
    have he := Finset.card_le_one.mp
      (show (lowRow F Z z).card ≤ 1 by omega)
      (g + z) hlowg (f + z) hlowf
    exact hgf (add_right_cancel he)
  exact ⟨fun z hz => (hall z hz).1, fun z hz => (hall z hz).2⟩

private def SplitRows (F W : Finset (V d)) : Prop :=
  ∃ A B : Finset (V d), A.Nonempty ∧ B.Nonempty ∧
    A ∪ B = W ∧ Disjoint A B ∧ Disjoint (F + A) (F + B)

private lemma propagate_rows (hn : ¬ SplitRows F Z)
    {P : V d → Prop} (hstart : ∃ z ∈ Z, P z)
    (hstep : ∀ a ∈ Z, ∀ b ∈ Z, ∀ x ∈ row F a,
      x ∈ row F b → P a → P b) :
    ∀ z ∈ Z, P z := by
  let A := Z.filter P
  let B := Z \ A
  have ha : A.Nonempty := by
    obtain ⟨z, hz, hp⟩ := hstart
    exact ⟨z, Finset.mem_filter.mpr ⟨hz, hp⟩⟩
  have has : A ⊆ Z := Finset.filter_subset _ _
  have he : A ∪ B = Z := by
    ext z
    simp only [B, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (h | h)
      · exact has h
      · exact h.1
    · intro hz
      by_cases h : z ∈ A
      · exact Or.inl h
      · exact Or.inr ⟨hz, h⟩
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro z ha' hb'
    exact (Finset.mem_sdiff.mp hb').2 ha'
  have ho : Disjoint (F + A) (F + B) := by
    apply Finset.disjoint_left.mpr
    intro x hxa hxb
    obtain ⟨a, ha', hax⟩ := mem_out_iff.mp hxa
    obtain ⟨b, hb', hbx⟩ := mem_out_iff.mp hxb
    obtain ⟨haZ, hpa⟩ := Finset.mem_filter.mp ha'
    obtain ⟨hbZ, hbA⟩ := Finset.mem_sdiff.mp hb'
    exact hbA (Finset.mem_filter.mpr
      ⟨hbZ, hstep a haZ b hbZ x hax hbx hpa⟩)
  intro z hz
  by_contra hp
  have hb : B.Nonempty :=
    ⟨z, Finset.mem_sdiff.mpr ⟨hz, fun h => hp (Finset.mem_filter.mp h).2⟩⟩
  exact hn ⟨A, B, ha, hb, he, hd, ho⟩

private lemma finite_direction_codes (K : Set (V d)) (Z : Finset (V d)) :
    ∃ N : ℕ, ∃ u : Fin N → V d, ∀ v : V d, ∃ i : Fin N,
      ∀ z ∈ Z, Illuminates K v z → Illuminates K (u i) z := by
  classical
  have hex : ∀ A : Finset (V d), ∃ w : V d,
      (∃ v : V d, ∀ z ∈ A, Illuminates K v z) →
        ∀ z ∈ A, Illuminates K w z := by
    intro A
    by_cases h : ∃ v : V d, ∀ z ∈ A, Illuminates K v z
    · obtain ⟨v, hv⟩ := h
      exact ⟨v, fun _ => hv⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose r hr using hex
  let e := Fintype.equivFin ↥(Z.powerset)
  refine ⟨Fintype.card ↥(Z.powerset), fun i => r (e.symm i).val, ?_⟩
  intro v
  let A := Z.filter fun z => Illuminates K v z
  let a : ↥(Z.powerset) :=
    ⟨A, Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
  have hA : ∀ z ∈ A, Illuminates K v z := by
    intro z hz
    exact (Finset.mem_filter.mp hz).2
  refine ⟨e a, ?_⟩
  intro z hz hv
  have hza : z ∈ A := Finset.mem_filter.mpr ⟨hz, hv⟩
  have hh := hr A ⟨v, hA⟩ z hza
  change Illuminates K (r (e.symm (e a)).val) z
  rw [e.symm_apply_apply]
  exact hh

private def directionEdge (K : Set (V d)) {N : ℕ}
    (u : Fin N → V d) (z : V d) : Finset (Fin N) :=
  Finset.univ.filter fun i => Illuminates K (u i) z

private lemma mem_directionEdge {N : ℕ} {u : Fin N → V d}
    {i : Fin N} {z : V d} :
    i ∈ directionEdge K u z ↔ Illuminates K (u i) z := by
  simp only [directionEdge, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma coded_cover (hK : IsConvexBody K)
    (hZ : (Z : Set (V d)) ⊆ frontier K)
    {N : ℕ} {u : Fin N → V d}
    (hu : ∀ v : V d, ∃ i : Fin N,
      ∀ z ∈ Z, Illuminates K v z → Illuminates K (u i) z)
    {A : Finset (V d)} (ha : A ⊆ Z) :
    ∃ T : Finset (Fin N), T.card ≤ lights K A ∧
      ∀ z ∈ A, (T ∩ directionEdge K u z).Nonempty := by
  obtain ⟨D, hd, hcov⟩ := lights_attained hK (frontier_sub hZ ha)
  choose f hf using hu
  refine ⟨D.image f, le_trans Finset.card_image_le hd, ?_⟩
  intro z hz
  obtain ⟨v, hv, hi⟩ := hcov z hz
  exact ⟨f v, Finset.mem_inter.mpr
    ⟨Finset.mem_image.mpr ⟨v, hv, rfl⟩,
      mem_directionEdge.mpr (hf v z (ha hz) hi)⟩⟩

private lemma lights_le_coded {N : ℕ} {u : Fin N → V d}
    {T : Finset (Fin N)} {A : Finset (V d)}
    (ht : ∀ z ∈ A, (T ∩ directionEdge K u z).Nonempty) :
    lights K A ≤ T.card := by
  have hcov : IlluminatesSet K (T.image u) (A : Set (V d)) := by
    intro z hz
    obtain ⟨i, hi⟩ := ht z hz
    obtain ⟨hit, hie⟩ := Finset.mem_inter.mp hi
    exact ⟨u i, Finset.mem_image.mpr ⟨i, hit, rfl⟩, mem_directionEdge.mp hie⟩
  exact le_trans (lights_le_of_cover hcov) Finset.card_image_le

private lemma coded_tau (hK : IsConvexBody K)
    (hZ : (Z : Set (V d)) ⊆ frontier K)
    {N : ℕ} {u : Fin N → V d}
    (hu : ∀ v : V d, ∃ i : Fin N,
      ∀ z ∈ Z, Illuminates K v z → Illuminates K (u i) z)
    {A : Finset (V d)} (ha : A ⊆ Z) :
    hypergraphTau (A.image (directionEdge K u)) = lights K A := by
  let E := A.image (directionEdge K u)
  let S : Set ℕ := {k | ∃ T : Finset (Fin N), T.card ≤ k ∧
    ∀ e ∈ E, (T ∩ e).Nonempty}
  have hm : lights K A ∈ S := by
    obtain ⟨T, ht, hhit⟩ := coded_cover hK hZ hu ha
    refine ⟨T, ht, ?_⟩
    intro e he
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp he
    exact hhit z hz
  change sInf S = lights K A
  apply le_antisymm (Nat.sInf_le hm)
  have hmin : sInf S ∈ S := Nat.sInf_mem ⟨_, hm⟩
  obtain ⟨T, ht, hhit⟩ := hmin
  exact le_trans (lights_le_coded (K := K) (u := u) (A := A) (T := T)
    (fun z hz => hhit _ (Finset.mem_image.mpr ⟨z, hz, rfl⟩))) ht

private lemma coded_antichain (hK : IsConvexBody K)
    (hZ : (Z : Set (V d)) ⊆ frontier K) (hc : IsCriticalSet K Z)
    {N : ℕ} {u : Fin N → V d}
    (hu : ∀ v : V d, ∃ i : Fin N,
      ∀ z ∈ Z, Illuminates K v z → Illuminates K (u i) z)
    {y z : V d} (hy : y ∈ Z) (hz : z ∈ Z)
    (hsub : directionEdge K u y ⊆ directionEdge K u z) :
    y = z := by
  by_contra hne
  obtain ⟨T, ht, hhit⟩ := coded_cover hK hZ hu (Finset.erase_subset z Z)
  have hall : ∀ a ∈ Z, (T ∩ directionEdge K u a).Nonempty := by
    intro a ha
    by_cases he : a = z
    · subst a
      obtain ⟨i, hi⟩ := hhit y (Finset.mem_erase.mpr ⟨hne, hy⟩)
      obtain ⟨hit, hie⟩ := Finset.mem_inter.mp hi
      exact ⟨i, Finset.mem_inter.mpr ⟨hit, hsub hie⟩⟩
    · exact hhit a (Finset.mem_erase.mpr ⟨he, ha⟩)
  exact (not_le_of_gt (critical_erase_lt hc hz))
    (le_trans (lights_le_coded hall) ht)

private lemma coded_connected
    (hZ : (Z : Set (V d)) ⊆ frontier K) (hne : Z.Nonempty)
    (hr : SatisfiesReflection K F) (hn : ¬ SplitRows F Z)
    {N : ℕ} {u : Fin N → V d}
    (hu : ∀ v : V d, ∃ i : Fin N,
      ∀ z ∈ Z, Illuminates K v z → Illuminates K (u i) z) :
    (hypergraphEdgeGraph (Z.image (directionEdge K u))).Connected := by
  let E := Z.image (directionEdge K u)
  let G := hypergraphEdgeGraph E
  let node : ∀ z : V d, z ∈ Z → ↥E :=
    fun z hz => ⟨directionEdge K u z, Finset.mem_image.mpr ⟨z, hz, rfl⟩⟩
  have hnode : ∀ a : ↥E, ∃ z, ∃ hz : z ∈ Z, node z hz = a := by
    intro a
    obtain ⟨z, hz, he⟩ := Finset.mem_image.mp a.property
    exact ⟨z, hz, Subtype.ext he⟩
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨q, hq⟩ := hr
  change G.Connected
  letI : Nonempty ↥E := ⟨node z₀ hz₀⟩
  refine ⟨?_⟩
  intro a b
  let P : V d → Prop := fun z => ∀ hz : z ∈ Z, G.Reachable a (node z hz)
  have hstart : ∃ z ∈ Z, P z := by
    obtain ⟨z, hz, he⟩ := hnode a
    refine ⟨z, hz, ?_⟩
    intro hz'
    have he' : node z hz' = a := he
    rw [he']
  have hstep : ∀ y ∈ Z, ∀ z ∈ Z, ∀ x ∈ row F y,
      x ∈ row F z → P y → P z := by
    intro y hy z hz x hxy hxz hpy hz'
    by_cases he : node y hy = node z hz'
    · rw [← he]
      exact hpy hy
    · obtain ⟨i, hi⟩ := hu (q - x)
      have hiy : i ∈ directionEdge K u y := mem_directionEdge.mpr
        (hi y hy (reflected_light hZ hq (mem_bucket.mpr ⟨hy, hxy⟩)))
      have hiz : i ∈ directionEdge K u z := mem_directionEdge.mpr
        (hi z hz (reflected_light hZ hq (mem_bucket.mpr ⟨hz, hxz⟩)))
      have hadj : G.Adj (node y hy) (node z hz') :=
        ⟨he, i, Finset.mem_inter.mpr ⟨hiy, hiz⟩⟩
      exact (hpy hy).trans hadj.reachable
  obtain ⟨z, hz, he⟩ := hnode b
  rw [← he]
  exact propagate_rows hn hstart hstep z hz hz

private lemma stehlik_or_split (hSt : StehlikTauCritical)
    (hK : IsConvexBody K)
    (hZ : (Z : Set (V d)) ⊆ frontier K)
    (hne : Z.Nonempty) (hc : IsCriticalSet K Z)
    (hr : SatisfiesReflection K F) :
    2 * lights K Z ≤ Z.card + 1 ∨ SplitRows F Z := by
  by_cases hn : SplitRows F Z
  · exact Or.inr hn
  left
  obtain ⟨N, u, hu⟩ := finite_direction_codes K Z
  let E := Z.image (directionEdge K u)
  have htau : hypergraphTau E = lights K Z :=
    coded_tau hK hZ hu (Finset.Subset.refl Z)
  have hneE : E.Nonempty := by
    obtain ⟨z, hz⟩ := hne
    exact ⟨_, Finset.mem_image.mpr ⟨z, hz, rfl⟩⟩
  have hedge : ∀ e ∈ E, e.Nonempty := by
    obtain ⟨T, _, hhit⟩ := coded_cover hK hZ hu (Finset.Subset.refl Z)
    intro e he
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨i, hi⟩ := hhit z hz
    exact ⟨i, (Finset.mem_inter.mp hi).2⟩
  have hanti : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ⊆ e₂ → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ hsub
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp he₂
    rw [coded_antichain hK hZ hc hu hy hz hsub]
  have hcrit : ∀ e ∈ E, hypergraphTau (E.erase e) < hypergraphTau E := by
    intro e he
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp he
    have heq : E.erase (directionEdge K u z) =
        (Z.erase z).image (directionEdge K u) := by
      ext a
      constructor
      · intro ha
        obtain ⟨hne', haE⟩ := Finset.mem_erase.mp ha
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp haE
        have hyz : y ≠ z := by
          intro h
          subst y
          exact hne' rfl
        exact Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨hyz, hy⟩, rfl⟩
      · intro ha
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨hyz, hyZ⟩ := Finset.mem_erase.mp hy
        refine Finset.mem_erase.mpr
          ⟨?_, Finset.mem_image.mpr ⟨y, hyZ, rfl⟩⟩
        intro he'
        exact hyz (coded_antichain hK hZ hc hu hyZ hz (by rw [he']))
    rw [heq, coded_tau hK hZ hu (Finset.erase_subset z Z), htau]
    exact critical_erase_lt hc hz
  have hconn := coded_connected hZ hne hr hn hu
  have hbound := hSt N E hneE hedge hanti hconn hcrit
  have hcard : E.card ≤ Z.card := Finset.card_image_le
  rw [htau] at hbound
  omega

private lemma outs_union (F A B : Finset (V d)) :
    F + (A ∪ B) = (F + A) ∪ (F + B) := by
  ext x
  simp only [mem_out_iff, Finset.mem_union]
  constructor
  · rintro ⟨z, hz, hx⟩
    rcases hz with hz | hz
    · exact Or.inl ⟨z, hz, hx⟩
    · exact Or.inr ⟨z, hz, hx⟩
  · rintro (⟨z, hz, hx⟩ | ⟨z, hz, hx⟩)
    · exact ⟨z, Or.inl hz, hx⟩
    · exact ⟨z, Or.inr hz, hx⟩

private lemma minimal_no_split
    (hK : IsConvexBody K) (hZ : (Z : Set (V d)) ⊆ frontier K)
    (hb : Bad K F Z) (hg : GoodProper K F Z) :
    ¬ SplitRows F Z := by
  rintro ⟨A, B, ha, hb', he, hd, ho⟩
  subst Z
  have hac := Finset.card_pos.mpr ha
  have hbc := Finset.card_pos.mpr hb'
  have hc := Finset.card_union_of_disjoint hd
  have has : A ⊆ A ∪ B := Finset.subset_union_left
  have hbs : B ⊆ A ∪ B := Finset.subset_union_right
  have hga := hg A has (by omega) ha
  have hgb := hg B hbs (by omega) hb'
  have hm := lights_union_le hK (frontier_sub hZ has) (frontier_sub hZ hbs)
  have hf := hb.2
  unfold outs at hf hga hgb
  rw [outs_union, Finset.card_union_of_disjoint ho] at hf
  omega

private lemma step_sum (hK : IsConvexBody K) {z : V d} (hz : z ∈ K)
    (A : Finset (V d)) (v : V d → V d)
    (hv : ∀ a ∈ A, stepInto K z (v a)) :
    stepInto K z (∑ a ∈ A, v a) := by
  induction A using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact step_zero hz
  | @insert a A ha ih =>
    rw [Finset.sum_insert ha]
    exact step_add hK (hv a (Finset.mem_insert_self _ _))
      (ih (fun b hb => hv b (Finset.mem_insert_of_mem hb)))

private lemma step_nsmul (hK : IsConvexBody K) {z v : V d}
    (hz : z ∈ K) (hv : stepInto K z v) (n : ℕ) :
    stepInto K z (n • v) := by
  induction n with
  | zero =>
    rw [zero_smul]
    exact step_zero hz
  | succ n ih =>
    rw [succ_nsmul]
    exact step_add hK ih hv

private lemma unique_private_steps (hK : IsConvexBody K)
    (hZ : (Z : Set (V d)) ⊆ frontier K) (hc : IsCriticalSet K Z)
    (h6 : F.card = 6) {z : V d} (hz : z ∈ Z)
    (hp : pcount F Z z ≤ 1) :
    ∃ f ∈ F, ∀ g ∈ F, stepInto K z (g - f) := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < F.card by omega)
  obtain ⟨f, hf, _, hsf⟩ := row_sink hK hZ hc hz ha
  have hpf := sink_private hz hf hsf
  refine ⟨f, hf, ?_⟩
  intro g hg
  obtain ⟨k, hk, hgk, hsk⟩ := row_sink hK hZ hc hz hg
  have hpk := sink_private hz hk hsk
  have he : k + z = f + z :=
    Finset.card_le_one.mp hp (k + z) hpk (f + z) hpf
  have hkf : k = f := add_right_cancel he
  rwa [← hkf]

private lemma shift_along_rows (hK : IsConvexBody K)
    (hn : ¬ SplitRows F Z) {z f : V d} (hz : z ∈ Z) (hzk : z ∈ K)
    (hsteps : ∀ g ∈ F, stepInto K z (g - f)) :
    ∀ b ∈ Z, ∃ n : ℕ,
      stepInto K z (z - b + n • (∑ g ∈ F, (g - f))) := by
  let S := ∑ g ∈ F, (g - f)
  let P : V d → Prop := fun b => ∃ n : ℕ, stepInto K z (z - b + n • S)
  have hstart : ∃ b ∈ Z, P b := by
    refine ⟨z, hz, 0, ?_⟩
    rw [sub_self, zero_smul, add_zero]
    exact step_zero hzk
  have hstep : ∀ a ∈ Z, ∀ b ∈ Z, ∀ x ∈ row F a,
      x ∈ row F b → P a → P b := by
    intro a ha b hb x hxa hxb hpa
    obtain ⟨n, hn'⟩ := hpa
    obtain ⟨k, hk, hkx⟩ := mem_row.mp hxa
    obtain ⟨g, hg, hgx⟩ := mem_row.mp hxb
    have hab : a - b = g - k := by
      apply sub_eq_sub_iff_add_eq_add.mpr
      rw [add_comm a k, hkx, hgx]
    have hrest := step_sum hK hzk (F.erase k) (fun t => t - f)
      (fun t ht => hsteps t (Finset.mem_erase.mp ht).2)
    have hs : S = (∑ t ∈ F.erase k, (t - f)) + (k - f) :=
      (Finset.sum_erase_add F (fun t => t - f) hk).symm
    have hmove : stepInto K z (a - b + S) := by
      have hm := step_add hK (hsteps g hg) hrest
      rw [hab, hs]
      rw [show g - k + ((∑ t ∈ F.erase k, (t - f)) + (k - f)) =
        g - f + (∑ t ∈ F.erase k, (t - f)) by abel]
      exact hm
    refine ⟨n + 1, ?_⟩
    have h := step_add hK hn' hmove
    rw [succ_nsmul]
    rw [show z - b + (n • S + S) =
      (z - a + n • S) + (a - b + S) by abel]
    exact h
  exact propagate_rows hn hstart hstep

private lemma common_direction (hK : IsConvexBody K)
    (hZ : (Z : Set (V d)) ⊆ frontier K)
    (hn : ¬ SplitRows F Z) {b : V d} (hb : b ∈ Z) (f : V d) :
    ∃ u : V d, ∀ z ∈ Z,
      (∀ g ∈ F, stepInto K z (g - f)) → Illuminates K u z := by
  classical
  obtain ⟨q, hq⟩ := hK.2.2
  let S := ∑ g ∈ F, (g - f)
  have hex : ∀ z ∈ Z, ∃ n : ℕ,
      (∀ g ∈ F, stepInto K z (g - f)) →
        stepInto K z (z - b + n • S) := by
    intro z hz
    by_cases hs : ∀ g ∈ F, stepInto K z (g - f)
    · obtain ⟨n, hn'⟩ := shift_along_rows hK hn hz
        (frontier_in_body hK (hZ hz)) hs b hb
      exact ⟨n, fun _ => hn'⟩
    · exact ⟨0, fun h => (hs h).elim⟩
  choose! n hn' using hex
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image Z n ⟨b, hb⟩
  refine ⟨q - b + n a • S, ?_⟩
  intro z hz hs
  have hzk := frontier_in_body hK (hZ hz)
  have hS : stepInto K z S := step_sum hK hzk F (fun g => g - f) hs
  have hle := hmax z hz
  have hpad := step_nsmul hK hzk hS (n a - n z)
  have hshift := step_add hK (hn' z hz hs) hpad
  rw [add_assoc, ← add_smul, Nat.add_sub_of_le hle] at hshift
  have hqz : stepInto (interior K) z (q - z) := step_difference hq
  have hdir := interior_step_add hK hqz hshift
  rw [show q - z + (z - b + n a • S) = q - b + n a • S by abel] at hdir
  exact interior_step_light (hZ hz) hdir

private lemma single_private_grouping
    (hK : IsConvexBody K)
    (hZ : (Z : Set (V d)) ⊆ frontier K)
    (hF : (F : Set (V d)) ⊆ interior K)
    (h6 : F.card = 6) (hr : SatisfiesReflection K F)
    (hc : IsCriticalSet K Z) (hn : ¬ SplitRows F Z)
    (hp : ∀ z ∈ Z, 1 ≤ pcount F Z z) :
    lights K Z ≤ (heavy F Z).card + 6 := by
  classical
  by_cases hne : Z.Nonempty
  · obtain ⟨b, hb⟩ := hne
    obtain ⟨q, hq⟩ := hK.2.2
    have hex : ∀ f : V d, ∃ u : V d, ∀ z ∈ Z,
        (∀ g ∈ F, stepInto K z (g - f)) → Illuminates K u z :=
      fun f => common_direction hK hZ hn hb f
    choose u hu using hex
    let A := (heavy F Z).image (fun z => q - z)
    let B := F.image u
    have hcov : IlluminatesSet K (A ∪ B) (Z : Set (V d)) := by
      intro z hz
      by_cases hw : 2 ≤ pcount F Z z
      · have hzh : z ∈ heavy F Z := Finset.mem_filter.mpr ⟨hz, hw⟩
        exact ⟨q - z, Finset.mem_union.mpr
          (Or.inl (Finset.mem_image.mpr ⟨z, hzh, rfl⟩)),
          interior_step_light (hZ hz) (step_difference hq)⟩
      · obtain ⟨f, hf, hs⟩ := unique_private_steps hK hZ hc h6 hz (by omega)
        exact ⟨u f, Finset.mem_union.mpr
          (Or.inr (Finset.mem_image.mpr ⟨f, hf, rfl⟩)), hu f z hz hs⟩
    have hA : A.card ≤ (heavy F Z).card := Finset.card_image_le
    have hB : B.card ≤ F.card := Finset.card_image_le
    have hU := Finset.card_union_le A B
    have hm := lights_le_of_cover hcov
    omega
  · have he := Finset.not_nonempty_iff_eq_empty.mp hne
    subst Z
    rw [lights_empty]
    omega

private structure Reduction (K : Set (V d)) (F Z : Finset (V d)) : Prop where
  bound : 2 * lights K Z ≤ Z.card + 1 ∨
    (∃ A : Finset (V d), A ⊆ Z ∧ A.card < Z.card ∧
      lights K Z ≤ lights K A ∧ outs F A + 1 ≤ outs F Z) ∨
    (∃ A B : Finset (V d), A ⊆ Z ∧ B ⊆ Z ∧
      A.Nonempty ∧ B.Nonempty ∧ A.card < Z.card ∧ B.card < Z.card ∧
      Z.card = A.card + B.card ∧ outs F Z = outs F A + outs F B ∧
      lights K Z ≤ lights K A + lights K B ∧
      Disjoint (F + A) (F + B) ∧ A ∪ B = Z)

private lemma make_reduction
    (hSt : StehlikTauCritical) (hK : IsConvexBody K)
    (hZ : (Z : Set (V d)) ⊆ frontier K)
    (hr : SatisfiesReflection K F)
    (hp : ∀ z ∈ Z, 1 ≤ pcount F Z z)
    (hne : Z.Nonempty) :
    Reduction K F Z := by
  constructor
  by_cases hc : IsCriticalSet K Z
  · rcases stehlik_or_split hSt hK hZ hne hc hr with h | h
    · exact Or.inl h
    · obtain ⟨A, B, ha, hb, he, hd, ho⟩ := h
      subst Z
      have has : A ⊆ A ∪ B := Finset.subset_union_left
      have hbs : B ⊆ A ∪ B := Finset.subset_union_right
      have hca := Finset.card_pos.mpr ha
      have hcb := Finset.card_pos.mpr hb
      have hc' := Finset.card_union_of_disjoint hd
      refine Or.inr (Or.inr ⟨A, B, has, hbs, ha, hb, by omega, by omega,
        hc', ?_, lights_union_le hK (frontier_sub hZ has) (frontier_sub hZ hbs),
        ho, rfl⟩)
      unfold outs
      rw [outs_union, Finset.card_union_of_disjoint ho]
  · unfold IsCriticalSet at hc
    push_neg at hc
    obtain ⟨z, hz, hm⟩ := hc
    have he : ((Z : Set (V d)) \ {z}) =
        ((Z.erase z : Finset (V d)) : Set (V d)) := by
      ext y
      simp [and_comm]
    rw [he] at hm
    have hl := loss_erase (F := F) hz
    have hpz := hp z hz
    exact Or.inr (Or.inl ⟨Z.erase z, Finset.erase_subset z Z,
      Finset.card_erase_lt_of_mem hz, hm, by omega⟩)

private lemma tiny_arithmetic (n h s : ℕ) (hn : n ≤ 6)
    (hh : 2 * h ≤ n + 1) (hs : 13 * n ≤ 2 * s + n * n) :
    n + 5 * h ≤ s := by
  interval_cases n <;> norm_num at hs hh ⊢ <;> omega

private lemma tiny_bound
    (hSt : StehlikTauCritical) (hK : IsConvexBody K)
    (hZ : (Z : Set (V d)) ⊆ frontier K)
    (h6 : F.card = 6) (hr : SatisfiesReflection K F)
    (hl : LinearRows F Z) (hp : ∀ z ∈ Z, 1 ≤ pcount F Z z)
    (hn : Z.card ≤ 6) :
    Z.card + 5 * lights K Z ≤ outs F Z := by
  induction Z using Finset.strongInductionOn with
  | _ Z ih =>
    by_cases hne : Z.Nonempty
    · have red := make_reduction hSt hK hZ hr hp hne
      rcases red.bound with h | h | h
      · exact tiny_arithmetic _ _ _ hn h (basic_six h6 hl)
      · obtain ⟨A, ha, hlt, hm, hs⟩ := h
        have hss : A ⊂ Z := ⟨ha, fun h => by
          have := Finset.card_le_card h
          omega⟩
        have hi := ih A hss (frontier_sub hZ ha) (linear_sub hl ha)
          (priv_pos_sub hp ha) (by omega)
        have hpr := lower_private_sum hp
          (Finset.sdiff_subset (s := Z) (t := A))
        have hlos := loss_bound (F := F) (Z := Z) (T := Z \ A)
          (X := ∅) Finset.sdiff_subset (by simp)
        have heq : Z \ (Z \ A) = A := by
          ext x
          simp only [Finset.mem_sdiff]
          constructor
          · intro hx
            by_contra hxA
            exact hx.2 ⟨hx.1, hxA⟩
          · intro hx
            exact ⟨ha hx, fun h => h.2 hx⟩
        rw [heq, Finset.card_empty, add_zero] at hlos
        rw [Finset.card_sdiff_of_subset ha] at hpr
        omega
      · obtain ⟨A, B, ha, hb, _, _, hla, hlb, hc, hs, hm, _, _⟩ := h
        have hssa : A ⊂ Z := ⟨ha, fun h => by
          have := Finset.card_le_card h
          omega⟩
        have hssb : B ⊂ Z := ⟨hb, fun h => by
          have := Finset.card_le_card h
          omega⟩
        have hia := ih A hssa (frontier_sub hZ ha) (linear_sub hl ha)
          (priv_pos_sub hp ha) (by omega)
        have hib := ih B hssb (frontier_sub hZ hb) (linear_sub hl hb)
          (priv_pos_sub hp hb) (by omega)
        omega
    · have he := Finset.not_nonempty_iff_eq_empty.mp hne
      subst Z
      rw [lights_empty]
      simp

private lemma good_sub
    (hg : GoodProper K F Z) (hw : W ⊆ Z) (hlt : W.card < Z.card) :
    ∀ A : Finset (V d), A ⊆ W → A.Nonempty →
      17 * lights K A < 3 * outs F A := by
  intro A ha hne
  have hc := Finset.card_le_card ha
  exact hg A (Finset.Subset.trans ha hw) (by omega) hne

private lemma excess_bound
    (hSt : StehlikTauCritical) (hK : IsConvexBody K)
    (hZ : (Z : Set (V d)) ⊆ frontier K)
    (hr : SatisfiesReflection K F)
    (hp : ∀ z ∈ Z, 1 ≤ pcount F Z z)
    (hg : ∀ A : Finset (V d), A ⊆ Z → A.Nonempty →
      17 * lights K A < 3 * outs F A) :
    19 * lights K Z ≤ 3 * outs F Z + Z.card := by
  induction Z using Finset.strongInductionOn with
  | _ Z ih =>
    by_cases hne : Z.Nonempty
    · have red := make_reduction hSt hK hZ hr hp hne
      rcases red.bound with h | h | h
      · have hgood := hg Z (Finset.Subset.refl _) hne
        omega
      · obtain ⟨A, ha, hlt, hm, hs⟩ := h
        have hss : A ⊂ Z := ⟨ha, fun h => by
          have := Finset.card_le_card h
          omega⟩
        have hi := ih A hss (frontier_sub hZ ha) (priv_pos_sub hp ha)
          (fun B hb => hg B (Finset.Subset.trans hb ha))
        omega
      · obtain ⟨A, B, ha, hb, _, _, hla, hlb, hc, hs, hm, _, _⟩ := h
        have hssa : A ⊂ Z := ⟨ha, fun h => by
          have := Finset.card_le_card h
          omega⟩
        have hssb : B ⊂ Z := ⟨hb, fun h => by
          have := Finset.card_le_card h
          omega⟩
        have hia := ih A hssa (frontier_sub hZ ha) (priv_pos_sub hp ha)
          (fun C h => hg C (Finset.Subset.trans h ha))
        have hib := ih B hssb (frontier_sub hZ hb) (priv_pos_sub hp hb)
          (fun C h => hg C (Finset.Subset.trans h hb))
        omega
    · have he := Finset.not_nonempty_iff_eq_empty.mp hne
      subst Z
      rw [lights_empty]
      omega

private lemma small_connected_arithmetic (n h s : ℕ)
    (hn : 2 ≤ n) (hc : 2 * h ≤ n + 1)
    (hg : 17 * h < 3 * s) (hr : 3 * s ≤ 17 * h + 5)
    (hd : 3 * s + n < 19 * h + 4)
    (hs : 13 * n ≤ 2 * s + n * n)
    (ht : 27 * n ≤ 6 * s + n * n) :
    4 ≤ h ∧ (h = 4 → 17 * h + 4 ≤ 3 * s) := by
  by_cases hh : h ≤ 4
  · have hn' : n ≤ 10 := by omega
    interval_cases n <;> norm_num at hs ht <;> omega
  · omega

private lemma isolated_union_left {A B : Finset (V d)}
    (hd : Disjoint (F + A) (F + B))
    {z : V d} (hz : Isolated F A z) :
    Isolated F (A ∪ B) z := by
  refine ⟨Finset.mem_union.mpr (Or.inl hz.1), ?_⟩
  intro y hy hne
  rcases Finset.mem_union.mp hy with hy | hy
  · exact hz.2 y hy hne
  · apply Finset.disjoint_left.mpr
    intro x hx hx'
    exact Finset.disjoint_left.mp hd (row_sub hz.1 hx) (row_sub hy hx')

private lemma low_excess_structure
    (hSt : StehlikTauCritical) (hK : IsConvexBody K)
    (hZ : (Z : Set (V d)) ⊆ frontier K)
    (h6 : F.card = 6) (hr : SatisfiesReflection K F)
    (hl : LinearRows F Z) (hp : ∀ z ∈ Z, 1 ≤ pcount F Z z)
    (hg : ∀ A : Finset (V d), A ⊆ Z → A.Nonempty →
      17 * lights K A < 3 * outs F A)
    (hne : Z.Nonempty)
    (hr5 : 3 * outs F Z ≤ 17 * lights K Z + 5)
    (hgap : 3 * outs F Z + Z.card < 19 * lights K Z + 4)
    (hno : ¬ ∃ z, Isolated F Z z) :
    4 ≤ lights K Z ∧
      (lights K Z = 4 → 17 * lights K Z + 4 ≤ 3 * outs F Z) ∧
      (lights K Z ≤ 9 → 2 * lights K Z ≤ Z.card + 1) := by
  induction Z using Finset.strongInductionOn with
  | _ Z ih =>
    have hgood := hg Z (Finset.Subset.refl _) hne
    have red := make_reduction hSt hK hZ hr hp hne
    rcases red.bound with h | h | h
    · have hn : 2 ≤ Z.card := by
        by_contra hlt
        obtain ⟨z, hz⟩ := hne
        apply hno
        refine ⟨z, hz, ?_⟩
        intro y hy hne'
        exact False.elim (hne' (Finset.card_le_one.mp (by omega : Z.card ≤ 1) y hy z hz))
      have hsmall := small_connected_arithmetic _ _ _ hn h hgood hr5 hgap
        (basic_six h6 hl) (basic_thirteen h6 hl hp)
      exact ⟨hsmall.1, hsmall.2, fun _ => h⟩
    · obtain ⟨A, ha, hlt, hm, hs⟩ := h
      have hi := excess_bound hSt hK (frontier_sub hZ ha) hr (priv_pos_sub hp ha)
        (fun B hb => hg B (Finset.Subset.trans hb ha))
      omega
    · obtain ⟨A, B, ha, hb, hna, hnb, hla, hlb, hc, hs, hm, ho, he⟩ := h
      have hga := hg A ha hna
      have hgb := hg B hb hnb
      have hea := excess_bound hSt hK (frontier_sub hZ ha) hr (priv_pos_sub hp ha)
        (fun C h => hg C (Finset.Subset.trans h ha))
      have heb := excess_bound hSt hK (frontier_sub hZ hb) hr (priv_pos_sub hp hb)
        (fun C h => hg C (Finset.Subset.trans h hb))
      have hssa : A ⊂ Z := ⟨ha, fun h => by
        have := Finset.card_le_card h
        omega⟩
      have hssb : B ⊂ Z := ⟨hb, fun h => by
        have := Finset.card_le_card h
        omega⟩
      have hnoa : ¬ ∃ z, Isolated F A z := by
        rintro ⟨z, hz⟩
        apply hno
        rw [← he]
        exact ⟨z, isolated_union_left ho hz⟩
      have hnob : ¬ ∃ z, Isolated F B z := by
        rintro ⟨z, hz⟩
        apply hno
        rw [← he, Finset.union_comm]
        exact ⟨z, isolated_union_left ho.symm hz⟩
      have hia := ih A hssa (frontier_sub hZ ha) (linear_sub hl ha)
        (priv_pos_sub hp ha) (fun C h => hg C (Finset.Subset.trans h ha))
        hna (by omega) (by omega) hnoa
      have hib := ih B hssb (frontier_sub hZ hb) (linear_sub hl hb)
        (priv_pos_sub hp hb) (fun C h => hg C (Finset.Subset.trans h hb))
        hnb (by omega) (by omega) hnob
      obtain ⟨ha4, ha4', _⟩ := hia
      obtain ⟨hb4, hb4', _⟩ := hib
      have heq : lights K Z = lights K A + lights K B := by omega
      have hsmall : ∀ n s : ℕ, 4 ≤ n → 17 * n < 3 * s →
          (n = 4 → 17 * n + 4 ≤ 3 * s) → 5 * n + 4 ≤ s := by
        intro n s hn hgood' hfour
        by_cases h : n = 4
        · have := hfour h
          omega
        · by_cases h5 : n = 5
          · subst n
            omega
          · omega
      have hA := hsmall _ _ ha4 hga ha4'
      have hB := hsmall _ _ hb4 hgb hb4'
      have hbig : 10 ≤ lights K Z := by omega
      omega

private lemma nine_label_bound
    (hSt : StehlikTauCritical) (hK : IsConvexBody K)
    (hZ : (Z : Set (V d)) ⊆ frontier K)
    (h6 : F.card = 6) (hr : SatisfiesReflection K F)
    (hl : LinearRows F Z) (hp : ∀ z ∈ Z, 1 ≤ pcount F Z z)
    (hn : Z.card = 9) (hh : 5 ≤ lights K Z) :
    30 ≤ outs F Z := by
  by_cases hm : ∀ x ∈ F + Z, (bucket F Z x).card ≤ 2
  · have := multiplicity_two_bound h6 hp hm
    omega
  · push_neg at hm
    obtain ⟨x, hx, hbig⟩ := hm
    have hsub := bucket_sub F Z x
    have hcard := Finset.card_le_card hsub
    have hc := Finset.card_sdiff_of_subset hsub
    have hw : Z \ bucket F Z x ⊆ Z := Finset.sdiff_subset
    have ht := tiny_bound hSt hK (frontier_sub hZ hw) h6 hr
      (linear_sub hl hw) (priv_pos_sub hp hw) (by omega)
    have hm' := lights_delete_bucket hK hZ hr x
    have hs := loss_bucket (F := F) (Z := Z) x (by omega)
    have hsum := lower_private_sum hp hsub
    omega

private lemma weight_identity (h6 : F.card = 6)
    (hm : ∀ x ∈ F + Z, (bucket F Z x).card ≤ 4) :
    12 * Z.card + 3 * (∑ z ∈ Z, pcount F Z z) +
      (∑ z ∈ Z, (lowRow F Z z).card) =
      6 * outs F Z + 2 * (level F Z 4).card := by
  have hl :
      (∑ z ∈ Z, (lowRow F Z z).card) =
        ∑ x ∈ F + Z, (bucket F Z x).card *
          (if (bucket F Z x).card ≤ 2 then 1 else 0) := by
    rw [← column_sum F Z (fun x => if (bucket F Z x).card ≤ 2 then 1 else 0)]
    apply Finset.sum_congr rfl
    intro z hz
    rw [sum_indicator]
    rfl
  have he :
      (∑ x ∈ F + Z,
        (2 * (bucket F Z x).card +
          3 * (if (bucket F Z x).card = 1 then 1 else 0) +
          (bucket F Z x).card * (if (bucket F Z x).card ≤ 2 then 1 else 0))) =
      ∑ x ∈ F + Z, (6 + 2 * (if (bucket F Z x).card = 4 then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro x hx
    have hlo := bucket_pos hx
    have hhi := hm x hx
    generalize (bucket F Z x).card = k at *
    interval_cases k <;> decide
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, incidence_total h6,
    Finset.sum_const, smul_eq_mul, sum_indicator] at he
  rw [private_total, hl]
  rw [show 12 * Z.card = 2 * (6 * Z.card) by omega,
    Nat.mul_comm 6 (outs F Z)]
  exact he

private lemma reciprocal_bound (h6 : F.card = 6)
    (hp : ∀ z ∈ Z, 1 ≤ pcount F Z z)
    (hlow : ∀ z ∈ Z, 2 ≤ (lowRow F Z z).card)
    (hm : ∀ x ∈ F + Z, (bucket F Z x).card ≤ 4) :
    17 * Z.card + 3 * (heavy F Z).card ≤
      6 * outs F Z + 2 * (level F Z 4).card := by
  have hp' :
      (∑ z ∈ Z, (1 + (if 2 ≤ pcount F Z z then 1 else 0))) ≤
        ∑ z ∈ Z, pcount F Z z := by
    apply Finset.sum_le_sum
    intro z hz
    have := hp z hz
    split_ifs <;> omega
  have hl' : (∑ _z ∈ Z, (2 : ℕ)) ≤
      ∑ z ∈ Z, (lowRow F Z z).card :=
    Finset.sum_le_sum fun z hz => hlow z hz
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    mul_one, sum_indicator] at hp' hl'
  have he := weight_identity h6 hm
  change Z.card + (heavy F Z).card ≤ ∑ z ∈ Z, pcount F Z z at hp'
  omega

private lemma weighted_row_equality (h6 : F.card = 6)
    (hp : ∀ z ∈ Z, 1 ≤ pcount F Z z)
    (hlow : ∀ z ∈ Z, 2 ≤ (lowRow F Z z).card)
    (hm : ∀ x ∈ F + Z, (bucket F Z x).card ≤ 4)
    (he : 6 * outs F Z + 2 * (level F Z 4).card = 17 * Z.card) :
    ∀ z ∈ Z, pcount F Z z = 1 ∧ (lowRow F Z z).card = 2 := by
  have hid := weight_identity h6 hm
  have hpt : Z.card ≤ ∑ z ∈ Z, pcount F Z z :=
    lower_private_sum hp (Finset.Subset.refl _)
  have hlt : (∑ _z ∈ Z, (2 : ℕ)) ≤
      ∑ z ∈ Z, (lowRow F Z z).card :=
    Finset.sum_le_sum fun z hz => hlow z hz
  simp only [Finset.sum_const, smul_eq_mul] at hlt
  intro z hz
  have hpz : Z.card + pcount F Z z ≤ (∑ y ∈ Z, pcount F Z y) + 1 :=
    lower_private_sum_at hp (Finset.Subset.refl _) hz
  have hlz : (∑ _y ∈ Z.erase z, (2 : ℕ)) ≤
      ∑ y ∈ Z.erase z, (lowRow F Z y).card := by
    apply Finset.sum_le_sum
    intro y hy
    exact hlow y (Finset.mem_erase.mp hy).2
  simp only [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hz] at hlz
  have ha := Finset.sum_erase_add Z (fun y => (lowRow F Z y).card) hz
  have hz1 := hp z hz
  have hz2 := hlow z hz
  have hn := Finset.card_pos.mpr ⟨z, hz⟩
  omega

private lemma minimal_shared_cap
    (hK : IsConvexBody K) (hZ : (Z : Set (V d)) ⊆ frontier K)
    (hr : SatisfiesReflection K F)
    (hb : Bad K F Z) (hg : GoodProper K F Z)
    (hh : 2 ≤ lights K Z)
    {x : V d} (hx : 2 ≤ (bucket F Z x).card) :
    (∑ z ∈ bucket F Z x, pcount F Z z) ≤ 4 := by
  have hm := lights_delete_bucket hK hZ hr x
  have hl := loss_bucket (F := F) (Z := Z) x hx
  have hsub := bucket_sub F Z x
  have hc := Finset.card_sdiff_of_subset hsub
  have hle := Finset.card_le_card hsub
  have hne : (Z \ bucket F Z x).Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    rw [he, lights_empty] at hm
    omega
  have hgood := hg (Z \ bucket F Z x) Finset.sdiff_subset (by omega) hne
  have hbad := hb.2
  omega

private lemma minimal_mult_four
    (hK : IsConvexBody K) (hZ : (Z : Set (V d)) ⊆ frontier K)
    (hr : SatisfiesReflection K F)
    (hb : Bad K F Z) (hg : GoodProper K F Z)
    (hh : 2 ≤ lights K Z)
    (hp : ∀ z ∈ Z, 1 ≤ pcount F Z z) :
    ∀ x ∈ F + Z, (bucket F Z x).card ≤ 4 := by
  intro x hx
  by_cases h : 2 ≤ (bucket F Z x).card
  · have hcap := minimal_shared_cap hK hZ hr hb hg hh h
    exact le_trans (lower_private_sum hp (bucket_sub F Z x)) hcap
  · omega

private lemma minimal_private_three
    (hK : IsConvexBody K) (hZ : (Z : Set (V d)) ⊆ frontier K)
    (h6 : F.card = 6) (hr : SatisfiesReflection K F)
    (hb : Bad K F Z) (hg : GoodProper K F Z)
    (hh : 2 ≤ lights K Z)
    (hp : ∀ z ∈ Z, 1 ≤ pcount F Z z) :
    ∀ z ∈ Z, pcount F Z z ≤ 3 := by
  intro z hz
  by_cases hex : ∃ x ∈ row F z, 2 ≤ (bucket F Z x).card
  · obtain ⟨x, hx, h2⟩ := hex
    have hcap := minimal_shared_cap hK hZ hr hb hg hh h2
    have hd := lower_private_sum_at hp (bucket_sub F Z x)
      (mem_bucket.mpr ⟨hz, hx⟩)
    omega
  · have hall : priv F Z z = row F z := by
      ext x
      simp only [priv, Finset.mem_filter, and_iff_left_iff_imp]
      intro hx
      have hpos := bucket_pos (row_sub hz hx)
      have hlt : ¬ 2 ≤ (bucket F Z x).card := fun h => hex ⟨x, hx, h⟩
      omega
    have hp6 : pcount F Z z = 6 := by
      unfold pcount
      rw [hall, row_card, h6]
    have hm := lights_delete_one hK hZ z
    have hne : (Z.erase z).Nonempty := by
      by_contra h
      have he := Finset.not_nonempty_iff_eq_empty.mp h
      rw [he, lights_empty] at hm
      omega
    have hgood := hg (Z.erase z) (Finset.erase_subset z Z)
      (Finset.card_erase_lt_of_mem hz) hne
    have hl := loss_erase (F := F) hz
    have hbad := hb.2
    omega

private def incidenceWeight (F Z : Finset (V d)) (z x : V d) : ℕ :=
  if (bucket F Z x).card = 1 then 4
  else if 2 ≤ pcount F Z z ∨ (bucket F Z x).card ≤ 2 then 2
  else 1

private lemma incidence_weight_row
    (h6 : F.card = 6)
    (hp : ∀ z ∈ Z, 1 ≤ pcount F Z z)
    (hlow : ∀ z ∈ Z, 2 ≤ (lowRow F Z z).card)
    {z : V d} (hz : z ∈ Z) :
    10 + 6 * (if 2 ≤ pcount F Z z then 1 else 0) ≤
      ∑ x ∈ row F z, incidenceWeight F Z z x := by
  have hc := row_card F z
  rw [h6] at hc
  have hpz := hp z hz
  have hlz := hlow z hz
  by_cases hw : 2 ≤ pcount F Z z
  · have he :
        (∑ x ∈ row F z, incidenceWeight F Z z x) =
        ∑ x ∈ row F z, (2 + 2 * (if (bucket F Z x).card = 1 then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro x hx
      simp only [incidenceWeight, hw, true_or, if_true]
      split_ifs <;> decide
    rw [he, Finset.sum_add_distrib, ← Finset.mul_sum, sum_indicator,
      Finset.sum_const, smul_eq_mul, if_pos hw]
    unfold pcount priv at hw
    omega
  · have he :
        (∑ x ∈ row F z, incidenceWeight F Z z x) =
        ∑ x ∈ row F z, (1 + 2 * (if (bucket F Z x).card = 1 then 1 else 0) +
          (if (bucket F Z x).card ≤ 2 then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro x hx
      simp only [incidenceWeight, hw, false_or]
      split_ifs <;> omega
    rw [he, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_indicator, sum_indicator, Finset.sum_const, smul_eq_mul, if_neg hw]
    unfold pcount priv at hpz
    unfold lowRow at hlz
    omega

private lemma incidence_weight_column
    (hp : ∀ z ∈ Z, 1 ≤ pcount F Z z)
    (hcap : ∀ x : V d, 2 ≤ (bucket F Z x).card →
      (∑ z ∈ bucket F Z x, pcount F Z z) ≤ 4)
    {x : V d} (hx : x ∈ F + Z) :
    (∑ z ∈ bucket F Z x, incidenceWeight F Z z x) ≤ 4 := by
  have hpos := bucket_pos hx
  by_cases h1 : (bucket F Z x).card = 1
  · simp [incidenceWeight, h1]
  by_cases h2 : (bucket F Z x).card = 2
  · simp [incidenceWeight, h2]
  · have h3 : 3 ≤ (bucket F Z x).card := by omega
    have hle :
        (∑ z ∈ bucket F Z x, incidenceWeight F Z z x) ≤
          ∑ z ∈ bucket F Z x, pcount F Z z := by
      apply Finset.sum_le_sum
      intro z hz
      have hpz := hp z (bucket_sub F Z x hz)
      unfold incidenceWeight
      split_ifs <;> omega
    exact le_trans hle (hcap x (by omega))

private lemma incidence_bound
    (h6 : F.card = 6)
    (hp : ∀ z ∈ Z, 1 ≤ pcount F Z z)
    (hlow : ∀ z ∈ Z, 2 ≤ (lowRow F Z z).card)
    (hcap : ∀ x : V d, 2 ≤ (bucket F Z x).card →
      (∑ z ∈ bucket F Z x, pcount F Z z) ≤ 4) :
    10 * Z.card + 6 * (heavy F Z).card ≤ 4 * outs F Z := by
  have hr :
      (∑ z ∈ Z, (10 + 6 * (if 2 ≤ pcount F Z z then 1 else 0))) ≤
        ∑ z ∈ Z, ∑ x ∈ row F z, incidenceWeight F Z z x :=
    Finset.sum_le_sum fun z hz => incidence_weight_row h6 hp hlow hz
  have hc :
      (∑ x ∈ F + Z, ∑ z ∈ bucket F Z x, incidenceWeight F Z z x) ≤
        ∑ _x ∈ F + Z, (4 : ℕ) :=
    Finset.sum_le_sum fun x hx => incidence_weight_column hp hcap hx
  rw [incidence_swap] at hr
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_indicator,
    Finset.sum_const, smul_eq_mul] at hr
  rw [Finset.sum_const, smul_eq_mul] at hc
  rw [Nat.mul_comm 10 Z.card, Nat.mul_comm 4 (outs F Z)]
  exact le_trans hr hc

private lemma failure_arithmetic (n h s w : ℕ)
    (hn : 1 ≤ n) (hb : 3 * s ≤ 17 * h)
    (hc : 2 * h ≤ n + 1)
    (hi : 10 * n + 6 * w ≤ 4 * s)
    (hg : h ≤ w + 6)
    (hs : 13 * n ≤ 2 * s + n * n)
    (ht : 27 * n ≤ 6 * s + n * n) :
    5 ≤ h ∧ n ≤ 2 * h + 1 ∧
      (n = 2 * h + 1 → h ≤ 7) ∧
      (n = 2 * h → h ≤ 10) := by
  have hn' : n ≤ 2 * h + 1 := by omega
  have hh : 5 ≤ h := by
    by_contra hlt
    have hn9 : n ≤ 9 := by omega
    interval_cases n <;> norm_num at hs ht <;> omega
  omega

private lemma isolated_outside_count
    (h6 : F.card = 6) (hl : LinearRows F Z)
    {z : V d} (hz : z ∈ Z)
    {T : Finset (V d)} (ht : T ⊆ Z)
    (hcover : ∀ y ∈ Z, y ≠ z →
      (row F z ∩ row F y).Nonempty → y ∈ T)
    (hnot : z ∉ T) :
    6 ≤ pcount F Z z + T.card := by
  let U := T.biUnion fun y => row F z ∩ row F y
  have hsub : row F z ⊆ priv F Z z ∪ U := by
    intro x hx
    by_cases h1 : (bucket F Z x).card = 1
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hx, h1⟩))
    · have hex : ∃ y ∈ bucket F Z x, y ≠ z := by
        by_contra h
        push_neg at h
        have hle : bucket F Z x ⊆ {z} := by
          intro y hy
          exact Finset.mem_singleton.mpr (h y hy)
        have hc := Finset.card_le_card hle
        have hpos := bucket_pos (row_sub hz hx)
        rw [Finset.card_singleton] at hc
        omega
      obtain ⟨y, hy, hyne⟩ := hex
      obtain ⟨hyZ, hyx⟩ := mem_bucket.mp hy
      have hxy : x ∈ row F z ∩ row F y := Finset.mem_inter.mpr ⟨hx, hyx⟩
      have hyT := hcover y hyZ hyne ⟨x, hxy⟩
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨y, hyT, hxy⟩))
  have hU : U.card ≤ T.card := by
    have hle :
        (∑ y ∈ T, (row F z ∩ row F y).card) ≤ ∑ _y ∈ T, (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro y hy
      have hne : z ≠ y := fun he => hnot (he.symm ▸ hy)
      exact hl z hz y (ht hy) hne
    have hcard : U.card ≤ ∑ y ∈ T, (row F z ∩ row F y).card :=
      Finset.card_biUnion_le
    simpa using le_trans hcard hle
  have hc := Finset.card_le_card hsub
  have hu := Finset.card_union_le (priv F Z z) U
  rw [row_card, h6] at hc
  unfold pcount
  omega

private lemma isolated_cover {T : Finset (V d)} {z : V d}
    (hi : Isolated F (Z \ T) z) :
    ∀ y ∈ Z, y ≠ z → (row F z ∩ row F y).Nonempty → y ∈ T := by
  intro y hy hne hxy
  by_contra hnot
  obtain ⟨x, hx⟩ := hxy
  obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hx
  exact Finset.disjoint_left.mp
    (hi.2 y (Finset.mem_sdiff.mpr ⟨hy, hnot⟩) hne) h1 h2

private lemma isolate_injection
    (h6 : F.card = 6) (hl : LinearRows F Z)
    (hp3 : ∀ z ∈ Z, pcount F Z z ≤ 3)
    {a : ℕ} (ha : a ≤ 4)
    (hi : ∀ x ∈ level F Z a, ∃ z, Isolated F (Z \ bucket F Z x) z) :
    (level F Z a).card ≤ (heavy F Z).card := by
  classical
  choose! f hf using hi
  have hfmem : ∀ x ∈ level F Z a, f x ∈ heavy F Z := by
    intro x hx
    have his := hf x hx
    obtain ⟨hz, hn⟩ := Finset.mem_sdiff.mp his.1
    have hc := isolated_outside_count h6 hl hz (bucket_sub F Z x)
      (isolated_cover his) hn
    have hxa := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨hz, by omega⟩
  have hinj : Set.InjOn f (level F Z a : Set (V d)) := by
    intro x hx y hy he
    by_contra hne
    have hix := hf x hx
    have hiy := hf y hy
    rw [← he] at hiy
    obtain ⟨hz, hnot⟩ := Finset.mem_sdiff.mp hix.1
    have hsub : bucket F Z x ∩ bucket F Z y ⊆ Z :=
      Finset.Subset.trans Finset.inter_subset_left (bucket_sub F Z x)
    have hcover :
        ∀ z ∈ Z, z ≠ f x → (row F (f x) ∩ row F z).Nonempty →
          z ∈ bucket F Z x ∩ bucket F Z y := by
      intro z hz' hne' hn
      exact Finset.mem_inter.mpr
        ⟨isolated_cover hix z hz' hne' hn, isolated_cover hiy z hz' hne' hn⟩
    have hnot' : f x ∉ bucket F Z x ∩ bucket F Z y :=
      fun h => hnot (Finset.mem_inter.mp h).1
    have hc := isolated_outside_count h6 hl hz hsub hcover hnot'
    have hc' := bucket_inter_le_one hl hne
    have hp := hp3 _ hz
    omega
  have hsub : (level F Z a).image f ⊆ heavy F Z := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact hfmem x hx
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_iff.mpr hinj] at hc
  exact hc

private lemma deletion_isolate
    (hSt : StehlikTauCritical) (hK : IsConvexBody K)
    (hZ : (Z : Set (V d)) ⊆ frontier K)
    (h6 : F.card = 6) (hr : SatisfiesReflection K F)
    (hl : LinearRows F Z) (hp : ∀ z ∈ Z, 1 ≤ pcount F Z z)
    (hb : Bad K F Z) (hg : GoodProper K F Z)
    (hh : 5 ≤ lights K Z)
    {x : V d} (ha : 3 ≤ (bucket F Z x).card)
    (hn : Z.card + 4 ≤ 2 * lights K Z + (bucket F Z x).card)
    (hk : 4 ≤ 1 + ∑ z ∈ bucket F Z x, pcount F Z z)
    (hupper : lights K Z ≤ 10 ∨
      (lights K Z ≤ 11 ∧ 5 ≤ 1 + ∑ z ∈ bucket F Z x, pcount F Z z)) :
    ∃ z, Isolated F (Z \ bucket F Z x) z := by
  have hsub := bucket_sub F Z x
  have hc := Finset.card_sdiff_of_subset hsub
  have hle := Finset.card_le_card hsub
  have hw : Z \ bucket F Z x ⊆ Z := Finset.sdiff_subset
  have hm := lights_delete_bucket hK hZ hr x
  have hs := loss_bucket (F := F) (Z := Z) x (by omega)
  have hne : (Z \ bucket F Z x).Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    rw [he, lights_empty] at hm
    omega
  have hlt : (Z \ bucket F Z x).card < Z.card := by omega
  have hg' := good_sub hg hw hlt
  have hgood := hg' _ (Finset.Subset.refl _) hne
  have hbad := hb.2
  have hex := excess_bound hSt hK (frontier_sub hZ hw) hr
    (priv_pos_sub hp hw) hg'
  have hh' : lights K (Z \ bucket F Z x) ≤ 9 := by
    rcases hupper with hu | ⟨hu, hu'⟩ <;> omega
  by_contra hno
  have hstr := low_excess_structure hSt hK (frontier_sub hZ hw) h6 hr
    (linear_sub hl hw) (priv_pos_sub hp hw) hg' hne (by omega) (by omega) hno
  have hbound := hstr.2.2 hh'
  omega

private lemma four_impossible_large
    (hSt : StehlikTauCritical) (hK : IsConvexBody K)
    (hZ : (Z : Set (V d)) ⊆ frontier K)
    (h6 : F.card = 6) (hr : SatisfiesReflection K F)
    (hl : LinearRows F Z) (hp : ∀ z ∈ Z, 1 ≤ pcount F Z z)
    (hb : Bad K F Z) (hg : GoodProper K F Z)
    (hh : 5 ≤ lights K Z) (hu : lights K Z ≤ 7)
    (hn : Z.card = 2 * lights K Z + 1) :
    level F Z 4 = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have ha := (Finset.mem_filter.mp hx).2
  have hsub := bucket_sub F Z x
  have hc := Finset.card_sdiff_of_subset hsub
  have hw : Z \ bucket F Z x ⊆ Z := Finset.sdiff_subset
  have hm := lights_delete_bucket hK hZ hr x
  have hs := loss_bucket (F := F) (Z := Z) x (by omega)
  have hsum := lower_private_sum hp hsub
  have hbad := hb.2
  have hne : (Z \ bucket F Z x).Nonempty := by
    apply Finset.card_pos.mp
    omega
  have hgood := hg _ hw (by omega) hne
  have hcases : lights K Z = 5 ∨ lights K Z = 6 ∨ lights K Z = 7 := by omega
  rcases hcases with h | h | h
  · have ht := basic_thirteen h6 hl hp
    have hn11 : Z.card = 11 := by omega
    rw [hn11] at ht
    omega
  · have ht := nine_label_bound hSt hK (frontier_sub hZ hw) h6 hr
      (linear_sub hl hw) (priv_pos_sub hp hw) (by omega) (by omega)
    omega
  · omega

private lemma no_four
    (hSt : StehlikTauCritical) (hK : IsConvexBody K)
    (hZ : (Z : Set (V d)) ⊆ frontier K)
    (h6 : F.card = 6) (hr : SatisfiesReflection K F)
    (hl : LinearRows F Z) (hp : ∀ z ∈ Z, 1 ≤ pcount F Z z)
    (hb : Bad K F Z) (hg : GoodProper K F Z)
    (hh : 5 ≤ lights K Z)
    (hc : 2 * lights K Z ≤ Z.card + 1)
    (hn : Z.card ≤ 2 * lights K Z + 1)
    (hu : Z.card = 2 * lights K Z + 1 → lights K Z ≤ 7)
    (hu' : Z.card = 2 * lights K Z → lights K Z ≤ 10)
    (hrec : 17 * Z.card + 3 * (heavy F Z).card ≤
      6 * outs F Z + 2 * (level F Z 4).card) :
    level F Z 4 = ∅ := by
  have hbad := hb.2
  by_cases hlarge : Z.card = 2 * lights K Z + 1
  · exact four_impossible_large hSt hK hZ h6 hr hl hp hb hg hh (hu hlarge) hlarge
  by_cases hmid : Z.card = 2 * lights K Z
  · have hp3 := minimal_private_three hK hZ h6 hr hb hg (by omega) hp
    have hi : ∀ x ∈ level F Z 4, ∃ z, Isolated F (Z \ bucket F Z x) z := by
      intro x hx
      have ha := (Finset.mem_filter.mp hx).2
      have hs := lower_private_sum hp (bucket_sub F Z x)
      exact deletion_isolate hSt hK hZ h6 hr hl hp hb hg hh
        (by omega) (by omega) (by omega) (Or.inl (hu' hmid))
    have hinj := isolate_injection h6 hl hp3 (by decide : 4 ≤ 4) hi
    apply Finset.card_eq_zero.mp
    omega
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have ha := (Finset.mem_filter.mp hx).2
    have hsub := bucket_sub F Z x
    have hc' := Finset.card_sdiff_of_subset hsub
    have hw : Z \ bucket F Z x ⊆ Z := Finset.sdiff_subset
    have hm := lights_delete_bucket hK hZ hr x
    have hs := loss_bucket (F := F) (Z := Z) x (by omega)
    have hsum := lower_private_sum hp hsub
    have hlt : (Z \ bucket F Z x).card < Z.card := by omega
    have he := excess_bound hSt hK (frontier_sub hZ hw) hr
      (priv_pos_sub hp hw) (good_sub hg hw hlt)
    omega

private lemma no_heavy_triple
    (hSt : StehlikTauCritical) (hK : IsConvexBody K)
    (hZ : (Z : Set (V d)) ⊆ frontier K)
    (h6 : F.card = 6) (hr : SatisfiesReflection K F)
    (hl : LinearRows F Z) (hp : ∀ z ∈ Z, 1 ≤ pcount F Z z)
    (hb : Bad K F Z) (hg : GoodProper K F Z)
    (hh : 5 ≤ lights K Z) (hu : lights K Z ≤ 11)
    (hn : Z.card + 1 = 2 * lights K Z)
    {x z : V d} (ha : (bucket F Z x).card = 3)
    (hz : z ∈ bucket F Z x) (hw : 2 ≤ pcount F Z z) :
    False := by
  have hsum := lower_private_sum_at hp (bucket_sub F Z x) hz
  obtain ⟨y, hy⟩ := deletion_isolate hSt hK hZ h6 hr hl hp hb hg hh
    (x := x) (by omega) (by omega) (by omega) (Or.inr ⟨hu, by omega⟩)
  obtain ⟨hyZ, hyB⟩ := Finset.mem_sdiff.mp hy.1
  have hp3 := minimal_private_three hK hZ h6 hr hb hg (by omega) hp
  have hpy := hp3 y hyZ
  have hcover := isolated_cover hy
  have hcnt := isolated_outside_count h6 hl hyZ (bucket_sub F Z x) hcover hyB
  have hyz : y ≠ z := fun he => hyB (he.symm ▸ hz)
  have hshare : (row F y ∩ row F z).Nonempty := by
    by_contra hnone
    have hcover' :
        ∀ a ∈ Z, a ≠ y → (row F y ∩ row F a).Nonempty →
          a ∈ (bucket F Z x).erase z := by
      intro a ha' hne hsh
      refine Finset.mem_erase.mpr ⟨?_, hcover a ha' hne hsh⟩
      intro he
      subst a
      exact hnone hsh
    have hsub := Finset.Subset.trans (Finset.erase_subset z (bucket F Z x))
      (bucket_sub F Z x)
    have hn' : y ∉ (bucket F Z x).erase z :=
      fun h => hyB (Finset.mem_erase.mp h).2
    have hc := isolated_outside_count h6 hl hyZ hsub hcover' hn'
    rw [Finset.card_erase_of_mem hz] at hc
    omega
  obtain ⟨v, hv⟩ := hshare
  obtain ⟨hvy, hvz⟩ := Finset.mem_inter.mp hv
  have hyv : y ∈ bucket F Z v := mem_bucket.mpr ⟨hyZ, hvy⟩
  have hzv : z ∈ bucket F Z v :=
    mem_bucket.mpr ⟨bucket_sub F Z x hz, hvz⟩
  have hc2 : 2 ≤ (bucket F Z v).card := by
    by_contra hlt
    exact hyz (Finset.card_le_one.mp (by omega : (bucket F Z v).card ≤ 1) y hyv z hzv)
  have hcap := minimal_shared_cap hK hZ hr hb hg (by omega) hc2
  have hsub : ({y, z} : Finset (V d)) ⊆ bucket F Z v := by
    intro a ha'
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha'
    rcases ha' with rfl | rfl <;> assumption
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := pcount F Z) (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_insert (by simp [hyz]), Finset.sum_singleton] at hle
  omega

private lemma improved_reciprocal
    (h6 : F.card = 6)
    (hp : ∀ z ∈ Z, 1 ≤ pcount F Z z)
    (hlow : ∀ z ∈ Z, 2 ≤ (lowRow F Z z).card)
    (hm : ∀ x ∈ F + Z, (bucket F Z x).card ≤ 3)
    (hno : ∀ x z : V d, (bucket F Z x).card = 3 →
      z ∈ bucket F Z x → 2 ≤ pcount F Z z → False) :
    17 * Z.card + 7 * (heavy F Z).card ≤ 6 * outs F Z := by
  have he4 : level F Z 4 = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hx, h4⟩ := Finset.mem_filter.mp hx
    have := hm x hx
    omega
  have hid := weight_identity h6 (Z := Z) (fun x hx => le_trans (hm x hx) (by decide))
  rw [he4, Finset.card_empty] at hid
  have hw :
      (∑ z ∈ Z, (5 + 7 * (if 2 ≤ pcount F Z z then 1 else 0))) ≤
        ∑ z ∈ Z, (3 * pcount F Z z + (lowRow F Z z).card) := by
    apply Finset.sum_le_sum
    intro z hz
    have hpz := hp z hz
    have hlz := hlow z hz
    by_cases hheavy : 2 ≤ pcount F Z z
    · have he : lowRow F Z z = row F z := by
        ext x
        simp only [lowRow, Finset.mem_filter]
        constructor
        · exact fun h => h.1
        · intro hx
          have h3 := hm x (row_sub hz hx)
          have hne : (bucket F Z x).card ≠ 3 :=
            fun h => hno x z h (mem_bucket.mpr ⟨hz, hx⟩) hheavy
          exact ⟨hx, by omega⟩
      rw [he, row_card, h6, if_pos hheavy]
      omega
    · rw [if_neg hheavy]
      omega
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    smul_eq_mul, sum_indicator] at hw
  change Z.card * 5 + 7 * (heavy F Z).card ≤
    3 * (∑ z ∈ Z, pcount F Z z) + (∑ z ∈ Z, (lowRow F Z z).card) at hw
  omega

private lemma equality_double_and_triples
    (h6 : F.card = 6)
    (hm : ∀ x ∈ F + Z, (bucket F Z x).card ≤ 3)
    (he : ∀ z ∈ Z, pcount F Z z = 1 ∧ (lowRow F Z z).card = 2)
    {z : V d} (hz : z ∈ Z) :
    (∃ x ∈ row F z, (bucket F Z x).card = 2) ∧
    ((row F z).filter fun x => (bucket F Z x).card = 3).card = 4 := by
  obtain ⟨hp, hl⟩ := he z hz
  constructor
  · by_contra h
    have hsub : lowRow F Z z ⊆ priv F Z z := by
      intro x hx
      obtain ⟨hx, hle⟩ := Finset.mem_filter.mp hx
      have hpos := bucket_pos (row_sub hz hx)
      have hne : (bucket F Z x).card ≠ 2 := fun heq => h ⟨x, hx, heq⟩
      exact Finset.mem_filter.mpr ⟨hx, by omega⟩
    have hc := Finset.card_le_card hsub
    unfold pcount at hp
    omega
  · have heq :
        (row F z).filter (fun x => (bucket F Z x).card = 3) =
          row F z \ lowRow F Z z := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_sdiff, lowRow]
      constructor
      · rintro ⟨hx, h3⟩
        exact ⟨hx, fun h => by omega⟩
      · rintro ⟨hx, hnot⟩
        have h3 := hm x (row_sub hz hx)
        have hlt : ¬ (bucket F Z x).card ≤ 2 := fun h => hnot ⟨hx, h⟩
        exact ⟨hx, by omega⟩
    have hsub : lowRow F Z z ⊆ row F z := Finset.filter_subset _ _
    rw [heq, Finset.card_sdiff_of_subset hsub, row_card, h6, hl]

private lemma choose_avoiding_triple
    (hl : LinearRows F Z)
    {z : V d} (hz : z ∈ Z)
    (ht : ((row F z).filter fun x => (bucket F Z x).card = 3).card = 4)
    {A : Finset (V d)} (ha : A ⊆ Z) (hcard : A.card ≤ 3) (hnot : z ∉ A) :
    ∃ x ∈ row F z, (bucket F Z x).card = 3 ∧ Disjoint (bucket F Z x) A := by
  let U := A.biUnion fun y => row F z ∩ row F y
  have hU : U.card ≤ 3 := by
    have hle :
        (∑ y ∈ A, (row F z ∩ row F y).card) ≤ ∑ _y ∈ A, (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro y hy
      have hne : z ≠ y := fun he => hnot (he.symm ▸ hy)
      exact hl z hz y (ha hy) hne
    have hbi : U.card ≤ ∑ y ∈ A, (row F z ∩ row F y).card :=
      Finset.card_biUnion_le
    have hu : U.card ≤ A.card := by simpa using le_trans hbi hle
    omega
  by_contra hn
  have hsub : (row F z).filter (fun x => (bucket F Z x).card = 3) ⊆ U := by
    intro x hx
    obtain ⟨hx, h3⟩ := Finset.mem_filter.mp hx
    by_contra hnot'
    apply hn
    refine ⟨x, hx, h3, Finset.disjoint_left.mpr ?_⟩
    intro y hy hyA
    have hyx := (mem_bucket.mp hy).2
    exact hnot' (Finset.mem_biUnion.mpr ⟨y, hyA, Finset.mem_inter.mpr ⟨hx, hyx⟩⟩)
  have hc := Finset.card_le_card hsub
  omega

private lemma equality_case_absurd
    (hSt : StehlikTauCritical) (hK : IsConvexBody K)
    (hZ : (Z : Set (V d)) ⊆ frontier K)
    (h6 : F.card = 6) (hr : SatisfiesReflection K F)
    (hl : LinearRows F Z) (hp : ∀ z ∈ Z, 1 ≤ pcount F Z z)
    (hm : ∀ x ∈ F + Z, (bucket F Z x).card ≤ 3)
    (he : ∀ z ∈ Z, pcount F Z z = 1 ∧ (lowRow F Z z).card = 2)
    (hn : Z.card = 12) (hh : lights K Z = 6) (hs : outs F Z = 34) :
    False := by
  have hne : Z.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha⟩ := hne
  obtain ⟨⟨v, hva, hv2⟩, hta⟩ := equality_double_and_triples h6 hm he ha
  have hav : a ∈ bucket F Z v := mem_bucket.mpr ⟨ha, hva⟩
  have hex : ∃ b ∈ bucket F Z v, b ≠ a := by
    by_contra h
    push_neg at h
    have hsub : bucket F Z v ⊆ {a} := by
      intro b hb
      exact Finset.mem_singleton.mpr (h b hb)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hc
    omega
  obtain ⟨b, hb, hba⟩ := hex
  have hbZ := bucket_sub F Z v hb
  have htb := (equality_double_and_triples h6 hm he hbZ).2
  obtain ⟨x, hxa, hx3, hxb⟩ := choose_avoiding_triple hl ha hta
    (A := {b}) (Finset.singleton_subset_iff.mpr hbZ)
    (by simp) (by simp [Ne.symm hba])
  have hbnot : b ∉ bucket F Z x := by
    intro h
    exact Finset.disjoint_left.mp hxb h (Finset.mem_singleton_self b)
  obtain ⟨y, hyb, hy3, hyd⟩ := choose_avoiding_triple hl hbZ htb
    (bucket_sub F Z x) (by omega) hbnot
  let T := bucket F Z x ∪ bucket F Z y
  have hT : T ⊆ Z := Finset.union_subset (bucket_sub F Z x) (bucket_sub F Z y)
  have hTc : T.card = 6 := by
    unfold T
    rw [Finset.card_union_of_disjoint hyd.symm, hx3, hy3]
  have havx : a ∈ bucket F Z x := mem_bucket.mpr ⟨ha, hxa⟩
  have hbvy : b ∈ bucket F Z y := mem_bucket.mpr ⟨hbZ, hyb⟩
  have hxy : x ≠ y := by
    intro heq
    subst y
    exact Finset.disjoint_left.mp hyd havx havx
  have hxv : x ≠ v := by
    intro heq
    rw [heq] at hx3
    omega
  have hyv : y ≠ v := by
    intro heq
    rw [heq] at hy3
    omega
  have hvsub : bucket F Z v ⊆ T := by
    have hsub : ({a, b} : Finset (V d)) ⊆ bucket F Z v := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have heq : ({a, b} : Finset (V d)) = bucket F Z v := by
      apply Finset.eq_of_subset_of_card_le hsub
      simp [hv2, Ne.symm hba]
    rw [← heq]
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_union.mpr (Or.inl havx)
    · exact Finset.mem_union.mpr (Or.inr hbvy)
  have hX :
      ∀ u ∈ ({x, y, v} : Finset (V d)),
        2 ≤ (bucket F Z u).card ∧ bucket F Z u ⊆ T := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact ⟨by omega, Finset.subset_union_left⟩
    · exact ⟨by omega, Finset.subset_union_right⟩
    · exact ⟨by omega, hvsub⟩
  have hlos := loss_bound hT hX
  have hXc : ({x, y, v} : Finset (V d)).card = 3 := by
    simp [hxy, hxv, hyv]
  rw [hXc] at hlos
  have hsum := lower_private_sum hp hT
  have hW : Z \ T ⊆ Z := Finset.sdiff_subset
  have hWc := Finset.card_sdiff_of_subset hT
  have htiny := tiny_bound hSt hK (frontier_sub hZ hW) h6 hr
    (linear_sub hl hW) (priv_pos_sub hp hW) (by omega)
  have hm1 := lights_delete_bucket hK hZ hr x
  have hsubx : Z \ bucket F Z x ⊆ Z := Finset.sdiff_subset
  have hm2 := lights_delete_bucket hK (frontier_sub hZ hsubx) hr y
  have heq :
      (Z \ bucket F Z x) \ bucket F (Z \ bucket F Z x) y = Z \ T := by
    ext z
    simp only [T, Finset.mem_sdiff, Finset.mem_union, mem_bucket]
    tauto
  rw [heq] at hm2
  omega

private lemma minimal_failure_absurd
    (hSt : StehlikTauCritical) (hK : IsConvexBody K)
    (hZ : (Z : Set (V d)) ⊆ frontier K)
    (hF : (F : Set (V d)) ⊆ interior K)
    (h6 : F.card = 6) (hr : SatisfiesReflection K F)
    (hl : LinearRows F Z)
    (hb : Bad K F Z) (hg : GoodProper K F Z) :
    False := by
  have hcrit := critical_of_minimal hb hg h6
  obtain ⟨hp, hlow⟩ := exposed_row_bounds hK hZ hcrit h6
  have hnosplit := minimal_no_split hK hZ hb hg
  have hc := (stehlik_or_split hSt hK hZ hb.1 hcrit hr).resolve_right hnosplit
  have hgroup := single_private_grouping hK hZ hF h6 hr hcrit hnosplit hp
  have hbad := hb.2
  have hnpos := Finset.card_pos.mpr hb.1
  have hge2 : 2 ≤ lights K Z := by
    obtain ⟨z, hz⟩ := hb.1
    have hrow := Finset.card_le_card (row_sub (F := F) hz)
    rw [row_card, h6] at hrow
    unfold outs at hbad
    omega
  have hcap : ∀ x : V d, 2 ≤ (bucket F Z x).card →
      (∑ z ∈ bucket F Z x, pcount F Z z) ≤ 4 := by
    intro x hx
    exact minimal_shared_cap hK hZ hr hb hg hge2 hx
  have hmult := minimal_mult_four hK hZ hr hb hg hge2 hp
  have hinc := incidence_bound h6 hp hlow hcap
  have hrec := reciprocal_bound h6 hp hlow hmult
  obtain ⟨hh, hn, hu, hu'⟩ := failure_arithmetic _ _ _ _ hnpos hbad hc
    hinc hgroup (basic_six h6 hl) (basic_thirteen h6 hl hp)
  have h4 := no_four hSt hK hZ h6 hr hl hp hb hg hh hc hn hu hu' hrec
  have hm3 : ∀ x ∈ F + Z, (bucket F Z x).card ≤ 3 := by
    intro x hx
    have hle := hmult x hx
    have hne : (bucket F Z x).card ≠ 4 := by
      intro he
      have hmem : x ∈ level F Z 4 := Finset.mem_filter.mpr ⟨hx, he⟩
      rw [h4] at hmem
      exact Finset.notMem_empty x hmem
    omega
  rw [h4, Finset.card_empty] at hrec
  by_cases hmid : Z.card = 2 * lights K Z
  · have hw : (heavy F Z).card = 0 := by omega
    have hh6 : lights K Z = 6 := by omega
    have hn12 : Z.card = 12 := by omega
    have hs34 : outs F Z = 34 := by omega
    have he : 6 * outs F Z + 2 * (level F Z 4).card = 17 * Z.card := by
      rw [h4, Finset.card_empty]
      omega
    have hrows := weighted_row_equality h6 hp hlow hmult he
    exact equality_case_absurd hSt hK hZ h6 hr hl hp hm3 hrows hn12 hh6 hs34
  · have hn0 : Z.card + 1 = 2 * lights K Z := by omega
    have hu11 : lights K Z ≤ 11 := by omega
    have hno : ∀ x z : V d, (bucket F Z x).card = 3 →
        z ∈ bucket F Z x → 2 ≤ pcount F Z z → False := by
      intro x z ha hz hw
      exact no_heavy_triple hSt hK hZ h6 hr hl hp hb hg hh hu11 hn0 ha hz hw
    have himproved := improved_reciprocal h6 hp hlow hm3 hno
    have hu8 : lights K Z ≤ 8 := by omega
    have hp3 := minimal_private_three hK hZ h6 hr hb hg hge2 hp
    have hiso : ∀ x ∈ level F Z 3, ∃ z, Isolated F (Z \ bucket F Z x) z := by
      intro x hx
      have ha := (Finset.mem_filter.mp hx).2
      have hsum := lower_private_sum hp (bucket_sub F Z x)
      exact deletion_isolate hSt hK hZ h6 hr hl hp hb hg hh
        (by omega) (by omega) (by omega) (Or.inl (by omega))
    have hinj := isolate_injection h6 hl hp3 (by decide : 3 ≤ 4) hiso
    have htr := multiplicity_three_bound h6 hp hm3
    omega

end

/-- **Proposition 7.2:** Linear-overlap bound `3 |F + Y| > 17 m(Y)` for reflected six-point
`F ⊂ int(K)` and nonempty finite `Y ⊂ ∂K`. -/
theorem proposition_7_2_proof (hSt : StehlikTauCritical)
    {d : ℕ} (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {Y F : Finset (Fin d → ℝ)}
    (hYne : Y.Nonempty) (hY : (Y : Set (Fin d → ℝ)) ⊆ frontier K)
    (hF : (F : Set (Fin d → ℝ)) ⊆ interior K)
    (hcard : F.card = 6) (hrefl : SatisfiesReflection K F)
    (hlin : ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z →
      ((F.image (· + y)) ∩ (F.image (· + z))).card ≤ 1) :
    17 * minLights K (Y : Set (Fin d → ℝ)) < 3 * (F + Y).card := by
  by_contra h
  have hb : Bad K F Y := ⟨hYne, le_of_not_gt h⟩
  obtain ⟨Z, hz, hbad, hgood⟩ := smallest_failure hb
  have hl : LinearRows F Y := hlin
  exact minimal_failure_absurd hSt hK (frontier_sub hY hz) hF hcard hrefl
    (linear_sub hl hz) hbad hgood

end LatticeVolumesIllumination.Sec7
