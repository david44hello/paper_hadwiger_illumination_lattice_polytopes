-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LatticeVolumesIllumination.Defs
import Mathlib.Tactic

/-!
# Section 6.1: Length-23 Short-Relation Criterion (Theorem 1.4(d)(i))

Proves:
- `theorem_1_4_d_i_reduction_proof`: Any failure of `|F + Y| ≥ 6 m(Y)` with distinct nonzero
  ordered differences already occurs on `Z ⊆ Y` with `|Z| ≤ 41` and `m(Z) ≤ 21`.
- `theorem_1_4_d_i_proof`: Existence of a bijection `c : F → ZMod 6` preserving all balanced
  relations of length `≤ 23` implies `|F + Y| ≥ 6 m(Y)`.
Uses `HenningYeoLinear4Uniform` and `StehlikTauCritical`.
-/

open Set Finset
open scoped Pointwise Classical

@[expose] public section

namespace LatticeVolumesIllumination.Sec6

noncomputable section

private abbrev Pt (d : ℕ) := Fin d → ℝ

variable {d : ℕ} {K : Set (Fin d → ℝ)} {F Y Z : Finset (Fin d → ℝ)}

private abbrev lights (K : Set (Pt d)) (Z : Finset (Pt d)) :=
  minLights K (Z : Set (Pt d))

private def row (F : Finset (Pt d)) (z : Pt d) :=
  F.image (· + z)

private def col (F Z : Finset (Pt d)) (x : Pt d) :=
  Z.filter fun z => x ∈ row F z

private def solo (F Z : Finset (Pt d)) (z : Pt d) :=
  (row F z).filter fun x => (col F Z x).card = 1

private def heavy (F Z : Finset (Pt d)) :=
  Z.filter fun z => 2 ≤ (solo F Z z).card

private def excess (F Z : Finset (Pt d)) :=
  ∑ z ∈ Z, ((solo F Z z).card - 1)

private structure Core (K : Set (Pt d)) (F Z : Finset (Pt d)) : Prop where
  body : IsConvexBody K
  bd : (Z : Set (Pt d)) ⊆ frontier K
  six : F.card = 6
  refl : SatisfiesReflection K F
  diff : HasDistinctNonzeroDiffs F
  fail : (F + Z).card < 6 * lights K Z
  least : ∀ T : Finset (Pt d), T ⊆ Z → T.card < Z.card →
    6 * lights K T ≤ (F + T).card

private lemma cover_bound {U T : Finset (Pt d)}
    (h : IlluminatesSet K U (T : Set (Pt d))) :
    lights K T ≤ U.card := by
  unfold lights minLights
  apply Nat.sInf_le
  exact ⟨U, le_rfl, h⟩

private lemma lights_empty (K : Set (Pt d)) :
    lights K ∅ = 0 := by
  apply Nat.eq_zero_of_le_zero
  have h : IlluminatesSet K (∅ : Finset (Pt d)) (↑(∅ : Finset (Pt d))) := by
    simp [IlluminatesSet]
  simpa using cover_bound h

private lemma core_nonempty (H : Core K F Z) : Z.Nonempty := by
  by_contra h
  have hz := Finset.not_nonempty_iff_eq_empty.mp h
  have hf := H.fail
  rw [hz, lights_empty] at hf
  omega

private lemma choose_core (hK : IsConvexBody K)
    (hY : (Y : Set (Pt d)) ⊆ frontier K)
    (hcard : F.card = 6) (hrefl : SatisfiesReflection K F)
    (hdist : HasDistinctNonzeroDiffs F)
    (hfail : (F + Y).card < 6 * lights K Y) :
    ∃ Z : Finset (Pt d), Z ⊆ Y ∧ Core K F Z := by
  let S := Y.powerset.filter fun T => (F + T).card < 6 * lights K T
  have hy : Y ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr le_rfl, hfail⟩
  obtain ⟨Z, hz, hmin⟩ := Finset.exists_min_image S Finset.card ⟨Y, hy⟩
  obtain ⟨hzY, hf⟩ := Finset.mem_filter.mp hz
  have hsub := Finset.mem_powerset.mp hzY
  refine ⟨Z, hsub, hK, fun _ h => hY (hsub h), hcard, hrefl, hdist, hf, ?_⟩
  intro T ht hlt
  by_contra! hbad
  have hm := hmin T (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (ht.trans hsub), hbad⟩)
  exact (Nat.not_le_of_gt hlt) hm

private lemma row_mem {x z : Pt d} :
    x ∈ row F z ↔ ∃ f ∈ F, f + z = x := by
  unfold row
  exact Finset.mem_image

private lemma row_card (F : Finset (Pt d)) (z : Pt d) :
    (row F z).card = F.card := by
  unfold row
  apply Finset.card_image_of_injective
  exact fun _ _ h => add_right_cancel h

private lemma row_sub {z : Pt d} (hz : z ∈ Z) :
    row F z ⊆ F + Z := by
  intro x hx
  obtain ⟨f, hf, rfl⟩ := row_mem.mp hx
  exact Finset.mem_add.mpr ⟨f, hf, z, hz, rfl⟩

private lemma add_mono_right {T : Finset (Pt d)} (ht : T ⊆ Z) :
    F + T ⊆ F + Z := by
  intro x hx
  obtain ⟨f, hf, z, hz, rfl⟩ := Finset.mem_add.mp hx
  exact Finset.mem_add.mpr ⟨f, hf, z, ht hz, rfl⟩

private lemma col_mem {x z : Pt d} :
    z ∈ col F Z x ↔ z ∈ Z ∧ x ∈ row F z :=
  Finset.mem_filter

private lemma col_nonempty {x : Pt d} (hx : x ∈ F + Z) :
    (col F Z x).Nonempty := by
  obtain ⟨f, hf, z, hz, rfl⟩ := Finset.mem_add.mp hx
  exact ⟨z, col_mem.mpr ⟨hz, row_mem.mpr ⟨f, hf, rfl⟩⟩⟩

private lemma singleton_col {x z : Pt d} (hz : z ∈ Z) (hx : x ∈ row F z)
    (hc : (col F Z x).card = 1) : col F Z x = {z} := by
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc
  have h : z ∈ col F Z x := col_mem.mpr ⟨hz, hx⟩
  rw [hw, Finset.mem_singleton] at h
  subst w
  exact hw

private lemma solo_unique {x z w : Pt d} (hz : z ∈ Z) (hw : w ∈ Z)
    (hx : x ∈ solo F Z z) (hy : x ∈ row F w) : w = z := by
  obtain ⟨hr, hc⟩ := Finset.mem_filter.mp hx
  have h : w ∈ col F Z x := col_mem.mpr ⟨hw, hy⟩
  rw [singleton_col hz hr hc, Finset.mem_singleton] at h
  exact h

private lemma reflection_light (H : Core K F Z)
    {p : Pt d} (hp : ∀ f ∈ F, p - f ∈ interior K)
    {z x : Pt d} (hz : z ∈ Z) (hx : x ∈ row F z) :
    Illuminates K (p - x) z := by
  obtain ⟨f, hf, rfl⟩ := row_mem.mp hx
  have hi : z + (1 : ℝ) • (p - (f + z)) ∈ interior K := by
    rw [one_smul, show z + (p - (f + z)) = p - f by abel]
    exact hp f hf
  refine ⟨?_, 1, one_pos, hi⟩
  intro he
  rw [he, smul_zero, add_zero] at hi
  exact (H.bd hz).2 hi

private lemma output_cover (H : Core K F Z)
    {T X : Finset (Pt d)} (ht : T ⊆ Z)
    (hx : ∀ z ∈ T, ∃ x ∈ X, x ∈ row F z) :
    lights K T ≤ X.card := by
  obtain ⟨p, hp⟩ := H.refl
  apply le_trans (b := (X.image (fun x => p - x)).card)
  · apply cover_bound
    intro z hz
    obtain ⟨x, hX, hr⟩ := hx z hz
    exact ⟨p - x, Finset.mem_image.mpr ⟨x, hX, rfl⟩,
      reflection_light H hp (ht hz) hr⟩
  · exact Finset.card_image_le

private lemma optimal_cover (H : Core K F Z)
    {T : Finset (Pt d)} (ht : T ⊆ Z) :
    ∃ U : Finset (Pt d), U.card ≤ lights K T ∧
      IlluminatesSet K U (T : Set (Pt d)) := by
  obtain ⟨p, hp⟩ := H.refl
  obtain ⟨f, hf⟩ := Finset.card_pos.mp (show 0 < F.card by rw [H.six]; decide)
  let U := T.image (fun z => p - (f + z))
  have hu : IlluminatesSet K U (T : Set (Pt d)) := by
    intro z hz
    exact ⟨p - (f + z), Finset.mem_image.mpr ⟨z, hz, rfl⟩,
      reflection_light H hp (ht hz) (row_mem.mpr ⟨f, hf, rfl⟩)⟩
  have hnon : {n : ℕ | ∃ V : Finset (Pt d), V.card ≤ n ∧
      IlluminatesSet K V (T : Set (Pt d))}.Nonempty :=
    ⟨U.card, U, le_rfl, hu⟩
  unfold lights minLights
  exact Nat.sInf_mem hnon

private lemma critical_erase (H : Core K F Z) {z : Pt d} (hz : z ∈ Z) :
    lights K (Z.erase z) < lights K Z := by
  have hs := Finset.erase_subset z Z
  have hc := H.least (Z.erase z) hs (Finset.card_erase_lt_of_mem hz)
  have hm := Finset.card_le_card (add_mono_right (F := F) hs)
  have hf := H.fail
  omega

private lemma spread (H : Core K F Z) (P : Pt d → Prop)
    {z₀ : Pt d} (hz₀ : z₀ ∈ Z) (hp₀ : P z₀)
    (hstep : ∀ z ∈ Z, ∀ w ∈ Z, ∀ x ∈ row F z, x ∈ row F w → P z → P w) :
    ∀ z ∈ Z, P z := by
  classical
  intro w hw
  by_contra hn
  let A := Z.filter P
  let B := Z.filter fun z => ¬ P z
  have ha : A ⊆ Z := Finset.filter_subset _ _
  have hb : B ⊆ Z := Finset.filter_subset _ _
  have hA : A.card < Z.card := by
    apply Finset.card_lt_card
    refine ⟨ha, ?_⟩
    intro h
    exact hn (Finset.mem_filter.mp (h hw)).2
  have hB : B.card < Z.card := by
    apply Finset.card_lt_card
    refine ⟨hb, ?_⟩
    intro h
    exact (Finset.mem_filter.mp (h hz₀)).2 hp₀
  have hd : Disjoint (F + A) (F + B) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨f, hf, z, hz, he⟩ := Finset.mem_add.mp hx
    obtain ⟨g, hg, y, hy', he'⟩ := Finset.mem_add.mp hy
    obtain ⟨hz', hp⟩ := Finset.mem_filter.mp hz
    obtain ⟨hy'', hnp⟩ := Finset.mem_filter.mp hy'
    exact hnp (hstep z hz' y hy'' x (row_mem.mpr ⟨f, hf, he⟩)
      (row_mem.mpr ⟨g, hg, he'⟩) hp)
  have hsum : (F + A).card + (F + B).card ≤ (F + Z).card := by
    rw [← Finset.card_union_of_disjoint hd]
    exact Finset.card_le_card (Finset.union_subset
      (add_mono_right ha) (add_mono_right hb))
  obtain ⟨U, hu, hU⟩ := optimal_cover H ha
  obtain ⟨V, hv, hV⟩ := optimal_cover H hb
  have hc : IlluminatesSet K (U ∪ V) (Z : Set (Pt d)) := by
    intro z hz
    by_cases hp : P z
    · obtain ⟨u, h, he⟩ := hU z (Finset.mem_filter.mpr ⟨hz, hp⟩)
      exact ⟨u, Finset.mem_union_left _ h, he⟩
    · obtain ⟨u, h, he⟩ := hV z (Finset.mem_filter.mpr ⟨hz, hp⟩)
      exact ⟨u, Finset.mem_union_right _ h, he⟩
  have hcov := cover_bound hc
  have hcard := Finset.card_union_le U V
  have h1 := H.least A ha hA
  have h2 := H.least B hb hB
  have hf := H.fail
  omega

private lemma stehlik_bound (hSt : StehlikTauCritical) (H : Core K F Z) :
    2 * lights K Z ≤ Z.card + 1 := by
  classical
  obtain ⟨p, hp⟩ := H.refl
  choose U hu hU using
    fun z : Pt d => optimal_cover H (Finset.erase_subset z Z)
  let D := (Z.biUnion U) ∪ ((F + Z).image fun x => p - x)
  obtain ⟨z₀, hz₀⟩ := core_nonempty H
  obtain ⟨f₀, hf₀⟩ := Finset.card_pos.mp (show 0 < F.card by rw [H.six]; decide)
  have hd₀ : p - (f₀ + z₀) ∈ D := by
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨f₀ + z₀, Finset.mem_add.mpr ⟨f₀, hf₀, z₀, hz₀, rfl⟩, rfl⟩)
  let N := Fintype.card ↥D
  let e : ↥D ≃ Fin N := Fintype.equivFin ↥D
  let q : Fin N → Pt d := fun i => (e.symm i).1
  let idx : Pt d → Fin N := fun u =>
    if h : u ∈ D then e ⟨u, h⟩ else e ⟨_, hd₀⟩
  have hidx : ∀ u ∈ D, q (idx u) = u := by
    intro u h
    simp [idx, h, q]
  let edge : Pt d → Finset (Fin N) := fun z =>
    Finset.univ.filter fun i => Illuminates K (q i) z
  have hedge : ∀ z i, i ∈ edge z ↔ Illuminates K (q i) z := by
    intro z i
    simp [edge]
  let E := Z.image edge
  have heZ : ∀ z ∈ Z, edge z ∈ E := by
    intro z hz
    exact Finset.mem_image.mpr ⟨z, hz, rfl⟩
  have hreflect : ∀ z ∈ Z, ∀ x ∈ row F z, idx (p - x) ∈ edge z := by
    intro z hz x hx
    have hd : p - x ∈ D :=
      Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨x, row_sub hz hx, rfl⟩)
    rw [hedge, hidx _ hd]
    exact reflection_light H hp hz hx
  have hne : ∀ a ∈ E, a.Nonempty := by
    intro a ha
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨idx (p - (f₀ + z)), hreflect z hz _ (row_mem.mpr ⟨f₀, hf₀, rfl⟩)⟩
  have htrans : ∀ T : Finset (Fin N), (∀ a ∈ E, (T ∩ a).Nonempty) →
      lights K Z ≤ T.card := by
    intro T ht
    apply le_trans (b := (T.image q).card)
    · apply cover_bound
      intro z hz
      obtain ⟨i, hi⟩ := ht _ (heZ z hz)
      obtain ⟨hiT, hie⟩ := Finset.mem_inter.mp hi
      exact ⟨q i, Finset.mem_image.mpr ⟨i, hiT, rfl⟩, (hedge z i).mp hie⟩
    · exact Finset.card_image_le
  have htau : lights K Z ≤ hypergraphTau E := by
    have hnon : {k : ℕ | ∃ T : Finset (Fin N), T.card ≤ k ∧
        ∀ a ∈ E, (T ∩ a).Nonempty}.Nonempty := by
      refine ⟨(Finset.univ : Finset (Fin N)).card, Finset.univ, le_rfl, ?_⟩
      intro a ha
      obtain ⟨i, hi⟩ := hne a ha
      exact ⟨i, Finset.mem_inter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    obtain ⟨T, hT, ht⟩ := Nat.sInf_mem hnon
    exact (htrans T ht).trans hT
  have herase : ∀ z ∈ Z, ∀ w ∈ Z, w ≠ z →
      ((U z).image idx ∩ edge w).Nonempty := by
    intro z hz w hw hne'
    obtain ⟨u, hu', hil⟩ := hU z w (Finset.mem_erase.mpr ⟨hne', hw⟩)
    have hd : u ∈ D := Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨z, hz, hu'⟩)
    refine ⟨idx u, Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨u, hu', rfl⟩, ?_⟩⟩
    rw [hedge, hidx u hd]
    exact hil
  have hanti : ∀ a ∈ E, ∀ b ∈ E, a ⊆ b → a = b := by
    intro a ha b hb hab
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hb
    by_cases he : z = w
    · rw [he]
    exfalso
    have ht : ∀ a ∈ E, ((U w).image idx ∩ a).Nonempty := by
      intro a ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
      by_cases hyw : y = w
      · subst y
        obtain ⟨i, hi⟩ := herase w hw z hz he
        have h := Finset.mem_inter.mp hi
        exact ⟨i, Finset.mem_inter.mpr ⟨h.1, hab h.2⟩⟩
      · exact herase w hw y hy hyw
    have h1 := htrans _ ht
    have h2 : ((U w).image idx).card ≤ (U w).card := Finset.card_image_le
    have h3 := hu w
    have h4 := critical_erase H hw
    omega
  have hcrit : ∀ a ∈ E, hypergraphTau (E.erase a) < hypergraphTau E := by
    intro a ha
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha
    have hb : hypergraphTau (E.erase (edge z)) ≤ (U z).card := by
      unfold hypergraphTau
      apply Nat.sInf_le
      refine ⟨(U z).image idx, Finset.card_image_le, ?_⟩
      intro b hb
      obtain ⟨hne', hmem⟩ := Finset.mem_erase.mp hb
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hmem
      exact herase z hz w hw (fun he => hne' (congrArg edge he))
    have hc := critical_erase H hz
    have hu' := hu z
    omega
  have hconn : (hypergraphEdgeGraph E).Connected := by
    let G := hypergraphEdgeGraph E
    have hpre : G.Preconnected := by
      intro a b
      obtain ⟨z, hz, he⟩ := Finset.mem_image.mp a.property
      let P : Pt d → Prop := fun w =>
        ∃ hw : edge w ∈ E, G.Reachable a ⟨edge w, hw⟩
      have hp₀ : P z := by
        refine ⟨heZ z hz, ?_⟩
        have he' : (⟨edge z, heZ z hz⟩ : ↥E) = a := Subtype.ext he
        rw [he']
      have hs : ∀ y ∈ Z, ∀ w ∈ Z, ∀ x ∈ row F y, x ∈ row F w → P y → P w := by
        intro y hy w hw x hxy hxw hpy
        obtain ⟨hy', hr⟩ := hpy
        refine ⟨heZ w hw, ?_⟩
        let u : ↥E := ⟨edge y, hy'⟩
        let v : ↥E := ⟨edge w, heZ w hw⟩
        change G.Reachable a v
        change G.Reachable a u at hr
        by_cases huv : u = v
        · rwa [← huv]
        have hadj : G.Adj u v := by
          exact ⟨huv, idx (p - x), Finset.mem_inter.mpr
            ⟨hreflect y hy x hxy, hreflect w hw x hxw⟩⟩
        exact hr.trans hadj.reachable
      obtain ⟨w, hw, hew⟩ := Finset.mem_image.mp b.property
      obtain ⟨hw', hr⟩ := spread H P hz hp₀ hs w hw
      have he' : (⟨edge w, hw'⟩ : ↥E) = b := Subtype.ext hew
      rwa [he'] at hr
    letI : Nonempty ↥E := ⟨⟨edge z₀, heZ z₀ hz₀⟩⟩
    exact ⟨hpre⟩
  have hb := hSt N E ⟨_, heZ z₀ hz₀⟩ hne hanti hconn hcrit
  have hec : E.card ≤ Z.card := Finset.card_image_le
  omega

private def Ray (S : Set (Pt d)) (z v : Pt d) : Prop :=
  ∃ t : ℝ, 0 < t ∧ z + t • v ∈ S

private lemma convex_mix_interior (hK : Convex ℝ K)
    {x y : Pt d} (hx : x ∈ K) (hy : y ∈ interior K)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : a + b = 1) :
    a • x + b • y ∈ interior K := by
  let g : Pt d → Pt d := fun t => b⁻¹ • (t - a • x)
  have hg : Continuous g := by
    unfold g
    fun_prop
  have hgy : g (a • x + b • y) = y := by
    simp [g, inv_smul_smul₀ hb.ne']
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset
    ((isOpen_interior.preimage hg).mem_nhds
      (show a • x + b • y ∈ g ⁻¹' interior K by
        change g _ ∈ interior K
        rwa [hgy]))
  intro t ht
  have hgt : g t ∈ interior K := ht
  have h := hK hx (interior_subset hgt) ha hb.le hab
  have he : a • x + b • g t = t := by
    simp [g, smul_inv_smul₀ hb.ne']
  rwa [he] at h

private lemma ray_add_general {S : Set (Pt d)} {z v w : Pt d}
    (hv : Ray K z v) (hw : Ray S z w)
    (hmix : ∀ x ∈ K, ∀ y ∈ S, ∀ a b : ℝ,
      0 ≤ a → 0 < b → a + b = 1 → a • x + b • y ∈ S) :
    Ray S z (v + w) := by
  obtain ⟨a, ha, hza⟩ := hv
  obtain ⟨b, hb, hzb⟩ := hw
  have hp : 0 < a + b := add_pos ha hb
  have hs : b / (a + b) + a / (a + b) = 1 := by
    field_simp
    <;> ring
  have h := hmix _ hza _ hzb (b / (a + b)) (a / (a + b))
    (div_nonneg hb.le hp.le) (div_pos ha hp) hs
  refine ⟨a * b / (a + b), div_pos (mul_pos ha hb) hp, ?_⟩
  have he :
      (b / (a + b)) • (z + a • v) + (a / (a + b)) • (z + b • w) =
        z + (a * b / (a + b)) • (v + w) := by
    rw [smul_add, smul_add, smul_smul, smul_smul, add_add_add_comm,
      ← add_smul, hs, one_smul, smul_add]
    rw [show b / (a + b) * a = a * b / (a + b) by ring,
      show a / (a + b) * b = a * b / (a + b) by ring]
  rwa [he] at h

private lemma ray_add (hK : Convex ℝ K) {z v w : Pt d}
    (hv : Ray K z v) (hw : Ray K z w) : Ray K z (v + w) := by
  apply ray_add_general hv hw
  intro x hx y hy a b ha hb hab
  exact hK hx hy ha hb.le hab

private lemma ray_add_interior (hK : Convex ℝ K) {z v w : Pt d}
    (hv : Ray K z v) (hw : Ray (interior K) z w) :
    Ray (interior K) z (v + w) := by
  apply ray_add_general hv hw
  intro x hx y hy a b ha hb hab
  exact convex_mix_interior hK hx hy ha hb hab

private lemma core_mem (H : Core K F Z) {z : Pt d} (hz : z ∈ Z) : z ∈ K := by
  have hc : z ∈ closure K := (H.bd hz).1
  rwa [H.body.2.1.isClosed.closure_eq] at hc

private lemma ray_zero {z : Pt d} (hz : z ∈ K) : Ray K z 0 :=
  ⟨1, one_pos, by simpa using hz⟩

private lemma ray_diff {z w : Pt d} (hw : w ∈ K) : Ray K z (w - z) :=
  ⟨1, one_pos, by simpa using hw⟩

private lemma ray_sum {ι : Type*} (hK : Convex ℝ K) {z : Pt d} (hz : z ∈ K)
    (S : Finset ι) (v : ι → Pt d) (h : ∀ i ∈ S, Ray K z (v i)) :
    Ray K z (∑ i ∈ S, v i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using ray_zero hz
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact ray_add hK (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

private lemma ray_nsmul (hK : Convex ℝ K) {z v : Pt d} (hz : z ∈ K)
    (hv : Ray K z v) (n : ℕ) : Ray K z (n • v) := by
  induction n with
  | zero => simpa using ray_zero hz
  | succ n ih =>
    rw [succ_nsmul]
    exact ray_add hK ih hv

private lemma ray_light (H : Core K F Z) {z v : Pt d} (hz : z ∈ Z)
    (h : Ray (interior K) z v) : Illuminates K v z := by
  constructor
  · intro he
    obtain ⟨t, _, ht⟩ := h
    rw [he, smul_zero, add_zero] at ht
    exact (H.bd hz).2 ht
  · exact h

private lemma no_reverse (H : Core K F Z) {z w : Pt d}
    (hz : z ∈ Z) (hw : w ∈ Z) (hne : w ≠ z) :
    ¬ Ray K z (z - w) := by
  intro hr
  obtain ⟨U, hu, hU⟩ := optimal_cover H (Finset.erase_subset z Z)
  have hall : IlluminatesSet K U (Z : Set (Pt d)) := by
    intro y hy
    by_cases he : y = z
    · subst y
      obtain ⟨u, hum, hnu, s, hs, hsu⟩ :=
        hU w (Finset.mem_erase.mpr ⟨hne, hw⟩)
      have h1 : Ray (interior K) z (w - z + s • u) := by
        refine ⟨1, one_pos, ?_⟩
        rw [one_smul, show z + (w - z + s • u) = w + s • u by abel]
        exact hsu
      have h2 := ray_add_interior H.body.1 hr h1
      rw [show z - w + (w - z + s • u) = s • u by abel] at h2
      obtain ⟨t, ht, htu⟩ := h2
      refine ⟨u, hum, hnu, t * s, mul_pos ht hs, ?_⟩
      rwa [← smul_smul]
    · exact hU y (Finset.mem_erase.mpr ⟨he, hy⟩)
  have h1 := cover_bound hall
  have h2 := critical_erase H hz
  omega

private def Higher (K : Set (Pt d)) (z a b : Pt d) : Prop :=
  Ray K z (a - b) ∧ ¬ Ray K z (b - a)

private lemma higher_trans (hK : Convex ℝ K) {z a b c : Pt d}
    (hab : Higher K z a b) (hbc : Higher K z b c) :
    Higher K z a c := by
  constructor
  · have h := ray_add hK hab.1 hbc.1
    rwa [show a - b + (b - c) = a - c by abel] at h
  · intro h
    have hh := ray_add hK hbc.1 h
    rw [show b - c + (c - a) = b - a by abel] at hh
    exact hab.2 hh

private lemma maximal_input (hK : Convex ℝ K) (z : Pt d)
    (S : Finset (Pt d)) (hs : S.Nonempty) :
    ∃ a ∈ S, ∀ b ∈ S, ¬ Higher K z a b := by
  classical
  let B := fun a => S.filter fun b => Higher K z a b
  obtain ⟨a, ha, hm⟩ := Finset.exists_min_image S (fun a => (B a).card) hs
  refine ⟨a, ha, ?_⟩
  intro b hb hab
  have hsub : B b ⊆ B a := by
    intro c hc
    obtain ⟨hc', hbc⟩ := Finset.mem_filter.mp hc
    exact Finset.mem_filter.mpr ⟨hc', higher_trans hK hab hbc⟩
  have hlt : (B b).card < (B a).card := by
    apply Finset.card_lt_card
    refine ⟨hsub, ?_⟩
    intro h
    have hh := (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨hb, hab⟩))).2
    exact hh.2 hh.1
  exact (Nat.not_le_of_gt hlt) (hm b hb)

private lemma collision_higher (H : Core K F Z) {z w a b : Pt d}
    (hz : z ∈ Z) (hw : w ∈ Z) (hne : w ≠ z) (he : a + z = b + w) :
    Higher K z a b := by
  have h1 : a - b = w - z := by
    calc
      a - b = (a + z) - (b + z) := by abel
      _ = w - z := by rw [he]; abel
  have h2 : b - a = z - w := by
    rw [← neg_sub, h1]
    abel
  constructor
  · rw [h1]
    exact ray_diff (core_mem H hw)
  · rw [h2]
    exact no_reverse H hz hw hne

private lemma maximal_solo (H : Core K F Z) {z a : Pt d}
    (hz : z ∈ Z) (ha : a ∈ F)
    (hm : ∀ b ∈ F, ¬ Higher K z a b) :
    a + z ∈ solo F Z z := by
  have hr : a + z ∈ row F z := row_mem.mpr ⟨a, ha, rfl⟩
  refine Finset.mem_filter.mpr ⟨hr, Finset.card_eq_one.mpr ⟨z, ?_⟩⟩
  ext w
  rw [Finset.mem_singleton, col_mem]
  constructor
  · rintro ⟨hw, hrw⟩
    by_contra hne
    obtain ⟨b, hb, he⟩ := row_mem.mp hrw
    exact hm b hb (collision_higher H hz hw hne he.symm)
  · rintro rfl
    exact ⟨hz, hr⟩

private lemma solo_pos (H : Core K F Z) {z : Pt d} (hz : z ∈ Z) :
    1 ≤ (solo F Z z).card := by
  obtain ⟨a, ha, hm⟩ := maximal_input H.body.1 z F
    (Finset.card_pos.mp (by rw [H.six]; decide))
  exact Finset.card_pos.mpr ⟨_, maximal_solo H hz ha hm⟩

private lemma sole_top (H : Core K F Z) {z g : Pt d}
    (hz : z ∈ Z) (hg : g ∈ F) (hs : solo F Z z = {g + z}) :
    ∀ a ∈ F, Ray K z (a - g) := by
  classical
  intro a ha
  by_contra hn
  let S := F.filter fun b => ¬ Ray K z (b - g)
  have hsa : a ∈ S := Finset.mem_filter.mpr ⟨ha, hn⟩
  obtain ⟨b, hb, hm⟩ := maximal_input H.body.1 z S ⟨a, hsa⟩
  obtain ⟨hbf, hnb⟩ := Finset.mem_filter.mp hb
  have hmax : ∀ c ∈ F, ¬ Higher K z b c := by
    intro c hc hbc
    refine hm c (Finset.mem_filter.mpr ⟨hc, ?_⟩) hbc
    intro hcg
    have h := ray_add H.body.1 hbc.1 hcg
    rw [show b - c + (c - g) = b - g by abel] at h
    exact hnb h
  have hsolo := maximal_solo H hz hbf hmax
  rw [hs, Finset.mem_singleton] at hsolo
  have he : b = g := add_right_cancel hsolo
  subst b
  apply hnb
  rw [sub_self]
  exact ray_zero (core_mem H hz)

private lemma second_output (H : Core K F Z) {z : Pt d}
    (hz : z ∈ Z) (hs : (solo F Z z).card = 1) :
    ∃ x ∈ row F z, (col F Z x).card = 2 := by
  obtain ⟨g, hg, hm⟩ := maximal_input H.body.1 z F
    (Finset.card_pos.mp (by rw [H.six]; decide))
  have hsolo := maximal_solo H hz hg hm
  have hne : (F.erase g).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hg, H.six]
    decide
  obtain ⟨a, ha, hma⟩ := maximal_input H.body.1 z (F.erase g) hne
  obtain ⟨hag, haf⟩ := Finset.mem_erase.mp ha
  have hr : a + z ∈ row F z := row_mem.mpr ⟨a, haf, rfl⟩
  refine ⟨a + z, hr, ?_⟩
  have hsub : col F Z (a + z) ⊆ {z, a + z - g} := by
    intro w hw
    obtain ⟨hwz, hrow⟩ := col_mem.mp hw
    by_cases he : w = z
    · simp [he]
    obtain ⟨b, hb, heq⟩ := row_mem.mp hrow
    have hbg : b = g := by
      by_contra hbg
      exact hma b (Finset.mem_erase.mpr ⟨hbg, hb⟩)
        (collision_higher H hz hwz he heq.symm)
    subst b
    have hw' : w = a + z - g := by rw [← heq]; abel
    exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hw')
  have hu := Finset.card_le_card hsub
  have htwo : ({z, a + z - g} : Finset (Pt d)).card ≤ 2 := by
    simpa using Finset.card_insert_le z ({a + z - g} : Finset (Pt d))
  have hp : 0 < (col F Z (a + z)).card :=
    Finset.card_pos.mpr ⟨z, col_mem.mpr ⟨hz, hr⟩⟩
  have hnot : (col F Z (a + z)).card ≠ 1 := by
    intro hc
    have hsa : a + z ∈ solo F Z z := Finset.mem_filter.mpr ⟨hr, hc⟩
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hs
    rw [hx, Finset.mem_singleton] at hsa hsolo
    exact hag (add_right_cancel (hsa.trans hsolo.symm))
  omega

private lemma group_light (H : Core K F Z) {g : Pt d} (hg : g ∈ F) :
    ∃ u : Pt d, ∀ z ∈ Z, solo F Z z = {g + z} → Illuminates K u z := by
  classical
  obtain ⟨z₀, hz₀⟩ := core_nonempty H
  obtain ⟨a, ha⟩ := H.body.2.2
  let v := ∑ f ∈ F, (f - g)
  let A := Z.filter fun z => solo F Z z = {g + z}
  have hv : ∀ z ∈ A, Ray K z v := by
    intro z hz
    obtain ⟨hz', hs⟩ := Finset.mem_filter.mp hz
    exact ray_sum H.body.1 (core_mem H hz') F _ (sole_top H hz' hg hs)
  have hpath : ∀ z ∈ A, ∃ n : ℕ, Ray K z (n • v + (z - z₀)) := by
    intro z hz
    obtain ⟨hz', hs⟩ := Finset.mem_filter.mp hz
    have htop := sole_top H hz' hg hs
    let P := fun y : Pt d => ∃ n : ℕ, Ray K z (n • v + (z - y))
    have hp : P z := by
      refine ⟨0, ?_⟩
      simpa using ray_zero (core_mem H hz')
    have hstep : ∀ y ∈ Z, ∀ w ∈ Z, ∀ x ∈ row F y, x ∈ row F w → P y → P w := by
      intro y hy w hw x hxy hxw hpy
      obtain ⟨b, hb, hbe⟩ := row_mem.mp hxy
      obtain ⟨c, hc, hce⟩ := row_mem.mp hxw
      obtain ⟨n, hn⟩ := hpy
      have hsum : Ray K z (∑ f ∈ F.erase b, (f - g)) := by
        apply ray_sum H.body.1 (core_mem H hz')
        intro f hf
        exact htop f (Finset.mem_of_mem_erase hf)
      have hv' : (∑ f ∈ F.erase b, (f - g)) + (b - g) = v := by
        exact Finset.sum_erase_add _ _ hb
      have hdiff : y - w = c - b := by
        calc
          y - w = (b + y) - (b + w) := by abel
          _ = c - b := by rw [hbe, ← hce]; abel
      have hmove := ray_add H.body.1 hsum (htop c hc)
      have he :
          (∑ f ∈ F.erase b, (f - g)) + (c - g) = v + (y - w) := by
        rw [hdiff, ← hv']
        abel
      rw [he] at hmove
      have htotal := ray_add H.body.1 hn hmove
      refine ⟨n + 1, ?_⟩
      rw [succ_nsmul]
      rwa [show n • v + (z - y) + (v + (y - w)) =
        n • v + v + (z - w) by abel] at htotal
    exact spread H P hz' hp hstep z₀ hz₀
  choose! k hk using hpath
  let N := ∑ z ∈ A, k z
  refine ⟨N • v + (a - z₀), ?_⟩
  intro z hz hs
  have hza : z ∈ A := Finset.mem_filter.mpr ⟨hz, hs⟩
  have hle : k z ≤ N := by
    exact Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) hza
  have hmore := ray_nsmul H.body.1 (core_mem H hz) (hv z hza) (N - k z)
  have hall := ray_add H.body.1 hmore (hk z hza)
  have he : (N - k z) • v + (k z • v + (z - z₀)) = N • v + (z - z₀) := by
    rw [← add_assoc, ← add_smul, Nat.sub_add_cancel hle]
  rw [he] at hall
  have hint := ray_add_interior H.body.1 hall (ray_diff (z := z) ha)
  rw [show N • v + (z - z₀) + (a - z) = N • v + (a - z₀) by abel] at hint
  exact ray_light H hz hint

private lemma grouping_bound (H : Core K F Z) :
    lights K Z ≤ (heavy F Z).card + 6 := by
  classical
  choose! u hu using fun (g : Pt d) (hg : g ∈ F) => group_light H hg
  obtain ⟨a, ha⟩ := H.body.2.2
  let U := (heavy F Z).image fun z => a - z
  let V := F.image u
  have hc : IlluminatesSet K (U ∪ V) (Z : Set (Pt d)) := by
    intro z hz
    by_cases hp : 2 ≤ (solo F Z z).card
    · have hmem : z ∈ heavy F Z := Finset.mem_filter.mpr ⟨hz, hp⟩
      exact ⟨a - z, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨z, hmem, rfl⟩),
        ray_light H hz (ray_diff ha)⟩
    · have hpos := solo_pos H hz
      have hcard : (solo F Z z).card = 1 := by omega
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
      have hxs : x ∈ solo F Z z := by simp [hx]
      obtain ⟨g, hg, he⟩ := row_mem.mp (Finset.mem_filter.mp hxs).1
      subst x
      exact ⟨u g, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨g, hg, rfl⟩),
        hu g hg z hz hx⟩
  have h1 := cover_bound hc
  have h2 := Finset.card_union_le U V
  have h3 : U.card ≤ (heavy F Z).card := Finset.card_image_le
  have h4 : V.card ≤ F.card := Finset.card_image_le
  have h5 := H.six
  omega

private lemma deletion_bound (H : Core K F Z) {x : Pt d}
    (hx : x ∈ F + Z) (hshared : 2 ≤ (col F Z x).card) :
    (∑ z ∈ col F Z x, (solo F Z z).card) ≤ 4 := by
  classical
  let B := col F Z x
  let T := Z \ B
  let A := B.biUnion (solo F Z)
  have hb : B ⊆ Z := Finset.filter_subset _ _
  have ht : T ⊆ Z := Finset.sdiff_subset
  have hlt : T.card < Z.card := by
    apply Finset.card_lt_card
    refine ⟨ht, ?_⟩
    intro h
    obtain ⟨z, hz⟩ := col_nonempty hx
    exact (Finset.mem_sdiff.mp (h (hb hz))).2 hz
  have hmin := H.least T ht hlt
  obtain ⟨p, hp⟩ := H.refl
  obtain ⟨U, hu, hU⟩ := optimal_cover H ht
  have hc : IlluminatesSet K (insert (p - x) U) (Z : Set (Pt d)) := by
    intro z hz
    by_cases hzb : z ∈ B
    · exact ⟨_, Finset.mem_insert_self _ _,
        reflection_light H hp hz (col_mem.mp hzb).2⟩
    · obtain ⟨u, hum, hil⟩ := hU z (Finset.mem_sdiff.mpr ⟨hz, hzb⟩)
      exact ⟨u, Finset.mem_insert_of_mem hum, hil⟩
  have hcov := cover_bound hc
  have hins := Finset.card_insert_le (p - x) U
  have hdis : Set.PairwiseDisjoint (B : Set (Pt d)) (solo F Z) := by
    intro z hz w hw hne
    apply Finset.disjoint_left.mpr
    intro y hyz hyw
    exact hne (solo_unique (hb hw) (hb hz) hyw (Finset.mem_filter.mp hyz).1)
  have hA : A.card = ∑ z ∈ B, (solo F Z z).card :=
    Finset.card_biUnion hdis
  have hxA : x ∉ A := by
    intro h
    obtain ⟨z, hz, hzx⟩ := Finset.mem_biUnion.mp h
    have he := (Finset.mem_filter.mp hzx).2
    omega
  have hsub : insert x A ⊆ (F + Z) \ (F + T) := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · refine Finset.mem_sdiff.mpr ⟨hx, ?_⟩
      intro h
      obtain ⟨f, hf, z, hz, he⟩ := Finset.mem_add.mp h
      obtain ⟨hz', hn⟩ := Finset.mem_sdiff.mp hz
      exact hn (col_mem.mpr ⟨hz', row_mem.mpr ⟨f, hf, he⟩⟩)
    · obtain ⟨z, hz, hzy⟩ := Finset.mem_biUnion.mp hy
      have hr := (Finset.mem_filter.mp hzy).1
      refine Finset.mem_sdiff.mpr ⟨row_sub (hb hz) hr, ?_⟩
      intro h
      obtain ⟨f, hf, w, hw, he⟩ := Finset.mem_add.mp h
      obtain ⟨hw', hn⟩ := Finset.mem_sdiff.mp hw
      have he' := solo_unique (hb hz) hw' hzy (row_mem.mpr ⟨f, hf, he⟩)
      exact hn (he'.symm ▸ hz)
  have hsize := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hxA, hA,
    Finset.card_sdiff_of_subset (add_mono_right ht)] at hsize
  have hmono := Finset.card_le_card (add_mono_right (F := F) ht)
  have hfail := H.fail
  change (∑ z ∈ B, (solo F Z z).card) ≤ 4
  omega

private lemma exchange_sum {α β : Type*} [DecidableEq β]
    (S : Finset α) (T : Finset β) (B : α → Finset β)
    (w : α → β → ℕ) (hb : ∀ a ∈ S, B a ⊆ T) :
    (∑ a ∈ S, ∑ b ∈ B a, w a b) =
      ∑ b ∈ T, ∑ a ∈ S.filter (fun a => b ∈ B a), w a b := by
  classical
  calc
    _ = ∑ a ∈ S, ∑ b ∈ T, if b ∈ B a then w a b else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [← Finset.sum_filter]
      have he : T.filter (fun b => b ∈ B a) = B a := by
        ext b
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hb a ha h, h⟩⟩
      rw [he]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_filter]

private def charge (F Z : Finset (Pt d)) (z x : Pt d) : ℕ :=
  if 2 ≤ (solo F Z z).card then
    2 + (if (col F Z x).card = 1 then 2 else 0)
  else
    1 + (if (col F Z x).card = 1 then 3 else 0) +
      (if (col F Z x).card = 2 then 1 else 0)

private lemma charge_row (H : Core K F Z) {z : Pt d} (hz : z ∈ Z) :
    10 + 2 * ((solo F Z z).card - 1) +
        (if 2 ≤ (solo F Z z).card then 4 else 0) ≤
      ∑ x ∈ row F z, charge F Z z x := by
  have hr : (row F z).card = 6 := (row_card F z).trans H.six
  have hp := solo_pos H hz
  by_cases hh : 2 ≤ (solo F Z z).card
  · simp only [charge, if_pos hh, Finset.sum_add_distrib, ← Finset.sum_filter,
      Finset.sum_const, smul_eq_mul, hr]
    change 10 + 2 * ((solo F Z z).card - 1) + 4 ≤
      6 * 2 + (solo F Z z).card * 2
    omega
  · have hs : (solo F Z z).card = 1 := by omega
    obtain ⟨x, hx, hc⟩ := second_output H hz hs
    let D := (row F z).filter fun y => (col F Z y).card = 2
    have hd : 0 < D.card := Finset.card_pos.mpr
      ⟨x, Finset.mem_filter.mpr ⟨hx, hc⟩⟩
    simp only [charge, if_neg hh, Finset.sum_add_distrib, ← Finset.sum_filter,
      Finset.sum_const, smul_eq_mul, hr]
    change 10 + 2 * ((solo F Z z).card - 1) + 0 ≤
      6 * 1 + (solo F Z z).card * 3 + D.card * 1
    omega

private lemma charge_col (H : Core K F Z) {x : Pt d} (hx : x ∈ F + Z) :
    (∑ z ∈ col F Z x, charge F Z z x) ≤ 4 := by
  have hp := Finset.card_pos.mpr (col_nonempty hx)
  by_cases hone : (col F Z x).card = 1
  · calc
      _ ≤ ∑ _z ∈ col F Z x, 4 := by
        apply Finset.sum_le_sum
        intro z hz
        unfold charge
        split <;> simp [hone]
      _ = 4 := by simp [hone]
  by_cases htwo : (col F Z x).card = 2
  · calc
      _ ≤ ∑ _z ∈ col F Z x, 2 := by
        apply Finset.sum_le_sum
        intro z hz
        unfold charge
        split <;> simp [htwo]
      _ = 4 := by simp [htwo]
  calc
    _ ≤ ∑ z ∈ col F Z x, (solo F Z z).card := by
      apply Finset.sum_le_sum
      intro z hz
      have hpos := solo_pos H (col_mem.mp hz).1
      simp only [charge, if_neg hone, if_neg htwo, Nat.add_zero]
      split <;> omega
    _ ≤ 4 := deletion_bound H hx (by omega)

private lemma charge_total (H : Core K F Z) :
    10 * Z.card + 2 * excess F Z + 4 * (heavy F Z).card ≤
      4 * (F + Z).card := by
  have hlow := Finset.sum_le_sum (s := Z) (fun z hz => charge_row H hz)
  have hhigh := Finset.sum_le_sum (s := F + Z) (fun x hx => charge_col H hx)
  have he := exchange_sum Z (F + Z) (row F) (charge F Z)
    (fun _ hz => row_sub hz)
  have hmid :
      (∑ z ∈ Z, ∑ x ∈ row F z, charge F Z z x) =
        ∑ x ∈ F + Z, ∑ z ∈ col F Z x, charge F Z z x := he
  rw [hmid] at hlow
  have ht := hlow.trans hhigh
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
    Finset.sum_const, smul_eq_mul] at ht
  rw [Nat.mul_comm 10 Z.card, Nat.mul_comm 4 (heavy F Z).card,
    Nat.mul_comm 4 (F + Z).card]
  exact ht

private lemma excess_heavy (F Z : Finset (Pt d)) :
    (heavy F Z).card ≤ excess F Z := by
  calc
    _ = ∑ _z ∈ heavy F Z, 1 := by simp
    _ = ∑ z ∈ Z, if 2 ≤ (solo F Z z).card then 1 else 0 := by
      simp only [heavy, Finset.sum_filter]
    _ ≤ excess F Z := by
      apply Finset.sum_le_sum
      intro z hz
      split <;> omega

private lemma numerical_bounds (hSt : StehlikTauCritical) (H : Core K F Z) :
    Z.card ≤ 41 ∧ lights K Z ≤ 21 ∧ 3 * Z.card + excess F Z ≤ 138 := by
  have h1 := stehlik_bound hSt H
  have h2 := grouping_bound H
  have h3 := charge_total H
  have h4 := excess_heavy F Z
  have h5 := H.fail
  omega

private lemma linear_rows (H : Core K F Z) {z w : Pt d} (hne : z ≠ w) :
    (row F z ∩ row F w).card ≤ 1 := by
  classical
  by_cases h : (row F z ∩ row F w).Nonempty
  · obtain ⟨x, hx⟩ := h
    obtain ⟨hxz, hxw⟩ := Finset.mem_inter.mp hx
    obtain ⟨a, ha, hae⟩ := row_mem.mp hxz
    obtain ⟨b, hb, hbe⟩ := row_mem.mp hxw
    have hab : a ≠ b := by
      intro he
      subst b
      exact hne (add_left_cancel (hae.trans hbe.symm))
    have hsub : row F z ∩ row F w ⊆ {x} := by
      intro y hy
      obtain ⟨hyz, hyw⟩ := Finset.mem_inter.mp hy
      obtain ⟨c, hc, hce⟩ := row_mem.mp hyz
      obtain ⟨e, he, hee⟩ := row_mem.mp hyw
      have hd : a - b = c - e := by
        calc
          a - b = (a + z) - (b + w) + (w - z) := by abel
          _ = (c + z) - (e + w) + (w - z) := by
            rw [hae, hbe, hce, hee, sub_self, sub_self]
          _ = c - e := by abel
      have hac := (H.diff a ha b hb c hc e he hab hd).1
      rw [Finset.mem_singleton, ← hce, ← hae, hac]
    simpa using Finset.card_le_card hsub
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp

private def near (F Z : Finset (Pt d)) (z : Pt d) :=
  Z.filter fun w => (row F z ∩ row F w).Nonempty

private lemma near_lower (H : Core K F Z) {z : Pt d} (hz : z ∈ Z) :
    6 ≤ (solo F Z z).card - 1 + (near F Z z).card := by
  classical
  let B := (near F Z z).erase z
  have hself : z ∈ near F Z z := by
    obtain ⟨f, hf⟩ := Finset.card_pos.mp (show 0 < F.card by rw [H.six]; decide)
    have h : f + z ∈ row F z := row_mem.mpr ⟨f, hf, rfl⟩
    exact Finset.mem_filter.mpr ⟨hz, _, Finset.mem_inter.mpr ⟨h, h⟩⟩
  have hsub : row F z ⊆ solo F Z z ∪
      B.biUnion (fun w => row F z ∩ row F w) := by
    intro x hx
    by_cases hs : (col F Z x).card = 1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hs⟩)
    have hw : ∃ w ∈ col F Z x, w ≠ z := by
      by_contra! hn
      apply hs
      apply Finset.card_eq_one.mpr
      refine ⟨z, ?_⟩
      ext w
      rw [Finset.mem_singleton]
      constructor
      · exact hn w
      · intro he
        rw [he]
        exact col_mem.mpr ⟨hz, hx⟩
    obtain ⟨w, hw, hne⟩ := hw
    obtain ⟨hwz, hwr⟩ := col_mem.mp hw
    have hi := Finset.mem_inter.mpr ⟨hx, hwr⟩
    have hwb : w ∈ B := Finset.mem_erase.mpr
      ⟨hne, Finset.mem_filter.mpr ⟨hwz, x, hi⟩⟩
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, hwb, hi⟩)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (solo F Z z)
    (B.biUnion (fun w => row F z ∩ row F w))
  have h3 : (B.biUnion (fun w => row F z ∩ row F w)).card ≤ B.card := by
    calc
      _ ≤ ∑ w ∈ B, (row F z ∩ row F w).card := Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ B, 1 := by
        apply Finset.sum_le_sum
        intro w hw
        exact linear_rows H (Finset.mem_erase.mp hw).1.symm
      _ = B.card := by simp
  have h4 : B.card = (near F Z z).card - 1 := Finset.card_erase_of_mem hself
  have h5 := Finset.card_pos.mpr (show (near F Z z).Nonempty from ⟨z, hself⟩)
  have h6 := solo_pos H hz
  rw [row_card, H.six] at h1
  omega

private inductive Trip (F Z : Finset (Pt d)) (c : Pt d → ZMod 6) :
    ℕ → Pt d → Pt d → ZMod 6 → Prop
  | start {x : Pt d} (hx : x ∈ Z) : Trip F Z c 0 x x 0
  | step {n : ℕ} {x y : Pt d} {a : ZMod 6}
      (p : Trip F Z c n x y a) {z f g : Pt d}
      (hz : z ∈ Z) (hf : f ∈ F) (hg : g ∈ F)
      (he : f + y = g + z) :
      Trip F Z c (n + 1) x z (a + (c f - c g))

variable {c : (Fin d → ℝ) → ZMod 6} {n k : ℕ}
  {x y z : Fin d → ℝ} {a b : ZMod 6}

private lemma trip_first (p : Trip F Z c n x y a) : x ∈ Z := by
  induction p with
  | start hx => exact hx
  | step _ _ _ _ _ ih => exact ih

private lemma trip_last (p : Trip F Z c n x y a) : y ∈ Z := by
  cases p with
  | start hx => exact hx
  | step _ hz _ _ _ => exact hz

private lemma trip_append (p : Trip F Z c n x y a) (q : Trip F Z c k y z b) :
    Trip F Z c (n + k) x z (a + b) := by
  revert p
  induction q with
  | start _ =>
    intro p
    simpa using p
  | step q hz hf hg he ih =>
    intro p
    rw [← Nat.add_assoc, ← add_assoc]
    exact Trip.step (ih p) hz hf hg he

private lemma trip_reverse (p : Trip F Z c n x y a) :
    Trip F Z c n y x (-a) := by
  induction p with
  | start hx => simpa using (Trip.start (F := F) (c := c) hx)
  | @step n x y a p z f g hz hf hg he ih =>
    have q : Trip F Z c 1 z y (c g - c f) := by
      simpa using (Trip.step (Trip.start (F := F) (c := c) hz)
        (trip_last p) hg hf he.symm)
    have h := trip_append q ih
    rw [Nat.add_comm, show c g - c f + -a = -(a + (c f - c g)) by abel] at h
    exact h

private lemma trip_one (c : Pt d → ZMod 6)
    (hx : x ∈ Z) (hy : y ∈ Z) (h : (row F x ∩ row F y).Nonempty) :
    ∃ a, Trip F Z c 1 x y a := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨hux, huy⟩ := Finset.mem_inter.mp hu
  obtain ⟨f, hf, he⟩ := row_mem.mp hux
  obtain ⟨g, hg, he'⟩ := row_mem.mp huy
  exact ⟨_, Trip.step (Trip.start hx) hy hf hg (he.trans he'.symm)⟩

private lemma trip_sums (p : Trip F Z c n x y a) :
    ∃ f g : Fin n → Pt d,
      (∀ i, f i ∈ F) ∧ (∀ i, g i ∈ F) ∧
      (∑ i, (f i - g i)) = y - x ∧
      (∑ i, (c (f i) - c (g i))) = a := by
  induction p with
  | start hx =>
    refine ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_, ?_⟩
    · simp
    · simp
  | @step n x y a p z f g hz hf hg he ih =>
    obtain ⟨u, v, hu, hv, hsum, hc⟩ := ih
    refine ⟨Fin.cons f u, Fin.cons g v, ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hf
      · simpa using hu j
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hg
      · simpa using hv j
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hsum]
      calc
        f - g + (y - x) = (f + y) - g - x := by abel
        _ = z - x := by rw [he]; abel
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hc]
      abel

private lemma trip_short (hc : PreservesShortBalancedRelations F 23 c)
    (p : Trip F Z c n x x a) (hn : n ≤ 23) : a = 0 := by
  obtain ⟨f, g, hf, hg, hsum, hcolor⟩ := trip_sums p
  by_cases hzero : n = 0
  · subst n
    simpa using hcolor.symm
  rw [Finset.sum_sub_distrib, sub_self, sub_eq_zero] at hsum
  have h := hc.2 n (by omega) hn f g hf hg hsum
  rw [Finset.sum_sub_distrib, h, sub_self] at hcolor
  exact hcolor.symm

private lemma trip_indices (p : Trip F Z c n x y a) :
    ∃ v : ℕ → Pt d, ∃ b : ℕ → ZMod 6,
      v 0 = x ∧ v n = y ∧ b 0 = 0 ∧ b n = a ∧
      ∀ i j : ℕ, i ≤ j → j ≤ n →
        Trip F Z c (j - i) (v i) (v j) (b j - b i) := by
  induction p with
  | @start x hx =>
    refine ⟨fun _ => x, fun _ => 0, rfl, rfl, rfl, rfl, ?_⟩
    intro i j hij hj
    have hi : i = 0 := by omega
    have hj' : j = 0 := by omega
    subst i
    subst j
    simpa using (Trip.start (F := F) (c := c) hx)
  | @step n x y a p z f g hz hf hg he ih =>
    obtain ⟨v, b, hv0, hvn, hb0, hbn, hseg⟩ := ih
    let v' : ℕ → Pt d := fun i => if i = n + 1 then z else v i
    let b' : ℕ → ZMod 6 := fun i => if i = n + 1 then a + (c f - c g) else b i
    refine ⟨v', b', by simp [v', hv0], by simp [v'], by simp [b', hb0],
      by simp [b'], ?_⟩
    intro i j hij hj
    by_cases hj' : j = n + 1
    · subst j
      by_cases hi : i = n + 1
      · subst i
        simpa [v', b'] using (Trip.start (F := F) (c := c) hz)
      · have hin : i ≤ n := by omega
        have h := hseg i n hin le_rfl
        rw [hvn, hbn] at h
        have ht := Trip.step h hz hf hg he
        simp only [v', b', if_pos rfl, if_neg hi]
        rw [show n + 1 - i = n - i + 1 by omega,
          show a + (c f - c g) - b i = a - b i + (c f - c g) by abel]
        exact ht
    · have hi : i ≠ n + 1 := by omega
      simp only [v', b', if_neg hi, if_neg hj']
      exact hseg i j hij (by omega)

private lemma output_coloring (H : Core K F Z)
    (hc : PreservesShortBalancedRelations F 23 c)
    (hzero : ∀ n x a, Trip F Z c n x x a → a = 0) : False := by
  classical
  obtain ⟨z₀, hz₀⟩ := core_nonempty H
  let P := fun z : Pt d => ∃ a : ZMod 6, ∃ n, Trip F Z c n z₀ z a
  have hp : P z₀ := ⟨0, 0, Trip.start hz₀⟩
  have hs : ∀ z ∈ Z, ∀ w ∈ Z, ∀ x ∈ row F z, x ∈ row F w → P z → P w := by
    intro z hz w hw x hx hy h
    obtain ⟨a, n, p⟩ := h
    obtain ⟨f, hf, he⟩ := row_mem.mp hx
    obtain ⟨g, hg, he'⟩ := row_mem.mp hy
    exact ⟨_, _, Trip.step p hw hf hg (he.trans he'.symm)⟩
  have hall : ∀ z ∈ Z, ∃ a : ZMod 6, ∃ n, Trip F Z c n z₀ z a :=
    spread H P hz₀ hp hs
  choose! b hb using hall
  have heq : ∀ z ∈ Z, ∀ w ∈ Z, ∀ f ∈ F, ∀ g ∈ F,
      f + z = g + w → b z + c f = b w + c g := by
    intro z hz w hw f hf g hg he
    obtain ⟨n, p⟩ := hb z hz
    obtain ⟨k, q⟩ := hb w hw
    have ha := hzero _ _ _ (trip_append (Trip.step p hw hf hg he) (trip_reverse q))
    apply sub_eq_zero.mp
    rw [show b z + c f - (b w + c g) =
      b z + (c f - c g) + -(b w) by abel]
    exact ha
  have hpaint : ∀ x : Pt d, ∃ r : ZMod 6, ∀ f ∈ F, ∀ z ∈ Z,
      f + z = x → r = b z + c f := by
    intro x
    by_cases hx : x ∈ F + Z
    · obtain ⟨g, hg, w, hw, he⟩ := Finset.mem_add.mp hx
      refine ⟨b w + c g, ?_⟩
      intro f hf z hz he'
      exact heq w hw z hz g hg f hf (he.trans he'.symm)
    · refine ⟨0, ?_⟩
      intro f hf z hz he
      exact (hx (Finset.mem_add.mpr ⟨f, hf, z, hz, he⟩)).elim
  choose paint hpaint' using hpaint
  let X := fun r : ZMod 6 => (F + Z).filter fun x => paint x = r
  have hbound : ∀ r : ZMod 6, lights K Z ≤ (X r).card := by
    intro r
    apply output_cover H (Finset.Subset.refl Z)
    intro z hz
    obtain ⟨f, hf, hcf⟩ := hc.1.2.2 (show r - b z ∈ (Set.univ : Set (ZMod 6)) by simp)
    have hrow : f + z ∈ row F z := row_mem.mpr ⟨f, hf, rfl⟩
    refine ⟨f + z, Finset.mem_filter.mpr ⟨row_sub hz hrow, ?_⟩, hrow⟩
    rw [hpaint' _ f hf z hz rfl, hcf]
    abel
  have hsum : (∑ r : ZMod 6, (X r).card) = (F + Z).card := by
    calc
      _ = ∑ r : ZMod 6, ∑ x ∈ F + Z, if paint x = r then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro r _
        rw [← Finset.sum_filter]
        simp [X]
      _ = _ := by
        rw [Finset.sum_comm]
        simp
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod 6)))
    (fun r _ => hbound r)
  rw [hsum, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at h
  exact (Nat.not_le_of_gt H.fail) h

private lemma three_close (S : Finset ℕ) (n : ℕ) (hn : 7 ≤ n)
    (hr : ∀ i ∈ S, i < n)
    (hc : ∀ i ∈ S, ∀ j ∈ S, i < j → j ≤ i + 2 ∨ i + n ≤ j + 2) :
    S.card ≤ 3 := by
  classical
  by_cases hne : S.Nonempty
  · let a := S.min' hne
    have ha : a ∈ S := S.min'_mem hne
    have hmin : ∀ i ∈ S, a ≤ i := fun i hi => S.min'_le i hi
    have hthree : ∀ x y z : ℕ, S ⊆ {x, y, z} → S.card ≤ 3 := by
      intro x y z h
      have h1 := Finset.card_le_card h
      have h2 := Finset.card_insert_le x ({y, z} : Finset ℕ)
      have h3 := Finset.card_insert_le y ({z} : Finset ℕ)
      rw [Finset.card_singleton] at h3
      omega
    by_cases h2 : a + 2 ∈ S
    · apply hthree a (a + 1) (a + 2)
      intro i hi
      have hmi := hmin i hi
      have hri := hr i hi
      by_cases hi' : i ≤ a + 2
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have hclose := hc (a + 2) h2 i hi (by omega)
      have hclose' := hc a ha i hi (by omega)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    by_cases h1 : a + 1 ∈ S
    · apply hthree a (a + 1) (a + n - 1)
      intro i hi
      have hmi := hmin i hi
      have hri := hr i hi
      have hne2 : i ≠ a + 2 := fun he => h2 (he ▸ hi)
      by_cases hi' : i ≤ a + 1
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have hclose := hc (a + 1) h1 i hi (by omega)
      have hclose' := hc a ha i hi (by omega)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    apply hthree a (a + n - 2) (a + n - 1)
    intro i hi
    have hmi := hmin i hi
    have hri := hr i hi
    have hne1 : i ≠ a + 1 := fun he => h1 (he ▸ hi)
    have hne2 : i ≠ a + 2 := fun he => h2 (he ▸ hi)
    by_cases he : a = i
    · simp [he]
    have hclose := hc a ha i hi (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

private lemma no_shortcut
    {v : ℕ → Pt d} {b : ℕ → ZMod 6}
    (hv : v 0 = v n) (hb : b 0 = 0) (hbn : b n ≠ 0)
    (hseg : ∀ i j : ℕ, i ≤ j → j ≤ n →
      Trip F Z c (j - i) (v i) (v j) (b j - b i))
    (hmin : ∀ l : ℕ, l < n → ∀ x a, Trip F Z c l x x a → a = 0)
    {i j k : ℕ} (hij : i < j) (hj : j ≤ n)
    (hk : k < j - i) (hkn : j - i + k < n)
    {a : ZMod 6} (q : Trip F Z c k (v i) (v j) a) : False := by
  have p := hseg i j hij.le hj
  have h1 := hmin _ hkn _ _ (trip_append p (trip_reverse q))
  have h2 : b j - b i = a := by
    apply sub_eq_zero.mp
    rw [sub_eq_add_neg]
    exact h1
  have p₀ := hseg 0 i (Nat.zero_le _) (by omega)
  have p₁ := hseg j n hj le_rfl
  have p₂ := trip_append (trip_append p₀ q) p₁
  rw [← hv] at p₂
  have h3 := hmin _ (by omega) _ _ p₂
  rw [hb, ← h2] at h3
  apply hbn
  calc
    b n = b i - 0 + (b j - b i) + (b n - b j) := by abel
    _ = 0 := h3

private lemma cycle_count (H : Core K F Z)
    {v : ℕ → Pt d} {b : ℕ → ZMod 6}
    (hn : 7 ≤ n)
    (hv : v 0 = v n) (hb : b 0 = 0) (hbn : b n ≠ 0)
    (hseg : ∀ i j : ℕ, i ≤ j → j ≤ n →
      Trip F Z c (j - i) (v i) (v j) (b j - b i))
    (hmin : ∀ l : ℕ, l < n → ∀ x a, Trip F Z c l x x a → a = 0) :
    6 * n ≤ 3 * Z.card + excess F Z := by
  classical
  let S := Finset.range n
  have hmem : ∀ i ∈ S, v i ∈ Z := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    exact trip_first (hseg i i le_rfl hi'.le)
  have hne : ∀ i ∈ S, ∀ j ∈ S, i < j → v i ≠ v j := by
    intro i hi j hj hij he
    have hj' := Finset.mem_range.mp hj
    have q : Trip F Z c 0 (v i) (v j) 0 := by
      rw [← he]
      exact Trip.start (hmem i hi)
    exact no_shortcut hv hb hbn hseg hmin hij hj'.le (by omega) (by omega) q
  have hinj : Set.InjOn v (S : Set ℕ) := by
    intro i hi j hj he
    rcases lt_trichotomy i j with h | h | h
    · exact (hne i hi j hj h he).elim
    · exact h
    · exact (hne j hj i hi h he.symm).elim
  let B : ℕ → Finset (Pt d) := fun i => near F Z (v i)
  have hB : ∀ i ∈ S, B i ⊆ Z := fun _ _ => Finset.filter_subset _ _
  have hupper : ∀ y ∈ Z, (S.filter fun i => y ∈ B i).card ≤ 3 := by
    intro y hy
    apply three_close _ n hn
    · intro i hi
      exact Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    intro i hi j hj hij
    obtain ⟨hiS, hiy⟩ := Finset.mem_filter.mp hi
    obtain ⟨hjS, hjy⟩ := Finset.mem_filter.mp hj
    have hj' := Finset.mem_range.mp hjS
    have hi' := hmem i hiS
    have hj'' := hmem j hjS
    obtain ⟨a, p⟩ := trip_one c hi' hy (Finset.mem_filter.mp hiy).2
    obtain ⟨a', q⟩ := trip_one c hj'' hy (Finset.mem_filter.mp hjy).2
    have r := trip_append p (trip_reverse q)
    by_contra! h
    exact no_shortcut hv hb hbn hseg hmin hij hj'.le (by omega) (by omega) r
  have hcount : (∑ i ∈ S, (B i).card) ≤ 3 * Z.card := by
    have he := exchange_sum S Z B (fun _ _ => 1) hB
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at he
    rw [he]
    calc
      _ ≤ ∑ _y ∈ Z, 3 := Finset.sum_le_sum hupper
      _ = 3 * Z.card := by simp [Nat.mul_comm]
  have hex : (∑ i ∈ S, ((solo F Z (v i)).card - 1)) ≤ excess F Z := by
    let f := fun z : Pt d => (solo F Z z).card - 1
    have hsub : S.image v ⊆ Z := by
      intro z hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      exact hmem i hi
    calc
      _ = ∑ z ∈ S.image v, f z := (Finset.sum_image hinj).symm
      _ ≤ ∑ z ∈ Z, f z := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro z hz hn'
        exact Nat.zero_le _
      _ = excess F Z := rfl
  have hlower :
      (∑ _i ∈ S, 6) ≤
        ∑ i ∈ S, ((solo F Z (v i)).card - 1 + (B i).card) := by
    apply Finset.sum_le_sum
    intro i hi
    exact near_lower H (hmem i hi)
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hlower
  have hcard : S.card = n := Finset.card_range n
  omega

private lemma short_contradiction (hSt : StehlikTauCritical) (H : Core K F Z)
    (hc : PreservesShortBalancedRelations F 23 c) : False := by
  classical
  let Bad := fun n : ℕ => ∃ x : Pt d, ∃ a : ZMod 6, Trip F Z c n x x a ∧ a ≠ 0
  have hex : ∃ n, Bad n := by
    by_contra hn
    apply output_coloring H hc
    intro n x a p
    by_contra ha
    exact hn ⟨n, x, a, p, ha⟩
  let l := Nat.find hex
  have hbad : Bad l := Nat.find_spec hex
  obtain ⟨x, a, p, ha⟩ := hbad
  have hmin : ∀ k : ℕ, k < l → ∀ x a, Trip F Z c k x x a → a = 0 := by
    intro k hk y b q
    by_contra hb
    have hle : l ≤ k := Nat.find_min' hex ⟨y, b, q, hb⟩
    omega
  have hl : 24 ≤ l := by
    by_contra! h
    exact ha (trip_short hc p (by omega))
  obtain ⟨v, b, hv0, hvl, hb0, hbl, hseg⟩ := trip_indices p
  have hv : v 0 = v l := hv0.trans hvl.symm
  have hb : b l ≠ 0 := by rwa [hbl]
  have hcount := cycle_count H (by omega : 7 ≤ l) hv hb0 hb hseg hmin
  have hbound := (numerical_bounds hSt H).2.2
  omega

end

/-- **Theorem 1.4(d)(i) (size reduction):** Any failure with distinct differences occurs on a
subfamily `Z ⊆ Y` of size `≤ 41` requiring `≤ 21` lights. -/
theorem theorem_1_4_d_i_reduction_proof
    (hHY : HenningYeoLinear4Uniform) (hSt : StehlikTauCritical)
    {d : ℕ} (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {Y F : Finset (Fin d → ℝ)}
    (hY : (Y : Set (Fin d → ℝ)) ⊆ frontier K)
    (hF : (F : Set (Fin d → ℝ)) ⊆ interior K)
    (hcard : F.card = 6) (hrefl : SatisfiesReflection K F)
    (hdist : HasDistinctNonzeroDiffs F)
    (hfail : (F + Y).card < 6 * minLights K (Y : Set (Fin d → ℝ))) :
    ∃ Z : Finset (Fin d → ℝ), Z ⊆ Y ∧
      (F + Z).card < 6 * minLights K (Z : Set (Fin d → ℝ)) ∧
      Z.card ≤ 41 ∧ minLights K (Z : Set (Fin d → ℝ)) ≤ 21 := by
  obtain ⟨Z, hz, H⟩ := choose_core hK hY hcard hrefl hdist hfail
  obtain ⟨hn, hm, _⟩ := numerical_bounds hSt H
  exact ⟨Z, hz, H.fail, hn, hm⟩

/-- **Theorem 1.4(d)(i) (length-23 criterion):** A bijection `c : F → ZMod 6` preserving all
balanced relations of length `≤ 23` forces `|F + Y| ≥ 6 m(Y)`. -/
theorem theorem_1_4_d_i_proof
    (hHY : HenningYeoLinear4Uniform) (hSt : StehlikTauCritical)
    {d : ℕ} (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {Y F : Finset (Fin d → ℝ)}
    (hY : (Y : Set (Fin d → ℝ)) ⊆ frontier K)
    (hF : (F : Set (Fin d → ℝ)) ⊆ interior K)
    (hcard : F.card = 6) (hrefl : SatisfiesReflection K F)
    (hdist : HasDistinctNonzeroDiffs F)
    (hshort : ∃ c : (Fin d → ℝ) → ZMod 6, PreservesShortBalancedRelations F 23 c) :
    6 * minLights K (Y : Set (Fin d → ℝ)) ≤ (F + Y).card := by
  by_contra! hfail
  obtain ⟨Z, _, H⟩ := choose_core hK hY hcard hrefl hdist hfail
  obtain ⟨c, hc⟩ := hshort
  exact short_contradiction hSt H hc

end LatticeVolumesIllumination.Sec6
