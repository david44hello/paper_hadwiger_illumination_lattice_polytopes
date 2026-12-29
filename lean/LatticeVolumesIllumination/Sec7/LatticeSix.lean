-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LatticeVolumesIllumination.Sec3.VolumesDAndIllum
public import LatticeVolumesIllumination.Sec4.CosetStrict
public import LatticeVolumesIllumination.Sec5.Rank4Tile
public import LatticeVolumesIllumination.Sec5.BalancedNontile
public import LatticeVolumesIllumination.Sec7.Prop48Eight
public import LatticeVolumesIllumination.Sec7.Prop17Three
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-!
# Section 7.3: Six-Point Lattice Sections, Rigidity, and Obstructions (Theorem 1.5)

Proves `theorem_1_5_a_proof`, `theorem_1_5_b_cs_proof`, `theorem_1_5_b_nonsym_proof`, and
`theorem_1_5_c_proof`.
-/

open MeasureTheory Set Finset
open scoped Pointwise ENNReal Classical

@[expose] public section

namespace LatticeVolumesIllumination.Sec7

private abbrev Pt (d : ℕ) := Fin d → ℝ

section Elementary

variable {d : ℕ} {K : Set (Fin d → ℝ)}

private lemma lights_le {X : Set (Pt d)} {U : Finset (Pt d)}
    (h : IlluminatesSet K U X) : minLights K X ≤ U.card := by
  unfold minLights
  apply Nat.sInf_le
  exact ⟨U, le_rfl, h⟩

private lemma lights_empty : minLights K (∅ : Set (Pt d)) = 0 := by
  apply le_antisymm _ (Nat.zero_le _)
  have h : IlluminatesSet K (∅ : Finset (Pt d)) (∅ : Set (Pt d)) := by
    intro x hx
    exact False.elim hx
  exact lights_le h

private lemma light_to_interior {x w : Pt d} (hx : x ∈ frontier K)
    (hw : w ∈ interior K) : Illuminates K (w - x) x := by
  refine ⟨sub_ne_zero.mpr ?_, 1, zero_lt_one, ?_⟩
  · intro h
    exact hx.2 (h ▸ hw)
  · simpa using hw

private lemma optimal_lights (hK : IsConvexBody K)
    {X : Set (Pt d)} (hX : X.Finite) (hbd : X ⊆ frontier K) :
    ∃ U : Finset (Pt d), U.card ≤ minLights K X ∧ IlluminatesSet K U X := by
  obtain ⟨w, hw⟩ := hK.2.2
  let V := hX.toFinset.image (fun x => w - x)
  have hV : IlluminatesSet K V X := by
    intro x hx
    exact ⟨w - x, Finset.mem_image.mpr ⟨x, by simpa using hx, rfl⟩,
      light_to_interior (hbd hx) hw⟩
  have hne : {n : ℕ | ∃ U : Finset (Pt d), U.card ≤ n ∧ IlluminatesSet K U X}.Nonempty :=
    ⟨V.card, V, le_rfl, hV⟩
  exact Nat.sInf_mem hne

private lemma lights_mono (hK : IsConvexBody K)
    {X Y : Set (Pt d)} (hXY : X ⊆ Y) (hY : Y.Finite) (hbd : Y ⊆ frontier K) :
    minLights K X ≤ minLights K Y := by
  obtain ⟨U, hu, hc⟩ := optimal_lights hK hY hbd
  exact (lights_le (U := U) (fun x hx => hc x (hXY hx))).trans hu

private lemma lights_subadd (hK : IsConvexBody K)
    {X A B : Set (Pt d)} (hX : X ⊆ A ∪ B)
    (hA : A.Finite) (hB : B.Finite)
    (ha : A ⊆ frontier K) (hb : B ⊆ frontier K) :
    minLights K X ≤ minLights K A + minLights K B := by
  obtain ⟨U, hu, hU⟩ := optimal_lights hK hA ha
  obtain ⟨V, hv, hV⟩ := optimal_lights hK hB hb
  have hc : IlluminatesSet K (U ∪ V) X := by
    intro x hx
    rcases hX hx with hx | hx
    · obtain ⟨u, hmem, hl⟩ := hU x hx
      exact ⟨u, Finset.mem_union_left _ hmem, hl⟩
    · obtain ⟨u, hmem, hl⟩ := hV x hx
      exact ⟨u, Finset.mem_union_right _ hmem, hl⟩
  exact (lights_le hc).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hu hv))

private lemma lights_cover (hK : IsConvexBody K)
    {ι : Type*} (D : Finset ι) (B : ι → Finset (Pt d))
    {X : Finset (Pt d)} (hcover : ∀ x ∈ X, ∃ i ∈ D, x ∈ B i)
    (hbd : ∀ i ∈ D, (B i : Set (Pt d)) ⊆ frontier K) :
    minLights K (X : Set (Pt d)) ≤ ∑ i ∈ D, minLights K (B i : Set (Pt d)) := by
  have hex : ∀ i ∈ D, ∃ U : Finset (Pt d),
      U.card ≤ minLights K (B i : Set (Pt d)) ∧
      IlluminatesSet K U (B i : Set (Pt d)) := by
    intro i hi
    exact optimal_lights hK (Finset.finite_toSet _) (hbd i hi)
  choose! U hU hcov using hex
  have hc : IlluminatesSet K (D.biUnion U) (X : Set (Pt d)) := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := hcover x hx
    obtain ⟨u, hu, hl⟩ := hcov i hi x hxi
    exact ⟨u, Finset.mem_biUnion.mpr ⟨i, hi, hu⟩, hl⟩
  exact (lights_le hc).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum hU))

private lemma lights_ne_empty {X : Finset (Pt d)}
    (h : 0 < minLights K (X : Set (Pt d))) : X.Nonempty := by
  by_contra hn
  have he := Finset.not_nonempty_iff_eq_empty.mp hn
  subst X
  simpa [lights_empty] using h

private lemma boundary_mem (hK : IsConvexBody K) {x : Pt d}
    (hx : x ∈ frontier K) : x ∈ K := by
  have h := hx.1
  rwa [hK.2.1.isClosed.closure_eq] at h

private lemma interior_mix (hK : IsConvexBody K)
    {x y : Pt d} (hx : x ∈ interior K) (hy : y ∈ K)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • x + b • y ∈ interior K := by
  let f : Pt d → Pt d := fun z => a⁻¹ • (z - b • y)
  have hf : Continuous f := by
    unfold f
    fun_prop
  refine mem_interior_iff_mem_nhds.mpr ?_
  apply Filter.mem_of_superset
    ((isOpen_interior.preimage hf).mem_nhds
      (show a • x + b • y ∈ f ⁻¹' interior K from ?_))
  · intro z hz
    change a⁻¹ • (z - b • y) ∈ interior K at hz
    have hm := hK.1 (interior_subset hz) hy ha.le hb hab
    simpa [smul_inv_smul₀ ha.ne'] using hm
  · change a⁻¹ • (a • x + b • y - b • y) ∈ interior K
    simpa [inv_smul_smul₀ ha.ne'] using hx

private lemma half_interior (hK : IsConvexBody K)
    {x y : Pt d} (hx : x ∈ interior K) (hy : y ∈ K) :
    (2 : ℝ)⁻¹ • (x + y) ∈ interior K := by
  rw [smul_add]
  exact interior_mix hK hx hy (by norm_num) (by norm_num) (by norm_num)

private lemma reflection_of_cs (hcs : IsCentrallySymmetric K)
    {F : Finset (Pt d)} (hF : (F : Set (Pt d)) ⊆ interior K) :
    SatisfiesReflection K F := by
  obtain ⟨o, ho⟩ := hcs
  refine ⟨(2 : ℝ) • o, ?_⟩
  intro f hf
  let g : Pt d → Pt d := fun x => (2 : ℝ) • o - x
  have hg : Continuous g := continuous_const.sub continuous_id
  have hin : g ((2 : ℝ) • o - f) ∈ interior K := by
    simpa [g] using hF hf
  refine mem_interior_iff_mem_nhds.mpr ?_
  apply Filter.mem_of_superset ((isOpen_interior.preimage hg).mem_nhds hin)
  intro x hx
  exact (ho x).mp (interior_subset hx)

private lemma section_inside {Λ : AddSubgroup (Pt d)}
    {t : Pt d} {F : Finset (Pt d)}
    (hF : (F : Set (Pt d)) = openSection (interior K) Λ t) :
    (F : Set (Pt d)) ⊆ interior K := by
  rw [hF]
  exact fun _ hx => hx.1

private lemma diff_mem {X : Set (Pt d)} {x y : Pt d}
    (hx : x ∈ X) (hy : y ∈ X) : x - y ∈ diffGroup X := by
  exact AddSubgroup.subset_closure ⟨x, hx, y, hy, rfl⟩

private lemma diff_le {X : Set (Pt d)} {H : AddSubgroup (Pt d)}
    (h : ∀ x ∈ X, ∀ y ∈ X, x - y ∈ H) : diffGroup X ≤ H := by
  unfold diffGroup
  rw [AddSubgroup.closure_le]
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact h x hx y hy

private lemma diff_le_coset {X : Set (Pt d)} {H : AddSubgroup (Pt d)}
    {t : Pt d} (h : ∀ x ∈ X, x - t ∈ H) : diffGroup X ≤ H := by
  apply diff_le
  intro x hx y hy
  simpa using H.sub_mem (h x hx) (h y hy)

private lemma affine_mono {X Y : Set (Pt d)} (h : X ⊆ Y) :
    affineDim X ≤ affineDim Y := by
  unfold affineDim
  exact Submodule.finrank_mono (vectorSpan_mono ℝ h)

private lemma affine_card {F : Finset (Pt d)} (hne : F.Nonempty) :
    affineDim (F : Set (Pt d)) + 1 ≤ F.card := by
  obtain ⟨p, hp⟩ := hne
  let T := (F.erase p).image (fun x => x - p)
  let W := Submodule.span ℝ (T : Set (Pt d))
  have hm : ∀ x ∈ F, x - p ∈ W := by
    intro x hx
    by_cases h : x = p
    · rw [h, sub_self]
      exact W.zero_mem
    · exact Submodule.subset_span
        (Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨h, hx⟩, rfl⟩)
  have hle : vectorSpan ℝ (F : Set (Pt d)) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, y, hy, rfl⟩
    change x - y ∈ W
    simpa using W.sub_mem (hm x hx) (hm y hy)
  have hdim : affineDim (F : Set (Pt d)) ≤ T.card := by
    apply (Submodule.finrank_mono hle).trans
    have ht : (T : Set (Pt d)).toFinset = T := by
      ext x
      simp
    have hb := finrank_span_le_card (R := ℝ) (T : Set (Pt d))
    rw [ht] at hb
    exact hb
  have hc : T.card ≤ (F.erase p).card := Finset.card_image_le
  rw [Finset.card_erase_of_mem hp] at hc
  have hp' := Finset.card_pos.mpr (show F.Nonempty from ⟨p, hp⟩)
  omega

private lemma affine_small {F : Finset (Pt d)} (hc : F.card ≤ 3) :
    affineDim (F : Set (Pt d)) ≤ 2 := by
  by_cases hn : F.Nonempty
  · have h := affine_card hn
    omega
  · have hsub : (F : Set (Pt d)) ⊆
        (({0} : Finset (Pt d)) : Set (Pt d)) := by
      intro x hx
      exact (hn ⟨x, hx⟩).elim
    have h := affine_mono hsub
    have h' := affine_card (F := ({0} : Finset (Pt d))) ⟨0, by simp⟩
    rw [Finset.card_singleton] at h'
    omega

end Elementary

section Lattice

variable {d r : ℕ} {K : Set (Fin d → ℝ)} {Λ : AddSubgroup (Fin d → ℝ)}

private lemma extend_vectors (hr : r ≤ d)
    (v : Fin r → Pt d) (hv : LinearIndependent ℝ v) :
    ∃ b : Module.Basis (Fin d) ℝ (Pt d),
      ∀ i : Fin r, b ⟨i.val, by omega⟩ = v i := by
  suffices h : ∀ n m : ℕ, m + n = d →
      ∀ w : Fin m → Pt d, LinearIndependent ℝ w →
      ∃ b : Module.Basis (Fin d) ℝ (Pt d),
        ∀ i : Fin m, ∀ h : i.val < d, b ⟨i.val, h⟩ = w i by
    obtain ⟨b, hb⟩ := h (d - r) r (by omega) v hv
    exact ⟨b, fun i => hb i _⟩
  intro n
  induction n with
  | zero =>
    intro m hm w hw
    simp only [Nat.add_zero] at hm
    subst m
    by_cases hd : d = 0
    · subst d
      exact ⟨Pi.basisFun ℝ (Fin 0), fun i _ => Fin.elim0 i⟩
    letI : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
    let b := basisOfLinearIndependentOfCardEqFinrank hw (by simp [Pt])
    refine ⟨b, ?_⟩
    intro i _
    change b i = w i
    simp [b]
  | succ n ih =>
    intro m hm w hw
    have hdim : Module.finrank ℝ (Submodule.span ℝ (Set.range w)) < d := by
      rw [finrank_span_eq_card hw]
      simp
      omega
    have hproper : Submodule.span ℝ (Set.range w) ≠ ⊤ := by
      intro he
      rw [he] at hdim
      simp [Pt] at hdim
    obtain ⟨x, hx⟩ : ∃ x : Pt d, x ∉ Submodule.span ℝ (Set.range w) := by
      by_contra! h
      exact hproper (eq_top_iff.mpr (fun x _ => h x))
    let w' : Fin (m + 1) → Pt d := Fin.snoc w x
    have hw' : LinearIndependent ℝ w' := by
      apply Fintype.linearIndependent_iff.mpr
      intro c hc
      rw [Fin.sum_univ_castSucc] at hc
      simp only [w', Fin.snoc_castSucc, Fin.snoc_last] at hc
      let W := Submodule.span ℝ (Set.range w)
      have hsum : (∑ i : Fin m, c i.castSucc • w i) ∈ W := by
        apply W.sum_mem
        intro i _
        exact W.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
      have hlast : c (Fin.last m) = 0 := by
        by_contra hne
        have hmem : c (Fin.last m) • x ∈ W := by
          rw [eq_neg_of_add_eq_zero_right hc]
          exact W.neg_mem hsum
        have ht := W.smul_mem (c (Fin.last m))⁻¹ hmem
        rw [inv_smul_smul₀ hne] at ht
        exact hx ht
      rw [hlast, zero_smul, add_zero] at hc
      have hz := Fintype.linearIndependent_iff.mp hw (fun i => c i.castSucc) hc
      intro i
      refine Fin.lastCases hlast (fun j => hz j) i
    obtain ⟨b, hb⟩ := ih (m + 1) (by omega) w' hw'
    refine ⟨b, ?_⟩
    intro i hi
    simpa [w'] using hb i.castSucc hi

private lemma lattice_basis (hr : r ≤ d) (hΛ : IsRankRLattice r Λ) :
    ∃ b : Module.Basis (Fin d) ℝ (Pt d),
      (Λ : Set (Pt d)) =
        (Submodule.span ℤ (Set.range
          (fun i : Fin r => b ⟨i.val, by omega⟩)) : Set (Pt d)) := by
  obtain ⟨v, hv, he⟩ := hΛ
  obtain ⟨b, hb⟩ := extend_vectors hr v hv
  refine ⟨b, ?_⟩
  have heq : (fun i : Fin r => b ⟨i.val, by omega⟩) = v := funext hb
  rw [heq, he]

private lemma lattice_coordinates (hr : r ≤ d)
    (b : Module.Basis (Fin d) ℝ (Pt d))
    (he : (Λ : Set (Pt d)) =
      (Submodule.span ℤ (Set.range
        (fun i : Fin r => b ⟨i.val, by omega⟩)) : Set (Pt d)))
    {x : Pt d} (hx : x ∈ Λ) (i : Fin d) :
    ∃ z : ℤ, b.repr x i = (z : ℝ) := by
  change x ∈ (Λ : Set (Pt d)) at hx
  rw [he] at hx
  change x ∈ Submodule.span ℤ (Set.range
    (fun j : Fin r => b ⟨j.val, by omega⟩)) at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    by_cases hij : (⟨j.val, by omega⟩ : Fin d) = i
    · exact ⟨1, by simp [hij]⟩
    · exact ⟨0, by simp [Finsupp.single_apply, hij]⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨a, ha⟩ := ihx
    obtain ⟨c, hc⟩ := ihy
    exact ⟨a + c, by simp [ha, hc]⟩
  | smul n x _ ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨n * a, ?_⟩
    rw [map_zsmul, Finsupp.smul_apply, ha, Int.cast_mul]
    exact zsmul_eq_mul _ _

private lemma lattice_window (hr : r ≤ d) (hΛ : IsRankRLattice r Λ)
    {L : Set (Pt d)} (hL : IsCompact L) :
    ∃ T : Finset (Pt d), ∀ x ∈ L, x ∈ Λ → x ∈ T := by
  obtain ⟨b, he⟩ := lattice_basis hr hΛ
  have hb : ∀ i : Fin d, ∃ B : Finset ℤ, ∀ x ∈ L, ∀ z : ℤ,
      b.repr x i = (z : ℝ) → z ∈ B := by
    intro i
    have hc : Continuous (fun x : Pt d => b.repr x i) :=
      (b.coord i).continuous_of_finiteDimensional
    obtain ⟨u, hu⟩ := (hL.image hc).bddAbove
    obtain ⟨l, hl⟩ := (hL.image hc).bddBelow
    refine ⟨Finset.Icc ⌊l⌋ ⌈u⌉, ?_⟩
    intro x hx z hz
    have hlu : l ≤ (z : ℝ) := by
      rw [← hz]
      exact hl ⟨x, hx, rfl⟩
    have huu : (z : ℝ) ≤ u := by
      rw [← hz]
      exact hu ⟨x, hx, rfl⟩
    apply Finset.mem_Icc.mpr
    constructor
    · exact_mod_cast (Int.floor_le l).trans hlu
    · exact_mod_cast huu.trans (Int.le_ceil u)
  choose B hB using hb
  let f : (∀ i, ↥(B i)) → Pt d :=
    fun z => ∑ i, ((z i).val : ℝ) • b i
  refine ⟨Finset.univ.image f, ?_⟩
  intro x hx hxl
  choose z hz using lattice_coordinates hr b he hxl
  let a : ∀ i, ↥(B i) := fun i => ⟨z i, hB i x hx (z i) (hz i)⟩
  refine Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ?_⟩
  change (∑ i, (z i : ℝ) • b i) = x
  simpa only [hz] using b.sum_repr x

private lemma section_facts (hr : r ≤ d) (hK : IsConvexBody K)
    (hΛ : IsRankRLattice r Λ) :
    (∀ t : Pt d, (openSection (interior K) Λ t).Finite) ∧
    (∀ t : Pt d, (openSection (interior K) Λ t).ncard ≤
      maxOpenSectionSize (interior K) Λ) ∧
    ∃ t : Pt d, ∃ F : Finset (Pt d),
      (F : Set (Pt d)) = openSection (interior K) Λ t ∧
      F.card = maxOpenSectionSize (interior K) Λ := by
  let L := (fun p : Pt d × Pt d => p.1 - p.2) '' (K ×ˢ K)
  have hL : IsCompact L :=
    (hK.2.1.prod hK.2.1).image (continuous_fst.sub continuous_snd)
  obtain ⟨T, hT⟩ := lattice_window hr hΛ hL
  have hbound : ∀ t : Pt d, (openSection (interior K) Λ t).Finite ∧
      (openSection (interior K) Λ t).ncard ≤ T.card := by
    intro t
    by_cases hn : (openSection (interior K) Λ t).Nonempty
    · obtain ⟨p, hp⟩ := hn
      have hsub : openSection (interior K) Λ t ⊆
          (T.image (fun x => x + p) : Set (Pt d)) := by
        intro x hx
        have hm : x - p ∈ Λ := by
          simpa using Λ.sub_mem hx.2 hp.2
        have hd : x - p ∈ L :=
          ⟨(x, p), ⟨interior_subset hx.1, interior_subset hp.1⟩, rfl⟩
        exact Finset.mem_image.mpr ⟨x - p, hT _ hd hm, sub_add_cancel _ _⟩
      refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
      have h := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      rw [Set.ncard_coe_finset] at h
      exact h.trans Finset.card_image_le
    · rw [Set.not_nonempty_iff_eq_empty.mp hn]
      simp
  let S := {k : ℕ | ∃ t : Pt d, (openSection (interior K) Λ t).ncard = k}
  have hS : S.Nonempty := ⟨_, 0, rfl⟩
  have hsb : BddAbove S := by
    refine ⟨T.card, ?_⟩
    rintro k ⟨t, rfl⟩
    exact (hbound t).2
  have hfinite : S.Finite := (Set.finite_Iic T.card).subset (by
    rintro k ⟨t, rfl⟩
    exact (hbound t).2)
  have hne : hfinite.toFinset.Nonempty := by
    obtain ⟨k, hk⟩ := hS
    exact ⟨k, by simpa using hk⟩
  obtain ⟨m, hmem, hmax⟩ := Finset.exists_max_image hfinite.toFinset id hne
  have hm : IsGreatest S m := by
    refine ⟨by simpa using hmem, ?_⟩
    intro k hk
    exact hmax k (by simpa using hk)
  have hme : maxOpenSectionSize (interior K) Λ = m := hm.csSup_eq
  refine ⟨fun t => (hbound t).1, ?_, ?_⟩
  · intro t
    exact le_csSup hsb (show (openSection (interior K) Λ t).ncard ∈ S from ⟨t, rfl⟩)
  · obtain ⟨t, ht⟩ := hm.1
    refine ⟨t, (hbound t).1.toFinset, Set.Finite.coe_toFinset _, ?_⟩
    rw [hme, ← ht, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]

private lemma section_card_le (hr : r ≤ d) (hK : IsConvexBody K)
    (hΛ : IsRankRLattice r Λ) {t : Pt d} {F : Finset (Pt d)}
    (hF : (F : Set (Pt d)) ⊆ openSection (interior K) Λ t) :
    F.card ≤ maxOpenSectionSize (interior K) Λ := by
  obtain ⟨hf, hb, _⟩ := section_facts hr hK hΛ
  have h := Set.ncard_le_ncard hF (hf t)
  rw [Set.ncard_coe_finset] at h
  exact h.trans (hb t)

private lemma span_sum_coefficients {R : Type} [CommRing R] [Module R (Pt d)]
    {n : ℕ} {v : Fin n → Pt d} {x : Pt d}
    (hx : x ∈ Submodule.span R (Set.range v)) :
    ∃ c : Fin n → R, (∑ i, c i • v i) = x := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact ⟨fun j => if i = j then 1 else 0, by simp⟩
  | zero => exact ⟨fun _ => 0, by simp⟩
  | add y z _ _ ihy ihz =>
    obtain ⟨a, ha⟩ := ihy
    obtain ⟨b, hb⟩ := ihz
    exact ⟨fun i => a i + b i, by
      simp only [add_smul, Finset.sum_add_distrib, ha, hb]⟩
  | smul k y _ ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨fun i => k * a i, ?_⟩
    simp only [mul_smul, ← Finset.smul_sum, ha]

private lemma residue_representatives {n : ℕ} {H : AddSubgroup (Pt d)}
    (hH : IsRankRLattice n H) :
    ∃ A : Finset (Pt d), A.card ≤ 2 ^ n ∧
      ∀ x ∈ H, ∃ a ∈ A, ∃ u ∈ H, x = a + (u + u) := by
  obtain ⟨v, _, he⟩ := hH
  let f : (Fin n → Fin 2) → Pt d :=
    fun c => ∑ i, ((c i).val : ℤ) • v i
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · exact Finset.card_image_le.trans (by simp)
  intro x hx
  have hv : ∀ i, v i ∈ H := by
    intro i
    change v i ∈ (H : Set (Pt d))
    rw [he]
    exact Submodule.subset_span (Set.mem_range_self i)
  change x ∈ (H : Set (Pt d)) at hx
  rw [he] at hx
  change x ∈ Submodule.span ℤ (Set.range v) at hx
  obtain ⟨c, hc⟩ := span_sum_coefficients hx
  let a : Fin n → Fin 2 := fun i =>
    ⟨(c i % 2).toNat, by
      have h1 := Int.emod_nonneg (c i) (by decide : (2 : ℤ) ≠ 0)
      have h2 := Int.emod_lt_of_pos (c i) (by decide : (0 : ℤ) < 2)
      omega⟩
  let u := ∑ i, (c i / 2) • v i
  have hu : u ∈ H := by
    apply H.sum_mem
    intro i _
    exact H.zsmul_mem (hv i) _
  refine ⟨f a, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩, u, hu, ?_⟩
  rw [← hc]
  unfold f u
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← add_smul, ← add_smul]
  congr 1
  have hp := Int.emod_nonneg (c i) (by decide : (2 : ℤ) ≠ 0)
  simp only [a, Int.toNat_of_nonneg hp]
  omega

private def HasWindow (G : AddSubgroup (Pt d)) : Prop :=
  ∀ L : Set (Pt d), IsCompact L →
    ∃ T : Finset (Pt d), ∀ x ∈ L, x ∈ G → x ∈ T

private lemma window_subgroup {G H : AddSubgroup (Pt d)}
    (hG : HasWindow G) (h : H ≤ G) : HasWindow H := by
  intro L hL
  obtain ⟨T, ht⟩ := hG L hL
  exact ⟨T, fun x hx hy => ht x hx (h hy)⟩

private lemma zspan_into {ι : Type*} {v : ι → Pt d}
    {G : AddSubgroup (Pt d)} (hv : ∀ i, v i ∈ G)
    {x : Pt d} (hx : x ∈ Submodule.span ℤ (Set.range v)) :
    x ∈ G := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact hv i
  | zero => exact G.zero_mem
  | add x y _ _ ha hb => exact G.add_mem ha hb
  | smul a x _ h => exact G.zsmul_mem h a

private lemma generators_mem {ι : Type*} {G : AddSubgroup (Pt d)}
    {v : ι → Pt d}
    (he : (G : Set (Pt d)) =
      (Submodule.span ℤ (Set.range v) : Set (Pt d))) :
    ∀ i, v i ∈ G := by
  intro i
  change v i ∈ (G : Set (Pt d))
  rw [he]
  exact Submodule.subset_span (Set.mem_range_self i)

private lemma real_span_generators {ι : Type*} {G : AddSubgroup (Pt d)}
    {v : ι → Pt d}
    (he : (G : Set (Pt d)) =
      (Submodule.span ℤ (Set.range v) : Set (Pt d))) :
    Submodule.span ℝ (G : Set (Pt d)) = Submodule.span ℝ (Set.range v) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro x hx
    rw [he] at hx
    let W := Submodule.span ℝ (Set.range v)
    have hm : ∀ i, v i ∈ W.toAddSubgroup :=
      fun i => Submodule.subset_span (Set.mem_range_self i)
    exact zspan_into hm hx
  · apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact generators_mem he i

private lemma lattice_rank {G : AddSubgroup (Pt d)} {n : ℕ}
    (hG : IsRankRLattice n G) :
    Module.finrank ℝ (Submodule.span ℝ (G : Set (Pt d))) = n := by
  obtain ⟨v, hv, he⟩ := hG
  rw [real_span_generators he, finrank_span_eq_card hv, Fintype.card_fin]

private lemma lattice_rank_le {G : AddSubgroup (Pt d)} {n : ℕ}
    (hG : IsRankRLattice n G) : n ≤ d := by
  have h := Submodule.finrank_mono
    (show Submodule.span ℝ (G : Set (Pt d)) ≤ ⊤ from le_top)
  rw [lattice_rank hG] at h
  simpa [Pt] using h

private lemma project_window {G H : AddSubgroup (Pt d)} {j : ℕ}
    (hG : HasWindow G) (hHG : H ≤ G) (hH : IsRankRLattice j H)
    (hsat : ∀ x ∈ G, x ∈ Submodule.span ℝ (H : Set (Pt d)) → x ∈ H) :
    ∃ P : Pt d →ₗ[ℝ] Pt d,
      HasWindow (G.map P.toAddMonoidHom) ∧
      (∀ x ∈ H, P x = 0) ∧
      (∀ x ∈ G, P x = 0 → x ∈ H) ∧
      (∀ x ∈ G, P x ∈ Submodule.span ℝ (G : Set (Pt d))) ∧
      (∀ x : Pt d, P (P x) = P x) := by
  have hj := lattice_rank_le hH
  obtain ⟨v, hv, he⟩ := hH
  obtain ⟨b, hb⟩ := extend_vectors hj v hv
  let e : Fin j → Fin d := fun i => ⟨i.val, by omega⟩
  have hbe : ∀ i, b (e i) = v i := hb
  let Q : Pt d →ₗ[ℝ] Pt d :=
    { toFun := fun x => ∑ i, b.repr x (e i) • v i
      map_add' := by
        intro x y
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro a x
        simp [Finsupp.smul_apply, Finset.smul_sum, mul_smul] }
  let P : Pt d →ₗ[ℝ] Pt d := LinearMap.id - Q
  have hPe : ∀ x, P x = x - Q x := fun _ => rfl
  have hQv : ∀ i, Q (v i) = v i := by
    intro i
    change (∑ k, b.repr (v i) (e k) • v k) = v i
    rw [Finset.sum_eq_single i]
    · rw [← hbe i]
      simp
    · intro k _ hki
      have hne : e i ≠ e k := by
        intro h
        have hh : (e k).val = (e i).val := congrArg Fin.val h.symm
        exact hki (Fin.ext hh)
      rw [← hbe i]
      simp [Finsupp.single_apply, hne, Ne.symm hne]
    · simp
  have hPv : ∀ i, P (v i) = 0 := by
    intro i
    rw [hPe, hQv, sub_self]
  let W := Submodule.span ℝ (H : Set (Pt d))
  have hQW : ∀ x, Q x ∈ W := by
    intro x
    change (∑ i, b.repr x (e i) • v i) ∈ W
    apply W.sum_mem
    intro i _
    exact W.smul_mem _ (Submodule.subset_span (generators_mem he i))
  have hWker : W ≤ LinearMap.ker P := by
    unfold W
    rw [real_span_generators he]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hPv i
  have hzero : ∀ x ∈ H, P x = 0 := by
    intro x hx
    exact hWker (Submodule.subset_span hx)
  have hker : ∀ x ∈ G, P x = 0 → x ∈ H := by
    intro x hx hp
    rw [hPe, sub_eq_zero] at hp
    exact hsat x hx (hp.symm ▸ hQW x)
  have hpres : ∀ x ∈ G, P x ∈ Submodule.span ℝ (G : Set (Pt d)) := by
    intro x hx
    rw [hPe]
    have hle : W ≤ Submodule.span ℝ (G : Set (Pt d)) :=
      Submodule.span_mono (show (H : Set (Pt d)) ⊆ (G : Set (Pt d)) from hHG)
    exact Submodule.sub_mem _ (Submodule.subset_span hx) (hle (hQW x))
  have hid : ∀ x, P (P x) = P x := by
    intro x
    have hz : P (Q x) = 0 := hWker (hQW x)
    calc
      P (P x) = P (x - Q x) := congrArg P (hPe x)
      _ = P x := by rw [map_sub, hz, sub_zero]
  refine ⟨P, ?_, hzero, hker, hpres, hid⟩
  let R := ∑ i, ‖v i‖
  have hred : ∀ x ∈ G, ∃ y ∈ G, P y = P x ∧ ‖y - P x‖ ≤ R := by
    intro x hx
    let c : Fin j → ℤ := fun i => ⌊b.repr x (e i)⌋
    let u := ∑ i, c i • v i
    have hu : u ∈ H := by
      apply H.sum_mem
      intro i _
      exact H.zsmul_mem (generators_mem he i) _
    refine ⟨x - u, G.sub_mem hx (hHG hu), ?_, ?_⟩
    · rw [map_sub, hzero u hu, sub_zero]
    have heq : x - u - P x =
        ∑ i, (b.repr x (e i) - (c i : ℝ)) • v i := by
      rw [hPe, show x - u - (x - Q x) = Q x - u by abel]
      simp only [sub_smul, Finset.sum_sub_distrib, Int.cast_smul_eq_zsmul]
      rfl
    rw [heq]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    have h1 : (c i : ℝ) ≤ b.repr x (e i) := Int.floor_le _
    have h2 : b.repr x (e i) < (c i : ℝ) + 1 := Int.lt_floor_add_one _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h1)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  intro L hL
  obtain ⟨T, ht⟩ := hG (L + Metric.closedBall (0 : Pt d) R)
    (hL.add (isCompact_closedBall _ _))
  refine ⟨T.image P, ?_⟩
  intro z hz hm
  obtain ⟨x, hx, hpx⟩ := hm
  change P x = z at hpx
  subst z
  obtain ⟨y, hy, hpy, hdist⟩ := hred x hx
  have hym : y ∈ L + Metric.closedBall (0 : Pt d) R := by
    refine ⟨P x, hz, y - P x, ?_, ?_⟩
    · simpa [Metric.mem_closedBall] using hdist
    · change P x + (y - P x) = y
      abel
  exact Finset.mem_image.mpr ⟨y, ht y hym hy, hpy⟩

private lemma lift_projected_basis {G H : AddSubgroup (Pt d)}
    {j k : ℕ} (hHG : H ≤ G) (hH : IsRankRLattice j H)
    (P : Pt d →ₗ[ℝ] Pt d) (hzero : ∀ x ∈ H, P x = 0)
    (hker : ∀ x ∈ G, P x = 0 → x ∈ H)
    (hproj : IsRankRLattice k (G.map P.toAddMonoidHom)) :
    IsRankRLattice (j + k) G ∧
      ∃ L : AddSubgroup (Pt d), L ≤ G ∧ IsRankRLattice k L ∧
        ∀ x ∈ G, ∃ u ∈ H, ∃ v ∈ L, x = u + v := by
  obtain ⟨v, hv, he⟩ := hH
  obtain ⟨a, ha, hea⟩ := hproj
  have hlift : ∀ i, ∃ w ∈ G, P w = a i := by
    intro i
    obtain ⟨w, hw, hp⟩ := generators_mem hea i
    exact ⟨w, hw, hp⟩
  choose w hw hpw using hlift
  let L := (Submodule.span ℤ (Set.range w)).toAddSubgroup
  have hLG : L ≤ G := fun _ hx => zspan_into hw hx
  have hwm : ∀ i, w i ∈ L := fun i =>
    Submodule.subset_span (Set.mem_range_self i)
  have hsplit : ∀ x ∈ G, ∃ u ∈ H, ∃ y ∈ L, x = u + y := by
    intro x hx
    have hpx : P x ∈ (G.map P.toAddMonoidHom : Set (Pt d)) :=
      ⟨x, hx, rfl⟩
    rw [hea] at hpx
    change P x ∈ Submodule.span ℤ (Set.range a) at hpx
    obtain ⟨c, hc⟩ := span_sum_coefficients hpx
    let y := ∑ i, c i • w i
    have hy : y ∈ L := by
      apply L.sum_mem
      intro i _
      exact L.zsmul_mem (hwm i) _
    have hpy : P y = P x := by
      simp only [y, map_sum, map_zsmul, hpw, hc]
    refine ⟨x - y, hker _ (G.sub_mem hx (hLG hy)) ?_, y, hy, (sub_add_cancel x y).symm⟩
    rw [map_sub, hpy, sub_self]
  let u : Fin j ⊕ Fin k → Pt d := Sum.elim v w
  have hli : LinearIndependent ℝ u := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    rw [Fintype.sum_sum_type] at hc
    change (∑ i, c (.inl i) • v i) + (∑ i, c (.inr i) • w i) = 0 at hc
    have hPv : ∀ i, P (v i) = 0 := fun i => hzero _ (generators_mem he i)
    have hpc := congrArg P hc
    simp only [map_add, map_sum, map_smul, hPv, smul_zero, Finset.sum_const_zero,
      zero_add, hpw, map_zero] at hpc
    have hright := Fintype.linearIndependent_iff.mp ha
      (fun i => c (.inr i)) hpc
    simp only [hright, zero_smul, Finset.sum_const_zero, add_zero] at hc
    have hleft := Fintype.linearIndependent_iff.mp hv
      (fun i => c (.inl i)) hc
    rintro (i | i)
    · exact hleft i
    · exact hright i
  have hwli : LinearIndependent ℝ w := by
    exact hli.comp (Sum.inr : Fin k → Fin j ⊕ Fin k) (by
      intro a b h
      exact Sum.inr.inj h)
  refine ⟨?_, L, hLG, ⟨w, hwli, rfl⟩, hsplit⟩
  let e : Fin (j + k) ≃ Fin j ⊕ Fin k := finSumFinEquiv.symm
  refine ⟨u ∘ e, hli.comp e e.injective, ?_⟩
  have hrange : Set.range (u ∘ e) = Set.range u := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨e.symm i, by simp⟩
  rw [hrange]
  let W := Submodule.span ℤ (Set.range u)
  have hvW : ∀ i, v i ∈ W.toAddSubgroup := by
    intro i
    exact Submodule.subset_span (show v i ∈ Set.range u from ⟨.inl i, rfl⟩)
  have hwW : ∀ i, w i ∈ W.toAddSubgroup := by
    intro i
    exact Submodule.subset_span (show w i ∈ Set.range u from ⟨.inr i, rfl⟩)
  have huG : ∀ i, u i ∈ G := by
    rintro (i | i)
    · exact hHG (generators_mem he i)
    · exact hw i
  ext x
  constructor
  · intro hx
    obtain ⟨p, hp, q, hq, rfl⟩ := hsplit x hx
    change p ∈ (H : Set (Pt d)) at hp
    rw [he] at hp
    exact W.add_mem (zspan_into hvW hp) (zspan_into hwW hq)
  · exact fun hx => zspan_into huG hx

private lemma window_lattice_aux (n : ℕ) :
    ∀ G : AddSubgroup (Pt d), HasWindow G →
      Module.finrank ℝ (Submodule.span ℝ (G : Set (Pt d))) ≤ n →
      ∃ k, IsRankRLattice k G := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G hG hdim
    by_cases hz : ∀ x ∈ G, x = 0
    · let v : Fin 0 → Pt d := Fin.elim0
      refine ⟨0, v, ?_, ?_⟩
      · apply Fintype.linearIndependent_iff.mpr
        intro c _ i
        exact Fin.elim0 i
      · ext x
        constructor
        · intro hx
          rw [hz x hx]
          exact Submodule.zero_mem _
        · exact fun hx => zspan_into (v := v) (G := G) (fun i => Fin.elim0 i) hx
    push Not at hz
    obtain ⟨a, ha, hna⟩ := hz
    obtain ⟨T, ht⟩ := hG (Metric.closedBall (0 : Pt d) ‖a‖)
      (isCompact_closedBall _ _)
    let D := T.filter (fun x => x ∈ G ∧ x ≠ 0)
    have haD : a ∈ D := Finset.mem_filter.mpr
      ⟨ht a (by simp [Metric.mem_closedBall]) ha, ha, hna⟩
    obtain ⟨v, hvD, hmin⟩ := Finset.exists_min_image D (fun x => ‖x‖) ⟨a, haD⟩
    obtain ⟨_, hv, hnv⟩ := Finset.mem_filter.mp hvD
    have hshort : ∀ x ∈ G, ‖x‖ < ‖v‖ → x = 0 := by
      intro x hx hlt
      by_contra hne
      have hle := hmin a haD
      have hxt : x ∈ T := ht x (by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hlt.le.trans hle) hx
      exact (not_lt_of_ge (hmin x (Finset.mem_filter.mpr ⟨hxt, hx, hne⟩))) hlt
    let w : Fin 1 → Pt d := fun _ => v
    let H := (Submodule.span ℤ (Set.range w)).toAddSubgroup
    have hvH : v ∈ H :=
      Submodule.subset_span (show v ∈ Set.range w from ⟨0, rfl⟩)
    have hHG : H ≤ G := fun _ hx => zspan_into (v := w) (fun _ => hv) hx
    have hH : IsRankRLattice 1 H := by
      refine ⟨w, ?_, rfl⟩
      apply Fintype.linearIndependent_iff.mpr
      intro c hc i
      have h : c 0 • v = 0 := by simpa [w] using hc
      have he : c 0 = 0 := (smul_eq_zero.mp h).resolve_right hnv
      simpa [Subsingleton.elim i (0 : Fin 1)] using he
    have hsat : ∀ x ∈ G, x ∈ Submodule.span ℝ (H : Set (Pt d)) → x ∈ H := by
      intro x hx hxW
      have he : (H : Set (Pt d)) =
          (Submodule.span ℤ (Set.range w) : Set (Pt d)) := rfl
      rw [real_span_generators he] at hxW
      obtain ⟨c, hc⟩ := span_sum_coefficients hxW
      have heq : c 0 • v = x := by simpa [w] using hc
      let z : ℤ := ⌊c 0⌋
      have hzv : z • v ∈ H := H.zsmul_mem hvH z
      have hlt : ‖x - z • v‖ < ‖v‖ := by
        have hzcast : (z : ℝ) • v = z • v := Int.cast_smul_eq_zsmul _ _ _
        rw [← heq, ← hzcast, ← sub_smul, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
        have hp := norm_pos_iff.mpr hnv
        have hf : c 0 < (z : ℝ) + 1 := Int.lt_floor_add_one _
        exact mul_lt_of_lt_one_left hp (by linarith)
      have hzero := hshort _ (G.sub_mem hx (hHG hzv)) hlt
      rw [sub_eq_zero] at hzero
      exact hzero.symm ▸ hzv
    obtain ⟨P, hPW, hzero, hker, hpres, hid⟩ := project_window hG hHG hH hsat
    let A := Submodule.span ℝ (G : Set (Pt d))
    let B := Submodule.span ℝ (G.map P.toAddMonoidHom : Set (Pt d))
    have hBA : B ≤ A := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x, hx, rfl⟩
      exact hpres x hx
    have hfix : B ≤ LinearMap.ker (LinearMap.id - P) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x, hx, rfl⟩
      change P x - P (P x) = 0
      rw [hid, sub_self]
    have hlt : Module.finrank ℝ B < Module.finrank ℝ A := by
      apply lt_of_le_of_ne (Submodule.finrank_mono hBA)
      intro he
      have heq : B = A := Submodule.eq_of_le_of_finrank_eq hBA he
      have hvB : v ∈ B := by
        rw [heq]
        exact Submodule.subset_span hv
      have hm := hfix hvB
      change v - P v = 0 at hm
      rw [hzero v hvH, sub_zero] at hm
      exact hnv hm
    obtain ⟨k, hk⟩ := ih (Module.finrank ℝ B) (hlt.trans_le hdim)
      (G.map P.toAddMonoidHom) hPW le_rfl
    exact ⟨1 + k, (lift_projected_basis hHG hH P hzero hker hk).1⟩

private lemma window_lattice {G : AddSubgroup (Pt d)} (hG : HasWindow G) :
    IsRankRLattice (Module.finrank ℝ (Submodule.span ℝ (G : Set (Pt d)))) G := by
  obtain ⟨k, hk⟩ := window_lattice_aux
    (Module.finrank ℝ (Submodule.span ℝ (G : Set (Pt d)))) G hG le_rfl
  rw [lattice_rank hk]
  exact hk

private lemma adapted_sublattice
    (hΛ : IsRankRLattice r Λ) {F : Finset (Pt d)}
    (hF : diffGroup (F : Set (Pt d)) ≤ Λ) :
    let j := affineDim (F : Set (Pt d))
    j ≤ r ∧ IsRankRLattice j (diffGroup (F : Set (Pt d))) ∧
    ∃ H L : AddSubgroup (Pt d),
      diffGroup (F : Set (Pt d)) ≤ H ∧ H ≤ Λ ∧ L ≤ Λ ∧
      IsRankRLattice j H ∧ IsRankRLattice (r - j) L ∧
      ∀ x ∈ Λ, ∃ u ∈ H, ∃ v ∈ L, x = u + v := by
  intro j
  let D := diffGroup (F : Set (Pt d))
  let W := vectorSpan ℝ (F : Set (Pt d))
  let H := Λ ⊓ W.toAddSubgroup
  have hDW : D ≤ W.toAddSubgroup := by
    apply diff_le
    intro x hx y hy
    exact Submodule.subset_span ⟨x, hx, y, hy, rfl⟩
  have hDH : D ≤ H := le_inf hF hDW
  have hHL : H ≤ Λ := inf_le_left
  have hspanD : Submodule.span ℝ (D : Set (Pt d)) = W := by
    apply le_antisymm
    · exact Submodule.span_le.mpr (fun _ hx => hDW hx)
    · apply Submodule.span_le.mpr
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact Submodule.subset_span (diff_mem hx hy)
  have hspanH : Submodule.span ℝ (H : Set (Pt d)) = W := by
    apply le_antisymm
    · exact Submodule.span_le.mpr (fun _ hx => hx.2)
    · rw [← hspanD]
      exact Submodule.span_mono (show (D : Set (Pt d)) ⊆ (H : Set (Pt d)) from hDH)
  have hwin : HasWindow Λ :=
    fun _ hL => lattice_window (lattice_rank_le hΛ) hΛ hL
  have hD : IsRankRLattice j D := by
    have h := window_lattice (window_subgroup hwin hF)
    change IsRankRLattice (Module.finrank ℝ (Submodule.span ℝ (D : Set (Pt d)))) D at h
    rw [hspanD] at h
    exact h
  have hH : IsRankRLattice j H := by
    have h := window_lattice (window_subgroup hwin hHL)
    rw [hspanH] at h
    exact h
  have hsat : ∀ x ∈ Λ, x ∈ Submodule.span ℝ (H : Set (Pt d)) → x ∈ H := by
    intro x hx hw
    rw [hspanH] at hw
    exact ⟨hx, hw⟩
  obtain ⟨P, hPW, hzero, hker, _, _⟩ := project_window hwin hHL hH hsat
  let k := Module.finrank ℝ
    (Submodule.span ℝ (Λ.map P.toAddMonoidHom : Set (Pt d)))
  have hp : IsRankRLattice k (Λ.map P.toAddMonoidHom) := window_lattice hPW
  obtain ⟨hrank, L, hLL, hL, hsplit⟩ :=
    lift_projected_basis hHL hH P hzero hker hp
  have he : j + k = r := (lattice_rank hrank).symm.trans (lattice_rank hΛ)
  have hk : r - j = k := by omega
  refine ⟨by omega, hD, H, L, hDH, hHL, hLL, hH, ?_, hsplit⟩
  rwa [hk]

private lemma double_count (hr : r ≤ d) (hK : IsConvexBody K)
    (hΛ : IsRankRLattice r Λ)
    {A W : Finset (Pt d)} {s : Pt d}
    (hW : ∀ w ∈ W, (2 : ℝ)⁻¹ • w ∈ interior K ∧
      ∃ a ∈ A, ∃ u ∈ Λ, w = s + a + (u + u)) :
    W.card ≤ A.card * maxOpenSectionSize (interior K) Λ := by
  obtain ⟨hf, hb, _⟩ := section_facts hr hK hΛ
  let t := fun a : Pt d => (2 : ℝ)⁻¹ • (s + a)
  let B := fun a : Pt d => (hf (t a)).toFinset.image (fun x => x + x)
  have hsub : W ⊆ A.biUnion B := by
    intro w hw
    obtain ⟨hi, a, ha, u, hu, he⟩ := hW w hw
    have hm : (2 : ℝ)⁻¹ • w - t a ∈ Λ := by
      have heq : (2 : ℝ)⁻¹ • w - t a = u := by
        rw [he]
        unfold t
        module
      rwa [heq]
    have hmem : (2 : ℝ)⁻¹ • w ∈ openSection (interior K) Λ (t a) := ⟨hi, hm⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨a, ha, Finset.mem_image.mpr ⟨(2 : ℝ)⁻¹ • w, ?_, ?_⟩⟩
    · simpa using hmem
    · module
  calc
    W.card ≤ (A.biUnion B).card := Finset.card_le_card hsub
    _ ≤ ∑ a ∈ A, (B a).card := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ A, maxOpenSectionSize (interior K) Λ := by
      apply Finset.sum_le_sum
      intro a _
      have hc : (hf (t a)).toFinset.card ≤ maxOpenSectionSize (interior K) Λ := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
        exact hb _
      exact Finset.card_image_le.trans hc
    _ = _ := by simp

end Lattice

section Six

variable {d r : ℕ} {K : Set (Fin d → ℝ)} {Λ : AddSubgroup (Fin d → ℝ)}

private lemma linear_overlap {F : Finset (Pt d)}
    (hdiff : HasDistinctNonzeroDiffs F) {y z : Pt d} (hyz : y ≠ z) :
    ((F.image (· + y)) ∩ (F.image (· + z))).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx w hw
  obtain ⟨hx₁, hx₂⟩ := Finset.mem_inter.mp hx
  obtain ⟨hw₁, hw₂⟩ := Finset.mem_inter.mp hw
  obtain ⟨a, ha, hax⟩ := Finset.mem_image.mp hx₁
  obtain ⟨b, hb, hbx⟩ := Finset.mem_image.mp hx₂
  obtain ⟨c, hc, hcw⟩ := Finset.mem_image.mp hw₁
  obtain ⟨e, he, hew⟩ := Finset.mem_image.mp hw₂
  have hab : a ≠ b := by
    intro h
    subst b
    exact hyz (add_left_cancel (hax.trans hbx.symm))
  have hd : a - b = c - e := by
    calc
      a - b = (a + y) - (b + z) + (z - y) := by abel
      _ = (c + y) - (e + z) + (z - y) := by rw [hax, hbx, hcw, hew, sub_self, sub_self]
      _ = c - e := by abel
  have hac := (hdiff a ha b hb c hc e he hab hd).1
  rw [← hax, ← hcw, hac]

private lemma balanced_omit {F : Finset (Pt d)}
    (hbal : IsBalancedTriangles F) {q y : Pt d} (hq : q ∈ F)
    {W : Submodule ℝ (Pt d)}
    (hmem : ∀ x ∈ F, x ≠ q → x - y ∈ W) :
    q - y ∈ W := by
  have hc := hbal.1
  have step : ∀ a b c e f g : Pt d,
      (F : Set (Pt d)) = {a, b, c, e, f, g} →
      a + b + c = e + f + g → a = q → q - y ∈ W := by
    intro a b c e f g hF he haq
    let T : Finset (Pt d) := {b, c, e, f, g}
    have hFT : F = insert a T := by
      ext z
      have hz := Set.ext_iff.mp hF z
      simpa [T] using hz
    have hT : T.card ≤ 5 := by
      have h1 := Finset.card_insert_le b ({c, e, f, g} : Finset (Pt d))
      have h2 := Finset.card_insert_le c ({e, f, g} : Finset (Pt d))
      have h3 := Finset.card_insert_le e ({f, g} : Finset (Pt d))
      have h4 := Finset.card_insert_le f ({g} : Finset (Pt d))
      rw [Finset.card_singleton] at h4
      unfold T
      omega
    have hna : a ∉ T := by
      intro ha
      rw [hFT, Finset.insert_eq_of_mem ha] at hc
      omega
    have hm : ∀ z ∈ T, z - y ∈ W := by
      intro z hz
      apply hmem z
      · rw [hFT]
        exact Finset.mem_insert_of_mem hz
      · intro hzq
        exact hna ((hzq.trans haq.symm) ▸ hz)
    have hb := hm b (by simp [T])
    have hc' := hm c (by simp [T])
    have he' := hm e (by simp [T])
    have hf := hm f (by simp [T])
    have hg := hm g (by simp [T])
    have heq : q - y =
        ((e - y) + (f - y) + (g - y)) - ((b - y) + (c - y)) := by
      rw [← haq]
      calc
        a - y = (a + b + c) - (b + c) - y := by abel
        _ = _ := by rw [he]; abel
    rw [heq]
    exact W.sub_mem (W.add_mem (W.add_mem he' hf) hg) (W.add_mem hb hc')
  obtain ⟨_, a, b, c, e, f, g, hF, he⟩ := hbal
  have hq' : q ∈ (F : Set (Pt d)) := hq
  rw [hF] at hq'
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq'
  rcases hq' with h | h | h | h | h | h
  · exact step a b c e f g hF he h.symm
  · refine step b a c e f g ?_ (by rw [add_comm b a, he]) h.symm
    rw [hF]
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  · refine step c a b e f g ?_ ?_ h.symm
    · rw [hF]
      ext z
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    · rw [← he]
      abel
  · refine step e f g a b c ?_ he.symm h.symm
    rw [hF]
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  · refine step f e g a b c ?_ ?_ h.symm
    · rw [hF]
      ext z
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    · rw [he]
      abel
  · refine step g e f a b c ?_ ?_ h.symm
    · rw [hF]
      ext z
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    · rw [he]
      abel

private lemma balanced_distinct {F : Finset (Pt d)}
    (hbal : IsBalancedTriangles F)
    (hdim : affineDim (F : Set (Pt d)) = 4) :
    HasDistinctNonzeroDiffs F := by
  intro x hx y hy u hu v hv hxy he
  by_cases hxu : x = u
  · subst u
    exact ⟨rfl, by simpa using he⟩
  exfalso
  let T : Finset (Pt d) := {x, y, u, v}
  have hT : T.card ≤ 4 := by
    have h1 := Finset.card_insert_le x ({y, u, v} : Finset (Pt d))
    have h2 := Finset.card_insert_le y ({u, v} : Finset (Pt d))
    have h3 := Finset.card_insert_le u ({v} : Finset (Pt d))
    rw [Finset.card_singleton] at h3
    unfold T
    omega
  have hex : ∃ q ∈ F, q ∉ T := by
    by_contra! hn
    have hle := Finset.card_le_card (show F ⊆ T from hn)
    have hc := hbal.1
    omega
  obtain ⟨q, hq, hnq⟩ := hex
  have hxq : x ≠ q := by
    intro h
    exact hnq (h ▸ (show x ∈ T by simp [T]))
  have hyq : y ≠ q := by
    intro h
    exact hnq (h ▸ (show y ∈ T by simp [T]))
  have huq : u ≠ q := by
    intro h
    exact hnq (h ▸ (show u ∈ T by simp [T]))
  have hvq : v ≠ q := by
    intro h
    exact hnq (h ▸ (show v ∈ T by simp [T]))
  let R := (F.erase q).erase x
  have hx' : x ∈ F.erase q := Finset.mem_erase.mpr ⟨hxq, hx⟩
  have hR : R.card = 4 := by
    unfold R
    rw [Finset.card_erase_of_mem hx', Finset.card_erase_of_mem hq, hbal.1]
  have hyR : y ∈ R :=
    Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_erase.mpr ⟨hyq, hy⟩⟩
  let W := vectorSpan ℝ (R : Set (Pt d))
  have hbase : ∀ z ∈ F, z ≠ q → z ≠ x → z - y ∈ W := by
    intro z hz hzq hzx
    have hzR : z ∈ R :=
      Finset.mem_erase.mpr ⟨hzx, Finset.mem_erase.mpr ⟨hzq, hz⟩⟩
    exact Submodule.subset_span ⟨z, hzR, y, hyR, rfl⟩
  have huW := hbase u hu huq (Ne.symm hxu)
  have hxW : x - y ∈ W := by
    by_cases hvx : v = x
    · subst v
      have h2 : (2 : ℝ) • (x - y) = u - y := by
        calc
          (2 : ℝ) • (x - y) = (x - y) + (x - y) := two_smul _ _
          _ = (u - x) + (x - y) := congrArg (fun z => z + (x - y)) he
          _ = u - y := by abel
      have hm : (2 : ℝ) • (x - y) ∈ W := h2.symm ▸ huW
      have hm' := W.smul_mem (2 : ℝ)⁻¹ hm
      simpa [inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)] using hm'
    · rw [he]
      simpa using W.sub_mem huW (hbase v hv hvq hvx)
  have hother : ∀ z ∈ F, z ≠ q → z - y ∈ W := by
    intro z hz hzq
    by_cases hzx : z = x
    · exact hzx.symm ▸ hxW
    · exact hbase z hz hzq hzx
  have hqW := balanced_omit hbal hq hother
  have hall : ∀ z ∈ F, z - y ∈ W := by
    intro z hz
    by_cases hzq : z = q
    · exact hzq.symm ▸ hqW
    · exact hother z hz hzq
  have hspan : vectorSpan ℝ (F : Set (Pt d)) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, b, hb, rfl⟩
    change a - b ∈ W
    simpa using W.sub_mem (hall a ha) (hall b hb)
  have hle : affineDim (F : Set (Pt d)) ≤ affineDim (R : Set (Pt d)) :=
    Submodule.finrank_mono hspan
  have hcard := affine_card (F := R) ⟨y, hyR⟩
  omega

private lemma bad_six_shape (hd : 1 ≤ d)
    (hK : IsConvexBody K) {F Y : Finset (Pt d)}
    (hY : (Y : Set (Pt d)) ⊆ frontier K)
    (hF : (F : Set (Pt d)) ⊆ interior K)
    (hc : F.card = 6) (hrefl : SatisfiesReflection K F)
    (hbad : (F + Y).card < 6 * minLights K (Y : Set (Pt d))) :
    affineDim (F : Set (Pt d)) = 3 ∨
      (affineDim (F : Set (Pt d)) = 4 ∧ IsBalancedTriangles F) := by
  have hn : F.Nonempty := Finset.card_pos.mp (by omega)
  have hdim := affine_card hn
  have hgt : 2 < affineDim (F : Set (Pt d)) := by
    by_contra! h
    have hs := Sec5.theorem_1_4_a_planar_proof hd hK hY hF h hc.le
    rw [hc] at hs
    omega
  obtain ⟨f, hf⟩ := hn
  have hnt : ¬ TilesAddGroup (F.image (· - f)) (diffGroup (F : Set (Pt d))) := by
    intro ht
    have hs := Sec5.lemma_5_1_a hd hK hY hF hf hrefl ht
    rw [hc] at hs
    omega
  have hne : affineDim (F : Set (Pt d)) ≠ 5 := by
    intro h
    exact hnt (Sec5.lemma_5_1_c_affInd hf (by omega))
  by_cases h3 : affineDim (F : Set (Pt d)) = 3
  · exact Or.inl h3
  have h4 : affineDim (F : Set (Pt d)) = 4 := by omega
  refine Or.inr ⟨h4, ?_⟩
  rcases Sec5.theorem_5_2_proof hc h4 hf with hb | ⟨_, _, _, _, ht, _⟩
  · exact hb
  · exact (hnt ht).elim

private lemma six_group_bound
    (hHY : HenningYeoLinear4Uniform) (hSt : StehlikTauCritical)
    (hd : 1 ≤ d) (hr : r ≤ d) (hK : IsConvexBody K)
    {F Y : Finset (Pt d)}
    (hY : (Y : Set (Pt d)) ⊆ frontier K)
    (hF : (F : Set (Pt d)) ⊆ interior K)
    (hc : F.card = 6) (hrefl : SatisfiesReflection K F)
    (hΛ : IsRankRLattice r Λ)
    {y₀ : Pt d} (hcoset : ∀ y ∈ Y, y - y₀ ∈ Λ)
    (hFL : diffGroup (F : Set (Pt d)) ≤ Λ)
    (hM : maxOpenSectionSize (interior K) Λ = 6)
    (hshape : affineDim (F : Set (Pt d)) = 3 ∨
      (affineDim (F : Set (Pt d)) = 4 ∧ IsBalancedTriangles F)) :
    minLights K (Y : Set (Pt d)) ≤ 2 ^ r := by
  let j := affineDim (F : Set (Pt d))
  obtain ⟨hjr, _, H, L, hFH, hHL, hLL, hH, hL, hsplit⟩ :=
    adapted_sublattice hΛ hFL
  obtain ⟨A, hA, ha⟩ := residue_representatives hH
  obtain ⟨B, hB, hb⟩ := residue_representatives hL
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < F.card by omega)
  let Y' := fun b : Pt d => Y.filter
    (fun y => ∃ v ∈ H, ∃ u ∈ Λ, y - y₀ = v + b + (u + u))
  have hsub : ∀ b, Y' b ⊆ Y := fun _ => Finset.filter_subset _ _
  have hbd : ∀ b, (Y' b : Set (Pt d)) ⊆ frontier K :=
    fun b _ h => hY (hsub b h)
  have hcover : ∀ y ∈ Y, ∃ b ∈ B, y ∈ Y' b := by
    intro y hy
    obtain ⟨v, hv, w, hw, he⟩ := hsplit _ (hcoset y hy)
    obtain ⟨b, hbm, u, hu, he'⟩ := hb w hw
    refine ⟨b, hbm, Finset.mem_filter.mpr ⟨hy, v, hv, u, hLL hu, ?_⟩⟩
    rw [he, he']
    abel
  have hcount : ∀ b, (F + Y' b).card ≤ 2 ^ j * 6 := by
    intro b
    have hw : ∀ w ∈ F + Y' b, (2 : ℝ)⁻¹ • w ∈ interior K ∧
        ∃ a ∈ A, ∃ u ∈ Λ, w = (p + y₀ + b) + a + (u + u) := by
      intro w hw
      obtain ⟨f, hf, y, hy, rfl⟩ := Finset.mem_add.mp hw
      obtain ⟨_, v, hv, u, hu, hey⟩ := Finset.mem_filter.mp hy
      have hfp : f - p ∈ H := hFH (diff_mem hf hp)
      obtain ⟨a, ham, z, hz, hez⟩ := ha _ (H.add_mem hfp hv)
      refine ⟨half_interior hK (hF hf) (boundary_mem hK (hbd b hy)),
        a, ham, z + u, Λ.add_mem (hHL hz) hu, ?_⟩
      calc
        f + y = p + y₀ + b + ((f - p) + v) + (u + u) := by
          rw [show y = v + b + (u + u) + y₀ from (sub_eq_iff_eq_add.mp hey)]
          abel
        _ = _ := by rw [hez]; abel
    have h := double_count hr hK hΛ hw
    rw [hM] at h
    exact h.trans (Nat.mul_le_mul_right 6 hA)
  have hlocal : ∀ b, minLights K (Y' b : Set (Pt d)) ≤ 2 ^ j := by
    intro b
    have hbc := hcount b
    rcases hshape with h3 | ⟨h4, hbal⟩
    · have hj : j = 3 := h3
      rw [hj] at hbc ⊢
      exact proposition_7_1_proof hHY hSt hd hK (hbd b) hF hc hrefl (by omega)
    · have hj : j = 4 := h4
      rw [hj] at hbc ⊢
      by_cases hn : (Y' b).Nonempty
      · have hlin := balanced_distinct hbal h4
        have hs := proposition_7_2_proof hSt hd hK hn (hbd b) hF hc hrefl
          (fun _ _ _ _ hne => linear_overlap hlin hne)
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
        simp [lights_empty]
  calc
    minLights K (Y : Set (Pt d))
        ≤ ∑ b ∈ B, minLights K (Y' b : Set (Pt d)) :=
      lights_cover hK B Y' hcover (fun b _ => hbd b)
    _ ≤ ∑ _b ∈ B, 2 ^ j := Finset.sum_le_sum (fun b _ => hlocal b)
    _ = B.card * 2 ^ j := by simp
    _ ≤ 2 ^ (r - j) * 2 ^ j := Nat.mul_le_mul_right _ hB
    _ = 2 ^ r := by rw [← pow_add, Nat.sub_add_cancel hjr]

end Six

/-- **Theorem 1.5(a):** `M ≤ 6` with a reflected maximal section implies `m(Y) ≤ 2^r ≤ 2^d`. -/
theorem theorem_1_5_a_proof
    (hHY : HenningYeoLinear4Uniform) (hSt : StehlikTauCritical)
    {d r : ℕ} (hd : 1 ≤ d) (hr : r ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {Y : Finset (Fin d → ℝ)} (hYne : Y.Nonempty)
    (hY : (Y : Set (Fin d → ℝ)) ⊆ frontier K)
    {Λ : AddSubgroup (Fin d → ℝ)} (hΛ : IsRankRLattice r Λ)
    (hcoset : ∃ y₀ : Fin d → ℝ, ∀ y ∈ Y, y - y₀ ∈ Λ)
    (hM : maxOpenSectionSize (interior K) Λ ≤ 6)
    (hmax_refl : ∃ t : Fin d → ℝ, ∃ F : Finset (Fin d → ℝ),
      (F : Set (Fin d → ℝ)) = openSection (interior K) Λ t ∧
      F.card = maxOpenSectionSize (interior K) Λ ∧
      SatisfiesReflection K F) :
    minLights K (Y : Set (Fin d → ℝ)) ≤ 2 ^ r ∧ 2 ^ r ≤ 2 ^ d := by
  obtain ⟨y₀, hy₀⟩ := hcoset
  obtain ⟨t, F, hF, hc, hrefl⟩ := hmax_refl
  have hi := section_inside hF
  have hdbl := Sec5.lemma_5_1_b hd hr hK hYne hY hΛ hy₀ hF
  refine ⟨?_, Nat.pow_le_pow_right (by decide) hr⟩
  by_cases h5 : F.card ≤ 5
  · have hs := Sec5.theorem_1_4_b_proof hHY hd hK hY hi h5 hrefl
    rw [hc] at hs
    exact (hdbl.2.2 hc hs).1
  have h6 : F.card = 6 := by omega
  have hM6 : maxOpenSectionSize (interior K) Λ = 6 := by omega
  by_cases hgood : 6 * minLights K (Y : Set (Fin d → ℝ)) ≤ (F + Y).card
  · exact (hdbl.2.2 hc (by rw [hM6]; exact hgood)).1
  have hshape := bad_six_shape hd hK hY hi h6 hrefl (lt_of_not_ge hgood)
  have hFL : diffGroup (F : Set (Fin d → ℝ)) ≤ Λ := by
    apply diff_le_coset (t := t)
    intro x hx
    rw [hF] at hx
    exact hx.2
  exact six_group_bound hHY hSt hd hr hK hY hi h6 hrefl hΛ hy₀ hFL hM6 hshape

section Envelope

variable {d r : ℕ} {K : Set (Fin d → ℝ)} {Λ : AddSubgroup (Fin d → ℝ)}

private lemma domain_measurable (b : Module.Basis (Fin d) ℝ (Pt d)) :
    MeasurableSet (basisFundDomain (r := r) b) := by
  unfold basisFundDomain
  simp only [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro _
  have hc : Continuous (fun x : Pt d => b.repr x i) :=
    (b.coord i).continuous_of_finiteDimensional
  exact hc.measurable measurableSet_Ico

private lemma envelope_lower (hd : 1 ≤ d) (hr : r ≤ d)
    (hK : IsConvexBody K) {Y : Finset (Pt d)} (hYne : Y.Nonempty)
    (hY : (Y : Set (Pt d)) ⊆ frontier K)
    (hΛ : IsRankRLattice r Λ)
    (hcoset : ∃ y₀ : Pt d, ∀ y ∈ Y, y - y₀ ∈ Λ)
    (hlower : ∀ t : Pt d, ∀ F : Finset (Pt d),
      (F : Set (Pt d)) ⊆ openSection (interior K) Λ t →
      F.card * minLights K (Y : Set (Pt d)) ≤ (F + Y).card) :
    ∀ μ : Measure (Pt d), IsProbabilityMeasure μ → μ (interior K) = 1 →
      (minLights K (Y : Set (Pt d)) : ℝ) ≤ translateEnvelope μ (Y : Set (Pt d)) := by
  intro μ hμ hμU
  letI : IsProbabilityMeasure μ := hμ
  obtain ⟨b, hb⟩ := lattice_basis hr hΛ
  obtain ⟨σ, _, _, F, hF, he, _⟩ :=
    Sec4.theorem_1_3_a_proof hd hr hK (Q := ∅) (Finset.empty_subset Y)
      hYne hY b hb hcoset μ hμU
  let m := minLights K (Y : Set (Pt d))
  have hnonneg :
      0 ≤ translateEnvelope μ (Y : Set (Pt d)) -
        translateEnvelope μ ((∅ : Finset (Pt d)) : Set (Pt d)) - (m : ℝ) := by
    rw [he (m : ℝ)]
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (domain_measurable (r := r) b)] with x hx
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with lam hlam
    have hs := hlower x (F x lam) (hF x hx lam hlam)
    have hs' : (m : ℝ) * ((F x lam).card : ℝ) ≤ ((F x lam + Y).card : ℝ) := by
      rw [mul_comm]
      exact_mod_cast hs
    simpa using sub_nonneg.mpr hs'
  have hzero : 0 ≤ translateEnvelope μ ((∅ : Finset (Pt d)) : Set (Pt d)) :=
    ENNReal.toReal_nonneg
  change (m : ℝ) ≤ _
  linarith

private lemma five_section_bound (hHY : HenningYeoLinear4Uniform)
    (hd : 1 ≤ d) (hr : r ≤ d) (hK : IsConvexBody K)
    (hcs : IsCentrallySymmetric K) (hΛ : IsRankRLattice r Λ)
    (hM : maxOpenSectionSize (interior K) Λ ≤ 5)
    {Y : Finset (Pt d)} (hY : (Y : Set (Pt d)) ⊆ frontier K)
    {t : Pt d} {F : Finset (Pt d)}
    (hF : (F : Set (Pt d)) ⊆ openSection (interior K) Λ t) :
    F.card * minLights K (Y : Set (Pt d)) ≤ (F + Y).card := by
  have hi : (F : Set (Pt d)) ⊆ interior K := fun _ hx => (hF hx).1
  exact Sec5.theorem_1_4_b_proof hHY hd hK hY hi
    ((section_card_le hr hK hΛ hF).trans hM) (reflection_of_cs hcs hi)

end Envelope

section Rigidity

variable {d : ℕ} {K : Set (Fin d → ℝ)} {Λ : AddSubgroup (Fin d → ℝ)}

private lemma critical_subset (hK : IsConvexBody K)
    {Y : Finset (Pt d)} (hY : (Y : Set (Pt d)) ⊆ frontier K) :
    ∃ Z : Finset (Pt d), Z ⊆ Y ∧
      minLights K (Z : Set (Pt d)) = minLights K (Y : Set (Pt d)) ∧
      IsCriticalSet K Z := by
  let D : Finset (Finset (Pt d)) := Y.powerset.filter (fun (Z : Finset (Pt d)) =>
    minLights K (Z : Set (Pt d)) = minLights K (Y : Set (Pt d)))
  have hne : D.Nonempty :=
    ⟨Y, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), rfl⟩⟩
  obtain ⟨Z, hz, hmin⟩ := Finset.exists_min_image D Finset.card hne
  obtain ⟨hzy, he⟩ := Finset.mem_filter.mp hz
  have hsub := Finset.mem_powerset.mp hzy
  refine ⟨Z, hsub, he, ?_⟩
  intro z hzm
  have hbd : (Z : Set (Pt d)) ⊆ frontier K := fun _ hx => hY (hsub hx)
  have hle := lights_mono hK
    (show ((Z : Set (Pt d)) \ {z}) ⊆ (Z : Set (Pt d)) from Set.diff_subset)
    (Finset.finite_toSet Z) hbd
  apply lt_of_le_of_ne hle
  intro hsame
  have hm : Z.erase z ∈ D := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hsub), ?_⟩
    rw [Finset.coe_erase]
    exact hsame.trans he
  have hlt := hmin _ hm
  have hp := Finset.card_pos.mpr (show Z.Nonempty from ⟨z, hzm⟩)
  rw [Finset.card_erase_of_mem hzm] at hlt
  omega

private lemma full_basis (hΛ : IsFullLattice Λ) :
    ∃ b : Module.Basis (Fin d) ℝ (Pt d),
      (Λ : Set (Pt d)) = (Submodule.span ℤ (Set.range b) : Set (Pt d)) := by
  obtain ⟨b, hb⟩ := lattice_basis (r := d) le_rfl hΛ
  exact ⟨b, by simpa using hb⟩

private lemma rounding_bound (hΛ : IsFullLattice Λ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x : Pt d, ∃ a ∈ Λ, dist a x ≤ R := by
  obtain ⟨b, hb⟩ := full_basis hΛ
  refine ⟨∑ i, ‖b i‖, Finset.sum_nonneg (fun _ _ => norm_nonneg _), ?_⟩
  intro x
  let c : Fin d → ℤ := fun i => ⌊b.repr x i⌋
  let a := ∑ i, c i • b i
  have ha : a ∈ Λ := by
    apply Λ.sum_mem
    intro i _
    apply Λ.zsmul_mem
    change b i ∈ (Λ : Set (Pt d))
    rw [hb]
    exact Submodule.subset_span (Set.mem_range_self i)
  refine ⟨a, ha, ?_⟩
  rw [dist_comm, dist_eq_norm]
  have hex : x - a = ∑ i, (b.repr x i - (c i : ℝ)) • b i := by
    simp only [sub_smul, Finset.sum_sub_distrib, b.sum_repr, Int.cast_smul_eq_zsmul, a]
  rw [hex]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  have h1 : (c i : ℝ) ≤ b.repr x i := Int.floor_le _
  have h2 : b.repr x i < (c i : ℝ) + 1 := Int.lt_floor_add_one _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h1)]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)

private lemma section_periodic {t a : Pt d} (ha : a ∈ Λ) :
    openSection (interior K) Λ (t + a) = openSection (interior K) Λ t := by
  ext x
  change (x ∈ interior K ∧ x - (t + a) ∈ Λ) ↔
    (x ∈ interior K ∧ x - t ∈ Λ)
  rw [← sub_sub]
  constructor
  · rintro ⟨hx, hm⟩
    exact ⟨hx, by simpa using Λ.add_mem hm ha⟩
  · rintro ⟨hx, hm⟩
    exact ⟨hx, Λ.sub_mem hm ha⟩

private lemma dense_maxima (hK : IsConvexBody K) (hΛ : IsFullLattice Λ)
    {z : Pt d}
    (hstep : ∀ t : Pt d, (openSection (interior K) Λ t).ncard =
        maxOpenSectionSize (interior K) Λ →
      (openSection (interior K) Λ ((2 : ℝ)⁻¹ • (t + z))).ncard =
        maxOpenSectionSize (interior K) Λ) :
    Dense {t : Pt d | (openSection (interior K) Λ t).ncard =
      maxOpenSectionSize (interior K) Λ} := by
  let M := maxOpenSectionSize (interior K) Λ
  obtain ⟨_, _, t₀, F, hF, hc⟩ := section_facts (r := d) le_rfl hK hΛ
  have ht₀ : (openSection (interior K) Λ t₀).ncard = M := by
    rw [← hF, Set.ncard_coe_finset]
    exact hc
  obtain ⟨R, hR, hround⟩ := rounding_bound hΛ
  have happ : ∀ n : ℕ, ∀ x : Pt d, ∃ t : Pt d,
      (openSection (interior K) Λ t).ncard = M ∧
      dist t x ≤ ((2 : ℝ)⁻¹) ^ n * R := by
    intro n
    induction n with
    | zero =>
      intro x
      obtain ⟨a, ha, hra⟩ := hround (x - t₀)
      refine ⟨t₀ + a, by rw [section_periodic ha]; exact ht₀, ?_⟩
      rw [pow_zero, one_mul]
      rw [dist_eq_norm] at hra ⊢
      rwa [show t₀ + a - x = a - (x - t₀) by abel]
    | succ n ih =>
      intro x
      obtain ⟨t, ht, hdist⟩ := ih ((2 : ℝ) • x - z)
      refine ⟨(2 : ℝ)⁻¹ • (t + z), hstep t ht, ?_⟩
      rw [dist_eq_norm] at hdist ⊢
      have he : (2 : ℝ)⁻¹ • (t + z) - x =
          (2 : ℝ)⁻¹ • (t - ((2 : ℝ) • x - z)) := by module
      rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹),
        pow_succ]
      nlinarith
  intro x
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have ht : Filter.Tendsto (fun n : ℕ => ((2 : ℝ)⁻¹) ^ n * R)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_const R
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  obtain ⟨t, ht', hd⟩ := happ n x
  exact ⟨t, ht', by rw [dist_comm]; exact hd.trans_lt hn⟩

private lemma maximal_sum_contains (hd : 1 ≤ d)
    (hK : IsConvexBody K) (hΛ : IsFullLattice Λ)
    {Z F : Finset (Pt d)} (hZ : (Z : Set (Pt d)) ⊆ frontier K)
    {z t : Pt d} (hcoset : ∀ y ∈ Z, y - z ∈ Λ)
    (hF : (F : Set (Pt d)) = openSection (interior K) Λ t)
    (hs : maxOpenSectionSize (interior K) Λ * 2 ^ d ≤ (F + Z).card)
    {w : Pt d} (hw : (2 : ℝ)⁻¹ • w ∈ interior K)
    (hwt : w - (t + z) ∈ Λ) : w ∈ F + Z := by
  obtain ⟨A, hA, ha⟩ := residue_representatives hΛ
  have hbound : ∀ x ∈ insert w (F + Z),
      (2 : ℝ)⁻¹ • x ∈ interior K ∧
      ∃ a ∈ A, ∃ u ∈ Λ, x = t + z + a + (u + u) := by
    intro x hx
    have hx' : (2 : ℝ)⁻¹ • x ∈ interior K ∧ x - (t + z) ∈ Λ := by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨hw, hwt⟩
      · obtain ⟨f, hf, y, hy, rfl⟩ := Finset.mem_add.mp hx
        have hfm : f ∈ openSection (interior K) Λ t := hF ▸
          (show f ∈ (F : Set (Pt d)) from hf)
        refine ⟨half_interior hK hfm.1 (boundary_mem hK (hZ hy)), ?_⟩
        rw [show f + y - (t + z) = (f - t) + (y - z) by abel]
        exact Λ.add_mem hfm.2 (hcoset y hy)
    obtain ⟨a, ham, u, hu, he⟩ := ha _ hx'.2
    refine ⟨hx'.1, a, ham, u, hu, ?_⟩
    rw [sub_eq_iff_eq_add] at he
    rw [he]
    abel
  have hu := double_count (r := d) le_rfl hK hΛ hbound
  have hle := hu.trans (Nat.mul_le_mul_right _ hA)
  by_contra hn
  rw [Finset.card_insert_of_notMem hn] at hle
  rw [Nat.mul_comm] at hs
  omega

private lemma maximal_rigidity_cover (hd : 1 ≤ d)
    (hK : IsConvexBody K) (hΛ : IsFullLattice Λ)
    {Z : Finset (Pt d)} (hZne : Z.Nonempty)
    (hZ : (Z : Set (Pt d)) ⊆ frontier K)
    {z : Pt d} (hcoset : ∀ y ∈ Z, y - z ∈ Λ)
    (hm : minLights K (Z : Set (Pt d)) = 2 ^ d)
    (hgood : ∀ t : Pt d, ∀ F : Finset (Pt d),
      (F : Set (Pt d)) = openSection (interior K) Λ t →
      F.card = maxOpenSectionSize (interior K) Λ →
      F.card * minLights K (Z : Set (Pt d)) ≤ (F + Z).card) :
    (2 : ℝ) • K ⊆ K + (Z : Set (Pt d)) := by
  let M := maxOpenSectionSize (interior K) Λ
  obtain ⟨hf, hle, _⟩ := section_facts (r := d) le_rfl hK hΛ
  have hstep : ∀ t : Pt d, (openSection (interior K) Λ t).ncard = M →
      (openSection (interior K) Λ ((2 : ℝ)⁻¹ • (t + z))).ncard = M := by
    intro t ht
    let F := (hf t).toFinset
    have hF : (F : Set (Pt d)) = openSection (interior K) Λ t :=
      Set.Finite.coe_toFinset _
    have hc : F.card = M := by
      rw [← Set.ncard_coe_finset, hF, ht]
    have hs := hgood t F hF hc
    rw [hc] at hs
    have hdbl := Sec5.lemma_5_1_b hd (r := d) le_rfl hK hZne hZ hΛ hcoset hF
    apply le_antisymm (hle _)
    by_contra! hlt
    have hstr := (hdbl.2.2 hc hs).2
      ⟨0, Λ.zero_mem, by simpa using hlt⟩
    omega
  have hdense := dense_maxima hK hΛ hstep
  let A := K + (Z : Set (Pt d))
  have hclosed : IsClosed A :=
    (hK.2.1.add (Finset.finite_toSet Z).isCompact).isClosed
  have hU : ∀ x ∈ interior K, (2 : ℝ) • x ∈ A := by
    intro x hx
    by_contra hn
    let O := {t : Pt d | (2 : ℝ)⁻¹ • (t + z) ∈ interior K ∧ t + z ∉ A}
    have ho : IsOpen O := by
      have hc : Continuous (fun t : Pt d => t + z) := continuous_id.add continuous_const
      have hc' : Continuous (fun t : Pt d => (2 : ℝ)⁻¹ • (t + z)) := by fun_prop
      exact (isOpen_interior.preimage hc').inter (hclosed.isOpen_compl.preimage hc)
    have hmem : (2 : ℝ) • x - z ∈ O := by
      change (2 : ℝ)⁻¹ • ((2 : ℝ) • x - z + z) ∈ interior K ∧
        (2 : ℝ) • x - z + z ∉ A
      simpa [inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)] using And.intro hx hn
    obtain ⟨t, htm, ht⟩ := hdense.exists_mem_open ho ⟨_, hmem⟩
    let F := (hf t).toFinset
    have hF : (F : Set (Pt d)) = openSection (interior K) Λ t :=
      Set.Finite.coe_toFinset _
    have hc : F.card = M := by
      rw [← Set.ncard_coe_finset, hF]
      exact htm
    have hs := hgood t F hF hc
    rw [hc, hm] at hs
    have hin := maximal_sum_contains hd hK hΛ hZ hcoset hF hs ht.1
      (show t + z - (t + z) ∈ Λ by simp)
    obtain ⟨f, hfm, y, hym, he⟩ := Finset.mem_add.mp hin
    exact ht.2 ⟨f, interior_subset (section_inside hF hfm), y, hym, he⟩
  have hi : K ⊆ (fun x : Pt d => (2 : ℝ) • x) ⁻¹' A := by
    intro x hx
    obtain ⟨w, hw⟩ := hK.2.2
    let f : ℝ → Pt d := fun a => (2 : ℝ) • (a • w + (1 - a) • x)
    have hc : Continuous f := by
      unfold f
      fun_prop
    have hsub : Set.Ioc (0 : ℝ) 1 ⊆ f ⁻¹' A := by
      intro a ha
      exact hU _ (interior_mix hK hw hx ha.1 (sub_nonneg.mpr ha.2) (by ring))
    have h0 : (0 : ℝ) ∈ closure (Set.Ioc (0 : ℝ) 1) := by
      rw [closure_Ioc (by norm_num : (0 : ℝ) ≠ 1)]
      simp
    have hm : f 0 ∈ A := closure_minimal hsub (hclosed.preimage hc) h0
    change (2 : ℝ) • x ∈ A
    simpa [f] using hm
  rintro _ ⟨x, hx, rfl⟩
  exact hi hx

private lemma volume_shift (a : Pt d) {A : Set (Pt d)} (hA : MeasurableSet A) :
    volume ((fun x => a + x) ⁻¹' A) = volume A := by
  first
  | exact (measurePreserving_add_left volume a).measure_preimage hA.nullMeasurableSet
  | exact (measurePreserving_add_left a volume).measure_preimage hA.nullMeasurableSet
  | exact measure_preimage_add_left volume a A

private lemma body_volume_le_interior (hK : IsConvexBody K) :
    volume.real K ≤ volume.real (interior K) := by
  obtain ⟨p, hp⟩ := hK.2.2
  have hfin : volume (interior K) ≠ ⊤ :=
    ne_of_lt ((measure_mono interior_subset).trans_lt hK.2.1.measure_lt_top)
  let A := {a : ℝ | a ^ d * volume.real K ≤ volume.real (interior K)}
  have hclosed : IsClosed A := by
    apply isClosed_le
    · fun_prop
    · exact continuous_const
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ A := by
    intro a ha
    have hin : a • K ⊆
        (fun x => (1 - a) • p + x) ⁻¹' interior K := by
      rintro _ ⟨x, hx, rfl⟩
      exact interior_mix hK hp hx (sub_pos.mpr ha.2) ha.1.le (by ring)
    have hle := measure_mono (μ := volume) hin
    rw [volume_shift _ isOpen_interior.measurableSet, Measure.addHaar_smul] at hle
    have hr := ENNReal.toReal_mono hfin hle
    change a ^ d * (volume K).toReal ≤ (volume (interior K)).toReal
    simpa [Pt, abs_of_pos ha.1, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg ha.1.le d),
      ENNReal.toReal_ofReal ha.1.le] using hr
  have hmem : (1 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    simp
  have h := closure_minimal hsub hclosed hmem
  change (1 : ℝ) ^ d * volume.real K ≤ volume.real (interior K) at h
  simpa using h

private lemma finite_cell_volume_bound (hK : IsConvexBody K)
    (hΛ : IsFullLattice Λ)
    {D : Set (Pt d)} (hD : MeasurableSet D)
    (S : Finset (Pt d)) (hS : ∀ a ∈ S, a ∈ Λ)
    (hcover : ∀ x ∈ interior K, ∃ a ∈ S, -a + x ∈ D) :
    volume (interior K) ≤
      (maxOpenSectionSize (interior K) Λ : ℝ≥0∞) * volume D := by
  let U := interior K
  let M := maxOpenSectionSize U Λ
  let B := fun a : Pt d => (fun x : Pt d => a + x) ⁻¹' U
  let E := fun a : Pt d => (fun x : Pt d => -a + x) ⁻¹' (D ∩ B a)
  have hB : ∀ a, MeasurableSet (B a) := by
    intro a
    exact isOpen_interior.measurableSet.preimage
      (continuous_const.add continuous_id).measurable
  have hsub : U ⊆ ⋃ a ∈ S, E a := by
    intro x hx
    obtain ⟨a, ha, hm⟩ := hcover x hx
    apply Set.mem_iUnion.mpr
    refine ⟨a, Set.mem_iUnion.mpr ⟨ha, hm, ?_⟩⟩
    change a + (-a + x) ∈ U
    simpa using hx
  have hpoint : ∀ x : Pt d,
      (∑ a ∈ S, (B a).indicator (fun _ => (1 : ℝ≥0∞)) x) ≤ (M : ℝ≥0∞) := by
    intro x
    let P := S.filter (fun a => x ∈ B a)
    have hp : (P.image (fun a => a + x) : Set (Pt d)) ⊆
        openSection (interior K) Λ x := by
      intro y hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨has, hax⟩ := Finset.mem_filter.mp ha
      exact ⟨hax, by simpa using hS a has⟩
    have hc := section_card_le (r := d) le_rfl hK hΛ hp
    rw [Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)] at hc
    change P.card ≤ M at hc
    simp only [Set.indicator, ← Finset.sum_filter, Finset.sum_const, nsmul_one]
    exact_mod_cast hc
  calc
    volume (interior K) ≤ volume (⋃ a ∈ S, E a) := measure_mono hsub
    _ ≤ ∑ a ∈ S, volume (E a) := measure_biUnion_finset_le _ _
    _ = ∑ a ∈ S, volume (D ∩ B a) := by
      apply Finset.sum_congr rfl
      intro a _
      exact volume_shift (-a) (hD.inter (hB a))
    _ = ∑ a ∈ S, ∫⁻ x in D, (B a).indicator (fun _ => (1 : ℝ≥0∞)) x := by
      apply Finset.sum_congr rfl
      intro a _
      rw [lintegral_indicator (hB a), setLIntegral_one,
        Measure.restrict_apply (hB a), Set.inter_comm]
    _ = ∫⁻ x in D, ∑ a ∈ S, (B a).indicator (fun _ => (1 : ℝ≥0∞)) x := by
      rw [lintegral_finsetSum _ (fun a _ => measurable_const.indicator (hB a))]
    _ ≤ ∫⁻ _x in D, (M : ℝ≥0∞) := lintegral_mono hpoint
    _ = _ := by
      rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]

private lemma basis_volume_bound (hK : IsConvexBody K)
    (hΛ : IsFullLattice Λ)
    (b : Module.Basis (Fin d) ℝ (Pt d))
    (hb : (Λ : Set (Pt d)) =
      (Submodule.span ℤ (Set.range b) : Set (Pt d))) :
    volume.real K ≤ (maxOpenSectionSize (interior K) Λ : ℝ) *
      |Matrix.det (Matrix.of (fun i j => b j i))| := by
  let D := {x : Pt d | ∀ i : Fin d, b.repr x i ∈ Set.Ico (0 : ℝ) 1}
  have hD : MeasurableSet D := by
    unfold D
    rw [Set.setOf_forall]
    apply MeasurableSet.iInter
    intro i
    have hc : Continuous (fun x : Pt d => b.repr x i) :=
      (b.coord i).continuous_of_finiteDimensional
    exact hc.measurable measurableSet_Ico
  have hdet : volume.real D =
      |Matrix.det (Matrix.of (fun i j => b j i))| := by
    change volume.real (ZSpan.fundamentalDomain b) =
      |Matrix.det (Matrix.transpose (Matrix.of b))|
    rw [Matrix.det_transpose]
    exact ZSpan.volume_real_fundamentalDomain b
  let R := ∑ i, ‖b i‖
  have hbound : ∀ y ∈ D, ‖y‖ ≤ R := by
    intro y hy
    have hsum := norm_sum_le (Finset.univ : Finset (Fin d))
      (fun i => b.repr y i • b i)
    rw [b.sum_repr] at hsum
    apply hsum.trans
    apply Finset.sum_le_sum
    intro i _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hy i).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hy i).2.le
  have hball : D ⊆ Metric.closedBall (0 : Pt d) R := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hbound y hy
  have hfin : volume D ≠ ⊤ :=
    ne_of_lt ((measure_mono hball).trans_lt (isCompact_closedBall _ _).measure_lt_top)
  obtain ⟨T, hT⟩ := lattice_window (r := d) le_rfl hΛ
    (hK.2.1.add (isCompact_closedBall (0 : Pt d) R))
  let S := T.filter (fun a => a ∈ Λ)
  have hS : ∀ a ∈ S, a ∈ Λ := fun _ ha => (Finset.mem_filter.mp ha).2
  have hcover : ∀ x ∈ interior K, ∃ a ∈ S, -a + x ∈ D := by
    intro x hx
    let c : Fin d → ℤ := fun i => ⌊b.repr x i⌋
    let a := ∑ i, c i • b i
    have ha : a ∈ Λ := by
      apply Λ.sum_mem
      intro i _
      exact Λ.zsmul_mem (generators_mem hb i) _
    have hcoord : ∀ i, b.repr a i = (c i : ℝ) := by
      intro i
      change (b.coord i) (∑ j, c j • b j) = (c i : ℝ)
      rw [map_sum, Finset.sum_eq_single i]
      · have hbi : b.coord i (b i) = 1 := by
          change b.repr (b i) i = 1
          simp
        rw [map_zsmul, hbi, zsmul_eq_mul, mul_one]
      · intro j _ hji
        have hbj : b.coord i (b j) = 0 := by
          change b.repr (b j) i = 0
          simp [Finsupp.single_apply, hji, Ne.symm hji]
        rw [map_zsmul, hbj, smul_zero]
      · simp
    have hy : x - a ∈ D := by
      intro i
      rw [map_sub, Finsupp.sub_apply, hcoord]
      have h1 : (c i : ℝ) ≤ b.repr x i := Int.floor_le _
      have h2 : b.repr x i < (c i : ℝ) + 1 := Int.lt_floor_add_one _
      exact ⟨sub_nonneg.mpr h1, by linarith⟩
    have hat : a ∈ T := by
      apply hT a _ ha
      refine ⟨x, interior_subset hx, -(x - a), ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, norm_neg]
        exact hbound _ hy
      · change x + -(x - a) = a
        abel
    refine ⟨a, Finset.mem_filter.mpr ⟨hat, ha⟩, ?_⟩
    rwa [show -a + x = x - a by abel]
  have hv := finite_cell_volume_bound hK hΛ hD S hS hcover
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hfin) hv
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hr
  rw [← hdet]
  exact (body_volume_le_interior hK).trans hr

private lemma volume_le_max (hK : IsConvexBody K)
    (hΛ : IsFullLattice Λ) :
    normalizedLatticeVolume Λ K ≤
      (maxOpenSectionSize (interior K) Λ : ℝ) := by
  unfold normalizedLatticeVolume
  by_cases hpos : 0 < latticeCovolume Λ
  · have hM : (0 : ℝ) < (maxOpenSectionSize (interior K) Λ : ℝ) := by
      obtain ⟨p, hp⟩ := hK.2.2
      have hsub : (({p} : Finset (Pt d)) : Set (Pt d)) ⊆
          openSection (interior K) Λ p := by
        intro x hx
        have he : x = p := Finset.mem_singleton.mp hx
        subst x
        exact ⟨hp, by simp⟩
      have hm := section_card_le (r := d) le_rfl hK hΛ hsub
      rw [Finset.card_singleton] at hm
      exact_mod_cast (show 0 < maxOpenSectionSize (interior K) Λ from hm)
    rw [div_le_iff₀ hpos, mul_comm, ← div_le_iff₀ hM]
    unfold latticeCovolume
    apply le_csInf
    · obtain ⟨b, hb⟩ := full_basis hΛ
      exact ⟨_, b, hb, rfl⟩
    · rintro _ ⟨b, hb, rfl⟩
      rw [div_le_iff₀ hM, mul_comm]
      exact basis_volume_bound hK hΛ b hb
  · exact (div_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg
      (le_of_not_gt hpos)).trans (by positivity)

private lemma lights_on_hull (hK : IsConvexBody K)
    {X : Set (Pt d)} {U : Finset (Pt d)}
    (hX : X ⊆ K) (hU : IlluminatesSet K U X) :
    IlluminatesSet K U (convexHull ℝ X) := by
  let A := {x : Pt d | x ∈ K ∧ ∃ u ∈ U, Illuminates K u x}
  have hA : Convex ℝ A := by
    rintro x ⟨hx, u, hu, hnu, s, hs, hxs⟩ y ⟨hy, hv⟩ a b ha hb hab
    refine ⟨hK.1 hx hy ha hb hab, ?_⟩
    by_cases hap : 0 < a
    · refine ⟨u, hu, hnu, a * s, mul_pos hap hs, ?_⟩
      have hm := interior_mix hK hxs hy hap hb hab
      rw [smul_add, ← mul_smul] at hm
      rw [show a • x + b • y + (a * s) • u =
        a • x + (a * s) • u + b • y by abel]
      exact hm
    · have ha0 : a = 0 := le_antisymm (le_of_not_gt hap) ha
      have hb1 : b = 1 := by linarith
      simpa [ha0, hb1] using hv
  have hsub : X ⊆ A := fun x hx => ⟨hX hx, hU x hx⟩
  intro x hx
  exact (convexHull_min hsub hA hx).2

private lemma hull_of_vertices (hK : IsConvexBody K)
    {X : Set (Pt d)} (hfin : X.Finite) (hX : X ⊆ K)
    (hv : K.extremePoints ℝ ⊆ X) :
    convexHull ℝ X = K := by
  have hc : IsCompact (convexHull ℝ X) := by
    apply Set.Finite.isCompact_convexHull
    exact hfin
  apply Set.Subset.antisymm (convexHull_min hX hK.1)
  have hm : convexHull ℝ (K.extremePoints ℝ) ⊆ convexHull ℝ X :=
    convexHull_mono hv
  have hcl := closure_minimal hm hc.isClosed
  rwa [closure_convexHull_extremePoints hK.2.1 hK.1] at hcl

private lemma lights_of_vertices (hK : IsConvexBody K)
    {X : Set (Pt d)} (hfin : X.Finite) (hX : X ⊆ frontier K)
    (hv : K.extremePoints ℝ ⊆ X) :
    minLights K X = illuminationNumber K := by
  have hXK : X ⊆ K := fun _ hx => boundary_mem hK (hX hx)
  have he := hull_of_vertices hK hfin hXK hv
  obtain ⟨U, hu, hU⟩ := optimal_lights hK hfin hX
  have hfull : IlluminatesSet K U (frontier K) := by
    have hh := lights_on_hull hK hXK hU
    rw [he] at hh
    exact fun x hx => hh x (boundary_mem hK hx)
  have hne : {n : ℕ | ∃ V : Finset (Pt d),
      V.card ≤ n ∧ IlluminatesSet K V (frontier K)}.Nonempty :=
    ⟨U.card, U, le_rfl, hfull⟩
  have hopt : ∃ V : Finset (Pt d),
      V.card ≤ minLights K (frontier K) ∧ IlluminatesSet K V (frontier K) :=
    Nat.sInf_mem hne
  obtain ⟨V, hv', hV⟩ := hopt
  exact le_antisymm
    ((lights_le (U := V) (X := X) (fun x hx => hV x (hX hx))).trans hv')
    ((lights_le hfull).trans hu)

private lemma critical_outside_hull (hK : IsConvexBody K)
    {Z : Finset (Pt d)} (hZ : (Z : Set (Pt d)) ⊆ frontier K)
    (hcrit : IsCriticalSet K Z) {x : Pt d} (hx : x ∈ Z) :
    x ∉ convexHull ℝ ((Z : Set (Pt d)) \ {x}) := by
  intro hm
  let A := (Z : Set (Pt d)) \ {x}
  have hfin : A.Finite := (Finset.finite_toSet Z).diff
  have hbd : A ⊆ frontier K := Set.diff_subset.trans hZ
  have hAK : A ⊆ K := fun _ ha => boundary_mem hK (hbd ha)
  obtain ⟨U, hu, hU⟩ := optimal_lights hK hfin hbd
  have hc : IlluminatesSet K U (Z : Set (Pt d)) := by
    intro y hy
    by_cases he : y = x
    · subst y
      exact lights_on_hull hK hAK hU x hm
    · exact hU y ⟨hy, he⟩
  exact (not_lt_of_ge ((lights_le hc).trans hu)) (hcrit x hx)

private lemma critical_exposure (hK : IsConvexBody K)
    {Z : Finset (Pt d)} (hZ : (Z : Set (Pt d)) ⊆ frontier K)
    (hcrit : IsCriticalSet K Z) {x : Pt d} (hx : x ∈ Z) :
    ∃ f : Pt d →L[ℝ] ℝ, ∀ y ∈ Z, y ≠ x → f x < f y := by
  let A := (Z : Set (Pt d)) \ {x}
  have hfin : A.Finite := (Finset.finite_toSet Z).diff
  have hcomp : IsCompact (convexHull ℝ A) := by
    apply Set.Finite.isCompact_convexHull
    exact hfin
  have hn : x ∉ convexHull ℝ A := critical_outside_hull hK hZ hcrit hx
  obtain ⟨f, u, hfu, hu⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ A) hcomp.isClosed hn
  refine ⟨f, ?_⟩
  intro y hy hne
  have hym : y ∈ A := ⟨hy, hne⟩
  exact hfu.trans (hu y (subset_convexHull ℝ A hym))

private lemma private_sum_card (hK : IsConvexBody K)
    {Z G A : Finset (Pt d)} (hZ : (Z : Set (Pt d)) ⊆ frontier K)
    (hcrit : IsCriticalSet K Z) (hG : G.Nonempty)
    (hA : A ⊆ Z) {x : Pt d} (hx : x ∈ A) :
    (G + A.erase x).card < (G + A).card := by
  obtain ⟨f, hf⟩ := critical_exposure hK hZ hcrit (hA hx)
  obtain ⟨g, hg, hmin⟩ := Finset.exists_min_image G f hG
  have hsub : G + A.erase x ⊆ G + A := by
    intro w hw
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hw
    exact Finset.mem_add.mpr ⟨a, ha, b, (Finset.mem_erase.mp hb).2, rfl⟩
  have hn : g + x ∉ G + A.erase x := by
    intro h
    obtain ⟨a, ha, b, hb, he⟩ := Finset.mem_add.mp h
    obtain ⟨hbx, hba⟩ := Finset.mem_erase.mp hb
    have hlt := hf b (hA hba) hbx
    have hle := hmin a ha
    have he' := congrArg f he
    simp only [map_add] at he'
    linarith
  apply Finset.card_lt_card
  refine ⟨hsub, ?_⟩
  intro hrev
  exact hn (hrev (Finset.mem_add.mpr ⟨g, hg, x, hx, rfl⟩))

private lemma critical_cover_geometry (hK : IsConvexBody K)
    {Z : Finset (Pt d)} (hZ : (Z : Set (Pt d)) ⊆ frontier K)
    (hcrit : IsCriticalSet K Z)
    (hcover : (2 : ℝ) • K ⊆ K + (Z : Set (Pt d))) :
    IsFullDimPolytope K ∧ K.extremePoints ℝ = (Z : Set (Pt d)) ∧
      IsVertexGenerated K ∧ illuminationNumber K = minLights K (Z : Set (Pt d)) := by
  have hZK : (Z : Set (Pt d)) ⊆ K := fun _ hz => boundary_mem hK (hZ hz)
  have hv : K.extremePoints ℝ ⊆ (Z : Set (Pt d)) := by
    intro x hx
    have hm : (2 : ℝ) • x ∈ (2 : ℝ) • K := ⟨x, hx.1, rfl⟩
    obtain ⟨k, hk, z, hz, he⟩ := hcover hm
    change k + z = (2 : ℝ) • x at he
    have hs : x ∈ openSegment ℝ z k := by
      refine ⟨(2 : ℝ)⁻¹, (2 : ℝ)⁻¹, by norm_num, by norm_num, by norm_num, ?_⟩
      rw [← smul_add, add_comm z k, he]
      exact inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0) x
    have hzx : z = x := by
      first
      | exact hx.2 (hZK hz) hk hs
      | exact (hx.2 (hZK hz) hk hs).1
      | exact (mem_extremePoints_iff_left.mp hx).2 (hZK hz) hk hs
    exact hzx ▸ hz
  have hh := hull_of_vertices hK (Finset.finite_toSet Z) hZK hv
  have hi := lights_of_vertices hK (Finset.finite_toSet Z) hZ hv
  have he : K.extremePoints ℝ = (Z : Set (Pt d)) := by
    apply Set.Subset.antisymm hv
    intro x hx
    by_contra hn
    have hv' : K.extremePoints ℝ ⊆ ((Z : Set (Pt d)) \ {x}) := by
      intro y hy
      exact ⟨hv hy, fun he => hn (Set.mem_singleton_iff.mp he ▸ hy)⟩
    have hfin : ((Z : Set (Pt d)) \ {x}).Finite :=
      (Finset.finite_toSet Z).diff
    have hh' := hull_of_vertices hK hfin (Set.diff_subset.trans hZK) hv'
    apply critical_outside_hull hK hZ hcrit hx
    rw [hh']
    exact hZK hx
  refine ⟨⟨⟨Z, hh.symm⟩, hK.2.2⟩, he, ?_, hi.symm⟩
  unfold IsVertexGenerated
  rw [he]
  apply Set.Subset.antisymm _ hcover
  rintro _ ⟨x, hx, z, hz, rfl⟩
  have hm := hK.1 hx (hZK hz)
    (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  refine ⟨(2 : ℝ)⁻¹ • x + (2 : ℝ)⁻¹ • z, hm, ?_⟩
  change (2 : ℝ) • ((2 : ℝ)⁻¹ • x + (2 : ℝ)⁻¹ • z) = x + z
  rw [← smul_add, smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

private lemma parallelotope_lights (hd : 1 ≤ d) (hK : IsConvexBody K)
    {Y : Finset (Pt d)} (hY : (Y : Set (Pt d)) ⊆ frontier K)
    (hpar : IsParallelotope K) (hvert : K.extremePoints ℝ ⊆ (Y : Set (Pt d))) :
    minLights K (Y : Set (Pt d)) = 2 ^ d := by
  have hi := Sec2.parallelotope_illuminationNumber hd hpar
  have he : minLights K (Y : Set (Pt d)) = illuminationNumber K :=
    lights_of_vertices hK (Finset.finite_toSet Y) hY hvert
  exact he.trans hi

private lemma rigidity (hBM : SchneiderBrunnMinkowskiEq)
    (hd : 1 ≤ d) (hK : IsConvexBody K) (hcs : IsCentrallySymmetric K)
    (hΛ : IsFullLattice Λ)
    {Z : Finset (Pt d)} (hZ : (Z : Set (Pt d)) ⊆ frontier K)
    {z : Pt d} (hcoset : ∀ y ∈ Z, y - z ∈ Λ)
    (hM : maxOpenSectionSize (interior K) Λ ≤ 6)
    (hm : minLights K (Z : Set (Pt d)) = 2 ^ d)
    (hcrit : IsCriticalSet K Z)
    (hgood : ∀ t : Pt d, ∀ F : Finset (Pt d),
      (F : Set (Pt d)) = openSection (interior K) Λ t →
      F.card = maxOpenSectionSize (interior K) Λ →
      F.card * minLights K (Z : Set (Pt d)) ≤ (F + Z).card) :
    IsParallelotope K ∧ K.extremePoints ℝ ⊆ (Z : Set (Pt d)) := by
  have hZne : Z.Nonempty := lights_ne_empty (K := K) (by rw [hm]; positivity)
  have hcover := maximal_rigidity_cover hd hK hΛ hZne hZ hcoset hm hgood
  obtain ⟨hp, he, hvg, hi⟩ := critical_cover_geometry hK hZ hcrit hcover
  have hlat : IsLatticePolytope Λ K := by
    obtain ⟨p, hpm⟩ := hZne
    refine ⟨hp, hΛ, p, by rw [he]; exact hpm, ?_⟩
    intro x hx
    rw [he] at hx
    simpa using Λ.sub_mem (hcoset x hx) (hcoset p hpm)
  have hv : normalizedLatticeVolume Λ K ≤ 8 := by
    apply (volume_le_max hK hΛ).trans
    exact_mod_cast (show maxOpenSectionSize (interior K) Λ ≤ 8 by omega)
  have hs := Sec3.theorem_1_2_b_vg_proof hBM hd hlat hcs hvg hv
  exact ⟨hs.2.mp (hi.trans hm), he.subset⟩

end Rigidity

/-- **Theorem 1.5(b) (centrally symmetric `M ≤ 5`):** `V_μ(Y) ≥ m(Y)` and parallelotope
rigidity for `m(Y) = 2^d`. -/
theorem theorem_1_5_b_cs_proof
    (hBM : SchneiderBrunnMinkowskiEq) (hHY : HenningYeoLinear4Uniform)
    {d r : ℕ} (hd : 1 ≤ d) (hr : r ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K) (hcs : IsCentrallySymmetric K)
    {Y : Finset (Fin d → ℝ)} (hYne : Y.Nonempty)
    (hY : (Y : Set (Fin d → ℝ)) ⊆ frontier K)
    {Λ : AddSubgroup (Fin d → ℝ)} (hΛ : IsRankRLattice r Λ)
    (hcoset : ∃ y₀ : Fin d → ℝ, ∀ y ∈ Y, y - y₀ ∈ Λ)
    (hM : maxOpenSectionSize (interior K) Λ ≤ 5) :
    (∀ (μ : Measure (Fin d → ℝ)), IsProbabilityMeasure μ → μ (interior K) = 1 →
      (minLights K (Y : Set (Fin d → ℝ)) : ℝ) ≤
        translateEnvelope μ (Y : Set (Fin d → ℝ))) ∧
    (minLights K (Y : Set (Fin d → ℝ)) = 2 ^ d ↔
      IsParallelotope K ∧ K.extremePoints ℝ ⊆ (Y : Set (Fin d → ℝ))) := by
  constructor
  · exact envelope_lower hd hr hK hYne hY hΛ hcoset
      (fun _ _ hF => five_section_bound hHY hd hr hK hcs hΛ hM hY hF)
  constructor
  · intro hm
    obtain ⟨y₀, hy₀⟩ := hcoset
    obtain ⟨_, _, t, F, hF, hc⟩ := section_facts hr hK hΛ
    have hs := five_section_bound hHY hd hr hK hcs hΛ hM hY hF.subset
    rw [hc] at hs
    have hle := ((Sec5.lemma_5_1_b hd hr hK hYne hY hΛ hy₀ hF).2.2 hc hs).1
    have hrd : r = d := by
      by_contra hn
      have hlt : (2 : ℕ) ^ r < 2 ^ d :=
        pow_lt_pow_right₀ (by decide) (by omega)
      omega
    subst r
    obtain ⟨Z, hZY, hmZ, hcrit⟩ := critical_subset hK hY
    have hZ : (Z : Set (Fin d → ℝ)) ⊆ frontier K := fun _ hx => hY (hZY hx)
    have hzc : ∀ z ∈ Z, z - y₀ ∈ Λ := fun z hz => hy₀ z (hZY hz)
    have hrig := rigidity hBM hd hK hcs hΛ hZ hzc (by omega) (hmZ.trans hm) hcrit
      (fun _ _ he _ => five_section_bound hHY hd le_rfl hK hcs hΛ hM hZ he.subset)
    exact ⟨hrig.1, fun _ hx => hZY (hrig.2 hx)⟩
  · rintro ⟨hp, hv⟩
    exact parallelotope_lights hd hK hY hp hv

/-- **Theorem 1.5(b) (without central symmetry):** `V_μ(Y) ≥ m(Y)` for `M ≤ 3`, or `M ≤ 6`
with all open sections of affine dimension `≤ 2`. -/
theorem theorem_1_5_b_nonsym_proof
    {d r : ℕ} (hd : 1 ≤ d) (hr : r ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {Y : Finset (Fin d → ℝ)} (hYne : Y.Nonempty)
    (hY : (Y : Set (Fin d → ℝ)) ⊆ frontier K)
    {Λ : AddSubgroup (Fin d → ℝ)} (hΛ : IsRankRLattice r Λ)
    (hcoset : ∃ y₀ : Fin d → ℝ, ∀ y ∈ Y, y - y₀ ∈ Λ)
    (hM : maxOpenSectionSize (interior K) Λ ≤ 3 ∨
      (maxOpenSectionSize (interior K) Λ ≤ 6 ∧
        ∀ t : Fin d → ℝ, affineDim (openSection (interior K) Λ t) ≤ 2)) :
    ∀ (μ : Measure (Fin d → ℝ)), IsProbabilityMeasure μ → μ (interior K) = 1 →
      (minLights K (Y : Set (Fin d → ℝ)) : ℝ) ≤
        translateEnvelope μ (Y : Set (Fin d → ℝ)) := by
  apply envelope_lower hd hr hK hYne hY hΛ hcoset
  intro t F hF
  have hi : (F : Set (Fin d → ℝ)) ⊆ interior K := fun _ hx => (hF hx).1
  have hc := section_card_le hr hK hΛ hF
  rcases hM with h3 | ⟨h6, hdim⟩
  · exact Sec5.theorem_1_4_a_planar_proof hd hK hY hi
      (affine_small (hc.trans h3)) (by omega)
  · exact Sec5.theorem_1_4_a_planar_proof hd hK hY hi
      ((affine_mono hF).trans (hdim t)) (hc.trans h6)

section Components

variable {d : ℕ} {K : Set (Fin d → ℝ)} {Z : Finset (Fin d → ℝ)}

private def CompatComp (K : Set (Pt d)) (Z C : Finset (Pt d)) : Prop :=
  ∃ c : (compatGraph K Z).ConnectedComponent,
    C = Z.filter (fun z => ∃ hz : z ∈ Z,
      (compatGraph K Z).connectedComponentMk ⟨z, hz⟩ = c)

private lemma comp_subset {C : Finset (Pt d)} (hC : CompatComp K Z C) :
    C ⊆ Z := by
  obtain ⟨_, rfl⟩ := hC
  exact Finset.filter_subset _ _

private lemma comp_unique {C D : Finset (Pt d)}
    (hC : CompatComp K Z C) (hD : CompatComp K Z D)
    {x y : Pt d} (hx : x ∈ C) (hy : y ∈ D)
    (hxy : x = y ∨ AreCompatible K x y) : C = D := by
  obtain ⟨c, rfl⟩ := hC
  obtain ⟨e, rfl⟩ := hD
  obtain ⟨_, hxz, hxc⟩ := Finset.mem_filter.mp hx
  obtain ⟨_, hyz, hye⟩ := Finset.mem_filter.mp hy
  have heq : (compatGraph K Z).connectedComponentMk ⟨x, hxz⟩ =
      (compatGraph K Z).connectedComponentMk ⟨y, hyz⟩ := by
    rcases hxy with h | h
    · subst y
      rfl
    · have hadj : (compatGraph K Z).Adj ⟨x, hxz⟩ ⟨y, hyz⟩ := h
      exact SimpleGraph.ConnectedComponent.sound hadj.reachable
  have hce := hxc.symm.trans (heq.trans hye)
  rw [hce]

private lemma component_totals (hK : IsConvexBody K)
    (hZ : (Z : Set (Pt d)) ⊆ frontier K) :
    ∃ D : Finset (Finset (Pt d)),
      (∀ C, C ∈ D ↔ CompatComp K Z C) ∧
      minLights K (Z : Set (Pt d)) ≤
        ∑ C ∈ D, minLights K (C : Set (Pt d)) ∧
      ∀ F : Finset (Pt d), SatisfiesReflection K F →
        (∑ C ∈ D, (F + C).card) = (F + Z).card := by
  let D := Z.powerset.filter (CompatComp K Z)
  have hD : ∀ C, C ∈ D ↔ CompatComp K Z C := by
    intro C
    constructor
    · exact fun h => (Finset.mem_filter.mp h).2
    · intro h
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (comp_subset h), h⟩
  have hcover : ∀ z ∈ Z, ∃ C ∈ D, z ∈ C := by
    intro z hz
    let c := (compatGraph K Z).connectedComponentMk ⟨z, hz⟩
    let C := Z.filter (fun y => ∃ hy : y ∈ Z,
      (compatGraph K Z).connectedComponentMk ⟨y, hy⟩ = c)
    exact ⟨C, (hD C).mpr ⟨c, rfl⟩, Finset.mem_filter.mpr ⟨hz, hz, rfl⟩⟩
  have hbd : ∀ C ∈ D, (C : Set (Pt d)) ⊆ frontier K := by
    intro C hC x hx
    exact hZ (comp_subset ((hD C).mp hC) hx)
  refine ⟨D, hD, lights_cover hK D id hcover hbd, ?_⟩
  intro F hrefl
  obtain ⟨p, hp⟩ := hrefl
  let B := fun C : Finset (Pt d) => F + C
  have hun : D.biUnion B = F + Z := by
    ext w
    constructor
    · intro hw
      obtain ⟨C, hc, hwc⟩ := Finset.mem_biUnion.mp hw
      obtain ⟨f, hf, z, hz, rfl⟩ := Finset.mem_add.mp hwc
      exact Finset.mem_add.mpr ⟨f, hf, z, comp_subset ((hD C).mp hc) hz, rfl⟩
    · intro hw
      obtain ⟨f, hf, z, hz, rfl⟩ := Finset.mem_add.mp hw
      obtain ⟨C, hc, hzc⟩ := hcover z hz
      exact Finset.mem_biUnion.mpr ⟨C, hc, Finset.mem_add.mpr ⟨f, hf, z, hzc, rfl⟩⟩
  have hdis : ∀ C ∈ D, ∀ E ∈ D, C ≠ E → Disjoint (B C) (B E) := by
    intro C hc E he hne
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    obtain ⟨f, hf, x, hx, hfx⟩ := Finset.mem_add.mp hw
    obtain ⟨g, hg, y, hy, hgy⟩ := Finset.mem_add.mp hw'
    apply hne
    apply comp_unique ((hD C).mp hc) ((hD E).mp he) hx hy
    by_cases hxy : x = y
    · exact Or.inl hxy
    right
    refine ⟨hxy, p - w, ?_, ?_⟩
    · have heq : p - w = (p - f) - x := by rw [← hfx]; abel
      rw [heq]
      exact light_to_interior (hbd C hc hx) (hp f hf)
    · have heq : p - w = (p - g) - y := by rw [← hgy]; abel
      rw [heq]
      exact light_to_interior (hbd E he hy) (hp g hg)
  rw [← hun]
  exact (Finset.card_biUnion hdis).symm

private lemma coset_cut {P Q : Finset (Pt d)}
    {x y : Pt d} (hx : x ∈ P) (hy : y ∈ P)
    (hxy : x - y ∉ diffGroup (Q : Set (Pt d))) :
    ∃ A B : Finset (Pt d), A ⊆ P ∧ B ⊆ P ∧ x ∈ A ∧ y ∈ B ∧
      A ∪ B = P ∧ Disjoint A B ∧
      (A + Q).card + (B + Q).card = (P + Q).card := by
  let H := diffGroup (Q : Set (Pt d))
  let A := P.filter (fun a => a - x ∈ H)
  let B := P.filter (fun a => a - x ∉ H)
  have hA : A ⊆ P := Finset.filter_subset _ _
  have hB : B ⊆ P := Finset.filter_subset _ _
  have hxA : x ∈ A := Finset.mem_filter.mpr ⟨hx, by simp⟩
  have hyB : y ∈ B := by
    apply Finset.mem_filter.mpr
    refine ⟨hy, ?_⟩
    intro hm
    exact hxy (by simpa using H.neg_mem hm)
  have hun : A ∪ B = P := by
    ext z
    simp [A, B] <;> tauto
  have hdis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro z ha hb
    exact (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2
  have hdis' : Disjoint (A + Q) (B + Q) := by
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    obtain ⟨a, ha, c, hc, he⟩ := Finset.mem_add.mp hw
    obtain ⟨b, hb, e, he', heq⟩ := Finset.mem_add.mp hw'
    have ham := (Finset.mem_filter.mp ha).2
    have hbm := (Finset.mem_filter.mp hb).2
    have hba : b - a = c - e := by
      calc
        b - a = (b + e) - (a + c) + (c - e) := by abel
        _ = c - e := by rw [he, heq, sub_self, zero_add]
    apply hbm
    have hd : b - a ∈ H := hba.symm ▸ diff_mem hc he'
    simpa using H.add_mem hd ham
  have hsum : (A + Q) ∪ (B + Q) = P + Q := by
    ext w
    constructor
    · intro hw
      rcases Finset.mem_union.mp hw with hw | hw
      · obtain ⟨a, ha, q, hq, rfl⟩ := Finset.mem_add.mp hw
        exact Finset.mem_add.mpr ⟨a, hA ha, q, hq, rfl⟩
      · obtain ⟨b, hb, q, hq, rfl⟩ := Finset.mem_add.mp hw
        exact Finset.mem_add.mpr ⟨b, hB hb, q, hq, rfl⟩
    · intro hw
      obtain ⟨a, ha, q, hq, rfl⟩ := Finset.mem_add.mp hw
      rw [← hun] at ha
      rcases Finset.mem_union.mp ha with ha | ha
      · exact Finset.mem_union_left _ (Finset.mem_add.mpr ⟨a, ha, q, hq, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_add.mpr ⟨a, ha, q, hq, rfl⟩)
  refine ⟨A, B, hA, hB, hxA, hyB, hun, hdis, ?_⟩
  rw [← hsum, Finset.card_union_of_disjoint hdis']

private lemma comp_closed {C : Finset (Pt d)} (hC : CompatComp K Z C)
    {x y : Pt d} (hx : x ∈ C) (hy : y ∈ Z)
    (hxy : AreCompatible K x y) : y ∈ C := by
  obtain ⟨c, rfl⟩ := hC
  obtain ⟨_, hxz, hxc⟩ := Finset.mem_filter.mp hx
  have ha : (compatGraph K Z).Adj ⟨x, hxz⟩ ⟨y, hy⟩ := hxy
  exact Finset.mem_filter.mpr
    ⟨hy, hy, (SimpleGraph.ConnectedComponent.sound ha.reachable).symm.trans hxc⟩

private lemma comp_critical (hK : IsConvexBody K)
    (hZ : (Z : Set (Pt d)) ⊆ frontier K) (hcrit : IsCriticalSet K Z)
    {C : Finset (Pt d)} (hC : CompatComp K Z C) :
    IsCriticalSet K C := by
  intro x hx
  let B := (Z : Set (Pt d)) \ (C : Set (Pt d))
  have hcb : (C : Set (Pt d)) ⊆ frontier K :=
    fun _ hy => hZ (comp_subset hC hy)
  have hB : B ⊆ frontier K := Set.diff_subset.trans hZ
  have hcover : (Z : Set (Pt d)) ⊆ (C : Set (Pt d)) ∪ B := by
    intro y hy
    by_cases h : y ∈ C
    · exact Or.inl h
    · exact Or.inr ⟨hy, h⟩
  have hle := lights_subadd hK hcover (Finset.finite_toSet C)
    ((Finset.finite_toSet Z).diff) hcb hB
  have hdel := hcrit x (comp_subset hC hx)
  have hfin : ((Z : Set (Pt d)) \ {x}).Finite := (Finset.finite_toSet Z).diff
  obtain ⟨U, hu, hU⟩ := optimal_lights hK hfin (Set.diff_subset.trans hZ)
  let V := U.filter (fun u => ∃ z ∈ C, Illuminates K u z)
  have hv : V ⊆ U := Finset.filter_subset _ _
  have hvc : IlluminatesSet K V ((C : Set (Pt d)) \ {x}) := by
    rintro y ⟨hy, hne⟩
    obtain ⟨u, hum, hl⟩ := hU y ⟨comp_subset hC hy, hne⟩
    exact ⟨u, Finset.mem_filter.mpr ⟨hum, y, hy, hl⟩, hl⟩
  have hbc : IlluminatesSet K (U \ V) B := by
    rintro y ⟨hy, hny⟩
    have hyx : y ≠ x := by
      intro he
      exact hny (he.symm ▸ hx)
    obtain ⟨u, hum, hl⟩ := hU y ⟨hy, hyx⟩
    refine ⟨u, Finset.mem_sdiff.mpr ⟨hum, ?_⟩, hl⟩
    intro huv
    obtain ⟨_, z, hz, hzu⟩ := Finset.mem_filter.mp huv
    have hzy : z ≠ y := by
      intro he
      exact hny (he ▸ hz)
    exact hny (comp_closed hC hz hy ⟨hzy, u, hzu, hl⟩)
  have h1 := lights_le hvc
  have h2 := lights_le hbc
  have h3 := Finset.card_sdiff_of_subset hv
  have h4 := Finset.card_le_card hv
  omega

private lemma finite_light_patterns (K : Set (Pt d)) (C : Finset (Pt d)) :
    ∃ N : ℕ, ∃ u : Fin N → Pt d,
      ∀ v : Pt d, ∃ i, ∀ x ∈ C, Illuminates K (u i) x ↔ Illuminates K v x := by
  let D : Finset (Finset (Pt d)) := C.powerset.filter
    (fun (A : Finset (Pt d)) =>
      ∃ v : Pt d, ∀ x ∈ C, x ∈ A ↔ Illuminates K v x)
  have hD : ∀ A : ↥D, ∃ v : Pt d, ∀ x ∈ C, x ∈ A.val ↔ Illuminates K v x :=
    fun A => (Finset.mem_filter.mp A.property).2
  choose f hf using hD
  let e := Fintype.equivFin ↥D
  refine ⟨Fintype.card ↥D, fun i => f (e.symm i), ?_⟩
  intro v
  let A := C.filter (fun x => Illuminates K v x)
  have ha : A ∈ D := by
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), v, ?_⟩
    intro x hx
    simp [A, hx]
  let a : ↥D := ⟨A, ha⟩
  refine ⟨e a, ?_⟩
  intro x hx
  change Illuminates K (f (e.symm (e a))) x ↔ Illuminates K v x
  rw [e.symm_apply_apply]
  exact (hf a x hx).symm.trans (by simp [a, A, hx])

private lemma light_edge_tau (hK : IsConvexBody K)
    {C : Finset (Pt d)} (hbd : (C : Set (Pt d)) ⊆ frontier K)
    {N : ℕ} (u : Fin N → Pt d)
    (hu : ∀ v : Pt d, ∃ i, ∀ x ∈ C, Illuminates K (u i) x ↔ Illuminates K v x)
    (edge : Pt d → Finset (Fin N))
    (hedge : ∀ x i, i ∈ edge x ↔ Illuminates K (u i) x)
    {A : Finset (Pt d)} (hA : A ⊆ C) :
    hypergraphTau (A.image edge) = minLights K (A : Set (Pt d)) := by
  have hab : (A : Set (Pt d)) ⊆ frontier K := fun _ hx => hbd (hA hx)
  obtain ⟨V, hv, hV⟩ := optimal_lights hK (Finset.finite_toSet A) hab
  choose index hindex using hu
  let T := V.image index
  have hT : ∀ e ∈ A.image edge, (T ∩ e).Nonempty := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨v, hvm, hl⟩ := hV x hx
    exact ⟨index v, Finset.mem_inter.mpr
      ⟨Finset.mem_image.mpr ⟨v, hvm, rfl⟩,
        (hedge x _).mpr ((hindex v x (hA hx)).mpr hl)⟩⟩
  have hne : {k : ℕ | ∃ B : Finset (Fin N), B.card ≤ k ∧
      ∀ e ∈ A.image edge, (B ∩ e).Nonempty}.Nonempty := ⟨T.card, T, le_rfl, hT⟩
  apply le_antisymm
  · apply le_trans _ (Finset.card_image_le.trans hv : T.card ≤ _)
    unfold hypergraphTau
    exact Nat.sInf_le ⟨T, le_rfl, hT⟩
  · have hopt : ∃ B : Finset (Fin N),
        B.card ≤ hypergraphTau (A.image edge) ∧
        ∀ e ∈ A.image edge, (B ∩ e).Nonempty := Nat.sInf_mem hne
    obtain ⟨B, hb, hB⟩ := hopt
    have hc : IlluminatesSet K (B.image u) (A : Set (Pt d)) := by
      intro x hx
      obtain ⟨i, hi⟩ := hB (edge x) (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
      obtain ⟨hib, hie⟩ := Finset.mem_inter.mp hi
      exact ⟨u i, Finset.mem_image.mpr ⟨i, hib, rfl⟩, (hedge x i).mp hie⟩
    exact (lights_le hc).trans (Finset.card_image_le.trans hb)

private lemma component_size (hSt : StehlikTauCritical)
    (hK : IsConvexBody K)
    (hZ : (Z : Set (Pt d)) ⊆ frontier K) (hcrit : IsCriticalSet K Z)
    {C : Finset (Pt d)} (hC : CompatComp K Z C)
    (hm : 2 ≤ minLights K (C : Set (Pt d))) :
    2 * minLights K (C : Set (Pt d)) ≤ C.card + 1 := by
  have hcc := comp_critical hK hZ hcrit hC
  have hbd : (C : Set (Pt d)) ⊆ frontier K := fun _ hx => hZ (comp_subset hC hx)
  have hne : C.Nonempty := lights_ne_empty (K := K) (by omega)
  obtain ⟨N, u, hu⟩ := finite_light_patterns K C
  let edge := fun x : Pt d => Finset.univ.filter (fun i : Fin N => Illuminates K (u i) x)
  have hedge : ∀ x i, i ∈ edge x ↔ Illuminates K (u i) x := by
    intro x i
    simp [edge]
  let E := C.image edge
  have he : ∀ x ∈ C, edge x ∈ E :=
    fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩
  have hEn : E.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨edge x, he x hx⟩
  have hnonempty : ∀ e ∈ E, e.Nonempty := by
    intro e hem
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hem
    obtain ⟨w, hw⟩ := hK.2.2
    obtain ⟨i, hi⟩ := hu (w - x)
    exact ⟨i, (hedge x i).mpr ((hi x hx).mpr (light_to_interior (hbd hx) hw))⟩
  have hanti : ∀ x ∈ C, ∀ y ∈ C, edge x ⊆ edge y → x = y := by
    intro x hx y hy hsub
    by_contra hxy
    have hf : ((C : Set (Pt d)) \ {y}).Finite := (Finset.finite_toSet C).diff
    obtain ⟨V, hv, hV⟩ := optimal_lights hK hf (Set.diff_subset.trans hbd)
    have hc : IlluminatesSet K V (C : Set (Pt d)) := by
      intro z hz
      by_cases hzy : z = y
      · subst z
        obtain ⟨v, hvm, hl⟩ := hV x ⟨hx, hxy⟩
        obtain ⟨i, hi⟩ := hu v
        have him := (hedge x i).mpr ((hi x hx).mpr hl)
        exact ⟨v, hvm, (hi y hy).mp ((hedge y i).mp (hsub him))⟩
      · exact hV z ⟨hz, hzy⟩
    exact (not_lt_of_ge ((lights_le hc).trans hv)) (hcc y hy)
  have hcontain : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ⊆ e₂ → e₁ = e₂ := by
    intro e₁ h₁ e₂ h₂ hsub
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h₂
    exact congrArg edge (hanti x hx y hy hsub)
  have htau : hypergraphTau E = minLights K (C : Set (Pt d)) :=
    light_edge_tau hK hbd u hu edge hedge (Finset.Subset.refl C)
  have hdelete : ∀ e ∈ E, hypergraphTau (E.erase e) < hypergraphTau E := by
    intro e hem
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hem
    have her : E.erase (edge x) = (C.erase x).image edge := by
      ext a
      constructor
      · intro ha
        obtain ⟨hne', ham⟩ := Finset.mem_erase.mp ha
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ham
        have hyx : y ≠ x := fun h => hne' (congrArg edge h)
        exact Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨hyx, hy⟩, rfl⟩
      · intro ha
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨hyx, hym⟩ := Finset.mem_erase.mp hy
        refine Finset.mem_erase.mpr ⟨?_, he y hym⟩
        intro heq
        exact hyx (hanti y hym x hx heq.subset)
    rw [her, htau, light_edge_tau hK hbd u hu edge hedge (Finset.erase_subset x C),
      Finset.coe_erase]
    exact hcc x hx
  let vertex := fun (x : Pt d) (hx : x ∈ C) => (⟨edge x, he x hx⟩ : ↥E)
  have hreach : ∀ x ∈ C, ∀ y ∈ C, AreCompatible K x y →
      ∀ hx : x ∈ C, ∀ hy : y ∈ C,
        (hypergraphEdgeGraph E).Reachable (vertex x hx) (vertex y hy) := by
    intro x hx y hy hxy hx' hy'
    obtain ⟨v, hvx, hvy⟩ := hxy.2
    obtain ⟨i, hi⟩ := hu v
    have ha : (hypergraphEdgeGraph E).Adj (vertex x hx') (vertex y hy') := by
      refine ⟨?_, i, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
      · intro heq
        have he' : edge x = edge y := congrArg Subtype.val heq
        exact hxy.1 (hanti x hx y hy he'.subset)
      · exact (hedge x i).mpr ((hi x hx).mpr hvx)
      · exact (hedge y i).mpr ((hi y hy).mpr hvy)
    exact ha.reachable
  have hwalk : ∀ a b : ↥Z, (compatGraph K Z).Walk a b →
      ∀ ha : a.val ∈ C, ∀ hb : b.val ∈ C,
        (hypergraphEdgeGraph E).Reachable (vertex a.val ha) (vertex b.val hb) := by
    intro a b p
    induction p with
    | nil =>
      intro ha hb
      exact ⟨.nil⟩
    | @cons x y z ha _ ih =>
      intro hx hz
      have hy := comp_closed hC hx y.property ha
      exact (hreach _ hx _ hy ha hx hy).trans (ih hy hz)
  have hconn : (hypergraphEdgeGraph E).Connected := by
    letI : Nonempty ↥E := hEn.to_subtype
    constructor
    · intro a b
      obtain ⟨x, hx, hxa⟩ := Finset.mem_image.mp a.property
      obtain ⟨y, hy, hyb⟩ := Finset.mem_image.mp b.property
      have hxa' : vertex x hx = a := Subtype.ext hxa
      have hyb' : vertex y hy = b := Subtype.ext hyb
      rw [← hxa', ← hyb']
      have hxz := comp_subset hC hx
      have hyz := comp_subset hC hy
      have hr : (compatGraph K Z).Reachable ⟨x, hxz⟩ ⟨y, hyz⟩ := by
        obtain ⟨c, hc⟩ := hC
        have hx' := hx
        have hy' := hy
        rw [hc] at hx' hy'
        obtain ⟨_, _, hxc⟩ := Finset.mem_filter.mp hx'
        obtain ⟨_, _, hyc⟩ := Finset.mem_filter.mp hy'
        exact SimpleGraph.ConnectedComponent.exact (hxc.trans hyc.symm)
      obtain ⟨p⟩ := hr
      exact hwalk _ _ p hx hy
    all_goals infer_instance
  have hs := hSt N E hEn hnonempty hcontain hconn hdelete
  rw [htau] at hs
  have hcard : E.card ≤ C.card := Finset.card_image_le
  omega

private lemma harmonic_small (hK : IsConvexBody K)
    (hZ : (Z : Set (Pt d)) ⊆ frontier K) (hcrit : IsCriticalSet K Z)
    {C S : Finset (Pt d)} (hC : C ⊆ Z)
    (hne : S.Nonempty) (hc : S.card ≤ 3) :
    (if S.card = 1 then 6 else if S.card = 2 then 9 else 11) * C.card ≤
      6 * (S + C).card := by
  let D := fun w : Pt d => C.filter (fun c => w - c ∈ S)
  let wt := fun w : Pt d => 6 / (D w).card
  let k : ℕ := if S.card = 1 then 6 else if S.card = 2 then 9 else 11
  have hinc : ∀ c ∈ C, ∀ s ∈ S, c ∈ D (s + c) := by
    intro c hc s hs
    exact Finset.mem_filter.mpr ⟨hc, by simpa using hs⟩
  have hbound : ∀ w, (D w).card ≤ S.card := by
    intro w
    have hsub : (D w).image (fun c => w - c) ⊆ S := by
      intro t ht
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ht
      exact (Finset.mem_filter.mp hc).2
    have hle := Finset.card_le_card hsub
    have hinj : Function.Injective (fun c : Pt d => w - c) := by
      intro a b he
      simpa using he
    rwa [Finset.card_image_of_injective _ hinj] at hle
  have hlocal : ∀ c ∈ C, k ≤ ∑ s ∈ S, wt (s + c) := by
    intro c hcm
    obtain ⟨f, hf⟩ := critical_exposure hK hZ hcrit (hC hcm)
    have hlt : ∀ s ∈ S, ∀ b ∈ D (s + c), b ≠ c →
        f (s + c - b) < f s := by
      intro s _ b hb hbc
      have hfb := hf b (hC (Finset.mem_filter.mp hb).1) hbc
      rw [map_sub, map_add]
      linarith
    have hwt : ∀ s ∈ S, 2 ≤ wt (s + c) := by
      intro s hs
      have hp : 0 < (D (s + c)).card :=
        Finset.card_pos.mpr ⟨c, hinc c hcm s hs⟩
      apply (Nat.le_div_iff_mul_le hp).mpr
      have hle := hbound (s + c)
      omega
    obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image S f hne
    have hda : (D (a + c)).card ≤ 1 := by
      have hsub : D (a + c) ⊆ {c} := by
        intro b hb
        apply Finset.mem_singleton.mpr
        by_contra hbc
        exact (not_lt_of_ge (hmin _ (Finset.mem_filter.mp hb).2))
          (hlt a ha b hb hbc)
      simpa using Finset.card_le_card hsub
    have hwa : 6 ≤ wt (a + c) := by
      have hp : 0 < (D (a + c)).card :=
        Finset.card_pos.mpr ⟨c, hinc c hcm a ha⟩
      apply (Nat.le_div_iff_mul_le hp).mpr
      omega
    have he₁ := Finset.add_sum_erase S (fun s => wt (s + c)) ha
    by_cases h1 : S.card = 1
    · simp only [k, h1, if_true]
      omega
    have hpS := Finset.card_pos.mpr hne
    have her := Finset.card_erase_of_mem ha
    have hne' : (S.erase a).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨b, hb, hmin'⟩ := Finset.exists_min_image (S.erase a) f hne'
    have hbS := (Finset.mem_erase.mp hb).2
    have hdb : (D (b + c)).card ≤ 2 := by
      have hsub : D (b + c) ⊆ ({c, b + c - a} : Finset (Pt d)) := by
        intro z hz
        by_cases hzc : z = c
        · exact Finset.mem_insert.mpr (Or.inl hzc)
        have hza : b + c - z = a := by
          by_contra hna
          have hm : b + c - z ∈ S.erase a :=
            Finset.mem_erase.mpr ⟨hna, (Finset.mem_filter.mp hz).2⟩
          exact (not_lt_of_ge (hmin' _ hm)) (hlt b hbS z hz hzc)
        have he : z = b + c - a := by
          rw [← hza]
          abel
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr he))
      have hle := Finset.card_le_card hsub
      have h2 := Finset.card_insert_le c ({b + c - a} : Finset (Pt d))
      rw [Finset.card_singleton] at h2
      omega
    have hwb : 3 ≤ wt (b + c) := by
      have hp : 0 < (D (b + c)).card :=
        Finset.card_pos.mpr ⟨c, hinc c hcm b hbS⟩
      apply (Nat.le_div_iff_mul_le hp).mpr
      omega
    have he₂ := Finset.add_sum_erase (S.erase a) (fun s => wt (s + c)) hb
    have hrest : ∑ _s ∈ (S.erase a).erase b, (2 : ℕ) ≤
        ∑ s ∈ (S.erase a).erase b, wt (s + c) := by
      apply Finset.sum_le_sum
      intro s hs
      exact hwt s (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).2
    rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hb, her] at hrest
    unfold k
    split_ifs <;> omega
  have he : ∀ c ∈ C, (∑ s ∈ S, wt (s + c)) =
      ∑ w ∈ S + C, if c ∈ D w then wt w else 0 := by
    intro c hcm
    have hf : (S + C).filter (fun w => c ∈ D w) = S.image (fun s => s + c) := by
      ext w
      constructor
      · intro hw
        have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).2).2
        exact Finset.mem_image.mpr ⟨w - c, h, sub_add_cancel _ _⟩
      · intro hw
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hw
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_add.mpr ⟨s, hs, c, hcm, rfl⟩, hinc c hcm s hs⟩
    rw [← Finset.sum_filter, hf, Finset.sum_image]
    intro a _ b _ hab
    exact add_right_cancel hab
  calc
    k * C.card = ∑ _c ∈ C, k := by simp [Nat.mul_comm]
    _ ≤ ∑ c ∈ C, ∑ s ∈ S, wt (s + c) := Finset.sum_le_sum hlocal
    _ = ∑ c ∈ C, ∑ w ∈ S + C, if c ∈ D w then wt w else 0 :=
      Finset.sum_congr rfl he
    _ = ∑ w ∈ S + C, ∑ c ∈ C, if c ∈ D w then wt w else 0 :=
      Finset.sum_comm
    _ ≤ ∑ _w ∈ S + C, 6 := by
      apply Finset.sum_le_sum
      intro w _
      have hD : C.filter (fun c => c ∈ D w) = D w := by
        ext c
        simp [D]
      rw [← Finset.sum_filter, hD, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      exact Nat.div_mul_le_self 6 (D w).card
    _ = 6 * (S + C).card := by simp [Nat.mul_comm]

private lemma third_unique {C : Finset (Pt d)} (hn : C.card = 3)
    {a b x y : Pt d} (ha : a ∈ C) (hb : b ∈ C) (hx : x ∈ C) (hy : y ∈ C)
    (hab : a ≠ b) (hax : a ≠ x) (hay : a ≠ y)
    (hbx : b ≠ x) (hby : b ≠ y) : x = y := by
  have hb' : b ∈ C.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have hc : ((C.erase a).erase b).card ≤ 1 := by
    rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha, hn]
  apply Finset.card_le_one.mp hc
  · exact Finset.mem_erase.mpr ⟨hbx.symm, Finset.mem_erase.mpr ⟨hax.symm, hx⟩⟩
  · exact Finset.mem_erase.mpr ⟨hby.symm, Finset.mem_erase.mpr ⟨hay.symm, hy⟩⟩

private lemma triple_exhaust {C : Finset (Pt d)} (hn : C.card = 3)
    {a b c : Pt d} (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∀ x ∈ C, x = a ∨ x = b ∨ x = c := by
  intro x hx
  by_cases hxa : x = a
  · exact Or.inl hxa
  by_cases hxb : x = b
  · exact Or.inr (Or.inl hxb)
  exact Or.inr (Or.inr (third_unique hn ha hb hx hc hab
    (Ne.symm hxa) hac (Ne.symm hxb) hbc))

private lemma triple_no_repeat (hK : IsConvexBody K)
    (hZ : (Z : Set (Pt d)) ⊆ frontier K) (hcrit : IsCriticalSet K Z)
    {C : Finset (Pt d)} (hC : C ⊆ Z) (hn : C.card = 3)
    {a e b c f : Pt d} (ha : a ∈ C) (he : e ∈ C) (hb : b ∈ C)
    (hc : c ∈ C) (hf : f ∈ C)
    (hab : a ≠ b) (hac : a ≠ c) (haf : a ≠ f) :
    a + a + e ≠ b + c + f := by
  intro heq
  obtain ⟨g, hg⟩ := critical_exposure hK hZ hcrit (hC ha)
  have hgb := hg b (hC hb) hab.symm
  have hgc := hg c (hC hc) hac.symm
  have hgf := hg f (hC hf) haf.symm
  have hm := congrArg g heq
  simp only [map_add] at hm
  by_cases hea : e = a
  · rw [hea] at hm
    linarith
  by_cases heb : e = b
  · rw [heb] at hm
    linarith
  by_cases hec : e = c
  · rw [hec] at hm
    linarith
  by_cases hef : e = f
  · rw [hef] at hm
    linarith
  have hbc := third_unique hn ha he hb hc (Ne.symm hea) hab hac heb hec
  have hbf := third_unique hn ha he hb hf (Ne.symm hea) hab haf heb hef
  obtain ⟨g', hg'⟩ := critical_exposure hK hZ hcrit (hC hb)
  have hga := hg' a (hC ha) hab
  have hge := hg' e (hC he) heb
  have hm' := congrArg g' heq
  simp only [map_add, ← hbc, ← hbf] at hm'
  linarith

private lemma triple_overlap (hK : IsConvexBody K)
    (hZ : (Z : Set (Pt d)) ⊆ frontier K) (hcrit : IsCriticalSet K Z)
    {C : Finset (Pt d)} (hC : C ⊆ Z) (hn : C.card = 3)
    {x y : Pt d} (hxy : x ≠ y) :
    ((C.image (x + ·)) ∩ (C.image (y + ·))).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro s hs t ht
  obtain ⟨hsx, hsy⟩ := Finset.mem_inter.mp hs
  obtain ⟨htx, hty⟩ := Finset.mem_inter.mp ht
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hsx
  obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp hsy
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp htx
  obtain ⟨e, he, hec⟩ := Finset.mem_image.mp hty
  by_cases hac : a = c
  · rw [hac]
  have hab : a ≠ b := by
    intro h
    subst b
    exact hxy (add_right_cancel hba.symm)
  have hce : c ≠ e := by
    intro h
    subst e
    exact hxy (add_right_cancel hec.symm)
  have hbe : b ≠ e := by
    intro h
    subst e
    exact hac (add_left_cancel (hba.symm.trans hec))
  have heq : a + e = b + c := by
    calc
      a + e = (x + a) - (x + c) + c + e := by abel
      _ = b + c := by rw [← hba, ← hec]; abel
  by_cases hae : a = e
  · subst e
    have hbad := triple_no_repeat hK hZ hcrit hC hn ha hb hb hc hb hab hac hab
    exact (hbad (congrArg (fun z => z + b) heq)).elim
  have hbc := third_unique hn ha he hb hc hae hab hac hbe.symm hce.symm
  subst c
  have hbad := triple_no_repeat hK hZ hcrit hC hn hb ha ha he ha hab.symm hbe hab.symm
  exact (hbad (congrArg (fun z => z + a) heq.symm)).elim

private lemma triple_collision (hK : IsConvexBody K)
    (hZ : (Z : Set (Pt d)) ⊆ frontier K) (hcrit : IsCriticalSet K Z)
    {C S : Finset (Pt d)} (hC : C ⊆ Z) (hn : C.card = 3)
    (hsmall : (S + C).card ≤ 6)
    {x y z : Pt d} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ a ∈ C, ∃ b ∈ C, x + a = y + b := by
  let B := fun w : Pt d => C.image (w + ·)
  have hcard : ∀ w, (B w).card = 3 := by
    intro w
    exact (Finset.card_image_of_injective C
      (show Function.Injective (w + ·) from fun _ _ h => add_left_cancel h)).trans hn
  have hsub : ∀ w ∈ S, B w ⊆ S + C := by
    intro w hw s hs
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
    exact Finset.mem_add.mpr ⟨w, hw, a, ha, rfl⟩
  by_contra! hnone
  have hdis : Disjoint (B x) (B y) := by
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨b, hb, he⟩ := Finset.mem_image.mp hw'
    exact hnone a ha b hb he.symm
  have hxy : (B x ∪ B y).card = 6 := by
    rw [Finset.card_union_of_disjoint hdis, hcard, hcard]
  have hall : B x ∪ B y = S + C := by
    apply Finset.eq_of_subset_of_card_le (Finset.union_subset (hsub x hx) (hsub y hy))
    omega
  have hzsub : B z ⊆ (B x ∩ B z) ∪ (B y ∩ B z) := by
    intro w hw
    have hw' := hsub z hz hw
    rw [← hall] at hw'
    rcases Finset.mem_union.mp hw' with hm | hm
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hm, hw⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hm, hw⟩)
  have hle := (Finset.card_le_card hzsub).trans (Finset.card_union_le _ _)
  have h1 : (B x ∩ B z).card ≤ 1 := triple_overlap hK hZ hcrit hC hn hxz
  have h2 : (B y ∩ B z).card ≤ 1 := triple_overlap hK hZ hcrit hC hn hyz
  rw [hcard] at hle
  omega

private lemma triangle_strict (hK : IsConvexBody K) (hcs : IsCentrallySymmetric K)
    (hZ : (Z : Set (Pt d)) ⊆ frontier K) (hcrit : IsCriticalSet K Z)
    {C S : Finset (Pt d)} (hC : C ⊆ Z)
    (hm : 2 ≤ minLights K (C : Set (Pt d)))
    (hS : (S : Set (Pt d)) ⊆ interior K)
    (hc : S.card = 3) (hn : C.card = 3) :
    6 < (S + C).card := by
  by_contra! hsmall
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have hcx := Finset.card_erase_of_mem hx
  obtain ⟨y, hy'⟩ := Finset.card_pos.mp (show 0 < (S.erase x).card by omega)
  have hcy := Finset.card_erase_of_mem hy'
  obtain ⟨z, hz'⟩ := Finset.card_pos.mp
    (show 0 < ((S.erase x).erase y).card by omega)
  obtain ⟨hyx, hy⟩ := Finset.mem_erase.mp hy'
  obtain ⟨hzy, hz''⟩ := Finset.mem_erase.mp hz'
  obtain ⟨hzx, hz⟩ := Finset.mem_erase.mp hz''
  have hxy := hyx.symm
  have hxz := hzx.symm
  have hyz := hzy.symm
  obtain ⟨a, ha, b, hb, hab⟩ :=
    triple_collision hK hZ hcrit hC hn hsmall hx hy hz hxz hyz
  obtain ⟨c, hcm, e, he, hce⟩ :=
    triple_collision hK hZ hcrit hC hn hsmall hx hz hy hxy hzy
  obtain ⟨p, hp, q, hq, hpq⟩ :=
    triple_collision hK hZ hcrit hC hn hsmall hy hz hx hyx hzx
  have hsingle : ∀ u : Pt d, (∀ w ∈ C, w + u ∈ interior K) → False := by
    intro u hu
    have hcov : IlluminatesSet K {u} (C : Set (Pt d)) := by
      intro w hw
      refine ⟨u, Finset.mem_singleton_self _, ?_⟩
      have hl := light_to_interior (hZ (hC hw)) (hu w hw)
      simpa using hl
    have hle := lights_le hcov
    rw [Finset.card_singleton] at hle
    omega
  obtain ⟨r, hr⟩ := reflection_of_cs hcs hS
  have htriple : ∀ i ∈ C, ∀ j ∈ C, ∀ k ∈ C,
      x + i = y + j → x + i = z + k → False := by
    intro i hi j hj k hk hij hik
    have hij' : i ≠ j := by
      intro h
      subst j
      exact hxy (add_right_cancel hij)
    have hik' : i ≠ k := by
      intro h
      subst k
      exact hxz (add_right_cancel hik)
    have hjk' : j ≠ k := by
      intro h
      subst k
      exact hyz (add_right_cancel (hij.symm.trans hik))
    apply hsingle (r - (x + i))
    intro w hw
    rcases triple_exhaust hn hi hj hk hij' hik' hjk' w hw with h | h | h
    · subst w
      rw [show i + (r - (x + i)) = r - x by abel]
      exact hr x hx
    · subst w
      rw [hij, show j + (r - (y + j)) = r - y by abel]
      exact hr y hy
    · subst w
      rw [hik, show k + (r - (z + k)) = r - z by abel]
      exact hr z hz
  have hneab : a ≠ b := by
    intro h
    subst b
    exact hxy (add_right_cancel hab)
  have hnece : c ≠ e := by
    intro h
    subst e
    exact hxz (add_right_cancel hce)
  have hnepq : p ≠ q := by
    intro h
    subst q
    exact hyz (add_right_cancel hpq)
  have hneac : a ≠ c := by
    intro h
    subst c
    exact htriple a ha b hb e he hab hce
  have hnebp : b ≠ p := by
    intro h
    subst p
    exact htriple a ha b hb q hq hab (hab.trans hpq)
  have hneeq : e ≠ q := by
    intro h
    subst q
    exact htriple c hcm p hp e he (hce.trans hpq.symm) hce
  have hrel : a + e + p = b + c + q := by
    calc
      a + e + p =
          (x + a) - (x + c) + (z + e) + (y + p) - y - z + c := by abel
      _ = b + c + q := by rw [hab, hce, hpq]; abel
  have hneae : a ≠ e := by
    intro h
    subst e
    exact triple_no_repeat hK hZ hcrit hC hn ha hp hb hcm hq
      hneab hneac hneeq hrel
  have hnebc : b ≠ c := by
    intro h
    subst c
    exact triple_no_repeat hK hZ hcrit hC hn hb hq ha he hp
      hneab.symm hnece hnebp hrel.symm
  have hbe : b = e :=
    third_unique hn ha hcm hb he hneac hneab hneae hnebc.symm hnece
  subst e
  apply hsingle (x - b)
  intro w hw
  rcases triple_exhaust hn ha hb hcm hneab hneac hnebc w hw with h | h | h
  · subst w
    have heq : a + (x - b) = y := by
      calc
        a + (x - b) = (x + a) - b := by abel
        _ = y := by rw [hab, add_sub_cancel_right]
    rw [heq]
    exact hS hy
  · subst w
    rw [show b + (x - b) = x by abel]
    exact hS hx
  · subst w
    have heq : c + (x - b) = z := by
      calc
        c + (x - b) = (x + c) - b := by abel
        _ = z := by rw [hce, add_sub_cancel_right]
    rw [heq]
    exact hS hz

private lemma small_strict (hSt : StehlikTauCritical)
    (hd : 1 ≤ d) (hK : IsConvexBody K) (hcs : IsCentrallySymmetric K)
    (hZ : (Z : Set (Pt d)) ⊆ frontier K) (hcrit : IsCriticalSet K Z)
    {C S : Finset (Pt d)} (hC : CompatComp K Z C)
    (hm : 2 ≤ minLights K (C : Set (Pt d)))
    (hS : (S : Set (Pt d)) ⊆ interior K)
    (hne : S.Nonempty) (hc : S.card ≤ 3) :
    S.card * minLights K (C : Set (Pt d)) < (S + C).card := by
  have hsize := component_size hSt hK hZ hcrit hC hm
  have hh := harmonic_small hK hZ hcrit (comp_subset hC) hne hc
  have hp := Finset.card_pos.mpr hne
  by_cases h1 : S.card = 1
  · rw [h1, one_mul]
    simp only [h1, if_true] at hh
    omega
  by_cases h2 : S.card = 2
  · rw [h2]
    simp only [h2, if_true, show (2 : ℕ) ≠ 1 by decide, if_false] at hh
    omega
  have h3 : S.card = 3 := by omega
  rw [h3]
  simp only [if_neg h1, if_neg h2] at hh
  by_cases hsmall : C.card = 3
  · have ht := triangle_strict hK hcs hZ hcrit (comp_subset hC) hm hS h3 hsmall
    omega
  · omega

private lemma component_strict (hHY : HenningYeoLinear4Uniform)
    (hSt : StehlikTauCritical) (hd : 1 ≤ d)
    (hK : IsConvexBody K) (hcs : IsCentrallySymmetric K)
    (hZ : (Z : Set (Pt d)) ⊆ frontier K) (hcrit : IsCriticalSet K Z)
    {F C : Finset (Pt d)} (hF : (F : Set (Pt d)) ⊆ interior K)
    (hc : F.card = 6) (hC : CompatComp K Z C)
    (hm : 2 ≤ minLights K (C : Set (Pt d)))
    (hn : ¬ diffGroup (F : Set (Pt d)) ≤ diffGroup (C : Set (Pt d))) :
    6 * minLights K (C : Set (Pt d)) < (F + C).card := by
  have hex : ∃ x ∈ F, ∃ y ∈ F, x - y ∉ diffGroup (C : Set (Pt d)) := by
    by_contra! h
    exact hn (diff_le h)
  obtain ⟨x, hx, y, hy, hxy⟩ := hex
  obtain ⟨A, B, hA, hB, hxa, hyb, hun, hdis, hsum⟩ := coset_cut hx hy hxy
  have hcard : A.card + B.card = 6 := by
    rw [← Finset.card_union_of_disjoint hdis, hun, hc]
  have hpa := Finset.card_pos.mpr (show A.Nonempty from ⟨x, hxa⟩)
  have hpb := Finset.card_pos.mpr (show B.Nonempty from ⟨y, hyb⟩)
  have hai : (A : Set (Pt d)) ⊆ interior K := fun _ hx => hF (hA hx)
  have hbi : (B : Set (Pt d)) ⊆ interior K := fun _ hx => hF (hB hx)
  have hcb : (C : Set (Pt d)) ⊆ frontier K := fun _ hz => hZ (comp_subset hC hz)
  have ha := Sec5.theorem_1_4_b_proof hHY hd hK hcb hai (by omega)
    (reflection_of_cs hcs hai)
  have hb := Sec5.theorem_1_4_b_proof hHY hd hK hcb hbi (by omega)
    (reflection_of_cs hcs hbi)
  rw [← hsum, ← hcard, Nat.add_mul]
  by_cases h3 : A.card ≤ 3
  · exact Nat.add_lt_add_of_lt_of_le
      (small_strict hSt hd hK hcs hZ hcrit hC hm hai ⟨x, hxa⟩ h3) hb
  · exact Nat.add_lt_add_of_le_of_lt ha
      (small_strict hSt hd hK hcs hZ hcrit hC hm hbi ⟨y, hyb⟩ (by omega))

private lemma compatible_same_coset
    (hK : IsConvexBody K) (hZ : (Z : Set (Pt d)) ⊆ frontier K)
    (hcrit : IsCriticalSet K Z)
    {G : Finset (Pt d)}
    (hupper : (G + Z).card ≤ 6 * minLights K (Z : Set (Pt d)))
    (hgood : ∀ B : Finset (Pt d), B ⊆ Z →
      6 * minLights K (B : Set (Pt d)) ≤ (G + B).card)
    {x y : Pt d} (hx : x ∈ Z) (hy : y ∈ Z)
    (hxy : AreCompatible K x y) :
    x - y ∈ diffGroup (G : Set (Pt d)) := by
  by_contra hn
  obtain ⟨A, B, hA, hB, hxa, hyb, hun, hdis, hsum⟩ := coset_cut hx hy hn
  rw [add_comm A G, add_comm B G, add_comm Z G] at hsum
  have hAb : (A : Set (Pt d)) ⊆ frontier K := fun _ hx => hZ (hA hx)
  have hBb : (B : Set (Pt d)) ⊆ frontier K := fun _ hx => hZ (hB hx)
  have hcover : (Z : Set (Pt d)) ⊆ (A : Set (Pt d)) ∪ (B : Set (Pt d)) := by
    rw [← Finset.coe_union, hun]
  have hle := lights_subadd hK hcover (Finset.finite_toSet A) (Finset.finite_toSet B)
    hAb hBb
  have hga := hgood A hA
  have hgb := hgood B hB
  have heq : minLights K (Z : Set (Pt d)) =
      minLights K (A : Set (Pt d)) + minLights K (B : Set (Pt d)) := by omega
  have hfa : ((A : Set (Pt d)) \ {x}).Finite := (Finset.finite_toSet A).diff
  have hfb : ((B : Set (Pt d)) \ {y}).Finite := (Finset.finite_toSet B).diff
  have hG : G.Nonempty := by
    by_contra hnG
    have hz := hgood Z (Finset.Subset.refl _)
    rw [Finset.not_nonempty_iff_eq_empty.mp hnG] at hz
    have hp := hcrit x hx
    simp at hz
    omega
  have hax : minLights K ((A : Set (Pt d)) \ {x}) <
      minLights K (A : Set (Pt d)) := by
    have hstrict := private_sum_card hK hZ hcrit hG hA hxa
    have hga' := hgood (A.erase x) ((Finset.erase_subset _ _).trans hA)
    rw [Finset.coe_erase] at hga'
    omega
  have hby : minLights K ((B : Set (Pt d)) \ {y}) <
      minLights K (B : Set (Pt d)) := by
    have hstrict := private_sum_card hK hZ hcrit hG hB hyb
    have hgb' := hgood (B.erase y) ((Finset.erase_subset _ _).trans hB)
    rw [Finset.coe_erase] at hgb'
    omega
  obtain ⟨U, hu, hU⟩ := optimal_lights hK hfa (Set.diff_subset.trans hAb)
  obtain ⟨V, hv, hV⟩ := optimal_lights hK hfb (Set.diff_subset.trans hBb)
  obtain ⟨u, hux, huy⟩ := hxy.2
  have hc : IlluminatesSet K (insert u (U ∪ V)) (Z : Set (Pt d)) := by
    intro w hw
    by_cases he : w = x
    · subst w
      exact ⟨u, Finset.mem_insert_self _ _, hux⟩
    by_cases he' : w = y
    · subst w
      exact ⟨u, Finset.mem_insert_self _ _, huy⟩
    rcases hcover hw with ha | hb
    · obtain ⟨v, hm, hi⟩ := hU w ⟨ha, he⟩
      exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_union_left _ hm), hi⟩
    · obtain ⟨v, hm, hi⟩ := hV w ⟨hb, he'⟩
      exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_union_right _ hm), hi⟩
  have hc' := (lights_le hc).trans (Finset.card_insert_le _ _)
  have hcard := Finset.card_union_le U V
  omega

private lemma component_le_good
    (hK : IsConvexBody K) (hZ : (Z : Set (Pt d)) ⊆ frontier K)
    (hcrit : IsCriticalSet K Z)
    {G C : Finset (Pt d)} (hC : CompatComp K Z C)
    (hupper : (G + Z).card ≤ 6 * minLights K (Z : Set (Pt d)))
    (hgood : ∀ B : Finset (Pt d), B ⊆ Z →
      6 * minLights K (B : Set (Pt d)) ≤ (G + B).card) :
    diffGroup (C : Set (Pt d)) ≤ diffGroup (G : Set (Pt d)) := by
  let H := diffGroup (G : Set (Pt d))
  have hwalk : ∀ a b : ↥Z, (compatGraph K Z).Walk a b → a.val - b.val ∈ H := by
    intro a b p
    induction p with
    | nil => simp
    | @cons u v w hadj _ ih =>
      have hm : u.val - v.val ∈ H :=
        compatible_same_coset hK hZ hcrit hupper hgood u.property v.property hadj
      simpa using H.add_mem hm ih
  obtain ⟨c, rfl⟩ := hC
  apply diff_le
  intro x hx y hy
  obtain ⟨_, hxz, hxc⟩ := Finset.mem_filter.mp hx
  obtain ⟨_, hyz, hyc⟩ := Finset.mem_filter.mp hy
  have hr : (compatGraph K Z).Reachable ⟨x, hxz⟩ ⟨y, hyz⟩ :=
    SimpleGraph.ConnectedComponent.exact (hxc.trans hyc.symm)
  obtain ⟨p⟩ := hr
  exact hwalk _ _ p

private lemma trivial_component_bound {F C : Finset (Pt d)}
    (hc : F.card = 6) (hm : minLights K (C : Set (Pt d)) < 2) :
    6 * minLights K (C : Set (Pt d)) ≤ (F + C).card := by
  by_cases hz : minLights K (C : Set (Pt d)) = 0
  · simp [hz]
  obtain ⟨c, hcm⟩ := lights_ne_empty (K := K) (X := C) (by omega)
  have hsub : F.image (· + c) ⊆ F + C := by
    intro w hw
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_add.mpr ⟨f, hf, c, hcm, rfl⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)] at hcard
  omega

private lemma section_in_subgroup {Λ H : AddSubgroup (Pt d)}
    {F : Finset (Pt d)} {t : Pt d}
    (hF : (F : Set (Pt d)) = openSection (interior K) Λ t)
    (hc : F.card = 6)
    (hFH : diffGroup (F : Set (Pt d)) ≤ H) (hHL : H ≤ Λ) :
    ∃ s : Pt d, (openSection (interior K) H s).ncard = 6 := by
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < F.card by omega)
  have hpt : p - t ∈ Λ := by
    have hm : p ∈ (F : Set (Pt d)) := hp
    rw [hF] at hm
    exact hm.2
  have he : openSection (interior K) H p = (F : Set (Pt d)) := by
    ext x
    constructor
    · intro hx
      rw [hF]
      exact ⟨hx.1, by simpa using Λ.add_mem (hHL hx.2) hpt⟩
    · intro hx
      exact ⟨section_inside hF hx, hFH (diff_mem hx hp)⟩
  exact ⟨p, by rw [he, Set.ncard_coe_finset, hc]⟩

end Components

/-- **Theorem 1.5(c):** Structural obstructions at `M = 6` for centrally symmetric `K` with
`m(Y) = 2^d` and critical `Z ⊆ Y`. -/
theorem theorem_1_5_c_proof
    (hBM : SchneiderBrunnMinkowskiEq)
    (hHY : HenningYeoLinear4Uniform) (hSt : StehlikTauCritical)
    {d r : ℕ} (hd : 1 ≤ d) (hr : r ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K) (hcs : IsCentrallySymmetric K)
    {Y Z : Finset (Fin d → ℝ)} (hYne : Y.Nonempty)
    (hY : (Y : Set (Fin d → ℝ)) ⊆ frontier K)
    {Λ : AddSubgroup (Fin d → ℝ)} (hΛ : IsRankRLattice r Λ)
    (hcoset : ∃ y₀ : Fin d → ℝ, ∀ y ∈ Y, y - y₀ ∈ Λ)
    (hM : maxOpenSectionSize (interior K) Λ = 6)
    (hmY : minLights K (Y : Set (Fin d → ℝ)) = 2 ^ d)
    (hZY : Z ⊆ Y) (hmZ : minLights K (Z : Set (Fin d → ℝ)) = 2 ^ d)
    (hcrit : IsCriticalSet K Z) :
    let IsMaxSection (F : Finset (Fin d → ℝ)) : Prop :=
      F.card = 6 ∧ ∃ t : Fin d → ℝ, (F : Set (Fin d → ℝ)) = openSection (interior K) Λ t
    let IsGoodMax (G : Finset (Fin d → ℝ)) : Prop :=
      IsMaxSection G ∧ ∀ B : Finset (Fin d → ℝ), B ⊆ Z →
        6 * minLights K (B : Set (Fin d → ℝ)) ≤ (G + B).card
    let IsCompatComp (C : Finset (Fin d → ℝ)) : Prop :=
      ∃ c : (compatGraph K Z).ConnectedComponent,
        C = Z.filter (fun z => ∃ hz : z ∈ Z, (compatGraph K Z).connectedComponentMk ⟨z, hz⟩ = c)
    let IsNontrivialComp (C : Finset (Fin d → ℝ)) : Prop :=
      IsCompatComp C ∧ 2 ≤ minLights K (C : Set (Fin d → ℝ))
    r = d ∧
    (∀ F C : Finset (Fin d → ℝ), IsMaxSection F → IsNontrivialComp C →
      ¬ (diffGroup (F : Set (Fin d → ℝ)) ≤ diffGroup (C : Set (Fin d → ℝ))) →
      6 * minLights K (C : Set (Fin d → ℝ)) < (F + C).card) ∧
    (∀ F : Finset (Fin d → ℝ), IsMaxSection F →
      (F + Z).card < 6 * minLights K (Z : Set (Fin d → ℝ)) →
      ∃ C : Finset (Fin d → ℝ), IsNontrivialComp C ∧
        (F + C).card < 6 * minLights K (C : Set (Fin d → ℝ)) ∧
        diffGroup (F : Set (Fin d → ℝ)) ≤ diffGroup (C : Set (Fin d → ℝ))) ∧
    (∀ G C : Finset (Fin d → ℝ), IsGoodMax G → IsNontrivialComp C →
      diffGroup (C : Set (Fin d → ℝ)) = diffGroup (G : Set (Fin d → ℝ))) ∧
    (∀ G C : Finset (Fin d → ℝ), IsGoodMax G → IsNontrivialComp C →
      ∀ F : Finset (Fin d → ℝ), IsMaxSection F →
        diffGroup (F : Set (Fin d → ℝ)) ≤ diffGroup (G : Set (Fin d → ℝ)) ∧
        (IsGoodMax F → diffGroup (F : Set (Fin d → ℝ)) = diffGroup (G : Set (Fin d → ℝ)))) ∧
    (¬ (IsParallelotope K ∧ K.extremePoints ℝ ⊆ (Y : Set (Fin d → ℝ))) →
      ∃ F : Finset (Fin d → ℝ), IsMaxSection F ∧
        (F + Z).card < 6 * minLights K (Z : Set (Fin d → ℝ)) ∧
        (affineDim (F : Set (Fin d → ℝ)) = 3 ∨
          (affineDim (F : Set (Fin d → ℝ)) = 4 ∧ IsBalancedTriangles F)) ∧
        ∃ C : Finset (Fin d → ℝ), IsNontrivialComp C ∧
          (∃ k : ℕ, 3 ≤ k ∧ IsRankRLattice k (diffGroup (C : Set (Fin d → ℝ)))) ∧
          ∃ t : Fin d → ℝ,
            (openSection (interior K) (diffGroup (C : Set (Fin d → ℝ))) t).ncard = 6) := by
  intro IsMaxSection IsGoodMax IsCompatComp IsNontrivialComp
  obtain ⟨_, _, t₀, F₀, hF₀, hc₀⟩ := section_facts hr hK hΛ
  have hpow := (theorem_1_5_a_proof hHY hSt hd hr hK hYne hY hΛ hcoset hM.le
    ⟨t₀, F₀, hF₀, hc₀, reflection_of_cs hcs (section_inside hF₀)⟩).1
  have hrd : r = d := by
    by_contra hn
    have hlt : (2 : ℕ) ^ r < 2 ^ d := pow_lt_pow_right₀ (by decide) (by omega)
    omega
  refine ⟨hrd, ?_⟩
  subst r
  obtain ⟨y₀, hy₀⟩ := hcoset
  have hZ : (Z : Set (Fin d → ℝ)) ⊆ frontier K := fun _ hz => hY (hZY hz)
  have hZne : Z.Nonempty := lights_ne_empty (K := K) (by rw [hmZ]; positivity)
  have hzc : ∀ z ∈ Z, z - y₀ ∈ Λ := fun z hz => hy₀ z (hZY hz)
  have hins : ∀ F, IsMaxSection F → (F : Set (Fin d → ℝ)) ⊆ interior K := by
    rintro F ⟨_, t, he⟩
    exact section_inside he
  have hupper : ∀ F, IsMaxSection F →
      (F + Z).card ≤ 6 * minLights K (Z : Set (Fin d → ℝ)) := by
    rintro F ⟨_, t, he⟩
    have h := (Sec5.lemma_5_1_b hd (r := d) le_rfl hK hZne hZ hΛ hzc he).1
    rw [hM, Nat.mul_comm] at h
    rwa [hmZ]
  have hstrict : ∀ F C, IsMaxSection F → IsNontrivialComp C →
      ¬ (diffGroup (F : Set (Fin d → ℝ)) ≤ diffGroup (C : Set (Fin d → ℝ))) →
      6 * minLights K (C : Set (Fin d → ℝ)) < (F + C).card := by
    intro F C hf hc hn
    exact component_strict hHY hSt hd hK hcs hZ hcrit
      (hins F hf) hf.1 hc.1 hc.2 hn
  obtain ⟨D, hD, hcost, hsum⟩ := component_totals hK hZ
  have hcost' : 6 * minLights K (Z : Set (Fin d → ℝ)) ≤
      ∑ C ∈ D, 6 * minLights K (C : Set (Fin d → ℝ)) := by
    rw [← Finset.mul_sum]
    exact Nat.mul_le_mul_left 6 hcost
  have hsum' : ∀ F, IsMaxSection F → (∑ C ∈ D, (F + C).card) = (F + Z).card :=
    fun F hf => hsum F (reflection_of_cs hcs (hins F hf))
  have hbadcomp : ∀ F, IsMaxSection F →
      (F + Z).card < 6 * minLights K (Z : Set (Fin d → ℝ)) →
      ∃ C, IsNontrivialComp C ∧
        (F + C).card < 6 * minLights K (C : Set (Fin d → ℝ)) ∧
        diffGroup (F : Set (Fin d → ℝ)) ≤ diffGroup (C : Set (Fin d → ℝ)) := by
    intro F hf hbad
    have hex : ∃ C ∈ D, (F + C).card < 6 * minLights K (C : Set (Fin d → ℝ)) := by
      by_contra! hn
      have hl := hcost'.trans (Finset.sum_le_sum hn)
      rw [hsum' F hf] at hl
      omega
    obtain ⟨C, hc, hcl⟩ := hex
    have hn : IsNontrivialComp C := by
      refine ⟨(hD C).mp hc, ?_⟩
      by_contra! hm
      exact (not_lt_of_ge (trivial_component_bound hf.1 hm)) hcl
    refine ⟨C, hn, hcl, ?_⟩
    by_contra hneg
    exact (not_lt_of_ge (hstrict F C hf hn hneg).le) hcl
  have hgoodcomp : ∀ G C, IsGoodMax G → IsNontrivialComp C →
      diffGroup (C : Set (Fin d → ℝ)) = diffGroup (G : Set (Fin d → ℝ)) := by
    intro G C hg hc
    have hgu := hupper G hg.1
    apply le_antisymm (component_le_good hK hZ hcrit hc.1 hgu hg.2)
    by_contra hn
    have hless := hstrict G C hg.1 hc hn
    have hall : ∀ A ∈ D, 6 * minLights K (A : Set (Fin d → ℝ)) ≤ (G + A).card :=
      fun A ha => hg.2 A (comp_subset ((hD A).mp ha))
    have hs := Finset.sum_lt_sum hall ⟨C, (hD C).mpr hc.1, hless⟩
    rw [hsum' G hg.1] at hs
    omega
  have hcontain : ∀ G C, IsGoodMax G → IsNontrivialComp C →
      ∀ F, IsMaxSection F →
        diffGroup (F : Set (Fin d → ℝ)) ≤ diffGroup (G : Set (Fin d → ℝ)) ∧
        (IsGoodMax F → diffGroup (F : Set (Fin d → ℝ)) =
          diffGroup (G : Set (Fin d → ℝ))) := by
    intro G C hg hc F hf
    constructor
    · by_contra hn
      have hlt : ∀ A, IsNontrivialComp A →
          6 * minLights K (A : Set (Fin d → ℝ)) < (F + A).card := by
        intro A ha
        apply hstrict F A hf ha
        rwa [hgoodcomp G A hg ha]
      have hall : ∀ A ∈ D, 6 * minLights K (A : Set (Fin d → ℝ)) ≤ (F + A).card := by
        intro A ha
        by_cases h2 : 2 ≤ minLights K (A : Set (Fin d → ℝ))
        · exact (hlt A ⟨(hD A).mp ha, h2⟩).le
        · exact trivial_component_bound hf.1 (lt_of_not_ge h2)
      have hs := Finset.sum_lt_sum hall ⟨C, (hD C).mpr hc.1, hlt C hc⟩
      rw [hsum' F hf] at hs
      have hu := hupper F hf
      omega
    · intro hfg
      exact (hgoodcomp F C hfg hc).symm.trans (hgoodcomp G C hg hc)
  refine ⟨hstrict, hbadcomp, hgoodcomp, hcontain, ?_⟩
  intro hnot
  have hex : ∃ F, IsMaxSection F ∧
      (F + Z).card < 6 * minLights K (Z : Set (Fin d → ℝ)) := by
    by_contra! hn
    have hall : ∀ t : Fin d → ℝ, ∀ F : Finset (Fin d → ℝ),
        (F : Set (Fin d → ℝ)) = openSection (interior K) Λ t →
        F.card = maxOpenSectionSize (interior K) Λ →
        F.card * minLights K (Z : Set (Fin d → ℝ)) ≤ (F + Z).card := by
      intro t F he hc
      have h6 := hc.trans hM
      rw [h6]
      exact hn F ⟨h6, t, he⟩
    obtain ⟨hp, hv⟩ := rigidity hBM hd hK hcs hΛ hZ hzc hM.le hmZ hcrit hall
    exact hnot ⟨hp, fun _ hx => hZY (hv hx)⟩
  obtain ⟨F, hf, hbad⟩ := hex
  have hi := hins F hf
  have hshape := bad_six_shape hd hK hZ hi hf.1 (reflection_of_cs hcs hi) hbad
  obtain ⟨C, hc, _, hfc⟩ := hbadcomp F hf hbad
  have hCL : diffGroup (C : Set (Fin d → ℝ)) ≤ Λ := by
    apply diff_le_coset (t := y₀)
    intro x hx
    exact hzc x (comp_subset (K := K) (Z := Z) hc.1 hx)
  obtain ⟨t, he⟩ := hf.2
  have hsection := section_in_subgroup he hf.1 hfc hCL
  obtain ⟨_, hrl, _⟩ := adapted_sublattice hΛ hCL
  have hdim : affineDim (F : Set (Fin d → ℝ)) ≤ affineDim (C : Set (Fin d → ℝ)) := by
    have hspan : diffGroup (C : Set (Fin d → ℝ)) ≤
        (vectorSpan ℝ (C : Set (Fin d → ℝ))).toAddSubgroup := by
      apply diff_le
      intro x hx y hy
      exact Submodule.subset_span ⟨x, hx, y, hy, rfl⟩
    apply Submodule.finrank_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact hspan (hfc (diff_mem hx hy))
  refine ⟨F, hf, hbad, hshape, C, hc, ⟨_, ?_, hrl⟩, hsection⟩
  rcases hshape with h3 | ⟨h4, _⟩ <;> omega

end LatticeVolumesIllumination.Sec7
