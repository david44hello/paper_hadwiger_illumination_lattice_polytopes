-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LatticeVolumesIllumination.Sec2.PlanarPoly
public import LatticeVolumesIllumination.Sec5.PlanarHexagon
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic

/-!
# Section 5.1: Collinear and Planar Finite-Input Sumsets (Theorem 1.4(a))

Proves `theorem_1_4_a_collinear_proof` and `theorem_1_4_a_planar_proof` (using `lemma_2_2_a_rel`
and `theorem_1_4_a_hexagon_proof`).
-/

open Set Finset
open scoped Pointwise Classical

@[expose] public section

namespace LatticeVolumesIllumination.Sec5

private abbrev Pt (d : ℕ) := Fin d → ℝ

variable {d : ℕ} {K : Set (Fin d → ℝ)}
  {F Y Z : Finset (Fin d → ℝ)}

set_option maxHeartbeats 800000

private lemma lights_le {X : Set (Pt d)} {U : Finset (Pt d)} {n : ℕ}
    (hc : U.card ≤ n) (hu : IlluminatesSet K U X) :
    minLights K X ≤ n := by
  unfold minLights
  apply Nat.sInf_le
  exact ⟨U, hc, hu⟩

private lemma lights_empty :
    minLights K (∅ : Set (Pt d)) = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply lights_le (U := ∅) (by simp)
  intro x hx
  exact False.elim hx

private lemma light_of_inside {x p : Pt d}
    (hx : x ∈ frontier K) (hp : p ∈ interior K) :
    Illuminates K (p - x) x := by
  refine ⟨sub_ne_zero.mpr ?_, 1, zero_lt_one, ?_⟩
  · intro h
    subst p
    exact hx.2 hp
  · simpa using hp

private lemma finite_cover (hK : IsConvexBody K)
    (hY : (Y : Set (Pt d)) ⊆ frontier K) :
    ∃ U : Finset (Pt d), U.card ≤ Y.card ∧
      IlluminatesSet K U (Y : Set (Pt d)) := by
  obtain ⟨p, hp⟩ := hK.2.2
  refine ⟨Y.image (fun y => p - y), Finset.card_image_le, ?_⟩
  intro x hx
  exact ⟨p - x, Finset.mem_image.mpr ⟨x, hx, rfl⟩,
    light_of_inside (hY hx) hp⟩

private lemma lights_le_card (hK : IsConvexBody K)
    (hY : (Y : Set (Pt d)) ⊆ frontier K) :
    minLights K (Y : Set (Pt d)) ≤ Y.card := by
  obtain ⟨U, hu, hc⟩ := finite_cover hK hY
  exact lights_le hu hc

private lemma optimal_cover (hK : IsConvexBody K)
    (hY : (Y : Set (Pt d)) ⊆ frontier K) :
    ∃ U : Finset (Pt d), U.card ≤ minLights K (Y : Set (Pt d)) ∧
      IlluminatesSet K U (Y : Set (Pt d)) := by
  have hn : {n : ℕ | ∃ U : Finset (Pt d), U.card ≤ n ∧
      IlluminatesSet K U (Y : Set (Pt d))}.Nonempty :=
    ⟨Y.card, finite_cover hK hY⟩
  exact Nat.sInf_mem hn

private lemma lights_split (hK : IsConvexBody K)
    {A B : Finset (Pt d)}
    (ha : (A : Set (Pt d)) ⊆ frontier K)
    (hb : (B : Set (Pt d)) ⊆ frontier K)
    (h : ∀ y ∈ Y, y ∈ A ∨ y ∈ B) :
    minLights K (Y : Set (Pt d)) ≤
      minLights K (A : Set (Pt d)) + minLights K (B : Set (Pt d)) := by
  obtain ⟨U, hu, hU⟩ := optimal_cover hK ha
  obtain ⟨V, hv, hV⟩ := optimal_cover hK hb
  apply lights_le (U := U ∪ V)
  · exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add hu hv)
  · intro y hy
    rcases h y hy with hy' | hy'
    · obtain ⟨u, hum, hul⟩ := hU y hy'
      exact ⟨u, Finset.mem_union.mpr (Or.inl hum), hul⟩
    · obtain ⟨v, hvm, hvl⟩ := hV y hy'
      exact ⟨v, Finset.mem_union.mpr (Or.inr hvm), hvl⟩

private lemma lights_remove (hK : IsConvexBody K)
    {T : Finset (Pt d)}
    (ht : (T : Set (Pt d)) ⊆ frontier K)
    {u : Pt d} (h : ∀ y ∈ Y, y ∉ T → Illuminates K u y) :
    minLights K (Y : Set (Pt d)) ≤
      1 + minLights K (T : Set (Pt d)) := by
  obtain ⟨U, hu, hU⟩ := optimal_cover hK ht
  apply lights_le (U := insert u U)
  · have hi := Finset.card_insert_le u U
    omega
  · intro y hy
    by_cases hyt : y ∈ T
    · obtain ⟨v, hv, hl⟩ := hU y hyt
      exact ⟨v, Finset.mem_insert_of_mem hv, hl⟩
    · exact ⟨u, Finset.mem_insert_self _ _, h y hy hyt⟩

private lemma sum_subset {A B : Finset (Pt d)} (h : A ⊆ B) :
    F + A ⊆ F + B := by
  intro x hx
  obtain ⟨f, hf, a, ha, rfl⟩ := Finset.mem_add.mp hx
  exact Finset.mem_add.mpr ⟨f, hf, a, h ha, rfl⟩

private lemma translated_card (F : Finset (Pt d)) (q : Pt d) :
    (F.image (fun f => f + q)).card = F.card := by
  apply Finset.card_image_iff.mpr
  intro a _ b _ h
  exact add_right_cancel h

private lemma translate_subset {q : Pt d} (hq : q ∈ Y) :
    F.image (fun f => f + q) ⊆ F + Y := by
  intro x hx
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_add.mpr ⟨f, hf, q, hq, rfl⟩

private lemma card_add_lower {A B C : Finset (Pt d)}
    (ha : A ⊆ C) (hb : B ⊆ C) (hd : Disjoint A B) :
    A.card + B.card ≤ C.card := by
  rw [← Finset.card_union_of_disjoint hd]
  exact Finset.card_le_card (Finset.union_subset ha hb)

private lemma one_coordinate (hd : 1 ≤ d)
    (W : Submodule ℝ (Pt d)) (hw : Module.finrank ℝ W ≤ 1) :
    ∃ i : Fin d, ∀ v ∈ W, v i = 0 → v = 0 := by
  by_cases he : ∃ v ∈ W, v ≠ 0
  · obtain ⟨v, hv, hv0⟩ := he
    have hex : ∃ i : Fin d, v i ≠ 0 := by
      by_contra! h
      exact hv0 (funext h)
    obtain ⟨i, hi⟩ := hex
    have hle : (ℝ ∙ v) ≤ W := by
      apply Submodule.span_le.mpr
      intro x hx
      have heq : x = v := Set.mem_singleton_iff.mp hx
      rwa [heq]
    have heq : (ℝ ∙ v) = W := by
      by_contra hne
      have hlt := Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_of_ne hle hne)
      rw [finrank_span_singleton hv0] at hlt
      omega
    refine ⟨i, ?_⟩
    intro w hw' hwi
    rw [← heq] at hw'
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hw'
    change t * v i = 0 at hwi
    have ht := (mul_eq_zero.mp hwi).resolve_right hi
    simp [ht]
  · refine ⟨⟨0, by omega⟩, ?_⟩
    intro v hv _
    by_contra hv0
    exact he ⟨v, hv, hv0⟩

private lemma difference_mem {A : Finset (Pt d)} {a b : Pt d}
    (ha : a ∈ A) (hb : b ∈ A) :
    a - b ∈ vectorSpan ℝ (A : Set (Pt d)) := by
  exact vsub_mem_vectorSpan ℝ (show a ∈ (A : Set (Pt d)) from ha)
    (show b ∈ (A : Set (Pt d)) from hb)

private lemma segment_of_coord
    {W : Submodule ℝ (Pt d)} {i : Fin d}
    (hi : ∀ v ∈ W, v i = 0 → v = 0)
    {a b x : Pt d} (hb : b - a ∈ W) (hx : x - a ∈ W)
    (hl : a i ≤ x i) (hr : x i ≤ b i) :
    x ∈ segment ℝ a b := by
  by_cases he : b i = a i
  · have hx0 : x - a = 0 := hi _ hx (by simp only [Pi.sub_apply]; linarith)
    have hxa := sub_eq_zero.mp hx0
    subst x
    exact left_mem_segment ℝ a b
  have hp : 0 < b i - a i :=
    sub_pos.mpr (lt_of_le_of_ne (hl.trans hr) (Ne.symm he))
  let t : ℝ := (x i - a i) / (b i - a i)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl) hp.le
  have ht' : t ≤ 1 := by
    exact (div_le_iff₀ hp).mpr (by linarith)
  have heq : x - a - t • (b - a) = 0 := by
    apply hi
    · exact W.sub_mem hx (W.smul_mem t hb)
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ hp.ne').symm
  have hxa := sub_eq_zero.mp heq
  refine ⟨1 - t, t, sub_nonneg.mpr ht', ht, by ring, ?_⟩
  calc
    (1 - t) • a + t • b = a + t • (b - a) := by module
    _ = x := by rw [← hxa]; abel

private lemma collinear_step (hK : IsConvexBody K)
    (hY : (Y : Set (Pt d)) ⊆ frontier K)
    (hF : (F : Set (Pt d)) ⊆ interior K)
    {i : Fin d}
    (hi : ∀ v ∈ vectorSpan ℝ (F : Set (Pt d)), v i = 0 → v = 0)
    {a q : Pt d} (ha : a ∈ F) (hq : q ∈ Y)
    (ha' : ∀ f ∈ F, a i ≤ f i)
    (hq' : ∀ y ∈ Y, q i ≤ y i)
    {f g y : Pt d} (hf : f ∈ F) (hg : g ∈ F) (hy : y ∈ Y)
    (he : f + q = g + y) :
    Illuminates K (a - q) y := by
  have hdiff : y + (a - q) - a = f - g := by
    calc
      y + (a - q) - a = (g + y) - (g + q) := by abel
      _ = f - g := by rw [← he]; abel
  have hseg : y + (a - q) ∈ segment ℝ a f := by
    apply segment_of_coord hi (difference_mem hf ha)
    · rw [hdiff]
      exact difference_mem hf hg
    · simp only [Pi.add_apply, Pi.sub_apply]
      linarith [hq' y hy]
    · have hei := congrFun he i
      simp only [Pi.add_apply] at hei
      simp only [Pi.add_apply, Pi.sub_apply]
      linarith [ha' g hg]
  have hin : y + (a - q) ∈ interior K :=
    hK.1.interior.segment_subset (hF ha) (hF hf) hseg
  exact ⟨(light_of_inside (hY hq) (hF ha)).1,
    1, zero_lt_one, by simpa using hin⟩

/-- **Theorem 1.4(a) (collinear):** For arbitrary finite collinear `F ⊂ int(K)` and finite
`Y ⊂ ∂K`, `|F + Y| ≥ |F| m(Y)`. -/
theorem theorem_1_4_a_collinear_proof {d : ℕ} (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {Y F : Finset (Fin d → ℝ)}
    (hY : (Y : Set (Fin d → ℝ)) ⊆ frontier K)
    (hF : (F : Set (Fin d → ℝ)) ⊆ interior K)
    (hcol : affineDim (F : Set (Fin d → ℝ)) ≤ 1) :
    F.card * minLights K (Y : Set (Fin d → ℝ)) ≤ (F + Y).card := by
  by_cases hfe : F.Nonempty
  · obtain ⟨i, hi⟩ := one_coordinate hd
      (vectorSpan ℝ (F : Set (Pt d))) hcol
    obtain ⟨a, ha, ha'⟩ := F.exists_min_image (fun x => x i) hfe
    induction Y using Finset.strongInductionOn with
    | _ Y ih =>
      by_cases hye : Y.Nonempty
      · obtain ⟨q, hq, hq'⟩ := Y.exists_min_image (fun x => x i) hye
        let T := Y.filter (fun y => ¬ Illuminates K (a - q) y)
        have ht : T ⊆ Y := Finset.filter_subset _ _
        have hqt : q ∉ T := by
          intro h
          exact (Finset.mem_filter.mp h).2
            (light_of_inside (hY hq) (hF ha))
        have hlt : T ⊂ Y := by
          refine ⟨ht, ?_⟩
          intro he
          exact hqt (he hq)
        have htK : (T : Set (Pt d)) ⊆ frontier K := fun _ h => hY (ht h)
        have hind := ih T hlt htK
        have hm : minLights K (Y : Set (Pt d)) ≤
            1 + minLights K (T : Set (Pt d)) := by
          apply lights_remove hK htK (u := a - q)
          intro y hy hyt
          by_contra hn
          exact hyt (Finset.mem_filter.mpr ⟨hy, hn⟩)
        have hdis : Disjoint (F.image (fun f => f + q)) (F + T) := by
          rw [Finset.disjoint_left]
          intro x hx hx'
          obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨g, hg, y, hy, he⟩ := Finset.mem_add.mp hx'
          exact (Finset.mem_filter.mp hy).2
            (collinear_step hK hY hF hi ha hq ha' hq' hf hg (ht hy) he.symm)
        have hcount := card_add_lower (translate_subset (F := F) hq)
          (sum_subset (F := F) ht) hdis
        rw [translated_card] at hcount
        calc
          F.card * minLights K (Y : Set (Pt d))
              ≤ F.card * (1 + minLights K (T : Set (Pt d))) :=
                Nat.mul_le_mul_left _ hm
          _ = F.card + F.card * minLights K (T : Set (Pt d)) := by
                rw [Nat.mul_add, Nat.mul_one]
          _ ≤ F.card + (F + T).card := Nat.add_le_add_left hind _
          _ ≤ (F + Y).card := hcount
      · have hem := Finset.not_nonempty_iff_eq_empty.mp hye
        subst Y
        simp [lights_empty]
  · have hem := Finset.not_nonempty_iff_eq_empty.mp hfe
    subst F
    simp

private lemma interior_mix (hK : IsConvexBody K)
    {x y : Pt d} (hx : x ∈ interior K) (hy : y ∈ K)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • x + b • y ∈ interior K := by
  let f : Pt d → Pt d := fun z => a⁻¹ • (z - b • y)
  have hf : Continuous f := by
    unfold f
    fun_prop
  have hopen : IsOpen (f ⁻¹' interior K) := isOpen_interior.preimage hf
  have hsub : f ⁻¹' interior K ⊆ K := by
    intro z hz
    have hz' : f z ∈ K := interior_subset hz
    have hm := hK.1 hz' hy ha.le hb hab
    simpa [f, smul_smul, ha.ne'] using hm
  apply interior_maximal hsub hopen
  change a⁻¹ • (a • x + b • y - b • y) ∈ interior K
  simpa [smul_smul, ha.ne'] using hx

private lemma transfer_light (hK : IsConvexBody K)
    {a b u : Pt d} (ha : a ∈ frontier K) (hb : b ∈ frontier K)
    (hu : Illuminates K u a) :
    Illuminates K (u + (b - a)) a := by
  obtain ⟨_, s, hs, hin⟩ := hu
  have hbK : b ∈ K := by
    have hc : b ∈ closure K := hb.1
    rwa [hK.2.1.isClosed.closure_eq] at hc
  let t := s / (1 + s)
  have hpos : 0 < 1 + s := by linarith
  have ht : 0 < t := div_pos hs hpos
  have hab : (1 + s)⁻¹ + t = 1 := by
    unfold t
    field_simp
  have he : a + t • (u + (b - a)) =
      (1 + s)⁻¹ • (a + s • u) + t • b := by
    have ht' : (1 + s)⁻¹ * s = t := by
      unfold t
      ring
    calc
      a + t • (u + (b - a)) =
          (1 - t) • a + t • u + t • b := by module
      _ = (1 + s)⁻¹ • (a + s • u) + t • b := by
        rw [show 1 - t = (1 + s)⁻¹ by linarith, smul_add, smul_smul, ht']
  have hm : a + t • (u + (b - a)) ∈ interior K := by
    rw [he]
    exact interior_mix hK hin hbK (inv_pos.mpr hpos) ht.le hab
  refine ⟨?_, t, ht, hm⟩
  intro h
  rw [h, smul_zero, add_zero] at hm
  exact ha.2 hm

private lemma common_of_collision {a b f g : Pt d}
    (ha : a ∈ frontier K) (hb : b ∈ frontier K)
    (hf : f ∈ interior K) (hg : g ∈ interior K)
    (he : f + a = g + b) :
    ∃ u, Illuminates K u a ∧ Illuminates K u b := by
  have he' : g - a = f - b := by
    calc
      g - a = (g + b) - (a + b) := by abel
      _ = f - b := by rw [← he]; abel
  refine ⟨g - a, light_of_inside ha hg, ?_⟩
  rw [he']
  exact light_of_inside hb hf

private def Separate (K : Set (Pt d)) (Q : Finset (Pt d)) : Prop :=
  ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b →
    ¬ ∃ u, Illuminates K u a ∧ Illuminates K u b

private lemma separate_card {Q : Finset (Pt d)}
    (hq : (Q : Set (Pt d)) ⊆ frontier K)
    (hf : (F : Set (Pt d)) ⊆ interior K)
    (hs : Separate K Q) :
    (F + Q).card = F.card * Q.card := by
  let f : Pt d × Pt d → Pt d := fun p => p.1 + p.2
  have he : (F ×ˢ Q).image f = F + Q := by
    ext x
    constructor
    · intro h
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
      exact Finset.mem_add.mpr ⟨a, ha, b, hb, rfl⟩
    · intro h
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp h
      exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
  have hi : Set.InjOn f (↑(F ×ˢ Q) : Set (Pt d × Pt d)) := by
    rintro ⟨a, b⟩ hab ⟨c, e⟩ hce heq
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    obtain ⟨hc, he'⟩ := Finset.mem_product.mp hce
    change a + b = c + e at heq
    have hbe : b = e := by
      by_contra hne
      exact hs b hb e he' hne
        (common_of_collision (hq hb) (hq he') (hf ha) (hf hc) heq)
    subst e
    have hac := add_right_cancel heq
    subst c
    rfl
  rw [← he, Finset.card_image_iff.mpr hi, Finset.card_product]

private lemma missed_label
    {Q : Finset (Pt d)}
    (hm : Q.card < minLights K (Z : Set (Pt d))) (f : Pt d) :
    ∃ z ∈ Z, ∀ q ∈ Q, ¬ Illuminates K (f - q) z := by
  by_contra! h
  have hl : minLights K (Z : Set (Pt d)) ≤ Q.card := by
    apply lights_le (U := Q.image (fun q => f - q)) Finset.card_image_le
    intro z hz
    obtain ⟨q, hq, hlight⟩ := h z hz
    exact ⟨f - q, Finset.mem_image.mpr ⟨q, hq, rfl⟩, hlight⟩
  omega

private lemma label_ranking (Z : Finset (Pt d)) :
    ∃ r : Pt d → ℕ, Set.InjOn r (Z : Set (Pt d)) := by
  classical
  let e := Fintype.equivFin ↥Z
  let r : Pt d → ℕ := fun z => if h : z ∈ Z then (e ⟨z, h⟩).val else 0
  refine ⟨r, ?_⟩
  intro a ha b hb he
  have ha' : a ∈ Z := ha
  have hb' : b ∈ Z := hb
  have hval : (e ⟨a, ha'⟩).val = (e ⟨b, hb'⟩).val := by
    simpa [r, ha', hb'] using he
  exact congrArg Subtype.val (e.injective (Fin.ext hval))

private lemma reserved_labels (hK : IsConvexBody K)
    (hz : (Z : Set (Pt d)) ⊆ frontier K)
    (hf : (F : Set (Pt d)) ⊆ interior K)
    {Q : Finset (Pt d)} (hq : Q ⊆ Z) (hs : Separate K Q)
    (hm : Q.card < minLights K (Z : Set (Pt d))) :
    F.card * (Q.card + 1) ≤ (F + Z).card := by
  classical
  obtain ⟨r, hr⟩ := label_ranking Z
  let M := fun f : Pt d =>
    Z.filter (fun z => ∀ q ∈ Q, ¬ Illuminates K (f - q) z)
  have hex : ∀ f : Pt d, ∃ a ∈ M f, ∀ b ∈ M f, r a ≤ r b := by
    intro f
    obtain ⟨z, hzm, hmiss⟩ := missed_label hm f
    exact (M f).exists_min_image r ⟨z, Finset.mem_filter.mpr ⟨hzm, hmiss⟩⟩
  choose a ha hmin using hex
  have haz : ∀ f, a f ∈ Z := fun f => (Finset.mem_filter.mp (ha f)).1
  have hmiss : ∀ f, ∀ q ∈ Q, ¬ Illuminates K (f - q) (a f) :=
    fun f => (Finset.mem_filter.mp (ha f)).2
  let B := F.image (fun f => f + a f)
  have hB : B ⊆ F + Z := by
    intro x hx
    obtain ⟨f, hfm, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_add.mpr ⟨f, hfm, a f, haz f, rfl⟩
  have hdis : Disjoint (F + Q) B := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨f, hfm, rfl⟩ := Finset.mem_image.mp hx'
    obtain ⟨g, hgm, q, hqm, he⟩ := Finset.mem_add.mp hx
    have he' : a f + (f - q) = g := by
      calc
        a f + (f - q) = (f + a f) - q := by abel
        _ = g := by rw [← he]; abel
    have hne : f - q ≠ 0 := (light_of_inside (hz (hq hqm)) (hf hfm)).1
    apply hmiss f q hqm
    exact ⟨hne, 1, zero_lt_one, by rw [one_smul, he']; exact hf hgm⟩
  have hcross : ∀ f g : Pt d, f + a f = g + a g → a f ∈ M g := by
    intro f g he
    refine Finset.mem_filter.mpr ⟨haz f, ?_⟩
    intro q hqm hl
    have he' : (g - q) + (a g - a f) = f - q := by
      calc
        (g - q) + (a g - a f) = (g + a g) - a f - q := by abel
        _ = f - q := by rw [← he]; abel
    have ht := transfer_light hK (hz (haz f)) (hz (haz g)) hl
    rw [he'] at ht
    exact hmiss f q hqm ht
  have hinj : Set.InjOn (fun f => f + a f) (F : Set (Pt d)) := by
    intro f _ g _ he
    have hle := hmin g (a f) (hcross f g he)
    have hge := hmin f (a g) (hcross g f he.symm)
    have heq : a f = a g := hr (haz f) (haz g) (le_antisymm hge hle)
    change f + a f = g + a g at he
    rw [heq] at he
    exact add_right_cancel he
  have hc : B.card = F.card := Finset.card_image_iff.mpr hinj
  have hqK : (Q : Set (Pt d)) ⊆ frontier K := fun _ h => hz (hq h)
  have hcount := card_add_lower (sum_subset (F := F) hq) hB hdis
  rw [separate_card hqK hf hs, hc] at hcount
  simpa [Nat.mul_add] using hcount

private lemma two_lights_bound (hK : IsConvexBody K)
    (hz : (Z : Set (Pt d)) ⊆ frontier K)
    (hf : (F : Set (Pt d)) ⊆ interior K)
    (hm : minLights K (Z : Set (Pt d)) ≤ 2) :
    F.card * minLights K (Z : Set (Pt d)) ≤ (F + Z).card := by
  by_cases he : Z.Nonempty
  · obtain ⟨q, hq⟩ := he
    by_cases hsmall : minLights K (Z : Set (Pt d)) ≤ 1
    · calc
        F.card * minLights K (Z : Set (Pt d)) ≤ F.card * 1 :=
          Nat.mul_le_mul_left _ hsmall
        _ = (F.image (fun f => f + q)).card := by rw [translated_card, Nat.mul_one]
        _ ≤ (F + Z).card := Finset.card_le_card (translate_subset hq)
    · have hs : Separate K {q} := by
        intro a ha b hb hne
        simp only [Finset.mem_singleton] at ha hb
        exact False.elim (hne (ha.trans hb.symm))
      have hsub : ({q} : Finset (Pt d)) ⊆ Z := by simpa using hq
      have hlt : ({q} : Finset (Pt d)).card <
          minLights K (Z : Set (Pt d)) := by simp; omega
      have hb := reserved_labels hK hz hf hsub hs hlt
      have heq : minLights K (Z : Set (Pt d)) = 2 := by omega
      rw [heq]
      simpa using hb
  · have h := Finset.not_nonempty_iff_eq_empty.mp he
    subst Z
    simp [lights_empty]

private lemma incompatible_three_bound (hK : IsConvexBody K)
    (hz : (Z : Set (Pt d)) ⊆ frontier K)
    (hf : (F : Set (Pt d)) ⊆ interior K)
    (hm : minLights K (Z : Set (Pt d)) = 3)
    {a b : Pt d} (ha : a ∈ Z) (hb : b ∈ Z) (hne : a ≠ b)
    (hinc : ¬ ∃ u, Illuminates K u a ∧ Illuminates K u b) :
    F.card * minLights K (Z : Set (Pt d)) ≤ (F + Z).card := by
  let Q : Finset (Pt d) := {a, b}
  have hq : Q ⊆ Z := by
    intro x hx
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  have hs : Separate K Q := by
    intro x hx y hy hxy
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact False.elim (hxy rfl)
    · exact hinc
    · rintro ⟨u, hu, hv⟩
      exact hinc ⟨u, hv, hu⟩
    · exact False.elim (hxy rfl)
  have hc : Q.card = 2 := by simp [Q, hne]
  have hlt : Q.card < minLights K (Z : Set (Pt d)) := by omega
  have hr := reserved_labels hK hz hf hq hs hlt
  rw [hc] at hr
  rw [hm]
  exact hr

private def AllPairs (K : Set (Pt d)) (Z : Finset (Pt d)) : Prop :=
  ∀ a ∈ Z, ∀ b ∈ Z, a ≠ b →
    ∃ u, Illuminates K u a ∧ Illuminates K u b

private lemma pair_cover (hK : IsConvexBody K)
    (hz : (Z : Set (Pt d)) ⊆ frontier K)
    (hp : AllPairs K Z) {A : Finset (Pt d)} (ha : A ⊆ Z)
    (hc : A.card ≤ 2) :
    minLights K (A : Set (Pt d)) ≤ 1 := by
  have haK : (A : Set (Pt d)) ⊆ frontier K := fun _ h => hz (ha h)
  by_cases hsmall : A.card ≤ 1
  · exact (lights_le_card hK haK).trans hsmall
  have htwo : A.card = 2 := by omega
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp htwo
  have ham : a ∈ Z := ha (by simp)
  have hbm : b ∈ Z := ha (by simp)
  obtain ⟨u, hu, hv⟩ := hp a ham b hbm hab
  apply lights_le (U := {u}) (by simp)
  intro x hx
  refine ⟨u, by simp, ?_⟩
  change x ∈ ({a, b} : Finset (Pt d)) at hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact hu
  · exact hv

private lemma subset_of_size {α : Type*} {S : Finset α} {n : ℕ}
    (h : n ≤ S.card) :
    ∃ T : Finset α, T ⊆ S ∧ T.card = n := by
  classical
  induction n generalizing S with
  | zero =>
    exact ⟨∅, Finset.empty_subset _, rfl⟩
  | succ n ih =>
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    have hle : n ≤ (S.erase x).card := by
      rw [Finset.card_erase_of_mem hx]
      omega
    obtain ⟨T, ht, hc⟩ := ih (S := S.erase x) hle
    have hxT : x ∉ T := by
      intro hxt
      exact (Finset.mem_erase.mp (ht hxt)).1 rfl
    refine ⟨insert x T, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hym
      · exact hx
      · exact (Finset.mem_erase.mp (ht hym)).2
    · simp [hxT, hc]

private lemma pairwise_small (hK : IsConvexBody K)
    (hz : (Z : Set (Pt d)) ⊆ frontier K)
    (hp : AllPairs K Z) (hc : Z.card ≤ 4) :
    minLights K (Z : Set (Pt d)) ≤ 2 := by
  by_cases hsmall : Z.card ≤ 2
  · exact le_trans (lights_le_card hK hz) hsmall
  obtain ⟨A, ha, hca⟩ := subset_of_size
    (show 2 ≤ Z.card by omega)
  let B := Z \ A
  have hb : B ⊆ Z := Finset.sdiff_subset
  have hcb : B.card ≤ 2 := by
    have he := Finset.card_sdiff_add_card_eq_card ha
    unfold B
    omega
  have h1 := pair_cover hK hz hp ha hca.le
  have h2 := pair_cover hK hz hp hb hcb
  have haK : (A : Set (Pt d)) ⊆ frontier K := fun _ h => hz (ha h)
  have hbK : (B : Set (Pt d)) ⊆ frontier K := fun _ h => hz (hb h)
  have hs : ∀ z ∈ Z, z ∈ A ∨ z ∈ B := by
    intro z hzm
    by_cases hza : z ∈ A
    · exact Or.inl hza
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨hzm, hza⟩)
  exact (lights_split hK haK hbK hs).trans (Nat.add_le_add h1 h2)

private lemma four_point_bound (hK : IsConvexBody K)
    (hz : (Z : Set (Pt d)) ⊆ frontier K)
    (hf : (F : Set (Pt d)) ⊆ interior K)
    (hc : Z.card ≤ 4) :
    F.card * minLights K (Z : Set (Pt d)) ≤ (F + Z).card := by
  by_cases hsmall : minLights K (Z : Set (Pt d)) ≤ 2
  · exact two_lights_bound hK hz hf hsmall
  have hmc := lights_le_card hK hz
  by_cases hm : minLights K (Z : Set (Pt d)) = 3
  · by_cases hp : AllPairs K Z
    · exact False.elim (hsmall (pairwise_small hK hz hp hc))
    · unfold AllPairs at hp
      push_neg at hp
      obtain ⟨a, ha, b, hb, hn, hinc⟩ := hp
      apply incompatible_three_bound hK hz hf hm ha hb hn
      rintro ⟨u, hu, hv⟩
      exact hinc u hu hv
  have he : minLights K (Z : Set (Pt d)) = 4 := by omega
  have hzc : Z.card = 4 := by omega
  have hs : Separate K Z := by
    intro a ha b hb hne
    rintro ⟨u, hu, hv⟩
    let A : Finset (Pt d) := {a, b}
    have haZ : A ⊆ Z := by
      intro x hx
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ha
      · exact hb
    have hca : A.card = 2 := by simp [A, hne]
    let T := Z \ A
    have ht : T ⊆ Z := Finset.sdiff_subset
    have htK : (T : Set (Pt d)) ⊆ frontier K := fun _ h => hz (ht h)
    have hct : T.card = 2 := by
      have h := Finset.card_sdiff_add_card_eq_card haZ
      unfold T
      omega
    have hrem : minLights K (Z : Set (Pt d)) ≤
        1 + minLights K (T : Set (Pt d)) := by
      apply lights_remove hK htK (u := u)
      intro x hx hxt
      have hxa : x ∈ A := by
        by_contra hn
        exact hxt (Finset.mem_sdiff.mpr ⟨hx, hn⟩)
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hxa
      rcases hxa with rfl | rfl
      · exact hu
      · exact hv
    have htc := lights_le_card hK htK
    omega
  rw [separate_card hz hf hs]
  exact Nat.mul_le_mul_left _ hmc

private lemma five_point_light_size (hK : IsConvexBody K)
    (hz : (Z : Set (Pt d)) ⊆ frontier K)
    (hp : AllPairs K Z) (hc : Z.card = 5)
    (hm : minLights K (Z : Set (Pt d)) = 3) (u : Pt d) :
    (Z.filter (Illuminates K u)).card ≤ 2 := by
  let A := Z.filter (Illuminates K u)
  have ha : A ⊆ Z := Finset.filter_subset _ _
  let T := Z \ A
  have ht : T ⊆ Z := Finset.sdiff_subset
  have htK : (T : Set (Pt d)) ⊆ frontier K := fun _ h => hz (ht h)
  by_contra h
  have hca : 2 < A.card := Nat.lt_of_not_ge h
  have hct : T.card ≤ 2 := by
    have he := Finset.card_sdiff_add_card_eq_card ha
    unfold T
    omega
  have hl := pair_cover hK hz hp ht hct
  have hrem : minLights K (Z : Set (Pt d)) ≤
      1 + minLights K (T : Set (Pt d)) := by
    apply lights_remove hK htK (u := u)
    intro x hx hxt
    by_contra hn
    apply hxt
    exact Finset.mem_sdiff.mpr ⟨hx, fun hxa => hn (Finset.mem_filter.mp hxa).2⟩
  omega

private def Sharp (Z : Finset (Pt d)) : Prop :=
  ∀ z ∈ Z, ∃ l : Pt d →ₗ[ℝ] ℝ, ∀ y ∈ Z, y ≠ z → l y < l z

private lemma smaller_hull (Y : Finset (Pt d)) :
    ∃ Z : Finset (Pt d), Z ⊆ Y ∧
      (Y : Set (Pt d)) ⊆ convexHull ℝ (Z : Set (Pt d)) ∧
      ∀ z ∈ Z, z ∉ convexHull ℝ (↑(Z.erase z) : Set (Pt d)) := by
  classical
  let A : Finset (Finset (Pt d)) := Y.powerset.filter fun S : Finset (Pt d) =>
    (Y : Set (Pt d)) ⊆ convexHull ℝ (S : Set (Pt d))
  have hy : Y ∈ A :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),
      subset_convexHull ℝ _⟩
  obtain ⟨Z, hz, hmin⟩ := A.exists_min_image Finset.card ⟨Y, hy⟩
  obtain ⟨hzY, hYz⟩ := Finset.mem_filter.mp hz
  have hsub := Finset.mem_powerset.mp hzY
  refine ⟨Z, hsub, hYz, ?_⟩
  intro z hzm hmem
  have hs : (Z : Set (Pt d)) ⊆ convexHull ℝ (↑(Z.erase z) : Set (Pt d)) := by
    intro x hx
    by_cases he : x = z
    · subst x
      exact hmem
    · exact subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨he, hx⟩)
  have hsub' : convexHull ℝ (Z : Set (Pt d)) ⊆
      convexHull ℝ (↑(Z.erase z) : Set (Pt d)) :=
    convexHull_min hs (convex_convexHull ℝ _)
  have her : Z.erase z ∈ A := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_, hYz.trans hsub'⟩
    exact (Finset.erase_subset _ _).trans hsub
  have hle := hmin _ her
  exact (Nat.not_le_of_lt (Finset.card_erase_lt_of_mem hzm)) hle

private lemma sharp_of_minimal
    (h : ∀ z ∈ Z, z ∉ convexHull ℝ (↑(Z.erase z) : Set (Pt d))) :
    Sharp Z := by
  intro z hz
  let S : Set (Pt d) := ↑(Z.erase z)
  have hc : IsCompact (convexHull ℝ S) :=
    (Finset.finite_toSet (Z.erase z)).isCompact_convexHull ℝ
  obtain ⟨l, t, hl, hlt⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ S) hc.isClosed (h z hz)
  refine ⟨l.toLinearMap, ?_⟩
  intro y hy hne
  have hym : y ∈ S := Finset.mem_erase.mpr ⟨hne, hy⟩
  exact lt_trans (hl y (subset_convexHull ℝ S hym)) hlt

private lemma hull_covered (hK : IsConvexBody K)
    (hz : (Z : Set (Pt d)) ⊆ frontier K)
    {U : Finset (Pt d)}
    (hu : IlluminatesSet K U (Z : Set (Pt d))) :
    IlluminatesSet K U (convexHull ℝ (Z : Set (Pt d))) := by
  let S : Set (Pt d) := {x | x ∈ K ∧ ∃ u ∈ U, Illuminates K u x}
  have hsub : (Z : Set (Pt d)) ⊆ S := by
    intro z hzm
    have hk : z ∈ closure K := (hz hzm).1
    rw [hK.2.1.isClosed.closure_eq] at hk
    exact ⟨hk, hu z hzm⟩
  have hconv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    refine ⟨hK.1 hx.1 hy.1 ha hb hab, ?_⟩
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      simpa [ha0, hb1] using hy.2
    · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      obtain ⟨u, hum, hne, s, hs, hin⟩ := hx.2
      refine ⟨u, hum, hne, a * s, mul_pos hap hs, ?_⟩
      have he : a • x + b • y + (a * s) • u =
          a • (x + s • u) + b • y := by module
      rw [he]
      exact interior_mix hK hin hy.1 hap hb hab
  intro x hx
  exact (convexHull_min hsub hconv hx).2

private lemma lights_hull_le (hK : IsConvexBody K)
    (hz : (Z : Set (Pt d)) ⊆ frontier K)
    (hsub : (Y : Set (Pt d)) ⊆ convexHull ℝ (Z : Set (Pt d))) :
    minLights K (Y : Set (Pt d)) ≤ minLights K (Z : Set (Pt d)) := by
  obtain ⟨U, hc, hu⟩ := optimal_cover hK hz
  apply lights_le hc
  intro x hx
  exact hull_covered hK hz hu x (hsub hx)

private lemma partition_sumsets
    {A B : Finset (Pt d)}
    (hsep : ∀ a ∈ A, ∀ b ∈ B, a - b ∉ vectorSpan ℝ (F : Set (Pt d))) :
    Disjoint (F + A) (F + B) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨f, hf, a, ha, rfl⟩ := Finset.mem_add.mp hx
  obtain ⟨g, hg, b, hb, he⟩ := Finset.mem_add.mp hx'
  have he' : a - b = g - f := by
    calc
      a - b = (f + a) - (f + b) := by abel
      _ = g - f := by rw [← he]; abel
  apply hsep a ha b hb
  rw [he']
  exact difference_mem hg hf

private lemma plane_reduction (hK : IsConvexBody K)
    (hY : (Y : Set (Pt d)) ⊆ frontier K)
    (hlocal : ∀ A : Finset (Pt d),
      (A : Set (Pt d)) ⊆ frontier K →
      (∀ x ∈ A, ∀ y ∈ A, x - y ∈ vectorSpan ℝ (F : Set (Pt d))) →
      F.card * minLights K (A : Set (Pt d)) ≤ (F + A).card) :
    F.card * minLights K (Y : Set (Pt d)) ≤ (F + Y).card := by
  classical
  let W := vectorSpan ℝ (F : Set (Pt d))
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    by_cases he : Y.Nonempty
    · obtain ⟨q, hq⟩ := he
      let A := Y.filter fun y => y - q ∈ W
      let B := Y \ A
      have ha : A ⊆ Y := Finset.filter_subset _ _
      have hb : B ⊆ Y := Finset.sdiff_subset
      have hqa : q ∈ A := Finset.mem_filter.mpr ⟨hq, by simp⟩
      have hlt : B ⊂ Y := by
        refine ⟨hb, ?_⟩
        intro h
        exact (Finset.mem_sdiff.mp (h hq)).2 hqa
      have haK : (A : Set (Pt d)) ⊆ frontier K := fun _ h => hY (ha h)
      have hbK : (B : Set (Pt d)) ⊆ frontier K := fun _ h => hY (hb h)
      have hpar : ∀ x ∈ A, ∀ y ∈ A, x - y ∈ W := by
        intro x hx y hy
        have h1 := (Finset.mem_filter.mp hx).2
        have h2 := (Finset.mem_filter.mp hy).2
        have heq : x - y = (x - q) - (y - q) := by abel
        rw [heq]
        exact W.sub_mem h1 h2
      have hsep : ∀ x ∈ A, ∀ y ∈ B, x - y ∉ W := by
        intro x hx y hy hxy
        have hx' := (Finset.mem_filter.mp hx).2
        have hy' : y - q ∈ W := by
          rw [show y - q = (x - q) - (x - y) by abel]
          exact W.sub_mem hx' hxy
        exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨hb hy, hy'⟩)
      have hsplit : ∀ y ∈ Y, y ∈ A ∨ y ∈ B := by
        intro y hy
        by_cases hya : y ∈ A
        · exact Or.inl hya
        · exact Or.inr (Finset.mem_sdiff.mpr ⟨hy, hya⟩)
      have hm := lights_split hK haK hbK hsplit
      have h1 := hlocal A haK hpar
      have h2 := ih B hlt hbK
      have hd : Disjoint (F + A) (F + B) := partition_sumsets hsep
      calc
        F.card * minLights K (Y : Set (Pt d))
            ≤ F.card * (minLights K (A : Set (Pt d)) +
                minLights K (B : Set (Pt d))) := Nat.mul_le_mul_left _ hm
        _ = F.card * minLights K (A : Set (Pt d)) +
            F.card * minLights K (B : Set (Pt d)) := Nat.mul_add _ _ _
        _ ≤ (F + A).card + (F + B).card := Nat.add_le_add h1 h2
        _ ≤ (F + Y).card :=
          card_add_lower (sum_subset ha) (sum_subset hb) hd
    · have hem := Finset.not_nonempty_iff_eq_empty.mp he
      subst Y
      simp [lights_empty]

private lemma parallel_hull_span
    {W : Submodule ℝ (Pt d)}
    (hpar : ∀ x ∈ Z, ∀ y ∈ Z, x - y ∈ W) :
    vectorSpan ℝ (convexHull ℝ (Z : Set (Pt d))) ≤ W := by
  by_cases he : Z.Nonempty
  · obtain ⟨q, hq⟩ := he
    let S : Set (Pt d) := {x | x - q ∈ W}
    have hs : (Z : Set (Pt d)) ⊆ S := fun x hx => hpar x hx q hq
    have hc : Convex ℝ S := by
      intro x hx y hy a b ha hb hab
      change a • x + b • y - q ∈ W
      have heq : a • x + b • y - q = a • (x - q) + b • (y - q) := by
        calc
          a • x + b • y - q =
              a • x + b • y - (a + b) • q := by rw [hab, one_smul]
          _ = a • (x - q) + b • (y - q) := by module
      rw [heq]
      exact W.add_mem (W.smul_mem _ hx) (W.smul_mem _ hy)
    have hsub := convexHull_min hs hc
    unfold vectorSpan
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, y, hy, rfl⟩
    change x - y ∈ W
    rw [show x - y = (x - q) - (y - q) by abel]
    exact W.sub_mem (hsub hx) (hsub hy)
  · have h := Finset.not_nonempty_iff_eq_empty.mp he
    subst Z
    simp

private lemma sharp_line_card (hd : 1 ≤ d) (hsharp : Sharp Z)
    (hcol : affineDim (convexHull ℝ (Z : Set (Pt d))) ≤ 1) :
    Z.card ≤ 2 := by
  classical
  by_cases he : Z.Nonempty
  · let P := convexHull ℝ (Z : Set (Pt d))
    obtain ⟨i, hi⟩ := one_coordinate hd (vectorSpan ℝ P) hcol
    obtain ⟨a, ha, hmin⟩ := Z.exists_min_image (fun z => z i) he
    obtain ⟨b, hb, hmax⟩ := Z.exists_max_image (fun z => z i) he
    have hmem : ∀ z ∈ Z, z ∈ P := fun _ hz => subset_convexHull ℝ _ hz
    have hsub : Z ⊆ ({a, b} : Finset (Pt d)) := by
      intro z hz
      by_cases hza : z = a
      · simp [hza]
      by_cases hzb : z = b
      · simp [hzb]
      have hba : b - a ∈ vectorSpan ℝ P :=
        vsub_mem_vectorSpan ℝ (hmem b hb) (hmem a ha)
      have hxa : z - a ∈ vectorSpan ℝ P :=
        vsub_mem_vectorSpan ℝ (hmem z hz) (hmem a ha)
      have hseg := segment_of_coord hi hba hxa (hmin z hz) (hmax z hz)
      obtain ⟨l, hl⟩ := hsharp z hz
      have hla := hl a ha (Ne.symm hza)
      have hlb := hl b hb (Ne.symm hzb)
      obtain ⟨s, t, hs, ht, hst, heq⟩ := hseg
      have hlz : s * l a + t * l b = l z := by
        simpa using congrArg l heq
      have h1 := mul_le_mul_of_nonneg_left hla.le hs
      have h2 := mul_le_mul_of_nonneg_left hlb.le ht
      have hsum : s * l z + t * l z = l z := by
        rw [← add_mul, hst, one_mul]
      rcases lt_or_eq_of_le hs with hs' | hs'
      · have h3 := mul_lt_mul_of_pos_left hla hs'
        linarith
      · have ht' : 0 < t := by linarith
        have h3 := mul_lt_mul_of_pos_left hlb ht'
        linarith
    exact (Finset.card_le_card hsub).trans (by
      by_cases hab : a = b <;> simp [hab])
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]

private lemma maximum_mix_eq {a b c s t : ℝ}
    (ha : a ≤ c) (hb : b ≤ c) (hs : 0 < s) (ht : 0 < t)
    (hst : s + t = 1) (he : s * a + t * b = c) :
    a = c ∧ b = c := by
  have hsum : s * c + t * c = c := by
    rw [← add_mul, hst, one_mul]
  have h1 := mul_le_mul_of_nonneg_left ha hs.le
  have h2 := mul_le_mul_of_nonneg_left hb ht.le
  constructor
  · by_contra hn
    have h3 := mul_lt_mul_of_pos_left (lt_of_le_of_ne ha hn) hs
    linarith
  · by_contra hn
    have h3 := mul_lt_mul_of_pos_left (lt_of_le_of_ne hb hn) ht
    linarith

private lemma sharp_hull_max (hsharp : Sharp Z) {z : Pt d} (hz : z ∈ Z) :
    ∃ l : Pt d →ₗ[ℝ] ℝ, ∀ x ∈ convexHull ℝ (Z : Set (Pt d)),
      l x ≤ l z ∧ (l x = l z → x = z) := by
  obtain ⟨l, hl⟩ := hsharp z hz
  let S : Set (Pt d) := {x | l x ≤ l z ∧ (l x = l z → x = z)}
  have hsub : (Z : Set (Pt d)) ⊆ S := by
    intro x hx
    by_cases he : x = z
    · subst x
      exact ⟨le_rfl, fun _ => rfl⟩
    · have hlt := hl x hx he
      exact ⟨hlt.le, fun h => False.elim (hlt.ne h)⟩
  have hc : Convex ℝ S := by
    intro x hx y hy s t hs ht hst
    by_cases hs0 : s = 0
    · have ht1 : t = 1 := by linarith
      simpa [hs0, ht1] using hy
    by_cases ht0 : t = 0
    · have hs1 : s = 1 := by linarith
      simpa [ht0, hs1] using hx
    have hsp : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
    have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    have hsum : s * l z + t * l z = l z := by
      rw [← add_mul, hst, one_mul]
    have h1 := mul_le_mul_of_nonneg_left hx.1 hs
    have h2 := mul_le_mul_of_nonneg_left hy.1 ht
    constructor
    · simp only [map_add, map_smul, smul_eq_mul]
      linarith
    · intro he
      simp only [map_add, map_smul, smul_eq_mul] at he
      obtain ⟨hex, hey⟩ :=
        maximum_mix_eq hx.1 hy.1 hsp htp hst he
      rw [hx.2 hex, hy.2 hey, ← add_smul, hst, one_smul]
  exact ⟨l, fun _ hx => convexHull_min hsub hc hx⟩

private lemma sharp_extreme_points (hsharp : Sharp Z) :
    (Z : Set (Pt d)) =
      (convexHull ℝ (Z : Set (Pt d))).extremePoints ℝ := by
  apply Set.Subset.antisymm
  · intro z hz
    obtain ⟨l, hl⟩ := sharp_hull_max hsharp hz
    have hface : ∀ a ∈ convexHull ℝ (Z : Set (Pt d)),
        ∀ b ∈ convexHull ℝ (Z : Set (Pt d)),
        z ∈ openSegment ℝ a b → a = z ∧ b = z := by
      intro a ha b hb hseg
      obtain ⟨s, t, hs, ht, hst, he⟩ := hseg
      have he' : s * l a + t * l b = l z := by
        simpa only [map_add, map_smul, smul_eq_mul] using congrArg l he
      obtain ⟨hea, heb⟩ :=
        maximum_mix_eq (hl a ha).1 (hl b hb).1 hs ht hst he'
      exact ⟨(hl a ha).2 hea, (hl b hb).2 heb⟩
    refine ⟨subset_convexHull ℝ _ hz, ?_⟩
    intro a ha b hb hseg
    first
    | obtain ⟨ha', hb'⟩ := hface a ha b hb hseg
      simp [ha', hb']
    | obtain ⟨ha', hb'⟩ := hface a b ha hb hseg
      simp [ha', hb']
  · apply extremePoints_convexHull_subset

private lemma sharp_parallelogram_card
    (hsharp : Sharp Z)
    (hpara : IsParallelogram (convexHull ℝ (Z : Set (Pt d)))) :
    Z.card ≤ 4 := by
  classical
  obtain ⟨hd, he⟩ := hpara
  unfold IsParallelotopeFace at he
  rw [hd] at he
  obtain ⟨e, hinj, him⟩ := he
  let corner : (Fin 2 → Bool) → Pt 2 :=
    fun c i => if c i then 1 else 0
  let C := (Finset.univ : Finset (Fin 2 → Bool)).image
    (fun c => e (corner c))
  have hsub : Z ⊆ C := by
    intro z hz
    obtain ⟨l, hl⟩ := sharp_hull_max hsharp hz
    have hzm : z ∈ e '' unitCube 2 := by
      rw [him]
      exact subset_convexHull ℝ _ hz
    obtain ⟨x, hx, hxz⟩ := hzm
    have hmax : ∀ y ∈ unitCube 2, y ≠ x → l (e y) < l z := by
      intro y hy hne
      have hym : e y ∈ convexHull ℝ (Z : Set (Pt d)) := by
        rw [← him]
        exact ⟨y, hy, rfl⟩
      obtain ⟨hle, heq⟩ := hl (e y) hym
      apply lt_of_le_of_ne hle
      intro h
      exact hne (hinj ((heq h).trans hxz.symm))
    have hcoord : ∀ i : Fin 2, x i = 0 ∨ x i = 1 := by
      intro i
      by_contra! hn
      have hxi : 0 ≤ x i ∧ x i ≤ 1 := hx i
      have hx0 : 0 < x i := lt_of_le_of_ne hxi.1 (Ne.symm hn.1)
      have hx1 : x i < 1 := lt_of_le_of_ne hxi.2 hn.2
      let r := min (x i) (1 - x i)
      have hr : 0 < r := lt_min hx0 (by linarith)
      have hr1 : r ≤ x i := min_le_left _ _
      have hr2 : r ≤ 1 - x i := min_le_right _ _
      let v : Pt 2 := fun j => if j = i then r else 0
      have hv : v i = r := by simp [v]
      have hp : v + x ∈ unitCube 2 := by
        intro j
        by_cases hj : j = i
        · subst j
          change 0 ≤ v i + x i ∧ v i + x i ≤ 1
          rw [hv]
          constructor <;> linarith
        · simpa [v, hj] using hx j
      have hm : -v + x ∈ unitCube 2 := by
        intro j
        by_cases hj : j = i
        · subst j
          change 0 ≤ -v i + x i ∧ -v i + x i ≤ 1
          rw [hv]
          constructor <;> linarith
        · simpa [v, hj] using hx j
      have hpne : v + x ≠ x := by
        intro h
        have hi := congrFun h i
        simp only [Pi.add_apply, hv] at hi
        linarith
      have hmne : -v + x ≠ x := by
        intro h
        have hi := congrFun h i
        simp only [Pi.add_apply, Pi.neg_apply, hv] at hi
        linarith
      have hlt1 := hmax _ hp hpne
      have hlt2 := hmax _ hm hmne
      have hep : e (v + x) = e.linear v + e x := e.map_vadd x v
      have hem : e (-v + x) = e.linear (-v) + e x := e.map_vadd x (-v)
      rw [hep, hxz, map_add] at hlt1
      rw [hem, hxz, map_neg, map_add, map_neg] at hlt2
      linarith
    let c : Fin 2 → Bool := fun i => decide (x i = 1)
    have hc : corner c = x := by
      funext i
      rcases hcoord i with hi | hi <;> simp [corner, c, hi]
    exact Finset.mem_image.mpr
      ⟨c, Finset.mem_univ _, by rw [hc]; exact hxz⟩
  calc
    Z.card ≤ C.card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin 2 → Bool)).card := Finset.card_image_le
    _ = 4 := by simp [Fintype.card_fun]

open Filter Topology

private lemma affine_shift {P : Set (Pt d)}
    {x v : Pt d} (hx : x ∈ P) (hv : v ∈ vectorSpan ℝ P) :
    x + v ∈ affineSpan ℝ P := by
  have hv' : v ∈ (affineSpan ℝ P).direction := by
    rw [direction_affineSpan]
    exact hv
  rw [add_comm]
  exact AffineSubspace.vadd_mem_of_mem_direction hv'
    (subset_affineSpan ℝ P hx)

private lemma positive_open_step {V : Set (Pt d)} (ho : IsOpen V)
    {x : Pt d} (hx : x ∈ V) (u : Pt d) :
    ∃ s : ℝ, 0 < s ∧ x + s • u ∈ V := by
  have hc : Continuous (fun t : ℝ => x + t • u) := by fun_prop
  have he : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), x + t • u ∈ V :=
    hc.continuousAt (ho.mem_nhds (by simpa using hx))
  have hp : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  exact (hp.and (he.filter_mono nhdsWithin_le_nhds)).exists

private lemma relative_cover_data {P : Set (Pt d)}
    (hc : IsCompact P) (hconv : Convex ℝ P) (hne : P.Nonempty)
    (hrel : Sec2.relIlluminationNumber P ≤ 3) :
    ∃ V : Set (Pt d), IsOpen V ∧
      (∀ x ∈ affineSpan ℝ P, x ∈ V → x ∈ P) ∧
      ∃ U : Finset (Pt d), U.card ≤ 3 ∧
        ∀ z ∈ P, ∃ u ∈ U, ∃ s : ℝ, 0 < s ∧
          z + s • u ∈ P ∧ z + s • u ∈ V := by
  classical
  let A := affineSpan ℝ P
  let S : Set A := Subtype.val ⁻¹' P
  have hop : IsOpen (interior S) := isOpen_interior
  obtain ⟨V, hV, hVS⟩ :
      ∃ V : Set (Pt d), IsOpen V ∧
        (Subtype.val : A → Pt d) ⁻¹' V = interior S :=
    isOpen_induced_iff.mp hop
  have hvp : ∀ x ∈ affineSpan ℝ P, x ∈ V → x ∈ P := by
    intro x hx hxv
    have hm : (⟨x, hx⟩ : A) ∈ (Subtype.val : A → Pt d) ⁻¹' V := hxv
    rw [hVS] at hm
    have hs : (⟨x, hx⟩ : A) ∈ S := interior_subset hm
    exact hs
  have hvi : ∀ x ∈ intrinsicInterior ℝ P, x ∈ V := by
    rintro x ⟨y, hy, rfl⟩
    change y ∈ (Subtype.val : A → Pt d) ⁻¹' V
    rw [hVS]
    exact hy
  have hfront : ∀ x ∈ intrinsicFrontier ℝ P, x ∈ P := by
    rintro x ⟨y, hy, rfl⟩
    have hclosed : IsClosed S := hc.isClosed.preimage continuous_subtype_val
    have hm : y ∈ closure S := hy.1
    rw [hclosed.closure_eq] at hm
    exact hm
  have hcases : ∀ x ∈ P, x ∈ V ∨ x ∈ intrinsicFrontier ℝ P := by
    intro x hx
    by_cases hxv : x ∈ V
    · exact Or.inl hxv
    · have hxa : x ∈ A := subset_affineSpan ℝ P hx
      have hxs : (⟨x, hxa⟩ : A) ∈ S := hx
      refine Or.inr ⟨⟨x, hxa⟩, ⟨subset_closure hxs, ?_⟩, rfl⟩
      intro hi
      have hm : (⟨x, hxa⟩ : A) ∈ interior S := hi
      rw [← hVS] at hm
      exact hxv hm
  have hri : (intrinsicInterior ℝ P).Nonempty := by
    first
    | exact (hconv.intrinsicInterior_nonempty).mpr hne
    | exact (intrinsicInterior_nonempty hconv).mpr hne
    | exact hconv.intrinsicInterior_nonempty hne
    | exact intrinsicInterior_nonempty hconv hne
  obtain ⟨w, hw⟩ := hri
  have hwv := hvi w hw
  have hwa : w ∈ A := by
    obtain ⟨y, _, rfl⟩ := hw
    exact y.property
  have hwp : w ∈ P := hvp w hwa hwv
  let R := {n : ℕ | ∃ U : Finset (Pt d), U.card ≤ n ∧
    (∀ u ∈ U, u ∈ vectorSpan ℝ P) ∧
    ∀ x ∈ intrinsicFrontier ℝ P, ∃ u ∈ U, Sec2.RelIlluminates P u x}
  have hrne : R.Nonempty := by
    let O : P → Set (Pt d) := fun x =>
      (fun y : Pt d => y + (w - x.val)) ⁻¹' V
    have ho : ∀ x, IsOpen (O x) := by
      intro x
      exact hV.preimage (by fun_prop)
    have hcover : P ⊆ ⋃ x, O x := by
      intro x hx
      refine Set.mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
      change x + (w - x) ∈ V
      rw [show x + (w - x) = w by abel]
      exact hwv
    obtain ⟨T, ht⟩ := hc.elim_finite_subcover O ho hcover
    let U := T.image (fun x => w - x.val)
    refine ⟨U.card, U, le_rfl, ?_, ?_⟩
    · intro u hu
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
      exact vsub_mem_vectorSpan ℝ hwp x.property
    · intro x hx
      have hxp := hfront x hx
      obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht hxp)
      refine ⟨w - y.val, Finset.mem_image.mpr ⟨y, hy, rfl⟩,
        1, zero_lt_one, ?_⟩
      rw [one_smul]
      have hxa := affine_shift hxp
        (show w - y.val ∈ vectorSpan ℝ P from
          vsub_mem_vectorSpan ℝ hwp y.property)
      refine ⟨⟨x + (w - y.val), hxa⟩, ?_, rfl⟩
      change (⟨x + (w - y.val), hxa⟩ : A) ∈ interior S
      rw [← hVS]
      exact hxy
  have hU : ∃ U : Finset (Pt d), U.card ≤ 3 ∧ U.Nonempty ∧
      (∀ u ∈ U, u ∈ vectorSpan ℝ P) ∧
      ∀ x ∈ intrinsicFrontier ℝ P, ∃ u ∈ U, Sec2.RelIlluminates P u x := by
    by_cases he : (intrinsicFrontier ℝ P).Nonempty
    · have hle : sInf R ≤ 3 := by
        unfold Sec2.relIlluminationNumber at hrel
        rw [if_pos he] at hrel
        exact hrel
      obtain ⟨U, hu, hdir, hlight⟩ := Nat.sInf_mem hrne
      obtain ⟨x, hx⟩ := he
      obtain ⟨u, hum, _⟩ := hlight x hx
      exact ⟨U, hu.trans hle, ⟨u, hum⟩, hdir, hlight⟩
    · refine ⟨{0}, by simp, ⟨0, by simp⟩, ?_, ?_⟩
      · intro u hu
        have hu0 := Finset.mem_singleton.mp hu
        rw [hu0]
        exact Submodule.zero_mem _
      · intro x hx
        exact False.elim (he ⟨x, hx⟩)
  obtain ⟨U, hu, hune, hdir, hlight⟩ := hU
  refine ⟨V, hV, hvp, U, hu, ?_⟩
  intro z hz
  have hex : ∃ u ∈ U, ∃ s : ℝ, 0 < s ∧ z + s • u ∈ V := by
    rcases hcases z hz with hv | hf
    · obtain ⟨u, hum⟩ := hune
      exact ⟨u, hum, positive_open_step hV hv u⟩
    · obtain ⟨u, hum, s, hs, hin⟩ := hlight z hf
      exact ⟨u, hum, s, hs, hvi _ hin⟩
  obtain ⟨u, hum, s, hs, hv⟩ := hex
  have ha := affine_shift hz ((vectorSpan ℝ P).smul_mem s (hdir u hum))
  exact ⟨u, hum, s, hs, hvp _ ha hv, hv⟩

private lemma relative_cover_lift (hK : IsConvexBody K)
    (hz : (Z : Set (Pt d)) ⊆ frontier K)
    (hdim : affineDim (convexHull ℝ (Z : Set (Pt d))) = 2)
    (hrel : Sec2.relIlluminationNumber
      (convexHull ℝ (Z : Set (Pt d))) ≤ 3) :
    minLights K (Z : Set (Pt d)) ≤ 3 := by
  classical
  by_cases hne : Z.Nonempty
  · let P := convexHull ℝ (Z : Set (Pt d))
    have hsub : (Z : Set (Pt d)) ⊆ P := subset_convexHull ℝ _
    have hpk : P ⊆ K := by
      apply convexHull_min _ hK.1
      intro x hx
      have hm : x ∈ closure K := (hz hx).1
      rwa [hK.2.1.isClosed.closure_eq] at hm
    have hc : IsCompact P :=
      (Finset.finite_toSet Z).isCompact_convexHull ℝ
    obtain ⟨w, hw⟩ := hne
    have hwp : w ∈ P := hsub hw
    obtain ⟨V, hV, hvp, U, hu, hlight⟩ :=
      relative_cover_data hc (convex_convexHull ℝ _) ⟨w, hwp⟩ hrel
    obtain ⟨p, hp⟩ := hK.2.2
    have hev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ z : ↥Z,
        ∃ u ∈ U, Illuminates K (u + ε • (p - w)) z.val := by
      rw [Filter.eventually_all]
      intro z
      have hzp : z.val ∈ P := hsub z.property
      obtain ⟨u, hum, s, hs, hyp, hyv⟩ := hlight z.val hzp
      let y := z.val + s • u
      have hcont : Continuous (fun ε : ℝ => y + (s * ε) • (z.val - w)) := by
        fun_prop
      have hnear : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ),
          y + (s * ε) • (z.val - w) ∈ V :=
        hcont.continuousAt (hV.mem_nhds (by simpa [y] using hyv))
      have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε :=
        self_mem_nhdsWithin
      filter_upwards [hpos, hnear.filter_mono nhdsWithin_le_nhds] with ε hε hr
      let r := y + (s * ε) • (z.val - w)
      have hdir : z.val - w ∈ vectorSpan ℝ P :=
        vsub_mem_vectorSpan ℝ hzp hwp
      have hra : r ∈ affineSpan ℝ P :=
        affine_shift hyp ((vectorSpan ℝ P).smul_mem (s * ε) hdir)
      have hrk : r ∈ K := hpk (hvp _ hra hr)
      have hden : 0 < 1 + s * ε := by positivity
      have hab : (s * ε) / (1 + s * ε) + 1 / (1 + s * ε) = 1 := by
        field_simp
        <;> ring
      have hm := interior_mix hK hp hrk
        (div_pos (mul_pos hs hε) hden)
        (div_nonneg zero_le_one hden.le) hab
      have heq : z.val + (s / (1 + s * ε)) • (u + ε • (p - w)) =
          ((s * ε) / (1 + s * ε)) • p + (1 / (1 + s * ε)) • r := by
        ext i
        simp only [r, y, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        field_simp
        <;> ring
      have hin : z.val + (s / (1 + s * ε)) • (u + ε • (p - w)) ∈
          interior K := by
        rw [heq]
        exact hm
      refine ⟨u, hum, ?_, s / (1 + s * ε), div_pos hs hden, hin⟩
      intro hzero
      rw [hzero, smul_zero, add_zero] at hin
      exact (hz z.property).2 hin
    obtain ⟨ε, he⟩ := hev.exists
    apply lights_le (U := U.image (fun u => u + ε • (p - w)))
      (Finset.card_image_le.trans hu)
    intro z hzm
    obtain ⟨u, hum, hl⟩ := he ⟨z, hzm⟩
    exact ⟨_, Finset.mem_image.mpr ⟨u, hum, rfl⟩, hl⟩
  · have he := Finset.not_nonempty_iff_eq_empty.mp hne
    subst Z
    simp [lights_empty]

private lemma planar_three_lights (hd : 1 ≤ d) (hK : IsConvexBody K)
    (hz : (Z : Set (Pt d)) ⊆ frontier K)
    (hsharp : Sharp Z)
    (hpar : ∀ x ∈ Z, ∀ y ∈ Z, x - y ∈ vectorSpan ℝ (F : Set (Pt d)))
    (hdim : affineDim (F : Set (Pt d)) ≤ 2)
    (hn : 5 ≤ Z.card) :
    minLights K (Z : Set (Pt d)) ≤ 3 := by
  let P := convexHull ℝ (Z : Set (Pt d))
  have hp : IsPolytope P := ⟨Z, rfl⟩
  have hle : affineDim P ≤ 2 := by
    exact le_trans (Submodule.finrank_mono (parallel_hull_span hpar)) hdim
  have heq : affineDim P = 2 := by
    by_contra h
    have hcol : affineDim P ≤ 1 := by omega
    have hc := sharp_line_card hd hsharp hcol
    omega
  have hnp : ¬ IsParallelogram P := by
    intro h
    have hc := sharp_parallelogram_card hsharp h
    omega
  have hrel := (Sec2.lemma_2_2_a_rel hp heq).1 hnp
  exact relative_cover_lift hK hz heq hrel

private noncomputable def multiplicity {α β : Type*} [DecidableEq β]
    (A : Finset α) (f : α → β) (x : β) : ℕ :=
  (A.filter (fun a => f a = x)).card

private lemma sum_multiplicity {α β : Type*} [DecidableEq β]
    (A : Finset α) (S : Finset β) (f : α → β)
    (h : ∀ a ∈ A, f a ∈ S) (w : β → ℕ) :
    ∑ x ∈ S, multiplicity A f x * w x = ∑ a ∈ A, w (f a) := by
  classical
  calc
    ∑ x ∈ S, multiplicity A f x * w x =
        ∑ x ∈ S, ∑ a ∈ A, if f a = x then w x else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.sum_filter]
      simp [multiplicity]
    _ = ∑ a ∈ A, ∑ x ∈ S, if f a = x then w x else 0 := Finset.sum_comm
    _ = ∑ a ∈ A, w (f a) := by
      apply Finset.sum_congr rfl
      intro a ha
      simp [h a ha]

private lemma total_multiplicity {α β : Type*} [DecidableEq β]
    (A : Finset α) (S : Finset β) (f : α → β)
    (h : ∀ a ∈ A, f a ∈ S) :
    ∑ x ∈ S, multiplicity A f x = A.card := by
  simpa using sum_multiplicity A S f h (fun _ => 1)

private lemma scalar_energy (n : ℕ) :
    5 * n + (if n = 1 then 2 else 0) ≤ n * n + 6 := by
  by_cases h : n = 1
  · simp [h]
  rw [if_neg h, add_zero]
  by_cases hsmall : n ≤ 2
  · interval_cases n <;> norm_num
  · have h1 : 0 ≤ (n - 2) * (n - 3) := Nat.zero_le _
    have h2 : 3 ≤ n := by omega
    nlinarith [Nat.sub_add_cancel (show 2 ≤ n by omega),
      Nat.sub_add_cancel h2]

private lemma energy_lower {α β : Type*} [DecidableEq β]
    (A : Finset α) (S : Finset β) (f : α → β)
    (h : ∀ a ∈ A, f a ∈ S)
    {n : ℕ} (hp : n ≤ (S.filter (fun x => multiplicity A f x = 1)).card) :
    5 * A.card + 2 * n ≤
      (∑ x ∈ S, multiplicity A f x * multiplicity A f x) + 6 * S.card := by
  classical
  have hsum := Finset.sum_le_sum (s := S)
    (fun x _ => scalar_energy (multiplicity A f x))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, total_multiplicity A S f h] at hsum
  have he : (∑ x ∈ S, if multiplicity A f x = 1 then 2 else 0) =
      2 * (S.filter (fun x => multiplicity A f x = 1)).card := by
    rw [← Finset.sum_filter]
    simp [Nat.mul_comm]
  rw [he] at hsum
  simp only [Finset.sum_const, smul_eq_mul] at hsum
  omega

private lemma energy_upper_two {α β : Type*} [DecidableEq β]
    (A : Finset α) (S : Finset β) (f : α → β)
    (h : ∀ a ∈ A, f a ∈ S)
    (ht : ∀ x ∈ S, multiplicity A f x ≤ 2)
    {n : ℕ} (hp : n ≤ (S.filter (fun x => multiplicity A f x = 1)).card) :
    (∑ x ∈ S, multiplicity A f x * multiplicity A f x) + n ≤ 2 * A.card := by
  classical
  have hscalar : ∀ x ∈ S,
      multiplicity A f x * multiplicity A f x +
        (if multiplicity A f x = 1 then 1 else 0) ≤ 2 * multiplicity A f x := by
    intro x hx
    have hle := ht x hx
    generalize multiplicity A f x = m at *
    interval_cases m <;> norm_num
  have hsum := Finset.sum_le_sum hscalar
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    total_multiplicity A S f h] at hsum
  have he : (∑ x ∈ S, if multiplicity A f x = 1 then 1 else 0) =
      (S.filter (fun x => multiplicity A f x = 1)).card := by
    rw [← Finset.sum_filter]
    simp
  rw [he] at hsum
  omega

private noncomputable def plusOut (p : Pt d × Pt d) := p.1 + p.2

private noncomputable def minusOut (p : Pt d × Pt d) := p.1 - p.2

private lemma plus_maps (F Z : Finset (Pt d)) :
    ∀ p ∈ F ×ˢ Z, plusOut p ∈ F + Z := by
  rintro ⟨f, z⟩ h
  obtain ⟨hf, hz⟩ := Finset.mem_product.mp h
  exact Finset.mem_add.mpr ⟨f, hf, z, hz, rfl⟩

private lemma minus_maps (F Z : Finset (Pt d)) :
    ∀ p ∈ F ×ˢ Z, minusOut p ∈ F - Z := by
  rintro ⟨f, z⟩ h
  obtain ⟨hf, hz⟩ := Finset.mem_product.mp h
  exact Finset.mem_sub.mpr ⟨f, hf, z, hz, rfl⟩

private lemma private_outputs_aux
    {o : Pt d × Pt d → Pt d} {S : Finset (Pt d)}
    (hm : ∀ p ∈ F ×ˢ Z, o p ∈ S)
    (h : ∀ z ∈ Z, ∃ f ∈ F, ∀ g ∈ F, ∀ y ∈ Z,
      o (g, y) = o (f, z) → g = f ∧ y = z) :
    Z.card ≤ (S.filter (fun x => multiplicity (F ×ˢ Z) o x = 1)).card := by
  classical
  choose! a ha ha' using h
  let t : Pt d → Pt d := fun z => o (a z, z)
  have hi : Set.InjOn t (Z : Set (Pt d)) := by
    intro x hx y hy he
    exact (ha' y hy (a x) (ha x hx) x hx he).2
  have hs : Z.image t ⊆ S.filter (fun x => multiplicity (F ×ˢ Z) o x = 1) := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_filter.mpr ⟨hm (a z, z) (Finset.mem_product.mpr ⟨ha z hz, hz⟩), ?_⟩
    unfold multiplicity
    apply Finset.card_eq_one.mpr
    refine ⟨(a z, z), ?_⟩
    apply Finset.ext
    rintro ⟨g, y⟩
    constructor
    · intro hp
      obtain ⟨hmem, he⟩ := Finset.mem_filter.mp hp
      obtain ⟨hg, hy⟩ := Finset.mem_product.mp hmem
      obtain ⟨hga, hyz⟩ := ha' z hz g hg y hy he
      exact Finset.mem_singleton.mpr (Prod.ext hga hyz)
    · intro hp
      have he := Finset.mem_singleton.mp hp
      rw [he]
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha z hz, hz⟩, rfl⟩
  rw [← Finset.card_image_iff.mpr hi]
  exact Finset.card_le_card hs

private lemma private_plus (hne : F.Nonempty) (hsharp : Sharp Z) :
    Z.card ≤ ((F + Z).filter
      (fun x => multiplicity (F ×ˢ Z) plusOut x = 1)).card := by
  apply private_outputs_aux (plus_maps F Z)
  intro z hz
  obtain ⟨l, hl⟩ := hsharp z hz
  obtain ⟨f, hf, hmax⟩ := F.exists_max_image l hne
  refine ⟨f, hf, ?_⟩
  intro g hg y hy he
  change g + y = f + z at he
  have hyz : y = z := by
    by_contra hn
    have he' := congrArg l he
    simp only [map_add] at he'
    linarith [hmax g hg, hl y hy hn]
  subst y
  exact ⟨add_right_cancel he, rfl⟩

private lemma private_minus (hne : F.Nonempty) (hsharp : Sharp Z) :
    Z.card ≤ ((F - Z).filter
      (fun x => multiplicity (F ×ˢ Z) minusOut x = 1)).card := by
  apply private_outputs_aux (minus_maps F Z)
  intro z hz
  obtain ⟨l, hl⟩ := hsharp z hz
  obtain ⟨f, hf, hmin⟩ := F.exists_min_image l hne
  refine ⟨f, hf, ?_⟩
  intro g hg y hy he
  change g - y = f - z at he
  have hyz : y = z := by
    by_contra hn
    have he' := congrArg l he
    simp only [map_sub] at he'
    linarith [hmin g hg, hl y hy hn]
  subst y
  have hgf : g = f := by
    simpa using congrArg (fun x : Pt d => x + z) he
  exact ⟨hgf, rfl⟩

private lemma energy_expansion {α β : Type*} [DecidableEq β]
    (A : Finset α) (S : Finset β) (f : α → β)
    (h : ∀ a ∈ A, f a ∈ S) :
    (∑ x ∈ S, multiplicity A f x * multiplicity A f x) =
      ∑ a ∈ A, ∑ b ∈ A, if f b = f a then 1 else 0 := by
  classical
  rw [sum_multiplicity A S f h (multiplicity A f)]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_filter]
  simp [multiplicity]

private lemma energy_swap (F Z : Finset (Pt d)) :
    (∑ x ∈ F + Z, multiplicity (F ×ˢ Z) plusOut x *
      multiplicity (F ×ˢ Z) plusOut x) =
    ∑ x ∈ F - Z, multiplicity (F ×ˢ Z) minusOut x *
      multiplicity (F ×ˢ Z) minusOut x := by
  classical
  rw [energy_expansion _ _ _ (plus_maps F Z),
    energy_expansion _ _ _ (minus_maps F Z)]
  simp only [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro f _
  rw [Finset.sum_comm (s := Z) (t := F),
    Finset.sum_comm (s := Z) (t := F)]
  apply Finset.sum_congr rfl
  intro g _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have he : plusOut (g, a) = plusOut (f, b) ↔
      minusOut (g, b) = minusOut (f, a) := by
    change g + a = f + b ↔ g - b = f - a
    constructor
    · intro h
      calc
        g - b = (g + a) - (a + b) := by abel
        _ = f - a := by rw [h]; abel
    · intro h
      calc
        g + a = (g - b) + (a + b) := by abel
        _ = f + b := by rw [h]; abel
  by_cases h : plusOut (g, a) = plusOut (f, b)
  · rw [if_pos h, if_pos (he.mp h)]
  · rw [if_neg h, if_neg (mt he.mpr h)]

private lemma difference_two (hK : IsConvexBody K)
    (hz : (Z : Set (Pt d)) ⊆ frontier K)
    (hf : (F : Set (Pt d)) ⊆ interior K)
    (hp : AllPairs K Z) (hc : Z.card = 5)
    (hm : minLights K (Z : Set (Pt d)) = 3) (x : Pt d) :
    multiplicity (F ×ˢ Z) minusOut x ≤ 2 := by
  let A := (F ×ˢ Z).filter fun p => minusOut p = x
  have hs : A.image Prod.snd ⊆ Z.filter (Illuminates K x) := by
    intro y hy
    obtain ⟨⟨f, z⟩, hm', rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hmem, he⟩ := Finset.mem_filter.mp hm'
    obtain ⟨hfm, hzm⟩ := Finset.mem_product.mp hmem
    have hl := light_of_inside (hz hzm) (hf hfm)
    change f - z = x at he
    rw [he] at hl
    exact Finset.mem_filter.mpr ⟨hzm, hl⟩
  have hi : Set.InjOn Prod.snd (A : Set (Pt d × Pt d)) := by
    rintro ⟨f, a⟩ ha ⟨g, b⟩ hb he
    change a = b at he
    subst b
    have h1 := (Finset.mem_filter.mp ha).2
    have h2 := (Finset.mem_filter.mp hb).2
    change f - a = x at h1
    change g - a = x at h2
    have hfg : f = g := by
      simpa using congrArg (fun t : Pt d => t + a) (h1.trans h2.symm)
    subst g
    rfl
  have hcard := Finset.card_le_card hs
  rw [Finset.card_image_iff.mpr hi] at hcard
  exact hcard.trans (five_point_light_size hK hz hp hc hm x)

private lemma five_point_count {k s E : ℕ} (hk : k ≤ 6)
    (hl : 5 * (k * 5) + 2 * 5 ≤ E + 6 * s)
    (hu : E + 5 ≤ 2 * (k * 5)) :
    k * 3 ≤ s := by
  omega

private lemma five_point_sumset (hK : IsConvexBody K)
    (hz : (Z : Set (Pt d)) ⊆ frontier K)
    (hf : (F : Set (Pt d)) ⊆ interior K)
    (hne : F.Nonempty) (hk : F.card ≤ 6)
    (hsharp : Sharp Z) (hp : AllPairs K Z)
    (hc : Z.card = 5) (hm : minLights K (Z : Set (Pt d)) = 3) :
    F.card * minLights K (Z : Set (Pt d)) ≤ (F + Z).card := by
  have hlow := energy_lower (F ×ˢ Z) (F + Z) plusOut
    (plus_maps F Z) (private_plus hne hsharp)
  have hupp := energy_upper_two (F ×ˢ Z) (F - Z) minusOut
    (minus_maps F Z) (fun x _ => difference_two hK hz hf hp hc hm x)
    (private_minus hne hsharp)
  rw [energy_swap F Z] at hlow
  rw [Finset.card_product, hc] at hlow hupp
  rw [hm]
  exact five_point_count hk hlow hupp

private lemma sharp_chord_side (hsharp : Sharp Z)
    {a b c v : Pt d} (ha : a ∈ Z) (hav : a + v ∈ Z)
    (hb : b ∈ Z) (hc : c ∈ Z) (hv : v ≠ 0)
    (hba : b ≠ a) (hca : c ≠ a)
    {s t r : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (he : s • b + t • c = a + r • v) :
    0 < r := by
  obtain ⟨l, hl⟩ := hsharp a ha
  have havne : a + v ≠ a := by
    intro h
    exact hv (add_left_cancel (h.trans (add_zero a).symm))
  have hlv := hl _ hav havne
  rw [map_add] at hlv
  have hlv' : l v < 0 := by linarith
  have hlb := hl _ hb hba
  have hlc := hl _ hc hca
  have hsum : s * l a + t * l a = l a := by
    rw [← add_mul, hst, one_mul]
  have hlt : s * l b + t * l c < l a := by
    rcases lt_or_eq_of_le hs with hsp | hs0
    · have h1 := mul_lt_mul_of_pos_left hlb hsp
      have h2 := mul_le_mul_of_nonneg_left hlc.le ht
      linarith
    · have htp : 0 < t := by linarith
      have h1 := mul_le_mul_of_nonneg_left hlb.le hs
      have h2 := mul_lt_mul_of_pos_left hlc htp
      linarith
  have he' := congrArg l he
  simp only [map_add, map_smul, smul_eq_mul] at he'
  by_contra hn
  have hr : r ≤ 0 := le_of_not_gt hn
  have hprod := mul_nonneg_of_nonpos_of_nonpos hr hlv'.le
  linarith

private lemma parallel_chords
    (hsharp : Sharp Z)
    (hpar : ∀ x ∈ Z, ∀ y ∈ Z, x - y ∈ vectorSpan ℝ (F : Set (Pt d)))
    (hdim : affineDim (F : Set (Pt d)) = 2)
    {f g : Pt d} (hf : f ∈ F) (hg : g ∈ F) (hne : f ≠ g) :
    (Z.filter (fun a => ∃ b ∈ Z, g + b = f + a)).card ≤ 2 := by
  classical
  let W := vectorSpan ℝ (F : Set (Pt d))
  let v := f - g
  have hv : v ≠ 0 := sub_ne_zero.mpr hne
  have hvW : v ∈ W := difference_mem hf hg
  have hex : ∃ i : Fin d, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨i, hi⟩ := hex
  let L : Pt d →ₗ[ℝ] ℝ :=
    { toFun := fun x => x i
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let V := W ⊓ LinearMap.ker L
  have hlt : V < W := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro he
    have hvm : v ∈ V := by rw [he]; exact hvW
    have hzero : L v = 0 := LinearMap.mem_ker.mp hvm.2
    exact hi hzero
  have hdimV : Module.finrank ℝ V ≤ 1 := by
    have h := Submodule.finrank_lt_finrank_of_lt hlt
    have hw : Module.finrank ℝ W = 2 := hdim
    omega
  have hd : 1 ≤ d := by
    have h := i.isLt
    omega
  obtain ⟨j, hj⟩ := one_coordinate hd V hdimV
  let p : Pt d → Pt d := fun x => x - (x i / v i) • v
  have hproj : ∀ a ∈ Z, ∀ b ∈ Z, p a - p b ∈ V := by
    intro a ha b hb
    constructor
    · have he : p a - p b =
          (a - b) - ((a i / v i) - (b i / v i)) • v := by
        unfold p
        module
      rw [he]
      exact W.sub_mem (hpar a ha b hb) (W.smul_mem _ hvW)
    · apply LinearMap.mem_ker.mpr
      change (p a - p b) i = 0
      simp only [p, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        div_mul_cancel₀ _ hi, sub_self]
  let A := Z.filter (fun a => ∃ b ∈ Z, g + b = f + a)
  have haZ : A ⊆ Z := Finset.filter_subset _ _
  have hshift : ∀ a ∈ A, a + v ∈ Z := by
    intro a ha
    obtain ⟨b, hb, he⟩ := (Finset.mem_filter.mp ha).2
    have hab : a + v = b := by
      calc
        a + v = (f + a) - g := by unfold v; abel
        _ = b := by rw [← he]; abel
    rwa [hab]
  change A.card ≤ 2
  by_cases hane : A.Nonempty
  · obtain ⟨b, hb, hmin⟩ := A.exists_min_image (fun a => p a j) hane
    obtain ⟨c, hc, hmax⟩ := A.exists_max_image (fun a => p a j) hane
    have hsub : A ⊆ ({b, c} : Finset (Pt d)) := by
      intro a ha
      by_cases hab : a = b
      · simp [hab]
      by_cases hac : a = c
      · simp [hac]
      exfalso
      have hseg := segment_of_coord hj
        (hproj c (haZ hc) b (haZ hb))
        (hproj a (haZ ha) b (haZ hb))
        (hmin a ha) (hmax a ha)
      obtain ⟨s, t, hs, ht, hst, he⟩ := hseg
      let r := s * (b i / v i) + t * (c i / v i) - a i / v i
      have he' : s • b + t • c = a + r • v := by
        calc
          s • b + t • c =
              (s • p b + t • p c) +
                (s * (b i / v i) + t * (c i / v i)) • v := by
                  unfold p
                  module
          _ = a + r • v := by
            rw [he]
            unfold p r
            module
      have hr := sharp_chord_side hsharp (haZ ha) (hshift a ha)
        (haZ hb) (haZ hc) hv (Ne.symm hab) (Ne.symm hac) hs ht hst he'
      have he'' : s • (b + v) + t • (c + v) =
          (a + v) + (-r) • (-v) := by
        calc
          s • (b + v) + t • (c + v) =
              (s • b + t • c) + (s + t) • v := by module
          _ = (a + v) + (-r) • (-v) := by
            rw [he', hst]
            module
      have hav : a + v + -v ∈ Z := by simpa using haZ ha
      have hbne : b + v ≠ a + v :=
        fun h => hab (add_right_cancel h).symm
      have hcne : c + v ≠ a + v :=
        fun h => hac (add_right_cancel h).symm
      have hr' := sharp_chord_side hsharp (hshift a ha) hav
        (hshift b hb) (hshift c hc) (neg_ne_zero.mpr hv)
        hbne hcne hs ht hst he''
      linarith
    exact (Finset.card_le_card hsub).trans (by
      by_cases hbc : b = c <;> simp [hbc])
  · simp [Finset.not_nonempty_iff_eq_empty.mp hane]

private lemma pair_energy_eq (Z : Finset (Pt d)) (f g : Pt d) :
    (∑ a ∈ Z, ∑ b ∈ Z, if g + b = f + a then 1 else 0) =
      (Z.filter (fun a => ∃ b ∈ Z, g + b = f + a)).card := by
  classical
  calc
    (∑ a ∈ Z, ∑ b ∈ Z, if g + b = f + a then 1 else 0) =
        ∑ a ∈ Z, if ∃ b ∈ Z, g + b = f + a then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases he : ∃ b ∈ Z, g + b = f + a
      · rw [if_pos he]
        obtain ⟨b, hb, heq⟩ := he
        rw [← heq]
        simp [hb]
      · rw [if_neg he]
        apply Finset.sum_eq_zero
        intro b hb
        exact if_neg (fun h => he ⟨b, hb, h⟩)
    _ = _ := by rw [← Finset.sum_filter]; simp

private lemma chord_energy_upper
    (hsharp : Sharp Z)
    (hpar : ∀ x ∈ Z, ∀ y ∈ Z, x - y ∈ vectorSpan ℝ (F : Set (Pt d)))
    (hdim : affineDim (F : Set (Pt d)) = 2) :
    (∑ x ∈ F + Z, multiplicity (F ×ˢ Z) plusOut x *
      multiplicity (F ×ˢ Z) plusOut x) ≤
      F.card * (Z.card + (F.card - 1) * 2) := by
  classical
  rw [energy_expansion _ _ _ (plus_maps F Z)]
  simp only [Finset.sum_product, plusOut]
  calc
    (∑ f ∈ F, ∑ a ∈ Z, ∑ g ∈ F, ∑ b ∈ Z,
        if g + b = f + a then 1 else 0) ≤
        ∑ _f ∈ F, (Z.card + (F.card - 1) * 2) := by
      apply Finset.sum_le_sum
      intro f hf
      rw [Finset.sum_comm]
      rw [← Finset.add_sum_erase _ _ hf]
      apply Nat.add_le_add
      · simp
      · calc
          (∑ g ∈ F.erase f, ∑ a ∈ Z, ∑ b ∈ Z,
              if g + b = f + a then 1 else 0) ≤
              ∑ _g ∈ F.erase f, 2 := by
            apply Finset.sum_le_sum
            intro g hg
            obtain ⟨hgf, hg'⟩ := Finset.mem_erase.mp hg
            rw [pair_energy_eq]
            exact parallel_chords hsharp hpar hdim hf hg' (Ne.symm hgf)
          _ = (F.card - 1) * 2 := by simp [Finset.card_erase_of_mem hf]
    _ = F.card * (Z.card + (F.card - 1) * 2) := by simp

private lemma six_labels_small_input (hne : F.Nonempty)
    (hsharp : Sharp Z)
    (hpar : ∀ x ∈ Z, ∀ y ∈ Z, x - y ∈ vectorSpan ℝ (F : Set (Pt d)))
    (hdim : affineDim (F : Set (Pt d)) = 2)
    (hk : F.card ≤ 5) (hn : Z.card = 6) :
    F.card * 3 ≤ (F + Z).card := by
  have hl := energy_lower (F ×ˢ Z) (F + Z) plusOut
    (plus_maps F Z) (private_plus hne hsharp)
  have hu := chord_energy_upper hsharp hpar hdim
  rw [Finset.card_product, hn] at hl
  rw [hn] at hu
  have hpos := Finset.card_pos.mpr hne
  generalize F.card = k at *
  interval_cases k <;> omega

private lemma six_labels_six_input
    (hsharp : Sharp Z)
    (hpar : ∀ x ∈ Z, ∀ y ∈ Z, x - y ∈ vectorSpan ℝ (F : Set (Pt d)))
    (hdim : affineDim (F : Set (Pt d)) = 2)
    (hk : F.card = 6) (hn : Z.card = 6) :
    18 ≤ (F + Z).card := by
  classical
  let W := vectorSpan ℝ (F : Set (Pt d))
  have hw : Module.finrank ℝ W = 2 := hdim
  have hex : Nonempty (W ≃ₗ[ℝ] Pt 2) := by
    change Nonempty (W ≃ₗ[ℝ] (Fin 2 → ℝ))
    rw [← hw]
    exact ⟨(Module.finBasis ℝ W).equivFun⟩
  obtain ⟨e⟩ := hex
  let p : Pt d → Pt 2 := fun x =>
    if h : x ∈ W then e ⟨x, h⟩ else 0
  have pinv : ∀ x ∈ W, (e.symm (p x) : Pt d) = x := by
    intro x hx
    simp [p, hx]
  have padd : ∀ x ∈ W, ∀ y ∈ W, p (x + y) = p x + p y := by
    intro x hx y hy
    have hxy := W.add_mem hx hy
    have he : (⟨x + y, hxy⟩ : W) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    simp only [p, dif_pos hx, dif_pos hy, dif_pos hxy]
    rw [he, map_add]
  have p_inj : ∀ x ∈ W, ∀ y ∈ W, p x = p y → x = y := by
    intro x hx y hy he
    calc
      x = (e.symm (p x) : Pt d) := (pinv x hx).symm
      _ = (e.symm (p y) : Pt d) := by rw [he]
      _ = y := pinv y hy
  obtain ⟨f₀, hf₀⟩ := Finset.card_pos.mp (show 0 < F.card by omega)
  obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (show 0 < Z.card by omega)
  let pf : Pt d → Pt 2 := fun x => p (x - f₀)
  let pz : Pt d → Pt 2 := fun x => p (x - z₀)
  let ps : Pt d → Pt 2 := fun x => p (x - (f₀ + z₀))
  let F' := F.image pf
  let Z' := Z.image pz
  have hfW : ∀ x ∈ F, x - f₀ ∈ W :=
    fun _ hx => difference_mem hx hf₀
  have hzW : ∀ x ∈ Z, x - z₀ ∈ W :=
    fun x hx => hpar x hx z₀ hz₀
  have hfi : Set.InjOn pf (F : Set (Pt d)) := by
    intro x hx y hy he
    have hd := p_inj _ (hfW x hx) _ (hfW y hy) he
    simpa using congrArg (fun a : Pt d => a + f₀) hd
  have hzi : Set.InjOn pz (Z : Set (Pt d)) := by
    intro x hx y hy he
    have hd := p_inj _ (hzW x hx) _ (hzW y hy) he
    simpa using congrArg (fun a : Pt d => a + z₀) hd
  have hfc : F'.card = 6 := by
    unfold F'
    rw [Finset.card_image_iff.mpr hfi, hk]
  have hzc : Z'.card = 6 := by
    unfold Z'
    rw [Finset.card_image_iff.mpr hzi, hn]
  have hsharp' : Sharp Z' := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨l, hl⟩ := hsharp a ha
    let l' := l.comp (W.subtype.comp e.symm.toLinearMap)
    refine ⟨l', ?_⟩
    intro y hy hne
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    have hba : b ≠ a := fun he => hne (congrArg pz he)
    change l (e.symm (p (b - z₀)) : Pt d) <
      l (e.symm (p (a - z₀)) : Pt d)
    rw [pinv _ (hzW b hb), pinv _ (hzW a ha), map_sub, map_sub]
    exact sub_lt_sub_right (hl b hb hba) _
  have hhex := theorem_1_4_a_hexagon_proof hfc hzc
    (sharp_extreme_points hsharp')
  have hsub : F' + Z' ⊆ (F + Z).image ps := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hb
    refine Finset.mem_image.mpr
      ⟨f + z, Finset.mem_add.mpr ⟨f, hf, z, hz, rfl⟩, ?_⟩
    unfold ps pf pz
    rw [show f + z - (f₀ + z₀) = (f - f₀) + (z - z₀) by abel]
    exact padd _ (hfW f hf) _ (hzW z hz)
  exact hhex.trans ((Finset.card_le_card hsub).trans Finset.card_image_le)

private lemma large_label_set
    (hne : F.Nonempty) (hsharp : Sharp Z)
    (hpar : ∀ x ∈ Z, ∀ y ∈ Z, x - y ∈ vectorSpan ℝ (F : Set (Pt d)))
    (hdim : affineDim (F : Set (Pt d)) = 2)
    (hk : F.card ≤ 6) (hn : 6 ≤ Z.card) :
    F.card * 3 ≤ (F + Z).card := by
  obtain ⟨A, ha, hca⟩ := subset_of_size hn
  have hs : Sharp A := by
    intro a ham
    obtain ⟨l, hl⟩ := hsharp a (ha ham)
    exact ⟨l, fun y hy hne' => hl y (ha hy) hne'⟩
  have hp : ∀ x ∈ A, ∀ y ∈ A, x - y ∈ vectorSpan ℝ (F : Set (Pt d)) :=
    fun x hx y hy => hpar x (ha hx) y (ha hy)
  have hcount : F.card * 3 ≤ (F + A).card := by
    by_cases hsmall : F.card ≤ 5
    · exact six_labels_small_input hne hs hp hdim hsmall hca
    · have he : F.card = 6 := by omega
      have h := six_labels_six_input hs hp hdim he hca
      rw [he]
      exact h
  exact hcount.trans (Finset.card_le_card (sum_subset ha))

private lemma sharp_planar_bound (hd : 1 ≤ d) (hK : IsConvexBody K)
    (hz : (Z : Set (Pt d)) ⊆ frontier K)
    (hf : (F : Set (Pt d)) ⊆ interior K)
    (hne : F.Nonempty)
    (hsharp : Sharp Z)
    (hpar : ∀ x ∈ Z, ∀ y ∈ Z, x - y ∈ vectorSpan ℝ (F : Set (Pt d)))
    (hdim : affineDim (F : Set (Pt d)) = 2) (hk : F.card ≤ 6) :
    F.card * minLights K (Z : Set (Pt d)) ≤ (F + Z).card := by
  by_cases hn : Z.card ≤ 4
  · exact four_point_bound hK hz hf hn
  have hn' : 5 ≤ Z.card := by omega
  have hm := planar_three_lights hd hK hz hsharp hpar hdim.le hn'
  by_cases hsmall : minLights K (Z : Set (Pt d)) ≤ 2
  · exact two_lights_bound hK hz hf hsmall
  have heq : minLights K (Z : Set (Pt d)) = 3 := by omega
  by_cases hp : AllPairs K Z
  · by_cases hc : Z.card = 5
    · exact five_point_sumset hK hz hf hne hk hsharp hp hc heq
    · rw [heq]
      exact large_label_set hne hsharp hpar hdim hk (by omega)
  · unfold AllPairs at hp
    push_neg at hp
    obtain ⟨a, ha, b, hb, hne', hinc⟩ := hp
    apply incompatible_three_bound hK hz hf heq ha hb hne'
    rintro ⟨u, hu, hv⟩
    exact hinc u hu hv

/-- **Theorem 1.4(a) (planar `|F| ≤ 6`):** For any finite `F ⊂ int(K)` of affine dimension at
most `2` with `|F| ≤ 6` (no reflection hypothesis), `|F + Y| ≥ |F| m(Y)`. -/
theorem theorem_1_4_a_planar_proof {d : ℕ} (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {Y F : Finset (Fin d → ℝ)}
    (hY : (Y : Set (Fin d → ℝ)) ⊆ frontier K)
    (hF : (F : Set (Fin d → ℝ)) ⊆ interior K)
    (hdim : affineDim (F : Set (Fin d → ℝ)) ≤ 2) (hcard : F.card ≤ 6) :
    F.card * minLights K (Y : Set (Fin d → ℝ)) ≤ (F + Y).card := by
  by_cases hcol : affineDim (F : Set (Fin d → ℝ)) ≤ 1
  · exact theorem_1_4_a_collinear_proof hd hK hY hF hcol
  have hdim' : affineDim (F : Set (Pt d)) = 2 := by omega
  by_cases hne : F.Nonempty
  · apply plane_reduction hK hY
    intro A ha hpar
    obtain ⟨Z, hz, hsub, hminimal⟩ := smaller_hull A
    have hzK : (Z : Set (Pt d)) ⊆ frontier K := fun _ h => ha (hz h)
    have hsharp := sharp_of_minimal hminimal
    have hpar' : ∀ x ∈ Z, ∀ y ∈ Z, x - y ∈ vectorSpan ℝ (F : Set (Pt d)) :=
      fun x hx y hy => hpar x (hz hx) y (hz hy)
    have hm := lights_hull_le hK hzK hsub
    calc
      F.card * minLights K (A : Set (Pt d))
          ≤ F.card * minLights K (Z : Set (Pt d)) := Nat.mul_le_mul_left _ hm
      _ ≤ (F + Z).card :=
        sharp_planar_bound hd hK hzK hF hne hsharp hpar' hdim' hcard
      _ ≤ (F + A).card := Finset.card_le_card (sum_subset hz)
  · have he := Finset.not_nonempty_iff_eq_empty.mp hne
    subst F
    simp

end LatticeVolumesIllumination.Sec5
