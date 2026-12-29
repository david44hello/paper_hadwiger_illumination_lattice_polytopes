-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LatticeVolumesIllumination.Defs
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-!
# Section 2 (Lemma 2.1): Zonotopes from Centrally Symmetric 2-Faces

Proves Lemma 2.1(a), (b), (c):
- (a) A `d`-polytope (`d ≥ 1`) whose 2-faces are all centrally symmetric is a translate of a
  Minkowski sum `∑_{i=1}^k [0, e_i]` of pairwise nonparallel segments.
- (b) If every facet slack takes at most two values on `vert(P)`, then `P` is a parallelotope.
- (c) If `P` is a lattice `d`-polytope and not a parallelotope, then `V(P) ≥ 3`, with equality
  iff `P` is lattice-affinely equivalent to `H × [0, 1]^{d-2}`.
-/

open MeasureTheory Set Finset
open scoped Pointwise Classical

@[expose] public section

namespace LatticeVolumesIllumination.Sec2

/-- A Minkowski sum of segments `t + ∑_{i : Fin k} [0, e i]` in `ℝ^d`. -/
def segmentSum {d k : ℕ} (t : Fin d → ℝ) (e : Fin k → (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  {x | ∃ c : Fin k → ℝ, (∀ i, c i ∈ Set.Icc (0 : ℝ) 1) ∧ x = t + ∑ i, c i • e i}

/-- `P` is a zonotope with pairwise nonparallel nonzero generators `e : Fin k → ℝ^d`. -/
def IsZonotope {d : ℕ} (P : Set (Fin d → ℝ)) : Prop :=
  ∃ (k : ℕ) (t : Fin d → ℝ) (e : Fin k → (Fin d → ℝ)),
    (∀ i, e i ≠ 0) ∧
    (∀ i j, i ≠ j → ∀ r : ℝ, e i ≠ r • e j) ∧
    P = segmentSum t e

private abbrev Pt (d : ℕ) := Fin d → ℝ
private abbrev Dual (d : ℕ) := Pt d →ₗ[ℝ] ℝ

section FiniteArrangement

variable {d : ℕ}

private def refines (D : Finset (Pt d)) (f g : Dual d) : Prop :=
  ∀ x ∈ D, f x ≠ 0 → 0 < f x * g x

private def regular (D : Finset (Pt d)) (U : Submodule ℝ (Dual d))
    (f : Dual d) : Prop :=
  f ∈ U ∧ ∀ x ∈ D, f x = 0 → ∀ g ∈ U, g x = 0

private def cut (U : Submodule ℝ (Dual d)) (x : Pt d) :
    Submodule ℝ (Dual d) where
  carrier := {f | f ∈ U ∧ f x = 0}
  zero_mem' := ⟨U.zero_mem, rfl⟩
  add_mem' := by
    intro f g hf hg
    exact ⟨U.add_mem hf.1 hg.1, by simp [hf.2, hg.2]⟩
  smul_mem' := by
    intro r f hf
    exact ⟨U.smul_mem r hf.1, by simp [hf.2]⟩

private lemma same_sign_trans {a b c : ℝ} (hab : 0 < a * b) (hbc : 0 < b * c) :
    0 < a * c := by
  rcases mul_pos_iff.mp hab with h | h <;>
    rcases mul_pos_iff.mp hbc with h' | h'
  · exact mul_pos h.1 h'.2
  · linarith [h.2, h'.1]
  · linarith [h.2, h'.1]
  · exact mul_pos_of_neg_of_neg h.1 h'.2

private lemma refines_refl (D : Finset (Pt d)) (f : Dual d) :
    refines D f f := by
  intro x _ hx
  exact mul_self_pos.mpr hx

private lemma refines_trans {D : Finset (Pt d)} {f g h : Dual d}
    (hfg : refines D f g) (hgh : refines D g h) : refines D f h := by
  intro x hx hfx
  have hp := hfg x hx hfx
  have hgx : g x ≠ 0 := by
    intro hz
    simp [hz] at hp
  exact same_sign_trans hp (hgh x hx hgx)

private lemma small_perturbation (D : Finset (Pt d)) (f g : Dual d) :
    ∃ r : ℝ, 0 < r ∧ refines D f (f + r • g) := by
  have aux : ∃ δ : ℝ, 0 < δ ∧
      ∀ r : ℝ, 0 < r → r < δ → refines D f (f + r • g) := by
    induction D using Finset.induction_on with
    | empty =>
      exact ⟨1, by norm_num, by simp [refines]⟩
    | @insert a D ha ih =>
      obtain ⟨δ, hδ, ih⟩ := ih
      by_cases hfa : f a = 0
      · refine ⟨δ, hδ, ?_⟩
        intro r hr hrδ x hx hfx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact (hfx hfa).elim
        · exact ih r hr hrδ x hx hfx
      · have hden : 0 < |f a * g a| + 1 := by positivity
        have hn : 0 < f a * f a := mul_self_pos.mpr hfa
        refine ⟨min δ (f a * f a / (|f a * g a| + 1)),
          lt_min hδ (div_pos hn hden), ?_⟩
        intro r hr hrδ x hx hfx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · have hlt := (lt_div_iff₀ hden).mp (lt_min_iff.mp hrδ).2
          have hlow := mul_le_mul_of_nonneg_left
            (neg_le_abs (f x * g x)) hr.le
          simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
          nlinarith
        · exact ih r hr (lt_min_iff.mp hrδ).1 x hx hfx
  obtain ⟨δ, hδ, h⟩ := aux
  exact ⟨δ / 2, by linarith, h _ (by linarith) (by linarith)⟩

private lemma exists_regular_refinement (D : Finset (Pt d))
    (U : Submodule ℝ (Dual d)) (f : Dual d) (hf : f ∈ U) :
    ∃ g : Dual d, regular D U g ∧ refines D f g := by
  have aux : ∀ A : Finset (Pt d), A ⊆ D →
      ∃ g : Dual d, g ∈ U ∧ refines D f g ∧
        ∀ x ∈ A, g x = 0 → ∀ l ∈ U, l x = 0 := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨f, hf, refines_refl D f, by simp⟩
    | @insert a A ha ih =>
      intro hAD
      obtain ⟨g, hg, hfg, hA⟩ := ih
        (fun x hx => hAD (Finset.mem_insert_of_mem hx))
      by_cases h : g a = 0 → ∀ l ∈ U, l a = 0
      · refine ⟨g, hg, hfg, ?_⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact h
        · exact hA x hx
      · push_neg at h
        obtain ⟨hga, l, hl, hla⟩ := h
        obtain ⟨r, hr, href⟩ := small_perturbation D g l
        refine ⟨g + r • l, U.add_mem hg (U.smul_mem r hl),
          refines_trans hfg href, ?_⟩
        intro x hx hz
        rcases Finset.mem_insert.mp hx with rfl | hx
        · simp [hga, hr.ne', hla] at hz
        · apply hA x hx
          by_contra hne
          have hp := href x (hAD (Finset.mem_insert_of_mem hx)) hne
          simp [hz] at hp
  obtain ⟨g, hg, hfg, h⟩ := aux D (fun _ hx => hx)
  exact ⟨g, ⟨hg, h⟩, hfg⟩

private lemma regular_top_ne {D : Finset (Pt d)} {f : Dual d}
    (hf : regular D ⊤ f) {x : Pt d} (hx : x ∈ D) (hne : x ≠ 0) :
    f x ≠ 0 := by
  intro hz
  apply hne
  funext i
  exact hf.2 x hx hz (LinearMap.proj i) (by simp)

private lemma regular_same_zeros {D : Finset (Pt d)}
    {U : Submodule ℝ (Dual d)} {f g : Dual d}
    (hf : regular D U f) (hg : regular D U g) {x : Pt d} (hx : x ∈ D) :
    f x = 0 ↔ g x = 0 :=
  ⟨fun h => hf.2 x hx h g hg.1, fun h => hg.2 x hx h f hf.1⟩

private lemma regular_perturbation {D : Finset (Pt d)}
    {U : Submodule ℝ (Dual d)} {f h : Dual d}
    (hf : regular D U f) (hh : h ∈ U) {r : ℝ} (hr : 0 < r)
    (href : refines D h (h + r • f)) :
    regular D U (h + r • f) := by
  refine ⟨U.add_mem hh (U.smul_mem r hf.1), ?_⟩
  intro x hx hz
  by_cases hhx : h x = 0
  · have hfx : f x = 0 := by
      simpa [hhx, hr.ne'] using hz
    exact hf.2 x hx hfx
  · have hp := href x hx hhx
    simp [hz] at hp

private noncomputable def disagreements (D : Finset (Pt d)) (f g : Dual d) : Finset (Pt d) :=
  D.filter (fun x => f x * g x < 0)

private lemma fewer_disagreements_regular {D : Finset (Pt d)}
    {f g h : Dual d} {x : Pt d} (hx : x ∈ D) (hbad : f x * g x < 0)
    (hhx : h x = 0)
    (hcommon : ∀ y ∈ D, 0 < f y * g y → 0 < f y * h y)
    (hzeros : ∀ y ∈ D, g y = 0 → f y = 0)
    {r : ℝ} (hr : 0 < r) (href : refines D h (h + r • f)) :
    (disagreements D f (h + r • f)).card < (disagreements D f g).card := by
  apply Finset.card_lt_card
  constructor
  · intro y hy
    obtain ⟨hyD, hyneg⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_filter.mpr ⟨hyD, ?_⟩
    by_contra! hnonneg
    rcases hnonneg.eq_or_lt with hzero | hpos
    · have hfy : f y ≠ 0 := by
        intro hz
        simp [hz] at hyneg
      have hgy : g y = 0 := (mul_eq_zero.mp hzero.symm).resolve_left hfy
      exact hfy (hzeros y hyD hgy)
    · have hp := hcommon y hyD hpos
      have hhy : h y ≠ 0 := by
        intro hz
        simp [hz] at hp
      exact (not_lt_of_ge (same_sign_trans hp (href y hyD hhy)).le) hyneg
  · intro hsub
    have hm := hsub (Finset.mem_filter.mpr ⟨hx, hbad⟩)
    have hn := (Finset.mem_filter.mp hm).2
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hhx, zero_add] at hn
    have hp := mul_nonneg hr.le (mul_self_nonneg (f x))
    nlinarith

private lemma arrangement_connected {α : Type*} (D : Finset (Pt d))
    (U : Submodule ℝ (Dual d)) (F : Dual d → α)
    (hsame : ∀ f g, regular D U f → regular D U g →
      refines D f g → F f = F g)
    (hwall : ∀ f g h x, regular D U f → regular D U g →
      x ∈ D → f x * g x < 0 → regular D (cut U x) h →
      refines D h f → refines D h g →
      (∀ y ∈ D, h y = 0 → f y * g y ≤ 0) → F f = F g) :
    ∀ f g, regular D U f → regular D U g → F f = F g := by
  have aux : ∀ n : ℕ, ∀ f g, regular D U f → regular D U g →
      (disagreements D f g).card ≤ n → F f = F g := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro f g hf hg hn
      by_cases hfg : refines D f g
      · exact hsame f g hf hg hfg
      · unfold refines at hfg
        push_neg at hfg
        obtain ⟨x, hx, hfx, hxneg⟩ := hfg
        have hgx : g x ≠ 0 := by
          intro hz
          exact hfx ((regular_same_zeros hf hg hx).mpr hz)
        have hbad : f x * g x < 0 :=
          lt_of_le_of_ne hxneg (mul_ne_zero hfx hgx)
        let w : Dual d := |g x| • f + |f x| • g
        have hw : w ∈ cut U x := by
          refine ⟨U.add_mem (U.smul_mem _ hf.1) (U.smul_mem _ hg.1), ?_⟩
          simp only [w, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
          rcases mul_neg_iff.mp hbad with h | h
          · rw [abs_of_neg h.2, abs_of_pos h.1]
            ring
          · rw [abs_of_pos h.2, abs_of_neg h.1]
            ring
        obtain ⟨h, hh, hwh⟩ := exists_regular_refinement D (cut U x) w hw
        have hhU : h ∈ U := hh.1.1
        have hhx : h x = 0 := hh.1.2
        have hcommon : ∀ y ∈ D, 0 < f y * g y → 0 < f y * h y := by
          intro y hy hp
          have hpw : 0 < f y * w y := by
            simp only [w, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
            have h1 := mul_pos (abs_pos.mpr hfx) hp
            have h2 := mul_nonneg (abs_nonneg (g x)) (mul_self_nonneg (f y))
            nlinarith
          have hwy : w y ≠ 0 := by
            intro hz
            simp [hz] at hpw
          exact same_sign_trans hpw (hwh y hy hwy)
        have hcommon' : ∀ y ∈ D, 0 < g y * f y → 0 < g y * h y := by
          intro y hy hp
          exact same_sign_trans hp (hcommon y hy (by rwa [mul_comm]))
        obtain ⟨r, hr, hrf⟩ := small_perturbation D h f
        obtain ⟨s, hs, hsg⟩ := small_perturbation D h g
        have hfr := regular_perturbation hf hhU hr hrf
        have hgs := regular_perturbation hg hhU hs hsg
        have hfewer : (disagreements D f (h + r • f)).card < n := by
          exact lt_of_lt_of_le
            (fewer_disagreements_regular hx hbad hhx hcommon
              (fun _ hy => (regular_same_zeros hf hg hy).mpr) hr hrf) hn
        have hgf : disagreements D g f = disagreements D f g := by
          ext y
          simp [disagreements, mul_comm]
        have hgfewer : (disagreements D g (h + s • g)).card < n := by
          have hlt := fewer_disagreements_regular hx
            (show g x * f x < 0 by rwa [mul_comm]) hhx hcommon'
            (fun _ hy => (regular_same_zeros hg hf hy).mpr) hs hsg
          rw [hgf] at hlt
          exact lt_of_lt_of_le hlt hn
        have he1 := ih _ hfewer f (h + r • f) hf hfr le_rfl
        have he2 := ih _ hgfewer g (h + s • g) hg hgs le_rfl
        rw [he1, he2]
        apply hwall _ _ h x hfr hgs hx
        · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
            hhx, zero_add]
          calc
            r * f x * (s * g x) = (r * s) * (f x * g x) := by ring
            _ < 0 := mul_neg_of_pos_of_neg (mul_pos hr hs) hbad
        · exact hh
        · exact hrf
        · exact hsg
        · intro y hy hhy
          have hnonpos : f y * g y ≤ 0 := by
            by_contra! hp
            have hc := hcommon y hy hp
            simp [hhy] at hc
          simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
            hhy, zero_add]
          calc
            r * f y * (s * g y) = (r * s) * (f y * g y) := by ring
            _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_pos hr hs).le hnonpos
  intro f g hf hg
  exact aux _ f g hf hg le_rfl

end FiniteArrangement

section SegmentGeometry

variable {d k : ℕ} {t : Fin d → ℝ} {e : Fin k → (Fin d → ℝ)}

private lemma segmentSum_base (t : Pt d) (e : Fin k → Pt d) :
    t ∈ segmentSum t e := by
  refine ⟨fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, ?_⟩
  simp

private lemma segmentSum_generator (t : Pt d) (e : Fin k → Pt d) (i : Fin k) :
    t + e i ∈ segmentSum t e := by
  refine ⟨fun j => if j = i then 1 else 0, ?_, ?_⟩
  · intro j
    by_cases hji : j = i <;> simp [hji]
  · simp [ite_smul]

private lemma segmentSum_pair (t : Pt d) (e : Fin k → Pt d)
    (i j : Fin k) (hij : i ≠ j) :
    t + e i + e j ∈ segmentSum t e := by
  refine ⟨fun l => (if l = i then 1 else 0) + (if l = j then 1 else 0), ?_, ?_⟩
  · intro l
    by_cases hli : l = i
    · subst l
      simp [hij]
    · by_cases hlj : l = j
      · simp [hli, hlj, hij.symm]
      · simp [hli, hlj]
  · simp [add_smul, Finset.sum_add_distrib, ite_smul, add_assoc]

private lemma segmentSum_slide {x : Pt d} (hx : x ∈ segmentSum t e) (i : Fin k) :
    ∃ a ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      x + (r - a) • e i ∈ segmentSum t e := by
  obtain ⟨c, hc, rfl⟩ := hx
  refine ⟨c i, hc i, ?_⟩
  intro r hr
  refine ⟨fun j => c j + if j = i then r - c i else 0, ?_, ?_⟩
  · intro j
    by_cases hji : j = i
    · subst j
      simpa using hr
    · simpa [hji] using hc j
  · simp [add_smul, Finset.sum_add_distrib, ite_smul, add_assoc]

private lemma segmentSum_convex (t : Pt d) (e : Fin k → Pt d) :
    Convex ℝ (segmentSum t e) := by
  rintro x ⟨a, ha, rfl⟩ y ⟨b, hb, rfl⟩ r s hr hs hrs
  refine ⟨fun i => r * a i + s * b i, ?_, ?_⟩
  · intro i
    have h1 := (ha i).1
    have h2 := (ha i).2
    have h3 := (hb i).1
    have h4 := (hb i).2
    exact ⟨add_nonneg (mul_nonneg hr h1) (mul_nonneg hs h3),
      by nlinarith [mul_le_mul_of_nonneg_left h2 hr,
        mul_le_mul_of_nonneg_left h4 hs]⟩
  · simp only [smul_add, Finset.smul_sum, add_smul, mul_smul,
      Finset.sum_add_distrib]
    have ht : r • t + s • t = t := by
      rw [← add_smul, hrs, one_smul]
    rw [add_add_add_comm, ht]

private lemma segmentSum_compact (t : Pt d) (e : Fin k → Pt d) :
    IsCompact (segmentSum t e) := by
  let L : (Fin k → ℝ) → Pt d := fun c => t + ∑ i, c i • e i
  have hL : Continuous L := by
    unfold L
    fun_prop
  have hset : segmentSum t e = L '' Set.Icc (0 : Fin k → ℝ) 1 := by
    ext x
    constructor
    · rintro ⟨c, hc, hx⟩
      exact ⟨c, ⟨fun i => (hc i).1, fun i => (hc i).2⟩, hx.symm⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨c, fun i => ⟨hc.1 i, hc.2 i⟩, rfl⟩
  rw [hset]
  exact isCompact_Icc.image hL

private lemma segmentSum_span (hP : (interior (segmentSum t e)).Nonempty) :
    Submodule.span ℝ (Set.range e) = ⊤ := by
  let W := Submodule.span ℝ (Set.range e)
  have hmem : ∀ x ∈ segmentSum t e, x - t ∈ W := by
    rintro x ⟨c, hc, rfl⟩
    rw [add_sub_cancel_left]
    exact W.sum_mem fun i _ =>
      W.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
  obtain ⟨x, hx⟩ := hP
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  apply top_unique
  intro y _
  by_cases hy : y = 0
  · rw [hy]
    exact W.zero_mem
  · let r := ε / (2 * ‖y‖)
    have hyr : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hr : 0 < r := div_pos hε (by positivity)
    have hxy : x + r • y ∈ segmentSum t e := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
        norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      have heq : r * ‖y‖ = ε / 2 := by
        unfold r
        field_simp
      rw [heq]
      linarith
    have hxP := interior_subset hx
    have hm := W.sub_mem (hmem _ hxy) (hmem _ hxP)
    have hdiff : x + r • y - t - (x - t) = r • y := by abel
    rw [hdiff] at hm
    have hm' := W.smul_mem r⁻¹ hm
    rwa [inv_smul_smul₀ hr.ne'] at hm'

private lemma segmentSum_vectorSpan (hP : (interior (segmentSum t e)).Nonempty) :
    vectorSpan ℝ (segmentSum t e) = ⊤ := by
  apply top_unique
  rw [← segmentSum_span hP]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  have hm := vsub_mem_vectorSpan ℝ
    (segmentSum_generator t e i) (segmentSum_base t e)
  simpa using hm

private lemma segmentSum_dim (hP : (interior (segmentSum t e)).Nonempty) :
    affineDim (segmentSum t e) = d := by
  unfold affineDim
  rw [segmentSum_vectorSpan hP]
  simp

private lemma generator_basis (hP : (interior (segmentSum t e)).Nonempty) :
    ∃ (b : Module.Basis (Fin d) ℝ (Pt d)) (ι : Fin d → Fin k),
      Function.Injective ι ∧ ∀ j, b j = e (ι j) := by
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' ℝ e
  letI : Fintype κ := Fintype.ofInjective a ha
  have htop : Submodule.span ℝ (Set.range (e ∘ a)) = ⊤ :=
    hspan.trans (segmentSum_span hP)
  let b₀ : Module.Basis κ ℝ (Pt d) := Module.Basis.mk hli htop.ge
  have hc : Fintype.card κ = d := by
    rw [← Module.finrank_eq_card_basis b₀]
    simp
  let σ : κ ≃ Fin d := Fintype.equivFinOfCardEq hc
  refine ⟨b₀.reindex σ, a ∘ σ.symm, ha.comp σ.symm.injective, ?_⟩
  intro j
  simp [b₀, Function.comp_apply]

private lemma extract_basis (hP : (interior (segmentSum t e)).Nonempty) :
    ∃ (b : Module.Basis (Fin d) ℝ (Pt d)) (ι : Fin d → Fin k),
      Function.Injective ι ∧ ∀ j, b j = e (ι j) :=
  generator_basis hP

private lemma basis_segmentSum_parallelotope
    (b : Module.Basis (Fin d) ℝ (Pt d)) (ι : Fin d → Fin k)
    (hι : Function.Injective ι) (hb : ∀ j, b j = e (ι j))
    (hsurj : Function.Surjective ι) :
    IsParallelotope (segmentSum t e) := by
  let σ : Fin d ≃ Fin k := Equiv.ofBijective ι ⟨hι, hsurj⟩
  let A : Pt d ≃ᵃ[ℝ] Pt d :=
    b.equivFun.symm.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ (Pt d) t)
  have hA : ∀ c : Pt d, A c = t + ∑ j, c j • e (ι j) := by
    intro c
    change t + b.equivFun.symm c = _
    rw [Module.Basis.equivFun_symm_apply]
    simp only [hb]
  refine ⟨A, ?_⟩
  ext x
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun i => c (σ.symm i), fun i => hc _, ?_⟩
    rw [hA]
    congr 1
    rw [← Equiv.sum_comp σ (fun i => c (σ.symm i) • e i)]
    simp [σ]
    rfl
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun j => c (ι j), fun j => hc _, ?_⟩
    rw [hA]
    congr 1
    exact Equiv.sum_comp σ (fun i => c i • e i)

private lemma extra_generator
    (b : Module.Basis (Fin d) ℝ (Pt d)) (ι : Fin d → Fin k)
    (hι : Function.Injective ι) (hb : ∀ j, b j = e (ι j))
    (hnp : ¬ IsParallelotope (segmentSum t e)) :
    ∃ m : Fin k, ∀ j, m ≠ ι j := by
  by_contra! h
  apply hnp
  apply basis_segmentSum_parallelotope b ι hι hb
  intro i
  obtain ⟨j, hj⟩ := h i
  exact ⟨j, hj.symm⟩

private lemma extra_coordinates
    (b : Module.Basis (Fin d) ℝ (Pt d)) (ι : Fin d → Fin k)
    (hb : ∀ j, b j = e (ι j))
    (hne : ∀ i, e i ≠ 0)
    (hnpar : ∀ i j, i ≠ j → ∀ r : ℝ, e i ≠ r • e j)
    (m : Fin k) (hm : ∀ j, m ≠ ι j) :
    ∃ i j : Fin d, i ≠ j ∧ b.repr (e m) i ≠ 0 ∧ b.repr (e m) j ≠ 0 := by
  have hex : ∃ i, b.repr (e m) i ≠ 0 := by
    by_contra! h
    apply hne m
    rw [← b.sum_repr (e m)]
    simp [h]
  obtain ⟨i, hi⟩ := hex
  by_contra! h
  apply hnpar m (ι i) (hm i) (b.repr (e m) i)
  rw [← hb i]
  calc
    e m = ∑ j, b.repr (e m) j • b j := (b.sum_repr (e m)).symm
    _ = b.repr (e m) i • b i := by
      apply Finset.sum_eq_single i
      · intro j _ hji
        rw [h i j hji.symm hi, zero_smul]
      · simp

private lemma nonparallelotope_witness
    (hInt : (interior (segmentSum t e)).Nonempty)
    (hne : ∀ i, e i ≠ 0)
    (hpar : ∀ i j, i ≠ j → ∀ r : ℝ, e i ≠ r • e j)
    (hnp : ¬ IsParallelotope (segmentSum t e)) :
    ∃ (b : Module.Basis (Fin d) ℝ (Pt d)) (ι : Fin d → Fin k),
      Function.Injective ι ∧ (∀ j, b j = e (ι j)) ∧
      ∃ m : Fin k, (∀ j, m ≠ ι j) ∧
        ∃ i j : Fin d, i ≠ j ∧ b.repr (e m) i ≠ 0 ∧ b.repr (e m) j ≠ 0 := by
  obtain ⟨b, ι, hι, hb⟩ := generator_basis hInt
  obtain ⟨m, hm⟩ := extra_generator b ι hι hb hnp
  exact ⟨b, ι, hι, hb, m, hm, extra_coordinates b ι hb hne hpar m hm⟩

end SegmentGeometry

section EdgeRepresentation

variable {d : ℕ}

private def winners (S : Finset (Pt d)) (f : Dual d) : Set (Pt d) :=
  {x | x ∈ S ∧ ∀ y ∈ S, f y ≤ f x}

private def ends (S : Finset (Pt d)) (p f : Dual d) (a b : Pt d) : Prop :=
  a ∈ winners S f ∧ b ∈ winners S f ∧
    ∀ z ∈ winners S f, p b ≤ p z ∧ p z ≤ p a

private lemma winners_nonempty {S : Finset (Pt d)} (hS : S.Nonempty) (f : Dual d) :
    (winners S f).Nonempty := by
  obtain ⟨x, hx, hmax⟩ := S.exists_max_image f hS
  exact ⟨x, hx, hmax⟩

private lemma ends_exist {S : Finset (Pt d)} (hS : S.Nonempty) (p f : Dual d) :
    ∃ a b, ends S p f a b := by
  let T := S.filter (fun x => x ∈ winners S f)
  have hT : T.Nonempty := by
    obtain ⟨x, hx⟩ := winners_nonempty hS f
    exact ⟨x, Finset.mem_filter.mpr ⟨hx.1, hx⟩⟩
  obtain ⟨a, ha, hmax⟩ := T.exists_max_image p hT
  obtain ⟨b, hb, hmin⟩ := T.exists_min_image p hT
  refine ⟨a, b, (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2, ?_⟩
  intro z hz
  have hzT : z ∈ T := Finset.mem_filter.mpr ⟨hz.1, hz⟩
  exact ⟨hmin z hzT, hmax z hzT⟩

private lemma winners_refine {S : Finset (Pt d)} {f g : Dual d}
    (hfg : refines (S - S) f g) :
    winners S g ⊆ winners S f := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  intro y hy
  by_contra! hlt
  have hm : y - x ∈ S - S := Finset.mem_sub.mpr ⟨y, hy, x, hx.1, rfl⟩
  have hpos : 0 < f (y - x) := by
    rw [map_sub]
    linarith
  have hp := hfg _ hm hpos.ne'
  have hg : g (y - x) ≤ 0 := by
    rw [map_sub]
    exact sub_nonpos.mpr (hx.2 y hy)
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hpos.le hg)) hp

private lemma winners_unique {S : Finset (Pt d)} {f : Dual d}
    (hf : regular (S - S) ⊤ f) {x y : Pt d}
    (hx : x ∈ winners S f) (hy : y ∈ winners S f) : x = y := by
  by_contra hne
  have hm : x - y ∈ S - S := Finset.mem_sub.mpr ⟨x, hx.1, y, hy.1, rfl⟩
  apply regular_top_ne hf hm (sub_ne_zero.mpr hne)
  rw [map_sub, le_antisymm (hy.2 x hx.1) (hx.2 y hy.1), sub_self]

private lemma ends_unique {S : Finset (Pt d)} {p f : Dual d}
    (hp : regular (S - S) ⊤ p)
    {a b c u : Pt d} (hab : ends S p f a b) (hcu : ends S p f c u) :
    a = c ∧ b = u := by
  have inj : ∀ x ∈ S, ∀ y ∈ S, p x = p y → x = y := by
    intro x hx y hy hxy
    by_contra hne
    have hm : x - y ∈ S - S := Finset.mem_sub.mpr ⟨x, hx, y, hy, rfl⟩
    apply regular_top_ne hp hm (sub_ne_zero.mpr hne)
    rw [map_sub, hxy, sub_self]
  constructor
  · exact inj a hab.1.1 c hcu.1.1
      (le_antisymm (hcu.2.2 a hab.1).2 (hab.2.2 c hcu.1).2)
  · exact inj b hab.2.1.1 u hcu.2.1.1
      (le_antisymm (hab.2.2 u hcu.2.1).1 (hcu.2.2 b hab.2.1).1)

private lemma convexHull_bound {A : Set (Pt d)} (f : Dual d) (c : ℝ)
    (h : ∀ x ∈ A, f x ≤ c) :
    ∀ x ∈ convexHull ℝ A, f x ≤ c := by
  have hc : Convex ℝ {x : Pt d | f x ≤ c} := by
    intro x hx y hy a b ha hb hab
    change f x ≤ c at hx
    change f y ≤ c at hy
    change f (a • x + b • y) ≤ c
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    calc
      a * f x + b * f y ≤ a * c + b * c :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = c := by rw [← add_mul, hab, one_mul]
  exact convexHull_min (fun x hx => h x hx) hc

private lemma convexHull_tie {A K : Set (Pt d)} (f : Dual d) (c : ℝ)
    (hK : Convex ℝ K)
    (hbound : ∀ x ∈ A, f x ≤ c)
    (htie : ∀ x ∈ A, f x = c → x ∈ K) :
    ∀ x ∈ convexHull ℝ A, f x = c → x ∈ K := by
  let B := {x : Pt d | f x ≤ c ∧ (f x = c → x ∈ K)}
  have hB : Convex ℝ B := by
    intro x hx y hy a b ha hb hab
    have hx' : f x ≤ c := hx.1
    have hy' : f y ≤ c := hy.1
    have hax := mul_le_mul_of_nonneg_left hx' ha
    have hby := mul_le_mul_of_nonneg_left hy' hb
    have hsum : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    refine ⟨?_, ?_⟩
    · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      linarith
    · intro heq
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at heq
      rcases ha.eq_or_lt with ha0 | ha0
      · have hb1 : b = 1 := by linarith
        have hyc : f y = c := by simpa [← ha0, hb1] using heq
        simpa [← ha0, hb1] using hy.2 hyc
      rcases hb.eq_or_lt with hb0 | hb0
      · have ha1 : a = 1 := by linarith
        have hxc : f x = c := by simpa [← hb0, ha1] using heq
        simpa [← hb0, ha1] using hx.2 hxc
      have hxc : f x = c := by
        by_contra hne
        have hlt := mul_lt_mul_of_pos_left (lt_of_le_of_ne hx' hne) ha0
        linarith
      have hyc : f y = c := by
        by_contra hne
        have hlt := mul_lt_mul_of_pos_left (lt_of_le_of_ne hy' hne) hb0
        linarith
      exact hK (hx.2 hxc) (hy.2 hyc) ha hb hab
  have hsub : A ⊆ B := fun x hx => ⟨hbound x hx, htie x hx⟩
  intro x hx
  exact (convexHull_min hsub hB hx).2

private lemma winner_extreme {S : Finset (Pt d)} {f : Dual d} {x : Pt d}
    (hf : regular (S - S) ⊤ f) (hx : x ∈ winners S f) :
    x ∈ (convexHull ℝ (S : Set (Pt d))).extremePoints ℝ := by
  have hbound : ∀ y ∈ (S : Set (Pt d)), f y ≤ f x := hx.2
  have hmax := convexHull_bound f (f x) hbound
  have htie : ∀ y ∈ (S : Set (Pt d)), f y = f x → y ∈ ({x} : Set (Pt d)) := by
    intro y hy heq
    have hw : y ∈ winners S f := by
      refine ⟨hy, ?_⟩
      intro z hz
      rw [heq]
      exact hx.2 z hz
    exact winners_unique hf hw hx
  have huniq := convexHull_tie f (f x) (convex_singleton x) hbound htie
  refine ⟨subset_convexHull ℝ _ hx.1, ?_⟩
  intro y hy z hz hseg
  obtain ⟨a, b, ha, hb, hab, heq⟩ := hseg
  have hfy := hmax y hy
  have hfz := hmax z hz
  have he := congrArg f heq
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at he
  have hyx : f y = f x := by
    by_contra hne
    have h1 := mul_lt_mul_of_pos_left (lt_of_le_of_ne hfy hne) ha
    have h2 := mul_le_mul_of_nonneg_left hfz hb.le
    have h3 : a * f x + b * f x = f x := by rw [← add_mul, hab, one_mul]
    linarith
  exact huniq y hy hyx

private lemma ends_extreme {S : Finset (Pt d)} {p f : Dual d}
    (hp : regular (S - S) ⊤ p) {a b : Pt d} (hab : ends S p f a b) :
    a ∈ (convexHull ℝ (S : Set (Pt d))).extremePoints ℝ ∧
    b ∈ (convexHull ℝ (S : Set (Pt d))).extremePoints ℝ := by
  have aux : ∀ (l : Dual d) (x : Pt d), regular (S - S) ⊤ l →
      x ∈ winners S f → (∀ y ∈ winners S f, l y ≤ l x) →
      x ∈ (convexHull ℝ (S : Set (Pt d))).extremePoints ℝ := by
    intro l x hl hx hmax
    obtain ⟨r, hr, href⟩ := small_perturbation (S - S) f l
    have hreg := regular_perturbation hl (show f ∈ (⊤ : Submodule ℝ (Dual d)) by simp)
      hr href
    apply winner_extreme hreg
    refine ⟨hx.1, ?_⟩
    intro y hy
    rcases (hx.2 y hy).eq_or_lt with heq | hlt
    · have hyw : y ∈ winners S f := by
        refine ⟨hy, ?_⟩
        intro z hz
        rw [heq]
        exact hx.2 z hz
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      exact add_le_add heq.le (mul_le_mul_of_nonneg_left (hmax y hyw) hr.le)
    · have hm : x - y ∈ S - S := Finset.mem_sub.mpr ⟨x, hx.1, y, hy, rfl⟩
      have hpos : 0 < f (x - y) := by rw [map_sub]; linarith
      have hprod := href _ hm hpos.ne'
      have hpos' : 0 < (f + r • l) (x - y) :=
        pos_of_mul_pos_right hprod hpos.le
      rw [map_sub] at hpos'
      linarith
  constructor
  · exact aux p a hp hab.1 (fun y hy => (hab.2.2 y hy).2)
  · have hneg : regular (S - S) ⊤ (-p) := by
      refine ⟨by simp, ?_⟩
      intro x hx hz
      apply hp.2 x hx
      simpa using hz
    apply aux (-p) b hneg hab.2.1
    intro y hy
    simp only [LinearMap.neg_apply]
    exact neg_le_neg (hab.2.2 y hy).1

private lemma max_at_vertex {P : Set (Pt d)} (hP : IsFullDimPolytope P)
    (f : Dual d) :
    ∃ x ∈ P.extremePoints ℝ, ∀ y ∈ P, f y ≤ f x := by
  obtain ⟨⟨S, rfl⟩, hInt⟩ := hP
  have hS : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at hInt
    simp at hInt
  obtain ⟨g, hg, href⟩ := exists_regular_refinement (S - S) ⊤ f (by simp)
  obtain ⟨x, hx⟩ := winners_nonempty hS g
  have hxf := winners_refine href hx
  exact ⟨x, winner_extreme hg hx, convexHull_bound f (f x) hxf.2⟩

private lemma regular_inj_on {S : Finset (Pt d)} {p : Dual d}
    (hp : regular (S - S) ⊤ p) {a b : Pt d}
    (ha : a ∈ S) (hb : b ∈ S) (heq : p a = p b) : a = b := by
  by_contra hne
  have hm : a - b ∈ S - S := Finset.mem_sub.mpr ⟨a, ha, b, hb, rfl⟩
  apply regular_top_ne hp hm (sub_ne_zero.mpr hne)
  rw [map_sub, heq, sub_self]

private lemma cut_multiple {D : Finset (Pt d)} {p h : Dual d}
    {e y : Pt d} (hpe : p e ≠ 0)
    (hh : regular D (cut ⊤ e) h) (hy : y ∈ D) (hhy : h y = 0) :
    y = (p y / p e) • e := by
  funext i
  let q : Dual d := LinearMap.proj i
  have hq : q - (q e / p e) • p ∈ cut ⊤ e := by
    refine ⟨by simp, ?_⟩
    simp [div_mul_cancel₀ _ hpe]
  have hz := hh.2 y hy hhy _ hq
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at hz
  change q y = (p y / p e) * q e
  rw [sub_eq_zero.mp hz]
  ring

private lemma cut_eq_of_regular_zero {D : Finset (Pt d)} {p h : Dual d}
    {e y : Pt d} (hp : regular D ⊤ p)
    (he : e ∈ D) (hne : e ≠ 0) (hh : regular D (cut ⊤ e) h)
    (hy : y ∈ D) (hny : y ≠ 0) (hhy : h y = 0) :
    cut (⊤ : Submodule ℝ (Dual d)) e = cut ⊤ y := by
  have hpe := regular_top_ne hp he hne
  have hpy := regular_top_ne hp hy hny
  have hm := cut_multiple hpe hh hy hhy
  have hr : p y / p e ≠ 0 := div_ne_zero hpy hpe
  ext l
  change (l ∈ (⊤ : Submodule ℝ (Dual d)) ∧ l e = 0) ↔
    (l ∈ (⊤ : Submodule ℝ (Dual d)) ∧ l y = 0)
  have hl : l y = (p y / p e) * l e := by
    calc
      l y = l ((p y / p e) • e) := congrArg l hm
      _ = _ := by rw [map_smul, smul_eq_mul]
  simp [hl, hr]

private lemma ends_bounds {S : Finset (Pt d)} {p f : Dual d}
    {a b : Pt d} (hab : ends S p f a b) :
    ∀ z ∈ convexHull ℝ (winners S f), p b ≤ p z ∧ p z ≤ p a := by
  have hu := convexHull_bound (A := winners S f) p (p a)
    (fun z hz => (hab.2.2 z hz).2)
  have hl := convexHull_bound (A := winners S f) (-p) (-p b)
    (fun z hz => by simpa using (hab.2.2 z hz).1)
  intro z hz
  exact ⟨by simpa using hl z hz, hu z hz⟩

private lemma plane_rank
    {S : Finset (Pt d)} {p f h : Dual d} {e x a c : Pt d}
    (hpe : p e ≠ 0) (hfe : f e = 0) (hfx : f x ≠ 0)
    (hh : regular (S - S) (cut (cut ⊤ e) x) h)
    (ha : a ∈ winners S h) (hc : c ∈ winners S h)
    (hac : f c < f a)
    (hw : ∃ w ∈ vectorSpan ℝ (convexHull ℝ (winners S h)),
      f w = 0 ∧ p w ≠ 0) :
    affineDim (convexHull ℝ (winners S h)) = 2 := by
  let T := winners S h
  let W := vectorSpan ℝ (convexHull ℝ T)
  have annihilate : ∀ l : Dual d, l e = 0 → l x = 0 →
      ∀ y ∈ W, l y = 0 := by
    intro l hle hlx
    have hconst : ∀ z ∈ T, l z = l a := by
      intro z hz
      have hm : z - a ∈ S - S := Finset.mem_sub.mpr ⟨z, hz.1, a, ha.1, rfl⟩
      have hz' : h (z - a) = 0 := by
        rw [map_sub, le_antisymm (ha.2 z hz.1) (hz.2 a ha.1), sub_self]
      have hmem : l ∈ cut (cut ⊤ e) x := ⟨⟨by simp, hle⟩, hlx⟩
      have heq := hh.2 _ hm hz' l hmem
      rwa [map_sub, sub_eq_zero] at heq
    have hupper := convexHull_bound (A := T) l (l a)
      (fun z hz => (hconst z hz).le)
    have hlower := convexHull_bound (A := T) (-l) (-l a)
      (fun z hz => by simp [hconst z hz])
    have hconst' : ∀ z ∈ convexHull ℝ T, l z = l a := by
      intro z hz
      exact le_antisymm (hupper z hz) (by simpa using hlower z hz)
    have hle' : W ≤ LinearMap.ker l := by
      change Submodule.span ℝ
        (Set.image2 (· -ᵥ ·) (convexHull ℝ T) (convexHull ℝ T)) ≤ _
      apply Submodule.span_le.mpr
      rintro _ ⟨u, hu, v, hv, rfl⟩
      change l (u - v) = 0
      rw [map_sub, hconst' u hu, hconst' v hv, sub_self]
    exact fun y hy => LinearMap.mem_ker.mp (hle' hy)
  have hsep : ∀ y ∈ W, f y = 0 → p y = 0 → y = 0 := by
    intro y hy hfy hpy
    funext i
    let q : Dual d := LinearMap.proj i
    let l := q - (q e / p e) • p
    have hle : l e = 0 := by
      simp [l, div_mul_cancel₀ _ hpe]
    have h₁ : (l - (l x / f x) • f) e = 0 := by simp [hle, hfe]
    have h₂ : (l - (l x / f x) • f) x = 0 := by
      simp [div_mul_cancel₀ _ hfx]
    have hz := annihilate _ h₁ h₂ y hy
    change q y = 0
    simpa [l, hfy, hpy] using hz
  let L : W →ₗ[ℝ] ℝ := f.domRestrict W
  let K : Submodule ℝ W := LinearMap.ker L
  let M : K →ₗ[ℝ] ℝ :=
    { toFun := fun y => p y.1.1
      map_add' := fun x y => p.map_add x.1.1 y.1.1
      map_smul' := fun r x => p.map_smul r x.1.1 }
  have hL : LinearMap.range L = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    have hm : a - c ∈ W := vsub_mem_vectorSpan ℝ
      (subset_convexHull ℝ T ha) (subset_convexHull ℝ T hc)
    let y : W := ⟨a - c, hm⟩
    have hny : L y ≠ 0 := by
      change f (a - c) ≠ 0
      rw [map_sub]
      exact sub_ne_zero.mpr hac.ne'
    intro r
    refine ⟨(r / L y) • y, ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hny]
  have hM : LinearMap.range M = ⊤ := by
    obtain ⟨w, hwW, hfw, hpw⟩ := hw
    let y : K := ⟨⟨w, hwW⟩, hfw⟩
    have hny : M y ≠ 0 := hpw
    apply LinearMap.range_eq_top.mpr
    intro r
    refine ⟨(r / M y) • y, ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hny]
  have hker : LinearMap.ker M = ⊥ := by
    apply eq_bot_iff.mpr
    intro y hy
    rw [Submodule.mem_bot]
    apply Subtype.ext
    apply Subtype.ext
    exact hsep y.1.1 y.1.2 y.2 (LinearMap.mem_ker.mp hy)
  have hK : Module.finrank ℝ K = 1 :=
    (LinearEquiv.ofBijective M ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp hM⟩).finrank_eq.trans
      (Module.finrank_self ℝ)
  have hrL := LinearMap.finrank_range_add_finrank_ker L
  rw [hL] at hrL
  change Module.finrank ℝ W = 2
  change Module.finrank ℝ (⊤ : Submodule ℝ ℝ) + Module.finrank ℝ K =
    Module.finrank ℝ W at hrL
  rw [hK] at hrL
  simpa using hrL.symm

private lemma opposite_width_in_plane
    {S : Finset (Pt d)} {p f g h : Dual d} {e x a b c u : Pt d}
    (hp : regular (S - S) ⊤ p)
    (h2cs : ∀ F : Set (Pt d),
      IsTwoFace (convexHull ℝ (S : Set (Pt d))) F → IsCentrallySymmetric F)
    (he : e ∈ S - S) (hne : e ≠ 0)
    (hf : regular (S - S) (cut ⊤ e) f)
    (hg : regular (S - S) (cut ⊤ e) g)
    (hx : x ∈ S - S) (hcross : f x * g x < 0)
    (hh : regular (S - S) (cut (cut ⊤ e) x) h)
    (hhf : refines (S - S) h f) (hhg : refines (S - S) h g)
    (hopp : ∀ y ∈ S - S, h y = 0 → f y * g y ≤ 0)
    (hab : ends S p f a b) (hcu : ends S p g c u) :
    a - b = c - u := by
  let T := winners S h
  let F := convexHull ℝ T
  have haf : a ∈ T := winners_refine hhf hab.1
  have hbf : b ∈ T := winners_refine hhf hab.2.1
  have hcf : c ∈ T := winners_refine hhg hcu.1
  have huf : u ∈ T := winners_refine hhg hcu.2.1
  have hpe := regular_top_ne hp he hne
  have hfx : f x ≠ 0 := by
    intro hz
    simp [hz] at hcross
  have hdiff : ∀ y ∈ T, ∀ z ∈ T, h (y - z) = 0 := by
    intro y hy z hz
    rw [map_sub, sub_eq_zero]
    exact le_antisymm (hz.2 y hy.1) (hy.2 z hz.1)
  have hmin : ∀ z ∈ T, f c ≤ f z := by
    intro z hz
    by_contra! hlt
    have hm : c - z ∈ S - S := Finset.mem_sub.mpr ⟨c, hcf.1, z, hz.1, rfl⟩
    have hfc : 0 < f (c - z) := by rw [map_sub]; exact sub_pos.mpr hlt
    have hgc : 0 ≤ g (c - z) := by
      rw [map_sub]
      exact sub_nonneg.mpr (hcu.1.2 z hz.1)
    have hgc' : g (c - z) ≠ 0 :=
      mt (regular_same_zeros hf hg hm).mpr hfc.ne'
    exact (not_lt_of_ge (hopp _ hm (hdiff c hcf z hz)))
      (mul_pos hfc (lt_of_le_of_ne hgc (Ne.symm hgc')))
  have hmax : ∀ z ∈ T, f z ≤ f a := fun z hz => hab.1.2 z hz.1
  have htieg : ∀ z ∈ T, f z = f c → z ∈ winners S g := by
    intro z hz heq
    have hm : z - c ∈ S - S := Finset.mem_sub.mpr ⟨z, hz.1, c, hcf.1, rfl⟩
    have hz' : f (z - c) = 0 := by rw [map_sub, heq, sub_self]
    have hg' := (regular_same_zeros hf hg hm).mp hz'
    rw [map_sub, sub_eq_zero] at hg'
    exact ⟨hz.1, fun y hy => by rw [hg']; exact hcu.1.2 y hy⟩
  have htief : ∀ z ∈ T, f z = f a → z ∈ winners S f := by
    intro z hz heq
    exact ⟨hz.1, fun y hy => by rw [heq]; exact hab.1.2 y hy⟩
  rcases (hmin a haf).eq_or_lt with heq | hlt
  · have hw : winners S f = winners S g := by
      apply Set.Subset.antisymm
      · intro z hz
        have hzT := winners_refine hhf hz
        exact htieg z hzT (le_antisymm ((hmax z hzT).trans heq.ge) (hmin z hzT))
      · intro z hz
        have hzT := winners_refine hhg hz
        exact htief z hzT (le_antisymm (hmax z hzT) (heq.ge.trans (hmin z hzT)))
    have hcu' : ends S p f c u := by
      unfold ends
      rw [hw]
      exact hcu
    obtain ⟨rfl, rfl⟩ := ends_unique hp hab hcu'
    rfl
  have hfab : f a = f b :=
    le_antisymm (hab.2.1.2 a hab.1.1) (hab.1.2 b hab.2.1.1)
  have hfcu : f c = f u := by
    have hm : c - u ∈ S - S := Finset.mem_sub.mpr ⟨c, hcf.1, u, huf.1, rfl⟩
    have hz : g (c - u) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact le_antisymm (hcu.2.1.2 c hcu.1.1) (hcu.1.2 u hcu.2.1.1)
    have hz' := (regular_same_zeros hf hg hm).mpr hz
    rwa [map_sub, sub_eq_zero] at hz'
  by_cases hboth : a = b ∧ c = u
  · simp [hboth.1, hboth.2]
  have hw : ∃ w ∈ vectorSpan ℝ F, f w = 0 ∧ p w ≠ 0 := by
    by_cases hab' : a = b
    · have hcu' : c ≠ u := fun h' => hboth ⟨hab', h'⟩
      refine ⟨c - u, vsub_mem_vectorSpan ℝ
        (subset_convexHull ℝ T hcf) (subset_convexHull ℝ T huf), ?_, ?_⟩
      · rw [map_sub, hfcu, sub_self]
      · rw [map_sub, sub_ne_zero]
        exact fun h' => hcu' (regular_inj_on hp hcf.1 huf.1 h')
    · refine ⟨a - b, vsub_mem_vectorSpan ℝ
        (subset_convexHull ℝ T haf) (subset_convexHull ℝ T hbf), ?_, ?_⟩
      · rw [map_sub, hfab, sub_self]
      · rw [map_sub, sub_ne_zero]
        exact fun h' => hab' (regular_inj_on hp haf.1 hbf.1 h')
  have hdim : affineDim F = 2 :=
    plane_rank hpe hf.1.2 hfx hh haf hcf hlt hw
  have hbound : ∀ z ∈ (S : Set (Pt d)), h z ≤ h a := haf.2
  have hface : IsFace (convexHull ℝ (S : Set (Pt d))) F := by
    have hsub : T ⊆ (S : Set (Pt d)) := fun _ hz => hz.1
    have hmaxh := convexHull_bound h (h a) hbound
    let φ : Pt d →ᵃ[ℝ] ℝ := AffineMap.const ℝ (Pt d) (h a) - h.toAffineMap
    have hφ : ∀ z, φ z = h a - h z := fun _ => rfl
    refine ⟨convexHull_mono hsub, ⟨a, subset_convexHull ℝ T haf⟩,
      φ, fun z hz => by rw [hφ]; exact sub_nonneg.mpr (hmaxh z hz), ?_⟩
    ext z
    constructor
    · intro hz
      refine ⟨convexHull_mono hsub hz, ?_⟩
      rw [hφ, sub_eq_zero]
      have hu := convexHull_bound (A := T) h (h a) (fun y hy => haf.2 y hy.1) z hz
      have hl := convexHull_bound (A := T) (-h) (-h a)
        (fun y hy => by simpa using hy.2 a haf.1) z hz
      exact le_antisymm (by simpa using hl) hu
    · rintro ⟨hz, hz'⟩
      rw [hφ, sub_eq_zero] at hz'
      apply convexHull_tie h (h a) (convex_convexHull ℝ T) hbound _ z hz hz'.symm
      intro y hy hy'
      apply subset_convexHull ℝ T
      exact ⟨hy, fun w hw' => by rw [hy']; exact hbound w hw'⟩
  obtain ⟨o, ho⟩ := h2cs F ⟨hface, hdim⟩
  let R := fun z : Pt d => (2 : ℝ) • o - z
  have hR : ∀ z ∈ F, R z ∈ F := fun z hz => (ho z).mpr hz
  have hupper := convexHull_bound (A := T) f (f a) hmax
  have hlower : ∀ z ∈ F, f c ≤ f z := by
    have hn := convexHull_bound (A := T) (-f) (-f c)
      (fun z hz => by simpa using hmin z hz)
    intro z hz
    simpa using hn z hz
  have hRa := hR a (subset_convexHull ℝ T haf)
  have hRb := hR b (subset_convexHull ℝ T hbf)
  have hRc := hR c (subset_convexHull ℝ T hcf)
  have hRu := hR u (subset_convexHull ℝ T huf)
  have hRf : ∀ z, f (R z) = 2 * f o - f z := by
    intro z
    simp [R]
  have hRp : ∀ z, p (R z) = 2 * p o - p z := by
    intro z
    simp [R]
  have hsum : 2 * f o = f a + f c := by
    have h₁ := hlower _ hRa
    have h₂ := hupper _ hRc
    rw [hRf] at h₁ h₂
    linarith
  have hhigh : ∀ z ∈ F, f z = f a → p b ≤ p z ∧ p z ≤ p a := by
    intro z hz heq
    apply ends_bounds hab
    exact convexHull_tie f (f a) (convex_convexHull ℝ (winners S f))
      hmax (fun y hy hy' => subset_convexHull ℝ _ (htief y hy hy')) z hz heq
  have hlow : ∀ z ∈ F, f z = f c → p u ≤ p z ∧ p z ≤ p c := by
    intro z hz heq
    apply ends_bounds hcu
    apply convexHull_tie (-f) (-f c) (convex_convexHull ℝ (winners S g))
      (A := T) _ _ z hz
    · simp [heq]
    · intro y hy
      simpa using hmin y hy
    · intro y hy hy'
      apply subset_convexHull ℝ _
      exact htieg y hy (by simpa using hy')
  have h₁ := (hlow _ hRa (by rw [hRf, hsum]; ring)).1
  have h₂ := (hlow _ hRb (by rw [hRf, hsum, hfab]; ring)).2
  have h₃ := (hhigh _ hRc (by rw [hRf, hsum]; ring)).1
  have h₄ := (hhigh _ hRu (by rw [hRf, hsum, hfcu]; ring)).2
  rw [hRp] at h₁ h₂ h₃ h₄
  have heqp : p (a - b) = p (c - u) := by
    rw [map_sub, map_sub]
    linarith
  have hm₁ : a - b ∈ S - S := Finset.mem_sub.mpr ⟨a, haf.1, b, hbf.1, rfl⟩
  have hm₂ : c - u ∈ S - S := Finset.mem_sub.mpr ⟨c, hcf.1, u, huf.1, rfl⟩
  have hz₁ : f (a - b) = 0 := by rw [map_sub, hfab, sub_self]
  have hz₂ : f (c - u) = 0 := by rw [map_sub, hfcu, sub_self]
  calc
    a - b = (p (a - b) / p e) • e := cut_multiple hpe hf hm₁ hz₁
    _ = (p (c - u) / p e) • e := by rw [heqp]
    _ = c - u := (cut_multiple hpe hf hm₂ hz₂).symm

private lemma width_constant
    {S : Finset (Pt d)} (hS : S.Nonempty)
    {p : Dual d} (hp : regular (S - S) ⊤ p)
    (h2cs : ∀ F : Set (Pt d),
      IsTwoFace (convexHull ℝ (S : Set (Pt d))) F → IsCentrallySymmetric F)
    {e : Pt d} (he : e ∈ S - S) (hne : e ≠ 0)
    {f g : Dual d} (hf : regular (S - S) (cut ⊤ e) f)
    (hg : regular (S - S) (cut ⊤ e) g)
    {a b c u : Pt d} (hab : ends S p f a b) (hcu : ends S p g c u) :
    a - b = c - u := by
  choose A B hAB using (fun l : Dual d => ends_exist hS p l)
  let F : Dual d → Pt d := fun l => A l - B l
  have hsame : ∀ l m, regular (S - S) (cut ⊤ e) l →
      regular (S - S) (cut ⊤ e) m →
      refines (S - S) l m → F l = F m := by
    intro l m hl hm href
    have href' : refines (S - S) m l := by
      intro y hy hmy
      have hly : l y ≠ 0 := mt (regular_same_zeros hl hm hy).mp hmy
      rw [mul_comm]
      exact href y hy hly
    have hw : winners S l = winners S m :=
      Set.Subset.antisymm (winners_refine href') (winners_refine href)
    have hAB' : ends S p l (A m) (B m) := by
      unfold ends
      rw [hw]
      exact hAB m
    obtain ⟨ha, hb⟩ := ends_unique hp (hAB l) hAB'
    simp only [F, ha, hb]
  have hwall : ∀ l m h x, regular (S - S) (cut ⊤ e) l →
      regular (S - S) (cut ⊤ e) m →
      x ∈ S - S → l x * m x < 0 →
      regular (S - S) (cut (cut ⊤ e) x) h →
      refines (S - S) h l → refines (S - S) h m →
      (∀ y ∈ S - S, h y = 0 → l y * m y ≤ 0) → F l = F m := by
    intro l m h x hl hm hx hcross hh hhl hhm hopp
    exact opposite_width_in_plane hp h2cs he hne hl hm hx hcross hh hhl hhm hopp
      (hAB l) (hAB m)
  have heq := arrangement_connected (S - S) (cut ⊤ e) F hsame hwall f g hf hg
  obtain ⟨ha, hb⟩ := ends_unique hp hab (hAB f)
  obtain ⟨hc, hu⟩ := ends_unique hp hcu (hAB g)
  rw [ha, hb, hc, hu]
  exact heq

private lemma wall_winner
    {S : Finset (Pt d)} {p f h : Dual d} {x a b q : Pt d}
    (hp : regular (S - S) ⊤ p)
    (hx : x ∈ S - S) (hnx : x ≠ 0)
    (hh : regular (S - S) (cut ⊤ x) h)
    (hf : regular (S - S) ⊤ f)
    (href : refines (S - S) h f)
    (hab : ends S p h a b) (hq : q ∈ winners S f) :
    q = b + (if 0 < f (a - b) then a - b else 0) := by
  have hqh := winners_refine href hq
  have hbq := (hab.2.2 q hqh).1
  have hqa := (hab.2.2 q hqh).2
  by_cases heq : a = b
  · subst a
    have hqb := regular_inj_on hp hq.1 hab.2.1.1 (le_antisymm hqa hbq)
    simp [hqb]
  have hne := sub_ne_zero.mpr heq
  have hm : a - b ∈ S - S := Finset.mem_sub.mpr ⟨a, hab.1.1, b, hab.2.1.1, rfl⟩
  have hz : h (a - b) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact le_antisymm (hab.2.1.2 a hab.1.1) (hab.1.2 b hab.2.1.1)
  have hcut := cut_eq_of_regular_zero hp hx hnx hh hm hne hz
  have hh' : regular (S - S) (cut ⊤ (a - b)) h := hcut ▸ hh
  have hpab : 0 < p (a - b) := by
    apply lt_of_le_of_ne
    · rw [map_sub]
      exact sub_nonneg.mpr (hbq.trans hqa)
    · exact (regular_top_ne hp hm hne).symm
  have hfab := regular_top_ne hf hm hne
  by_cases hpos : 0 < f (a - b)
  · rw [if_pos hpos, add_sub_cancel]
    by_contra hneq
    have hma : a - q ∈ S - S := Finset.mem_sub.mpr ⟨a, hab.1.1, q, hq.1, rfl⟩
    have hza : h (a - q) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact le_antisymm (hqh.2 a hab.1.1) (hab.1.2 q hq.1)
    have hpa : 0 < p (a - q) := by
      apply lt_of_le_of_ne
      · rw [map_sub]
        exact sub_nonneg.mpr hqa
      · exact (regular_top_ne hp hma (sub_ne_zero.mpr (Ne.symm hneq))).symm
    have hfa : 0 < f (a - q) := by
      rw [cut_multiple hpab.ne' hh' hma hza, map_smul, smul_eq_mul]
      exact mul_pos (div_pos hpa hpab) hpos
    rw [map_sub] at hfa
    exact (not_lt_of_ge (hq.2 a hab.1.1)) (sub_pos.mp hfa)
  · rw [if_neg hpos, add_zero]
    have hneg := lt_of_le_of_ne (le_of_not_gt hpos) hfab
    by_contra hneq
    have hmb : q - b ∈ S - S := Finset.mem_sub.mpr ⟨q, hq.1, b, hab.2.1.1, rfl⟩
    have hzb : h (q - b) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact le_antisymm (hab.2.1.2 q hq.1) (hqh.2 b hab.2.1.1)
    have hpb : 0 < p (q - b) := by
      apply lt_of_le_of_ne
      · rw [map_sub]
        exact sub_nonneg.mpr hbq
      · exact (regular_top_ne hp hmb (sub_ne_zero.mpr hneq)).symm
    have hfb : f (q - b) < 0 := by
      rw [cut_multiple hpab.ne' hh' hmb hzb, map_smul, smul_eq_mul]
      exact mul_neg_of_pos_of_neg (div_pos hpb hpab) hneg
    rw [map_sub] at hfb
    exact (not_lt_of_ge (hq.2 b hab.2.1.1)) (sub_neg.mp hfb)

private lemma support_set_eq {A B : Set (Pt d)}
    (hA : Convex ℝ A) (hcA : IsClosed A)
    (hB : Convex ℝ B) (hcB : IsClosed B)
    (hs : ∀ f : Dual d, ∃ x ∈ A, x ∈ B ∧
      (∀ y ∈ A, f y ≤ f x) ∧ (∀ y ∈ B, f y ≤ f x)) :
    A = B := by
  apply Set.Subset.antisymm
  · intro y hy
    by_contra hny
    obtain ⟨f, r, hr, hy'⟩ := geometric_hahn_banach_closed_point hB hcB hny
    obtain ⟨x, hx, hx', hmax, _⟩ := hs f.toLinearMap
    have hle : f y ≤ f x := hmax y hy
    exact (not_lt_of_ge hle) ((hr x hx').trans hy')
  · intro y hy
    by_contra hny
    obtain ⟨f, r, hr, hy'⟩ := geometric_hahn_banach_closed_point hA hcA hny
    obtain ⟨x, hx, hx', _, hmax⟩ := hs f.toLinearMap
    have hle : f y ≤ f x := hmax y hy
    exact (not_lt_of_ge hle) ((hr x hx).trans hy')

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 120000 in
private lemma assemble_edge_sum
    {S : Finset (Pt d)} (hS : S.Nonempty)
    {p : Dual d} (hp : regular (S - S) ⊤ p)
    (hwidth : ∀ e ∈ S - S, e ≠ 0 →
      ∀ f g, regular (S - S) (cut ⊤ e) f →
        regular (S - S) (cut ⊤ e) g →
        ∀ a b c u, ends S p f a b → ends S p g c u → a - b = c - u) :
    ∃ (k : ℕ) (t : Pt d) (e : Fin k → Pt d),
      (∀ i, e i ≠ 0) ∧
      (∀ i j, i ≠ j → ∀ r : ℝ, e i ≠ r • e j) ∧
      convexHull ℝ (S : Set (Pt d)) = segmentSum t e ∧
      ∀ i, ∃ f a b, ends S p f a b ∧ e i = a - b := by
  let D := S - S
  let E := D.filter (fun y => y ≠ 0 ∧
    ∃ f a b, regular D (cut ⊤ y) f ∧ ends S p f a b ∧ y = a - b)
  let k := Fintype.card ↥E
  let σ : Fin k ≃ ↥E := (Fintype.equivFin ↥E).symm
  let e : Fin k → Pt d := fun i => (σ i).1
  have he : ∀ i, e i ∈ E := fun i => (σ i).2
  have hD : ∀ i, e i ∈ S - S := fun i => (Finset.mem_filter.mp (he i)).1
  have hne : ∀ i, e i ≠ 0 := fun i => (Finset.mem_filter.mp (he i)).2.1
  have hext : ∀ i, ∃ f a b, regular (S - S) (cut ⊤ (e i)) f ∧
      ends S p f a b ∧ e i = a - b :=
    fun i => (Finset.mem_filter.mp (he i)).2.2
  have hinj : Function.Injective e := by
    intro i j hij
    exact σ.injective (Subtype.ext hij)
  have hsurj : ∀ y ∈ E, ∃ i, e i = y := by
    intro y hy
    obtain ⟨i, hi⟩ := σ.surjective ⟨y, hy⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  have hpar : ∀ i j, i ≠ j → ∀ r : ℝ, e i ≠ r • e j := by
    intro i j hij r hr
    obtain ⟨f, a, b, hf, hab, hi⟩ := hext i
    obtain ⟨g, c, u, hg, hcu, hj⟩ := hext j
    have hzero : g (e i) = 0 := by rw [hr, map_smul, hg.1.2, smul_zero]
    have hcut := cut_eq_of_regular_zero hp (hD j) (hne j) hg
      (hD i) (hne i) hzero
    have hg' : regular (S - S) (cut ⊤ (e i)) g := hcut ▸ hg
    apply hij
    apply hinj
    exact hi.trans ((hwidth _ (hD i) (hne i) f g hf hg' a b c u hab hcu).trans hj.symm)
  choose V hV using (fun f : Dual d => winners_nonempty hS f)
  let term : Dual d → Fin k → Pt d :=
    fun f i => if 0 < f (e i) then e i else 0
  let Z : Dual d → Pt d := fun f => ∑ i, term f i
  let F : Dual d → Pt d := fun f => V f - Z f
  have hterm : ∀ f g : Dual d, ∀ i, 0 < f (e i) * g (e i) →
      term f i = term g i := by
    intro f g i hfg
    rcases mul_pos_iff.mp hfg with h | h
    · simp [term, h.1, h.2]
    · simp [term, not_lt.mpr h.1.le, not_lt.mpr h.2.le]
  have hsame : ∀ f g, regular (S - S) ⊤ f → regular (S - S) ⊤ g →
      refines (S - S) f g → F f = F g := by
    intro f g hf hg href
    have hv := winners_unique hf (hV f) (winners_refine href (hV g))
    have hz : Z f = Z g := by
      apply Finset.sum_congr rfl
      intro i _
      exact hterm f g i (href _ (hD i) (regular_top_ne hf (hD i) (hne i)))
    exact congrArg₂ (· - ·) hv hz
  have hwall : ∀ f g h x, regular (S - S) ⊤ f → regular (S - S) ⊤ g →
      x ∈ S - S → f x * g x < 0 → regular (S - S) (cut ⊤ x) h →
      refines (S - S) h f → refines (S - S) h g →
      (∀ y ∈ S - S, h y = 0 → f y * g y ≤ 0) → F f = F g := by
    intro f g h x hf hg hx hcross hh hhf hhg _
    have hnx : x ≠ 0 := by
      intro hz
      simp [hz] at hcross
    obtain ⟨a, b, hab⟩ := ends_exist hS p h
    have hvf := wall_winner hp hx hnx hh hf hhf hab (hV f)
    have hvg := wall_winner hp hx hnx hh hg hhg hab (hV g)
    have hz : ∀ i, h (e i) = 0 → e i = a - b := by
      intro i hi
      obtain ⟨l, c, u, hl, hcu, hei⟩ := hext i
      have hcut := cut_eq_of_regular_zero hp hx hnx hh (hD i) (hne i) hi
      have hh' : regular (S - S) (cut ⊤ (e i)) h := hcut ▸ hh
      exact hei.trans (hwidth _ (hD i) (hne i) l h hl hh' c u a b hcu hab)
    have hequal : ∀ i, e i ≠ a - b → term f i = term g i := by
      intro i hi
      have hhi : h (e i) ≠ 0 := fun heq => hi (hz i heq)
      apply hterm
      exact same_sign_trans (by rw [mul_comm]; exact hhf _ (hD i) hhi)
        (hhg _ (hD i) hhi)
    by_cases hab' : a = b
    · have hz' : Z f = Z g := by
        apply Finset.sum_congr rfl
        intro i _
        apply hequal
        simpa [hab'] using hne i
      simp [hab'] at hvf hvg
      simp [F, hvf, hvg, hz']
    · have hm : a - b ∈ S - S :=
        Finset.mem_sub.mpr ⟨a, hab.1.1, b, hab.2.1.1, rfl⟩
      have h₀ : h (a - b) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact le_antisymm (hab.2.1.2 a hab.1.1) (hab.1.2 b hab.2.1.1)
      have hcut := cut_eq_of_regular_zero hp hx hnx hh hm (sub_ne_zero.mpr hab') h₀
      have hh' : regular (S - S) (cut ⊤ (a - b)) h := hcut ▸ hh
      have hmE : a - b ∈ E := Finset.mem_filter.mpr
        ⟨hm, sub_ne_zero.mpr hab', h, a, b, hh', hab, rfl⟩
      obtain ⟨i, hi⟩ := hsurj _ hmE
      have hsum : Z f - Z g = term f i - term g i := by
        unfold Z
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_eq_single i
        · intro j _ hji
          apply sub_eq_zero.mpr
          apply hequal
          exact fun hj => hji (hinj (hj.trans hi.symm))
        · exact fun h => (h (Finset.mem_univ i)).elim
      have hv : V f - V g = Z f - Z g := by
        rw [hsum, hvf, hvg]
        simp only [term, hi]
        abel
      unfold F
      calc
        V f - Z f = (V f - V g) - (Z f - Z g) + (V g - Z g) := by abel
        _ = V g - Z g := by rw [hv, sub_self, zero_add]
  let t := F p
  have htranslate : ∀ f, regular (S - S) ⊤ f → V f = t + Z f := by
    intro f hf
    have heq := arrangement_connected (S - S) ⊤ F hsame hwall f p hf hp
    exact sub_eq_iff_eq_add.mp heq
  refine ⟨k, t, e, hne, hpar, ?_, ?_⟩
  · apply support_set_eq (convex_convexHull ℝ _)
      (S.finite_toSet.isCompact_convexHull ℝ).isClosed
      (segmentSum_convex t e) (segmentSum_compact t e).isClosed
    intro f
    obtain ⟨g, hg, href⟩ := exists_regular_refinement (S - S) ⊤ f (by simp)
    have hw := winners_refine href (hV g)
    refine ⟨V g, subset_convexHull ℝ _ hw.1, ?_,
      convexHull_bound f (f (V g)) hw.2, ?_⟩
    · refine ⟨fun i => if 0 < g (e i) then 1 else 0, ?_, ?_⟩
      · intro i
        by_cases hi : 0 < g (e i) <;> simp [hi]
      · rw [htranslate g hg]
        unfold Z
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : 0 < g (e i)
        · simp only [term, if_pos hi, one_smul]
        · simp only [term, if_neg hi, zero_smul]
    · rintro y ⟨c, hc, rfl⟩
      rw [htranslate g hg]
      unfold Z
      rw [map_add, map_add, map_sum, map_sum]
      apply add_le_add le_rfl
      apply Finset.sum_le_sum
      intro i _
      rw [map_smul, smul_eq_mul]
      by_cases hi : f (e i) = 0
      · by_cases hgi : 0 < g (e i) <;> simp [term, hgi, hi]
      · rcases mul_pos_iff.mp (href _ (hD i) hi) with h | h
        · simp only [term, if_pos h.2]
          exact mul_le_of_le_one_left h.1.le (hc i).2
        · simp only [term, if_neg (not_lt.mpr h.2.le), map_zero]
          exact mul_nonpos_of_nonneg_of_nonpos (hc i).1 h.1.le
  · intro i
    obtain ⟨f, a, b, _, hab, hi⟩ := hext i
    exact ⟨f, a, b, hab, hi⟩

private lemma edge_representation {P : Set (Pt d)}
    (hP : IsFullDimPolytope P)
    (h2cs : ∀ F : Set (Pt d), IsTwoFace P F → IsCentrallySymmetric F) :
    ∃ (k : ℕ) (t : Pt d) (e : Fin k → Pt d),
      (∀ i, e i ≠ 0) ∧
      (∀ i j, i ≠ j → ∀ r : ℝ, e i ≠ r • e j) ∧
      P = segmentSum t e ∧
      ∀ i, ∃ a ∈ P.extremePoints ℝ, ∃ b ∈ P.extremePoints ℝ, e i = a - b := by
  obtain ⟨⟨S, rfl⟩, hInt⟩ := hP
  have hS : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at hInt
    simp at hInt
  obtain ⟨p, hp, _⟩ := exists_regular_refinement (S - S) ⊤ 0 (by simp)
  have hw : ∀ e ∈ S - S, e ≠ 0 →
      ∀ f g, regular (S - S) (cut ⊤ e) f →
        regular (S - S) (cut ⊤ e) g →
        ∀ a b c u, ends S p f a b → ends S p g c u → a - b = c - u := by
    intro e he hne f g hf hg a b c u hab hcu
    exact width_constant hS hp h2cs he hne hf hg hab hcu
  obtain ⟨k, t, e, hne, hpar, heq, hedges⟩ := assemble_edge_sum hS hp hw
  refine ⟨k, t, e, hne, hpar, heq, ?_⟩
  intro i
  obtain ⟨f, a, b, hab, hi⟩ := hedges i
  have hext := ends_extreme hp hab
  exact ⟨a, hext.1, b, hext.2, hi⟩

private lemma lemma_2_1_a_lattice {Λ : AddSubgroup (Pt d)} {P : Set (Pt d)}
    (hP : IsLatticePolytope Λ P)
    (h2cs : ∀ F : Set (Pt d), IsTwoFace P F → IsCentrallySymmetric F) :
    ∃ (k : ℕ) (t : Pt d) (e : Fin k → Pt d),
      (∀ i, e i ≠ 0) ∧
      (∀ i j, i ≠ j → ∀ r : ℝ, e i ≠ r • e j) ∧
      P = segmentSum t e ∧ ∀ i, e i ∈ Λ := by
  obtain ⟨k, t, e, hne, hpar, heq, hedges⟩ := edge_representation hP.1 h2cs
  obtain ⟨v₀, hv₀, hlat⟩ := hP.2.2
  refine ⟨k, t, e, hne, hpar, heq, ?_⟩
  intro i
  obtain ⟨a, ha, b, hb, hi⟩ := hedges i
  have hm := Λ.sub_mem (hlat a ha) (hlat b hb)
  rw [sub_sub_sub_cancel_right] at hm
  rwa [hi]

end EdgeRepresentation

/-- **Lemma 2.1(a):** Every full-dimensional `d`-polytope (`d ≥ 1`) whose `2`-faces are all
centrally symmetric is a zonotope (with generators from its edge directions, and if `P` is a
lattice polytope for `Λ`, its generators lie in `Λ`). -/
theorem lemma_2_1_a {d : ℕ} (hd : 1 ≤ d) {P : Set (Fin d → ℝ)}
    (hP : IsFullDimPolytope P)
    (h2cs : ∀ F : Set (Fin d → ℝ), IsTwoFace P F → IsCentrallySymmetric F) :
    IsZonotope P := by
  obtain ⟨k, t, e, hne, hpar, heq, _⟩ := edge_representation hP h2cs
  exact ⟨k, t, e, hne, hpar, heq⟩

section FacetSlacks

variable {d k : ℕ} {t : Fin d → ℝ} {e : Fin k → (Fin d → ℝ)}

private lemma coordinate_facet_span
    (b : Module.Basis (Fin d) ℝ (Pt d)) (ι : Fin d → Fin k)
    (hb : ∀ j, b j = e (ι j)) (j : Fin d)
    (lo : Pt d) (hlo : lo ∈ segmentSum t e)
    (hmin : ∀ x ∈ segmentSum t e, b.coord j lo ≤ b.coord j x) :
    vectorSpan ℝ {x ∈ segmentSum t e | b.coord j x = b.coord j lo} =
      LinearMap.ker (b.coord j) := by
  let F := {x ∈ segmentSum t e | b.coord j x = b.coord j lo}
  have hdir : ∀ l : Fin d, l ≠ j → b l ∈ vectorSpan ℝ F := by
    intro l hlj
    obtain ⟨a, ha, hslide⟩ := segmentSum_slide hlo (ι l)
    have hzero : b.coord j (e (ι l)) = 0 := by
      rw [← hb l]
      simp [Module.Basis.coord_apply, hlj, hlj.symm]
    have hmem : ∀ r ∈ Set.Icc (0 : ℝ) 1,
        lo + (r - a) • e (ι l) ∈ F := by
      intro r hr
      refine ⟨hslide r hr, ?_⟩
      rw [map_add, map_smul, hzero, smul_zero, add_zero]
    have hdiff := vsub_mem_vectorSpan ℝ
      (hmem 1 (by simp)) (hmem 0 (by simp))
    change lo + (1 - a) • e (ι l) - (lo + (0 - a) • e (ι l)) ∈
      vectorSpan ℝ F at hdiff
    have heq : lo + (1 - a) • e (ι l) - (lo + (0 - a) • e (ι l)) =
        e (ι l) := by module
    rw [heq] at hdiff
    rwa [hb l]
  apply le_antisymm
  · change Submodule.span ℝ (Set.image2 (· -ᵥ ·) F F) ≤ _
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, y, hy, rfl⟩
    change b.coord j (x - y) = 0
    rw [map_sub, hx.2, hy.2, sub_self]
  · intro x hx
    have hxj : b.repr x j = 0 := by
      exact LinearMap.mem_ker.mp hx
    rw [← b.sum_repr x]
    apply Submodule.sum_mem
    intro l _
    by_cases hlj : l = j
    · subst l
      rw [hxj, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (hdir l hlj)

private lemma coordinate_facet_dim
    (b : Module.Basis (Fin d) ℝ (Pt d)) (ι : Fin d → Fin k)
    (hb : ∀ j, b j = e (ι j)) (j : Fin d)
    (lo : Pt d) (hlo : lo ∈ segmentSum t e)
    (hmin : ∀ x ∈ segmentSum t e, b.coord j lo ≤ b.coord j x) :
    affineDim {x ∈ segmentSum t e | b.coord j x = b.coord j lo} + 1 = d := by
  have hrange : LinearMap.range (b.coord j) = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro r
    refine ⟨r • b j, ?_⟩
    simp [Module.Basis.coord_apply]
  have hrank := LinearMap.finrank_range_add_finrank_ker (b.coord j)
  rw [hrange] at hrank
  simp [Pt] at hrank
  unfold affineDim
  rw [coordinate_facet_span b ι hb j lo hlo hmin]
  omega

private noncomputable def normalizedCoord (f : Dual d) (a w : ℝ) :
    Pt d →ᵃ[ℝ] ℝ where
  toFun := fun x => (f x - a) / w
  linear := w⁻¹ • f
  map_vadd' := by
    intro x y
    change (f (y + x) - a) / w = w⁻¹ * f y + (f x - a) / w
    rw [map_add]
    ring

private lemma normalizedCoord_apply (f : Dual d) (a w : ℝ) (x : Pt d) :
    normalizedCoord f a w x = (f x - a) / w := rfl

private lemma normalized_coordinate_slack
    (hP : IsFullDimPolytope (segmentSum t e))
    (b : Module.Basis (Fin d) ℝ (Pt d)) (ι : Fin d → Fin k)
    (hb : ∀ j, b j = e (ι j)) (j : Fin d)
    (lo hi : Pt d) (hlo : lo ∈ segmentSum t e) (hhi : hi ∈ segmentSum t e)
    (hmin : ∀ x ∈ segmentSum t e, b.coord j lo ≤ b.coord j x)
    (hmax : ∀ x ∈ segmentSum t e, b.coord j x ≤ b.coord j hi)
    (hpos : 0 < b.coord j hi - b.coord j lo) :
    IsNormalizedFacetSlack (segmentSum t e)
      (normalizedCoord (b.coord j) (b.coord j lo) (b.coord j hi - b.coord j lo)) := by
  let f := b.coord j
  let w := f hi - f lo
  let g := normalizedCoord f (f lo) w
  have hw : 0 < w := hpos
  have hzero : ∀ x, g x = 0 ↔ f x = f lo := by
    intro x
    simp only [g, normalizedCoord_apply, div_eq_zero_iff, hw.ne',
      or_false, sub_eq_zero]
  have hlo0 : g lo = 0 := (hzero lo).mpr rfl
  have hhi1 : g hi = 1 := by
    change w / w = 1
    exact div_self hw.ne'
  have hbounds : ∀ x ∈ segmentSum t e, 0 ≤ g x ∧ g x ≤ 1 := by
    intro x hx
    change 0 ≤ (f x - f lo) / w ∧ (f x - f lo) / w ≤ 1
    refine ⟨div_nonneg (sub_nonneg.mpr (hmin x hx)) hw.le, ?_⟩
    rw [div_le_iff₀ hw, one_mul]
    exact sub_le_sub_right (hmax x hx) _
  refine ⟨hbounds, ⟨lo, hlo, hlo0⟩, ⟨hi, hhi, hhi1⟩, ?_⟩
  have hset : {x ∈ segmentSum t e | g x = 0} =
      {x ∈ segmentSum t e | b.coord j x = b.coord j lo} := by
    ext x
    exact and_congr_right fun _ => hzero x
  refine ⟨⟨fun _ hx => hx.1, ⟨lo, hlo, hlo0⟩, g,
    fun x hx => (hbounds x hx).1, rfl⟩, ?_, ?_⟩
  · intro heq
    have hm : hi ∈ {x ∈ segmentSum t e | g x = 0} := by
      rw [heq]
      exact hhi
    exact zero_ne_one (hm.2.symm.trans hhi1)
  · change affineDim {x ∈ segmentSum t e | g x = 0} + 1 =
      affineDim (segmentSum t e)
    rw [hset, segmentSum_dim hP.2]
    exact coordinate_facet_dim b ι hb j lo hlo hmin

private lemma finite_extreme_points {P : Set (Pt d)} (hP : IsPolytope P) :
    (P.extremePoints ℝ).Finite := by
  obtain ⟨S, rfl⟩ := hP
  apply S.finite_toSet.subset
  apply extremePoints_convexHull_subset

private lemma two_values {A : Set ℝ} (hfin : A.Finite) (hcard : A.ncard ≤ 2)
    (h0 : 0 ∈ A) (h1 : 1 ∈ A) {x : ℝ} (hx : x ∈ A) :
    x = 0 ∨ x = 1 := by
  by_contra! h
  have hsub : ({0, 1, x} : Set ℝ) ⊆ A := by
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact hx
  have hle := Set.ncard_le_ncard hsub hfin
  have hc : ({0, 1, x} : Set ℝ).ncard = 3 := by
    simp [h.1, h.2, Ne.symm h.1, Ne.symm h.2]
  omega

private lemma width_of_coordinate
    (hP : IsFullDimPolytope (segmentSum t e))
    (hedges : ∀ i, ∃ a ∈ (segmentSum t e).extremePoints ℝ,
      ∃ b ∈ (segmentSum t e).extremePoints ℝ, e i = a - b)
    (h2val : ∀ g : Pt d →ᵃ[ℝ] ℝ, IsNormalizedFacetSlack (segmentSum t e) g →
      (g '' ((segmentSum t e).extremePoints ℝ)).ncard ≤ 2)
    (b : Module.Basis (Fin d) ℝ (Pt d)) (ι : Fin d → Fin k)
    (hb : ∀ j, b j = e (ι j)) (j : Fin d) :
    ∃ lo hi : Pt d,
      (∀ x ∈ segmentSum t e, b.coord j lo ≤ b.coord j x) ∧
      (∀ x ∈ segmentSum t e, b.coord j x ≤ b.coord j hi) ∧
      b.coord j hi - b.coord j lo = 1 := by
  let f := b.coord j
  obtain ⟨hi, hhi, hmax⟩ := max_at_vertex hP f
  obtain ⟨lo, hlo, hmin'⟩ := max_at_vertex hP (-f)
  have hmin : ∀ x ∈ segmentSum t e, f lo ≤ f x := by
    intro x hx
    simpa using hmin' x hx
  have hf1 : f (e (ι j)) = 1 := by
    rw [← hb j]
    simp [f, Module.Basis.coord_apply]
  have hpos : 0 < f hi - f lo := by
    have h1 := hmin t (segmentSum_base t e)
    have h2 := hmax _ (segmentSum_generator t e (ι j))
    rw [map_add, hf1] at h2
    linarith
  let w := f hi - f lo
  let g := normalizedCoord f (f lo) w
  have hw : 0 < w := hpos
  have hg : IsNormalizedFacetSlack (segmentSum t e) g :=
    normalized_coordinate_slack hP b ι hb j lo hi hlo.1 hhi.1 hmin hmax hpos
  have hcard := h2val g hg
  have hfin := (finite_extreme_points hP.1).image g
  have hglo : g lo = 0 := by
    simp [g, normalizedCoord_apply]
  have hghi : g hi = 1 := by
    change w / w = 1
    exact div_self hw.ne'
  have hval : ∀ x ∈ (segmentSum t e).extremePoints ℝ,
      f x = f lo ∨ f x = f hi := by
    intro x hx
    have h := two_values hfin hcard ⟨lo, hlo, hglo⟩ ⟨hi, hhi, hghi⟩
      (show g x ∈ g '' ((segmentSum t e).extremePoints ℝ) from ⟨x, hx, rfl⟩)
    change (f x - f lo) / w = 0 ∨ (f x - f lo) / w = 1 at h
    rcases h with h | h
    · left
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right hw.ne')
    · right
      rw [div_eq_iff hw.ne', one_mul] at h
      change f x - f lo = f hi - f lo at h
      linarith only [h]
  obtain ⟨a, ha, c, hc, heq⟩ := hedges (ι j)
  rw [heq, map_sub] at hf1
  refine ⟨lo, hi, hmin, hmax, ?_⟩
  change f hi - f lo = 1
  rcases hval a ha with ha' | ha' <;>
    rcases hval c hc with hc' | hc' <;> linarith

private lemma other_coordinates_zero
    (hP : IsFullDimPolytope (segmentSum t e))
    (hedges : ∀ i, ∃ a ∈ (segmentSum t e).extremePoints ℝ,
      ∃ b ∈ (segmentSum t e).extremePoints ℝ, e i = a - b)
    (h2val : ∀ g : Pt d →ᵃ[ℝ] ℝ, IsNormalizedFacetSlack (segmentSum t e) g →
      (g '' ((segmentSum t e).extremePoints ℝ)).ncard ≤ 2)
    (b : Module.Basis (Fin d) ℝ (Pt d)) (ι : Fin d → Fin k)
    (hb : ∀ j, b j = e (ι j)) (j : Fin d) (m : Fin k) (hm : m ≠ ι j) :
    b.repr (e m) j = 0 := by
  obtain ⟨lo, hi, hmin, hmax, hw⟩ :=
    width_of_coordinate hP hedges h2val b ι hb j
  have hf1 : b.coord j (e (ι j)) = 1 := by
    rw [← hb j]
    simp [Module.Basis.coord_apply]
  have h1 := hmin _ (segmentSum_base t e)
  have h2 := hmin _ (segmentSum_generator t e m)
  have h3 := hmax _ (segmentSum_generator t e (ι j))
  have h4 := hmax _ (segmentSum_pair t e m (ι j) hm)
  rw [map_add] at h2
  rw [map_add, hf1] at h3
  rw [map_add, map_add, hf1] at h4
  change b.coord j (e m) = 0
  linarith

end FacetSlacks

/-- **Lemma 2.1(b):** If `P` is a full-dimensional `d`-polytope (`d ≥ 1`) whose `2`-faces are
all centrally symmetric and every facet slack takes at most `2` values on `vert(P)`, then `P`
is a parallelotope. -/
theorem lemma_2_1_b {d : ℕ} (hd : 1 ≤ d) {P : Set (Fin d → ℝ)}
    (hP : IsFullDimPolytope P)
    (h2cs : ∀ F : Set (Fin d → ℝ), IsTwoFace P F → IsCentrallySymmetric F)
    (h2val : ∀ g : (Fin d → ℝ) →ᵃ[ℝ] ℝ, IsNormalizedFacetSlack P g →
      (g '' (P.extremePoints ℝ)).ncard ≤ 2) :
    IsParallelotope P := by
  obtain ⟨k, t, e, hne, hpar, rfl, hedges⟩ := edge_representation hP h2cs
  by_contra hnp
  obtain ⟨b, ι, hι, hb⟩ := generator_basis hP.2
  obtain ⟨m, hm⟩ := extra_generator b ι hι hb hnp
  obtain ⟨i, j, hij, hi, hj⟩ := extra_coordinates b ι hb hne hpar m hm
  exact hi (other_coordinates_zero hP hedges h2val b ι hb i m (hm i))

section LatticeVolume

variable {d k : ℕ}

private def augmentedBox (t : Pt d) (b : Module.Basis (Fin d) ℝ (Pt d))
    (v : Pt d) : Set (Pt d) :=
  {x | ∃ c ∈ unitCube d, ∃ r ∈ Set.Icc (0 : ℝ) 1,
    x = t + (∑ j, c j • b j) + r • v}

private lemma augmentedBox_subset
    {t : Pt d} {e : Fin k → Pt d}
    (b : Module.Basis (Fin d) ℝ (Pt d)) (ι : Fin d → Fin k)
    (hι : Function.Injective ι) (hb : ∀ j, b j = e (ι j))
    (m : Fin k) (hm : ∀ j, m ≠ ι j) :
    augmentedBox t b (e m) ⊆ segmentSum t e := by
  rintro x ⟨c, hc, r, hr, rfl⟩
  let a : Fin k → ℝ := fun i => ∑ j : Fin d, if ι j = i then c j else 0
  have ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    by_cases hi : ∃ j, ι j = i
    · obtain ⟨j, rfl⟩ := hi
      have heq : a (ι j) = c j := by
        simp [a, hι.eq_iff]
      rw [heq]
      exact hc j
    · push_neg at hi
      simp [a, hi]
  have ham : a m = 0 := by
    have h : ∀ j, ι j ≠ m := fun j => (hm j).symm
    simp [a, h]
  have hsum : ∑ i, a i • e i = ∑ j, c j • b j := by
    simp only [a, Finset.sum_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp [ite_smul, hb]
  refine ⟨fun i => a i + if i = m then r else 0, ?_, ?_⟩
  · intro i
    by_cases hi : i = m
    · subst i
      simpa [ham] using hr
    · simpa [hi] using ha i
  · simp only [add_smul, Finset.sum_add_distrib, hsum]
    simp [ite_smul, add_assoc]

private noncomputable def basisVolume (b : Module.Basis (Fin d) ℝ (Pt d)) : ℝ :=
  |Matrix.det (Matrix.of (fun i j => b j i))|

private noncomputable def columnMatrix (w : Fin d → Pt d) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of (fun i j => w j i)

private noncomputable def columnMap (w : Fin d → Pt d) :
    Pt d →ₗ[ℝ] Pt d where
  toFun := fun c => ∑ i, c i • w i
  map_add' := by
    intro x y
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' := by
    intro r x
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
      RingHom.id_apply]

private lemma columnMap_apply (w : Fin d → Pt d) (c : Pt d) :
    columnMap w c = ∑ i, c i • w i := rfl

private lemma columnMap_det (w : Fin d → Pt d) :
    LinearMap.det (columnMap w) = (columnMatrix w).det := by
  rw [← LinearMap.det_toMatrix']
  congr 1
  ext i j
  rw [LinearMap.toMatrix'_apply]
  have hc : columnMap w (Pi.single j (1 : ℝ)) = w j := by
    rw [columnMap_apply, Finset.sum_eq_single j]
    · simp
    · intro l _ hlj
      simp [Pi.single_apply, hlj, Ne.symm hlj]
    · simp
  exact congrFun hc i

private lemma basisVolume_pos (b : Module.Basis (Fin d) ℝ (Pt d)) :
    0 < basisVolume b := by
  have heq : columnMap (fun i => b i) = b.equivFun.symm.toLinearMap := by
    apply LinearMap.ext
    intro x
    change (∑ j, x j • b j) = b.equivFun.symm x
    rw [Module.Basis.equivFun_symm_apply]
  change 0 < |(columnMatrix (fun i => b i)).det|
  rw [← columnMap_det, heq]
  exact abs_pos.mpr (LinearEquiv.isUnit_det' b.equivFun.symm).ne_zero

private lemma columnMatrix_update_det
    (b : Module.Basis (Fin d) ℝ (Pt d)) (i : Fin d) (v : Pt d) :
    (columnMatrix (Function.update (fun j => b j) i v)).det =
      b.repr v i * (columnMatrix (fun j => b j)).det := by
  let M := columnMatrix (fun j => b j)
  have hmat : columnMatrix (Function.update (fun j => b j) i v) =
      M.updateCol i v := by
    ext l j
    by_cases hji : j = i
    · subst j
      simp [columnMatrix]
    · simp [M, columnMatrix, Function.update_apply, hji]
  have hv : (fun l => ∑ j, b.repr v j • M l j) = v := by
    funext l
    have h := congrFun (b.sum_repr v) l
    simpa [M, columnMatrix, Finset.sum_apply] using h
  have hdet := Matrix.det_updateCol_sum M i (fun j => b.repr v j)
  rw [hv, smul_eq_mul] at hdet
  rw [hmat]
  exact hdet

private lemma span_iff_integer_coordinates
    (b : Module.Basis (Fin d) ℝ (Pt d)) (x : Pt d) :
    x ∈ Submodule.span ℤ (Set.range b) ↔ b.equivFun x ∈ integerLattice d := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      intro j
      by_cases hij : i = j
      · subst j
        exact ⟨1, by simp⟩
      · exact ⟨0, by simp [hij, Ne.symm hij]⟩
    | zero =>
      rw [map_zero]
      exact (integerLattice d).zero_mem
    | add y z _ _ hy hz =>
      rw [map_add]
      exact (integerLattice d).add_mem hy hz
    | smul n y _ hy =>
      rw [map_zsmul]
      exact (integerLattice d).zsmul_mem hy n
  · intro hx
    rw [← b.sum_repr x]
    apply Submodule.sum_mem
    intro i _
    obtain ⟨n, hn⟩ := hx i
    change b.repr x i = (n : ℝ) at hn
    rw [hn, Int.cast_smul_eq_zsmul]
    exact Submodule.smul_mem _ n (Submodule.subset_span (Set.mem_range_self i))

private lemma lattice_span_iff_image
    (Λ : AddSubgroup (Pt d)) (b : Module.Basis (Fin d) ℝ (Pt d)) :
    (Λ : Set (Pt d)) = (Submodule.span ℤ (Set.range b) : Set (Pt d)) ↔
      b.equivFun '' (Λ : Set (Pt d)) = (integerLattice d : Set (Pt d)) := by
  constructor
  · intro h
    rw [h]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (span_iff_integer_coordinates b x).mp hx
    · intro hy
      refine ⟨b.equivFun.symm y, ?_, b.equivFun.apply_symm_apply y⟩
      apply (span_iff_integer_coordinates b _).mpr
      rwa [LinearEquiv.apply_symm_apply]
  · intro h
    ext x
    change x ∈ Λ ↔ x ∈ Submodule.span ℤ (Set.range b)
    rw [span_iff_integer_coordinates]
    change x ∈ (Λ : Set (Pt d)) ↔ b.equivFun x ∈ (integerLattice d : Set (Pt d))
    rw [← h]
    constructor
    · intro hx
      exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, heq⟩
      have hyx : y = x := b.equivFun.injective heq
      subst y
      exact hy

private lemma lattice_generating_basis
    {Λ : AddSubgroup (Pt d)} (hΛ : IsFullLattice Λ) :
    ∃ a : Module.Basis (Fin d) ℝ (Pt d),
      (Λ : Set (Pt d)) = (Submodule.span ℤ (Set.range a) : Set (Pt d)) := by
  obtain ⟨w, hw, hspan⟩ := hΛ
  have htop : Submodule.span ℝ (Set.range w) = ⊤ :=
    hw.span_eq_top_of_card_eq_finrank' (by simp)
  let a : Module.Basis (Fin d) ℝ (Pt d) := Module.Basis.mk hw (by rw [htop])
  refine ⟨a, ?_⟩
  simpa [a] using hspan

private lemma lattice_det_multiple
    {Λ : AddSubgroup (Pt d)}
    (a : Module.Basis (Fin d) ℝ (Pt d))
    (ha : (Λ : Set (Pt d)) = (Submodule.span ℤ (Set.range a) : Set (Pt d)))
    (w : Fin d → Pt d) (hw : ∀ i, w i ∈ Λ) :
    ∃ n : ℤ, (columnMatrix w).det =
      (columnMatrix (fun j => a j)).det * (n : ℝ) := by
  have hint : ∀ i j : Fin d, ∃ n : ℤ, a.repr (w j) i = (n : ℝ) := by
    intro i j
    have hm : w j ∈ Submodule.span ℤ (Set.range a) := by
      change w j ∈ (Submodule.span ℤ (Set.range a) : Set (Pt d))
      rw [← ha]
      exact hw j
    exact (span_iff_integer_coordinates a _).mp hm i
  choose z hz using hint
  let Z : Matrix (Fin d) (Fin d) ℤ := Matrix.of z
  have heq : columnMatrix w =
      columnMatrix (fun j => a j) * Z.map (Int.castRingHom ℝ) := by
    ext i j
    rw [Matrix.mul_apply]
    change w j i = ∑ l, a l i * (z l j : ℝ)
    have hs := congrFun (a.sum_repr (w j)) i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hs
    refine hs.symm.trans (Finset.sum_congr rfl ?_)
    intro l _
    rw [hz, mul_comm]
  refine ⟨Z.det, ?_⟩
  rw [heq, Matrix.det_mul]
  exact congrArg ((columnMatrix (fun j => a j)).det * ·)
    ((Int.castRingHom ℝ).map_det Z).symm

private lemma lattice_det_ratio
    {Λ : AddSubgroup (Pt d)}
    (a : Module.Basis (Fin d) ℝ (Pt d))
    (ha : (Λ : Set (Pt d)) = (Submodule.span ℤ (Set.range a) : Set (Pt d)))
    (w : Fin d → Pt d) (hw : ∀ i, w i ∈ Λ) :
    ∃ n : ℤ, |(columnMatrix w).det| / basisVolume a = |(n : ℝ)| := by
  obtain ⟨n, hn⟩ := lattice_det_multiple a ha w hw
  refine ⟨n, ?_⟩
  rw [hn, abs_mul]
  change basisVolume a * |(n : ℝ)| / basisVolume a = _
  rw [mul_comm, mul_div_cancel_right₀ _ (basisVolume_pos a).ne']

private lemma one_le_abs_integer {n : ℤ} (hn : (n : ℝ) ≠ 0) :
    1 ≤ |(n : ℝ)| := by
  have hn' : n ≠ 0 := by exact_mod_cast hn
  rcases (show 1 ≤ n ∨ n ≤ -1 by omega) with h | h
  · exact (show (1 : ℝ) ≤ n by exact_mod_cast h).trans (le_abs_self _)
  · have h' : 1 ≤ -n := by omega
    exact (show (1 : ℝ) ≤ -(n : ℝ) by exact_mod_cast h').trans (neg_le_abs _)

private lemma lattice_basis_ratio_ge_one
    {Λ : AddSubgroup (Pt d)}
    (a : Module.Basis (Fin d) ℝ (Pt d))
    (ha : (Λ : Set (Pt d)) = (Submodule.span ℤ (Set.range a) : Set (Pt d)))
    (b : Module.Basis (Fin d) ℝ (Pt d)) (hb : ∀ i, b i ∈ Λ) :
    1 ≤ basisVolume b / basisVolume a := by
  obtain ⟨n, hn⟩ := lattice_det_ratio a ha (fun j => b j) hb
  change basisVolume b / basisVolume a = |(n : ℝ)| at hn
  have hp := div_pos (basisVolume_pos b) (basisVolume_pos a)
  rw [hn] at hp ⊢
  exact one_le_abs_integer (abs_pos.mp hp)

private lemma covolume_of_generating_basis
    {Λ : AddSubgroup (Pt d)}
    (a : Module.Basis (Fin d) ℝ (Pt d))
    (ha : (Λ : Set (Pt d)) = (Submodule.span ℤ (Set.range a) : Set (Pt d))) :
    latticeCovolume Λ = basisVolume a := by
  unfold latticeCovolume
  apply IsLeast.csInf_eq
  refine ⟨⟨a, ha, rfl⟩, ?_⟩
  rintro r ⟨b, hb, rfl⟩
  have hm : ∀ i, b i ∈ Λ := by
    intro i
    change b i ∈ (Λ : Set (Pt d))
    rw [hb]
    exact Submodule.subset_span (Set.mem_range_self i)
  have h := lattice_basis_ratio_ge_one a ha b hm
  rw [le_div_iff₀ (basisVolume_pos a), one_mul] at h
  exact h

private lemma lattice_replaced_ratio
    {Λ : AddSubgroup (Pt d)}
    (a : Module.Basis (Fin d) ℝ (Pt d))
    (ha : (Λ : Set (Pt d)) = (Submodule.span ℤ (Set.range a) : Set (Pt d)))
    (b : Module.Basis (Fin d) ℝ (Pt d)) (hb : ∀ i, b i ∈ Λ)
    (v : Pt d) (hv : v ∈ Λ) (i : Fin d) :
    ∃ n : ℤ, (basisVolume b / basisVolume a) * |b.repr v i| = |(n : ℝ)| := by
  have hw : ∀ j, Function.update (fun l => b l) i v j ∈ Λ := by
    intro j
    by_cases hji : j = i
    · simpa [hji] using hv
    · simpa [Function.update_apply, hji] using hb j
  obtain ⟨n, hn⟩ := lattice_det_ratio a ha _ hw
  rw [columnMatrix_update_det, abs_mul] at hn
  refine ⟨n, ?_⟩
  change |b.repr v i| * basisVolume b / basisVolume a = |(n : ℝ)| at hn
  rw [← hn]
  ring

private lemma lattice_basis_index
    {Λ : AddSubgroup (Pt d)} (hΛ : IsFullLattice Λ)
    (b : Module.Basis (Fin d) ℝ (Pt d)) (hb : ∀ i, b i ∈ Λ) :
    0 < latticeCovolume Λ ∧
    1 ≤ basisVolume b / latticeCovolume Λ ∧
    (basisVolume b / latticeCovolume Λ = 1 →
      b.equivFun '' (Λ : Set (Pt d)) = (integerLattice d : Set (Pt d))) ∧
    ∀ v ∈ Λ, ∀ i : Fin d, b.repr v i ≠ 0 →
      1 ≤ (basisVolume b / latticeCovolume Λ) * |b.repr v i| := by
  obtain ⟨a, ha⟩ := lattice_generating_basis hΛ
  rw [covolume_of_generating_basis a ha]
  have hD := lattice_basis_ratio_ge_one a ha b hb
  refine ⟨basisVolume_pos a, hD, ?_, ?_⟩
  · intro hD1
    apply (lattice_span_iff_image Λ b).mp
    apply Set.Subset.antisymm
    · intro x hx
      apply (span_iff_integer_coordinates b x).mpr
      intro i
      obtain ⟨n, hn⟩ := lattice_replaced_ratio a ha b hb x hx i
      rw [hD1, one_mul] at hn
      change ∃ m : ℤ, b.repr x i = (m : ℝ)
      rcases abs_eq_abs.mp hn with h | h
      · exact ⟨n, h⟩
      · exact ⟨-n, by simpa using h⟩
    · intro x hx
      change x ∈ Submodule.span ℤ (Set.range b) at hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        exact hb i
      | zero => exact Λ.zero_mem
      | add y z _ _ hy hz => exact Λ.add_mem hy hz
      | smul n y _ hy => exact Λ.zsmul_mem hy n
  · intro v hv i hi
    obtain ⟨n, hn⟩ := lattice_replaced_ratio a ha b hb v hv i
    have hp := mul_pos (div_pos (basisVolume_pos b) (basisVolume_pos a))
      (abs_pos.mpr hi)
    rw [hn] at hp ⊢
    exact one_le_abs_integer (abs_pos.mp hp)

private lemma augmentedBox_coordinates
    (t : Pt d) (b : Module.Basis (Fin d) ℝ (Pt d)) (v x : Pt d) :
    x ∈ augmentedBox t b v ↔
      ∃ r ∈ Set.Icc (0 : ℝ) 1,
        b.equivFun (x - t) - r • b.equivFun v ∈ unitCube d := by
  constructor
  · rintro ⟨c, hc, r, hr, rfl⟩
    refine ⟨r, hr, ?_⟩
    have heq : t + (∑ j, c j • b j) + r • v - t =
        b.equivFun.symm c + r • v := by
      rw [Module.Basis.equivFun_symm_apply]
      abel
    rw [heq, map_add, map_smul, LinearEquiv.apply_symm_apply, add_sub_cancel_right]
    exact hc
  · rintro ⟨r, hr, hc⟩
    refine ⟨_, hc, r, hr, ?_⟩
    rw [← Module.Basis.equivFun_symm_apply, map_sub, map_smul,
      LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    abel

private lemma baseBox_coordinates
    (t : Pt d) (b : Module.Basis (Fin d) ℝ (Pt d)) (x : Pt d) :
    x ∈ segmentSum t (fun i => b i) ↔ b.equivFun (x - t) ∈ unitCube d := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    rw [add_sub_cancel_left, ← Module.Basis.equivFun_symm_apply,
      LinearEquiv.apply_symm_apply]
    exact hc
  · intro hx
    refine ⟨_, hx, ?_⟩
    rw [← Module.Basis.equivFun_symm_apply, LinearEquiv.symm_apply_apply]
    abel

private def openCube (d : ℕ) : Set (Pt d) :=
  {x | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1}

private lemma openCube_open (d : ℕ) : IsOpen (openCube d) := by
  have heq : openCube d = ⋂ i : Fin d,
      (fun x : Pt d => x i) ⁻¹' Set.Ioo (0 : ℝ) 1 := by
    ext x
    simp [openCube]
  rw [heq]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)

private lemma cube_volume (d : ℕ) : volume (unitCube d) = 1 := by
  have heq : unitCube d = Set.univ.pi (fun _ : Fin d => Set.Icc (0 : ℝ) 1) := by
    ext x
    constructor
    · intro hx i _
      exact hx i
    · intro hx i
      exact hx i (Set.mem_univ i)
  rw [heq]
  change Measure.pi (fun _ : Fin d => (volume : Measure ℝ))
    (Set.univ.pi (fun _ : Fin d => Set.Icc (0 : ℝ) 1)) = 1
  rw [Measure.pi_pi]
  simp [Real.volume_Icc]

private lemma openCube_volume (d : ℕ) : volume (openCube d) = 1 := by
  have heq : openCube d = Set.univ.pi (fun _ : Fin d => Set.Ioo (0 : ℝ) 1) := by
    ext x
    simp [openCube]
  rw [heq]
  change Measure.pi (fun _ : Fin d => (volume : Measure ℝ))
    (Set.univ.pi (fun _ : Fin d => Set.Ioo (0 : ℝ) 1)) = 1
  rw [Measure.pi_pi]
  simp [Real.volume_Ioo]

private noncomputable def translatedColumns (t : Pt d) (w : Fin d → Pt d)
    (U : Set (Pt d)) : Set (Pt d) :=
  (fun c => t + columnMap w c) '' U

private lemma translatedColumns_preimage (t : Pt d) (w : Fin d → Pt d)
    (U : Set (Pt d)) :
    translatedColumns t w U =
      (fun x => -t + x) ⁻¹' (columnMap w '' U) := by
  ext x
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c, hc, ?_⟩
    change columnMap w c = -t + (t + columnMap w c)
    rw [← add_assoc, neg_add_cancel, zero_add]
  · rintro ⟨c, hc, he⟩
    refine ⟨c, hc, ?_⟩
    change columnMap w c = -t + x at he
    change t + columnMap w c = x
    rw [he, ← add_assoc, add_neg_cancel, zero_add]

private lemma translatedColumns_volume
    (t : Pt d) (w : Fin d → Pt d) (U : Set (Pt d)) (hU : volume U = 1) :
    volume (translatedColumns t w U) = ENNReal.ofReal |(columnMatrix w).det| := by
  rw [translatedColumns_preimage, measure_preimage_add,
    Measure.addHaar_image_linearMap, columnMap_det, hU, mul_one]

private lemma translatedColumns_open
    (t : Pt d) (w : Fin d → Pt d) (hw : (columnMatrix w).det ≠ 0) :
    IsOpen (translatedColumns t w (openCube d)) := by
  have hdet : LinearMap.det (columnMap w) ≠ 0 := by rwa [columnMap_det]
  let L := (columnMap w).equivOfDetNeZero hdet
  have hopen : IsOpen (columnMap w '' openCube d) :=
    L.toContinuousLinearEquiv.isOpenMap _ (openCube_open d)
  rw [translatedColumns_preimage]
  exact hopen.preimage (continuous_const.add continuous_id)

private noncomputable def exitSide (u : ℝ) : ℝ :=
  if 0 < u then 1 else 0

private noncomputable def sweepPatch (t : Pt d) (b : Module.Basis (Fin d) ℝ (Pt d))
    (v : Pt d) (i : Fin d) (U : Set (Pt d)) : Set (Pt d) :=
  translatedColumns (t + exitSide (b.repr v i) • b i)
    (Function.update (fun j => b j) i v) U

private lemma sweepPatch_volume
    (t : Pt d) (b : Module.Basis (Fin d) ℝ (Pt d)) (v : Pt d)
    (i : Fin d) (U : Set (Pt d)) (hU : volume U = 1) :
    volume (sweepPatch t b v i U) =
      ENNReal.ofReal (basisVolume b * |b.repr v i|) := by
  unfold sweepPatch
  rw [translatedColumns_volume _ _ _ hU, columnMatrix_update_det, abs_mul, mul_comm]
  rfl

private lemma sweepPatch_open
    (t : Pt d) (b : Module.Basis (Fin d) ℝ (Pt d)) (v : Pt d)
    (i : Fin d) (hi : b.repr v i ≠ 0) :
    IsOpen (sweepPatch t b v i (openCube d)) := by
  apply translatedColumns_open
  rw [columnMatrix_update_det]
  exact mul_ne_zero hi (abs_pos.mp (basisVolume_pos b))

private lemma update_columnMap_apply
    (b : Module.Basis (Fin d) ℝ (Pt d)) (v : Pt d)
    (i : Fin d) (c : Pt d) :
    columnMap (Function.update (fun j => b j) i v) c =
      b.equivFun.symm c + c i • (v - b i) := by
  rw [columnMap_apply, Module.Basis.equivFun_symm_apply]
  have hsum : ∑ j, (c j • Function.update (fun l => b l) i v j - c j • b j) =
      c i • (v - b i) := by
    rw [Finset.sum_eq_single i]
    · simp [smul_sub]
    · intro j _ hji
      simp [Function.update_apply, hji]
    · exact fun h => (h (Finset.mem_univ i)).elim
  rw [Finset.sum_sub_distrib] at hsum
  rw [← hsum]
  abel

private lemma sweepPatch_coordinates
    (t : Pt d) (b : Module.Basis (Fin d) ℝ (Pt d)) (v x : Pt d)
    (i : Fin d) (U : Set (Pt d)) :
    x ∈ sweepPatch t b v i U ↔
      ∃ c ∈ U, ∀ l : Fin d, b.equivFun (x - t) l =
        (if l = i then exitSide (b.repr v i) else c l) + c i * b.repr v l := by
  let L := fun c : Pt d => t + exitSide (b.repr v i) • b i +
    columnMap (Function.update (fun j => b j) i v) c
  have hL : ∀ c : Pt d, ∀ l : Fin d, b.equivFun (L c - t) l =
      (if l = i then exitSide (b.repr v i) else c l) + c i * b.repr v l := by
    intro c l
    have heq : L c - t = exitSide (b.repr v i) • b i +
        b.equivFun.symm c + c i • (v - b i) := by
      unfold L
      rw [update_columnMap_apply]
      abel
    rw [heq, map_add, map_add, map_smul, map_smul, map_sub,
      LinearEquiv.apply_symm_apply]
    by_cases hli : l = i
    · subst l
      simp [Module.Basis.equivFun_apply]
      <;> ring
    · simp [Module.Basis.equivFun_apply, hli, Ne.symm hli]
  change x ∈ L '' U ↔ _
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c, hc, hL c⟩
  · rintro ⟨c, hc, heq⟩
    refine ⟨c, hc, ?_⟩
    have hdiff : L c - t = x - t := by
      apply b.equivFun.injective
      funext l
      exact (hL c l).trans (heq l).symm
    simpa only [sub_add_cancel] using
      congrArg (fun z : Pt d => z + t) hdiff

private lemma sweepPatch_subset
    (t : Pt d) (b : Module.Basis (Fin d) ℝ (Pt d)) (v : Pt d)
    (i : Fin d) :
    sweepPatch t b v i (unitCube d) ⊆ augmentedBox t b v := by
  intro x hx
  obtain ⟨c, hc, heq⟩ := (sweepPatch_coordinates t b v x i _).mp hx
  apply (augmentedBox_coordinates t b v x).mpr
  refine ⟨c i, hc i, ?_⟩
  intro l
  change b.equivFun (x - t) l - c i * b.repr v l ∈ Set.Icc (0 : ℝ) 1
  rw [heq, add_sub_cancel_right]
  by_cases hli : l = i
  · simp [hli, exitSide]
    <;> split <;> norm_num
  · simpa [hli] using hc l

private lemma sweepPatch_core_subset
    (t : Pt d) (b : Module.Basis (Fin d) ℝ (Pt d)) (v : Pt d)
    (i : Fin d) :
    sweepPatch t b v i (openCube d) ⊆ sweepPatch t b v i (unitCube d) := by
  rintro x ⟨c, hc, rfl⟩
  exact ⟨c, fun l => ⟨(hc l).1.le, (hc l).2.le⟩, rfl⟩

private noncomputable def entryTime (y u : ℝ) : ℝ :=
  if u = 0 then 0 else (y - exitSide u) / u

private lemma entryTime_le {y u r : ℝ} (hr : 0 ≤ r)
    (hy : y - r * u ∈ Set.Icc (0 : ℝ) 1) :
    entryTime y u ≤ r := by
  rcases lt_trichotomy u 0 with hu | hu | hu
  · simp only [entryTime, if_neg hu.ne, exitSide, if_neg (not_lt.mpr hu.le),
      sub_zero]
    rw [div_le_iff_of_neg hu]
    linarith [hy.1]
  · simp [entryTime, hu, hr]
  · simp only [entryTime, if_neg hu.ne', exitSide, if_pos hu]
    rw [div_le_iff₀ hu]
    linarith [hy.2]

private lemma entryTime_mem {y u r s : ℝ}
    (hy : y - r * u ∈ Set.Icc (0 : ℝ) 1)
    (hsr : s ≤ r) (hs : entryTime y u ≤ s) :
    y - s * u ∈ Set.Icc (0 : ℝ) 1 := by
  rcases lt_trichotomy u 0 with hu | hu | hu
  · simp only [entryTime, if_neg hu.ne, exitSide, if_neg (not_lt.mpr hu.le),
      sub_zero] at hs
    rw [div_le_iff_of_neg hu] at hs
    exact ⟨by linarith, by linarith [hy.2, mul_le_mul_of_nonpos_right hsr hu.le]⟩
  · simpa [hu] using hy
  · simp only [entryTime, if_neg hu.ne', exitSide, if_pos hu] at hs
    rw [div_le_iff₀ hu] at hs
    exact ⟨by linarith [hy.1, mul_le_mul_of_nonneg_right hsr hu.le], by linarith⟩

private lemma augmentedBox_cover
    (t : Pt d) (b : Module.Basis (Fin d) ℝ (Pt d)) (v : Pt d)
    {x : Pt d} (hx : x ∈ augmentedBox t b v) :
    x ∈ segmentSum t (fun j => b j) ∨
      ∃ i : Fin d, x ∈ sweepPatch t b v i (unitCube d) := by
  obtain ⟨r, hr, hy⟩ := (augmentedBox_coordinates t b v x).mp hx
  let y := b.equivFun (x - t)
  let w : Pt d := fun i => b.repr v i
  let T : Fin d → ℝ := fun i => entryTime (y i) (w i)
  have hbase : ∀ l, y l - r * w l ∈ Set.Icc (0 : ℝ) 1 := fun l => hy l
  have hle : ∀ l, T l ≤ r := fun l => entryTime_le hr.1 (hbase l)
  by_cases hpos : ∃ l, 0 < T l
  · right
    obtain ⟨l, hl⟩ := hpos
    obtain ⟨i, _, hmax⟩ := Finset.univ.exists_max_image T
      ⟨l, Finset.mem_univ l⟩
    have hi : 0 < T i := hl.trans_le (hmax l (Finset.mem_univ l))
    have hwi : w i ≠ 0 := by
      intro hz
      simp [T, entryTime, hz] at hi
    have heq : y i = exitSide (w i) + T i * w i := by
      simp only [T, entryTime, if_neg hwi, div_mul_cancel₀ _ hwi]
      ring
    let c : Pt d := Function.update (fun j => y j - T i * w j) i (T i)
    have hci : c i = T i := by simp [c]
    have hc : c ∈ unitCube d := by
      intro j
      by_cases hji : j = i
      · subst j
        rw [hci]
        exact ⟨hi.le, (hle i).trans hr.2⟩
      · have hm := entryTime_mem (hbase j) (hle i) (hmax j (Finset.mem_univ j))
        simpa [c, Function.update_apply, hji] using hm
    refine ⟨i, (sweepPatch_coordinates t b v x i _).mpr ⟨c, hc, ?_⟩⟩
    intro j
    change y j = (if j = i then exitSide (w i) else c j) + c i * w j
    rw [hci]
    by_cases hji : j = i
    · simpa [hji] using heq
    · simp [c, Function.update_apply, hji]
  · left
    push_neg at hpos
    apply (baseBox_coordinates t b x).mpr
    intro l
    have hm := entryTime_mem (hbase l) hr.1 (hpos l)
    simpa [y] using hm

private lemma patch_time_lt {u r s a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (heq : exitSide u + r * u = a + s * u) :
    r < s := by
  by_contra! h
  by_cases hu : 0 < u
  · rw [exitSide, if_pos hu] at heq
    linarith [ha.2, mul_le_mul_of_nonneg_right h hu.le]
  · rw [exitSide, if_neg hu] at heq
    linarith [ha.1, mul_le_mul_of_nonpos_right h (le_of_not_gt hu)]

private lemma sweepPatch_disjoint
    (t : Pt d) (b : Module.Basis (Fin d) ℝ (Pt d)) (v : Pt d)
    (i j : Fin d) (hij : i ≠ j) :
    Disjoint (sweepPatch t b v i (openCube d))
      (sweepPatch t b v j (openCube d)) := by
  rw [Set.disjoint_left]
  intro x hx hy
  obtain ⟨c, hc, hec⟩ := (sweepPatch_coordinates t b v x i _).mp hx
  obtain ⟨a, ha, hea⟩ := (sweepPatch_coordinates t b v x j _).mp hy
  have h₁ := (hec i).symm.trans (hea i)
  have h₂ := (hea j).symm.trans (hec j)
  simp only [if_pos rfl, if_neg hij, if_neg hij.symm] at h₁ h₂
  exact (patch_time_lt (ha i) h₁).not_ge (patch_time_lt (hc j) h₂).le

private lemma sweepPatch_disjoint_base
    (t : Pt d) (b : Module.Basis (Fin d) ℝ (Pt d)) (v : Pt d)
    (i : Fin d) (hi : b.repr v i ≠ 0) :
    Disjoint (segmentSum t (fun j => b j)) (sweepPatch t b v i (openCube d)) := by
  rw [Set.disjoint_left]
  intro x hx hy
  obtain ⟨c, hc, heq⟩ := (sweepPatch_coordinates t b v x i _).mp hy
  have hm := (baseBox_coordinates t b x).mp hx i
  rw [heq, if_pos rfl] at hm
  rcases lt_or_gt_of_ne hi with hneg | hpos
  · rw [exitSide, if_neg (not_lt.mpr hneg.le)] at hm
    linarith [hm.1, mul_neg_of_pos_of_neg (hc i).1 hneg]
  · rw [exitSide, if_pos hpos] at hm
    linarith [hm.2, mul_pos (hc i).1 hpos]

private def sweepUnion (t : Pt d) (b : Module.Basis (Fin d) ℝ (Pt d))
    (v : Pt d) (s : Finset (Fin d)) (U : Set (Pt d)) : Set (Pt d) :=
  {x | x ∈ segmentSum t (fun j => b j) ∨ ∃ i ∈ s, x ∈ sweepPatch t b v i U}

private lemma sweepUnion_insert
    (t : Pt d) (b : Module.Basis (Fin d) ℝ (Pt d)) (v : Pt d)
    (s : Finset (Fin d)) (i : Fin d) (U : Set (Pt d)) :
    sweepUnion t b v (insert i s) U = sweepUnion t b v s U ∪ sweepPatch t b v i U := by
  ext x
  simp only [sweepUnion, Set.mem_setOf_eq, Set.mem_union, Finset.mem_insert]
  constructor
  · rintro (hx | ⟨j, hj, hx⟩)
    · exact Or.inl (Or.inl hx)
    · rcases hj with rfl | hj
      · exact Or.inr hx
      · exact Or.inl (Or.inr ⟨j, hj, hx⟩)
  · rintro ((hx | ⟨j, hj, hx⟩) | hx)
    · exact Or.inl hx
    · exact Or.inr ⟨j, Or.inr hj, hx⟩
    · exact Or.inr ⟨i, Or.inl rfl, hx⟩

private lemma sweepUnion_volume_bounds
    (t : Pt d) (b : Module.Basis (Fin d) ℝ (Pt d)) (v : Pt d)
    (s : Finset (Fin d)) :
    volume (sweepUnion t b v s (unitCube d)) ≤
      ENNReal.ofReal (basisVolume b) +
        ∑ i ∈ s, ENNReal.ofReal (basisVolume b * |b.repr v i|) ∧
    ENNReal.ofReal (basisVolume b) +
        ∑ i ∈ s, ENNReal.ofReal (basisVolume b * |b.repr v i|) ≤
      volume (sweepUnion t b v s (openCube d)) := by
  induction s using Finset.induction_on with
  | empty =>
    have hbase : segmentSum t (fun j => b j) =
        translatedColumns t (fun j => b j) (unitCube d) := by
      ext x
      constructor
      · rintro ⟨c, hc, heq⟩
        exact ⟨c, hc, heq.symm⟩
      · rintro ⟨c, hc, rfl⟩
        exact ⟨c, hc, rfl⟩
    have hvol : volume (segmentSum t (fun j => b j)) =
        ENNReal.ofReal (basisVolume b) := by
      rw [hbase, translatedColumns_volume _ _ _ (cube_volume d)]
      rfl
    have hempty : ∀ U, sweepUnion t b v ∅ U = segmentSum t (fun j => b j) := by
      intro U
      ext x
      simp [sweepUnion]
    rw [hempty, hempty, hvol, Finset.sum_empty, add_zero]
    exact ⟨le_rfl, le_rfl⟩
  | @insert i s hi ih =>
    rw [sweepUnion_insert, sweepUnion_insert, Finset.sum_insert hi]
    rw [show ENNReal.ofReal (basisVolume b) +
        (ENNReal.ofReal (basisVolume b * |b.repr v i|) +
          ∑ j ∈ s, ENNReal.ofReal (basisVolume b * |b.repr v j|)) =
        (ENNReal.ofReal (basisVolume b) +
          ∑ j ∈ s, ENNReal.ofReal (basisVolume b * |b.repr v j|)) +
            ENNReal.ofReal (basisVolume b * |b.repr v i|) by ac_rfl]
    constructor
    · apply (measure_union_le _ _).trans
      rw [sweepPatch_volume _ _ _ _ _ (cube_volume d)]
      exact add_le_add_left ih.1 _
    · by_cases hz : b.repr v i = 0
      · rw [hz, abs_zero, mul_zero, ENNReal.ofReal_zero, add_zero]
        exact ih.2.trans (measure_mono Set.subset_union_left)
      · have hdis : Disjoint (sweepUnion t b v s (openCube d))
            (sweepPatch t b v i (openCube d)) := by
          rw [Set.disjoint_left]
          rintro x (hx | ⟨j, hj, hx⟩) hy
          · exact Set.disjoint_left.mp (sweepPatch_disjoint_base t b v i hz) hx hy
          · have hji : j ≠ i := fun h => hi (h ▸ hj)
            exact Set.disjoint_left.mp (sweepPatch_disjoint t b v j i hji) hx hy
        rw [measure_union hdis (sweepPatch_open t b v i hz).measurableSet,
          sweepPatch_volume _ _ _ _ _ (openCube_volume d)]
        exact add_le_add_left ih.2 _

private lemma augmentedBox_volume
    (t : Pt d) (b : Module.Basis (Fin d) ℝ (Pt d)) (v : Pt d) :
    volume.real (augmentedBox t b v) =
      basisVolume b * (1 + ∑ i, |b.repr v i|) := by
  have hupper : augmentedBox t b v ⊆ sweepUnion t b v Finset.univ (unitCube d) := by
    intro x hx
    rcases augmentedBox_cover t b v hx with h | ⟨i, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨i, Finset.mem_univ _, h⟩
  have hlower : sweepUnion t b v Finset.univ (openCube d) ⊆ augmentedBox t b v := by
    rintro x (hx | ⟨i, _, hx⟩)
    · obtain ⟨c, hc, rfl⟩ := hx
      exact ⟨c, hc, 0, by simp, by simp⟩
    · exact sweepPatch_subset t b v i (sweepPatch_core_subset t b v i hx)
  obtain ⟨hu, hl⟩ := sweepUnion_volume_bounds t b v Finset.univ
  have heq : volume (augmentedBox t b v) =
      ENNReal.ofReal (basisVolume b) +
        ∑ i, ENNReal.ofReal (basisVolume b * |b.repr v i|) :=
    le_antisymm ((measure_mono hupper).trans hu) (hl.trans (measure_mono hlower))
  have hp := (basisVolume_pos b).le
  change (volume (augmentedBox t b v)).toReal = _
  rw [heq, ENNReal.toReal_add ENNReal.ofReal_ne_top
    (ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.ofReal_ne_top)),
    ENNReal.toReal_ofReal hp,
    ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
  simp_rw [ENNReal.toReal_ofReal (mul_nonneg hp (abs_nonneg _))]
  rw [← Finset.mul_sum]
  ring

private lemma normalized_augmentedBox_volume
    (Λ : AddSubgroup (Pt d)) (t : Pt d)
    (b : Module.Basis (Fin d) ℝ (Pt d)) (v : Pt d) :
    normalizedLatticeVolume Λ (augmentedBox t b v) =
      basisVolume b / latticeCovolume Λ +
        ∑ i, (basisVolume b / latticeCovolume Λ) * |b.repr v i| := by
  unfold normalizedLatticeVolume
  rw [augmentedBox_volume, ← Finset.mul_sum]
  ring

private lemma augmentedBox_compact (t : Pt d)
    (b : Module.Basis (Fin d) ℝ (Pt d)) (v : Pt d) :
    IsCompact (augmentedBox t b v) := by
  let L : Pt d × ℝ → Pt d :=
    fun z => t + (∑ i, z.1 i • b i) + z.2 • v
  have hL : Continuous L := by
    unfold L
    fun_prop
  have hset : augmentedBox t b v =
      L '' (Set.Icc (0 : Pt d) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    ext x
    constructor
    · rintro ⟨c, hc, r, hr, rfl⟩
      exact ⟨(c, r), ⟨⟨fun i => (hc i).1, fun i => (hc i).2⟩, hr⟩, rfl⟩
    · rintro ⟨⟨c, r⟩, ⟨hc, hr⟩, rfl⟩
      exact ⟨c, fun i => ⟨hc.1 i, hc.2 i⟩, r, hr, rfl⟩
  rw [hset]
  exact (isCompact_Icc.prod isCompact_Icc).image hL

private lemma augmentedBox_interior (t : Pt d)
    (b : Module.Basis (Fin d) ℝ (Pt d)) (v : Pt d) :
    (interior (augmentedBox t b v)).Nonempty := by
  let U := {x : Pt d | ∀ i, b.coord i (x - t) ∈ Set.Ioo (0 : ℝ) 1}
  have hopen : IsOpen U := by
    have heq : U = ⋂ i, (fun x : Pt d => b.coord i (x - t)) ⁻¹'
        Set.Ioo (0 : ℝ) 1 := by
      ext x
      simp [U]
    rw [heq]
    apply isOpen_iInter_of_finite
    intro i
    exact isOpen_Ioo.preimage
      ((b.coord i).continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const))
  have hsub : U ⊆ augmentedBox t b v := by
    intro x hx
    refine ⟨fun i => b.repr (x - t) i, fun i => ⟨(hx i).1.le, (hx i).2.le⟩,
      0, by simp, ?_⟩
    rw [b.sum_repr, zero_smul, add_zero]
    abel
  let c : Pt d := fun _ => 1 / 2
  have hm : t + b.equivFun.symm c ∈ U := by
    intro i
    rw [add_sub_cancel_left]
    change b.equivFun (b.equivFun.symm c) i ∈ Set.Ioo (0 : ℝ) 1
    rw [LinearEquiv.apply_symm_apply]
    norm_num [c]
  exact ⟨_, interior_maximal hsub hopen hm⟩

private lemma strict_volume_of_proper_augmentedBox
    {t : Pt d} {e : Fin k → Pt d}
    (b : Module.Basis (Fin d) ℝ (Pt d)) (v : Pt d)
    (hsub : augmentedBox t b v ⊆ segmentSum t e)
    (hne : augmentedBox t b v ≠ segmentSum t e) :
    volume.real (augmentedBox t b v) < volume.real (segmentSum t e) := by
  let A := augmentedBox t b v
  let B := segmentSum t e
  have hcA : IsCompact A := augmentedBox_compact t b v
  have hcB : IsCompact B := segmentSum_compact t e
  have hInt : (interior B).Nonempty :=
    (augmentedBox_interior t b v).mono (interior_mono hsub)
  have hclosure : closure (interior B) = closure B :=
    (segmentSum_convex t e).closure_interior_eq_closure_of_nonempty_interior hInt
  have hopen : IsOpen (interior B \ A) := isOpen_interior.sdiff hcA.isClosed
  have hnonempty : (interior B \ A).Nonempty := by
    by_contra hempty
    have hsub' : interior B ⊆ A := by
      intro x hx
      by_contra hnx
      exact hempty ⟨x, hx, hnx⟩
    have hcl := closure_minimal hsub' hcA.isClosed
    rw [hclosure] at hcl
    exact hne (Set.Subset.antisymm hsub (subset_closure.trans hcl))
  have hpos : 0 < volume (interior B \ A) := hopen.measure_pos volume hnonempty
  have hdis : Disjoint A (interior B \ A) := by
    rw [Set.disjoint_left]
    exact fun _ hx hy => hy.2 hx
  have hu : A ∪ (interior B \ A) ⊆ B := by
    rintro x (hx | hx)
    · exact hsub hx
    · exact interior_subset hx.1
  have hle := measure_mono (μ := volume) hu
  rw [measure_union hdis hopen.measurableSet] at hle
  have hlt : volume A < volume B := by
    exact lt_of_lt_of_le
      (ENNReal.lt_add_right hcA.measure_lt_top.ne hpos.ne') hle
  exact ENNReal.toReal_lt_toReal hcA.measure_lt_top.ne hcB.measure_lt_top.ne |>.mpr hlt

private lemma normalized_augmentedBox_le
    {Λ : AddSubgroup (Pt d)} (hcov : 0 < latticeCovolume Λ)
    {t : Pt d} {e : Fin k → Pt d}
    (b : Module.Basis (Fin d) ℝ (Pt d)) (v : Pt d)
    (hsub : augmentedBox t b v ⊆ segmentSum t e) :
    normalizedLatticeVolume Λ (augmentedBox t b v) ≤
      normalizedLatticeVolume Λ (segmentSum t e) ∧
    (normalizedLatticeVolume Λ (augmentedBox t b v) =
      normalizedLatticeVolume Λ (segmentSum t e) →
      augmentedBox t b v = segmentSum t e) := by
  by_cases heq : augmentedBox t b v = segmentSum t e
  · rw [heq]
    exact ⟨le_rfl, fun _ => rfl⟩
  · have hlt := strict_volume_of_proper_augmentedBox b v hsub heq
    have hlt' : normalizedLatticeVolume Λ (augmentedBox t b v) <
        normalizedLatticeVolume Λ (segmentSum t e) :=
      div_lt_div_of_pos_right hlt hcov
    exact ⟨hlt'.le, fun h => (hlt'.ne h).elim⟩

private lemma two_summands_le_sum
    (a : Fin d → ℝ) (ha : ∀ i, 0 ≤ a i) (i j : Fin d) (hij : i ≠ j) :
    a i + a j ≤ ∑ l, a l := by
  have hsub : ({i, j} : Finset (Fin d)) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun l _ _ => ha l)
  simpa [hij] using hle

private lemma three_summands_le_sum
    (a : Fin d → ℝ) (ha : ∀ i, 0 ≤ a i)
    (i j l : Fin d) (hij : i ≠ j) (hli : l ≠ i) (hlj : l ≠ j) :
    a i + a j + a l ≤ ∑ q, a q := by
  have hsub : ({i, j, l} : Finset (Fin d)) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun q _ _ => ha q)
  simpa [hij, hli.symm, hlj.symm, add_assoc] using hle

private lemma determinant_sum_bound
    (D : ℝ) (hD : 1 ≤ D) (c : Fin d → ℝ)
    (hdisc : ∀ i, c i ≠ 0 → 1 ≤ D * |c i|)
    (i j : Fin d) (hij : i ≠ j) (hi : c i ≠ 0) (hj : c j ≠ 0) :
    3 ≤ D + ∑ l, D * |c l| ∧
    (D + ∑ l, D * |c l| = 3 →
      D = 1 ∧ |c i| = 1 ∧ |c j| = 1 ∧
        ∀ l, l ≠ i → l ≠ j → c l = 0) := by
  let a : Fin d → ℝ := fun l => D * |c l|
  have ha : ∀ l, 0 ≤ a l := fun l =>
    mul_nonneg (by linarith) (abs_nonneg _)
  have hai : 1 ≤ a i := hdisc i hi
  have haj : 1 ≤ a j := hdisc j hj
  have hpair := two_summands_le_sum a ha i j hij
  change 3 ≤ D + ∑ l, a l ∧
    (D + ∑ l, a l = 3 →
      D = 1 ∧ |c i| = 1 ∧ |c j| = 1 ∧
        ∀ l, l ≠ i → l ≠ j → c l = 0)
  refine ⟨by linarith, ?_⟩
  intro heq
  have hD1 : D = 1 := by linarith
  have hai1 : a i = 1 := by linarith
  have haj1 : a j = 1 := by linarith
  refine ⟨hD1, ?_, ?_, ?_⟩
  · simpa [a, hD1] using hai1
  · simpa [a, hD1] using haj1
  · intro l hli hlj
    by_contra hne
    have hal : 1 ≤ a l := hdisc l hne
    have htriple := three_summands_le_sum a ha i j l hij hli hlj
    linarith

private lemma segment_from_zero_two (v z : Pt 2) :
    z ∈ segment ℝ ![(0 : ℝ), 0] v ↔
      ∃ r ∈ Set.Icc (0 : ℝ) 1, z = r • v := by
  have hz : (![(0 : ℝ), 0] : Pt 2) = 0 := by
    funext i
    fin_cases i <;> simp
  rw [hz]
  constructor
  · rintro ⟨a, b, ha, hb, hab, heq⟩
    exact ⟨b, ⟨hb, by linarith⟩, by simpa using heq.symm⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨1 - r, r, sub_nonneg.mpr hr.2, hr.1, by ring, by simp⟩

private lemma zonogonH2D_coordinates (x y : ℝ) :
    ![x, y] ∈ zonogonH2D ↔
      ∃ r ∈ Set.Icc (0 : ℝ) 1,
        x - r ∈ Set.Icc (0 : ℝ) 1 ∧ y - r ∈ Set.Icc (0 : ℝ) 1 := by
  unfold zonogonH2D
  constructor
  · rintro ⟨u, ⟨a, ha, b, hb, rfl⟩, c, hc, heq⟩
    obtain ⟨s, hs, rfl⟩ := (segment_from_zero_two _ _).mp ha
    obtain ⟨q, hq, rfl⟩ := (segment_from_zero_two _ _).mp hb
    obtain ⟨r, hr, rfl⟩ := (segment_from_zero_two _ _).mp hc
    have hx := congrFun heq (0 : Fin 2)
    have hy := congrFun heq (1 : Fin 2)
    simp at hx hy
    refine ⟨r, hr, ?_, ?_⟩
    · rw [show x - r = s by linarith]
      exact hs
    · rw [show y - r = q by linarith]
      exact hq
  · rintro ⟨r, hr, hx, hy⟩
    let a : Pt 2 := (x - r) • ![(1 : ℝ), 0]
    let b : Pt 2 := (y - r) • ![(0 : ℝ), 1]
    let c : Pt 2 := r • ![(1 : ℝ), 1]
    refine ⟨a + b, ⟨a, (segment_from_zero_two _ _).mpr ⟨_, hx, rfl⟩,
      b, (segment_from_zero_two _ _).mpr ⟨_, hy, rfl⟩, rfl⟩,
      c, (segment_from_zero_two _ _).mpr ⟨r, hr, rfl⟩, ?_⟩
    funext i
    fin_cases i <;> simp [a, b, c] <;> ring

private def prismDiagonal (hd2 : 2 ≤ d) : Pt d :=
  fun l => if l.val < 2 then 1 else 0

private lemma prism_coordinates (hd2 : 2 ≤ d) (x : Pt d) :
    x ∈ zonogonHPrism hd2 ↔
      ∃ r ∈ Set.Icc (0 : ℝ) 1, x - r • prismDiagonal hd2 ∈ unitCube d := by
  let z : Fin d := ⟨0, by omega⟩
  let o : Fin d := ⟨1, by omega⟩
  change (![x z, x o] ∈ zonogonH2D ∧
    ∀ i : Fin d, 2 ≤ i.val → x i ∈ Set.Icc (0 : ℝ) 1) ↔ _
  rw [zonogonH2D_coordinates]
  constructor
  · rintro ⟨⟨r, hr, hz, ho⟩, hrest⟩
    refine ⟨r, hr, ?_⟩
    intro i
    by_cases hi : i.val < 2
    · have h : i = z ∨ i = o := by
        have : i.val = 0 ∨ i.val = 1 := by omega
        exact this.imp (fun h => Fin.ext h) (fun h => Fin.ext h)
      rcases h with rfl | rfl
      · simpa [prismDiagonal, hi] using hz
      · simpa [prismDiagonal, hi] using ho
    · simpa [prismDiagonal, hi] using hrest i (le_of_not_gt hi)
  · rintro ⟨r, hr, hc⟩
    refine ⟨⟨r, hr, ?_, ?_⟩, ?_⟩
    · simpa [prismDiagonal, z] using hc z
    · simpa [prismDiagonal, o] using hc o
    · intro i hi
      simpa [prismDiagonal, not_lt.mpr hi] using hc i

private lemma prismDiagonal_sum (hd2 : 2 ≤ d) :
    ∑ l, |prismDiagonal hd2 l| = 2 := by
  let z : Fin d := ⟨0, by omega⟩
  let o : Fin d := ⟨1, by omega⟩
  have hzo : z ≠ o := by
    intro h
    have := congrArg Fin.val h
    simp [z, o] at this
  have heq : ∀ l, |prismDiagonal hd2 l| =
      (if l = z then (1 : ℝ) else 0) + (if l = o then (1 : ℝ) else 0) := by
    intro l
    by_cases hlz : l = z
    · subst l
      simp [prismDiagonal, z, o]
    by_cases hlo : l = o
    · subst l
      simp [prismDiagonal, z, o]
    have hval : ¬ l.val < 2 := by
      intro h
      have hh : l.val = 0 ∨ l.val = 1 := by omega
      rcases hh with hh | hh
      · exact hlz (Fin.ext hh)
      · exact hlo (Fin.ext hh)
    simp [prismDiagonal, hval, hlz, hlo]
  simp_rw [heq]
  rw [Finset.sum_add_distrib]
  simp
  <;> norm_num

private lemma two_index_permutation (hd2 : 2 ≤ d) (i j : Fin d) (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin d),
      σ ⟨0, by omega⟩ = i ∧ σ ⟨1, by omega⟩ = j := by
  let z : Fin d := ⟨0, by omega⟩
  let o : Fin d := ⟨1, by omega⟩
  let τ := Equiv.swap z i
  have hτ : τ z = i := by simp [τ]
  have hzo : z ≠ o := by
    intro h
    have := congrArg Fin.val h
    simp [z, o] at this
  have hzj : z ≠ τ.symm j := by
    intro h
    apply hij
    rw [← hτ, h, Equiv.apply_symm_apply]
  refine ⟨(Equiv.swap o (τ.symm j)).trans τ, ?_, ?_⟩
  · change τ (Equiv.swap o (τ.symm j) z) = i
    rw [Equiv.swap_apply_of_ne_of_ne hzo hzj, hτ]
  · change τ (Equiv.swap o (τ.symm j) o) = j
    simp

private noncomputable def signedPerm (σ : Equiv.Perm (Fin d))
    (s : Pt d) (hs : ∀ l, s l = 1 ∨ s l = -1) :
    Pt d ≃ₗ[ℝ] Pt d where
  toFun := fun x l => s l * x (σ l)
  invFun := fun x l => s (σ.symm l) * x (σ.symm l)
  left_inv := by
    intro x
    funext l
    simp only [Equiv.apply_symm_apply]
    rcases hs (σ.symm l) with h | h <;> simp [h]
  right_inv := by
    intro x
    funext l
    simp only [Equiv.symm_apply_apply]
    rcases hs l with h | h <;> simp [h]
  map_add' := by
    intro x y
    funext l
    simp [mul_add]
  map_smul' := by
    intro r x
    funext l
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private lemma signedPerm_integer (σ : Equiv.Perm (Fin d))
    (s : Pt d) (hs : ∀ l, s l = 1 ∨ s l = -1) :
    signedPerm σ s hs '' (integerLattice d : Set (Pt d)) =
      (integerLattice d : Set (Pt d)) := by
  let L := signedPerm σ s hs
  apply Set.Subset.antisymm
  · rintro x ⟨y, hy, rfl⟩
    intro l
    obtain ⟨n, hn⟩ := hy (σ l)
    change ∃ m : ℤ, s l * y (σ l) = (m : ℝ)
    rcases hs l with h | h
    · exact ⟨n, by simp [h, hn]⟩
    · exact ⟨-n, by simp [h, hn]⟩
  · intro x hx
    refine ⟨L.symm x, ?_, L.apply_symm_apply x⟩
    intro l
    obtain ⟨n, hn⟩ := hx (σ.symm l)
    change ∃ m : ℤ, s (σ.symm l) * x (σ.symm l) = (m : ℝ)
    rcases hs (σ.symm l) with h | h
    · exact ⟨n, by simp [h, hn]⟩
    · exact ⟨-n, by simp [h, hn]⟩

private lemma signedPerm_cube (σ : Equiv.Perm (Fin d))
    (s : Pt d) (hs : ∀ l, s l = 1 ∨ s l = -1) (x : Pt d) :
    (fun l => if s l = 1 then (0 : ℝ) else 1) + signedPerm σ s hs x ∈ unitCube d ↔
      x ∈ unitCube d := by
  have aux : ∀ l : Fin d,
      (if s l = 1 then (0 : ℝ) else 1) + s l * x (σ l) ∈ Set.Icc (0 : ℝ) 1 ↔
        x (σ l) ∈ Set.Icc (0 : ℝ) 1 := by
    intro l
    rcases hs l with h | h
    · simp [h]
    · rw [h]
      norm_num [Set.mem_Icc]
      <;> constructor <;> intro ha <;> constructor <;> linarith [ha.1, ha.2]
  constructor
  · intro hx i
    obtain ⟨l, rfl⟩ := σ.surjective i
    exact (aux l).mp (hx l)
  · intro hx l
    exact (aux l).mpr (hx (σ l))

private lemma signedPerm_diagonal
    (hd2 : 2 ≤ d) (w : Pt d) (i j : Fin d) (hij : i ≠ j)
    (hi : |w i| = 1) (hj : |w j| = 1)
    (hzero : ∀ l, l ≠ i → l ≠ j → w l = 0) :
    ∃ (σ : Equiv.Perm (Fin d)) (s : Pt d) (hs : ∀ l, s l = 1 ∨ s l = -1),
      signedPerm σ s hs w = prismDiagonal hd2 := by
  let z : Fin d := ⟨0, by omega⟩
  let o : Fin d := ⟨1, by omega⟩
  obtain ⟨σ, hσz, hσo⟩ := two_index_permutation hd2 i j hij
  change σ z = i at hσz
  change σ o = j at hσo
  let s : Pt d := fun l => if w (σ l) = -1 then -1 else 1
  have hs : ∀ l, s l = 1 ∨ s l = -1 := by
    intro l
    unfold s
    split <;> simp
  refine ⟨σ, s, hs, ?_⟩
  funext l
  change s l * w (σ l) = if l.val < 2 then 1 else 0
  by_cases hl : l.val < 2
  · rw [if_pos hl]
    have hw : |w (σ l)| = 1 := by
      have h : l.val = 0 ∨ l.val = 1 := by omega
      rcases h with h | h
      · rw [show l = z from Fin.ext h, hσz]
        exact hi
      · rw [show l = o from Fin.ext h, hσo]
        exact hj
    have hw' : w (σ l) = 1 ∨ w (σ l) = -1 :=
      abs_eq_abs.mp (by simpa using hw)
    rcases hw' with h | h <;> norm_num [s, h]
  · have hli : σ l ≠ i := by
      intro h
      have he := σ.injective (h.trans hσz.symm)
      apply hl
      simp [he, z]
    have hlj : σ l ≠ j := by
      intro h
      have he := σ.injective (h.trans hσo.symm)
      apply hl
      simp [he, o]
    rw [if_neg hl, hzero _ hli hlj, mul_zero]

private lemma augmentedBox_equiv_prism
    {Λ : AddSubgroup (Pt d)} (hd2 : 2 ≤ d)
    (t : Pt d) (b : Module.Basis (Fin d) ℝ (Pt d)) (v : Pt d)
    (hΛ : b.equivFun '' (Λ : Set (Pt d)) = (integerLattice d : Set (Pt d)))
    (i j : Fin d) (hij : i ≠ j)
    (hi : |b.repr v i| = 1) (hj : |b.repr v j| = 1)
    (hzero : ∀ l, l ≠ i → l ≠ j → b.repr v l = 0) :
    IsLatticeAffineEquiv Λ (augmentedBox t b v) (zonogonHPrism hd2) := by
  obtain ⟨σ, s, hs, hdiag⟩ :=
    signedPerm_diagonal hd2 (b.equivFun v) i j hij hi hj hzero
  let L := signedPerm σ s hs
  let a : Pt d := fun l => if s l = 1 then 0 else 1
  let A : Pt d ≃ᵃ[ℝ] Pt d :=
    ((AffineEquiv.constVAdd ℝ (Pt d) (-t)).trans
      (b.equivFun.trans L).toAffineEquiv).trans
        (AffineEquiv.constVAdd ℝ (Pt d) a)
  have hA : ∀ x, A x = a + L (b.equivFun (x - t)) := by
    intro x
    change a + L (b.equivFun (-t + x)) = _
    rw [sub_eq_add_neg, add_comm (-t)]
  have hlin : ∀ x, A.linear x = L (b.equivFun x) := fun _ => rfl
  refine ⟨A, ?_, ?_⟩
  · have heq : A.linear '' (Λ : Set (Pt d)) =
        L '' (b.equivFun '' (Λ : Set (Pt d))) := by
      rw [Set.image_image]
      rfl
    rw [heq, hΛ]
    exact signedPerm_integer σ s hs
  · have hmem : ∀ x, A x ∈ zonogonHPrism hd2 ↔ x ∈ augmentedBox t b v := by
      intro x
      rw [prism_coordinates, augmentedBox_coordinates, hA, ← hdiag]
      apply exists_congr
      intro r
      apply and_congr_right
      intro _
      change a + L (b.equivFun (x - t)) - r • L (b.equivFun v) ∈ unitCube d ↔ _
      rw [add_sub_assoc, ← map_smul, ← map_sub]
      exact signedPerm_cube σ s hs _
    ext y
    obtain ⟨x, rfl⟩ := A.surjective y
    constructor
    · rintro ⟨z, hz, heq⟩
      have hzx := A.injective heq
      subst z
      exact (hmem x).mpr hz
    · intro hx
      exact ⟨x, (hmem x).mp hx, rfl⟩

private lemma normalized_volume_prism
    {Λ : AddSubgroup (Pt d)} {P : Set (Pt d)}
    (hΛ : IsFullLattice Λ) (hd2 : 2 ≤ d)
    (heq : IsLatticeAffineEquiv Λ P (zonogonHPrism hd2)) :
    normalizedLatticeVolume Λ P = 3 := by
  obtain ⟨A, hlat, hP⟩ := heq
  let b := (Pi.basisFun ℝ (Fin d)).map A.linear.symm
  let t := A.symm 0
  let v := A.linear.symm (prismDiagonal hd2)
  have hb : ∀ x, b.equivFun x = A.linear x := by
    have he : b.equivFun.toLinearMap = A.linear.toLinearMap := by
      apply b.ext
      intro i
      change b.equivFun (b i) = A.linear (b i)
      have hr : A.linear (b i) = Pi.single i (1 : ℝ) := by
        simp [b, Pi.basisFun_apply]
      rw [hr]
      ext j
      by_cases hij : i = j
      · subst j
        simp
      · simp [Pi.single_apply, hij, Ne.symm hij]
    exact fun x => congrArg (fun f : Pt d →ₗ[ℝ] Pt d => f x) he
  have him : b.equivFun '' (Λ : Set (Pt d)) = (integerLattice d : Set (Pt d)) := by
    have he : (fun x => b.equivFun x) = (fun x => A.linear x) := funext hb
    change (fun x => b.equivFun x) '' (Λ : Set (Pt d)) = _
    rw [he]
    exact hlat
  have hcov := covolume_of_generating_basis b ((lattice_span_iff_image Λ b).mpr him)
  have hv : b.equivFun v = prismDiagonal hd2 := by
    rw [hb]
    exact A.linear.apply_symm_apply _
  have ht : A t = 0 := A.apply_symm_apply _
  have hchart : ∀ x, b.equivFun (x - t) = A x := by
    intro x
    rw [hb]
    have h := A.map_vadd t (x - t)
    change A (x - t + t) = A.linear (x - t) + A t at h
    rw [sub_add_cancel, ht, add_zero] at h
    exact h.symm
  have hset : P = augmentedBox t b v := by
    ext x
    have hx : x ∈ P ↔ A x ∈ zonogonHPrism hd2 := by
      rw [← hP]
      constructor
      · exact fun h => ⟨x, h, rfl⟩
      · rintro ⟨y, hy, he⟩
        exact A.injective he ▸ hy
    rw [hx, prism_coordinates, augmentedBox_coordinates, hchart, hv]
  have hsum : ∑ l, |b.repr v l| = 2 := by
    change ∑ l, |b.equivFun v l| = 2
    rw [hv]
    exact prismDiagonal_sum hd2
  unfold normalizedLatticeVolume
  rw [hset, augmentedBox_volume, hsum, hcov]
  have hpos := basisVolume_pos b
  field_simp
  <;> ring

private lemma lattice_zonotope_bound
    {Λ : AddSubgroup (Pt d)} {t : Pt d} {e : Fin k → Pt d}
    (hΛ : IsFullLattice Λ)
    (hInt : (interior (segmentSum t e)).Nonempty)
    (hne : ∀ i, e i ≠ 0)
    (hpar : ∀ i j, i ≠ j → ∀ r : ℝ, e i ≠ r • e j)
    (hlat : ∀ i, e i ∈ Λ)
    (hnp : ¬ IsParallelotope (segmentSum t e)) :
    3 ≤ normalizedLatticeVolume Λ (segmentSum t e) ∧
    ∃ hd2 : 2 ≤ d, normalizedLatticeVolume Λ (segmentSum t e) = 3 →
      IsLatticeAffineEquiv Λ (segmentSum t e) (zonogonHPrism hd2) := by
  obtain ⟨b, ι, hι, hb⟩ := generator_basis hInt
  obtain ⟨m, hm⟩ := extra_generator b ι hι hb hnp
  obtain ⟨i, j, hij, hi, hj⟩ := extra_coordinates b ι hb hne hpar m hm
  have hd2 : 2 ≤ d := by
    have hneval : i.val ≠ j.val := fun h => hij (Fin.ext h)
    omega
  have hbΛ : ∀ l, b l ∈ Λ := by
    intro l
    rw [hb l]
    exact hlat _
  obtain ⟨hcov, hD, hunimod, hdisc⟩ := lattice_basis_index hΛ b hbΛ
  let D := basisVolume b / latticeCovolume Λ
  let c : Fin d → ℝ := fun l => b.repr (e m) l
  have hdet := determinant_sum_bound D hD c (hdisc (e m) (hlat m)) i j hij hi hj
  have hsub : augmentedBox t b (e m) ⊆ segmentSum t e :=
    augmentedBox_subset b ι hι hb m hm
  obtain ⟨hle, hequal⟩ := normalized_augmentedBox_le hcov b (e m) hsub
  have hformula : normalizedLatticeVolume Λ (augmentedBox t b (e m)) =
      D + ∑ l, D * |c l| :=
    normalized_augmentedBox_volume Λ t b (e m)
  have hlower : 3 ≤ normalizedLatticeVolume Λ (augmentedBox t b (e m)) := by
    rw [hformula]
    exact hdet.1
  refine ⟨hlower.trans hle, hd2, ?_⟩
  intro hvol
  have hbox : normalizedLatticeVolume Λ (augmentedBox t b (e m)) = 3 :=
    le_antisymm (hle.trans hvol.le) hlower
  have hshape := hequal (hbox.trans hvol.symm)
  have hsum : D + ∑ l, D * |c l| = 3 := hformula.symm.trans hbox
  obtain ⟨hD1, hi1, hj1, hz⟩ := hdet.2 hsum
  rw [← hshape]
  exact augmentedBox_equiv_prism hd2 t b (e m) (hunimod hD1) i j hij hi1 hj1 hz

end LatticeVolume

/-- **Lemma 2.1(c):** If `P` is a lattice `d`-polytope (`d ≥ 1`) whose `2`-faces are all
centrally symmetric and `P` is not a parallelotope, then `V(P) ≥ 3`, with equality iff
(`2 ≤ d` and) `P` is lattice-affinely equivalent to `H × [0, 1]^{d-2}`. -/
theorem lemma_2_1_c {d : ℕ} (hd : 1 ≤ d)
    {Λ : AddSubgroup (Fin d → ℝ)} {P : Set (Fin d → ℝ)}
    (hP : IsLatticePolytope Λ P)
    (h2cs : ∀ F : Set (Fin d → ℝ), IsTwoFace P F → IsCentrallySymmetric F)
    (hnp : ¬ IsParallelotope P) :
    (3 : ℝ) ≤ normalizedLatticeVolume Λ P ∧
    ∃ hd2 : 2 ≤ d,
      normalizedLatticeVolume Λ P = 3 ↔
        IsLatticeAffineEquiv Λ P (zonogonHPrism hd2) := by
  obtain ⟨k, t, e, hne, hpar, rfl, hlat⟩ := lemma_2_1_a_lattice hP h2cs
  obtain ⟨hbound, hd2, hforward⟩ :=
    lattice_zonotope_bound hP.2.1 hP.1.2 hne hpar hlat hnp
  exact ⟨hbound, hd2, hforward, normalized_volume_prism hP.2.1 hd2⟩

end LatticeVolumesIllumination.Sec2
