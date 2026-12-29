-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LatticeVolumesIllumination.Defs

/-!
# Section 6.2: Fifteen Hereditary Paired-Coloring Tests (Theorem 6.2 & Theorem 1.4(d)(ii))

Proves Theorem 6.2(a) (six cross-pairing tests + quotient test), Theorem 6.2(b) (nine
single-cross pairing tests), and Theorem 1.4(d)(ii) (component-wise combination).
-/

open Set Finset
open scoped Pointwise Classical

@[expose] public section

namespace LatticeVolumesIllumination.Sec6

/-! ### Auxiliary lemmas on `ZMod 2`, `ZMod 3`, and parity -/

private lemma nat_even_or_odd (n : ℕ) : Even n ∨ Odd n := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · exact Or.inl ⟨n / 2, by omega⟩
  · exact Or.inr ⟨n / 2, by omega⟩

private lemma zmod2_cases (e : ZMod 2) : e = 0 ∨ e = 1 := by
  rcases e with ⟨_ | _ | n, h⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exfalso
    exact Nat.not_lt_zero n (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h))

private lemma zmod2_add_one_ne (e : ZMod 2) : e + 1 ≠ e := by
  rcases zmod2_cases e with rfl | rfl <;> decide

private lemma zmod2_cover {a b : ZMod 2} (hab : a ≠ b) (k : ZMod 2) :
    k = a ∨ k = b := by
  rcases zmod2_cases a with rfl | rfl <;>
  rcases zmod2_cases b with rfl | rfl <;>
  rcases zmod2_cases k with rfl | rfl <;>
  first | exact absurd rfl hab | exact Or.inl rfl | exact Or.inr rfl

private lemma zmod3_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  rcases x with ⟨_ | _ | _ | n, h⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exfalso
    exact Nat.not_lt_zero n
      (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)))

private lemma zmod3_third {a b : ZMod 3} (hab : a ≠ b) :
    -(a + b) ≠ a ∧ -(a + b) ≠ b := by
  rcases zmod3_cases a with rfl | rfl | rfl <;>
  rcases zmod3_cases b with rfl | rfl | rfl <;>
  first | exact absurd rfl hab | exact ⟨by decide, by decide⟩

private lemma zmod3_cover {a b c : ZMod 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (k : ZMod 3) : k = a ∨ k = b ∨ k = c := by
  rcases zmod3_cases a with rfl | rfl | rfl <;>
  rcases zmod3_cases b with rfl | rfl | rfl <;>
  rcases zmod3_cases c with rfl | rfl | rfl <;>
  rcases zmod3_cases k with rfl | rfl | rfl <;>
  first
  | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc
  | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)

/-! ### Common paired-coloring principle -/

private lemma illuminates_of_refl {d : ℕ} {K : Set (Fin d → ℝ)} {p f z : Fin d → ℝ}
    (hz : z ∈ frontier K) (hpf : p - f ∈ interior K) :
    Illuminates K (p - (f + z)) z := by
  refine ⟨?_, 1, zero_lt_one, ?_⟩
  · intro h0
    have hzf : z = p - f := by
      ext i
      have hi := congr_fun h0 i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at hi
      simp only [Pi.sub_apply]
      linarith
    exact hz.2 (hzf ▸ hpf)
  · have heq : z + (1 : ℝ) • (p - (f + z)) = p - f := by
      rw [one_smul]
      abel
    rwa [heq]

private lemma paired_coloring_bound {d : ℕ} {K : Set (Fin d → ℝ)}
    {Y₀ F Z : Finset (Fin d → ℝ)}
    (hY₀ : (Y₀ : Set (Fin d → ℝ)) ⊆ frontier K)
    (hrefl : SatisfiesReflection K F)
    (hZ : Z ⊆ Y₀)
    (α : (Fin d → ℝ) → ZMod 3) (β : (Fin d → ℝ) → ZMod 2)
    (hsurj : ∀ y ∈ Y₀, ∀ c : ZMod 3 × ZMod 2, ∃ f ∈ F, (α (f + y), β (f + y)) = c) :
    6 * minLights K (Z : Set (Fin d → ℝ)) ≤ (F + Z).card := by
  obtain ⟨p, hp⟩ := hrefl
  let C : ZMod 3 × ZMod 2 → Finset (Fin d → ℝ) :=
    fun c => (F + Z).filter (fun x => (α x, β x) = c)
  have hle : ∀ c : ZMod 3 × ZMod 2, minLights K (Z : Set (Fin d → ℝ)) ≤ (C c).card := by
    intro c
    let U : Finset (Fin d → ℝ) := (C c).image (fun x => p - x)
    apply Nat.sInf_le
    refine ⟨U, Finset.card_image_le, ?_⟩
    intro z hz
    have hzZ : z ∈ Z := hz
    have hzY₀ : z ∈ Y₀ := hZ hzZ
    obtain ⟨f, hf, hcol⟩ := hsurj z hzY₀ c
    refine ⟨p - (f + z), ?_, illuminates_of_refl (hY₀ hzY₀) (hp f hf)⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.add_mem_add hf hzZ, hcol⟩)
  have hsum : ∑ c : ZMod 3 × ZMod 2, minLights K (Z : Set (Fin d → ℝ)) ≤
      ∑ c : ZMod 3 × ZMod 2, (C c).card :=
    Finset.sum_le_sum (fun c _ => hle c)
  have hlhs : ∑ _c : ZMod 3 × ZMod 2, minLights K (Z : Set (Fin d → ℝ)) =
      6 * minLights K (Z : Set (Fin d → ℝ)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, ZMod.card, smul_eq_mul]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (ZMod 3 × ZMod 2))) C := by
    intro c₁ _ c₂ _ hne
    change Disjoint (C c₁) (C c₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
  have hunion : (Finset.univ : Finset (ZMod 3 × ZMod 2)).biUnion C = F + Z := by
    ext x
    simp [C]
  have hrhs : ∑ c : ZMod 3 × ZMod 2, (C c).card = (F + Z).card := by
    rw [← Finset.card_biUnion hdisj, hunion]
  omega

private lemma paired_coloring_surj {d : ℕ} {F : Finset (Fin d → ℝ)}
    {u₀ v₀ u₁ v₁ u₂ v₂ y : Fin d → ℝ}
    (hu₀ : u₀ ∈ F) (hv₀ : v₀ ∈ F)
    (hu₁ : u₁ ∈ F) (hv₁ : v₁ ∈ F)
    (hu₂ : u₂ ∈ F) (hv₂ : v₂ ∈ F)
    {α : (Fin d → ℝ) → ZMod 3} {β : (Fin d → ℝ) → ZMod 2}
    (ha₀ : α (u₀ + y) = α (v₀ + y))
    (ha₁ : α (u₁ + y) = α (v₁ + y))
    (ha₂ : α (u₂ + y) = α (v₂ + y))
    (hd₀₁ : α (u₀ + y) ≠ α (u₁ + y))
    (hd₀₂ : α (u₀ + y) ≠ α (u₂ + y))
    (hd₁₂ : α (u₁ + y) ≠ α (u₂ + y))
    (hb₀ : β (u₀ + y) ≠ β (v₀ + y))
    (hb₁ : β (u₁ + y) ≠ β (v₁ + y))
    (hb₂ : β (u₂ + y) ≠ β (v₂ + y)) :
    ∀ c : ZMod 3 × ZMod 2, ∃ f ∈ F, (α (f + y), β (f + y)) = c := by
  rintro ⟨c₁, c₂⟩
  rcases zmod3_cover hd₀₁ hd₀₂ hd₁₂ c₁ with rfl | rfl | rfl
  · rcases zmod2_cover hb₀ c₂ with rfl | rfl
    · exact ⟨u₀, hu₀, rfl⟩
    · exact ⟨v₀, hv₀, Prod.ext ha₀.symm rfl⟩
  · rcases zmod2_cover hb₁ c₂ with rfl | rfl
    · exact ⟨u₁, hu₁, rfl⟩
    · exact ⟨v₁, hv₁, Prod.ext ha₁.symm rfl⟩
  · rcases zmod2_cover hb₂ c₂ with rfl | rfl
    · exact ⟨u₂, hu₂, rfl⟩
    · exact ⟨v₂, hv₂, Prod.ext ha₂.symm rfl⟩

/-! ### Graph 2-colorability and absence of odd cycles -/

private lemma walk_start_mem_support {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : u ∈ p.support := by
  cases p <;> simp

private lemma walk_end_mem_support {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : v ∈ p.support := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp [ih]

private lemma mem_support_of_mem_edges {V : Type*} {G : SimpleGraph V} {u v z : V}
    (p : G.Walk u v) {e : Sym2 V} (he : e ∈ p.edges) (hz : z ∈ e) :
    z ∈ p.support := by
  induction p with
  | nil => simp at he
  | @cons a b c hab w ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
    rcases he with rfl | he'
    · rw [Sym2.mem_iff] at hz
      rcases hz with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (walk_start_mem_support w)
    · exact Or.inr (ih he')

private lemma edges_nodup_of_support_nodup {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hnd : p.support.Nodup) : p.edges.Nodup := by
  induction p with
  | nil => simp
  | @cons a b c hab w ih =>
    simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2⟩
    intro hmem
    exact hnd.1 (mem_support_of_mem_edges w hmem (Sym2.mem_iff.mpr (Or.inl rfl)))

private lemma isCycle_of_odd_of_tail_nodup {V : Type*} {G : SimpleGraph V} {v : V}
    (p : G.Walk v v) (hodd : Odd p.length) (hnd : p.support.tail.Nodup) :
    p.IsCycle := by
  cases p with
  | nil =>
    rcases hodd with ⟨k, hk⟩
    simp at hk
  | @cons _ b _ hvb w =>
    have hw_nd : w.support.Nodup := by
      simpa using hnd
    have hlen_w : 2 ≤ w.length := by
      cases w with
      | nil => exact absurd rfl hvb.ne
      | @cons _ c _ hbc w' =>
        cases w' with
        | nil =>
          rcases hodd with ⟨k, hk⟩
          simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hk
          omega
        | cons _ _ =>
          simp only [SimpleGraph.Walk.length_cons]
          omega
    have hedges : (SimpleGraph.Walk.cons hvb w).edges.Nodup := by
      simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons]
      refine ⟨?_, edges_nodup_of_support_nodup w hw_nd⟩
      cases w with
      | nil => simp at hlen_w
      | @cons _ c _ hbc w' =>
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hw_nd
        simp only [SimpleGraph.Walk.edges_cons, List.mem_cons]
        rintro (heq | hmem)
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨hvc, _⟩
          · exact hvb.ne h1
          · cases w' with
            | nil =>
              simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hlen_w
              omega
            | @cons _ d _ hcd w'' =>
              have hc_not : c ∉ w''.support :=
                (List.nodup_cons.mp (by simpa using hw_nd.2)).1
              have hv_mem : v ∈ w''.support := walk_end_mem_support w''
              rw [← hvc] at hc_not
              exact hc_not hv_mem
        · exact hw_nd.1 (mem_support_of_mem_edges w' hmem (Sym2.mem_iff.mpr (Or.inr rfl)))
    exact { edges_nodup := hedges, ne_nil := (by intro h; cases h), support_nodup := hnd }

private lemma walk_split_at {V : Type*} {G : SimpleGraph V} {u v x : V}
    (p : G.Walk u v) (hx : x ∈ p.support) :
    ∃ (p₁ : G.Walk u x) (p₂ : G.Walk x v),
      p₁.length + p₂.length = p.length := by
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    subst hx
    exact ⟨.nil, .nil, rfl⟩
  | @cons a b c hab w ih =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact ⟨.nil, .cons hab w, by simp⟩
    · obtain ⟨p₁, p₂, hlen⟩ := ih hx'
      exact ⟨.cons hab p₁, p₂, by simp only [SimpleGraph.Walk.length_cons]; omega⟩

private lemma walk_split_dup {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hnd : ¬ p.support.Nodup) :
    ∃ (w : V) (p₁ : G.Walk u w) (q : G.Walk w w) (p₂ : G.Walk w v),
      0 < q.length ∧ p₁.length + q.length + p₂.length = p.length := by
  induction p with
  | nil => simp at hnd
  | @cons a b c hab w ih =>
    by_cases hmem : a ∈ w.support
    · obtain ⟨q', p₂, hlen⟩ := walk_split_at w hmem
      refine ⟨a, .nil, .cons hab q', p₂, by simp, ?_⟩
      simp only [SimpleGraph.Walk.length_nil, SimpleGraph.Walk.length_cons]
      omega
    · have hnd' : ¬ w.support.Nodup := fun hw =>
        hnd (by simp [hmem, hw])
      obtain ⟨x, p₁, q, p₂, hq, hlen⟩ := ih hnd'
      refine ⟨x, .cons hab p₁, q, p₂, hq, ?_⟩
      simp only [SimpleGraph.Walk.length_cons]
      omega

private lemma no_odd_closed_walk_of_no_odd_cycle {V : Type*} {G : SimpleGraph V}
    (hno : ∀ (v : V) (p : G.Walk v v), p.IsCycle → ¬ Odd p.length) :
    ∀ (n : ℕ) (v : V) (p : G.Walk v v), p.length = n → ¬ Odd p.length := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v p hlen hodd
    by_cases hnd : p.support.tail.Nodup
    · exact hno v p (isCycle_of_odd_of_tail_nodup p hodd hnd) hodd
    · cases p with
      | nil =>
        rcases hodd with ⟨k, hk⟩
        simp at hk
      | @cons _ b _ hvb w =>
        have hw_nd : ¬ w.support.Nodup := by simpa using hnd
        obtain ⟨x, p₁, q, p₂, hq, hsum⟩ := walk_split_dup w hw_nd
        let r : G.Walk v v := (SimpleGraph.Walk.cons hvb p₁).append p₂
        have hr_len : r.length = p₁.length + 1 + p₂.length := by
          simp only [r, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons]
        have htot : q.length + r.length = n := by
          simp only [SimpleGraph.Walk.length_cons] at hlen
          omega
        have hq_lt : q.length < n := by omega
        have hr_lt : r.length < n := by omega
        have hodd_n : Odd n := hlen ▸ hodd
        have hor : Odd q.length ∨ Odd r.length := by
          rcases nat_even_or_odd q.length with ⟨k₁, hk₁⟩ | hq_odd
          · rcases nat_even_or_odd r.length with ⟨k₂, hk₂⟩ | hr_odd
            · rcases hodd_n with ⟨m, hm⟩
              omega
            · exact Or.inr hr_odd
          · exact Or.inl hq_odd
        rcases hor with hq_odd | hr_odd
        · exact ih q.length hq_lt x q rfl hq_odd
        · exact ih r.length hr_lt v r rfl hr_odd

private lemma exists_two_coloring_of_no_odd_cycle {V : Type*} {G : SimpleGraph V}
    (hno : ∀ (v : V) (p : G.Walk v v), p.IsCycle → ¬ Odd p.length) :
    ∃ β : V → ZMod 2, ∀ u v : V, G.Adj u v → β u ≠ β v := by
  have hclosed := no_odd_closed_walk_of_no_odd_cycle hno
  let s : Setoid V :=
    ⟨G.Reachable, ⟨fun _ => SimpleGraph.Reachable.refl _,
      fun h => h.symm, fun h1 h2 => h1.trans h2⟩⟩
  let rep : V → V := fun v => Quotient.out (Quotient.mk s v)
  have hrep_reach : ∀ v : V, G.Reachable (rep v) v := fun v =>
    Quotient.exact (Quotient.out_eq (Quotient.mk s v))
  have hrep_adj : ∀ {u v : V}, G.Adj u v → rep u = rep v := by
    intro u v huv
    have heq : Quotient.mk s u = Quotient.mk s v := Quotient.sound huv.reachable
    simp only [rep, heq]
  let β : V → ZMod 2 := fun v =>
    if ∃ p : G.Walk (rep v) v, Odd p.length then 1 else 0
  refine ⟨β, ?_⟩
  intro u v huv hβeq
  have hreq : rep u = rep v := hrep_adj huv
  by_cases hu : ∃ p : G.Walk (rep u) u, Odd p.length
  · have hv : ∃ p : G.Walk (rep v) v, Odd p.length := by
      by_contra hv'
      simp only [β, if_pos hu, if_neg hv'] at hβeq
      exact (by decide : (1 : ZMod 2) ≠ 0) hβeq
    rw [← hreq] at hv
    obtain ⟨pu, hpu⟩ := hu
    obtain ⟨pv, hpv⟩ := hv
    let q : G.Walk (rep u) (rep u) := pu.append (SimpleGraph.Walk.cons huv pv.reverse)
    have hq_odd : Odd q.length := by
      simp only [q, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.length_reverse]
      rcases hpu with ⟨k₁, hk₁⟩
      rcases hpv with ⟨k₂, hk₂⟩
      exact ⟨k₁ + k₂ + 1, by omega⟩
    exact hclosed q.length (rep u) q rfl hq_odd
  · have hv : ¬ ∃ p : G.Walk (rep v) v, Odd p.length := by
      intro hv'
      simp only [β, if_neg hu, if_pos hv'] at hβeq
      exact (by decide : (0 : ZMod 2) ≠ 1) hβeq
    rw [← hreq] at hv
    obtain ⟨pu⟩ := hrep_reach u
    have hpu_even : Even pu.length := by
      rcases nat_even_or_odd pu.length with hev | hodd
      · exact hev
      · exact absurd ⟨pu, hodd⟩ hu
    let pv : G.Walk (rep u) v := pu.append (SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil)
    have hpv_odd : Odd pv.length := by
      simp only [pv, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.length_nil]
      rcases hpu_even with ⟨k, hk⟩
      exact ⟨k, by omega⟩
    exact hv ⟨pv, hpv_odd⟩

private lemma walk_parity_of_two_coloring {V : Type*} {G : SimpleGraph V}
    (β : V → ZMod 2) (hβ : ∀ u v : V, G.Adj u v → β u ≠ β v)
    {u v : V} (p : G.Walk u v) :
    β u = β v ↔ Even p.length := by
  induction p with
  | nil => simp
  | @cons a b c hab w ih =>
    have hne : β a ≠ β b := hβ a b hab
    simp only [SimpleGraph.Walk.length_cons]
    constructor
    · intro hac
      have hbc : β b ≠ β c := fun h => hne (hac.trans h.symm)
      have hnot : ¬ Even w.length := fun hev => hbc (ih.mpr hev)
      rcases nat_even_or_odd w.length with hev | ⟨k, hk⟩
      · exact absurd hev hnot
      · exact ⟨k + 1, by omega⟩
    · intro hev
      have hnot : ¬ Even w.length := by
        intro ⟨k₁, hk₁⟩
        rcases hev with ⟨k₂, hk₂⟩
        omega
      have hbc : β b ≠ β c := fun h => hnot (ih.mp h)
      rcases zmod2_cases (β a) with ha | ha <;>
      rcases zmod2_cases (β b) with hb | hb <;>
      rcases zmod2_cases (β c) with hc | hc <;>
      simp_all

private lemma no_odd_cycle_of_two_coloring {V : Type*} {G : SimpleGraph V}
    (β : V → ZMod 2) (hβ : ∀ u v : V, G.Adj u v → β u ≠ β v) :
    ∀ (v : V) (p : G.Walk v v), p.IsCycle → ¬ Odd p.length := by
  intro v p _ hodd
  have hev : Even p.length := (walk_parity_of_two_coloring β hβ p).mp rfl
  rcases hev with ⟨k₁, hk₁⟩
  rcases hodd with ⟨k₂, hk₂⟩
  omega

/-! ### Linear algebra & coset helpers for balanced 6-point sets of affine dimension 4 -/

private lemma exists_coset_rep {E : Type*} [AddCommGroup E] (L : AddSubgroup E) :
    ∃ q : E → E, (∀ x : E, x - q x ∈ L) ∧ (∀ x y : E, x - y ∈ L → q x = q y) := by
  let s : Setoid E :=
    { r := fun x y => x - y ∈ L
      iseqv :=
        { refl := fun x => by simpa using L.zero_mem
          symm := fun {x y} h => by
            have := L.neg_mem h
            simpa [neg_sub] using this
          trans := fun {x y z} hxy hyz => by
            have := L.add_mem hxy hyz
            have heq : (x - y) + (y - z) = x - z := by abel
            rwa [heq] at this } }
  refine ⟨fun x => Quotient.out (Quotient.mk s x), ?_, ?_⟩
  · intro x
    have h := Quotient.exact (Quotient.out_eq (Quotient.mk s x))
    have hneg := L.neg_mem h
    simpa [neg_sub] using hneg
  · intro x y hxy
    have hmk : Quotient.mk s x = Quotient.mk s y := Quotient.sound hxy
    simp only [hmk]

private lemma six_distinct_pairs {α : Type*} [DecidableEq α] {F : Finset α}
    {a₁ a₂ a₃ b₁ b₂ b₃ : α} (hcard : F.card = 6)
    (hFeq : F = {a₁, a₂, a₃, b₁, b₂, b₃}) :
    a₁ ≠ b₁ ∧ a₂ ≠ b₂ ∧ a₃ ≠ b₃ := by
  have h5 : ∀ x₁ x₂ x₃ x₄ x₅ : α, ({x₁, x₂, x₃, x₄, x₅} : Finset α).card ≤ 5 :=
    fun x₁ x₂ x₃ x₄ x₅ => by
      calc ({x₁, x₂, x₃, x₄, x₅} : Finset α).card
          ≤ ({x₂, x₃, x₄, x₅} : Finset α).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({x₃, x₄, x₅} : Finset α).card + 1 + 1 :=
            Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ ≤ ({x₄, x₅} : Finset α).card + 1 + 1 + 1 :=
            Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
        _ ≤ ({x₅} : Finset α).card + 1 + 1 + 1 + 1 :=
            Nat.add_le_add_right
              (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1) 1
        _ = 5 := by simp
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hsub : F ⊆ {a₂, a₃, b₁, b₂, b₃} := by
      rw [hFeq, h]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      tauto
    have := (Finset.card_le_card hsub).trans (h5 a₂ a₃ b₁ b₂ b₃)
    omega
  · intro h
    have hsub : F ⊆ {a₁, a₃, b₁, b₂, b₃} := by
      rw [hFeq, h]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      tauto
    have := (Finset.card_le_card hsub).trans (h5 a₁ a₃ b₁ b₂ b₃)
    omega
  · intro h
    have hsub : F ⊆ {a₁, a₂, b₁, b₂, b₃} := by
      rw [hFeq, h]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      tauto
    have := (Finset.card_le_card hsub).trans (h5 a₁ a₂ b₁ b₂ b₃)
    omega

private lemma span_three_finrank_le {d : ℕ} (v₀ v₁ v₂ : Fin d → ℝ) :
    Module.finrank ℝ (Submodule.span ℝ ({v₀, v₁, v₂} : Set (Fin d → ℝ))) ≤ 3 := by
  let T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun x => x 0 • v₀ + x 1 • v₁ + x 2 • v₂
      map_add' := fun x y => by ext i; simp; ring
      map_smul' := fun r x => by ext i; simp; ring }
  have hle : Submodule.span ℝ ({v₀, v₁, v₂} : Set (Fin d → ℝ)) ≤ LinearMap.range T := by
    rw [Submodule.span_le]
    rintro z (rfl | rfl | rfl)
    · exact ⟨![(1 : ℝ), 0, 0], by simp [T]⟩
    · exact ⟨![(0 : ℝ), 1, 0], by simp [T]⟩
    · exact ⟨![(0 : ℝ), 0, 1], by simp [T]⟩
  have h1 : Module.finrank ℝ (Submodule.span ℝ ({v₀, v₁, v₂} : Set (Fin d → ℝ))) ≤
      Module.finrank ℝ (LinearMap.range T) := Submodule.finrank_mono hle
  have h2 := LinearMap.finrank_range_add_finrank_ker T
  rw [Module.finrank_fin_fun] at h2
  omega

private lemma coeff_zero_of_span_finrank_ge_four {d : ℕ} {x₀ x₁ x₂ x₃ : Fin d → ℝ}
    (hdim : 4 ≤ Module.finrank ℝ (Submodule.span ℝ ({x₀, x₁, x₂, x₃} : Set (Fin d → ℝ))))
    {c₀ c₁ c₂ c₃ : ℝ} (hsum : c₀ • x₀ + c₁ • x₁ + c₂ • x₂ + c₃ • x₃ = 0) :
    c₀ = 0 := by
  by_contra hc₀
  have hx₀ : x₀ = (-(c₀⁻¹ * c₁)) • x₁ + (-(c₀⁻¹ * c₂)) • x₂ + (-(c₀⁻¹ * c₃)) • x₃ := by
    ext j
    have hj := congr_fun hsum j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
    have h1 : c₀ * x₀ j = -(c₁ * x₁ j + c₂ * x₂ j + c₃ * x₃ j) := by linarith
    rw [← inv_mul_cancel_left₀ hc₀ (x₀ j), h1]
    ring
  have hle : Submodule.span ℝ ({x₀, x₁, x₂, x₃} : Set (Fin d → ℝ)) ≤
      Submodule.span ℝ ({x₁, x₂, x₃} : Set (Fin d → ℝ)) := by
    rw [Submodule.span_le]
    rintro z (rfl | rfl | rfl | rfl)
    · rw [hx₀]
      exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
  have := (Submodule.finrank_mono hle).trans (span_three_finrank_le x₁ x₂ x₃)
  omega

private lemma four_vecs_indep {d : ℕ} {x₀ x₁ x₂ x₃ : Fin d → ℝ}
    (hdim : 4 ≤ Module.finrank ℝ (Submodule.span ℝ ({x₀, x₁, x₂, x₃} : Set (Fin d → ℝ))))
    {c₀ c₁ c₂ c₃ : ℝ} (hsum : c₀ • x₀ + c₁ • x₁ + c₂ • x₂ + c₃ • x₃ = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  have h0 : c₀ = 0 := coeff_zero_of_span_finrank_ge_four hdim hsum
  have h1 : c₁ = 0 := by
    have hset : ({x₀, x₁, x₂, x₃} : Set (Fin d → ℝ)) = {x₁, x₀, x₂, x₃} := by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have hsum' : c₁ • x₁ + c₀ • x₀ + c₂ • x₂ + c₃ • x₃ = 0 := by rw [← hsum]; abel
    exact coeff_zero_of_span_finrank_ge_four (hset ▸ hdim) hsum'
  have h2 : c₂ = 0 := by
    have hset : ({x₀, x₁, x₂, x₃} : Set (Fin d → ℝ)) = {x₂, x₀, x₁, x₃} := by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have hsum' : c₂ • x₂ + c₀ • x₀ + c₁ • x₁ + c₃ • x₃ = 0 := by rw [← hsum]; abel
    exact coeff_zero_of_span_finrank_ge_four (hset ▸ hdim) hsum'
  have h3 : c₃ = 0 := by
    have hset : ({x₀, x₁, x₂, x₃} : Set (Fin d → ℝ)) = {x₃, x₀, x₁, x₂} := by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have hsum' : c₃ • x₃ + c₀ • x₀ + c₁ • x₁ + c₂ • x₂ = 0 := by rw [← hsum]; abel
    exact coeff_zero_of_span_finrank_ge_four (hset ▸ hdim) hsum'
  exact ⟨h0, h1, h2, h3⟩

private lemma four_vecs_span_finrank {d : ℕ}
    {F : Finset (Fin d → ℝ)} {a₁ a₂ a₃ b₁ b₂ b₃ : Fin d → ℝ}
    (hdim : affineDim (F : Set (Fin d → ℝ)) = 4)
    (hFeq : F = {a₁, a₂, a₃, b₁, b₂, b₃}) (hbal : a₁ + a₂ + a₃ = b₁ + b₂ + b₃) :
    4 ≤ Module.finrank ℝ
      (Submodule.span ℝ ({a₂ - a₁, a₃ - a₁, b₁ - a₁, b₂ - a₁} : Set (Fin d → ℝ))) := by
  let S : Set (Fin d → ℝ) := {a₂ - a₁, a₃ - a₁, b₁ - a₁, b₂ - a₁}
  have hmem : ∀ x ∈ (F : Set (Fin d → ℝ)), x - a₁ ∈ Submodule.span ℝ S := by
    intro x hx
    rw [Finset.mem_coe, hFeq] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · exact Submodule.subset_span (by simp [S])
    · exact Submodule.subset_span (by simp [S])
    · exact Submodule.subset_span (by simp [S])
    · exact Submodule.subset_span (by simp [S])
    · have hb3 : x - a₁ = (a₂ - a₁) + (a₃ - a₁) - (b₁ - a₁) - (b₂ - a₁) := by
        ext i
        have hi := congr_fun hbal i
        simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢
        linarith
      rw [hb3]
      exact Submodule.sub_mem _ (Submodule.sub_mem _
        (Submodule.add_mem _ (Submodule.subset_span (by simp [S]))
          (Submodule.subset_span (by simp [S])))
        (Submodule.subset_span (by simp [S])))
        (Submodule.subset_span (by simp [S]))
  have hle : vectorSpan ℝ (F : Set (Fin d → ℝ)) ≤ Submodule.span ℝ S := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro z ⟨x, hx, y, hy, rfl⟩
    dsimp only
    rw [vsub_eq_sub]
    have hxy : x - y = (x - a₁) - (y - a₁) := by abel
    rw [hxy]
    exact Submodule.sub_mem _ (hmem x hx) (hmem y hy)
  calc 4 = Module.finrank ℝ (vectorSpan ℝ (F : Set (Fin d → ℝ))) := hdim.symm
    _ ≤ Module.finrank ℝ (Submodule.span ℝ S) := Submodule.finrank_mono hle

/-! ### Level-by-level 3-coloring for Theorem 6.2(b) -/

private noncomputable def levelColorSeq (R : Finset (ℤ × ZMod 2)) (n₀ : ℤ) :
    ℕ → ZMod 3 × ZMod 3
  | 0 => (0, 1)
  | k + 1 =>
    let c := levelColorSeq R n₀ k
    let c₂ := -(c.1 + c.2)
    if (n₀ + (k : ℤ), (0 : ZMod 2)) ∈ R then
      if (n₀ + (k : ℤ), (1 : ZMod 2)) ∈ R then (c₂, c₂)
      else (c₂, c.1)
    else
      if (n₀ + (k : ℤ), (1 : ZMod 2)) ∈ R then (c.1, c₂)
      else (0, 1)

private lemma levelColorSeq_ne (R : Finset (ℤ × ZMod 2)) (n₀ : ℤ)
    (hR : ∀ n : ℤ, (n, (0 : ZMod 2)) ∈ R → (n, (1 : ZMod 2)) ∈ R →
      (n + 1, (0 : ZMod 2)) ∉ R ∧ (n + 1, (1 : ZMod 2)) ∉ R) :
    ∀ k : ℕ,
      ((n₀ + (k : ℤ), (0 : ZMod 2)) ∈ R ∨ (n₀ + (k : ℤ), (1 : ZMod 2)) ∈ R) →
      (levelColorSeq R n₀ k).1 ≠ (levelColorSeq R n₀ k).2 := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [levelColorSeq]
    decide
  | succ k ih =>
    intro hnext
    simp only [levelColorSeq]
    by_cases h0 : (n₀ + (k : ℤ), (0 : ZMod 2)) ∈ R <;>
    by_cases h1 : (n₀ + (k : ℤ), (1 : ZMod 2)) ∈ R
    · exfalso
      have hforb := hR (n₀ + (k : ℤ)) h0 h1
      have hcast : n₀ + ((k + 1 : ℕ) : ℤ) = n₀ + (k : ℤ) + 1 := by push_cast; ring
      rw [hcast] at hnext
      rcases hnext with h | h
      · exact hforb.1 h
      · exact hforb.2 h
    · rw [if_pos h0, if_neg h1]
      exact (zmod3_third (ih (Or.inl h0))).1
    · rw [if_neg h0, if_pos h1]
      exact (zmod3_third (ih (Or.inr h1))).1.symm
    · rw [if_neg h0, if_neg h1]
      decide

private lemma exists_level_coloring (R : Finset (ℤ × ZMod 2))
    (hR : ∀ n : ℤ, (n, (0 : ZMod 2)) ∈ R → (n, (1 : ZMod 2)) ∈ R →
      (n + 1, (0 : ZMod 2)) ∉ R ∧ (n + 1, (1 : ZMod 2)) ∉ R) :
    ∃ γ : ℤ × ZMod 2 → ZMod 3,
      ∀ p ∈ R,
        γ (p.1, p.2) ≠ γ (p.1, p.2 + 1) ∧
        γ (p.1, p.2) ≠ γ (p.1 + 1, p.2) ∧
        γ (p.1, p.2 + 1) ≠ γ (p.1 + 1, p.2) := by
  by_cases hRne : R.Nonempty
  · let n₀ : ℤ := (R.image Prod.fst).min' (hRne.image Prod.fst)
    let γ : ℤ × ZMod 2 → ZMod 3 := fun p =>
      if p.2 = 0 then (levelColorSeq R n₀ (p.1 - n₀).toNat).1
      else (levelColorSeq R n₀ (p.1 - n₀).toNat).2
    refine ⟨γ, ?_⟩
    rintro ⟨n, e⟩ hp
    have hn : n₀ ≤ n := Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.fst hp)
    let k : ℕ := (n - n₀).toNat
    have hk_cast : (k : ℤ) = n - n₀ := Int.toNat_of_nonneg (by omega)
    have hk : n₀ + (k : ℤ) = n := by omega
    have hk1 : (n + 1 - n₀).toNat = k + 1 := by omega
    rcases zmod2_cases e with rfl | rfl
    · have h0 : (n₀ + (k : ℤ), (0 : ZMod 2)) ∈ R := by rwa [hk]
      have hne : (levelColorSeq R n₀ k).1 ≠ (levelColorSeq R n₀ k).2 :=
        levelColorSeq_ne R n₀ hR k (Or.inl h0)
      have hthird := zmod3_third hne
      have hsucc : (levelColorSeq R n₀ (k + 1)).1 =
          -((levelColorSeq R n₀ k).1 + (levelColorSeq R n₀ k).2) := by
        simp only [levelColorSeq]
        rw [if_pos h0]
        by_cases h1 : (n₀ + (k : ℤ), (1 : ZMod 2)) ∈ R
        · rw [if_pos h1]
        · rw [if_neg h1]
      have h01 : (0 : ZMod 2) + 1 ≠ 0 := by decide
      simp only [γ, if_pos rfl, if_neg h01, hk1, hsucc]
      exact ⟨hne, hthird.1.symm, hthird.2.symm⟩
    · have h1 : (n₀ + (k : ℤ), (1 : ZMod 2)) ∈ R := by rwa [hk]
      have hne : (levelColorSeq R n₀ k).1 ≠ (levelColorSeq R n₀ k).2 :=
        levelColorSeq_ne R n₀ hR k (Or.inr h1)
      have hthird := zmod3_third hne
      have hsucc : (levelColorSeq R n₀ (k + 1)).2 =
          -((levelColorSeq R n₀ k).1 + (levelColorSeq R n₀ k).2) := by
        simp only [levelColorSeq]
        by_cases h0 : (n₀ + (k : ℤ), (0 : ZMod 2)) ∈ R
        · rw [if_pos h0, if_pos h1]
        · rw [if_neg h0, if_pos h1]
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      simp only [γ, if_neg h10, if_pos h11, hk1, hsucc]
      exact ⟨hne.symm, hthird.2.symm, hthird.1.symm⟩
  · exact ⟨fun _ => 0, fun p hp => absurd ⟨p, hp⟩ hRne⟩

/-! ### Overlap graph coset helper -/

private lemma overlapGraph_walk_diff_mem {d : ℕ} {F Y : Finset (Fin d → ℝ)}
    {u v : Y} (p : (overlapGraph F Y).Walk u v) :
    u.1 - v.1 ∈ diffGroup (F : Set (Fin d → ℝ)) := by
  induction p with
  | nil =>
    simpa using (diffGroup (F : Set (Fin d → ℝ))).zero_mem
  | @cons a b c hab _ ih =>
    obtain ⟨_, x, hx⟩ := hab
    rw [Finset.mem_inter] at hx
    obtain ⟨f₁, hf₁, hfx₁⟩ := Finset.mem_image.mp hx.1
    obtain ⟨f₂, hf₂, hfx₂⟩ := Finset.mem_image.mp hx.2
    have hab_diff : a.1 - b.1 ∈ diffGroup (F : Set (Fin d → ℝ)) := by
      have heq : a.1 - b.1 = f₂ - f₁ := by
        ext i
        have h1 := congr_fun hfx₁ i
        have h2 := congr_fun hfx₂ i
        simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 ⊢
        linarith
      rw [heq]
      exact AddSubgroup.subset_closure ⟨f₂, hf₂, f₁, hf₁, rfl⟩
    have heq2 : a.1 - c.1 = (a.1 - b.1) + (b.1 - c.1) := by abel
    rw [heq2]
    exact (diffGroup (F : Set (Fin d → ℝ))).add_mem hab_diff ih

/-! ### Main theorems -/

/-- **Theorem 6.2(a):** Six cross-pairing tests and quotient sufficient condition. -/
theorem theorem_6_2_a_proof {d : ℕ} (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {Y₀ F : Finset (Fin d → ℝ)}
    {a₁ a₂ a₃ b₁ b₂ b₃ : Fin d → ℝ}
    (hY₀ : (Y₀ : Set (Fin d → ℝ)) ⊆ frontier K)
    (hF : (F : Set (Fin d → ℝ)) ⊆ interior K)
    (hcard : F.card = 6) (hdim : affineDim (F : Set (Fin d → ℝ)) = 4)
    (hFeq : F = {a₁, a₂, a₃, b₁, b₂, b₃}) (hbal : a₁ + a₂ + a₃ = b₁ + b₂ + b₃)
    (hrefl : SatisfiesReflection K F)
    (hcoset : ∃ y₀ : Fin d → ℝ, ∀ y ∈ Y₀, y - y₀ ∈ diffGroup (F : Set (Fin d → ℝ))) :
    (PassesCrossPairingTest a₁ a₂ a₃ b₁ b₂ b₃ F Y₀ →
      ∀ Z : Finset (Fin d → ℝ), Z ⊆ Y₀ →
        6 * minLights K (Z : Set (Fin d → ℝ)) ≤ (F + Z).card) ∧
    (let L := AddSubgroup.closure ({a₁ - b₁, a₂ - b₂, a₃ - b₃} : Set (Fin d → ℝ))
     (¬ ∃ q : Fin d → ℝ,
        (∃ y ∈ Y₀, y - (q - a₁) ∈ L) ∧
        (∃ y ∈ Y₀, y - (q - a₂) ∈ L) ∧
        (∃ y ∈ Y₀, y - (q - a₃) ∈ L)) →
      PassesCrossPairingTest a₁ a₂ a₃ b₁ b₂ b₃ F Y₀) := by
  have hspan4 := four_vecs_span_finrank hdim hFeq hbal
  refine ⟨?_, ?_⟩
  · -- Part 1: Cross-pairing test implies 6 * m(Z) ≤ |F + Z|
    intro htest Z hZ
    obtain ⟨y₀, hy₀⟩ := hcoset
    obtain ⟨ha₁b₁, ha₂b₂, ha₃b₃⟩ := six_distinct_pairs hcard hFeq
    have ha₁F : a₁ ∈ F := by rw [hFeq]; simp
    have ha₂F : a₂ ∈ F := by rw [hFeq]; simp
    have ha₃F : a₃ ∈ F := by rw [hFeq]; simp
    have hb₁F : b₁ ∈ F := by rw [hFeq]; simp
    have hb₂F : b₂ ∈ F := by rw [hFeq]; simp
    have hb₃F : b₃ ∈ F := by rw [hFeq]; simp
    -- Step (1): Free basis of diffGroup F and 3-coloring α
    let to_w : ℤ × ℤ × ℤ × ℤ →+ (Fin d → ℝ) :=
      { toFun := fun n =>
          (n.1 : ℝ) • (a₂ - a₁) + (n.2.1 : ℝ) • (a₃ - a₁) +
          (n.2.2.1 : ℝ) • (b₁ - a₁) + (n.2.2.2 : ℝ) • (b₂ - a₁)
        map_zero' := by simp
        map_add' := fun a b => by
          simp only [Prod.fst_add, Prod.snd_add, Int.cast_add, add_smul]
          abel }
    have hto_w_inj : Function.Injective to_w := by
      intro a b h
      have hdiff : ((a.1 - b.1 : ℤ) : ℝ) • (a₂ - a₁) + ((a.2.1 - b.2.1 : ℤ) : ℝ) • (a₃ - a₁) +
          ((a.2.2.1 - b.2.2.1 : ℤ) : ℝ) • (b₁ - a₁) +
          ((a.2.2.2 - b.2.2.2 : ℤ) : ℝ) • (b₂ - a₁) = 0 := by
        simp only [Int.cast_sub, sub_smul]
        have h0 : to_w a - to_w b = 0 := sub_eq_zero.mpr h
        rw [← h0]
        simp only [to_w, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        abel
      obtain ⟨h1, h2, h3, h4⟩ := four_vecs_indep hspan4 hdiff
      exact Prod.ext (sub_eq_zero.mp (Int.cast_eq_zero.mp h1))
        (Prod.ext (sub_eq_zero.mp (Int.cast_eq_zero.mp h2))
          (Prod.ext (sub_eq_zero.mp (Int.cast_eq_zero.mp h3))
            (sub_eq_zero.mp (Int.cast_eq_zero.mp h4))))
    have hΓ_le : diffGroup (F : Set (Fin d → ℝ)) ≤ to_w.range := by
      have hmem : ∀ x ∈ (F : Set (Fin d → ℝ)), x - a₁ ∈ to_w.range := by
        intro x hx
        rw [Finset.mem_coe, hFeq] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨(0, 0, 0, 0), by simp [to_w]⟩
        · exact ⟨(1, 0, 0, 0), by simp [to_w]⟩
        · exact ⟨(0, 1, 0, 0), by simp [to_w]⟩
        · exact ⟨(0, 0, 1, 0), by simp [to_w]⟩
        · exact ⟨(0, 0, 0, 1), by simp [to_w]⟩
        · refine ⟨(1, 1, -1, -1), ?_⟩
          simp only [to_w, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Int.cast_one, Int.cast_neg,
            one_smul, neg_smul]
          ext i
          have hi := congr_fun hbal i
          simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hi ⊢
          linarith
      rw [diffGroup, AddSubgroup.closure_le]
      rintro z ⟨x, hx, y, hy, rfl⟩
      have hxy : x - y = (x - a₁) - (y - a₁) := by abel
      rw [hxy]
      exact to_w.range.sub_mem (hmem x hx) (hmem y hy)
    let coordW : diffGroup (F : Set (Fin d → ℝ)) → ℤ × ℤ × ℤ × ℤ :=
      fun γ => Classical.choose (hΓ_le γ.2)
    have hcoordW_spec : ∀ γ, to_w (coordW γ) = γ.1 :=
      fun γ => Classical.choose_spec (hΓ_le γ.2)
    have hcoordW_eq : ∀ (γ : diffGroup (F : Set (Fin d → ℝ))) (n : ℤ × ℤ × ℤ × ℤ),
        to_w n = γ.1 → coordW γ = n :=
      fun γ n hn => hto_w_inj ((hcoordW_spec γ).trans hn.symm)
    have hcoordW_add : ∀ γ₁ γ₂, coordW (γ₁ + γ₂) = coordW γ₁ + coordW γ₂ := by
      intro γ₁ γ₂
      apply hto_w_inj
      rw [hcoordW_spec, map_add, hcoordW_spec, hcoordW_spec]
      rfl
    have hcoordW_zero : coordW 0 = 0 :=
      hcoordW_eq 0 0 (map_zero to_w)
    let φ₃ : diffGroup (F : Set (Fin d → ℝ)) →+ ZMod 3 :=
      { toFun := fun γ =>
          ((coordW γ).1 : ZMod 3) + 2 * ((coordW γ).2.1 : ZMod 3) + ((coordW γ).2.2.2 : ZMod 3)
        map_zero' := by simp [hcoordW_zero]
        map_add' := fun γ₁ γ₂ => by
          simp only [hcoordW_add, Prod.fst_add, Prod.snd_add, Int.cast_add]
          ring }
    let α : (Fin d → ℝ) → ZMod 3 := fun x =>
      if h : x - (a₁ + y₀) ∈ diffGroup (F : Set (Fin d → ℝ)) then φ₃ ⟨x - (a₁ + y₀), h⟩ else 0
    have hα_eval : ∀ (f y : Fin d → ℝ), f ∈ F → ∀ (hy : y ∈ Y₀)
        (hf : f - a₁ ∈ diffGroup (F : Set (Fin d → ℝ))),
        α (f + y) = φ₃ ⟨f - a₁, hf⟩ + φ₃ ⟨y - y₀, hy₀ y hy⟩ := by
      intro f y _ hy hf
      have hxy : (f + y) - (a₁ + y₀) ∈ diffGroup (F : Set (Fin d → ℝ)) := by
        have heq : (f + y) - (a₁ + y₀) = (f - a₁) + (y - y₀) := by abel
        rw [heq]
        exact (diffGroup (F : Set (Fin d → ℝ))).add_mem hf (hy₀ y hy)
      simp only [α, dif_pos hxy]
      have hsub : (⟨(f + y) - (a₁ + y₀), hxy⟩ : diffGroup (F : Set (Fin d → ℝ))) =
          ⟨f - a₁, hf⟩ + ⟨y - y₀, hy₀ y hy⟩ :=
        Subtype.ext (by show (f + y) - (a₁ + y₀) = (f - a₁) + (y - y₀); abel)
      rw [hsub, map_add]
    have hfa₁ : a₁ - a₁ ∈ diffGroup (F : Set (Fin d → ℝ)) :=
      AddSubgroup.subset_closure ⟨a₁, ha₁F, a₁, ha₁F, rfl⟩
    have hfa₂ : a₂ - a₁ ∈ diffGroup (F : Set (Fin d → ℝ)) :=
      AddSubgroup.subset_closure ⟨a₂, ha₂F, a₁, ha₁F, rfl⟩
    have hfa₃ : a₃ - a₁ ∈ diffGroup (F : Set (Fin d → ℝ)) :=
      AddSubgroup.subset_closure ⟨a₃, ha₃F, a₁, ha₁F, rfl⟩
    have hfb₁ : b₁ - a₁ ∈ diffGroup (F : Set (Fin d → ℝ)) :=
      AddSubgroup.subset_closure ⟨b₁, hb₁F, a₁, ha₁F, rfl⟩
    have hfb₂ : b₂ - a₁ ∈ diffGroup (F : Set (Fin d → ℝ)) :=
      AddSubgroup.subset_closure ⟨b₂, hb₂F, a₁, ha₁F, rfl⟩
    have hfb₃ : b₃ - a₁ ∈ diffGroup (F : Set (Fin d → ℝ)) :=
      AddSubgroup.subset_closure ⟨b₃, hb₃F, a₁, ha₁F, rfl⟩
    have hφ_a₁ : φ₃ ⟨a₁ - a₁, hfa₁⟩ = 0 := by
      have h0 : (⟨a₁ - a₁, hfa₁⟩ : diffGroup (F : Set (Fin d → ℝ))) = 0 := Subtype.ext (sub_self a₁)
      rw [h0, map_zero]
    have hφ_b₁ : φ₃ ⟨b₁ - a₁, hfb₁⟩ = 0 := by
      have hc := hcoordW_eq ⟨b₁ - a₁, hfb₁⟩ (0, 0, 1, 0) (by simp [to_w])
      simp [φ₃, hc]
    have hφ_a₂ : φ₃ ⟨a₂ - a₁, hfa₂⟩ = 1 := by
      have hc := hcoordW_eq ⟨a₂ - a₁, hfa₂⟩ (1, 0, 0, 0) (by simp [to_w])
      simp [φ₃, hc]
    have hφ_b₂ : φ₃ ⟨b₂ - a₁, hfb₂⟩ = 1 := by
      have hc := hcoordW_eq ⟨b₂ - a₁, hfb₂⟩ (0, 0, 0, 1) (by simp [to_w])
      simp [φ₃, hc]
    have hφ_a₃ : φ₃ ⟨a₃ - a₁, hfa₃⟩ = 2 := by
      have hc := hcoordW_eq ⟨a₃ - a₁, hfa₃⟩ (0, 1, 0, 0) (by simp [to_w])
      simp [φ₃, hc]
    have hφ_b₃ : φ₃ ⟨b₃ - a₁, hfb₃⟩ = 2 := by
      have hc : coordW ⟨b₃ - a₁, hfb₃⟩ = (1, 1, -1, -1) := by
        apply hcoordW_eq
        simp only [to_w, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Int.cast_one, Int.cast_neg,
          one_smul, neg_smul]
        ext i
        have hi := congr_fun hbal i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hi ⊢
        linarith
      simp only [φ₃, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hc, Int.cast_one, Int.cast_neg]
      ring
    -- Step (2): 2-coloring β from no odd cycle in crossPairingGraph
    obtain ⟨β_sub, hβ_sub⟩ := exists_two_coloring_of_no_odd_cycle htest
    let β : (Fin d → ℝ) → ZMod 2 := fun x =>
      if h : x ∈ F + Y₀ then β_sub ⟨x, h⟩ else 0
    apply paired_coloring_bound hY₀ hrefl hZ α β
    intro y hy
    have hα_a₁ : α (a₁ + y) = 0 + φ₃ ⟨y - y₀, hy₀ y hy⟩ := by
      rw [hα_eval a₁ y ha₁F hy hfa₁, hφ_a₁]
    have hα_b₁ : α (b₁ + y) = 0 + φ₃ ⟨y - y₀, hy₀ y hy⟩ := by
      rw [hα_eval b₁ y hb₁F hy hfb₁, hφ_b₁]
    have hα_a₂ : α (a₂ + y) = 1 + φ₃ ⟨y - y₀, hy₀ y hy⟩ := by
      rw [hα_eval a₂ y ha₂F hy hfa₂, hφ_a₂]
    have hα_b₂ : α (b₂ + y) = 1 + φ₃ ⟨y - y₀, hy₀ y hy⟩ := by
      rw [hα_eval b₂ y hb₂F hy hfb₂, hφ_b₂]
    have hα_a₃ : α (a₃ + y) = 2 + φ₃ ⟨y - y₀, hy₀ y hy⟩ := by
      rw [hα_eval a₃ y ha₃F hy hfa₃, hφ_a₃]
    have hα_b₃ : α (b₃ + y) = 2 + φ₃ ⟨y - y₀, hy₀ y hy⟩ := by
      rw [hα_eval b₃ y hb₃F hy hfb₃, hφ_b₃]
    have hβ_1 : β (a₁ + y) ≠ β (b₁ + y) := by
      have hm1 : a₁ + y ∈ F + Y₀ := Finset.add_mem_add ha₁F hy
      have hm2 : b₁ + y ∈ F + Y₀ := Finset.add_mem_add hb₁F hy
      simp only [β, dif_pos hm1, dif_pos hm2]
      apply hβ_sub
      refine ⟨fun h => ha₁b₁ (add_right_cancel (congrArg Subtype.val h)),
        y, hy, Or.inl ⟨add_comm a₁ y, add_comm b₁ y⟩⟩
    have hβ_2 : β (a₂ + y) ≠ β (b₂ + y) := by
      have hm1 : a₂ + y ∈ F + Y₀ := Finset.add_mem_add ha₂F hy
      have hm2 : b₂ + y ∈ F + Y₀ := Finset.add_mem_add hb₂F hy
      simp only [β, dif_pos hm1, dif_pos hm2]
      apply hβ_sub
      refine ⟨fun h => ha₂b₂ (add_right_cancel (congrArg Subtype.val h)),
        y, hy, Or.inr (Or.inr (Or.inl ⟨add_comm a₂ y, add_comm b₂ y⟩))⟩
    have hβ_3 : β (a₃ + y) ≠ β (b₃ + y) := by
      have hm1 : a₃ + y ∈ F + Y₀ := Finset.add_mem_add ha₃F hy
      have hm2 : b₃ + y ∈ F + Y₀ := Finset.add_mem_add hb₃F hy
      simp only [β, dif_pos hm1, dif_pos hm2]
      apply hβ_sub
      refine ⟨fun h => ha₃b₃ (add_right_cancel (congrArg Subtype.val h)),
        y, hy, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨add_comm a₃ y, add_comm b₃ y⟩))))⟩
    exact paired_coloring_surj ha₁F hb₁F ha₂F hb₂F ha₃F hb₃F
      (hα_a₁.trans hα_b₁.symm)
      (hα_a₂.trans hα_b₂.symm)
      (hα_a₃.trans hα_b₃.symm)
      (by rw [hα_a₁, hα_a₂]; intro h; exact (by decide : (0 : ZMod 3) ≠ 1) (add_right_cancel h))
      (by rw [hα_a₁, hα_a₃]; intro h; exact (by decide : (0 : ZMod 3) ≠ 2) (add_right_cancel h))
      (by rw [hα_a₂, hα_a₃]; intro h; exact (by decide : (1 : ZMod 3) ≠ 2) (add_right_cancel h))
      hβ_1 hβ_2 hβ_3
  · -- Part 2: Quotient condition implies PassesCrossPairingTest
    dsimp only
    intro hquot
    let L : AddSubgroup (Fin d → ℝ) :=
      AddSubgroup.closure ({a₁ - b₁, a₂ - b₂, a₃ - b₃} : Set (Fin d → ℝ))
    let v₁ : Fin d → ℝ := a₁ - b₁
    let v₂ : Fin d → ℝ := a₂ - b₂
    let v₃ : Fin d → ℝ := a₃ - b₃
    have hv₁ : v₁ ∈ L := AddSubgroup.subset_closure (by simp [v₁])
    have hv₂ : v₂ ∈ L := AddSubgroup.subset_closure (by simp [v₂])
    have hv₃ : v₃ ∈ L := AddSubgroup.subset_closure (by simp [v₃])
    let to_v : ℤ × ℤ →+ (Fin d → ℝ) :=
      { toFun := fun p => (p.1 : ℝ) • v₁ + (p.2 : ℝ) • v₂
        map_zero' := by simp
        map_add' := fun a b => by
          simp only [Prod.fst_add, Prod.snd_add, Int.cast_add, add_smul]
          abel }
    have hto_v_inj : Function.Injective to_v := by
      intro a b h
      have hdiff : ((a.2 - b.2 : ℤ) : ℝ) • (a₂ - a₁) + (0 : ℝ) • (a₃ - a₁) +
          (-((a.1 - b.1 : ℤ) : ℝ)) • (b₁ - a₁) + (-((a.2 - b.2 : ℤ) : ℝ)) • (b₂ - a₁) = 0 := by
        ext i
        have hi := congr_fun h i
        simp only [to_v, v₁, v₂, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Int.cast_sub, zero_mul] at hi ⊢
        calc ((a.2 : ℝ) - (b.2 : ℝ)) * (a₂ i - a₁ i) + 0 +
              -((a.1 : ℝ) - (b.1 : ℝ)) * (b₁ i - a₁ i) +
              -((a.2 : ℝ) - (b.2 : ℝ)) * (b₂ i - a₁ i)
            = ((a.1 : ℝ) * (a₁ i - b₁ i) + (a.2 : ℝ) * (a₂ i - b₂ i)) -
              ((b.1 : ℝ) * (a₁ i - b₁ i) + (b.2 : ℝ) * (a₂ i - b₂ i)) := by ring
          _ = 0 := sub_eq_zero.mpr hi
      obtain ⟨h2, _, h1, _⟩ := four_vecs_indep hspan4 hdiff
      have h1' : ((a.1 - b.1 : ℤ) : ℝ) = 0 := by linarith
      exact Prod.ext (sub_eq_zero.mp (Int.cast_eq_zero.mp h1'))
        (sub_eq_zero.mp (Int.cast_eq_zero.mp h2))
    have hL_le : L ≤ to_v.range := by
      rw [AddSubgroup.closure_le]
      rintro x (rfl | rfl | rfl)
      · exact ⟨(1, 0), by simp [to_v, v₁]⟩
      · exact ⟨(0, 1), by simp [to_v, v₂]⟩
      · refine ⟨(-1, -1), ?_⟩
        simp only [to_v, v₁, v₂, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Int.cast_neg, Int.cast_one,
          neg_smul, one_smul]
        ext i
        have hi := congr_fun hbal i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hi ⊢
        linarith
    let coordL : L → ℤ × ℤ := fun x => Classical.choose (hL_le x.2)
    have hcoordL_spec : ∀ x, to_v (coordL x) = x.1 := fun x => Classical.choose_spec (hL_le x.2)
    have hcoordL_eq : ∀ (x : L) (p : ℤ × ℤ), to_v p = x.1 → coordL x = p :=
      fun x p hp => hto_v_inj ((hcoordL_spec x).trans hp.symm)
    have hcoordL_add : ∀ x y, coordL (x + y) = coordL x + coordL y := by
      intro x y
      apply hto_v_inj
      rw [hcoordL_spec, map_add, hcoordL_spec, hcoordL_spec]
      rfl
    have hcoordL_zero : coordL 0 = 0 := hcoordL_eq 0 0 (map_zero to_v)
    have hcv₁ : coordL ⟨v₁, hv₁⟩ = (1, 0) := hcoordL_eq _ (1, 0) (by simp [to_v])
    have hcv₂ : coordL ⟨v₂, hv₂⟩ = (0, 1) := hcoordL_eq _ (0, 1) (by simp [to_v])
    have hcv₃ : coordL ⟨v₃, hv₃⟩ = (-1, -1) := by
      apply hcoordL_eq
      simp only [to_v, v₁, v₂, v₃, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Int.cast_neg,
        Int.cast_one, neg_smul, one_smul]
      ext i
      have hi := congr_fun hbal i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hi ⊢
      linarith
    let p₁ : L →+ ZMod 2 :=
      { toFun := fun x => ((coordL x).2 : ZMod 2)
        map_zero' := by simp [hcoordL_zero]
        map_add' := fun x y => by simp [hcoordL_add] }
    let p₂ : L →+ ZMod 2 :=
      { toFun := fun x => ((coordL x).1 : ZMod 2)
        map_zero' := by simp [hcoordL_zero]
        map_add' := fun x y => by simp [hcoordL_add] }
    let p₃ : L →+ ZMod 2 :=
      { toFun := fun x => ((coordL x).1 : ZMod 2) + ((coordL x).2 : ZMod 2)
        map_zero' := by simp [hcoordL_zero]
        map_add' := fun x y => by simp only [hcoordL_add, Prod.fst_add, Prod.snd_add, Int.cast_add]; ring }
    have hp₁_v₂ : p₁ ⟨v₂, hv₂⟩ = 1 := by simp [p₁, hcv₂]
    have hp₁_v₃ : p₁ ⟨v₃, hv₃⟩ = 1 := by
      simp only [p₁, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hcv₃, Int.cast_neg, Int.cast_one]
      decide
    have hp₂_v₁ : p₂ ⟨v₁, hv₁⟩ = 1 := by simp [p₂, hcv₁]
    have hp₂_v₃ : p₂ ⟨v₃, hv₃⟩ = 1 := by
      simp only [p₂, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hcv₃, Int.cast_neg, Int.cast_one]
      decide
    have hp₃_v₁ : p₃ ⟨v₁, hv₁⟩ = 1 := by simp [p₃, hcv₁]
    have hp₃_v₂ : p₃ ⟨v₂, hv₂⟩ = 1 := by simp [p₃, hcv₂]
    obtain ⟨q, hq_mem, hq_eq⟩ := exists_coset_rep L
    let P₁ : (Fin d → ℝ) → Prop := fun r => ∃ y ∈ Y₀, y - (r - a₁) ∈ L
    let P₂ : (Fin d → ℝ) → Prop := fun r => ∃ y ∈ Y₀, y - (r - a₂) ∈ L
    let P₃ : (Fin d → ℝ) → Prop := fun r => ∃ y ∈ Y₀, y - (r - a₃) ∈ L
    let par : (Fin d → ℝ) → (L →+ ZMod 2) := fun r =>
      if ¬ P₁ r then p₁ else if ¬ P₂ r then p₂ else p₃
    let β : (F + Y₀) → ZMod 2 := fun x => par (q x.1) ⟨x.1 - q x.1, hq_mem x.1⟩
    have hflip : ∀ (x w : F + Y₀) (dv : Fin d → ℝ) (hdv : dv ∈ L),
        x.1 - w.1 = dv → par (q x.1) ⟨dv, hdv⟩ = 1 → β x ≠ β w := by
      intro x w dv hdv hdiff hpar
      have hqxw : q x.1 = q w.1 := hq_eq x.1 w.1 (hdiff.symm ▸ hdv)
      have hsub : (⟨x.1 - q x.1, hq_mem x.1⟩ : L) =
          ⟨w.1 - q w.1, hq_mem w.1⟩ + ⟨dv, hdv⟩ := by
        apply Subtype.ext
        change x.1 - q x.1 = (w.1 - q w.1) + dv
        rw [← hqxw, ← hdiff]
        abel
      change par (q x.1) ⟨x.1 - q x.1, hq_mem x.1⟩ ≠ par (q w.1) ⟨w.1 - q w.1, hq_mem w.1⟩
      rw [hsub, map_add, hpar, hqxw]
      exact zmod2_add_one_ne _
    have hpar₁ : ∀ (x : F + Y₀) (y : Fin d → ℝ), y ∈ Y₀ → x.1 = y + a₁ →
        par (q x.1) ⟨v₁, hv₁⟩ = 1 := by
      intro x y hy hx
      have hP1 : P₁ (q x.1) := by
        refine ⟨y, hy, ?_⟩
        have heq : y - (q x.1 - a₁) = x.1 - q x.1 := by rw [hx]; abel
        rw [heq]
        exact hq_mem x.1
      simp only [par, if_neg (not_not.mpr hP1)]
      by_cases hP2 : ¬ P₂ (q x.1)
      · rw [if_pos hP2]; exact hp₂_v₁
      · rw [if_neg hP2]; exact hp₃_v₁
    have hpar₂ : ∀ (x : F + Y₀) (y : Fin d → ℝ), y ∈ Y₀ → x.1 = y + a₂ →
        par (q x.1) ⟨v₂, hv₂⟩ = 1 := by
      intro x y hy hx
      have hP2 : P₂ (q x.1) := by
        refine ⟨y, hy, ?_⟩
        have heq : y - (q x.1 - a₂) = x.1 - q x.1 := by rw [hx]; abel
        rw [heq]
        exact hq_mem x.1
      simp only [par]
      by_cases hP1 : ¬ P₁ (q x.1)
      · rw [if_pos hP1]; exact hp₁_v₂
      · rw [if_neg hP1, if_neg (not_not.mpr hP2)]; exact hp₃_v₂
    have hpar₃ : ∀ (x : F + Y₀) (y : Fin d → ℝ), y ∈ Y₀ → x.1 = y + a₃ →
        par (q x.1) ⟨v₃, hv₃⟩ = 1 := by
      intro x y hy hx
      have hP3 : P₃ (q x.1) := by
        refine ⟨y, hy, ?_⟩
        have heq : y - (q x.1 - a₃) = x.1 - q x.1 := by rw [hx]; abel
        rw [heq]
        exact hq_mem x.1
      simp only [par]
      by_cases hP1 : ¬ P₁ (q x.1)
      · rw [if_pos hP1]; exact hp₁_v₃
      · rw [if_neg hP1]
        by_cases hP2 : ¬ P₂ (q x.1)
        · rw [if_pos hP2]; exact hp₂_v₃
        · exact absurd ⟨q x.1, not_not.mp hP1, not_not.mp hP2, hP3⟩ hquot
    apply no_odd_cycle_of_two_coloring β
    rintro x w ⟨_, y, hy, hcase⟩
    rcases hcase with ⟨hx, hw⟩ | ⟨hx, hw⟩ | ⟨hx, hw⟩ | ⟨hx, hw⟩ | ⟨hx, hw⟩ | ⟨hx, hw⟩
    · exact hflip x w v₁ hv₁ (by rw [hx, hw]; show (y + a₁) - (y + b₁) = a₁ - b₁; abel)
        (hpar₁ x y hy hx)
    · exact (hflip w x v₁ hv₁ (by rw [hx, hw]; show (y + a₁) - (y + b₁) = a₁ - b₁; abel)
        (hpar₁ w y hy hw)).symm
    · exact hflip x w v₂ hv₂ (by rw [hx, hw]; show (y + a₂) - (y + b₂) = a₂ - b₂; abel)
        (hpar₂ x y hy hx)
    · exact (hflip w x v₂ hv₂ (by rw [hx, hw]; show (y + a₂) - (y + b₂) = a₂ - b₂; abel)
        (hpar₂ w y hy hw)).symm
    · exact hflip x w v₃ hv₃ (by rw [hx, hw]; show (y + a₃) - (y + b₃) = a₃ - b₃; abel)
        (hpar₃ x y hy hx)
    · exact (hflip w x v₃ hv₃ (by rw [hx, hw]; show (y + a₃) - (y + b₃) = a₃ - b₃; abel)
        (hpar₃ w y hy hw)).symm

/-- **Theorem 6.2(b):** Nine single-cross pairing tests. -/
theorem theorem_6_2_b_proof {d : ℕ} (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {Y₀ F : Finset (Fin d → ℝ)}
    {a₁ a₂ a₃ b₁ b₂ b₃ : Fin d → ℝ}
    (hY₀ : (Y₀ : Set (Fin d → ℝ)) ⊆ frontier K)
    (hF : (F : Set (Fin d → ℝ)) ⊆ interior K)
    (hcard : F.card = 6) (hdim : affineDim (F : Set (Fin d → ℝ)) = 4)
    (hFeq : F = {a₁, a₂, a₃, b₁, b₂, b₃}) (hbal : a₁ + a₂ + a₃ = b₁ + b₂ + b₃)
    (hrefl : SatisfiesReflection K F)
    (htest : PassesSingleCrossTest a₁ a₂ a₃ b₁ b₂ b₃ F Y₀) :
    ∀ Z : Finset (Fin d → ℝ), Z ⊆ Y₀ →
      6 * minLights K (Z : Set (Fin d → ℝ)) ≤ (F + Z).card := by
  intro Z hZ
  have hspan4 := four_vecs_span_finrank hdim hFeq hbal
  have ha₁F : a₁ ∈ F := by rw [hFeq]; simp
  have ha₂F : a₂ ∈ F := by rw [hFeq]; simp
  have ha₃F : a₃ ∈ F := by rw [hFeq]; simp
  have hb₁F : b₁ ∈ F := by rw [hFeq]; simp
  have hb₂F : b₂ ∈ F := by rw [hFeq]; simp
  have hb₃F : b₃ ∈ F := by rw [hFeq]; simp
  -- Step (2): 2-coloring β on cosets of L = ⟨a₁ - a₂, b₁ - b₂, a₃ - b₃⟩
  let u₁ : Fin d → ℝ := a₁ - a₂
  let u₂ : Fin d → ℝ := b₁ - b₂
  let u₃ : Fin d → ℝ := a₃ - b₃
  let L : AddSubgroup (Fin d → ℝ) := AddSubgroup.closure ({u₁, u₂, u₃} : Set (Fin d → ℝ))
  have hu₁L : u₁ ∈ L := AddSubgroup.subset_closure (by simp [u₁])
  have hu₂L : u₂ ∈ L := AddSubgroup.subset_closure (by simp [u₂])
  have hu₃L : u₃ ∈ L := AddSubgroup.subset_closure (by simp [u₃])
  let to_u : ℤ × ℤ × ℤ →+ (Fin d → ℝ) :=
    { toFun := fun n => (n.1 : ℝ) • u₁ + (n.2.1 : ℝ) • u₂ + (n.2.2 : ℝ) • u₃
      map_zero' := by simp
      map_add' := fun a b => by
        simp only [Prod.fst_add, Prod.snd_add, Int.cast_add, add_smul]
        abel }
  have hto_u_inj : Function.Injective to_u := by
    intro a b h
    have hdiff : (-((a.1 - b.1 : ℤ) : ℝ) - ((a.2.2 - b.2.2 : ℤ) : ℝ)) • (a₂ - a₁) +
        (0 : ℝ) • (a₃ - a₁) +
        (((a.2.1 - b.2.1 : ℤ) : ℝ) + ((a.2.2 - b.2.2 : ℤ) : ℝ)) • (b₁ - a₁) +
        (-((a.2.1 - b.2.1 : ℤ) : ℝ) + ((a.2.2 - b.2.2 : ℤ) : ℝ)) • (b₂ - a₁) = 0 := by
      ext i
      have hi := congr_fun h i
      have hbi := congr_fun hbal i
      simp only [to_u, u₁, u₂, u₃, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Int.cast_sub, zero_mul] at hi hbi ⊢
      have ha3b3 : a₃ i - b₃ i = b₁ i + b₂ i - a₁ i - a₂ i := by linarith
      rw [ha3b3] at hi
      calc (-((a.1 : ℝ) - (b.1 : ℝ)) - ((a.2.2 : ℝ) - (b.2.2 : ℝ))) * (a₂ i - a₁ i) + 0 +
            (((a.2.1 : ℝ) - (b.2.1 : ℝ)) + ((a.2.2 : ℝ) - (b.2.2 : ℝ))) * (b₁ i - a₁ i) +
            (-((a.2.1 : ℝ) - (b.2.1 : ℝ)) + ((a.2.2 : ℝ) - (b.2.2 : ℝ))) * (b₂ i - a₁ i)
          = ((a.1 : ℝ) * (a₁ i - a₂ i) + (a.2.1 : ℝ) * (b₁ i - b₂ i) +
              (a.2.2 : ℝ) * (b₁ i + b₂ i - a₁ i - a₂ i)) -
            ((b.1 : ℝ) * (a₁ i - a₂ i) + (b.2.1 : ℝ) * (b₁ i - b₂ i) +
              (b.2.2 : ℝ) * (b₁ i + b₂ i - a₁ i - a₂ i)) := by ring
        _ = 0 := sub_eq_zero.mpr hi
    obtain ⟨h1, _, h2, h3⟩ := four_vecs_indep hspan4 hdiff
    have hd₃ : ((a.2.2 - b.2.2 : ℤ) : ℝ) = 0 := by linarith
    have hd₂ : ((a.2.1 - b.2.1 : ℤ) : ℝ) = 0 := by linarith
    have hd₁ : ((a.1 - b.1 : ℤ) : ℝ) = 0 := by linarith
    exact Prod.ext (sub_eq_zero.mp (Int.cast_eq_zero.mp hd₁))
      (Prod.ext (sub_eq_zero.mp (Int.cast_eq_zero.mp hd₂))
        (sub_eq_zero.mp (Int.cast_eq_zero.mp hd₃)))
  have hL_le : L ≤ to_u.range := by
    rw [AddSubgroup.closure_le]
    rintro x (rfl | rfl | rfl)
    · exact ⟨(1, 0, 0), by simp [to_u]⟩
    · exact ⟨(0, 1, 0), by simp [to_u]⟩
    · exact ⟨(0, 0, 1), by simp [to_u]⟩
  let coordU : L → ℤ × ℤ × ℤ := fun x => Classical.choose (hL_le x.2)
  have hcoordU_spec : ∀ x, to_u (coordU x) = x.1 := fun x => Classical.choose_spec (hL_le x.2)
  have hcoordU_eq : ∀ (x : L) (n : ℤ × ℤ × ℤ), to_u n = x.1 → coordU x = n :=
    fun x n hn => hto_u_inj ((hcoordU_spec x).trans hn.symm)
  have hcoordU_add : ∀ x y, coordU (x + y) = coordU x + coordU y := by
    intro x y
    apply hto_u_inj
    rw [hcoordU_spec, map_add, hcoordU_spec, hcoordU_spec]
    rfl
  have hcoordU_zero : coordU 0 = 0 := hcoordU_eq 0 0 (map_zero to_u)
  let pL : L →+ ZMod 2 :=
    { toFun := fun x =>
        ((coordU x).1 : ZMod 2) + ((coordU x).2.1 : ZMod 2) + ((coordU x).2.2 : ZMod 2)
      map_zero' := by simp [hcoordU_zero]
      map_add' := fun x y => by
        simp only [hcoordU_add, Prod.fst_add, Prod.snd_add, Int.cast_add]
        ring }
  have hpL_u₁ : pL ⟨u₁, hu₁L⟩ = 1 := by
    have hc := hcoordU_eq ⟨u₁, hu₁L⟩ (1, 0, 0) (by simp [to_u])
    simp [pL, hc]
  have hpL_u₂ : pL ⟨u₂, hu₂L⟩ = 1 := by
    have hc := hcoordU_eq ⟨u₂, hu₂L⟩ (0, 1, 0) (by simp [to_u])
    simp [pL, hc]
  have hpL_u₃ : pL ⟨u₃, hu₃L⟩ = 1 := by
    have hc := hcoordU_eq ⟨u₃, hu₃L⟩ (0, 0, 1) (by simp [to_u])
    simp [pL, hc]
  obtain ⟨q, hq_mem, hq_eq⟩ := exists_coset_rep L
  let β : (Fin d → ℝ) → ZMod 2 := fun x => pL ⟨x - q x, hq_mem x⟩
  have hβ_flip : ∀ (x w dv : Fin d → ℝ) (hdv : dv ∈ L),
      x - w = dv → pL ⟨dv, hdv⟩ = 1 → β x ≠ β w := by
    intro x w dv hdv hdiff hp
    have hqxw : q x = q w := hq_eq x w (hdiff.symm ▸ hdv)
    have hsub : (⟨x - q x, hq_mem x⟩ : L) = ⟨w - q w, hq_mem w⟩ + ⟨dv, hdv⟩ := by
      apply Subtype.ext
      change x - q x = (w - q w) + dv
      rw [← hqxw, ← hdiff]
      abel
    change pL ⟨x - q x, hq_mem x⟩ ≠ pL ⟨w - q w, hq_mem w⟩
    rw [hsub, map_add, hp]
    exact zmod2_add_one_ne _
  -- Step (1): Construct ψ : diffGroup F →+ ℤ × ZMod 2 with ker ψ = L internally
  -- from affineDim F = 4 and a₁ + a₂ + a₃ = b₁ + b₂ + b₃, then build α.
  let to_f : ℤ × ℤ × ℤ × ℤ →+ (Fin d → ℝ) :=
    { toFun := fun n =>
        (n.1 : ℝ) • (a₂ - a₁) + (n.2.1 : ℝ) • (a₃ - a₁) +
        (n.2.2.1 : ℝ) • (b₁ - a₁) + (n.2.2.2 : ℝ) • (b₂ - a₁)
      map_zero' := by simp
      map_add' := fun x y => by
        simp only [Prod.fst_add, Prod.snd_add, Int.cast_add, add_smul]
        abel }
  have hto_f_inj : Function.Injective to_f := by
    intro x y h
    have hdiff : ((x.1 - y.1 : ℤ) : ℝ) • (a₂ - a₁) +
        ((x.2.1 - y.2.1 : ℤ) : ℝ) • (a₃ - a₁) +
        ((x.2.2.1 - y.2.2.1 : ℤ) : ℝ) • (b₁ - a₁) +
        ((x.2.2.2 - y.2.2.2 : ℤ) : ℝ) • (b₂ - a₁) = 0 := by
      ext i
      have hi := congr_fun h i
      simp only [to_f, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Int.cast_sub] at hi ⊢
      linarith
    obtain ⟨h1, h2, h3, h4⟩ := four_vecs_indep hspan4 hdiff
    exact Prod.ext (sub_eq_zero.mp (Int.cast_eq_zero.mp h1))
      (Prod.ext (sub_eq_zero.mp (Int.cast_eq_zero.mp h2))
        (Prod.ext (sub_eq_zero.mp (Int.cast_eq_zero.mp h3))
          (sub_eq_zero.mp (Int.cast_eq_zero.mp h4))))
  have hmem_to_f : ∀ x ∈ F, x - a₁ ∈ to_f.range := by
    intro x hx
    rw [hFeq] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨(0, 0, 0, 0), by simp [to_f]⟩
    · exact ⟨(1, 0, 0, 0), by simp [to_f]⟩
    · exact ⟨(0, 1, 0, 0), by simp [to_f]⟩
    · exact ⟨(0, 0, 1, 0), by simp [to_f]⟩
    · exact ⟨(0, 0, 0, 1), by simp [to_f]⟩
    · refine ⟨(1, 1, -1, -1), ?_⟩
      ext i
      have hbi := congr_fun hbal i
      simp only [to_f, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, Int.cast_one, Int.cast_neg] at hbi ⊢
      linarith
  have hΓ_le : diffGroup (F : Set (Fin d → ℝ)) ≤ to_f.range := by
    rw [diffGroup, AddSubgroup.closure_le]
    rintro z ⟨x, hx, y, hy, rfl⟩
    have hx' := hmem_to_f x hx
    have hy' := hmem_to_f y hy
    have hsub : x - y = (x - a₁) - (y - a₁) := by abel
    rw [hsub]
    exact to_f.range.sub_mem hx' hy'
  let coordF : diffGroup (F : Set (Fin d → ℝ)) → ℤ × ℤ × ℤ × ℤ :=
    fun x => Classical.choose (hΓ_le x.2)
  have hcoordF_spec : ∀ x, to_f (coordF x) = x.1 := fun x => Classical.choose_spec (hΓ_le x.2)
  have hcoordF_eq : ∀ (x : diffGroup (F : Set (Fin d → ℝ))) (n : ℤ × ℤ × ℤ × ℤ),
      to_f n = x.1 → coordF x = n :=
    fun x n hn => hto_f_inj ((hcoordF_spec x).trans hn.symm)
  have hcoordF_add : ∀ x y, coordF (x + y) = coordF x + coordF y := by
    intro x y
    apply hto_f_inj
    rw [hcoordF_spec, map_add, hcoordF_spec, hcoordF_spec]
    rfl
  have hcoordF_zero : coordF 0 = 0 := hcoordF_eq 0 0 (map_zero to_f)
  let ψ : diffGroup (F : Set (Fin d → ℝ)) →+ ℤ × ZMod 2 :=
    { toFun := fun x =>
        ((coordF x).2.1, ((coordF x).2.2.1 : ZMod 2) + ((coordF x).2.2.2 : ZMod 2))
      map_zero' := by simp [hcoordF_zero]
      map_add' := fun x y => by
        ext
        · simp [hcoordF_add]
        · simp only [hcoordF_add, Prod.fst_add, Prod.snd_add, Int.cast_add]; ring }
  have hψ_a₂ : ∀ h : a₂ - a₁ ∈ diffGroup (F : Set (Fin d → ℝ)), ψ ⟨a₂ - a₁, h⟩ = (0, 0) := by
    intro h
    have hc := hcoordF_eq ⟨a₂ - a₁, h⟩ (1, 0, 0, 0) (by simp [to_f])
    simp [ψ, hc]
  have hψ_b₁ : ∀ h : b₁ - a₁ ∈ diffGroup (F : Set (Fin d → ℝ)), ψ ⟨b₁ - a₁, h⟩ = (0, 1) := by
    intro h
    have hc := hcoordF_eq ⟨b₁ - a₁, h⟩ (0, 0, 1, 0) (by simp [to_f])
    simp [ψ, hc]
  have hψ_b₂ : ∀ h : b₂ - a₁ ∈ diffGroup (F : Set (Fin d → ℝ)), ψ ⟨b₂ - a₁, h⟩ = (0, 1) := by
    intro h
    have hc := hcoordF_eq ⟨b₂ - a₁, h⟩ (0, 0, 0, 1) (by simp [to_f])
    simp [ψ, hc]
  have hψ_a₃ : ∀ h : a₃ - a₁ ∈ diffGroup (F : Set (Fin d → ℝ)), ψ ⟨a₃ - a₁, h⟩ = (1, 0) := by
    intro h
    have hc := hcoordF_eq ⟨a₃ - a₁, h⟩ (0, 1, 0, 0) (by simp [to_f])
    ext <;> simp [ψ, hc]
  have hψ_b₃ : ∀ h : b₃ - a₁ ∈ diffGroup (F : Set (Fin d → ℝ)), ψ ⟨b₃ - a₁, h⟩ = (1, 0) := by
    intro h
    have hc := hcoordF_eq ⟨b₃ - a₁, h⟩ (1, 1, -1, -1) (by
      ext i
      have hbi := congr_fun hbal i
      simp only [to_f, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, Int.cast_one, Int.cast_neg] at hbi ⊢
      linarith)
    ext
    · simp [ψ, hc]
    · simp [ψ, hc]; decide
  have hψ_ker : ∀ γ : diffGroup (F : Set (Fin d → ℝ)), ψ γ = 0 → γ.1 ∈ L := by
    intro γ h0
    set c := coordF γ with hc_def
    have hc2 : c.2.1 = 0 := by simpa [ψ, hc_def] using congrArg Prod.fst h0
    have hpar : ((c.2.2.1 + c.2.2.2 : ℤ) : ZMod 2) = 0 := by
      have h2 := congrArg Prod.snd h0
      simpa [ψ, hc_def, Int.cast_add] using h2
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hpar
    obtain ⟨k, hk⟩ := hpar
    have hmem_L : (-c.1 - k) • u₁ + (c.2.2.1 - k) • u₂ + k • u₃ ∈ L :=
      L.add_mem (L.add_mem (L.zsmul_mem hu₁L _) (L.zsmul_mem hu₂L _)) (L.zsmul_mem hu₃L _)
    have heq_γ : γ.1 = (-c.1 - k) • u₁ + (c.2.2.1 - k) • u₂ + k • u₃ := by
      rw [← hcoordF_spec γ, ← hc_def]
      rw [← Int.cast_smul_eq_zsmul ℝ (-c.1 - k), ← Int.cast_smul_eq_zsmul ℝ (c.2.2.1 - k),
        ← Int.cast_smul_eq_zsmul ℝ k]
      ext i
      have hbi := congr_fun hbal i
      have hki : (c.2.2.1 : ℝ) + (c.2.2.2 : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hk
      simp only [to_f, u₁, u₂, u₃, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, hc2, Int.cast_zero, zero_mul, Int.cast_sub,
        Int.cast_neg] at hbi ⊢
      have ha3b3 : a₃ i - b₃ i = b₁ i + b₂ i - a₁ i - a₂ i := by linarith
      have hc4 : (c.2.2.2 : ℝ) = 2 * (k : ℝ) - (c.2.2.1 : ℝ) := by linarith
      rw [ha3b3, hc4]
      ring
    rwa [heq_γ]
  have hfa₃_pre : a₃ - a₁ ∈ diffGroup (F : Set (Fin d → ℝ)) :=
    AddSubgroup.subset_closure ⟨a₃, ha₃F, a₁, ha₁F, rfl⟩
  have hfb₁_pre : b₁ - a₁ ∈ diffGroup (F : Set (Fin d → ℝ)) :=
    AddSubgroup.subset_closure ⟨b₁, hb₁F, a₁, ha₁F, rfl⟩
  obtain ⟨y₀, hy₀, hforbid⟩ := htest
  let R : Finset (ℤ × ZMod 2) := Y₀.attach.image (fun y => ψ ⟨y.1 - y₀, hy₀ y.1 y.2⟩)
  have hψ_to_L0 : ∀ (y : Fin d → ℝ) (hy : y ∈ Y₀) (m : ℤ),
      ψ ⟨y - y₀, hy₀ y hy⟩ = (m, (0 : ZMod 2)) → (y - y₀) - m • (a₃ - a₁) ∈ L := by
    intro y hy m hm
    let g : diffGroup (F : Set (Fin d → ℝ)) :=
      ⟨y - y₀, hy₀ y hy⟩ - m • ⟨a₃ - a₁, hfa₃_pre⟩
    have hg0 : ψ g = 0 := by
      simp only [g, map_sub, map_zsmul, hm, hψ_a₃ hfa₃_pre]
      ext <;> simp
    exact hψ_ker g hg0
  have hψ_to_L1 : ∀ (y : Fin d → ℝ) (hy : y ∈ Y₀) (m : ℤ),
      ψ ⟨y - y₀, hy₀ y hy⟩ = (m, (1 : ZMod 2)) → (y - y₀) - (m • (a₃ - a₁) + (b₁ - a₁)) ∈ L := by
    intro y hy m hm
    let g : diffGroup (F : Set (Fin d → ℝ)) :=
      ⟨y - y₀, hy₀ y hy⟩ - (m • ⟨a₃ - a₁, hfa₃_pre⟩ + ⟨b₁ - a₁, hfb₁_pre⟩)
    have hg0 : ψ g = 0 := by
      simp only [g, map_sub, map_add, map_zsmul, hm, hψ_a₃ hfa₃_pre, hψ_b₁ hfb₁_pre]
      ext <;> simp
    exact hψ_ker g hg0
  have hR_forb : ∀ n : ℤ, (n, (0 : ZMod 2)) ∈ R → (n, (1 : ZMod 2)) ∈ R →
      (n + 1, (0 : ZMod 2)) ∉ R ∧ (n + 1, (1 : ZMod 2)) ∉ R := by
    intro n h0 h1
    obtain ⟨y₁, -, hy₁⟩ := Finset.mem_image.mp h0
    obtain ⟨y₂, -, hy₂⟩ := Finset.mem_image.mp h1
    refine ⟨?_, ?_⟩
    · intro h3
      obtain ⟨y₃, -, hy₃⟩ := Finset.mem_image.mp h3
      exact hforbid ⟨n, ⟨y₁.1, y₁.2, hψ_to_L0 y₁.1 y₁.2 n hy₁⟩,
        ⟨y₂.1, y₂.2, hψ_to_L1 y₂.1 y₂.2 n hy₂⟩,
        Or.inl ⟨y₃.1, y₃.2, hψ_to_L0 y₃.1 y₃.2 (n + 1) hy₃⟩⟩
    · intro h3
      obtain ⟨y₃, -, hy₃⟩ := Finset.mem_image.mp h3
      exact hforbid ⟨n, ⟨y₁.1, y₁.2, hψ_to_L0 y₁.1 y₁.2 n hy₁⟩,
        ⟨y₂.1, y₂.2, hψ_to_L1 y₂.1 y₂.2 n hy₂⟩,
        Or.inr ⟨y₃.1, y₃.2, hψ_to_L1 y₃.1 y₃.2 (n + 1) hy₃⟩⟩
  obtain ⟨γ, hγ⟩ := exists_level_coloring R hR_forb
  let α : (Fin d → ℝ) → ZMod 3 := fun x =>
    if h : x - (a₁ + y₀) ∈ diffGroup (F : Set (Fin d → ℝ)) then γ (ψ ⟨x - (a₁ + y₀), h⟩) else 0
  have hα_eval : ∀ (f y : Fin d → ℝ) (hy : y ∈ Y₀)
      (hf : f - a₁ ∈ diffGroup (F : Set (Fin d → ℝ))),
      α (f + y) = γ (ψ ⟨f - a₁, hf⟩ + ψ ⟨y - y₀, hy₀ y hy⟩) := by
    intro f y hy hf
    have hxy : (f + y) - (a₁ + y₀) ∈ diffGroup (F : Set (Fin d → ℝ)) := by
      have heq : (f + y) - (a₁ + y₀) = (f - a₁) + (y - y₀) := by abel
      rw [heq]
      exact (diffGroup (F : Set (Fin d → ℝ))).add_mem hf (hy₀ y hy)
    simp only [α, dif_pos hxy]
    have hsub : (⟨(f + y) - (a₁ + y₀), hxy⟩ : diffGroup (F : Set (Fin d → ℝ))) =
        ⟨f - a₁, hf⟩ + ⟨y - y₀, hy₀ y hy⟩ :=
      Subtype.ext (by show (f + y) - (a₁ + y₀) = (f - a₁) + (y - y₀); abel)
    rw [hsub, map_add]
  have hfa₁ : a₁ - a₁ ∈ diffGroup (F : Set (Fin d → ℝ)) :=
    AddSubgroup.subset_closure ⟨a₁, ha₁F, a₁, ha₁F, rfl⟩
  have hfa₂ : a₂ - a₁ ∈ diffGroup (F : Set (Fin d → ℝ)) :=
    AddSubgroup.subset_closure ⟨a₂, ha₂F, a₁, ha₁F, rfl⟩
  have hfa₃ : a₃ - a₁ ∈ diffGroup (F : Set (Fin d → ℝ)) :=
    AddSubgroup.subset_closure ⟨a₃, ha₃F, a₁, ha₁F, rfl⟩
  have hfb₁ : b₁ - a₁ ∈ diffGroup (F : Set (Fin d → ℝ)) :=
    AddSubgroup.subset_closure ⟨b₁, hb₁F, a₁, ha₁F, rfl⟩
  have hfb₂ : b₂ - a₁ ∈ diffGroup (F : Set (Fin d → ℝ)) :=
    AddSubgroup.subset_closure ⟨b₂, hb₂F, a₁, ha₁F, rfl⟩
  have hfb₃ : b₃ - a₁ ∈ diffGroup (F : Set (Fin d → ℝ)) :=
    AddSubgroup.subset_closure ⟨b₃, hb₃F, a₁, ha₁F, rfl⟩
  have hψ_a₁ : ψ ⟨a₁ - a₁, hfa₁⟩ = (0, 0) := by
    have h0 : (⟨a₁ - a₁, hfa₁⟩ : diffGroup (F : Set (Fin d → ℝ))) = 0 := Subtype.ext (sub_self a₁)
    rw [h0, map_zero]
    rfl
  apply paired_coloring_bound hY₀ hrefl hZ α β
  intro y hy
  let p : ℤ × ZMod 2 := ψ ⟨y - y₀, hy₀ y hy⟩
  have hpR : p ∈ R := Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩
  obtain ⟨hd₁, hd₂, hd₃⟩ := hγ p hpR
  have h0p : ((0 : ℤ), (0 : ZMod 2)) + p = (p.1, p.2) := by ext <;> simp
  have h1p : ((0 : ℤ), (1 : ZMod 2)) + p = (p.1, p.2 + 1) := by ext <;> simp [add_comm]
  have h2p : ((1 : ℤ), (0 : ZMod 2)) + p = (p.1 + 1, p.2) := by ext <;> simp [add_comm]
  have hα_a₁ : α (a₁ + y) = γ (p.1, p.2) := by
    rw [hα_eval a₁ y hy hfa₁, hψ_a₁, h0p]
  have hα_a₂ : α (a₂ + y) = γ (p.1, p.2) := by
    rw [hα_eval a₂ y hy hfa₂, hψ_a₂ hfa₂, h0p]
  have hα_b₁ : α (b₁ + y) = γ (p.1, p.2 + 1) := by
    rw [hα_eval b₁ y hy hfb₁, hψ_b₁ hfb₁, h1p]
  have hα_b₂ : α (b₂ + y) = γ (p.1, p.2 + 1) := by
    rw [hα_eval b₂ y hy hfb₂, hψ_b₂ hfb₂, h1p]
  have hα_a₃ : α (a₃ + y) = γ (p.1 + 1, p.2) := by
    rw [hα_eval a₃ y hy hfa₃, hψ_a₃ hfa₃, h2p]
  have hα_b₃ : α (b₃ + y) = γ (p.1 + 1, p.2) := by
    rw [hα_eval b₃ y hy hfb₃, hψ_b₃ hfb₃, h2p]
  exact paired_coloring_surj ha₁F ha₂F hb₁F hb₂F ha₃F hb₃F
    (hα_a₁.trans hα_a₂.symm)
    (hα_b₁.trans hα_b₂.symm)
    (hα_a₃.trans hα_b₃.symm)
    (by rw [hα_a₁, hα_b₁]; exact hd₁)
    (by rw [hα_a₁, hα_a₃]; exact hd₂)
    (by rw [hα_b₁, hα_a₃]; exact hd₃)
    (hβ_flip (a₁ + y) (a₂ + y) u₁ hu₁L (by show (a₁ + y) - (a₂ + y) = a₁ - a₂; abel) hpL_u₁)
    (hβ_flip (b₁ + y) (b₂ + y) u₂ hu₂L (by show (b₁ + y) - (b₂ + y) = b₁ - b₂; abel) hpL_u₂)
    (hβ_flip (a₃ + y) (b₃ + y) u₃ hu₃L (by show (a₃ + y) - (b₃ + y) = a₃ - b₃; abel) hpL_u₃)

/-- **Theorem 1.4(d)(ii):** Component-wise combination of the 15 tests. -/
theorem theorem_1_4_d_ii_proof {d : ℕ} (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {Y F : Finset (Fin d → ℝ)}
    (hY : (Y : Set (Fin d → ℝ)) ⊆ frontier K)
    (hF : (F : Set (Fin d → ℝ)) ⊆ interior K)
    (hbal : IsBalancedTriangles F) (hdim : affineDim (F : Set (Fin d → ℝ)) = 4)
    (hrefl : SatisfiesReflection K F)
    (hcomp : ∀ c : (overlapGraph F Y).ConnectedComponent,
      PassesOneOfFifteenTests F (Y.filter (fun y => ∃ hy : y ∈ Y, (overlapGraph F Y).connectedComponentMk ⟨y, hy⟩ = c))) :
    6 * minLights K (Y : Set (Fin d → ℝ)) ≤ (F + Y).card := by
  let G := overlapGraph F Y
  let comp : G.ConnectedComponent → Finset (Fin d → ℝ) := fun c =>
    Y.filter (fun y => ∃ hy : y ∈ Y, G.connectedComponentMk ⟨y, hy⟩ = c)
  let Cs : Finset G.ConnectedComponent := Y.attach.image (fun y => G.connectedComponentMk y)
  have hcardF : F.card = 6 := hbal.1
  -- 1. Sumset partition: (F + Y).card = ∑ c ∈ Cs, (F + comp c).card
  have hdisj : Set.PairwiseDisjoint (Cs : Set G.ConnectedComponent) (fun c => F + comp c) := by
    intro c₁ _ c₂ _ hne
    change Disjoint (F + comp c₁) (F + comp c₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨f₁, hf₁, y₁, hy₁, rfl⟩ := Finset.mem_add.mp hx₁
    obtain ⟨f₂, hf₂, y₂, hy₂, hxy⟩ := Finset.mem_add.mp hx₂
    obtain ⟨_, hy₁', hc₁⟩ := Finset.mem_filter.mp hy₁
    obtain ⟨_, hy₂', hc₂⟩ := Finset.mem_filter.mp hy₂
    have hne_sub : (⟨y₁, hy₁'⟩ : Y) ≠ ⟨y₂, hy₂'⟩ := fun h =>
      hne (hc₁.symm.trans ((congrArg G.connectedComponentMk h).trans hc₂))
    have hinter : ((F.image (· + y₁)) ∩ (F.image (· + y₂))).Nonempty :=
      ⟨f₁ + y₁, Finset.mem_inter.mpr
        ⟨Finset.mem_image_of_mem _ hf₁, Finset.mem_image.mpr ⟨f₂, hf₂, hxy⟩⟩⟩
    have hadj : G.Adj ⟨y₁, hy₁'⟩ ⟨y₂, hy₂'⟩ := ⟨hne_sub, hinter⟩
    have heq_c : G.connectedComponentMk ⟨y₁, hy₁'⟩ = G.connectedComponentMk ⟨y₂, hy₂'⟩ :=
      SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
    exact hne (hc₁.symm.trans (heq_c.trans hc₂))
  have hunion : Cs.biUnion (fun c => F + comp c) = F + Y := by
    ext x
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨c, -, hx⟩
      obtain ⟨f, hf, y, hy, rfl⟩ := Finset.mem_add.mp hx
      exact Finset.add_mem_add hf (Finset.mem_filter.mp hy).1
    · intro hx
      obtain ⟨f, hf, y, hy, rfl⟩ := Finset.mem_add.mp hx
      refine ⟨G.connectedComponentMk ⟨y, hy⟩,
        Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩,
        Finset.add_mem_add hf (Finset.mem_filter.mpr ⟨hy, hy, rfl⟩)⟩
  have hcard_sum : (F + Y).card = ∑ c ∈ Cs, (F + comp c).card := by
    rw [← hunion, Finset.card_biUnion hdisj]
  -- 2. Subadditivity of minLights across components
  have hFne : F.Nonempty := Finset.card_pos.mp (by omega : 0 < F.card)
  obtain ⟨f₀, hf₀⟩ := hFne
  have ⟨p, hp⟩ := hrefl
  have hnonempty : ∀ c ∈ Cs,
      ({n : ℕ | ∃ U : Finset (Fin d → ℝ),
        U.card ≤ n ∧ IlluminatesSet K U ((comp c : Finset (Fin d → ℝ)) : Set (Fin d → ℝ))}).Nonempty := by
    intro c _
    let U₀ : Finset (Fin d → ℝ) := (comp c).image (fun z => p - (f₀ + z))
    refine ⟨U₀.card, U₀, le_rfl, ?_⟩
    intro z hz
    have hzC : z ∈ comp c := hz
    have hzY : z ∈ Y := (Finset.mem_filter.mp hzC).1
    exact ⟨p - (f₀ + z), Finset.mem_image_of_mem _ hzC, illuminates_of_refl (hY hzY) (hp f₀ hf₀)⟩
  let U_of : G.ConnectedComponent → Finset (Fin d → ℝ) := fun c =>
    if hc : c ∈ Cs then Classical.choose (Nat.sInf_mem (hnonempty c hc)) else ∅
  have hU_spec : ∀ c (hc : c ∈ Cs),
      (U_of c).card ≤ minLights K ((comp c : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ∧
      IlluminatesSet K (U_of c) ((comp c : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
    intro c hc
    simp only [U_of, dif_pos hc]
    exact Classical.choose_spec (Nat.sInf_mem (hnonempty c hc))
  have hsubadd : minLights K (Y : Set (Fin d → ℝ)) ≤
      ∑ c ∈ Cs, minLights K ((comp c : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
    apply Nat.sInf_le
    refine ⟨Cs.biUnion U_of, ?_, ?_⟩
    · calc (Cs.biUnion U_of).card
          ≤ ∑ c ∈ Cs, (U_of c).card := Finset.card_biUnion_le
        _ ≤ ∑ c ∈ Cs, minLights K ((comp c : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) :=
            Finset.sum_le_sum (fun c hc => (hU_spec c hc).1)
    · intro y hy
      have hyY : y ∈ Y := hy
      let c := G.connectedComponentMk ⟨y, hyY⟩
      have hc : c ∈ Cs := Finset.mem_image.mpr ⟨⟨y, hyY⟩, Finset.mem_attach _ _, rfl⟩
      have hyC : y ∈ (comp c : Set (Fin d → ℝ)) := Finset.mem_filter.mpr ⟨hyY, hyY, rfl⟩
      obtain ⟨u, hu, hill⟩ := (hU_spec c hc).2 y hyC
      exact ⟨u, Finset.mem_biUnion.mpr ⟨c, hc, hu⟩, hill⟩
  -- 3. Per-component bound via Theorem 6.2(a) or Theorem 6.2(b)
  have hbound : ∀ c ∈ Cs,
      6 * minLights K ((comp c : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ≤ (F + comp c).card := by
    intro c hc
    have hcomp_fr : ((comp c : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ⊆ frontier K :=
      fun y hy => hY (Finset.mem_filter.mp hy).1
    obtain ⟨a₁, a₂, a₃, b₁, b₂, b₃, hFeq, hbal_eq, hcase⟩ := hcomp c
    rcases hcase with hcross | hsingle
    · obtain ⟨y₀, -, hy₀c⟩ := Finset.mem_image.mp hc
      have hcoset : ∃ y_base : Fin d → ℝ, ∀ y ∈ comp c,
          y - y_base ∈ diffGroup (F : Set (Fin d → ℝ)) := by
        refine ⟨y₀.1, ?_⟩
        intro y hy
        obtain ⟨_, hy', hyc⟩ := Finset.mem_filter.mp hy
        have hreach : G.Reachable ⟨y, hy'⟩ y₀ :=
          SimpleGraph.ConnectedComponent.eq.mp (hyc.trans hy₀c.symm)
        obtain ⟨walk⟩ := hreach
        exact overlapGraph_walk_diff_mem walk
      exact (theorem_6_2_a_proof hd hK hcomp_fr hF hcardF hdim hFeq hbal_eq hrefl hcoset).1
        hcross (comp c) Finset.Subset.rfl
    · exact theorem_6_2_b_proof hd hK hcomp_fr hF hcardF hdim hFeq hbal_eq hrefl hsingle
        (comp c) Finset.Subset.rfl
  -- 4. Sum over all components
  calc 6 * minLights K (Y : Set (Fin d → ℝ))
      ≤ 6 * ∑ c ∈ Cs, minLights K ((comp c : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) :=
        Nat.mul_le_mul_left 6 hsubadd
    _ = ∑ c ∈ Cs, 6 * minLights K ((comp c : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ ∑ c ∈ Cs, (F + comp c).card := Finset.sum_le_sum (fun c hc => hbound c hc)
    _ = (F + Y).card := hcard_sum.symm

end LatticeVolumesIllumination.Sec6
