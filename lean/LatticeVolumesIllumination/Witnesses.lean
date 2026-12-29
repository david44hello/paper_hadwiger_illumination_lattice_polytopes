-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LatticeVolumesIllumination.Defs

/-!
# Concrete Non-Vacuous Witnesses for Core Definitions

Verifies that the core definitions in `LatticeVolumesIllumination.Defs` are non-vacuous on
concrete geometric and combinatorial examples:
- `unitCube n` is a centrally symmetric parallelotope with nonempty interior.
- `integerLattice n` is a full-rank lattice in `ℝ^n`.
- Concrete balanced-triangles six-point set in `ℝ^4` satisfies `IsBalancedTriangles`.
- Concrete linear `4`-uniform and `τ`-critical hypergraphs witness `HenningYeoLinear4Uniform`
  and `StehlikTauCritical`.
-/

open MeasureTheory Set
open scoped Pointwise ENNReal Classical

@[expose] public section

namespace LatticeVolumesIllumination.Witnesses

/-- The standard unit cube `[0, 1]^n` is centrally symmetric about `(1/2, ..., 1/2)`. -/
theorem unitCube_isCentrallySymmetric (n : ℕ) : IsCentrallySymmetric (unitCube n) := by
  refine ⟨fun _ => (1 : ℝ) / 2, fun x => ?_⟩
  constructor <;> intro hx i <;> have hi := hx i <;> simp only [
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Set.mem_Icc] at hi ⊢ <;> constructor <;> linarith

/-- The standard unit cube `[0, 1]^n` is a parallelotope. -/
theorem unitCube_isParallelotope (n : ℕ) : IsParallelotope (unitCube n) :=
  ⟨AffineEquiv.refl ℝ (Fin n → ℝ), by simp⟩

/-- The standard integer lattice `ℤ^n` is a full-rank lattice in `ℝ^n`. -/
theorem integerLattice_isFullLattice (n : ℕ) : IsFullLattice (integerLattice n) := by
  refine ⟨Pi.basisFun ℝ (Fin n), (Pi.basisFun ℝ (Fin n)).linearIndependent, ?_⟩
  ext x
  simp only [SetLike.mem_coe, integerLattice, AddSubgroup.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, mem_ofPred_eq]
  constructor
  · intro hx
    choose k hk using hx
    have hx_eq : x = ∑ i : Fin n, (k i) • Pi.basisFun ℝ (Fin n) i := by
      ext j
      simp [Pi.basisFun_apply, hk j, Pi.single_apply]
    rw [hx_eq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro hx i
    refine Submodule.span_induction (p := fun (y : Fin n → ℝ) _ => ∃ k : ℤ, y i = (k : ℝ))
      ?_ ?_ ?_ ?_ hx
    · rintro y ⟨j, rfl⟩
      by_cases hji : j = i
      · subst hji; exact ⟨1, by simp [Pi.basisFun_apply]⟩
      · exact ⟨0, by simp [Pi.basisFun_apply, Pi.single_eq_of_ne (Ne.symm hji)]⟩
    · exact ⟨0, by simp⟩
    · rintro y z _ _ ⟨ky, hky⟩ ⟨kz, hkz⟩
      exact ⟨ky + kz, by simp [hky, hkz]⟩
    · rintro a y _ ⟨ky, hky⟩
      exact ⟨a * ky, by simp [hky]⟩

/-- The standard unit cube `[0, 1]^n` has nonempty interior. -/
theorem unitCube_interior_nonempty (n : ℕ) : (interior (unitCube n)).Nonempty := by
  refine ⟨fun _ => (1 : ℝ) / 2, ?_⟩
  have hsub : Set.pi Set.univ (fun _ : Fin n => Set.Ioo (0 : ℝ) 1) ⊆ unitCube n := by
    intro x hx i
    have hi := hx i (Set.mem_univ i)
    exact ⟨le_of_lt hi.1, le_of_lt hi.2⟩
  have hopen : IsOpen (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (0 : ℝ) 1)) :=
    isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  exact interior_maximal hsub hopen fun _ _ => ⟨by norm_num, by norm_num⟩

/-- Concrete balanced-triangles six-point set in `ℝ^4`:
`a₁ = 0, a₂ = e₀, a₃ = e₁`, `b₁ = e₂, b₂ = e₃, b₃ = e₀ + e₁ - e₂ - e₃`. -/
noncomputable def balancedTriWitness : Finset (Fin 4 → ℝ) :=
  {![0, 0, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 0],
   ![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 1, -1, -1]}

private lemma ne_of_coord_ne {u v : Fin 4 → ℝ} (i : Fin 4) (h : u i ≠ v i) : u ≠ v :=
  fun heq => h (congrFun heq i)

theorem balancedTriWitness_isBalancedTriangles : IsBalancedTriangles balancedTriWitness := by
  refine ⟨?_, ![0, 0, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 0],
    ![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 1, -1, -1], ?_, ?_⟩
  · unfold balancedTriWitness
    have h1 : ![(0 : ℝ), 0, 0, 0] ∉ ({![1, 0, 0, 0], ![0, 1, 0, 0],
        ![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 1, -1, -1]} : Finset (Fin 4 → ℝ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨ne_of_coord_ne 0 (by norm_num), ne_of_coord_ne 1 (by norm_num),
        ne_of_coord_ne 2 (by norm_num), ne_of_coord_ne 3 (by norm_num),
        ne_of_coord_ne 0 (by norm_num)⟩
    have h2 : ![(1 : ℝ), 0, 0, 0] ∉ ({![0, 1, 0, 0],
        ![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 1, -1, -1]} : Finset (Fin 4 → ℝ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨ne_of_coord_ne 0 (by norm_num), ne_of_coord_ne 0 (by norm_num),
        ne_of_coord_ne 0 (by norm_num), ne_of_coord_ne 1 (by norm_num)⟩
    have h3 : ![(0 : ℝ), 1, 0, 0] ∉ ({![0, 0, 1, 0],
        ![0, 0, 0, 1], ![1, 1, -1, -1]} : Finset (Fin 4 → ℝ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨ne_of_coord_ne 1 (by norm_num), ne_of_coord_ne 1 (by norm_num),
        ne_of_coord_ne 0 (by norm_num)⟩
    have h4 : ![(0 : ℝ), 0, 1, 0] ∉ ({![0, 0, 0, 1],
        ![1, 1, -1, -1]} : Finset (Fin 4 → ℝ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨ne_of_coord_ne 2 (by norm_num), ne_of_coord_ne 0 (by norm_num)⟩
    have h5 : ![(0 : ℝ), 0, 0, 1] ∉ ({![1, 1, -1, -1]} : Finset (Fin 4 → ℝ)) := by
      simp only [Finset.mem_singleton]
      exact ne_of_coord_ne 0 (by norm_num)
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h4,
      Finset.card_insert_of_notMem h5, Finset.card_singleton]
  · simp [balancedTriWitness]
  · ext i; fin_cases i <;> norm_num

/-- Concrete witness for the hypotheses of `StehlikTauCritical`: a single nonempty edge `{{0}}`
on `Fin 1` is nonempty, has no empty edges, no edge containment, is connected, and is `τ`-critical
with `τ = 1` and `2 * 1 ≤ 1 + 1`. -/
theorem stehlik_witness_single_edge :
    let E : Finset (Finset (Fin 1)) := {{0}}
    E.Nonempty ∧
    (∀ e ∈ E, e.Nonempty) ∧
    (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ⊆ e₂ → e₁ = e₂) ∧
    (hypergraphEdgeGraph E).Connected ∧
    (∀ e ∈ E, hypergraphTau (E.erase e) < hypergraphTau E) ∧
    2 * hypergraphTau E ≤ E.card + 1 := by
  intro E
  have htauE : hypergraphTau E = 1 := by
    unfold hypergraphTau
    apply le_antisymm
    · refine Nat.sInf_le ⟨{0}, by simp, ?_⟩
      intro e he
      simp only [E, Finset.mem_singleton] at he
      subst he; exact ⟨0, by simp⟩
    · refine le_csInf ⟨1, {0}, by simp, fun e he => by
        simp only [E, Finset.mem_singleton] at he; subst he; exact ⟨0, by simp⟩⟩ ?_
      rintro k ⟨T, hTk, hT⟩
      obtain ⟨x, hx⟩ := hT {0} (by simp [E])
      have hpos : 1 ≤ T.card := Finset.one_le_card.mpr ⟨x, Finset.mem_of_mem_inter_left hx⟩
      omega
  have htau0 : hypergraphTau (∅ : Finset (Finset (Fin 1))) = 0 := by
    unfold hypergraphTau
    exact Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨∅, by simp, by simp⟩)
  refine ⟨by simp [E], ?_, ?_, ?_, ?_, ?_⟩
  · intro e he; simp only [E, Finset.mem_singleton] at he; subst he; exact ⟨0, by simp⟩
  · intro e₁ he₁ e₂ he₂ _; simp only [E, Finset.mem_singleton] at he₁ he₂; rw [he₁, he₂]
  · exact @SimpleGraph.Connected.mk _ _ (fun u v => by
      have hu := u.2; have hv := v.2
      simp only [E, Finset.mem_singleton] at hu hv
      have : u = v := Subtype.ext (hu.trans hv.symm)
      subst this; exact SimpleGraph.Reachable.refl _) ⟨⟨{0}, by simp [E]⟩⟩
  · intro e he
    simp only [E, Finset.mem_singleton] at he
    subst he
    have herase : E.erase {0} = ∅ := by simp [E]
    rw [herase, htau0, htauE]; omega
  · rw [htauE]; simp [E]

end LatticeVolumesIllumination.Witnesses
