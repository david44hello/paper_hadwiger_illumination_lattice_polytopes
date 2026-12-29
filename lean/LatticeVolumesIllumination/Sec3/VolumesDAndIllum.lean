-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LatticeVolumesIllumination.Sec2.LocalFour
public import LatticeVolumesIllumination.Sec3.VolumesB
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-!
# Section 3.3 & 3.4: Theorem 1.1(d) and Theorem 1.2(a)--(c)

Proves:
- Theorem 1.1(d): `V(P) ≥ 3` for centrally symmetric nonparallelotopes without triangular
  `2`-faces, with equality uniquely for `H × [0, 1]^{n-2}` (using `SchneiderBrunnMinkowskiEq`).
- Theorem 1.2(a), (b), (b-vertex-generated), (c): Hadwiger illumination `I(P) ≤ 2^n` with
  parallelotope rigidity for small-volume centrally symmetric lattice polytopes.
-/

open MeasureTheory Set Finset
open scoped Pointwise Classical

@[expose] public section

namespace LatticeVolumesIllumination.Sec3

private lemma affine_value {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : V →ᵃ[ℝ] W) (x : V) :
    f x = f.linear x + f 0 := by
  have h := f.map_vadd' (0 : V) x
  change f (x + (0 : V)) = f.linear x + f 0 at h
  rwa [add_zero] at h

private lemma affine_mix_value {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : V →ᵃ[ℝ] ℝ) (x y : V) {a b : ℝ} (hab : a + b = 1) :
    f (a • x + b • y) = a * f x + b * f y := by
  rw [affine_value f (a • x + b • y), affine_value f x, affine_value f y]
  simp only [map_add, map_smul, smul_eq_mul]
  linear_combination -(f 0) * hab

private lemma affine_double_value {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : V →ᵃ[ℝ] ℝ) {x y z : V} (h : y + z = (2 : ℝ) • x) :
    f y + f z = 2 * f x := by
  have hl := congrArg f.linear h
  rw [map_add, map_smul, smul_eq_mul] at hl
  rw [affine_value f y, affine_value f z, affine_value f x]
  linarith

private lemma reflected_homothet_symmetric {m : ℕ}
    {A B : Set (Fin m → ℝ)} (hc : IsCompact A) (hne : A.Nonempty)
    {c v : Fin m → ℝ} {r : ℝ} (hr : 0 < r)
    (href : ∀ x, c - x ∈ B ↔ x ∈ A)
    (hhom : B = v +ᵥ (r • A)) :
    IsCentrallySymmetric A := by
  let d := c - v
  let p := (1 + r)⁻¹ • d
  have hd : d = (1 + r) • p := by
    dsimp [p]
    rw [smul_inv_smul₀ (by linarith : (1 : ℝ) + r ≠ 0)]
  have hmap (x : Fin m → ℝ) :
      x ∈ A ↔ ∃ y ∈ A, d - r • y = x := by
    rw [← href x, hhom]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
      change v + r • y = c - x at he
      refine ⟨y, hy, ?_⟩
      dsimp [d]
      rw [sub_eq_iff_eq_add]
      calc
        c - v = (v + r • y + x) - v := by rw [he]; abel
        _ = x + r • y := by abel
    · rintro ⟨y, hy, rfl⟩
      refine ⟨r • y, ⟨y, hy, rfl⟩, ?_⟩
      change v + r • y = c - (d - r • y)
      dsimp [d]
      abel
  have hnorm (y : Fin m → ℝ) :
      ‖d - r • y - p‖ = r * ‖y - p‖ := by
    have he : d - r • y - p = -(r • (y - p)) := by
      rw [hd]
      module
    rw [he, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  obtain ⟨x, hx, hmax⟩ := hc.exists_isMaxOn hne
    (show ContinuousOn (fun y : Fin m → ℝ => ‖y - p‖) A from
      (continuous_id.sub continuous_const).norm.continuousOn)
  by_cases hx0 : ‖x - p‖ = 0
  · have hall : ∀ y ∈ A, y = p := by
      intro y hy
      have hle : ‖y - p‖ ≤ ‖x - p‖ := hmax hy
      exact sub_eq_zero.mp (norm_eq_zero.mp
        (le_antisymm (hx0 ▸ hle) (norm_nonneg _)))
    have hp : p ∈ A := (hall x hx) ▸ hx
    refine ⟨p, fun y => ?_⟩
    constructor
    · intro hy
      have he := hall _ hy
      have : y = p := by
        calc
          y = (2 : ℝ) • p - ((2 : ℝ) • p - y) := by abel
          _ = p := by rw [he, two_smul]; abel
      rwa [this]
    · intro hy
      rw [hall y hy, two_smul, add_sub_cancel_right]
      exact hp
  have hxpos : 0 < ‖x - p‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
  have hforward : d - r • x ∈ A := (hmap _).2 ⟨x, hx, rfl⟩
  have hle : ‖d - r • x - p‖ ≤ ‖x - p‖ := hmax hforward
  rw [hnorm] at hle
  obtain ⟨y, hy, he⟩ := (hmap x).1 hx
  have hymax : ‖y - p‖ ≤ ‖x - p‖ := hmax hy
  have he' : ‖x - p‖ = r * ‖y - p‖ := by
    calc
      ‖x - p‖ = ‖d - r • y - p‖ := by rw [he]
      _ = _ := hnorm y
  have hrle : r ≤ 1 := by
    nlinarith
  have hrge : 1 ≤ r := by
    have hmul := mul_le_mul_of_nonneg_left hymax hr.le
    nlinarith
  have hr1 : r = 1 := le_antisymm hrle hrge
  subst r
  simp only [one_smul] at hmap
  refine ⟨(2 : ℝ)⁻¹ • d, fun z => ?_⟩
  rw [smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
  constructor
  · intro hz
    exact (hmap z).2 ⟨d - z, hz, by abel⟩
  · intro hz
    exact (hmap _).2 ⟨z, hz, rfl⟩

private def SliceBM : Prop :=
  ∀ (m : ℕ), 1 ≤ m →
  ∀ (A B : Set (Fin m → ℝ)),
    Convex ℝ A → IsCompact A → Convex ℝ B → IsCompact B →
  ∀ (k s : ℝ), 0 < k → k ≤ volume.real A → k ≤ volume.real B →
    0 < s → s < 1 →
    k ≤ volume.real ((1 - s) • A + s • B) ∧
    (volume.real ((1 - s) • A + s • B) = k →
      ∀ c : Fin m → ℝ, (∀ x, c - x ∈ B ↔ x ∈ A) →
        IsCentrallySymmetric A)

private lemma sliceBM_of_schneider (hBM : SchneiderBrunnMinkowskiEq) :
    SliceBM := by
  intro m hm A B hAc hAk hBc hBk k s hk hA hB hs hs1
  have hAp := lt_of_lt_of_le hk hA
  have hBp := lt_of_lt_of_le hk hB
  obtain ⟨hineq, heq⟩ := hBM m hm A B hAc hAk hAp hBc hBk hBp s hs hs1
  let e := (1 : ℝ) / m
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hepos : 0 < e := by
    dsimp [e]
    positivity
  have ha : k ^ e ≤ (volume.real A) ^ e :=
    Real.rpow_le_rpow hk.le hA hepos.le
  have hb : k ^ e ≤ (volume.real B) ^ e :=
    Real.rpow_le_rpow hk.le hB hepos.le
  have hlow :
      k ^ e ≤ (1 - s) * (volume.real A) ^ e + s * (volume.real B) ^ e := by
    nlinarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hs1.le),
      mul_le_mul_of_nonneg_left hb hs.le]
  have hpow :
      k ^ e ≤ (volume.real ((1 - s) • A + s • B)) ^ e :=
    hlow.trans hineq
  constructor
  · by_contra! hlt
    have hnonneg : 0 ≤ volume.real ((1 - s) • A + s • B) :=
      ENNReal.toReal_nonneg
    exact (not_lt_of_ge hpow) (Real.rpow_lt_rpow hnonneg hlt hepos)
  · intro hvol c href
    have hreverse :
        (volume.real ((1 - s) • A + s • B)) ^ e ≤
          (1 - s) * (volume.real A) ^ e + s * (volume.real B) ^ e := by
      rw [hvol]
      exact hlow
    obtain ⟨v, r, hr, hhom⟩ := heq (le_antisymm hreverse hineq)
    have hne : A.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h] at hAp
      simp at hAp
    exact reflected_homothet_symmetric hAk hne hr href hhom

private def coeffBox (ι : Type*) : Set (ι → ℝ) :=
  {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}

private lemma box_minimum_reflection {ι : Type*} [Fintype ι]
    (L : (ι → ℝ) →ₗ[ℝ] ℝ) :
    ∃ c : ι → ℝ, ∀ x ∈ coeffBox ι,
      (∀ y ∈ coeffBox ι, L x ≤ L y) →
      c - x ∈ coeffBox ι ∧ L (c - x) = L x := by
  classical
  let d : ι → ℝ := fun i => L (Pi.single i 1)
  let c : ι → ℝ := fun i =>
    if d i < 0 then 2 else if 0 < d i then 0 else 1
  have hsum (u : ι → ℝ) : L u = ∑ i, u i * d i := by
    have he : (∑ i, u i • (Pi.single i 1 : ι → ℝ)) = u := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    calc
      L u = L (∑ i, u i • (Pi.single i 1 : ι → ℝ)) := by rw [he]
      _ = ∑ i, u i * d i := by simp [d, map_sum]
  refine ⟨c, ?_⟩
  intro x hx hmin
  have hopt (i : ι) (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
      0 ≤ (a - x i) * d i := by
    have hy : x + (a - x i) • (Pi.single i 1 : ι → ℝ) ∈ coeffBox ι := by
      intro j
      by_cases hji : j = i
      · subst j
        simpa [Pi.single_apply] using ha
      · simpa [Pi.single_apply, hji, Ne.symm hji] using hx j
    have h := hmin _ hy
    rw [map_add, map_smul, smul_eq_mul] at h
    dsimp [d]
    linarith
  have hcoord (i : ι) :
      c i - x i ∈ Set.Icc (0 : ℝ) 1 ∧
        (c i - x i) * d i = x i * d i := by
    have hxi := hx i
    rcases lt_trichotomy (d i) 0 with hneg | he | hpos
    · have h := hopt i 1 ⟨by norm_num, le_rfl⟩
      have h1 : x i = 1 := by
        nlinarith [hxi.2]
      rw [show c i = 2 by simp [c, hneg], h1]
      norm_num
    · have hc : c i = 1 := by simp [c, he]
      rw [hc, he]
      exact ⟨⟨by linarith [hxi.2], by linarith [hxi.1]⟩, by ring⟩
    · have h := hopt i 0 ⟨le_rfl, by norm_num⟩
      have h0 : x i = 0 := by
        nlinarith [hxi.1]
      simp [c, hpos, not_lt_of_ge hpos.le, h0]
  constructor
  · exact fun i => (hcoord i).1
  · rw [hsum (c - x), hsum x]
    exact Finset.sum_congr rfl fun i _ => (hcoord i).2

private lemma face_box_image_symmetric {ι : Type*} [Fintype ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (ι → ℝ) →ᵃ[ℝ] E) {P F : Set E}
    (hf : f '' coeffBox ι = P) (hF : IsFace P F) :
    IsCentrallySymmetric F := by
  subst P
  obtain ⟨_, _, φ, hφ, rfl⟩ := hF
  let g := φ.comp f
  obtain ⟨c, hc⟩ := box_minimum_reflection g.linear
  have hreflect (x : E) (hx : x ∈ {x ∈ f '' coeffBox ι | φ x = 0}) :
      f c + f 0 - x ∈ {x ∈ f '' coeffBox ι | φ x = 0} := by
    obtain ⟨⟨u, hu, rfl⟩, hu0⟩ := hx
    have hg0 : g u = 0 := hu0
    have hmin (y) (hy : y ∈ coeffBox ι) : g.linear u ≤ g.linear y := by
      have hgy : 0 ≤ g y := hφ _ ⟨y, hy, rfl⟩
      rw [affine_value g y] at hgy
      rw [affine_value g u] at hg0
      linarith
    obtain ⟨hu', he⟩ := hc u hu hmin
    have he' : f c + f 0 - f u = f (c - u) := by
      rw [affine_value f c, affine_value f u, affine_value f (c - u), map_sub]
      abel
    rw [he']
    refine ⟨⟨c - u, hu', rfl⟩, ?_⟩
    change g (c - u) = 0
    rw [affine_value g (c - u), he, ← affine_value g u]
    exact hg0
  refine ⟨(2 : ℝ)⁻¹ • (f c + f 0), fun x => ?_⟩
  rw [smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
  constructor
  · intro hx
    have h := hreflect _ hx
    rwa [sub_sub_cancel] at h
  · exact hreflect x

private lemma parallelogram_symmetric {n : ℕ} {P F : Set (Fin n → ℝ)}
    (hF : IsTwoFace P F) (hp : IsParallelogram F) :
    IsCentrallySymmetric F := by
  obtain ⟨_, f, _, hf⟩ := hp
  have hself : IsFace F F := by
    refine ⟨Set.Subset.rfl, hF.1.2.1, 0, ?_, ?_⟩
    · simp
    · simp
  exact face_box_image_symmetric f hf hself

private lemma mem_zonogon_coordinates (x y : ℝ) :
    ![x, y] ∈ zonogonH2D ↔
      ∃ a b c : ℝ,
        a ∈ Set.Icc (0 : ℝ) 1 ∧ b ∈ Set.Icc (0 : ℝ) 1 ∧
        c ∈ Set.Icc (0 : ℝ) 1 ∧ x = a + c ∧ y = b + c := by
  constructor
  · rintro ⟨_, ⟨_, ⟨a', a, ha', ha, haa, rfl⟩,
      _, ⟨b', b, hb', hb, hbb, rfl⟩, rfl⟩,
      _, ⟨c', c, hc', hc, hcc, rfl⟩, he⟩
    refine ⟨a, b, c, ⟨ha, by linarith⟩, ⟨hb, by linarith⟩,
      ⟨hc, by linarith⟩, ?_, ?_⟩
    · simpa using (congrFun he 0).symm
    · simpa using (congrFun he 1).symm
  · rintro ⟨a, b, c, ha, hb, hc, rfl, rfl⟩
    refine ⟨_, ⟨_, ⟨1 - a, a, sub_nonneg.mpr ha.2, ha.1, by ring, rfl⟩,
      _, ⟨1 - b, b, sub_nonneg.mpr hb.2, hb.1, by ring, rfl⟩, rfl⟩,
      _, ⟨1 - c, c, sub_nonneg.mpr hc.2, hc.1, by ring, rfl⟩, ?_⟩
    ext i
    fin_cases i <;> simp

private noncomputable def prismBoxMap (n : ℕ) :
    (Option (Fin n) → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun t i := if i.val < 2 then t (some i) + t none else t (some i)
  map_add' := by
    intro x y
    ext i
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' := by
    intro r x
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

private lemma prismBoxMap_image {n : ℕ} (hn : 2 ≤ n) :
    prismBoxMap n '' coeffBox (Option (Fin n)) = zonogonHPrism hn := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi : i₀ ≠ i₁ := by
    intro h
    have := congrArg Fin.val h
    simp [i₀, i₁] at this
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    constructor
    · apply (mem_zonogon_coordinates _ _).2
      exact ⟨t (some i₀), t (some i₁), t none,
        ht _, ht _, ht _, by simp [prismBoxMap, i₀],
        by simp [prismBoxMap, i₁]⟩
    · intro i hi'
      change (if i.val < 2 then t (some i) + t none else t (some i)) ∈
        Set.Icc (0 : ℝ) 1
      rw [if_neg (not_lt_of_ge hi')]
      exact ht (some i)
  · rintro ⟨hxy, hrest⟩
    obtain ⟨a, b, c, ha, hb, hc, hx, hy⟩ :=
      (mem_zonogon_coordinates _ _).1 hxy
    change x i₀ = a + c at hx
    change x i₁ = b + c at hy
    let t : Option (Fin n) → ℝ := fun j =>
      match j with
      | none => c
      | some i => if i = i₀ then a else if i = i₁ then b else x i
    have hi2 (i : Fin n) (h0 : i ≠ i₀) (h1 : i ≠ i₁) : 2 ≤ i.val := by
      have hn0 : i.val ≠ 0 := fun he => h0 (Fin.ext he)
      have hn1 : i.val ≠ 1 := fun he => h1 (Fin.ext he)
      omega
    refine ⟨t, ?_, ?_⟩
    · intro j
      cases j with
      | none => exact hc
      | some i =>
        by_cases h0 : i = i₀
        · simpa [t, h0] using ha
        by_cases h1 : i = i₁
        · simpa [t, h0, h1, Ne.symm hi] using hb
        simpa [t, h0, h1] using hrest i (hi2 i h0 h1)
    · ext i
      by_cases h0 : i = i₀
      · subst i
        simpa [prismBoxMap, t, i₀] using hx.symm
      by_cases h1 : i = i₁
      · subst i
        simpa [prismBoxMap, t, i₁, Ne.symm hi] using hy.symm
      change (if i.val < 2 then t (some i) + t none else t (some i)) = x i
      rw [if_neg (not_lt_of_ge (hi2 i h0 h1))]
      simp [t, h0, h1]

private lemma prism_equiv_faces_symmetric {n : ℕ} {hn : 2 ≤ n}
    {Λ : AddSubgroup (Fin n → ℝ)} {P : Set (Fin n → ℝ)}
    (he : IsLatticeAffineEquiv Λ P (zonogonHPrism hn)) :
    ∀ F : Set (Fin n → ℝ), IsTwoFace P F → IsCentrallySymmetric F := by
  obtain ⟨e, _, he⟩ := he
  let f := e.symm.toAffineMap.comp (prismBoxMap n).toAffineMap
  have hf : f '' coeffBox (Option (Fin n)) = P := by
    change (e.symm ∘ prismBoxMap n) '' coeffBox (Option (Fin n)) = P
    rw [Set.image_comp, prismBoxMap_image hn, ← he]
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
  intro F hF
  exact face_box_image_symmetric f hf hF.1

private structure FacetModel {n : ℕ}
    (Λ : AddSubgroup (Fin n → ℝ)) (P F : Set (Fin n → ℝ))
    (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ) where
  m : ℕ
  hm : 1 ≤ m
  hlt : m < n
  Γ : AddSubgroup (Fin m → ℝ)
  Q : Set (Fin m → ℝ)
  lattice : IsLatticePolytope Γ Q
  noTri : HasNoTriangularTwoFace Q
  nonpar : ¬ IsParallelogram F → ¬ IsParallelotope Q
  large : 5 ≤ (F.extremePoints ℝ).ncard →
    ∃ G : Set (Fin m → ℝ), IsTwoFace Q G ∧ 5 ≤ (G.extremePoints ℝ).ncard
  symmetric : IsCentrallySymmetric {x ∈ P | g x = 0} →
    IsCentrallySymmetric Q
  w : ℕ
  positive : 1 ≤ w
  levels : ∀ x ∈ P.extremePoints ℝ, ∃ j : ℕ, j ≤ w ∧ g x = (j : ℝ) / w
  bound : (w : ℝ) * normalizedLatticeVolume Γ Q ≤ normalizedLatticeVolume Λ P
  rigid : (w : ℝ) * normalizedLatticeVolume Γ Q = normalizedLatticeVolume Λ P →
    IsCentrallySymmetric Q ∧
      ∀ x ∈ P.extremePoints ℝ, g x = 0 ∨ g x = 1

private def sectionAt {E : Type*} {m : ℕ}
    (T : Set (E × (Fin m → ℝ))) (x : E) : Set (Fin m → ℝ) :=
  Prod.mk x ⁻¹' T

private lemma sectionAt_compact {E : Type*} [TopologicalSpace E] [T2Space E]
    {m : ℕ} {T : Set (E × (Fin m → ℝ))}
    (hT : IsCompact T) (x : E) : IsCompact (sectionAt T x) := by
  apply (hT.image continuous_snd).of_isClosed_subset
  · exact hT.isClosed.preimage (continuous_const.prodMk continuous_id)
  · intro p hp
    exact ⟨(x, p), hp, rfl⟩

private lemma sectionAt_convex {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {T : Set (E × (Fin m → ℝ))}
    (hT : Convex ℝ T) (x : E) : Convex ℝ (sectionAt T x) := by
  intro p hp q hq a b ha hb hab
  have h := hT (show (x, p) ∈ T from hp)
    (show (x, q) ∈ T from hq) ha hb hab
  change (a • x + b • x, a • p + b • q) ∈ T at h
  rw [← add_smul, hab, one_smul] at h
  exact h

private lemma sectionAt_mix {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {T : Set (E × (Fin m → ℝ))}
    (hT : Convex ℝ T) (x y : E) (s : ℝ)
    (hs : 0 < s) (hs1 : s < 1) :
    (1 - s) • sectionAt T x + s • sectionAt T y ⊆
      sectionAt T ((1 - s) • x + s • y) := by
  rintro _ ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, rfl⟩
  exact hT (show (x, p) ∈ T from hp) (show (y, q) ∈ T from hq)
    (sub_nonneg.mpr hs1.le) hs.le (sub_add_cancel 1 s)

section ProductVolume

open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E]
    [IsLocallyFiniteMeasure (volume : Measure E)]
    [SigmaFinite (volume : Measure E)]

private lemma section_volume_comparison {m : ℕ}
    {T : Set (E × (Fin m → ℝ))} (hT : IsCompact T)
    {D : Set E} (hD : MeasurableSet D)
    {k : ℝ} (hk : 0 ≤ k)
    (hfloor : ∀ x ∈ D, k ≤ volume.real (sectionAt T x)) :
    k * volume.real D ≤ volume.real T ∧
      (k * volume.real D = volume.real T →
        ∀ U : Set E, U ⊆ D → 0 < volume U →
          ∃ x ∈ U, volume.real (sectionAt T x) = k) := by
  let f : E → ℝ≥0∞ := D.indicator (fun _ => ENNReal.ofReal k)
  let g : E → ℝ≥0∞ := fun x => volume (sectionAt T x)
  have hf : Measurable f := measurable_const.indicator hD
  have hg : Measurable g := by
    unfold g sectionAt
    first
    | exact Measure.measurable_measure_prodMk_left hT.measurableSet
    | exact measurable_measure_prodMk_left hT.measurableSet
  have hfg : f ≤ᵐ[volume] g := by
    apply Filter.Eventually.of_forall
    intro x
    by_cases hx : x ∈ D
    · change D.indicator (fun _ => ENNReal.ofReal k) x ≤ volume (sectionAt T x)
      rw [Set.indicator_of_mem hx]
      have h := ENNReal.ofReal_le_ofReal (hfloor x hx)
      exact h.trans ENNReal.ofReal_toReal_le
    · simp [f, hx]
  have hgi : (∫⁻ x, g x ∂volume) = volume T := by
    symm
    exact Measure.prod_apply hT.measurableSet
  have hfi : (∫⁻ x, f x ∂volume).toReal = k * volume.real D := by
    unfold f
    rw [lintegral_indicator hD, setLIntegral_const,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hk]
    rfl
  have hle := lintegral_mono_ae hfg
  have hgne : (∫⁻ x, g x ∂volume) ≠ ∞ := by
    rw [hgi]
    exact hT.measure_lt_top.ne
  have hfne : (∫⁻ x, f x ∂volume) ≠ ∞ :=
    ne_of_lt (lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr hgne))
  constructor
  · rw [← hfi]
    have h := ENNReal.toReal_mono hgne hle
    rw [hgi] at h
    exact h
  · intro he U hUD hU
    have hrev : (∫⁻ x, g x ∂volume) ≤ ∫⁻ x, f x ∂volume := by
      apply (ENNReal.toReal_le_toReal hgne hfne).mp
      rw [hgi, hfi]
      exact he.ge
    have heq : f =ᵐ[volume] g := by
      apply ae_eq_of_ae_le_of_lintegral_le hfg hfne
      all_goals first
        | exact hrev
        | exact hf.aemeasurable
        | exact hg.aemeasurable
        | exact hf
        | exact hg
    by_contra hn
    have hnull : volume {x | ¬ f x = g x} = 0 := ae_iff.mp heq
    have hsub : U ⊆ {x | ¬ f x = g x} := by
      intro x hx he'
      have he'' : ENNReal.ofReal k = volume (sectionAt T x) := by
        simpa only [f, g, Set.indicator_of_mem (hUD hx)] using he'
      apply hn
      refine ⟨x, hx, ?_⟩
      change (volume (sectionAt T x)).toReal = k
      rw [← he'', ENNReal.toReal_ofReal hk]
    exact hU.not_ge ((measure_mono hsub).trans hnull.le)

private lemma section_volume_mean {m : ℕ}
    {T : Set (E × (Fin m → ℝ))} (hT : IsCompact T)
    {D : Set E} (hD : MeasurableSet D) (hpos : 0 < volume.real D) :
    ∃ x ∈ D, volume.real D * volume.real (sectionAt T x) ≤ volume.real T := by
  let k := volume.real T / volume.real D
  have hk : 0 ≤ k := div_nonneg ENNReal.toReal_nonneg hpos.le
  have he : k * volume.real D = volume.real T := div_mul_cancel₀ _ hpos.ne'
  by_contra hn
  have hfloor : ∀ x ∈ D, k ≤ volume.real (sectionAt T x) := by
    intro x hx
    apply (div_le_iff₀ hpos).mpr
    rw [mul_comm]
    exact le_of_not_ge (fun h => hn ⟨x, hx, h⟩)
  have hDpos : 0 < volume D := by
    by_contra! h
    have hz := le_antisymm h bot_le
    simp [Measure.real, hz] at hpos
  obtain ⟨x, hx, hxk⟩ :=
    (section_volume_comparison hT hD hk hfloor).2 he D Set.Subset.rfl hDpos
  apply hn
  refine ⟨x, hx, ?_⟩
  rw [hxk, mul_comm, he]

end ProductVolume

private lemma compact_equal_volume_cover {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasureSpace X] [BorelSpace X]
    [IsLocallyFiniteMeasure (volume : Measure X)]
    [(volume : Measure X).IsOpenPosMeasure]
    {S T : Set X} (hS : IsCompact S) (hT : IsCompact T)
    (hconv : Convex ℝ T) (hne : (interior T).Nonempty)
    (hsub : S ⊆ T) (he : volume.real S = volume.real T) :
    T ⊆ S := by
  have hi : interior T ⊆ S := by
    intro x hx
    by_contra hnot
    let U := interior T ∩ Sᶜ
    have hopen : IsOpen U := isOpen_interior.inter hS.isClosed.isOpen_compl
    have hu : 0 < volume U := hopen.measure_pos _ ⟨x, hx, hnot⟩
    have hut : U ⊆ T := fun _ hy => interior_subset hy.1
    have hd : Disjoint U S := Set.disjoint_left.mpr fun _ hy hz => hy.2 hz
    have hfin : volume T ≠ ⊤ := hT.measure_lt_top.ne
    have hufin : volume U ≠ ⊤ :=
      ne_of_lt ((measure_mono hut).trans_lt hT.measure_lt_top)
    have hle := ENNReal.toReal_mono hfin
      (measure_mono (Set.union_subset hut hsub))
    rw [measure_union hd hS.measurableSet,
      ENNReal.toReal_add hufin hS.measure_lt_top.ne] at hle
    have hupos := ENNReal.toReal_pos hu.ne' hufin
    change (volume S).toReal = (volume T).toReal at he
    linarith
  calc
    T ⊆ closure T := subset_closure
    _ = closure (interior T) :=
      (hconv.closure_interior_eq_closure_of_nonempty_interior hne).symm
    _ ⊆ S := closure_minimal hi hS.isClosed

private lemma facet_interpolation_mean {m : ℕ}
    {T : Set (ℝ × (Fin m → ℝ))}
    (hTk : IsCompact T) (hTc : Convex ℝ T)
    (hTi : (interior T).Nonempty)
    {w : ℝ} (hw : 0 < w) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧
      w * volume.real ((1 - s) • sectionAt T 0 + s • sectionAt T w) ≤
        volume.real T ∧
      (w * volume.real ((1 - s) • sectionAt T 0 + s • sectionAt T w) =
        volume.real T →
        ∀ x ∈ T.extremePoints ℝ, x.1 = 0 ∨ x.1 = w) := by
  let Q := sectionAt T 0
  let R := sectionAt T w
  let f : ℝ × ((Fin m → ℝ) × (Fin m → ℝ)) → ℝ × (Fin m → ℝ) :=
    fun z => (z.1 * w, (1 - z.1) • z.2.1 + z.1 • z.2.2)
  let H := f '' (Set.Icc (0 : ℝ) 1 ×ˢ (Q ×ˢ R))
  have hf : Continuous f := by
    unfold f
    fun_prop
  have hH : IsCompact H :=
    (isCompact_Icc.prod
      ((sectionAt_compact hTk 0).prod (sectionAt_compact hTk w))).image hf
  have hformula (s : ℝ) (p q : Fin m → ℝ) :
      f (s, p, q) =
        (1 - s) • ((0 : ℝ), p) + s • (w, q) := by
    apply Prod.ext
    · simp [f]
    · rfl
  have hsub : H ⊆ T := by
    rintro _ ⟨⟨s, p, q⟩, ⟨hs, hp, hq⟩, rfl⟩
    rw [hformula]
    exact hTc (show ((0 : ℝ), p) ∈ T from hp)
      (show (w, q) ∈ T from hq) (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  have hvol : volume.real (Set.Ioo (0 : ℝ) w) = w := by
    simp [Measure.real, Real.volume_Ioo, hw.le]
  obtain ⟨t, ht, hmean⟩ := section_volume_mean hH measurableSet_Ioo
    (show 0 < volume.real (Set.Ioo (0 : ℝ) w) by rwa [hvol])
  let s := t / w
  have hs : 0 < s := div_pos ht.1 hw
  have hs1 : s < 1 := (div_lt_one hw).mpr ht.2
  have hsw : s * w = t := div_mul_cancel₀ _ hw.ne'
  have hslice : sectionAt H t = (1 - s) • Q + s • R := by
    ext u
    constructor
    · intro hu
      change (t, u) ∈ H at hu
      obtain ⟨⟨r, p, q⟩, ⟨_, hp, hq⟩, he⟩ := hu
      have hr : r * w = t := congrArg Prod.fst he
      have hrs : r = s := mul_right_cancel₀ hw.ne' (hr.trans hsw.symm)
      subst r
      exact ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, congrArg Prod.snd he⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, rfl⟩
      refine ⟨(s, p, q), ⟨⟨hs.le, hs1.le⟩, hp, hq⟩, ?_⟩
      exact Prod.ext hsw rfl
  rw [hvol, hslice] at hmean
  have hmono : volume.real H ≤ volume.real T :=
    ENNReal.toReal_mono hTk.measure_lt_top.ne (measure_mono hsub)
  refine ⟨s, hs, hs1, hmean.trans hmono, ?_⟩
  intro he x hx
  have hHe : volume.real H = volume.real T :=
    le_antisymm hmono (he.ge.trans hmean)
  have hxH := compact_equal_volume_cover hH hTk hTc hTi hsub hHe hx.1
  obtain ⟨⟨r, p, q⟩, ⟨hr, hp, hq⟩, hfx⟩ := hxH
  by_cases hr0 : r = 0
  · left
    rw [← hfx]
    simp [f, hr0]
  by_cases hr1 : r = 1
  · right
    rw [← hfx]
    simp [f, hr1]
  have hrp := lt_of_le_of_ne hr.1 (Ne.symm hr0)
  have hrl := lt_of_le_of_ne hr.2 hr1
  have ho : x ∈ openSegment ℝ ((0 : ℝ), p) (w, q) :=
    ⟨1 - r, r, sub_pos.mpr hrl, hrp, sub_add_cancel 1 r,
      (hformula r p q).symm.trans hfx⟩
  have hext := hx.2 (show ((0 : ℝ), p) ∈ T from hp)
    (show (w, q) ∈ T from hq) ho
  have hne : ((0 : ℝ), p) ≠ (w, q) := fun h =>
    hw.ne (congrArg Prod.fst h)
  have hleft : ((0 : ℝ), p) = x → x.1 = 0 := fun h =>
    (congrArg Prod.fst h).symm
  have hright : (w, q) = x → x.1 = w := fun h =>
    (congrArg Prod.fst h).symm
  grind

private lemma integer_basis_span (n : ℕ) :
    (integerLattice n : Set (Fin n → ℝ)) =
      (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n))) :
        Set (Fin n → ℝ)) := by
  classical
  apply Set.Subset.antisymm
  · intro x hx
    change ∀ i, ∃ k : ℤ, x i = k at hx
    choose k hk using hx
    have he : x = ∑ i, k i • Pi.basisFun ℝ (Fin n) i := by
      ext j
      simp [Finset.sum_apply, Pi.basisFun_apply, Pi.single_apply,
        zsmul_eq_mul, hk]
    rw [he]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · have hsub :
        Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n))) ≤
          (integerLattice n).toIntSubmodule := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change ∀ j, ∃ k : ℤ, Pi.basisFun ℝ (Fin n) i j = k
      intro j
      by_cases h : j = i
      · exact ⟨1, by simp [Pi.basisFun_apply, Pi.single_apply, h]⟩
      · exact ⟨0, by simp [Pi.basisFun_apply, Pi.single_apply, h, Ne.symm h]⟩
    exact fun _ hx => hsub hx

private lemma integer_basis_det_lower {n : ℕ}
    (b : Module.Basis (Fin n) ℝ (Fin n → ℝ))
    (hb : (integerLattice n : Set (Fin n → ℝ)) =
      (Submodule.span ℤ (Set.range b) : Set (Fin n → ℝ))) :
    (1 : ℝ) ≤ |Matrix.det (Matrix.of (fun i j => b j i))| := by
  classical
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => b j i
  let N : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => b.repr (Pi.single j 1) i
  have hMN : M * N = 1 := by
    ext i j
    have h := congrFun (b.sum_repr (Pi.single j (1 : ℝ))) i
    simpa [M, N, Matrix.mul_apply, Finset.sum_apply, mul_comm,
      Pi.single_apply, Matrix.one_apply, eq_comm] using h
  have hdet : M.det ≠ 0 := by
    intro hz
    have h := congrArg Matrix.det hMN
    rw [Matrix.det_mul, hz, zero_mul, Matrix.det_one] at h
    exact zero_ne_one h
  have hint (i j : Fin n) : ∃ z : ℤ, M i j = z := by
    have hj : b j ∈ (integerLattice n : Set (Fin n → ℝ)) := by
      rw [hb]
      exact Submodule.subset_span ⟨j, rfl⟩
    exact hj i
  choose a ha using hint
  let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of a
  have hM : M = (Int.castRingHom ℝ).mapMatrix A := by
    ext i j
    exact ha i j
  have hd : M.det = (A.det : ℝ) := by
    rw [hM]
    exact ((Int.castRingHom ℝ).map_det A).symm
  have hne : A.det ≠ 0 := by
    intro hz
    apply hdet
    rw [hd, hz, Int.cast_zero]
  have hpos : (0 : ℤ) < |A.det| := abs_pos.mpr hne
  have hle : (1 : ℤ) ≤ |A.det| := by omega
  change (1 : ℝ) ≤ |M.det|
  rw [hd]
  exact_mod_cast hle

private lemma integer_covolume_one (n : ℕ) :
    latticeCovolume (integerLattice n) = 1 := by
  classical
  let C := {r : ℝ | ∃ b : Module.Basis (Fin n) ℝ (Fin n → ℝ),
    (integerLattice n : Set (Fin n → ℝ)) =
      (Submodule.span ℤ (Set.range b) : Set (Fin n → ℝ)) ∧
    r = |Matrix.det (Matrix.of (fun i j => b j i))|}
  have hone : (1 : ℝ) ∈ C := by
    refine ⟨Pi.basisFun ℝ (Fin n), integer_basis_span n, ?_⟩
    have he :
        Matrix.of (fun i j => Pi.basisFun ℝ (Fin n) j i) =
          (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j
      simp [Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply, eq_comm]
    rw [he, Matrix.det_one, abs_one]
  have hlower : ∀ r ∈ C, (1 : ℝ) ≤ r := by
    rintro r ⟨b, hb, rfl⟩
    exact integer_basis_det_lower b hb
  change sInf C = (1 : ℝ)
  exact le_antisymm (csInf_le ⟨1, hlower⟩ hone)
    (le_csInf ⟨1, hone⟩ hlower)

private lemma integer_normalized_volume {n : ℕ} (P : Set (Fin n → ℝ)) :
    normalizedLatticeVolume (integerLattice n) P = volume.real P := by
  rw [normalizedLatticeVolume, integer_covolume_one, div_one]

section AffineCoordinates

variable {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

private lemma coordinate_mix (f : E →ᵃ[ℝ] G) (x y : E)
    {a b : ℝ} (hab : a + b = 1) :
    f (a • x + b • y) = a • f x + b • f y := by
  rw [affine_value f (a • x + b • y), affine_value f x, affine_value f y,
    map_add, map_smul, map_smul]
  calc
    _ = a • f.linear x + b • f.linear y + (a + b) • f 0 := by
      rw [hab, one_smul]
    _ = _ := by module

private lemma coordinate_reflect (f : E →ᵃ[ℝ] G) (o x : E) :
    f ((2 : ℝ) • o - x) = (2 : ℝ) • f o - f x := by
  rw [affine_value f ((2 : ℝ) • o - x), affine_value f o,
    affine_value f x, map_sub, map_smul]
  module

private lemma coordinate_continuous [FiniteDimensional ℝ E]
    (f : E →ᵃ[ℝ] G) : Continuous f := by
  have he : (f : E → G) = fun x => f.linear x + f 0 :=
    funext (affine_value f)
  rw [he]
  exact f.linear.continuous_of_finiteDimensional.add continuous_const

private lemma coordinate_mem (e : E ≃ᵃ[ℝ] G) (P : Set E) (x : E) :
    e x ∈ e '' P ↔ x ∈ P := by
  constructor
  · rintro ⟨y, hy, he⟩
    rwa [← e.injective he]
  · exact fun hx => ⟨x, hx, rfl⟩

private lemma coordinate_reflection_mem (e : E ≃ᵃ[ℝ] G)
    {P : Set E} {o : E}
    (ho : ∀ x, (2 : ℝ) • o - x ∈ P ↔ x ∈ P) (z : G) :
    (2 : ℝ) • e o - z ∈ e '' P ↔ z ∈ e '' P := by
  obtain ⟨x, rfl⟩ := e.surjective z
  have he : e ((2 : ℝ) • o - x) = (2 : ℝ) • e o - e x :=
    coordinate_reflect e.toAffineMap o x
  rw [← he, coordinate_mem, coordinate_mem]
  exact ho x

private lemma coordinate_extreme (e : E ≃ᵃ[ℝ] G)
    {P : Set E} {x : E} (hx : x ∈ P.extremePoints ℝ) :
    e x ∈ (e '' P).extremePoints ℝ := by
  refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ ⟨a, b, ha, hb, hab, he⟩
  have hm : e (a • u + b • v) = a • e u + b • e v :=
    coordinate_mix e.toAffineMap u v hab
  have hseg : x ∈ openSegment ℝ u v :=
    ⟨a, b, ha, hb, hab, e.injective (hm.trans he)⟩
  have h := hx.2 hu hv hseg
  grind

private lemma coordinate_geometry [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ G] (e : E ≃ᵃ[ℝ] G) {P : Set E}
    (hpoly : IsPolytope P) (hint : (interior P).Nonempty) :
    IsCompact (e '' P) ∧ Convex ℝ (e '' P) ∧
      (interior (e '' P)).Nonempty := by
  have hcompact : IsCompact P := by
    obtain ⟨S, rfl⟩ := hpoly
    first
    | exact S.finite_toSet.isCompact_convexHull ℝ
    | exact S.finite_toSet.isCompact_convexHull
  have hconv : Convex ℝ P := by
    obtain ⟨S, rfl⟩ := hpoly
    exact convex_convexHull ℝ _
  refine ⟨hcompact.image (coordinate_continuous e.toAffineMap), ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    exact ⟨_, hconv hx hy ha hb hab, coordinate_mix e.toAffineMap x y hab⟩
  · obtain ⟨x, hx⟩ := hint
    have hopen : IsOpen (e.symm ⁻¹' interior P) :=
      isOpen_interior.preimage (coordinate_continuous e.symm.toAffineMap)
    have hsub : e.symm ⁻¹' interior P ⊆ e '' P := by
      intro z hz
      exact ⟨e.symm z, interior_subset hz, e.apply_symm_apply z⟩
    refine ⟨e x, interior_maximal hsub hopen ?_⟩
    change e.symm (e x) ∈ interior P
    simpa using hx

private lemma symmetric_image_of_reflection (f : E → G)
    (hf : ∀ o x, f ((2 : ℝ) • o - x) = (2 : ℝ) • f o - f x)
    {P : Set E} (hP : IsCentrallySymmetric P) :
    IsCentrallySymmetric (f '' P) := by
  obtain ⟨o, ho⟩ := hP
  have hforward (z : G) (hz : z ∈ f '' P) :
      (2 : ℝ) • f o - z ∈ f '' P := by
    obtain ⟨x, hx, rfl⟩ := hz
    exact ⟨_, (ho x).2 hx, hf o x⟩
  refine ⟨f o, fun z => ⟨?_, hforward z⟩⟩
  intro hz
  have h := hforward _ hz
  rwa [sub_sub_cancel] at h

private lemma coordinate_fiber_symmetric {m : ℕ}
    (e : E ≃ᵃ[ℝ] (G × (Fin m → ℝ))) {P F : Set E} (x : G)
    (hF : ∀ p, p ∈ F ↔ p ∈ P ∧ (e p).1 = x) :
    IsCentrallySymmetric F ↔
      IsCentrallySymmetric (sectionAt (e '' P) x) := by
  let j : (Fin m → ℝ) → E := fun q => e.symm (x, q)
  let π : E → (Fin m → ℝ) := fun p => (e p).2
  have hj (q : Fin m → ℝ) : e (j q) = (x, q) := e.apply_symm_apply _
  have hm (q : Fin m → ℝ) :
      j q ∈ F ↔ q ∈ sectionAt (e '' P) x := by
    rw [hF, hj]
    change (j q ∈ P ∧ x = x) ↔ (x, q) ∈ e '' P
    rw [← hj q, coordinate_mem]
    simp
  have himage : j '' sectionAt (e '' P) x = F := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact (hm q).2 hq
    · intro hp
      have he : j (π p) = p := by
        apply e.injective
        rw [hj]
        exact Prod.ext ((hF p).1 hp).2.symm rfl
      exact ⟨π p, (hm _).1 (he.symm ▸ hp), he⟩
  have hproj : π '' F = sectionAt (e '' P) x := by
    rw [← himage, ← Set.image_comp]
    have hid : π ∘ j = id := by
      ext q i
      simp [Function.comp, π, hj]
    rw [hid, Set.image_id]
  constructor
  · intro h
    rw [← hproj]
    apply symmetric_image_of_reflection π _ h
    intro o p
    exact congrArg Prod.snd (coordinate_reflect e.toAffineMap o p)
  · intro h
    rw [← himage]
    apply symmetric_image_of_reflection j _ h
    intro o p
    have he : (x, (2 : ℝ) • o - p) =
        (2 : ℝ) • (x, o) - (x, p) := by
      apply Prod.ext
      · change x = (2 : ℝ) • x - x
        rw [two_smul, add_sub_cancel_right]
      · rfl
    change e.symm (x, (2 : ℝ) • o - p) =
      (2 : ℝ) • e.symm (x, o) - e.symm (x, p)
    rw [he]
    exact coordinate_reflect e.symm.toAffineMap _ _

end AffineCoordinates

private lemma reflected_volume_eq {m : ℕ} {A B : Set (Fin m → ℝ)}
    (c : Fin m → ℝ) (href : ∀ x, c - x ∈ B ↔ x ∈ A) :
    volume.real A = volume.real B := by
  have he : A = (-1 : ℝ) • ((fun x => x + c) ⁻¹' B) := by
    ext x
    rw [← href x]
    constructor
    · intro hx
      refine ⟨-x, ?_, by simp⟩
      change -x + c ∈ B
      rwa [add_comm, ← sub_eq_add_neg]
    · rintro ⟨y, hy, rfl⟩
      change y + c ∈ B at hy
      change c - (-1 : ℝ) • y ∈ B
      rw [neg_one_smul, sub_neg_eq_add, add_comm]
      exact hy
  have ht : volume ((fun x => x + c) ⁻¹' B) = volume B := by
    first
    | exact measure_preimage_add_right _ _
    | exact measure_preimage_add_right _ _ _
    | simp
  unfold Measure.real
  rw [he, Measure.addHaar_smul, ht]
  simp [abs_pow]

private lemma symmetric_slack_center {n : ℕ}
    {P : Set (Fin n → ℝ)} {o : Fin n → ℝ}
    (ho : ∀ x, (2 : ℝ) • o - x ∈ P ↔ x ∈ P)
    (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ) (hg : IsNormalizedFacetSlack P g) :
    2 * g o = 1 := by
  obtain ⟨p, hp, hp0⟩ := hg.2.1
  obtain ⟨q, hq, hq1⟩ := hg.2.2.1
  have h1 := (hg.1 _ ((ho p).2 hp)).2
  have h2 := (hg.1 _ ((ho q).2 hq)).1
  have hp' := affine_double_value g
    (show (2 : ℝ) • o - p + p = (2 : ℝ) • o by abel)
  have hq' := affine_double_value g
    (show (2 : ℝ) • o - q + q = (2 : ℝ) • o by abel)
  linarith

section FaceTransport

variable {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

private lemma embedding_affine_dim (f : E →ᵃ[ℝ] G)
    (hi : Function.Injective f) (S : Set E) :
    affineDim (f '' S) = affineDim S := by
  have hd (x y : E) : f x - f y = f.linear (x - y) := by
    rw [affine_value f x, affine_value f y, map_sub]
    abel
  have hinj : Function.Injective f.linear := by
    intro x y he
    apply hi
    rw [affine_value f x, affine_value f y, he]
  have hdiff :
      (f '' S) -ᵥ (f '' S) = f.linear '' (S -ᵥ S) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨x - y, ⟨x, hx, y, hy, rfl⟩, (hd x y).symm⟩
    · rintro _ ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      exact ⟨f x, ⟨x, hx, rfl⟩, f y, ⟨y, hy, rfl⟩, hd x y⟩
  let L := f.linear.comp (vectorSpan ℝ S).subtype
  have hL : Function.Injective L := by
    intro x y h
    exact Subtype.ext (hinj h)
  have hspan : vectorSpan ℝ (f '' S) = LinearMap.range L := by
    change Submodule.span ℝ ((f '' S) -ᵥ (f '' S)) = _
    rw [hdiff, ← Submodule.map_span]
    change (vectorSpan ℝ S).map f.linear = LinearMap.range L
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, x.property, rfl⟩
  unfold affineDim
  rw [hspan]
  exact (LinearEquiv.ofInjective L hL).finrank_eq.symm

private lemma embedding_extreme_ncard (f : E →ᵃ[ℝ] G)
    (hi : Function.Injective f) (S : Set E) :
    ((f '' S).extremePoints ℝ).ncard = (S.extremePoints ℝ).ncard := by
  have he : (f '' S).extremePoints ℝ = f '' (S.extremePoints ℝ) := by
    apply Set.Subset.antisymm
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := hz.1
      refine ⟨x, ⟨hx, ?_⟩, rfl⟩
      rintro u hu v hv ⟨a, b, ha, hb, hab, habx⟩
      have hseg : f x ∈ openSegment ℝ (f u) (f v) := by
        refine ⟨a, b, ha, hb, hab, ?_⟩
        rw [← coordinate_mix f u v hab, habx]
      have h := hz.2 (show f u ∈ f '' S from ⟨u, hu, rfl⟩)
        (show f v ∈ f '' S from ⟨v, hv, rfl⟩) hseg
      simpa only [hi.eq_iff] using h
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ ⟨a, b, ha, hb, hab, he⟩
      have hseg : x ∈ openSegment ℝ u v :=
        ⟨a, b, ha, hb, hab, hi ((coordinate_mix f u v hab).trans he)⟩
      have h := hx.2 hu hv hseg
      grind
  rw [he]
  exact Set.ncard_image_of_injective _ hi

private lemma exposed_face_trans {P B F : Set E}
    (hP : IsPolytope P) (hB : IsFace P B) (hF : IsFace B F) :
    IsFace P F := by
  obtain ⟨S, hS⟩ := hP
  obtain ⟨hBP, _, g, hg, heB⟩ := hB
  obtain ⟨hFB, hne, f, hf, heF⟩ := hF
  obtain ⟨c, hc⟩ :=
    (S.finite_toSet.image (fun x => -f x / g x)).bddAbove
  let l := f + c • g
  have hlS : (S : Set E) ⊆ {x | 0 ≤ l x} := by
    intro x hx
    have hxP : x ∈ P := by
      rw [hS]
      exact subset_convexHull ℝ _ hx
    change 0 ≤ f x + c * g x
    by_cases h0 : g x = 0
    · have hxB : x ∈ B := by
        rw [heB]
        exact ⟨hxP, h0⟩
      rw [h0, mul_zero, add_zero]
      exact hf x hxB
    · have hp := lt_of_le_of_ne (hg x hxP) (Ne.symm h0)
      have hle : -f x / g x ≤ c := hc ⟨x, hx, rfl⟩
      linarith [(div_le_iff₀ hp).mp hle]
  have hlc : Convex ℝ {x | 0 ≤ l x} := by
    intro x hx y hy a b ha hb hab
    change 0 ≤ l (a • x + b • y)
    rw [affine_mix_value l x y hab]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have hl : ∀ x ∈ P, 0 ≤ l x := by
    intro x hx
    rw [hS] at hx
    exact convexHull_min hlS hlc hx
  refine ⟨hFB.trans hBP, hne, l + g, ?_, ?_⟩
  · intro x hx
    exact add_nonneg (hl x hx) (hg x hx)
  · ext x
    constructor
    · intro hx
      have hxB := hFB hx
      have hxP := hBP hxB
      rw [heF] at hx
      rw [heB] at hxB
      refine ⟨hxP, ?_⟩
      change f x + c * g x + g x = 0
      rw [hx.2, hxB.2]
      ring
    · rintro ⟨hx, he⟩
      change l x + g x = 0 at he
      have hg0 : g x = 0 := by linarith [hl x hx, hg x hx]
      have hxB : x ∈ B := by
        rw [heB]
        exact ⟨hx, hg0⟩
      rw [heF]
      refine ⟨hxB, ?_⟩
      change f x + c * g x + g x = 0 at he
      rw [hg0] at he
      linarith

private lemma embedding_face (j : E →ᵃ[ℝ] G) (π : G →ᵃ[ℝ] E)
    (hleft : ∀ x, π (j x) = x)
    {Q A : Set E} (hA : IsFace Q A) :
    IsFace (j '' Q) (j '' A) := by
  obtain ⟨hsub, hne, f, hf, he⟩ := hA
  refine ⟨Set.image_mono hsub, hne.image j, f.comp π, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    change 0 ≤ f (π (j x))
    rw [hleft]
    exact hf x hx
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, hsub hx, rfl⟩, ?_⟩
      change f (π (j x)) = 0
      rw [hleft]
      rw [he] at hx
      exact hx.2
    · rintro ⟨⟨x, hx, rfl⟩, hz⟩
      change f (π (j x)) = 0 at hz
      rw [hleft] at hz
      refine ⟨x, ?_, rfl⟩
      rw [he]
      exact ⟨hx, hz⟩

private lemma embedding_pull_two_face (j : E →ᵃ[ℝ] G)
    (hi : Function.Injective j)
    {Q : Set E} {P F : Set G}
    (hQP : j '' Q ⊆ P) (hF : IsTwoFace P F)
    (hsub : F ⊆ j '' Q) :
    ∃ A : Set E, IsTwoFace Q A ∧ j '' A = F := by
  obtain ⟨_, hne, f, hf, he⟩ := hF.1
  let A := {x ∈ Q | f (j x) = 0}
  have him : j '' A = F := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rw [he]
      exact ⟨hQP ⟨x, hx.1, rfl⟩, hx.2⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := hsub hy
      rw [he] at hy
      exact ⟨x, ⟨hx, hy.2⟩, rfl⟩
  have hneA : A.Nonempty := by
    obtain ⟨y, hy⟩ := hne
    rw [← him] at hy
    obtain ⟨x, hx, _⟩ := hy
    exact ⟨x, hx⟩
  refine ⟨A, ⟨⟨fun _ hx => hx.1, hneA, f.comp j, ?_, rfl⟩, ?_⟩, him⟩
  · intro x hx
    exact hf _ (hQP ⟨x, hx, rfl⟩)
  · rw [← embedding_affine_dim j hi A, him]
    exact hF.2

private lemma box_embedding_face {ι : Type*} [Fintype ι]
    (f : (ι → ℝ) →ᵃ[ℝ] E) (hi : Function.Injective f)
    {F : Set E} (hf : f '' coeffBox ι = F) :
    IsParallelotopeFace F := by
  classical
  have hspan : vectorSpan ℝ (coeffBox ι) = ⊤ := by
    apply top_unique
    intro x _
    have he : (∑ i, x i • (Pi.single i 1 : ι → ℝ)) = x := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [← he]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    have hi' : (Pi.single i 1 : ι → ℝ) ∈ coeffBox ι := by
      intro j
      by_cases h : j = i <;> simp [Pi.single_apply, h, Ne.symm]
    have hzero : (0 : ι → ℝ) ∈ coeffBox ι := by
      intro j
      simp
    have hmem : (Pi.single i 1 : ι → ℝ) - 0 ∈ vectorSpan ℝ (coeffBox ι) := by
      change _ ∈ Submodule.span ℝ (coeffBox ι -ᵥ coeffBox ι)
      exact Submodule.subset_span ⟨_, hi', _, hzero, rfl⟩
    simpa using hmem
  have hdim : affineDim F = Fintype.card ι := by
    rw [← hf, embedding_affine_dim f hi]
    exact (congrArg
      (fun U : Submodule ℝ (ι → ℝ) => Module.finrank ℝ U) hspan).trans
        (by simp)
  let e : Fin (affineDim F) ≃ ι :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, hdim])
  let L : (Fin (affineDim F) → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    LinearMap.pi fun i => LinearMap.proj (e.symm i)
  have hL : Function.Injective L := by
    intro x y h
    ext i
    have he := congrFun h (e i)
    change x (e.symm (e i)) = y (e.symm (e i)) at he
    simpa using he
  have him : L '' unitCube (affineDim F) = coeffBox ι := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact fun i => hx (e.symm i)
    · intro y hy
      refine ⟨fun i => y (e i), fun i => hy (e i), ?_⟩
      ext i
      change y (e (e.symm i)) = y i
      rw [e.apply_symm_apply]
  refine ⟨f.comp L.toAffineMap, hi.comp hL, ?_⟩
  change (f ∘ L) '' unitCube (affineDim F) = F
  rw [Set.image_comp, him, hf]

private lemma box_exposed_face {ι : Type*} [Fintype ι]
    (f : (ι → ℝ) →ᵃ[ℝ] E) (hi : Function.Injective f)
    {P F : Set E} (hf : f '' coeffBox ι = P)
    (hF : IsFace P F) : IsParallelotopeFace F := by
  classical
  subst P
  obtain ⟨_, ⟨p, hp⟩, φ, hφ, heF⟩ := hF
  rw [heF] at hp
  obtain ⟨⟨u, hu, rfl⟩, hu0⟩ := hp
  let g := φ.comp f
  let d : ι → ℝ := fun i => g.linear (Pi.single i 1)
  have hgu : g u = 0 := hu0
  have hopt (x : ι → ℝ) (hx : x ∈ coeffBox ι) (hx0 : g x = 0)
      (i : ι) (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
      0 ≤ (a - x i) * d i := by
    have hy : x + (a - x i) • (Pi.single i 1 : ι → ℝ) ∈ coeffBox ι := by
      intro j
      by_cases hji : j = i
      · subst j
        simpa [Pi.single_apply] using ha
      · simpa [Pi.single_apply, hji, Ne.symm hji] using hx j
    have h : 0 ≤ g (x + (a - x i) • (Pi.single i 1 : ι → ℝ)) :=
      hφ _ ⟨_, hy, rfl⟩
    rw [affine_value g _, map_add, map_smul, smul_eq_mul] at h
    rw [affine_value g x] at hx0
    dsimp [d]
    linarith
  have hfixed (x : ι → ℝ) (hx : x ∈ coeffBox ι) (hx0 : g x = 0)
      (i : ι) (hi' : d i ≠ 0) : x i = u i := by
    have hz : (x i - u i) * d i = 0 := by
      linarith [hopt x hx hx0 i (u i) (hu i),
        hopt u hu hgu i (x i) (hx i)]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hi')
  let A := {i : ι // d i = 0}
  let L : (A → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun z i => if h : d i = 0 then z ⟨i, h⟩ else 0
      map_add' := by
        intro z w
        funext i
        by_cases h : d i = 0 <;> simp [h]
      map_smul' := by
        intro r z
        funext i
        by_cases h : d i = 0 <;> simp [h] }
  let b : ι → ℝ := fun i => if d i = 0 then 0 else u i
  let J : (A → ℝ) →ᵃ[ℝ] (ι → ℝ) :=
    { toFun := fun z => L z + b
      linear := L
      map_vadd' := by
        intro x y
        simp only [vadd_eq_add, map_add, add_assoc] }
  have hJ (z : A → ℝ) (i : ι) :
      J z i = if h : d i = 0 then z ⟨i, h⟩ else u i := by
    change (if h : d i = 0 then z ⟨i, h⟩ else 0) +
      (if d i = 0 then 0 else u i) = _
    split_ifs <;> simp
  have hJi : Function.Injective J := by
    intro z w he
    funext i
    have h := congrFun he i.val
    rw [hJ, hJ, dif_pos i.property, dif_pos i.property] at h
    exact h
  have hsum (x : ι → ℝ) : g.linear x = ∑ i, x i * d i := by
    have he : (∑ i, x i • (Pi.single i 1 : ι → ℝ)) = x := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    calc
      g.linear x = g.linear (∑ i, x i • (Pi.single i 1 : ι → ℝ)) := by rw [he]
      _ = _ := by simp [map_sum, d]
  apply box_embedding_face (f.comp J) (hi.comp hJi)
  change (f ∘ J) '' coeffBox A = F
  rw [heF]
  apply Set.Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨⟨J z, ?_, rfl⟩, ?_⟩
    · intro i
      rw [hJ]
      by_cases h : d i = 0
      · rw [dif_pos h]
        exact hz ⟨i, h⟩
      · rw [dif_neg h]
        exact hu i
    · have he : g.linear (J z) = g.linear u := by
        rw [hsum, hsum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hJ]
        by_cases h : d i = 0 <;> simp [h]
      change g (J z) = 0
      rw [affine_value g (J z), he, ← affine_value g u]
      exact hgu
  · rintro _ ⟨⟨x, hx, rfl⟩, hx0⟩
    let z : A → ℝ := fun i => x i.val
    have he : J z = x := by
      funext i
      rw [hJ]
      by_cases h : d i = 0
      · rw [dif_pos h]
      · rw [dif_neg h]
        exact (hfixed x hx hx0 i h).symm
    refine ⟨z, fun i => hx i.val, ?_⟩
    change f (J z) = f x
    rw [he]

end FaceTransport

private lemma lattice_basis_span_image {n : ℕ}
    (e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (b : Module.Basis (Fin n) ℝ (Fin n → ℝ)) :
    e '' (Submodule.span ℤ (Set.range b) : Set (Fin n → ℝ)) =
      (Submodule.span ℤ (Set.range (b.map e)) : Set (Fin n → ℝ)) := by
  let L := e.toLinearMap.restrictScalars ℤ
  have hr : L '' Set.range b = Set.range (b.map e) := by
    rw [← Set.range_comp]
    have he : L ∘ b = ⇑(b.map e) := by
      funext i
      change e (b i) = b.map e i
      simp
    rw [he]
  have hm := Submodule.map_span L (Set.range b)
  rw [hr] at hm
  exact congrArg
    (fun U : Submodule ℤ (Fin n → ℝ) => (U : Set (Fin n → ℝ))) hm

private lemma lattice_basis_det_image {n : ℕ}
    (e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (b : Module.Basis (Fin n) ℝ (Fin n → ℝ)) :
    |Matrix.det (Matrix.of (fun i j => b.map e j i))| =
      |LinearMap.det e.toLinearMap| *
        |Matrix.det (Matrix.of (fun i j => b j i))| := by
  classical
  let a := Pi.basisFun ℝ (Fin n)
  let t := a.equiv b (Equiv.refl (Fin n))
  have ht (j : Fin n) : t (a j) = b j := by
    simp [t]
  have h₁ :
      LinearMap.toMatrix a a t.toLinearMap =
        Matrix.of (fun i j => b j i) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change a.repr (t (a j)) i = b j i
    rw [ht] <;> simp [a]
  have h₂ :
      LinearMap.toMatrix a a (e.toLinearMap.comp t.toLinearMap) =
        Matrix.of (fun i j => b.map e j i) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change a.repr (e (t (a j))) i = b.map e j i
    rw [ht] <;> simp [a]
  rw [← h₂, ← h₁, LinearMap.det_toMatrix, LinearMap.det_toMatrix,
    LinearMap.det_comp, abs_mul]

private lemma lattice_covolume_coordinates {n : ℕ}
    {Λ : AddSubgroup (Fin n → ℝ)}
    (e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (he : e '' (Λ : Set (Fin n → ℝ)) =
      (integerLattice n : Set (Fin n → ℝ))) :
    |LinearMap.det e.toLinearMap| * latticeCovolume Λ = 1 := by
  classical
  let b := (Pi.basisFun ℝ (Fin n)).map e.symm
  let C := {r : ℝ | ∃ a : Module.Basis (Fin n) ℝ (Fin n → ℝ),
    (Λ : Set (Fin n → ℝ)) =
      (Submodule.span ℤ (Set.range a) : Set (Fin n → ℝ)) ∧
    r = |Matrix.det (Matrix.of (fun i j => a j i))|}
  let D := |Matrix.det (Matrix.of (fun i j => b j i))|
  have hb : (Λ : Set (Fin n → ℝ)) =
      (Submodule.span ℤ (Set.range b) : Set (Fin n → ℝ)) := by
    have hinv : e.symm '' (integerLattice n : Set (Fin n → ℝ)) =
        (Λ : Set (Fin n → ℝ)) := by
      rw [← he]
      ext x
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        simpa using hy
      · intro hx
        exact ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
    rw [← hinv, integer_basis_span]
    exact lattice_basis_span_image e.symm (Pi.basisFun ℝ (Fin n))
  have hD : D ∈ C := ⟨b, hb, rfl⟩
  have hone : |LinearMap.det e.toLinearMap| * D = 1 := by
    unfold D
    rw [← lattice_basis_det_image]
    have hI :
        Matrix.of (fun i j => b.map e j i) =
          (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j
      simp [b, Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply, eq_comm]
    rw [hI, Matrix.det_one, abs_one]
  have hpos : 0 < |LinearMap.det e.toLinearMap| := by
    by_contra! h
    have hz := le_antisymm h (abs_nonneg _)
    rw [hz, zero_mul] at hone
    exact zero_ne_one hone
  have hmin : ∀ r ∈ C, D ≤ r := by
    rintro r ⟨a, ha, rfl⟩
    have hspan : (integerLattice n : Set (Fin n → ℝ)) =
        (Submodule.span ℤ (Set.range (a.map e)) : Set (Fin n → ℝ)) := by
      rw [← he, ha]
      exact lattice_basis_span_image e a
    apply le_of_mul_le_mul_left _ hpos
    rw [hone, ← lattice_basis_det_image]
    exact integer_basis_det_lower _ hspan
  have hcov : latticeCovolume Λ = D := by
    change sInf C = D
    exact le_antisymm (csInf_le ⟨D, hmin⟩ hD)
      (le_csInf ⟨D, hD⟩ hmin)
  rw [hcov]
  exact hone

private lemma lattice_affine_coordinate_volume {n : ℕ}
    {Λ : AddSubgroup (Fin n → ℝ)}
    (e : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ))
    (he : e.linear '' (Λ : Set (Fin n → ℝ)) =
      (integerLattice n : Set (Fin n → ℝ)))
    (P : Set (Fin n → ℝ)) :
    volume.real (e '' P) = normalizedLatticeVolume Λ P := by
  have hprod := lattice_covolume_coordinates e.linear he
  have hne : latticeCovolume Λ ≠ 0 := by
    intro h
    rw [h, mul_zero] at hprod
    exact zero_ne_one hprod
  have ha (x : Fin n → ℝ) : e x = e.linear x + e 0 :=
    affine_value e.toAffineMap x
  have hset :
      (fun z => z + e 0) ⁻¹' (e '' P) = e.linear.toLinearMap '' P := by
    ext z
    constructor
    · rintro ⟨x, hx, he'⟩
      change e x = z + e 0 at he'
      rw [ha] at he'
      exact ⟨x, hx, add_right_cancel he'⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, ha x⟩
  have ht : volume ((fun z => z + e 0) ⁻¹' (e '' P)) = volume (e '' P) := by
    first
    | exact measure_preimage_add_right _ _
    | exact measure_preimage_add_right _ _ _
    | simp
  unfold normalizedLatticeVolume Measure.real
  rw [← ht, hset, Measure.addHaar_image_linearMap,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  apply (eq_div_iff hne).2
  calc
    _ = (volume P).toReal *
        (|LinearMap.det e.linear.toLinearMap| * latticeCovolume Λ) := by ring
    _ = _ := by rw [hprod, mul_one]

private lemma compact_extreme_witness {n : ℕ}
    {S : Set (Fin n → ℝ)} (hc : IsCompact S) (hne : S.Nonempty) :
    (S.extremePoints ℝ).Nonempty := by
  classical
  let f : (Fin n → ℝ) → ℝ := fun x => ∑ i, (x i) ^ 2
  have hf : Continuous f := by
    unfold f
    fun_prop
  obtain ⟨x, hx, hmax⟩ := hc.exists_isMaxOn hne hf.continuousOn
  refine ⟨x, hx, ?_⟩
  rintro u hu v hv ⟨a, b, ha, hb, hab, he⟩
  have huv : u = v := by
    by_contra hne'
    have hdiff : ∃ i, u i ≠ v i := by
      by_contra! h
      exact hne' (funext h)
    obtain ⟨j, hj⟩ := hdiff
    have hidentity (i : Fin n) :
        a * (u i) ^ 2 + b * (v i) ^ 2 -
          (a * u i + b * v i) ^ 2 =
          a * b * (u i - v i) ^ 2 := by
      rw [show b = 1 - a by linarith]
      ring
    have hlt : f x < a * f u + b * f v := by
      rw [← he]
      unfold f
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      apply Finset.sum_lt_sum
      · intro i _
        apply sub_nonneg.mp
        rw [hidentity]
        exact mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg _)
      · refine ⟨j, Finset.mem_univ _, sub_pos.mp ?_⟩
        rw [hidentity]
        exact mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hj))
    have hle := add_le_add
      (mul_le_mul_of_nonneg_left (show f u ≤ f x from hmax hu) ha.le)
      (mul_le_mul_of_nonneg_left (show f v ≤ f x from hmax hv) hb.le)
    rw [← add_mul, hab, one_mul] at hle
    exact hlt.not_ge hle
  subst v
  rw [← add_smul, hab, one_smul] at he
  grind

private lemma normalized_max_vertex {n : ℕ}
    {P : Set (Fin n → ℝ)} (hP : IsPolytope P)
    (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ) (hg : IsNormalizedFacetSlack P g) :
    ∃ x ∈ P.extremePoints ℝ, g x = 1 := by
  have hc : IsCompact P := by
    obtain ⟨S, rfl⟩ := hP
    first
    | exact S.finite_toSet.isCompact_convexHull ℝ
    | exact S.finite_toSet.isCompact_convexHull
  let U := {x ∈ P | g x = 1}
  have hUc : IsCompact U := by
    apply hc.of_isClosed_subset
    · exact hc.isClosed.inter (isClosed_eq (coordinate_continuous g) continuous_const)
    · exact fun _ hx => hx.1
  have hUne : U.Nonempty := by
    obtain ⟨x, hx, hx1⟩ := hg.2.2.1
    exact ⟨x, hx, hx1⟩
  obtain ⟨x, hx⟩ := compact_extreme_witness hUc hUne
  have hx1 : g x = 1 := hx.1.2
  refine ⟨x, ⟨hx.1.1, ?_⟩, hx1⟩
  rintro u hu v hv ⟨a, b, ha, hb, hab, he⟩
  have hm : a * g u + b * g v = 1 := by
    rw [← affine_mix_value g u v hab, he, hx1]
  have hu' := sub_nonneg.mpr (hg.1 u hu).2
  have hv' := sub_nonneg.mpr (hg.1 v hv).2
  have h₁ : a * (1 - g u) = 0 := by
    linarith [mul_nonneg ha.le hu', mul_nonneg hb.le hv']
  have h₂ : b * (1 - g v) = 0 := by
    linarith
  have hu1 : g u = 1 :=
    (sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left ha.ne')).symm
  have hv1 : g v = 1 :=
    (sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_left hb.ne')).symm
  exact hx.2 (show u ∈ U from ⟨hu, hu1⟩)
    (show v ∈ U from ⟨hv, hv1⟩) ⟨a, b, ha, hb, hab, he⟩

private lemma zero_section_extreme {m : ℕ}
    {T : Set (ℝ × (Fin m → ℝ))}
    (hmin : ∀ z ∈ T, 0 ≤ z.1)
    {y : Fin m → ℝ} (hy : y ∈ (sectionAt T 0).extremePoints ℝ) :
    ((0 : ℝ), y) ∈ T.extremePoints ℝ := by
  refine ⟨hy.1, ?_⟩
  rintro ⟨r, u⟩ hu ⟨s, v⟩ hv ⟨a, b, ha, hb, hab, he⟩
  have hr : 0 ≤ r := hmin _ hu
  have hs : 0 ≤ s := hmin _ hv
  have hfirst : a * r + b * s = 0 := congrArg Prod.fst he
  have har : a * r = 0 := by
    linarith [mul_nonneg ha.le hr, mul_nonneg hb.le hs]
  have hbs : b * s = 0 := by linarith
  have hr0 := (mul_eq_zero.mp har).resolve_left ha.ne'
  have hs0 := (mul_eq_zero.mp hbs).resolve_left hb.ne'
  subst r
  subst s
  have h := hy.2 (show u ∈ sectionAt T 0 from hu)
    (show v ∈ sectionAt T 0 from hv)
    ⟨a, b, ha, hb, hab, congrArg Prod.snd he⟩
  simpa using h

private lemma integral_zero_section {n m : ℕ}
    {P : Set (Fin n → ℝ)}
    (e : (Fin n → ℝ) ≃ᵃ[ℝ] (ℝ × (Fin m → ℝ)))
    (hfull : IsFullDimPolytope (sectionAt (e '' P) 0))
    (hmin : ∀ x ∈ P, 0 ≤ (e x).1)
    (hint : ∀ x ∈ P.extremePoints ℝ, (e x).2 ∈ integerLattice m) :
    IsLatticePolytope (integerLattice m) (sectionAt (e '' P) 0) := by
  let Q := sectionAt (e '' P) 0
  have hTmin : ∀ z ∈ e '' P, 0 ≤ z.1 := by
    rintro _ ⟨x, hx, rfl⟩
    exact hmin x hx
  have hinv : e.symm '' (e '' P) = P := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
  have hvertices (y) (hy : y ∈ Q.extremePoints ℝ) :
      y ∈ integerLattice m := by
    have hx := coordinate_extreme e.symm (zero_section_extreme hTmin hy)
    rw [hinv] at hx
    have h := hint _ hx
    rw [e.apply_symm_apply] at h
    exact h
  have hc : IsCompact Q := by
    obtain ⟨S, hS⟩ := hfull.1
    change IsCompact (sectionAt (e '' P) 0)
    rw [hS]
    first
    | exact S.finite_toSet.isCompact_convexHull ℝ
    | exact S.finite_toSet.isCompact_convexHull
  have hne : Q.Nonempty := by
    obtain ⟨x, hx⟩ := hfull.2
    exact ⟨x, interior_subset hx⟩
  obtain ⟨v, hv⟩ := compact_extreme_witness hc hne
  refine ⟨hfull, ⟨Pi.basisFun ℝ (Fin m),
    (Pi.basisFun ℝ (Fin m)).linearIndependent, integer_basis_span m⟩,
    v, hv, ?_⟩
  intro y hy
  exact (integerLattice m).sub_mem (hvertices y hy) (hvertices v hv)

private lemma facet_integral_frame
    {n : ℕ} (hn : 2 ≤ n)
    {Λ : AddSubgroup (Fin n → ℝ)} {P : Set (Fin n → ℝ)}
    (hP : IsLatticePolytope Λ P)
    (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ) (hg : IsNormalizedFacetSlack P g) :
    ∃ (m : ℕ) (r : ℝ)
      (f : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ))
      (s : (Fin n → ℝ) ≃ᵃ[ℝ] (ℝ × (Fin m → ℝ))),
      1 ≤ m ∧ m < n ∧ 0 < r ∧
      f.linear '' (Λ : Set (Fin n → ℝ)) =
        (integerLattice n : Set (Fin n → ℝ)) ∧
      (∀ U : Set (Fin n → ℝ), volume.real (s '' U) = volume.real U) ∧
      (∀ x, (s (f x)).1 = g x * r) ∧
      IsFullDimPolytope (sectionAt ((f.trans s) '' P) 0) ∧
      ∀ x ∈ P.extremePoints ℝ,
        (∃ k : ℤ, (s (f x)).1 = (k : ℝ)) ∧
        (s (f x)).2 ∈ integerLattice m :=
  facet_integral_frame_export hn hP g hg

private lemma facet_lattice_normal_form
    {n : ℕ} (hn : 2 ≤ n)
    {Λ : AddSubgroup (Fin n → ℝ)} {P : Set (Fin n → ℝ)}
    (hP : IsLatticePolytope Λ P)
    (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ) (hg : IsNormalizedFacetSlack P g) :
    ∃ (m w : ℕ) (e : (Fin n → ℝ) ≃ᵃ[ℝ] (ℝ × (Fin m → ℝ))),
      1 ≤ m ∧ m < n ∧ 1 ≤ w ∧
      (∀ x, (e x).1 = g x * (w : ℝ)) ∧
      volume.real (e '' P) = normalizedLatticeVolume Λ P ∧
      IsLatticePolytope (integerLattice m) (sectionAt (e '' P) 0) ∧
      ∀ x ∈ P.extremePoints ℝ, ∃ j : ℕ, j ≤ w ∧ (e x).1 = (j : ℝ) := by
  obtain ⟨m, r, f, s, hm, hlt, hr, hf, hs, hfirst, hfull, hint⟩ :=
    facet_integral_frame hn hP g hg
  let e := f.trans s
  have hcoord (x : Fin n → ℝ) : (e x).1 = g x * r := hfirst x
  have hmin (x) (hx : x ∈ P) : 0 ≤ (e x).1 := by
    rw [hcoord]
    exact mul_nonneg (hg.1 x hx).1 hr.le
  have hnat (x) (hx : x ∈ P.extremePoints ℝ) :
      ∃ j : ℕ, (e x).1 = (j : ℝ) := by
    obtain ⟨k, hk⟩ := (hint x hx).1
    change (e x).1 = (k : ℝ) at hk
    have hk' := hmin x hx.1
    rw [hk] at hk'
    have hk0 : 0 ≤ k := by exact_mod_cast hk'
    refine ⟨k.toNat, hk.trans ?_⟩
    exact_mod_cast (Int.toNat_of_nonneg hk0).symm
  obtain ⟨p, hp, hp1⟩ := normalized_max_vertex hP.1.1 g hg
  obtain ⟨w, hw⟩ := hnat p hp
  rw [hcoord, hp1, one_mul] at hw
  have hwpos : 1 ≤ w := by
    have h : (0 : ℝ) < w := hw ▸ hr
    exact_mod_cast h
  have hvol : volume.real (e '' P) = normalizedLatticeVolume Λ P := by
    change volume.real ((s ∘ f) '' P) = normalizedLatticeVolume Λ P
    rw [Set.image_comp, hs]
    exact lattice_affine_coordinate_volume f hf P
  have hQ := integral_zero_section e hfull hmin
    (fun x hx => (hint x hx).2)
  refine ⟨m, w, e, hm, hlt, hwpos, ?_, hvol, hQ, ?_⟩
  · intro x
    rw [hcoord, hw]
  · intro x hx
    obtain ⟨j, hj⟩ := hnat x hx
    refine ⟨j, ?_, hj⟩
    have hle : (j : ℝ) ≤ (w : ℝ) := by
      rw [← hj, hcoord, ← hw]
      exact mul_le_of_le_one_left hr.le (hg.1 x hx.1).2
    exact_mod_cast hle

private lemma facet_lattice_chart
    {n : ℕ} (hn : 1 ≤ n)
    {Λ : AddSubgroup (Fin n → ℝ)} {P F : Set (Fin n → ℝ)}
    (hP : IsLatticePolytope Λ P) (hnt : HasNoTriangularTwoFace P)
    (hF : IsTwoFace P F)
    (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ) (hg : IsNormalizedFacetSlack P g)
    (hsub : F ⊆ {x ∈ P | g x = 0}) :
    ∃ (m w : ℕ) (e : (Fin n → ℝ) ≃ᵃ[ℝ] (ℝ × (Fin m → ℝ))),
      1 ≤ m ∧ m < n ∧ 1 ≤ w ∧
      (∀ x, (e x).1 = g x * (w : ℝ)) ∧
      volume.real (e '' P) = normalizedLatticeVolume Λ P ∧
      IsLatticePolytope (integerLattice m) (sectionAt (e '' P) 0) ∧
      HasNoTriangularTwoFace (sectionAt (e '' P) 0) ∧
      (¬ IsParallelogram F → ¬ IsParallelotope (sectionAt (e '' P) 0)) ∧
      (5 ≤ (F.extremePoints ℝ).ncard →
        ∃ G : Set (Fin m → ℝ), IsTwoFace (sectionAt (e '' P) 0) G ∧
          5 ≤ (G.extremePoints ℝ).ncard) ∧
      ∀ x ∈ P.extremePoints ℝ, ∃ j : ℕ, j ≤ w ∧ (e x).1 = (j : ℝ) := by
  have hn2 : 2 ≤ n := by
    have hd : affineDim F ≤ n := by
      unfold affineDim
      simpa using (Submodule.finrank_le (vectorSpan ℝ F))
    rw [hF.2] at hd
    exact hd
  obtain ⟨m, w, e, hm, hlt, hw, hfirst, hvol, hQ, hlevels⟩ :=
    facet_lattice_normal_form hn2 hP g hg
  let Q := sectionAt (e '' P) 0
  let j : (Fin m → ℝ) →ᵃ[ℝ] (Fin n → ℝ) :=
    e.symm.toAffineMap.comp (LinearMap.inr ℝ ℝ (Fin m → ℝ)).toAffineMap
  let π : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ) :=
    (LinearMap.snd ℝ ℝ (Fin m → ℝ)).toAffineMap.comp e.toAffineMap
  have hj (x : Fin m → ℝ) : e (j x) = ((0 : ℝ), x) :=
    e.apply_symm_apply _
  have hleft (x : Fin m → ℝ) : π (j x) = x :=
    congrArg Prod.snd (hj x)
  have hji : Function.Injective j := by
    intro x y he
    have h := congrArg π he
    rwa [hleft, hleft] at h
  have hwpos : (0 : ℝ) < w := by exact_mod_cast hw
  have him : j '' Q = {x ∈ P | g x = 0} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : e (j y) ∈ e '' P := by
        rw [hj]
        exact hy
      have hz : g (j y) * (w : ℝ) = 0 := by
        rw [← hfirst, hj]
      exact ⟨(coordinate_mem e P _).mp hy',
        (mul_eq_zero.mp hz).resolve_right hwpos.ne'⟩
    · rintro ⟨hx, hx0⟩
      have he : e x = ((0 : ℝ), (e x).2) := by
        apply Prod.ext
        · change (e x).1 = 0
          rw [hfirst, hx0, zero_mul]
        · rfl
      refine ⟨(e x).2, ?_, e.injective ((hj _).trans he.symm)⟩
      change ((0 : ℝ), (e x).2) ∈ e '' P
      exact ⟨x, hx, he⟩
  have hB : IsFace P (j '' Q) := by
    rw [him]
    exact hg.2.2.2.1
  have hsub' : F ⊆ j '' Q := by
    rw [him]
    exact hsub
  obtain ⟨A, hA, hAF⟩ :=
    embedding_pull_two_face j hji hB.1 hF hsub'
  refine ⟨m, w, e, hm, hlt, hw, hfirst, hvol, hQ, ?_, ?_, ?_, hlevels⟩
  · intro G hG
    have hGP : IsTwoFace P (j '' G) :=
      ⟨exposed_face_trans hP.1.1 hB (embedding_face j π hleft hG.1),
        (embedding_affine_dim j hji G).trans hG.2⟩
    have hcard := hnt _ hGP
    rw [embedding_extreme_ncard j hji G] at hcard
    exact hcard
  · intro hnp hpar
    obtain ⟨a, ha⟩ := hpar
    let f := j.comp a.toAffineMap
    have hf : f '' coeffBox (Fin m) = j '' Q := by
      change (j ∘ a) '' unitCube m = j '' Q
      rw [Set.image_comp, ha]
    have hi : Function.Injective f := hji.comp a.injective
    have hface : IsFace (j '' Q) F := by
      rw [← hAF]
      exact embedding_face j π hleft hA.1
    exact hnp ⟨hF.2, box_exposed_face f hi hf hface⟩
  · intro hlarge
    refine ⟨A, hA, ?_⟩
    rw [← hAF, embedding_extreme_ncard j hji A] at hlarge
    exact hlarge

private lemma facet_coordinates
    {n : ℕ} (hn : 1 ≤ n)
    {Λ : AddSubgroup (Fin n → ℝ)} {P F : Set (Fin n → ℝ)}
    (hP : IsLatticePolytope Λ P) (hnt : HasNoTriangularTwoFace P)
    (hcs : IsCentrallySymmetric P) (hF : IsTwoFace P F)
    (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ) (hg : IsNormalizedFacetSlack P g)
    (hsub : F ⊆ {x ∈ P | g x = 0}) :
    ∃ (m : ℕ) (T : Set (ℝ × (Fin m → ℝ))) (w : ℕ) (c : Fin m → ℝ),
      1 ≤ m ∧ m < n ∧
      IsCompact T ∧ Convex ℝ T ∧ (interior T).Nonempty ∧
      volume.real T = normalizedLatticeVolume Λ P ∧
      IsLatticePolytope (integerLattice m) (sectionAt T 0) ∧
      HasNoTriangularTwoFace (sectionAt T 0) ∧
      (¬ IsParallelogram F → ¬ IsParallelotope (sectionAt T 0)) ∧
      (5 ≤ (F.extremePoints ℝ).ncard →
        ∃ G : Set (Fin m → ℝ), IsTwoFace (sectionAt T 0) G ∧
          5 ≤ (G.extremePoints ℝ).ncard) ∧
      (IsCentrallySymmetric {x ∈ P | g x = 0} →
        IsCentrallySymmetric (sectionAt T 0)) ∧
      1 ≤ w ∧
      (∀ x ∈ P.extremePoints ℝ, ∃ j : ℕ, j ≤ w ∧ g x = (j : ℝ) / w) ∧
      normalizedLatticeVolume (integerLattice m) (sectionAt T 0) =
        volume.real (sectionAt T 0) ∧
      (∀ x, c - x ∈ sectionAt T (w : ℝ) ↔ x ∈ sectionAt T 0) ∧
      volume.real (sectionAt T 0) = volume.real (sectionAt T (w : ℝ)) ∧
      ∀ x ∈ P.extremePoints ℝ, ∃ p : Fin m → ℝ,
        (g x * (w : ℝ), p) ∈ T.extremePoints ℝ := by
  obtain ⟨m, w, e, hm, hlt, hw, hfirst, hvol, hQ, hntQ, hnp,
    hlarge, hlevels⟩ := facet_lattice_chart hn hP hnt hF g hg hsub
  obtain ⟨hTk, hTc, hTi⟩ := coordinate_geometry e hP.1.1 hP.1.2
  obtain ⟨o, ho⟩ := hcs
  have hwpos : (0 : ℝ) < w := by exact_mod_cast hw
  have hcenter := symmetric_slack_center ho g hg
  have hheight : (2 : ℝ) • (e o).1 = (w : ℝ) := by
    rw [hfirst, smul_eq_mul, ← mul_assoc, hcenter, one_mul]
  let c := (2 : ℝ) • (e o).2
  have href (x : Fin m → ℝ) :
      c - x ∈ sectionAt (e '' P) (w : ℝ) ↔
        x ∈ sectionAt (e '' P) 0 := by
    have h := coordinate_reflection_mem e ho ((0 : ℝ), x)
    change ((2 : ℝ) • (e o).1 - 0, c - x) ∈ e '' P ↔
      ((0 : ℝ), x) ∈ e '' P at h
    rw [hheight, sub_zero] at h
    exact h
  refine ⟨m, e '' P, w, c, hm, hlt, hTk, hTc, hTi, hvol, hQ, hntQ,
    hnp, hlarge, ?_, hw, ?_, integer_normalized_volume _, href,
    reflected_volume_eq c href, ?_⟩
  · intro hsym
    apply (coordinate_fiber_symmetric e (P := P)
      (F := {x ∈ P | g x = 0}) 0 ?_).1 hsym
    intro p
    change (p ∈ P ∧ g p = 0) ↔ (p ∈ P ∧ (e p).1 = 0)
    rw [hfirst, mul_eq_zero, or_iff_left hwpos.ne']
  · intro x hx
    obtain ⟨j, hj, he⟩ := hlevels x hx
    refine ⟨j, hj, (eq_div_iff hwpos.ne').2 ?_⟩
    exact (hfirst x).symm.trans he
  · intro x hx
    refine ⟨(e x).2, ?_⟩
    rw [← hfirst]
    exact coordinate_extreme e hx

private lemma facet_mean_section
    {n : ℕ} (hn : 1 ≤ n)
    {Λ : AddSubgroup (Fin n → ℝ)} {P F : Set (Fin n → ℝ)}
    (hP : IsLatticePolytope Λ P) (hnt : HasNoTriangularTwoFace P)
    (hcs : IsCentrallySymmetric P) (hF : IsTwoFace P F)
    (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ) (hg : IsNormalizedFacetSlack P g)
    (hsub : F ⊆ {x ∈ P | g x = 0}) :
    ∃ (m : ℕ) (Q R : Set (Fin m → ℝ)) (w : ℕ) (c : Fin m → ℝ) (s : ℝ),
      1 ≤ m ∧ m < n ∧
      IsLatticePolytope (integerLattice m) Q ∧
      HasNoTriangularTwoFace Q ∧
      (¬ IsParallelogram F → ¬ IsParallelotope Q) ∧
      (5 ≤ (F.extremePoints ℝ).ncard →
        ∃ G : Set (Fin m → ℝ), IsTwoFace Q G ∧
          5 ≤ (G.extremePoints ℝ).ncard) ∧
      (IsCentrallySymmetric {x ∈ P | g x = 0} → IsCentrallySymmetric Q) ∧
      1 ≤ w ∧
      (∀ x ∈ P.extremePoints ℝ, ∃ j : ℕ, j ≤ w ∧ g x = (j : ℝ) / w) ∧
      normalizedLatticeVolume (integerLattice m) Q = volume.real Q ∧
      Convex ℝ Q ∧ IsCompact Q ∧ Convex ℝ R ∧ IsCompact R ∧
      (∀ x, c - x ∈ R ↔ x ∈ Q) ∧
      volume.real Q = volume.real R ∧
      0 < s ∧ s < 1 ∧
      (w : ℝ) * volume.real ((1 - s) • Q + s • R) ≤
        normalizedLatticeVolume Λ P ∧
      ((w : ℝ) * volume.real ((1 - s) • Q + s • R) =
        normalizedLatticeVolume Λ P →
        ∀ x ∈ P.extremePoints ℝ, g x = 0 ∨ g x = 1) := by
  obtain ⟨m, T, w, c, hm, hlt, hTk, hTc, hTi, hvol, hQ, hntQ,
    hnp, hlarge, hsym, hw, hlevels, hnorm, href, heqvol, hver⟩ :=
    facet_coordinates hn hP hnt hcs hF g hg hsub
  have hwpos : (0 : ℝ) < w := by exact_mod_cast hw
  obtain ⟨s, hs, hs1, hmean, hrigid⟩ :=
    facet_interpolation_mean hTk hTc hTi hwpos
  refine ⟨m, sectionAt T 0, sectionAt T (w : ℝ), w, c, s,
    hm, hlt, hQ, hntQ, hnp, hlarge, hsym, hw, hlevels, hnorm,
    sectionAt_convex hTc _, sectionAt_compact hTk _,
    sectionAt_convex hTc _, sectionAt_compact hTk _,
    href, heqvol, hs, hs1, hmean.trans hvol.le, ?_⟩
  intro he x hx
  obtain ⟨p, hp⟩ := hver x hx
  rcases hrigid (he.trans hvol.symm) _ hp with h | h
  · left
    change g x * (w : ℝ) = 0 at h
    exact (mul_eq_zero.mp h).resolve_right hwpos.ne'
  · right
    change g x * (w : ℝ) = (w : ℝ) at h
    exact mul_right_cancel₀ hwpos.ne' (h.trans (one_mul (w : ℝ)).symm)

private lemma facet_model_exists (hBM : SliceBM)
    {n : ℕ} (hn : 1 ≤ n)
    {Λ : AddSubgroup (Fin n → ℝ)} {P F : Set (Fin n → ℝ)}
    (hP : IsLatticePolytope Λ P) (hnt : HasNoTriangularTwoFace P)
    (hcs : IsCentrallySymmetric P) (hF : IsTwoFace P F)
    (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ) (hg : IsNormalizedFacetSlack P g)
    (hsub : F ⊆ {x ∈ P | g x = 0}) :
    Nonempty (FacetModel Λ P F g) := by
  obtain ⟨m, Q, R, w, c, s, hm, hlt, hQ, hntQ, hnp, hlarge, hsym,
    hw, hlevels, hnorm, hQc, hQk, hRc, hRk, href, hvol, hs, hs1,
    hmean, hbinary⟩ :=
    facet_mean_section hn hP hnt hcs hF g hg hsub
  have hQone : (1 : ℝ) ≤ volume.real Q := by
    rw [← hnorm]
    exact theorem_1_1_a_proof hm hQ hntQ
  have hQpos : 0 < volume.real Q := by linarith
  have hwpos : (0 : ℝ) < w := by exact_mod_cast hw
  obtain ⟨hlow, heq⟩ := hBM m hm Q R hQc hQk hRc hRk
    (volume.real Q) s hQpos le_rfl hvol.le hs hs1
  refine ⟨⟨m, hm, hlt, integerLattice m, Q, hQ, hntQ, hnp, hlarge,
    hsym, w, hw, hlevels, ?_, ?_⟩⟩
  · rw [hnorm]
    exact (mul_le_mul_of_nonneg_left hlow hwpos.le).trans hmean
  · intro he
    rw [hnorm] at he
    have hupper := le_of_mul_le_mul_left (hmean.trans he.ge) hwpos
    have hmix := le_antisymm hupper hlow
    refine ⟨heq hmix c href, hbinary ?_⟩
    rw [hmix]
    exact he

private lemma compact_volume_mono_aux {m : ℕ}
    {A B : Set (Fin m → ℝ)} (hsub : A ⊆ B) (hB : IsCompact B) :
    volume.real A ≤ volume.real B := by
  have hf : volume B ≠ ⊤ := hB.measure_lt_top.ne
  exact ENNReal.toReal_mono hf (measure_mono hsub)

private lemma section_hull_floor (hBM : SliceBM)
    {d m : ℕ} (hm : 1 ≤ m)
    (V : Set (Fin d → ℝ))
    (K : (Fin d → ℝ) → Set (Fin m → ℝ))
    (hK : ∀ z ∈ convexHull ℝ V, Convex ℝ (K z) ∧ IsCompact (K z))
    (hmix : ∀ x ∈ convexHull ℝ V, ∀ y ∈ convexHull ℝ V,
      ∀ s : ℝ, 0 < s → s < 1 →
        (1 - s) • K x + s • K y ⊆ K ((1 - s) • x + s • y))
    {k : ℝ} (hk : 0 < k)
    (hV : ∀ z ∈ V, k ≤ volume.real (K z)) :
    ∀ z ∈ convexHull ℝ V, k ≤ volume.real (K z) := by
  let T := convexHull ℝ V
  let U := {z ∈ T | k ≤ volume.real (K z)}
  have hT : Convex ℝ T := convex_convexHull ℝ _
  have hU : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    by_cases ha0 : a = 0
    · subst a
      have hb1 : b = 1 := by linarith
      simpa [hb1] using hy
    by_cases hb0 : b = 0
    · subst b
      have ha1 : a = 1 := by linarith
      simpa [ha1] using hx
    have hbpos := lt_of_le_of_ne hb (Ne.symm hb0)
    have hapos := lt_of_le_of_ne ha (Ne.symm ha0)
    have hb1 : b < 1 := by linarith
    have hz : a • x + b • y ∈ T := hT hx.1 hy.1 ha hb hab
    obtain ⟨hxc, hxk⟩ := hK x hx.1
    obtain ⟨hyc, hyk⟩ := hK y hy.1
    have hlow := (hBM m hm (K x) (K y) hxc hxk hyc hyk
      k b hk hx.2 hy.2 hbpos hb1).1
    have hsub := hmix x hx.1 y hy.1 b hbpos hb1
    have he : 1 - b = a := by linarith
    rw [he] at hlow hsub
    exact ⟨hz, hlow.trans (compact_volume_mono_aux hsub (hK _ hz).2)⟩
  have hVU : V ⊆ U := by
    intro z hz
    exact ⟨subset_convexHull ℝ _ hz, hV z hz⟩
  have hTU : T ⊆ U := convexHull_min hVU hU
  exact fun z hz => (hTU hz).2

private lemma planar_section_upper {d : ℕ}
    {T : Set ((Fin d → ℝ) × (Fin 2 → ℝ))}
    (hTk : IsCompact T) (hTc : Convex ℝ T)
    {D : Set (Fin d → ℝ)} (hD : IsCompact D) (hDc : Convex ℝ D)
    (hDi : (interior D).Nonempty)
    (hDvol : (1 : ℝ) ≤ volume.real D)
    (hvol : volume.real T ≤ 3)
    (hfloor : ∀ x ∈ D, (3 : ℝ) ≤ volume.real (sectionAt T x)) :
    ∀ x ∈ D, volume.real (sectionAt T x) ≤ 3 := by
  obtain ⟨hlow, heq⟩ := section_volume_comparison hTk hD.measurableSet
    (by norm_num : (0 : ℝ) ≤ 3) hfloor
  have he : 3 * volume.real D = volume.real T := by linarith
  intro x hx
  by_contra! hgt
  let v := volume.real (sectionAt T x)
  have hv : 3 < v := hgt
  have hvpos : 0 < v := by linarith
  let s := (v - 3) / (2 * v)
  have hs : 0 < s := div_pos (by linarith) (by linarith)
  have hs1 : s < 1 := (div_lt_one (by linarith : 0 < 2 * v)).mpr (by linarith)
  have hsv : s * (2 * v) = v - 3 := div_mul_cancel₀ _ (by linarith)
  have hbig : 3 < (1 - s) ^ 2 * v := by
    nlinarith [mul_pos (sq_pos_of_pos hs) hvpos]
  let f : (Fin d → ℝ) → (Fin d → ℝ) :=
    fun u => s⁻¹ • (u - (1 - s) • x)
  let U := f ⁻¹' interior D
  have hf : Continuous f := by
    unfold f
    fun_prop
  have hU : IsOpen U := isOpen_interior.preimage hf
  have hUne : U.Nonempty := by
    obtain ⟨y, hy⟩ := hDi
    refine ⟨(1 - s) • x + s • y, ?_⟩
    change s⁻¹ • ((1 - s) • x + s • y - (1 - s) • x) ∈ interior D
    rw [add_sub_cancel_left, inv_smul_smul₀ hs.ne']
    exact hy
  have hformula (u : Fin d → ℝ) : (1 - s) • x + s • f u = u := by
    unfold f
    rw [smul_inv_smul₀ hs.ne']
    abel
  have hUD : U ⊆ D := by
    intro u hu
    have hy : f u ∈ D := interior_subset hu
    have h := hDc hx hy (sub_nonneg.mpr hs1.le) hs.le (sub_add_cancel 1 s)
    rwa [hformula] at h
  obtain ⟨u, hu, huvol⟩ := heq he U hUD (hU.measure_pos _ hUne)
  have hy : f u ∈ D := interior_subset hu
  have hne : (sectionAt T (f u)).Nonempty := by
    by_contra h
    have hle := hfloor _ hy
    rw [Set.not_nonempty_iff_eq_empty.mp h] at hle
    norm_num at hle
  obtain ⟨q, hq⟩ := hne
  have hmix := sectionAt_mix hTc x (f u) s hs hs1
  rw [hformula] at hmix
  have hsub :
      (1 - s) • sectionAt T x ⊆
        (fun p : Fin 2 → ℝ => p + s • q) ⁻¹' sectionAt T u := by
    intro p hp
    exact hmix ⟨p, hp, s • q, ⟨q, hq, rfl⟩, rfl⟩
  have hle : volume ((1 - s) • sectionAt T x) ≤ volume (sectionAt T u) := by
    calc
      _ ≤ volume ((fun p : Fin 2 → ℝ => p + s • q) ⁻¹' sectionAt T u) :=
        measure_mono hsub
      _ = _ := by
        first
        | exact measure_preimage_add_right _ _
        | exact measure_preimage_add_right _ _ _
        | simp
  have hreal : volume.real ((1 - s) • sectionAt T x) ≤
      volume.real (sectionAt T u) :=
    ENNReal.toReal_mono (sectionAt_compact hTk u).measure_lt_top.ne hle
  have hscale : volume.real ((1 - s) • sectionAt T x) = (1 - s) ^ 2 * v := by
    unfold v Measure.real
    rw [Measure.addHaar_smul]
    simp [ENNReal.toReal_mul, abs_pow, abs_of_pos (sub_pos.mpr hs1),
      sq_nonneg, ENNReal.toReal_ofReal]
  rw [hscale, huvol] at hreal
  exact hbig.not_ge hreal

private lemma reflection_extreme_aux {n : ℕ}
    {P : Set (Fin n → ℝ)} {o : Fin n → ℝ}
    (ho : ∀ x, (2 : ℝ) • o - x ∈ P ↔ x ∈ P)
    {x : Fin n → ℝ} (hx : x ∈ P.extremePoints ℝ) :
    (2 : ℝ) • o - x ∈ P.extremePoints ℝ := by
  refine ⟨(ho x).2 hx.1, ?_⟩
  rintro u hu v hv ⟨a, b, ha, hb, hab, he⟩
  have hm :
      a • ((2 : ℝ) • o - u) + b • ((2 : ℝ) • o - v) = x := by
    calc
      _ = (a + b) • ((2 : ℝ) • o) - (a • u + b • v) := by module
      _ = x := by rw [hab, one_smul, he, sub_sub_cancel]
  have h := hx.2 ((ho u).2 hu) ((ho v).2 hv) ⟨a, b, ha, hb, hab, hm⟩
  have hleft : (2 : ℝ) • o - u = x → u = (2 : ℝ) • o - x := by
    intro h'
    rw [← h', sub_sub_cancel]
  have hright : (2 : ℝ) • o - v = x → v = (2 : ℝ) • o - x := by
    intro h'
    rw [← h', sub_sub_cancel]
  have heq : (2 : ℝ) • o - u = (2 : ℝ) • o - v → u = v := by
    intro h'
    calc
      u = (2 : ℝ) • o - ((2 : ℝ) • o - u) := by abel
      _ = (2 : ℝ) • o - ((2 : ℝ) • o - v) := by rw [h']
      _ = v := by abel
  grind

private lemma projected_volume_one {d : ℕ} {D : Set (Fin d → ℝ)}
    (hD : IsLatticePolytope (integerLattice d) D)
    (hnt : HasNoTriangularTwoFace D) :
    (1 : ℝ) ≤ volume.real D := by
  by_cases hd : 1 ≤ d
  · rw [← integer_normalized_volume]
    exact theorem_1_1_a_proof hd hD hnt
  · have hd0 : d = 0 := by omega
    subst d
    obtain ⟨x, hx⟩ := hD.1.2
    have hu : D = Set.univ := by
      apply Set.eq_univ_of_forall
      intro y
      rw [Subsingleton.elim y x]
      exact interior_subset hx
    rw [hu]
    change (1 : ℝ) ≤
      ((Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ))) Set.univ).toReal
    rw [Measure.pi_univ]
    simp

private abbrev BPPoint (n : ℕ) := Fin n → ℝ

private abbrev BPHeight (n : ℕ) := BPPoint n →ᵃ[ℝ] ℝ

private def BPCorner {d : ℕ} (x : BPPoint d) : Prop :=
  ∀ i, x i = 0 ∨ x i = 1

private lemma bp_extreme_subset {n : ℕ} (S : Set (BPPoint n)) :
    (convexHull ℝ S).extremePoints ℝ ⊆ S := by
  intro x hx
  by_contra hn
  let K := convexHull ℝ S
  have hc : Convex ℝ (K \ {x}) := by
    intro u hu v hv a b ha hb hab
    refine ⟨(convex_convexHull ℝ S) hu.1 hv.1 ha hb hab, ?_⟩
    change a • u + b • v ≠ x
    intro he
    have hu' : u ≠ x := hu.2
    have hv' : v ≠ x := hv.2
    by_cases ha0 : a = 0
    · subst a
      have hb1 : b = 1 := by linarith
      simp [hb1] at he
      exact hv' he
    by_cases hb0 : b = 0
    · subst b
      have ha1 : a = 1 := by linarith
      simp [ha1] at he
      exact hu' he
    have huv : u ≠ v := by
      intro h
      subst v
      rw [← add_smul, hab, one_smul] at he
      exact hu' he
    have hseg : x ∈ openSegment ℝ u v :=
      ⟨a, b, lt_of_le_of_ne ha (Ne.symm ha0),
        lt_of_le_of_ne hb (Ne.symm hb0), hab, he⟩
    have h := hx.2 hu.1 hv.1 hseg
    grind
  have hs : S ⊆ K \ {x} := by
    intro y hy
    refine ⟨subset_convexHull ℝ _ hy, ?_⟩
    change y ≠ x
    rintro rfl
    exact hn hy
  exact (convexHull_min hs hc hx.1).2 rfl

private lemma bp_vertices {n : ℕ} {P : Set (BPPoint n)}
    (hP : IsPolytope P) :
    (P.extremePoints ℝ).Finite ∧ convexHull ℝ (P.extremePoints ℝ) = P := by
  obtain ⟨S, rfl⟩ := hP
  let K := convexHull ℝ (S : Set (BPPoint n))
  have hf : (K.extremePoints ℝ).Finite :=
    S.finite_toSet.subset (bp_extreme_subset _)
  have hc : IsCompact K := by
    first
    | exact S.finite_toSet.isCompact_convexHull ℝ
    | exact S.finite_toSet.isCompact_convexHull
  have he : IsCompact (convexHull ℝ (K.extremePoints ℝ)) := by
    first
    | exact hf.isCompact_convexHull ℝ
    | exact hf.isCompact_convexHull
  refine ⟨hf, ?_⟩
  change convexHull ℝ (K.extremePoints ℝ) = K
  apply Set.Subset.antisymm
  · exact convexHull_min (fun _ hx => hx.1) (convex_convexHull ℝ _)
  · intro x hx
    by_contra hnot
    obtain ⟨f, u, hxu, hu⟩ :=
      geometric_hahn_banach_point_closed (convex_convexHull ℝ (K.extremePoints ℝ))
        he.isClosed hnot
    obtain ⟨a, ha, hmin⟩ :=
      hc.exists_isMinOn ⟨x, hx⟩ f.continuous.continuousOn
    let g : BPHeight n :=
      { toFun := fun p => f p - f a
        linear := f.toLinearMap
        map_vadd' := fun p q => by
          simp only [vadd_eq_add, ContinuousLinearMap.coe_coe, map_add]; ring }
    let F := {p ∈ K | g p = 0}
    have hF : IsFace K F := by
      refine ⟨fun _ hp => hp.1, ⟨a, ha, sub_self _⟩, g, ?_, rfl⟩
      exact fun _ hp => sub_nonneg.mpr (hmin hp)
    have hFc : IsCompact F :=
      hc.of_isClosed_subset
        (hc.isClosed.inter (isClosed_eq (coordinate_continuous g) continuous_const))
        (fun _ hp => hp.1)
    obtain ⟨y, hy⟩ := compact_extreme_witness hFc hF.2.1
    have hyK : y ∈ K.extremePoints ℝ := by
      refine ⟨hF.1 hy.1, ?_⟩
      rintro p hp q hq ⟨t, s, ht, hs, hts, hmix⟩
      have h0 : t * g p + s * g q = 0 := by
        rw [← affine_mix_value g p q hts, hmix]; exact hy.1.2
      have hgp : g p = 0 := by
        have hp0 : 0 ≤ g p := sub_nonneg.mpr (hmin hp)
        have hq0 : 0 ≤ g q := sub_nonneg.mpr (hmin hq)
        nlinarith
      have hgq : g q = 0 := by
        have hp0 : 0 ≤ g p := sub_nonneg.mpr (hmin hp)
        have hq0 : 0 ≤ g q := sub_nonneg.mpr (hmin hq)
        nlinarith
      exact hy.2 ⟨hp, hgp⟩ ⟨hq, hgq⟩ ⟨t, s, ht, hs, hts, hmix⟩
    have hyu := hu y (subset_convexHull ℝ _ hyK)
    have hya : f y = f a := sub_eq_zero.mp hy.1.2
    have hax : f a ≤ f x := hmin hx
    linarith

private lemma bp_face_vertices {n : ℕ} {P F : Set (BPPoint n)}
    (hF : IsFace P F) :
    F.extremePoints ℝ ⊆ P.extremePoints ℝ := by
  obtain ⟨hsub, _, f, hf, he⟩ := hF
  intro x hx
  refine ⟨hsub hx.1, ?_⟩
  rintro u hu v hv ⟨a, b, ha, hb, hab, huv⟩
  have hx0 : f x = 0 := by
    have h := hx.1
    rw [he] at h
    exact h.2
  have hm : a * f u + b * f v = 0 := by
    rw [← affine_mix_value f u v hab, huv, hx0]
  have hu0 : a * f u = 0 := by
    linarith [mul_nonneg ha.le (hf u hu), mul_nonneg hb.le (hf v hv)]
  have hv0 : b * f v = 0 := by linarith
  have huF : u ∈ F := by
    rw [he]
    exact ⟨hu, (mul_eq_zero.mp hu0).resolve_left ha.ne'⟩
  have hvF : v ∈ F := by
    rw [he]
    exact ⟨hv, (mul_eq_zero.mp hv0).resolve_left hb.ne'⟩
  exact hx.2 huF hvF ⟨a, b, ha, hb, hab, huv⟩

private lemma bp_face_vertex {n : ℕ} {P F : Set (BPPoint n)}
    (hP : IsPolytope P) (hF : IsFace P F) :
    ∃ x ∈ P.extremePoints ℝ, x ∈ F := by
  have hc : IsCompact P := by
    obtain ⟨S, rfl⟩ := hP
    first
    | exact S.finite_toSet.isCompact_convexHull ℝ
    | exact S.finite_toSet.isCompact_convexHull
  have hFc : IsCompact F := by
    obtain ⟨_, _, f, _, he⟩ := hF
    rw [he]
    apply hc.of_isClosed_subset
    · exact hc.isClosed.inter (isClosed_eq (coordinate_continuous f) continuous_const)
    · exact fun _ hx => hx.1
  obtain ⟨x, hx⟩ := compact_extreme_witness hFc hF.2.1
  exact ⟨x, bp_face_vertices hF hx, hx.1⟩

private lemma bp_diff {n : ℕ} (g : BPHeight n) (x y : BPPoint n) :
    g.linear (x - y) = g x - g y := by
  rw [map_sub, affine_value g x, affine_value g y]
  ring

private lemma bp_span_ker {n : ℕ} {F : Set (BPPoint n)}
    (g : BPHeight n) (hg : ∀ x ∈ F, g x = 0) :
    vectorSpan ℝ F ≤ LinearMap.ker g.linear := by
  change Submodule.span ℝ (F -ᵥ F) ≤ _
  apply Submodule.span_le.mpr
  rintro _ ⟨x, hx, y, hy, rfl⟩
  change g.linear (x - y) = 0
  rw [bp_diff, hg x hx, hg y hy, sub_self]

private lemma bp_span_mem {n : ℕ} {F : Set (BPPoint n)}
    {x y : BPPoint n} (hx : x ∈ F) (hy : y ∈ F) :
    x - y ∈ vectorSpan ℝ F := by
  change _ ∈ Submodule.span ℝ (F -ᵥ F)
  exact Submodule.subset_span ⟨x, hx, y, hy, rfl⟩

private lemma bp_full_span {n : ℕ} {P : Set (BPPoint n)}
    (hP : (interior P).Nonempty) :
    vectorSpan ℝ P = ⊤ := by
  obtain ⟨x, hx⟩ := hP
  apply top_unique
  intro v _
  have hc : Continuous (fun t : ℝ => x + t • v) := by fun_prop
  have hmem : ∀ᶠ t : ℝ in nhds 0, x + t • v ∈ interior P := by
    apply hc.continuousAt.eventually
    apply isOpen_interior.eventually_mem
    simpa using hx
  have hpos : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < t :=
    self_mem_nhdsWithin
  obtain ⟨t, ht, htx⟩ :=
    (hpos.and (hmem.filter_mono nhdsWithin_le_nhds)).exists
  have hd := bp_span_mem (interior_subset htx) (interior_subset hx)
  rw [add_sub_cancel_left] at hd
  have h := (vectorSpan ℝ P).smul_mem t⁻¹ hd
  rwa [inv_smul_smul₀ ht.ne'] at h

private lemma bp_full_dim {n : ℕ} {P : Set (BPPoint n)}
    (hP : IsFullDimPolytope P) : affineDim P = n := by
  unfold affineDim
  rw [bp_full_span hP.2]
  simp

private lemma bp_whole_face {n : ℕ} {P F : Set (BPPoint n)}
    (hF : IsFace P F) (hd : affineDim F = n) : F = P := by
  have hs : vectorSpan ℝ F = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    simpa [affineDim] using hd
  obtain ⟨hsub, ⟨a, ha⟩, g, _, he⟩ := hF
  have hz : ∀ x ∈ F, g x = 0 := by
    intro x hx
    rw [he] at hx
    exact hx.2
  have hk := bp_span_ker g hz
  rw [hs] at hk
  apply Set.Subset.antisymm hsub
  intro x hx
  rw [he]
  refine ⟨hx, ?_⟩
  have h : g.linear (x - a) = 0 := hk (Submodule.mem_top)
  rwa [bp_diff, hz a ha, sub_zero] at h

private lemma bp_hull_image {n d : ℕ}
    (f : BPPoint n →ᵃ[ℝ] BPPoint d) (S : Set (BPPoint n)) :
    convexHull ℝ (f '' S) = f '' convexHull ℝ S := by
  apply Set.Subset.antisymm
  · apply convexHull_min (Set.image_mono (subset_convexHull ℝ S))
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    exact ⟨_, (convex_convexHull ℝ S) hx hy ha hb hab,
      coordinate_mix f x y hab⟩
  · have hc : Convex ℝ (f ⁻¹' convexHull ℝ (f '' S)) := by
      intro x hx y hy a b ha hb hab
      change f (a • x + b • y) ∈ convexHull ℝ (f '' S)
      rw [coordinate_mix f x y hab]
      exact (convex_convexHull ℝ _) hx hy ha hb hab
    have hs : S ⊆ f ⁻¹' convexHull ℝ (f '' S) :=
      fun x hx => subset_convexHull ℝ _ ⟨x, hx, rfl⟩
    rintro _ ⟨x, hx, rfl⟩
    exact convexHull_min hs hc hx

private lemma bp_zero_hull {n : ℕ} {S : Set (BPPoint n)}
    (g : BPHeight n) (hg : ∀ x ∈ S, 0 ≤ g x) :
    {x ∈ convexHull ℝ S | g x = 0} =
      convexHull ℝ {x ∈ S | g x = 0} := by
  let K := convexHull ℝ S
  let C := convexHull ℝ {x ∈ S | g x = 0}
  have hk : Convex ℝ K := convex_convexHull ℝ _
  have hc : Convex ℝ C := convex_convexHull ℝ _
  have hnonneg : ∀ x ∈ K, 0 ≤ g x := by
    have h : Convex ℝ {x | 0 ≤ g x} := by
      intro x hx y hy a b ha hb hab
      change 0 ≤ g (a • x + b • y)
      rw [affine_mix_value g x y hab]
      exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
    exact fun _ hx => convexHull_min (fun x hx => hg x hx) h hx
  let U := {x ∈ K | g x = 0 → x ∈ C}
  have hu : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    refine ⟨hk hx.1 hy.1 ha hb hab, ?_⟩
    intro he
    by_cases ha0 : a = 0
    · subst a
      have hb1 : b = 1 := by linarith
      simp [hb1] at he ⊢
      exact hy.2 he
    by_cases hb0 : b = 0
    · subst b
      have ha1 : a = 1 := by linarith
      simp [ha1] at he ⊢
      exact hx.2 he
    rw [affine_mix_value g x y hab] at he
    have hax : a * g x = 0 := by
      linarith [mul_nonneg ha (hnonneg x hx.1),
        mul_nonneg hb (hnonneg y hy.1)]
    have hby : b * g y = 0 := by linarith
    exact hc (hx.2 ((mul_eq_zero.mp hax).resolve_left ha0))
      (hy.2 ((mul_eq_zero.mp hby).resolve_left hb0)) ha hb hab
  have hku : K ⊆ U := by
    apply convexHull_min _ hu
    intro x hx
    exact ⟨subset_convexHull ℝ _ hx, fun he =>
      subset_convexHull ℝ _ ⟨hx, he⟩⟩
  refine Set.Subset.antisymm (fun x hx => (hku hx.1).2 hx.2) ?_
  apply convexHull_min
  · exact fun x hx => ⟨subset_convexHull ℝ _ hx.1, hx.2⟩
  · intro x hx y hy a b ha hb hab
    refine ⟨hk hx.1 hy.1 ha hb hab, ?_⟩
    rw [affine_mix_value g x y hab, hx.2, hy.2]
    ring

private lemma bp_face_hull {n : ℕ} {P F : Set (BPPoint n)}
    (hP : IsPolytope P) (hF : IsFace P F) :
    convexHull ℝ (P.extremePoints ℝ ∩ F) = F := by
  obtain ⟨_, _, g, hg, he⟩ := hF
  have hs : P.extremePoints ℝ ∩ F =
      {x ∈ P.extremePoints ℝ | g x = 0} := by
    rw [he]
    ext x
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1.1, h.2⟩⟩
  rw [hs, ← bp_zero_hull (S := P.extremePoints ℝ) g (fun x hx => hg x hx.1),
    (bp_vertices hP).2, ← he]

private lemma bp_facet_through {n : ℕ} {P F : Set (BPPoint n)}
    (hP : IsFullDimPolytope P) (hF : IsFace P F)
    {y : BPPoint n} (hy : y ∈ P) (hny : y ∉ F) :
    ∃ g : BPHeight n, IsNormalizedFacetSlack P g ∧
      F ⊆ {x ∈ P | g x = 0} ∧ 0 < g y := by
  have hPc : IsCompact P := by
    obtain ⟨S, rfl⟩ := hP.1
    exact S.finite_toSet.isCompact_convexHull ℝ
  have hnonneg_hull (S : Finset (BPPoint n)) (hS : P = convexHull ℝ (S : Set (BPPoint n)))
      (φ : BPHeight n) (hφ : ∀ p ∈ (S : Set (BPPoint n)), 0 ≤ φ p) : ∀ p ∈ P, 0 ≤ φ p := by
    rw [hS]
    have hc : Convex ℝ {p | 0 ≤ φ p} := by
      intro p hp q hq a b ha hb hab
      change 0 ≤ φ (a • p + b • q)
      rw [affine_mix_value φ p q hab]
      exact add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hq)
    exact fun _ hp => convexHull_min (fun p hp => hφ p hp) hc hp
  have hratio (f ψ : BPHeight n) (hf : ∀ p ∈ P, 0 ≤ f p)
      (hpos : ∃ q ∈ P, 0 < ψ q) :
      ∃ t : ℝ, 0 ≤ t ∧ (∀ p ∈ P, 0 ≤ (f - t • ψ) p) ∧
        ∃ p ∈ P, 0 < ψ p ∧ (f - t • ψ) p = 0 := by
    obtain ⟨S, hS⟩ := hP.1
    have hsub : (S : Set (BPPoint n)) ⊆ P := by rw [hS]; exact subset_convexHull ℝ _
    let T := S.filter fun p => 0 < ψ p
    have hTne : T.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      obtain ⟨q, hq, hqpos⟩ := hpos
      have hneg := hnonneg_hull S hS (-ψ) (fun p hp => by
        change 0 ≤ -ψ p
        have hnp : ¬ 0 < ψ p := fun hlt => by
          have : p ∈ T := Finset.mem_filter.mpr ⟨hp, hlt⟩
          rw [h] at this; exact Finset.notMem_empty _ this
        linarith) q hq
      change 0 ≤ -ψ q at hneg; linarith
    obtain ⟨p, hpT, hpmin⟩ := T.exists_min_image (fun x => f x / ψ x) hTne
    have hpS : p ∈ S := (Finset.mem_filter.mp hpT).1
    have hpψ : 0 < ψ p := (Finset.mem_filter.mp hpT).2
    let t := f p / ψ p
    have ht0 : 0 ≤ t := div_nonneg (hf p (hsub hpS)) hpψ.le
    refine ⟨t, ht0, hnonneg_hull S hS (f - t • ψ) (fun q hqS => ?_),
      p, hsub hpS, hpψ, ?_⟩
    · change 0 ≤ f q - t * ψ q
      by_cases hqψ : 0 < ψ q
      · have hle : t ≤ f q / ψ q := hpmin q (Finset.mem_filter.mpr ⟨hqS, hqψ⟩)
        have hmul := mul_le_mul_of_nonneg_right hle hqψ.le
        rw [div_mul_cancel₀ _ hqψ.ne'] at hmul; linarith
      · have hfq := hf q (hsub hqS)
        have hqle : ψ q ≤ 0 := le_of_not_gt hqψ
        nlinarith
    · change f p - (f p / ψ p) * ψ p = 0
      rw [div_mul_cancel₀ _ hpψ.ne', sub_self]
  have hsep (K : Submodule ℝ (BPPoint n)) {v : BPPoint n} (hv : v ∉ K) :
      ∃ l : BPPoint n →ₗ[ℝ] ℝ, 0 < l v ∧ K ≤ LinearMap.ker l := by
    obtain ⟨f, u, hvu, hu⟩ :=
      geometric_hahn_banach_point_closed K.convex K.closed_of_finiteDimensional hv
    have hu0 : u < 0 := by simpa using hu 0 K.zero_mem
    refine ⟨-f.toLinearMap, by change 0 < -f v; linarith, fun w hw => ?_⟩
    change -f w = 0
    have hfw : f w = 0 := by
      by_contra hne
      have hh := hu (((u - 1) / f w) • w) (K.smul_mem ((u - 1) / f w) hw)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hh
      linarith
    rw [hfw, neg_zero]
  have hprop_dim {x z : BPPoint n} (hx : x ∈ P) (hz : z ∈ P) (f : BPHeight n)
      (hxz : f z < f x) : affineDim {p ∈ P | f p = 0} < affineDim P := by
    have hker := bp_span_ker (F := {p ∈ P | f p = 0}) f (fun _ hp => hp.2)
    have hlt : vectorSpan ℝ {p ∈ P | f p = 0} < vectorSpan ℝ P := by
      refine lt_of_le_not_ge (vectorSpan_mono ℝ (fun (_ : BPPoint n) (hp : _ ∈ {p ∈ P | f p = 0}) => hp.1)) ?_
      intro h
      have h0 := hker (h (bp_span_mem hx hz))
      change f.linear (x - z) = 0 at h0
      rw [bp_diff] at h0; linarith
    exact Submodule.finrank_lt_finrank_of_lt hlt
  have henlarge {x z : BPPoint n} (hxz : x ≠ z) (f : BPHeight n)
      (hf : ∀ p ∈ P, 0 ≤ f p) (hne : {p ∈ P | f p = 0}.Nonempty)
      (hd : affineDim {p ∈ P | f p = 0} + 1 < affineDim P) :
      ∃ g : BPHeight n, (∀ p ∈ P, 0 ≤ g p) ∧ g x - g z = f x - f z ∧
        {p ∈ P | f p = 0} ⊆ {p ∈ P | g p = 0} ∧
        affineDim {p ∈ P | f p = 0} < affineDim {p ∈ P | g p = 0} := by
    let F0 := {p ∈ P | f p = 0}
    let U := vectorSpan ℝ F0
    let V := Submodule.span ℝ ({x - z} : Set (BPPoint n))
    let K : Submodule ℝ (BPPoint n) := U ⊔ V
    have hv : Module.finrank ℝ V = 1 := finrank_span_singleton (sub_ne_zero.mpr hxz)
    have hk : Module.finrank ℝ K ≤ Module.finrank ℝ U + 1 := by
      have hh := Submodule.finrank_sup_add_finrank_inf_eq U V
      rw [hv] at hh
      exact (Nat.le_add_right _ _).trans hh.le
    obtain ⟨e, he⟩ := hne
    have hex : ∃ q ∈ P, q - e ∉ K := by
      by_contra h; push_neg at h
      have hle : vectorSpan ℝ P ≤ K := by
        change Submodule.span ℝ (P -ᵥ P) ≤ K
        apply Submodule.span_le.mpr
        rintro _ ⟨a, ha, b, hb, rfl⟩
        change a - b ∈ K
        rw [show a - b = (a - e) - (b - e) by abel]
        exact K.sub_mem (h a ha) (h b hb)
      have hfin := (Submodule.finrank_mono hle).trans hk
      change Module.finrank ℝ U + 1 < Module.finrank ℝ (vectorSpan ℝ P) at hd
      omega
    obtain ⟨q, hq, hqK⟩ := hex
    obtain ⟨l, hlq, hlK⟩ := hsep K hqK
    let ψ : BPHeight n :=
      { toFun := fun p => l p - l e
        linear := l
        map_vadd' := fun p w => by simp only [vadd_eq_add, map_add]; ring }
    have hψ (p : BPPoint n) : ψ p = l (p - e) := by rw [map_sub]; rfl
    have hψF (p : BPPoint n) (hp : p ∈ F0) : ψ p = 0 := by
      rw [hψ]; exact hlK ((show U ≤ K from le_sup_left) (bp_span_mem hp he))
    have hψxz : ψ x = ψ z := by
      have hz0 := hlK ((show V ≤ K from le_sup_right) (Submodule.subset_span (Set.mem_singleton (x - z))))
      change l (x - z) = 0 at hz0
      rw [map_sub] at hz0; rw [hψ, hψ, map_sub, map_sub, sub_eq_zero.mp hz0]
    obtain ⟨t, _, ht, p, hp, hpψ, hp0⟩ := hratio f ψ hf ⟨q, hq, by rwa [hψ]⟩
    let g := f - t • ψ
    have hFG : F0 ⊆ {w ∈ P | g w = 0} := fun w hw =>
      ⟨hw.1, by change f w - t * ψ w = 0; rw [hw.2, hψF w hw, mul_zero, sub_zero]⟩
    refine ⟨g, ht, by change f x - t * ψ x - (f z - t * ψ z) = _; rw [hψxz]; ring,
      hFG, ?_⟩
    have hlt : vectorSpan ℝ F0 < vectorSpan ℝ {w ∈ P | g w = 0} := by
      refine lt_of_le_not_ge (vectorSpan_mono ℝ hFG) ?_
      intro h
      have h0 := hlK ((show U ≤ K from le_sup_left) (h (bp_span_mem ⟨hp, hp0⟩ (hFG he))))
      change l (p - e) = 0 at h0; rw [hψ, h0] at hpψ; exact lt_irrefl _ hpψ
    exact Submodule.finrank_lt_finrank_of_lt hlt
  obtain ⟨hFsub, ⟨z, hzF⟩, f0, hf0, hFeq⟩ := hF
  have hzP := hFsub hzF
  have hfz : f0 z = 0 := by rw [hFeq] at hzF; exact hzF.2
  have hfy : 0 < f0 y := lt_of_le_of_ne (hf0 y hy) (fun h => hny (by rw [hFeq]; exact ⟨hy, h.symm⟩))
  have hstep : ∀ k : ℕ, ∀ f : BPHeight n, (∀ p ∈ P, 0 ≤ f p) → f z < f y →
      {p ∈ P | f p = 0}.Nonempty → affineDim P ≤ affineDim {p ∈ P | f p = 0} + k →
      ∃ g : BPHeight n, (∀ p ∈ P, 0 ≤ g p) ∧ IsFacet P {p ∈ P | g p = 0} ∧
        {p ∈ P | f p = 0} ⊆ {p ∈ P | g p = 0} ∧ 0 < g y := by
    intro k; induction k with
    | zero => intro f _ hlt _ hk; have := hprop_dim hy hzP f hlt; omega
    | succ k ih =>
      intro f hf hlt hne hk
      have hdimlt := hprop_dim hy hzP f hlt
      by_cases hd : affineDim {p ∈ P | f p = 0} + 1 = affineDim P
      · have hgy : 0 < f y := lt_of_le_of_lt (hf z hzP) hlt
        refine ⟨f, hf, ⟨⟨fun _ hp => hp.1, hne, f, hf, rfl⟩,
          fun he => hgy.ne' ((Set.ext_iff.mp he y).mpr hy).2, hd⟩, Set.Subset.rfl, hgy⟩
      · have hyz : y ≠ z := fun he => (he ▸ hlt).false
        obtain ⟨f', hf', hdiff, hsub, hinc⟩ := henlarge hyz f hf hne (by omega)
        obtain ⟨g, hg, hfac, hsub', hgy⟩ :=
          ih f' hf' (by linarith) (hne.mono hsub) (by omega)
        exact ⟨g, hg, hfac, hsub.trans hsub', hgy⟩
  obtain ⟨g0, hg0, hfac, hsub0, hg0y⟩ :=
    hstep (affineDim P) f0 hf0 (by linarith) ⟨z, hzP, hfz⟩ (by omega)
  obtain ⟨m, hmP, hmmax⟩ := hPc.exists_isMaxOn ⟨y, hy⟩ (coordinate_continuous g0).continuousOn
  have hmpos : 0 < g0 m := lt_of_lt_of_le hg0y (hmmax hy)
  let g : BPHeight n := (g0 m)⁻¹ • g0
  have hzero_eq : {p ∈ P | g p = 0} = {p ∈ P | g0 p = 0} := by
    ext p; change (p ∈ P ∧ (g0 m)⁻¹ * g0 p = 0) ↔ (p ∈ P ∧ g0 p = 0)
    simp [inv_ne_zero hmpos.ne']
  obtain ⟨w, hw0⟩ := hfac.1.2.1
  refine ⟨g, ⟨fun p hp => ⟨mul_nonneg (inv_nonneg.mpr hmpos.le) (hg0 p hp), ?_⟩,
    ⟨w, hw0.1, by change (g0 m)⁻¹ * g0 w = 0; rw [hw0.2, mul_zero]⟩,
    ⟨m, hmP, by change (g0 m)⁻¹ * g0 m = 1; exact inv_mul_cancel₀ hmpos.ne'⟩,
    by rw [hzero_eq]; exact hfac⟩,
    by rw [hFeq, hzero_eq]; exact hsub0,
    mul_pos (inv_pos.mpr hmpos) hg0y⟩
  change (g0 m)⁻¹ * g0 p ≤ 1
  rw [inv_mul_le_iff₀ hmpos, mul_one]
  exact hmmax hp

private structure BPFamily {n : ℕ} (P F : Set (BPPoint n)) (k : ℕ) where
  g : Fin k → BPHeight n
  normalized : ∀ i, IsNormalizedFacetSlack P (g i)
  vanishes : ∀ i, F ⊆ {x ∈ P | g i x = 0}
  binary : ∀ i, ∀ x ∈ P.extremePoints ℝ, g i x = 0 ∨ g i x = 1
  separated : ∀ i j, i ≠ j →
    ∃ x ∈ P.extremePoints ℝ, g i x = 0 ∧ g j x = 1

private noncomputable def bp_sum {n k : ℕ} (g : Fin k → BPHeight n) :
    BPHeight n where
  toFun x := ∑ i, g i x
  linear := ∑ i, (g i).linear
  map_vadd' := by
    intro x v
    simp only [vadd_eq_add, LinearMap.sum_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact (g i).map_vadd' x v

private lemma bp_family_enlarge {n k : ℕ}
    {P F : Set (BPPoint n)} (hn : 1 ≤ n)
    (hP : IsFullDimPolytope P) (hnt : HasNoTriangularTwoFace P)
    (hF : IsTwoFace P F) (hk : k + 2 < n)
    (B : BPFamily P F k) :
    ∃ y ∈ P, y ∉ F ∧ ∀ i, B.g i y = 0 := by
  let H := bp_sum B.g
  have hnonneg (x) (hx : x ∈ P) : 0 ≤ H x := by
    change 0 ≤ ∑ i, B.g i x
    exact Finset.sum_nonneg fun i _ => ((B.normalized i).1 x hx).1
  have hz (x) (hx : x ∈ P) : H x = 0 ↔ ∀ i, B.g i x = 0 := by
    change (∑ i, B.g i x) = 0 ↔ _
    rw [Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => ((B.normalized i).1 x hx).1)]
    simp
  obtain ⟨a, ha⟩ := hF.1.2.1
  have haP := hF.1.1 ha
  have ha0 := (hz a haP).2 (fun i => (B.vanishes i ha).2)
  by_contra hn'
  have hzero : {x ∈ P | H x = 0} = F := by
    apply Set.Subset.antisymm
    · intro x hx
      by_contra h
      exact hn' ⟨x, hx.1, h, (hz x hx.1).1 hx.2⟩
    · intro x hx
      have hxP : x ∈ P := hF.1.1 hx
      exact ⟨hxP, (hz x hxP).2 (fun i => (B.vanishes i hx).2)⟩
  have hpos : ∃ y ∈ P, 0 < H y := by
    by_contra h
    have he : P = F := by
      rw [← hzero]
      apply Set.Subset.antisymm _ (fun (_ : BPPoint n) (hx : _ ∈ {x ∈ P | H x = 0}) => hx.1)
      intro x hx
      exact ⟨hx, le_antisymm (le_of_not_gt (fun hp => h ⟨x, hx, hp⟩))
        (hnonneg x hx)⟩
    have hd := bp_full_dim hP
    rw [he, hF.2] at hd
    omega
  have hint : ∀ v ∈ P.extremePoints ℝ,
      ∃ j : ℕ, j ≤ k ∧ H v = (j : ℝ) := by
    intro v hv
    let S := Finset.univ.filter (fun i => B.g i v = 1)
    refine ⟨S.card, ?_, ?_⟩
    · simpa using (Finset.card_le_univ S)
    · change (∑ i, B.g i v) = (S.card : ℝ)
      calc
        _ = ∑ i : Fin k, if B.g i v = 1 then (1 : ℝ) else 0 := by
          apply Finset.sum_congr rfl
          intro i _
          rcases B.binary i v hv with h | h <;> simp [h]
        _ = _ := by simp [← Finset.sum_filter, S]
  obtain ⟨L, j, _, hj, _, hd, hs⟩ :=
    Sec2.lemma_2_3_b_int hn hP hnt H ⟨hnonneg, a, haP, ha0⟩ hpos k hint
  rw [hzero] at hs
  have hle := Submodule.finrank_mono hs
  change affineDim L ≤ affineDim F at hle
  rw [hF.2] at hle
  omega

private lemma bp_family_exists {n : ℕ} {P F : Set (BPPoint n)}
    (hn : 1 ≤ n) (hP : IsFullDimPolytope P)
    (hnt : HasNoTriangularTwoFace P) (hcs : IsCentrallySymmetric P)
    (hF : IsTwoFace P F)
    (hbinary : ∀ g : BPHeight n, IsNormalizedFacetSlack P g →
      F ⊆ {x ∈ P | g x = 0} →
      ∀ x ∈ P.extremePoints ℝ, g x = 0 ∨ g x = 1)
    (k : ℕ) (hk : k + 2 ≤ n) : Nonempty (BPFamily P F k) := by
  induction k with
  | zero =>
    exact ⟨⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩
  | succ k ih =>
    obtain ⟨B⟩ := ih (by omega)
    obtain ⟨y, hy, hny, hy0⟩ :=
      bp_family_enlarge hn hP hnt hF (by omega) B
    obtain ⟨g, hg, hgF, hgy⟩ := bp_facet_through hP hF.1 hy hny
    have hb := hbinary g hg hgF
    have hw (i : Fin k) :
        ∃ x ∈ P.extremePoints ℝ, B.g i x = 0 ∧ g x = 1 := by
      let A := {x ∈ P | B.g i x = 0}
      have hA : IsFace P A := (B.normalized i).2.2.2.1
      by_contra h
      have hs : P.extremePoints ℝ ∩ A ⊆ {x | g x = 0} := by
        intro x hx
        rcases hb x hx.1 with h0 | h1
        · exact h0
        · exact (h ⟨x, hx.1, hx.2.2, h1⟩).elim
      have hc : Convex ℝ {x | g x = 0} := by
        intro x hx z hz a b _ _ hab
        change g (a • x + b • z) = 0
        change g x = 0 at hx
        change g z = 0 at hz
        rw [affine_mix_value g x z hab, hx, hz]
        ring
      have hsub := convexHull_min hs hc
      rw [bp_face_hull hP.1 hA] at hsub
      exact hgy.ne' (hsub ⟨hy, hy0 i⟩)
    obtain ⟨o, ho⟩ := hcs
    have hrev (i : Fin k) :
        ∃ x ∈ P.extremePoints ℝ, g x = 0 ∧ B.g i x = 1 := by
      obtain ⟨x, hx, hi, hxg⟩ := hw i
      have he : (2 : ℝ) • o - x + x = (2 : ℝ) • o := by abel
      refine ⟨_, reflection_extreme_aux ho hx, ?_, ?_⟩
      · linarith [affine_double_value g he, symmetric_slack_center ho g hg]
      · linarith [affine_double_value (B.g i) he,
          symmetric_slack_center ho (B.g i) (B.normalized i)]
    refine ⟨⟨Fin.cons g B.g, ?_, ?_, ?_, ?_⟩⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hg
      · exact B.normalized j
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hgF
      · exact B.vanishes j
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hb
      · exact B.binary j
    · intro i j
      refine Fin.cases ?_ (fun u => ?_) i
      · refine Fin.cases ?_ (fun v => ?_) j
        · exact fun h => (h rfl).elim
        · exact fun _ => hrev v
      · refine Fin.cases ?_ (fun v => ?_) j
        · exact fun _ => hw u
        · intro h
          exact B.separated u v (fun he => h (congrArg Fin.succ he))

private noncomputable def bp_bit_slack {n : ℕ} (g : BPHeight n) (b : ℝ) :
    BPHeight n :=
  if b = 0 then g else AffineMap.const ℝ _ (1 : ℝ) - g

private lemma bp_bit_zero {n : ℕ} (g : BPHeight n) (b : ℝ)
    (hb : b = 0 ∨ b = 1) (x : BPPoint n) :
    bp_bit_slack g b x = 0 ↔ g x = b := by
  rcases hb with rfl | rfl
  · simp [bp_bit_slack]
  · simp only [bp_bit_slack, one_ne_zero, ↓reduceIte]
    change (1 : ℝ) - g x = 0 ↔ g x = 1
    constructor <;> intro h <;> linarith

private lemma bp_bit_nonneg {n : ℕ} {P : Set (BPPoint n)}
    {g : BPHeight n} (hg : IsNormalizedFacetSlack P g)
    (b : ℝ) {x : BPPoint n} (hx : x ∈ P) :
    0 ≤ bp_bit_slack g b x := by
  by_cases he : b = 0
  · simpa [bp_bit_slack, he] using (hg.1 x hx).1
  · simpa [bp_bit_slack, he] using sub_nonneg.mpr (hg.1 x hx).2

private lemma bp_bit_binary {n : ℕ} (g : BPHeight n) (b : ℝ)
    {x : BPPoint n} (hx : g x = 0 ∨ g x = 1) :
    bp_bit_slack g b x = 0 ∨ bp_bit_slack g b x = 1 := by
  by_cases h : b = 0 <;> rcases hx with hx | hx <;>
    simp [bp_bit_slack, h, hx]

private lemma bp_tangent_nonneg {n : ℕ} {P : Set (BPPoint n)}
    (g : BPHeight n) (hg : ∀ x ∈ P, 0 ≤ g x)
    {x v : BPPoint n} (hx : g x = 0)
    (hv : v ∈ Sec2.tangentCone P x) :
    0 ≤ g.linear v := by
  obtain ⟨r, y, hr, hy, rfl⟩ := hv
  rw [map_smul, smul_eq_mul, bp_diff, hx, sub_zero]
  exact mul_nonneg hr (hg y hy)

private lemma bp_pair_witness {n k : ℕ} {P F : Set (BPPoint n)}
    (B : BPFamily P F k) (hcs : IsCentrallySymmetric P)
    (hF : F.Nonempty) (i j : Fin k) (hij : i ≠ j)
    {a b : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    ∃ x ∈ P, B.g i x = a ∧ B.g j x = b := by
  obtain ⟨p, hp⟩ := hF
  obtain ⟨o, ho⟩ := hcs
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact ⟨p, (B.vanishes i hp).1, (B.vanishes i hp).2, (B.vanishes j hp).2⟩
  · obtain ⟨x, hx, hi, hj⟩ := B.separated i j hij
    exact ⟨x, hx.1, hi, hj⟩
  · obtain ⟨x, hx, hj, hi⟩ := B.separated j i (Ne.symm hij)
    exact ⟨x, hx.1, hi, hj⟩
  · have he : (2 : ℝ) • o - p + p = (2 : ℝ) • o := by abel
    refine ⟨_, (ho p).2 (B.vanishes i hp).1, ?_, ?_⟩
    · linarith [affine_double_value (B.g i) he, (B.vanishes i hp).2,
        symmetric_slack_center ho (B.g i) (B.normalized i)]
    · linarith [affine_double_value (B.g j) he, (B.vanishes j hp).2,
        symmetric_slack_center ho (B.g j) (B.normalized j)]

private lemma bp_flip {n k : ℕ} {P F : Set (BPPoint n)}
    (hn : 1 ≤ n) (hP : IsFullDimPolytope P)
    (hnt : HasNoTriangularTwoFace P) (hcs : IsCentrallySymmetric P)
    (hF : F.Nonempty) (B : BPFamily P F k)
    {x : BPPoint n} (hx : x ∈ P.extremePoints ℝ)
    (i : Fin k) {b : ℝ} (hb : b = 0 ∨ b = 1) :
    ∃ u ∈ P.extremePoints ℝ, B.g i u = b ∧
      (∀ j, j ≠ i → B.g j u = B.g j x) ∧
      ∀ y ∈ P, B.g i y = b → y - u ∈ Sec2.tangentCone P x := by
  by_cases hix : B.g i x = b
  · refine ⟨x, hx, hix, fun _ _ => rfl, ?_⟩
    intro y hy _
    exact ⟨1, y, zero_le_one, hy, by simp⟩
  let H := bp_bit_slack (B.g i) b
  have hH (y) (hy : y ∈ P) : 0 ≤ H y :=
    bp_bit_nonneg (B.normalized i) b hy
  have hHz (y) : H y = 0 ↔ B.g i y = b :=
    bp_bit_zero _ _ hb _
  have hx1 : H x = 1 :=
    (bp_bit_binary (B.g i) b (B.binary i x hx)).resolve_left
      (fun h => hix ((hHz x).1 h))
  have hmin : ∃ y ∈ P, H y = 0 := by
    rcases hb with hb | hb
    · obtain ⟨y, hy, hy0⟩ := (B.normalized i).2.1
      exact ⟨y, hy, (hHz y).2 (hy0.trans hb.symm)⟩
    · obtain ⟨y, hy, hy1⟩ := (B.normalized i).2.2.1
      exact ⟨y, hy, (hHz y).2 (hy1.trans hb.symm)⟩
  have hgap : ∀ v ∈ P.extremePoints ℝ, 0 < H v → 1 ≤ H v := by
    intro v hv hp
    exact ((bp_bit_binary (B.g i) b (B.binary i v hv)).resolve_left hp.ne').ge
  obtain ⟨u, ⟨hu, huv, _, hcone⟩, _⟩ :=
    Sec2.lemma_2_3_a hn hP hnt H ⟨hH, hmin⟩
      ⟨x, hx.1, by rw [hx1]; norm_num⟩ zero_lt_one hgap hx hx1
  refine ⟨u, huv, (hHz u).1 hu.2, ?_, ?_⟩
  · intro j hji
    let J := bp_bit_slack (B.g j) (B.g j x)
    have hJ (y) (hy : y ∈ P) : 0 ≤ J y :=
      bp_bit_nonneg (B.normalized j) _ hy
    have hJz (y) : J y = 0 ↔ B.g j y = B.g j x :=
      bp_bit_zero _ _ (B.binary j x hx) _
    obtain ⟨y, hy, hyi, hyj⟩ :=
      bp_pair_witness B hcs hF i j (Ne.symm hji) hb (B.binary j x hx)
    have hle := bp_tangent_nonneg J hJ ((hJz x).2 rfl)
      (hcone y ⟨hy, (hHz y).2 hyi⟩)
    rw [bp_diff, (hJz y).2 hyj] at hle
    exact (hJz u).1 (by linarith [hJ u hu.1])
  · intro y hy hyi
    exact hcone y ⟨hy, (hHz y).2 hyi⟩

private lemma bp_tangent_comp {n : ℕ} {P : Set (BPPoint n)}
    {x u y v : BPPoint n} (g : BPHeight n)
    (he : g y = g v)
    (hcone : ∀ q ∈ P, g q = g u → q - u ∈ Sec2.tangentCone P x)
    (h : y - v ∈ Sec2.tangentCone P u) (hx : x ∈ P) :
    y - v ∈ Sec2.tangentCone P x := by
  obtain ⟨r, q, hr, hq, heq⟩ := h
  by_cases hr0 : r = 0
  · rw [heq, hr0, zero_smul]
    exact ⟨0, x, le_rfl, hx, by simp⟩
  have hl := congrArg g.linear heq
  rw [bp_diff, map_smul, smul_eq_mul, bp_diff, he, sub_self] at hl
  have hqu := sub_eq_zero.mp ((mul_eq_zero.mp hl.symm).resolve_left hr0)
  obtain ⟨s, p, hs, hp, he'⟩ := hcone q hq hqu
  exact ⟨r * s, p, mul_nonneg hr hs, hp, by rw [heq, he', mul_smul]⟩

private lemma bp_move {n k : ℕ} {P F : Set (BPPoint n)}
    (hn : 1 ≤ n) (hP : IsFullDimPolytope P)
    (hnt : HasNoTriangularTwoFace P) (hcs : IsCentrallySymmetric P)
    (hF : F.Nonempty) (B : BPFamily P F k)
    (t : BPPoint k) (ht : BPCorner t)
    (s : Finset (Fin k)) :
    ∀ x ∈ P.extremePoints ℝ, ∃ u ∈ P.extremePoints ℝ,
      (∀ i ∈ s, B.g i u = t i) ∧
      (∀ i ∉ s, B.g i u = B.g i x) ∧
      ∀ y ∈ P, (∀ i, B.g i y = B.g i u) →
        y - u ∈ Sec2.tangentCone P x := by
  induction s using Finset.induction_on with
  | empty =>
    intro x hx
    refine ⟨x, hx, by simp, fun _ _ => rfl, ?_⟩
    intro y hy _
    exact ⟨1, y, zero_le_one, hy, by simp⟩
  | @insert i s hi ih =>
    intro x hx
    obtain ⟨v, hv, hvi, hvj, hc⟩ :=
      bp_flip hn hP hnt hcs hF B hx i (ht i)
    obtain ⟨u, hu, hus, huout, hcu⟩ := ih v hv
    refine ⟨u, hu, ?_, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (huout _ hi).trans hvi
      · exact hus _ hj
    · intro j hj
      have hji : j ≠ i := fun he => hj (Finset.mem_insert.mpr (Or.inl he))
      have hjs : j ∉ s := fun h => hj (Finset.mem_insert.mpr (Or.inr h))
      exact (huout j hjs).trans (hvj j hji)
    · intro y hy hey
      exact bp_tangent_comp (u := v) (B.g i) (hey i)
        (fun q hq he => hc q hq (he.trans hvi)) (hcu y hy hey) hx.1

private lemma bp_all_corners {n k : ℕ} {P F : Set (BPPoint n)}
    (hn : 1 ≤ n) (hP : IsFullDimPolytope P)
    (hnt : HasNoTriangularTwoFace P) (hcs : IsCentrallySymmetric P)
    (hF : F.Nonempty) (B : BPFamily P F k)
    {a : BPPoint n} (ha : a ∈ P.extremePoints ℝ)
    (t : BPPoint k) (ht : BPCorner t) :
    ∃ u ∈ P.extremePoints ℝ, ∀ i, B.g i u = t i := by
  obtain ⟨u, hu, he, _, _⟩ :=
    bp_move hn hP hnt hcs hF B t ht Finset.univ a ha
  exact ⟨u, hu, fun i => he i (Finset.mem_univ _)⟩

private lemma bp_corner_extreme {d : ℕ} {x : BPPoint d}
    (hx : BPCorner x) : x ∈ (unitCube d).extremePoints ℝ := by
  have hmem : x ∈ unitCube d := by
    intro i
    rcases hx i with h | h <;> simp [h]
  refine ⟨hmem, ?_⟩
  rintro u hu v hv ⟨a, b, ha, hb, hab, he⟩
  have heq (i : Fin d) : u i = x i ∧ v i = x i := by
    have hm : a * u i + b * v i = x i := congrFun he i
    have hu0 := (hu i).1
    have hu1 := (hu i).2
    have hv0 := (hv i).1
    have hv1 := (hv i).2
    rcases hx i with hi | hi
    · have hay : a * u i = 0 := by
        linarith [mul_nonneg ha.le hu0, mul_nonneg hb.le hv0]
      have hbz : b * v i = 0 := by linarith
      rw [hi]
      exact ⟨(mul_eq_zero.mp hay).resolve_left ha.ne',
        (mul_eq_zero.mp hbz).resolve_left hb.ne'⟩
    · have hay : a * (1 - u i) = 0 := by
        linarith [mul_nonneg ha.le (sub_nonneg.mpr hu1),
          mul_nonneg hb.le (sub_nonneg.mpr hv1)]
      have hbz : b * (1 - v i) = 0 := by linarith
      rw [hi]
      exact ⟨(sub_eq_zero.mp ((mul_eq_zero.mp hay).resolve_left ha.ne')).symm,
        (sub_eq_zero.mp ((mul_eq_zero.mp hbz).resolve_left hb.ne')).symm⟩
  have hu' : u = x := funext fun i => (heq i).1
  have hv' : v = x := funext fun i => (heq i).2
  grind

private lemma bp_cube_min {d : ℕ} {C : Set (BPPoint d)}
    (hc : Convex ℝ C) (hb : ∀ x : BPPoint d, BPCorner x → x ∈ C) :
    unitCube d ⊆ C := by
  classical
  have haux (s : Finset (Fin d)) :
      ∀ x ∈ unitCube d, (∀ i ∉ s, x i = 0 ∨ x i = 1) → x ∈ C := by
    induction s using Finset.induction_on with
    | empty =>
      intro x _ hx
      exact hb x (fun i => hx i (by simp))
    | @insert i s hi ih =>
      intro x hx hout
      let u := Function.update x i (0 : ℝ)
      let v := Function.update x i (1 : ℝ)
      have hu : u ∈ C := by
        apply ih
        · intro j
          by_cases hji : j = i
          · simp [u, hji]
          · simpa [u, hji] using hx j
        · intro j hj
          by_cases hji : j = i
          · simp [u, hji]
          · simpa [u, hji] using hout j (by simp [hji, hj])
      have hv : v ∈ C := by
        apply ih
        · intro j
          by_cases hji : j = i
          · simp [v, hji]
          · simpa [v, hji] using hx j
        · intro j hj
          by_cases hji : j = i
          · simp [v, hji]
          · simpa [v, hji] using hout j (by simp [hji, hj])
      have he : (1 - x i) • u + x i • v = x := by
        ext j
        by_cases hji : j = i
        · simp [u, v, hji]
        · simp [u, v, hji]
          <;> ring
      rw [← he]
      exact hc hu hv (sub_nonneg.mpr (hx i).2) (hx i).1 (sub_add_cancel _ _)
  exact fun x hx => haux Finset.univ x hx (by simp)

private lemma bp_square_four :
    4 ≤ ((unitCube 2).extremePoints ℝ).ncard := by
  let S : Finset (BPPoint 2) :=
    {![0, 0], ![0, 1], ![1, 0], ![1, 1]}
  have hs : (S : Set (BPPoint 2)) ⊆ (unitCube 2).extremePoints ℝ := by
    intro x hx
    apply bp_corner_extreme
    simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      intro i <;> fin_cases i <;> simp
  have hsub : (unitCube 2).extremePoints ℝ ⊆ (S : Set (BPPoint 2)) := by
    have he : unitCube 2 = convexHull ℝ (S : Set (BPPoint 2)) := by
      apply Set.Subset.antisymm
      · apply bp_cube_min (convex_convexHull ℝ _)
        intro x hx
        apply subset_convexHull ℝ _
        have he : x = ![x 0, x 1] := by
          ext i
          fin_cases i <;> rfl
        rw [he]
        rcases hx 0 with h0 | h0 <;> rcases hx 1 with h1 | h1 <;>
          simp [S, h0, h1]
      · apply convexHull_min (fun x hx => (hs hx).1)
        intro x hx y hy a b ha hb hab i
        change a * x i + b * y i ∈ Set.Icc (0 : ℝ) 1
        exact ⟨add_nonneg (mul_nonneg ha (hx i).1) (mul_nonneg hb (hy i).1),
          by linarith [mul_le_mul_of_nonneg_left (hx i).2 ha,
            mul_le_mul_of_nonneg_left (hy i).2 hb]⟩
    rw [he]
    exact bp_extreme_subset _
  have he := Set.Subset.antisymm hsub hs
  rw [he, Set.ncard_coe_finset]
  have h01 : (0 : ℝ) ≠ 1 := zero_ne_one
  have hne (a b c e : ℝ) (h : a ≠ c ∨ b ≠ e) :
      (![a, b] : BPPoint 2) ≠ ![c, e] := by
    intro he'
    rcases h with h | h
    · exact h (congrFun he' 0)
    · exact h (congrFun he' 1)
  simp [S, hne 0 0 0 1 (Or.inr h01), hne 0 0 1 0 (Or.inl h01),
    hne 0 0 1 1 (Or.inl h01), hne 0 1 1 0 (Or.inl h01),
    hne 0 1 1 1 (Or.inl h01), hne 1 0 1 1 (Or.inr h01)]

private lemma bp_parallel_no_triangle {d : ℕ} {D : Set (BPPoint d)}
    (hD : IsParallelotope D) : HasNoTriangularTwoFace D := by
  obtain ⟨e, he⟩ := hD
  intro G hG
  have hp := box_exposed_face e.toAffineMap e.injective he hG.1
  unfold IsParallelotopeFace at hp
  rw [hG.2] at hp
  obtain ⟨j, hj, hjG⟩ := hp
  rw [← hjG, embedding_extreme_ncard j hj]
  exact bp_square_four

private noncomputable def bp_rowDet {m : ℕ} (v : Fin m → BPPoint m) : ℝ :=
  (Matrix.of v).det

private lemma bp_rowDet_sum {m : ℕ} (v : Fin m → BPPoint m)
    (a : Fin m → Fin m → ℝ) :
    bp_rowDet (fun i => ∑ j, a i j • v j) = bp_rowDet a * bp_rowDet v := by
  have he : Matrix.of (fun i => ∑ j, a i j • v j) =
      Matrix.of a * Matrix.of v := by
    ext i j
    simp [Matrix.mul_apply, Finset.sum_apply]
  unfold bp_rowDet
  rw [he, Matrix.det_mul]

private lemma bp_rowDet_replace {m : ℕ} (v : Fin m → BPPoint m)
    (i : Fin m) (a : Fin m → ℝ) :
    bp_rowDet (Function.update v i (∑ j, a j • v j)) = a i * bp_rowDet v :=
  Matrix.det_updateRow_sum (Matrix.of v) i a

private lemma bp_coord_basis {m : ℕ} (b : Module.Basis (Fin m) ℝ (BPPoint m))
    (i j : Fin m) :
    b.equivFun (b i) j = if i = j then 1 else 0 := by
  simp [Module.Basis.equivFun_apply, Finsupp.single_apply, eq_comm]

private lemma bp_rowDet_basis_ne {m : ℕ}
    (b : Module.Basis (Fin m) ℝ (BPPoint m)) :
    bp_rowDet b ≠ 0 := by
  let a := fun i : Fin m => b.equivFun (Pi.single i (1 : ℝ))
  have he : (fun i => ∑ j, a i j • b j) =
      (fun i : Fin m => Pi.single i (1 : ℝ)) := by
    funext i
    exact b.sum_repr _
  have h := bp_rowDet_sum (⇑b) a
  rw [he] at h
  have hid : Matrix.of (fun i : Fin m => Pi.single i (1 : ℝ)) =
      (1 : Matrix (Fin m) (Fin m) ℝ) := by
    ext i j
    simp [Pi.single_apply, Matrix.one_apply, eq_comm]
  unfold bp_rowDet at h
  rw [hid, Matrix.det_one] at h
  intro hz
  unfold bp_rowDet at hz
  rw [hz, mul_zero] at h
  exact one_ne_zero h

private lemma bp_basis_from_det {m : ℕ} (v : Fin m → BPPoint m)
    (hv : bp_rowDet v ≠ 0) :
    ∃ b : Module.Basis (Fin m) ℝ (BPPoint m), ⇑b = v := by
  have hind : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have h := bp_rowDet_replace v i a
    have h0 := bp_rowDet_replace v i 0
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_mul] at h0
    rw [ha, h0] at h
    exact (mul_eq_zero.mp h.symm).resolve_right hv
  have hc : Fintype.card (Fin m) = Module.finrank ℝ (BPPoint m) := by simp
  exact ⟨basisOfLinearIndependentOfCardEqFinrank' v hind hc,
    coe_basisOfLinearIndependentOfCardEqFinrank' v hind hc⟩

private lemma bp_coord_expand {m : ℕ} (b : Module.Basis (Fin m) ℝ (BPPoint m))
    (x : BPPoint m) :
    ∑ i, b.equivFun x i • b i = x :=
  b.sum_repr x

private lemma bp_replace_basis {m : ℕ}
    (b : Module.Basis (Fin m) ℝ (BPPoint m))
    (i : Fin m) (z : BPPoint m) (hz : b.equivFun z i ≠ 0) :
    ∃ b' : Module.Basis (Fin m) ℝ (BPPoint m),
      ⇑b' = Function.update (⇑b) i z ∧
      bp_rowDet b' = b.equivFun z i * bp_rowDet b := by
  have he := bp_rowDet_replace (⇑b) i (b.equivFun z)
  rw [bp_coord_expand b z] at he
  obtain ⟨b', hb'⟩ := bp_basis_from_det (Function.update (⇑b) i z)
    (by rw [he]; exact mul_ne_zero hz (bp_rowDet_basis_ne b))
  exact ⟨b', hb', by rw [hb', he]⟩

private lemma bp_integral_coords {m : ℕ} {Λ : AddSubgroup (BPPoint m)}
    (b : Module.Basis (Fin m) ℝ (BPPoint m))
    (hb : (Λ : Set (BPPoint m)) =
      (Submodule.span ℤ (Set.range b) : Set (BPPoint m)))
    {u : BPPoint m} (hu : u ∈ Λ) (i : Fin m) :
    ∃ k : ℤ, b.equivFun u i = k := by
  have hm : u ∈ Submodule.span ℤ (Set.range b) := by
    change u ∈ (Λ : Set (BPPoint m)) at hu
    rwa [hb] at hu
  clear hu
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    refine ⟨if j = i then 1 else 0, ?_⟩
    rw [bp_coord_basis]
    split_ifs <;> simp
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨c, hc⟩ := hy
    exact ⟨a + c, by rw [map_add, Pi.add_apply, ha, hc, Int.cast_add]⟩
  | smul k x _ hx =>
    obtain ⟨a, ha⟩ := hx
    refine ⟨k * a, ?_⟩
    rw [map_zsmul, Pi.smul_apply, zsmul_eq_mul, ha, Int.cast_mul]

private lemma bp_det_multiple {m : ℕ} {Λ : AddSubgroup (BPPoint m)}
    (b : Module.Basis (Fin m) ℝ (BPPoint m))
    (hb : (Λ : Set (BPPoint m)) =
      (Submodule.span ℤ (Set.range b) : Set (BPPoint m)))
    (v : Fin m → BPPoint m) (hv : ∀ i, v i ∈ Λ) :
    ∃ k : ℕ, |bp_rowDet v| = (k : ℝ) * |bp_rowDet b| := by
  choose a ha using fun i j => bp_integral_coords b hb (hv i) j
  let A : Matrix (Fin m) (Fin m) ℤ := Matrix.of a
  let c := fun i j => (a i j : ℝ)
  have he : (fun i => ∑ j, c i j • b j) = v := by
    funext i
    simp only [c, ← ha]
    exact b.sum_repr _
  have hm := bp_rowDet_sum (⇑b) c
  rw [he] at hm
  have hcast : bp_rowDet c = (A.det : ℝ) :=
    ((Int.castRingHom ℝ).map_det A).symm
  rw [hm, hcast, abs_mul]
  refine ⟨A.det.natAbs, ?_⟩
  have habs : |(A.det : ℝ)| = (A.det.natAbs : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [habs]

private lemma bp_frame {n : ℕ} {Λ : AddSubgroup (BPPoint n)}
    {P F : Set (BPPoint n)}
    (hP : IsLatticePolytope Λ P) (hF : IsTwoFace P F) :
    ∃ (d : ℕ) (e : BPPoint n ≃ᵃ[ℝ] (BPPoint d × BPPoint 2)),
      d + 2 = n ∧
      (∀ x y, (e x).1 = (e y).1 ↔ x - y ∈ vectorSpan ℝ F) ∧
      volume.real (e '' P) ≤ normalizedLatticeVolume Λ P ∧
      ∀ x ∈ P.extremePoints ℝ,
        (e x).1 ∈ integerLattice d ∧ (e x).2 ∈ integerLattice 2 := by
  classical
  have hn2 : 2 ≤ n := by
    have hle := Submodule.finrank_mono (vectorSpan_mono ℝ hF.1.1)
    change affineDim F ≤ affineDim P at hle
    rw [hF.2, bp_full_dim hP.1] at hle
    exact hle
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 2 := ⟨n - 2, by omega⟩
  let W : Submodule ℝ (BPPoint (d + 2)) := vectorSpan ℝ F
  obtain ⟨a, ha, haF⟩ := bp_face_vertex hP.1.1 hF.1
  obtain ⟨v₀, _, hv₀⟩ := hP.2.2
  have hdiff (x : BPPoint (d + 2)) (hx : x ∈ P.extremePoints ℝ) :
      x - a ∈ Λ := by
    rw [show x - a = (x - v₀) - (a - v₀) by abel]
    exact Λ.sub_mem (hv₀ x hx) (hv₀ a ha)
  let S : Set (BPPoint (d + 2)) := {u | ∃ x ∈ P.extremePoints ℝ ∩ F, u = x - a}
  have hS_W : S ⊆ (W : Set (BPPoint (d + 2))) := by
    rintro _ ⟨x, hx, rfl⟩
    exact bp_span_mem hx.2 haF
  have hS_Λ : ∀ u ∈ S, u ∈ Λ := by
    rintro _ ⟨x, hx, rfl⟩
    exact hdiff x hx.1
  have hW_eq : W = Submodule.span ℝ S := by
    apply le_antisymm _ (Submodule.span_le.mpr hS_W)
    have hFsub : F ⊆ {x | x - a ∈ Submodule.span ℝ S} := by
      rw [← bp_face_hull hP.1.1 hF.1]
      apply convexHull_min
      · intro x hx
        exact Submodule.subset_span ⟨x, hx, rfl⟩
      · intro x hx y hy t s _ _ hts
        change (t • x + s • y) - a ∈ Submodule.span ℝ S
        have he : (t • x + s • y) - a = t • (x - a) + s • (y - a) := by
          calc
            (t • x + s • y) - a = (t • x + s • y) - (t + s) • a := by rw [hts, one_smul]
            _ = t • (x - a) + s • (y - a) := by module
        rw [he]
        exact Submodule.add_mem _ (Submodule.smul_mem _ t hx) (Submodule.smul_mem _ s hy)
    change Submodule.span ℝ (F -ᵥ F) ≤ Submodule.span ℝ S
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, y, hy, rfl⟩
    change x - y ∈ Submodule.span ℝ S
    rw [show x - y = (x - a) - (y - a) by abel]
    exact Submodule.sub_mem _ (hFsub hx) (hFsub hy)
  have hW_rank : Module.finrank ℝ W = 2 := hF.2
  have hw0_ex : ∃ w₀ ∈ S, w₀ ≠ 0 := by
    by_contra h; push_neg at h
    have hle : W ≤ ⊥ := by
      rw [hW_eq]
      exact Submodule.span_le.mpr (fun u hu => by simp [h u hu])
    have hr := Submodule.finrank_mono hle
    simp [hW_rank] at hr
  obtain ⟨w₀, hw₀S, hw₀ne⟩ := hw0_ex
  have hw1_ex : ∃ w₁ ∈ S, w₁ ∉ Submodule.span ℝ ({w₀} : Set (BPPoint (d + 2))) := by
    by_contra h; push_neg at h
    have hle : W ≤ Submodule.span ℝ ({w₀} : Set (BPPoint (d + 2))) := by
      rw [hW_eq]
      exact Submodule.span_le.mpr h
    have hr := Submodule.finrank_mono hle
    rw [hW_rank, finrank_span_singleton hw₀ne] at hr
    omega
  obtain ⟨w₁, hw₁S, hw₁not⟩ := hw1_ex
  obtain ⟨v_lat, hv_li, hv_span⟩ := hP.2.1
  have hcard : Fintype.card (Fin (d + 2)) = Module.finrank ℝ (BPPoint (d + 2)) := by simp
  let aBas : Module.Basis (Fin (d + 2)) ℝ (BPPoint (d + 2)) :=
    basisOfLinearIndependentOfCardEqFinrank' v_lat hv_li hcard
  have haBas_span : (Λ : Set (BPPoint (d + 2))) =
      (Submodule.span ℤ (Set.range aBas) : Set (BPPoint (d + 2))) := by
    have he : ⇑aBas = v_lat := coe_basisOfLinearIndependentOfCardEqFinrank' v_lat hv_li hcard
    rwa [he]
  have haBas_mem (i : Fin (d + 2)) : aBas i ∈ Λ := by
    change aBas i ∈ (Λ : Set (BPPoint (d + 2)))
    rw [haBas_span]
    exact Submodule.subset_span (Set.mem_range_self i)
  let Adapted2 (b : Module.Basis (Fin (d + 2)) ℝ (BPPoint (d + 2))) : Prop :=
    (∀ i, b i ∈ Λ) ∧ (∀ j : Fin 2, b (Fin.natAdd d j) ∈ W)
  have hex_ad : ∃ b, Adapted2 b := by
    have hi0 : ∃ i₀, aBas.equivFun w₀ i₀ ≠ 0 := by
      by_contra h; push Not at h
      have he := bp_coord_expand aBas w₀
      simp [h] at he
      exact hw₀ne he.symm
    obtain ⟨i₀, hi₀⟩ := hi0
    let b1 := aBas.reindex (Equiv.swap i₀ (Fin.natAdd d 0))
    have hb1_mem (i) : b1 i ∈ Λ := by
      simp only [b1, Module.Basis.reindex_apply]; exact haBas_mem _
    have hb1_c : b1.equivFun w₀ (Fin.natAdd d 0) ≠ 0 := by
      simpa [b1, Module.Basis.reindex_apply] using hi₀
    obtain ⟨b2, hb2_eq, _⟩ := bp_replace_basis b1 (Fin.natAdd d 0) w₀ hb1_c
    have hb2_mem (i) : b2 i ∈ Λ := by
      rw [hb2_eq]
      by_cases hi : i = Fin.natAdd d 0
      · subst hi; rw [Function.update_self]; exact hS_Λ w₀ hw₀S
      · rw [Function.update_of_ne hi]; exact hb1_mem _
    have hb2_0 : b2 (Fin.natAdd d 0) = w₀ := by rw [hb2_eq, Function.update_self]
    have hi1 : ∃ i₁, i₁ ≠ Fin.natAdd d 0 ∧ b2.equivFun w₁ i₁ ≠ 0 := by
      by_contra h; push Not at h
      have he : w₁ = b2.equivFun w₁ (Fin.natAdd d 0) • w₀ := by
        conv_lhs => rw [← bp_coord_expand b2 w₁]
        rw [Finset.sum_eq_single (Fin.natAdd d 0)]
        · rw [hb2_0]
        · intro i _ hi; rw [h i hi, zero_smul]
        · simp
      apply hw₁not
      rw [he]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton w₀))
    obtain ⟨i₁, hi₁ne, hi₁⟩ := hi1
    let σ := Equiv.swap i₁ (Fin.natAdd d 1)
    let b3 := b2.reindex σ
    have h0ne1 : Fin.natAdd d (0 : Fin 2) ≠ Fin.natAdd d (1 : Fin 2) := by
      intro h; have := congrArg Fin.val h; simp at this
    have hσ0 : σ.symm (Fin.natAdd d 0) = Fin.natAdd d 0 := by
      simp [σ, Equiv.swap_apply_of_ne_of_ne hi₁ne.symm h0ne1]
    have hb3_mem (i) : b3 i ∈ Λ := by
      simp only [b3, Module.Basis.reindex_apply]; exact hb2_mem _
    have hb3_0 : b3 (Fin.natAdd d 0) = w₀ := by
      simp only [b3, Module.Basis.reindex_apply, hσ0]; exact hb2_0
    have hb3_c : b3.equivFun w₁ (Fin.natAdd d 1) ≠ 0 := by
      simpa [b3, σ, Module.Basis.reindex_apply] using hi₁
    obtain ⟨b4, hb4_eq, _⟩ := bp_replace_basis b3 (Fin.natAdd d 1) w₁ hb3_c
    refine ⟨b4, ?_, ?_⟩
    · intro i
      rw [hb4_eq]
      by_cases hi : i = Fin.natAdd d 1
      · subst hi; rw [Function.update_self]; exact hS_Λ w₁ hw₁S
      · rw [Function.update_of_ne hi]; exact hb3_mem _
    · intro j
      fin_cases j
      · change b4 (Fin.natAdd d 0) ∈ W
        rw [hb4_eq, Function.update_of_ne h0ne1, hb3_0]
        exact hS_W hw₀S
      · change b4 (Fin.natAdd d 1) ∈ W
        rw [hb4_eq, Function.update_self]
        exact hS_W hw₁S
  let p : ℕ → Prop := fun k =>
    ∃ b : Module.Basis (Fin (d + 2)) ℝ (BPPoint (d + 2)),
      Adapted2 b ∧ |bp_rowDet b| = (k : ℝ) * |bp_rowDet aBas|
  have hp : ∃ k, p k := by
    obtain ⟨b, hb⟩ := hex_ad
    obtain ⟨k, hk⟩ := bp_det_multiple aBas haBas_span (⇑b) hb.1
    exact ⟨k, b, hb, hk⟩
  obtain ⟨b, hb, hbe⟩ := Nat.find_spec hp
  have hmin : ∀ b', Adapted2 b' → |bp_rowDet b| ≤ |bp_rowDet b'| := by
    intro b' hb'
    obtain ⟨k, hk⟩ := bp_det_multiple aBas haBas_span (⇑b') hb'.1
    have hle : Nat.find hp ≤ k := Nat.find_min' hp ⟨b', hb', hk⟩
    rw [hbe, hk]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (abs_nonneg _)
  have hint_aux (u : BPPoint (d + 2)) (hu : u ∈ Λ) (i : Fin (d + 2))
      (hW : i.1 < d ∨ u ∈ W) : ∃ k : ℤ, b.equivFun u i = k := by
    let k : ℤ := ⌊b.equivFun u i⌋
    let z := u - k • b i
    have hz : z ∈ Λ := Λ.sub_mem hu (Λ.zsmul_mem (hb.1 i) k)
    have he : b.equivFun z i = b.equivFun u i - (k : ℝ) := by
      unfold z
      rw [map_sub, map_zsmul, Pi.sub_apply, Pi.smul_apply, zsmul_eq_mul,
        bp_coord_basis, if_pos rfl, mul_one]
    have hle : (k : ℝ) ≤ b.equivFun u i := Int.floor_le _
    have hlt : b.equivFun u i < (k : ℝ) + 1 := Int.lt_floor_add_one _
    refine ⟨k, ?_⟩
    by_contra hn
    have hpos : 0 < b.equivFun z i := by
      rw [he]; exact sub_pos.mpr (lt_of_le_of_ne hle (Ne.symm hn))
    have hlt1 : b.equivFun z i < 1 := by rw [he]; linarith
    obtain ⟨b', hb'eq, hdet⟩ := bp_replace_basis b i z hpos.ne'
    have hb' : Adapted2 b' := by
      refine ⟨?_, ?_⟩
      · intro j
        rw [hb'eq]
        by_cases hji : j = i
        · subst hji; rwa [Function.update_self]
        · rw [Function.update_of_ne hji]; exact hb.1 j
      · intro j
        rw [hb'eq]
        by_cases hji : Fin.natAdd d j = i
        · rw [hji, Function.update_self]
          have hnot : ¬ i.1 < d := by rw [← hji]; simp
          have huW : u ∈ W := hW.resolve_left hnot
          have hbiW : b i ∈ W := hji ▸ hb.2 j
          unfold z
          rw [← Int.cast_smul_eq_zsmul ℝ]
          exact W.sub_mem huW (W.smul_mem _ hbiW)
        · rw [Function.update_of_ne hji]; exact hb.2 j
    have hm := hmin b' hb'
    rw [hdet, abs_mul, abs_of_pos hpos] at hm
    have hdpos := abs_pos.mpr (bp_rowDet_basis_ne b)
    have hh := mul_lt_mul_of_pos_right hlt1 hdpos
    rw [one_mul] at hh
    exact (not_lt_of_ge hm) hh
  have hint_all (u : BPPoint (d + 2)) (hu : u ∈ Λ) (i : Fin (d + 2)) :
      ∃ k : ℤ, b.equivFun u i = k := by
    by_cases hi : i.1 < d
    · exact hint_aux u hu i (Or.inl hi)
    · have hex_m (m : Fin d) : ∃ k : ℤ, b.equivFun u (Fin.castAdd 2 m) = k :=
        hint_aux u hu (Fin.castAdd 2 m) (Or.inl m.2)
      choose km hkm using hex_m
      let w := u - ∑ m : Fin d, km m • b (Fin.castAdd 2 m)
      have hwΛ : w ∈ Λ :=
        Λ.sub_mem hu (Λ.sum_mem fun m _ => Λ.zsmul_mem (hb.1 _) _)
      have hw_cast (m : Fin d) : b.equivFun w (Fin.castAdd 2 m) = 0 := by
        unfold w
        rw [map_sub, map_sum, Pi.sub_apply, Finset.sum_apply, Finset.sum_eq_single m]
        · rw [map_zsmul, Pi.smul_apply, zsmul_eq_mul, bp_coord_basis, if_pos rfl,
            mul_one, hkm m, sub_self]
        · intro m' _ hne
          rw [map_zsmul, Pi.smul_apply, zsmul_eq_mul, bp_coord_basis,
            if_neg (fun h => hne (Fin.castAdd_injective d 2 h)), mul_zero]
        · simp
      have hwW : w ∈ W := by
        rw [← bp_coord_expand b w]
        apply Submodule.sum_mem
        intro idx _
        by_cases hidx : idx.1 < d
        · have he : idx = Fin.castAdd 2 ⟨idx.1, hidx⟩ := Fin.ext rfl
          rw [he, hw_cast, zero_smul]
          exact W.zero_mem
        · have he : idx = Fin.natAdd d ⟨idx.1 - d, by omega⟩ := Fin.ext (by simp; omega)
          rw [he]
          exact W.smul_mem _ (hb.2 _)
      obtain ⟨k, hk⟩ := hint_aux w hwΛ i (Or.inr hwW)
      refine ⟨k, ?_⟩
      unfold w at hk
      rw [map_sub, map_sum, Pi.sub_apply, Finset.sum_apply, Finset.sum_eq_zero, sub_zero] at hk
      · exact hk
      · intro m _
        have hne : Fin.castAdd 2 m ≠ i := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        rw [map_zsmul, Pi.smul_apply, zsmul_eq_mul, bp_coord_basis, if_neg hne, mul_zero]
  let e1 : BPPoint (d + 2) ≃ᵃ[ℝ] BPPoint (d + 2) :=
    (AffineEquiv.vaddConst ℝ (-a)).trans b.equivFun.toAffineEquiv
  have he1_apply (x : BPPoint (d + 2)) : e1 x = b.equivFun (x - a) := by
    change b.equivFun (x + -a) = b.equivFun (x - a)
    rw [sub_eq_add_neg]
  have he1_lin (u : BPPoint (d + 2)) : e1.linear u = b.equivFun u := by
    have h1 : e1 u = e1.linear u + e1 0 := affine_value e1.toAffineMap u
    rw [he1_apply, he1_apply, zero_sub, map_neg, map_sub] at h1
    have h2 : b.equivFun u - b.equivFun a = b.equivFun u + -b.equivFun a := sub_eq_add_neg _ _
    exact add_right_cancel (h1.symm.trans h2)
  have hlat_img : e1.linear '' (Λ : Set (BPPoint (d + 2))) =
      (integerLattice (d + 2) : Set (BPPoint (d + 2))) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨u, hu, rfl⟩
      rw [he1_lin]
      exact fun i => hint_all u hu i
    · intro z hz
      let u := b.equivFun.symm z
      have hu : u ∈ Λ := by
        have hsum : u = ∑ i, z i • b i := by
          simpa [u] using (b.sum_repr u).symm
        rw [hsum]
        apply Λ.sum_mem
        intro i _
        obtain ⟨k, hk⟩ := hz i
        rw [hk, Int.cast_smul_eq_zsmul]
        exact Λ.zsmul_mem (hb.1 i) k
      exact ⟨u, hu, by rw [he1_lin]; exact b.equivFun.apply_symm_apply z⟩
  have he1_vol : volume.real (e1 '' P) = normalizedLatticeVolume Λ P :=
    lattice_affine_coordinate_volume e1 hlat_img P
  let splitLin : BPPoint (d + 2) ≃ₗ[ℝ] (BPPoint d × BPPoint 2) :=
    { toFun := fun z => (fun m => z (Fin.castAdd 2 m), fun j => z (Fin.natAdd d j))
      invFun := fun p i =>
        if h : i.1 < d then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - d, by omega⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun z => by
        ext i
        by_cases h : i.1 < d
        · simp [h]
        · simp [h]; congr 1; ext; simp; omega
      right_inv := fun ⟨p, q⟩ => by
        apply Prod.ext
        · ext m; simp [m.2]
        · ext j
          simp }
  let e : BPPoint (d + 2) ≃ᵃ[ℝ] (BPPoint d × BPPoint 2) :=
    e1.trans splitLin.toAffineEquiv
  have hsplit_vol (U : Set (BPPoint (d + 2))) :
      volume.real (splitLin '' U) = volume.real U := by
    let eq1 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 2) => ℝ) (Fin.last (d + 1))
    let eq2 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (Fin.last d)
    let eq3 := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)
    let mp1 := MeasureTheory.volume_preserving_piFinSuccAbove
      (fun _ : Fin (d + 2) => ℝ) (Fin.last (d + 1))
    let mp2 := MeasureTheory.volume_preserving_piFinSuccAbove
      (fun _ : Fin (d + 1) => ℝ) (Fin.last d)
    let mp3 := MeasureTheory.volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)
    let eqA : (Fin (d + 2) → ℝ) ≃ᵐ (ℝ × (ℝ × (Fin d → ℝ))) :=
      eq1.trans ((MeasurableEquiv.refl ℝ).prodCongr eq2)
    have mpA : MeasurePreserving eqA volume volume :=
      ((MeasurePreserving.id volume).prod mp2).comp mp1
    let eqB : (ℝ × (ℝ × (Fin d → ℝ))) ≃ᵐ ((Fin d → ℝ) × (ℝ × ℝ)) :=
      (MeasurableEquiv.prodAssoc).symm.trans (MeasurableEquiv.prodComm)
    have mpB : MeasurePreserving eqB volume volume :=
      (Measure.measurePreserving_swap).comp
        (MeasureTheory.volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := Fin d → ℝ)).symm
    let eqC : (ℝ × ℝ) ≃ᵐ (Fin 2 → ℝ) :=
      (MeasurableEquiv.prodComm).trans eq3.symm
    have mpC : MeasurePreserving eqC volume volume :=
      mp3.symm.comp Measure.measurePreserving_swap
    let eqAll : (Fin (d + 2) → ℝ) ≃ᵐ ((Fin d → ℝ) × (Fin 2 → ℝ)) :=
      (eqA.trans eqB).trans ((MeasurableEquiv.refl (Fin d → ℝ)).prodCongr eqC)
    have mpAll : MeasurePreserving eqAll volume volume :=
      ((MeasurePreserving.id volume).prod mpC).comp (mpB.comp mpA)
    have heq_fn : ∀ z : BPPoint (d + 2), splitLin z = eqAll z := by
      intro z
      apply Prod.ext
      · ext m
        change z (Fin.castAdd 2 m) = z ((Fin.last (d + 1)).succAbove ((Fin.last d).succAbove m))
        congr 1; ext; simp [Fin.succAbove_last]
      · ext j
        fin_cases j
        · change z (Fin.natAdd d 0) = z ((Fin.last (d + 1)).succAbove (Fin.last d))
          congr 1; ext; simp [Fin.succAbove_last]
        · change z (Fin.natAdd d 1) = z (Fin.last (d + 1))
          rfl
    have him : splitLin '' U = eqAll.symm ⁻¹' U := by
      ext p
      constructor
      · rintro ⟨z, hz, rfl⟩
        rw [heq_fn z]
        change eqAll.symm (eqAll z) ∈ U
        rwa [eqAll.symm_apply_apply]
      · intro hp
        exact ⟨eqAll.symm p, hp, (heq_fn _).trans (eqAll.apply_symm_apply p)⟩
    unfold Measure.real
    rw [him]
    exact congrArg ENNReal.toReal (mpAll.symm.measure_preimage_equiv U)
  have hW_span2 : Submodule.span ℝ ({b (Fin.natAdd d 0), b (Fin.natAdd d 1)} : Set (BPPoint (d + 2))) = W := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_le.mpr
      rintro _ (rfl | rfl)
      · exact hb.2 0
      · exact hb.2 1
    · rw [hW_rank]
      have hli : LinearIndependent ℝ (fun j : Fin 2 => b (Fin.natAdd d j)) :=
        b.linearIndependent.comp (Fin.natAdd d) (Fin.natAdd_injective 2 d)
      have hrg : Set.range (fun j : Fin 2 => b (Fin.natAdd d j)) =
          ({b (Fin.natAdd d 0), b (Fin.natAdd d 1)} : Set (BPPoint (d + 2))) := by
        ext x
        constructor
        · rintro ⟨j, rfl⟩; fin_cases j <;> simp
        · rintro (rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
      rw [← hrg, finrank_span_eq_card hli]
      simp
  refine ⟨d, e, rfl, ?_, ?_, ?_⟩
  · intro x y
    constructor
    · intro h
      have hsub : ∀ m : Fin d, b.equivFun (x - y) (Fin.castAdd 2 m) = 0 := by
        intro m
        have hm := congrFun h m
        change b.equivFun (x - a) (Fin.castAdd 2 m) = b.equivFun (y - a) (Fin.castAdd 2 m) at hm
        rw [show x - y = (x - a) - (y - a) by abel, map_sub, Pi.sub_apply, hm, sub_self]
      rw [← bp_coord_expand b (x - y)]
      apply Submodule.sum_mem
      intro idx _
      by_cases hidx : idx.1 < d
      · have he : idx = Fin.castAdd 2 ⟨idx.1, hidx⟩ := Fin.ext rfl
        rw [he, hsub, zero_smul]
        exact W.zero_mem
      · have he : idx = Fin.natAdd d ⟨idx.1 - d, by omega⟩ := Fin.ext (by simp; omega)
        rw [he]
        exact W.smul_mem _ (hb.2 _)
    · intro hW
      change x - y ∈ W at hW
      rw [← hW_span2] at hW
      have hz_gen : ∀ u ∈ Submodule.span ℝ ({b (Fin.natAdd d 0), b (Fin.natAdd d 1)} : Set (BPPoint (d + 2))),
          ∀ m : Fin d, b.equivFun u (Fin.castAdd 2 m) = 0 := by
        intro u hu m
        induction hu using Submodule.span_induction with
        | mem w hw =>
          rcases hw with rfl | rfl
          · rw [bp_coord_basis, if_neg (fun h => by have := congrArg Fin.val h; simp at this; omega)]
          · rw [bp_coord_basis, if_neg (fun h => by have := congrArg Fin.val h; simp at this; omega)]
        | zero => simp
        | add w₁ w₂ _ _ h₁ h₂ => rw [map_add, Pi.add_apply, h₁, h₂, add_zero]
        | smul c w _ hw => rw [map_smul, Pi.smul_apply, hw, smul_zero]
      have hz : ∀ m : Fin d, b.equivFun (x - y) (Fin.castAdd 2 m) = 0 := hz_gen (x - y) hW
      ext m
      change b.equivFun (x - a) (Fin.castAdd 2 m) = b.equivFun (y - a) (Fin.castAdd 2 m)
      have h0 := hz m
      rw [show x - y = (x - a) - (y - a) by abel, map_sub, Pi.sub_apply] at h0
      linarith
  · have him : e '' P = splitLin '' (e1 '' P) := by
      rw [← Set.image_comp]; rfl
    rw [him, hsplit_vol, he1_vol]
  · intro x hx
    have hmem : e1 x ∈ integerLattice (d + 2) := by
      rw [he1_apply]
      exact fun i => hint_all (x - a) (hdiff x hx) i
    exact ⟨fun m => hmem (Fin.castAdd 2 m), fun j => hmem (Fin.natAdd d j)⟩

private lemma bp_frame_face {n d : ℕ} {P F : Set (BPPoint n)}
    (hF : IsFace P F)
    (e : BPPoint n ≃ᵃ[ℝ] (BPPoint d × BPPoint 2))
    (hk : ∀ x y, (e x).1 = (e y).1 ↔ x - y ∈ vectorSpan ℝ F)
    {a : BPPoint n} (ha : a ∈ F) :
    ∀ p, p ∈ F ↔ p ∈ P ∧ (e p).1 = (e a).1 := by
  obtain ⟨hsub, _, f, _, he⟩ := hF
  have hz : ∀ x ∈ F, f x = 0 := by
    intro x hx
    rw [he] at hx
    exact hx.2
  intro p
  constructor
  · intro hp
    exact ⟨hsub hp, (hk _ _).2 (bp_span_mem hp ha)⟩
  · rintro ⟨hp, heq⟩
    have h : f.linear (p - a) = 0 := bp_span_ker f hz ((hk _ _).1 heq)
    rw [bp_diff, hz a ha, sub_zero] at h
    rw [he]
    exact ⟨hp, h⟩

private noncomputable def bp_proj {n d : ℕ}
    (e : BPPoint n ≃ᵃ[ℝ] (BPPoint d × BPPoint 2)) :
    BPPoint n →ᵃ[ℝ] BPPoint d :=
  (LinearMap.fst ℝ (BPPoint d) (BPPoint 2)).toAffineMap.comp e.toAffineMap

private noncomputable def bp_vertical {n d : ℕ}
    (e : BPPoint n ≃ᵃ[ℝ] (BPPoint d × BPPoint 2)) :
    BPPoint n →ᵃ[ℝ] BPPoint 2 :=
  (LinearMap.snd ℝ (BPPoint d) (BPPoint 2)).toAffineMap.comp e.toAffineMap

private noncomputable def bp_section_map {n d : ℕ}
    (e : BPPoint n ≃ᵃ[ℝ] (BPPoint d × BPPoint 2))
    (z : BPPoint d) : BPPoint 2 →ᵃ[ℝ] BPPoint n :=
  e.symm.toAffineMap.comp
    ((LinearMap.inr ℝ (BPPoint d) (BPPoint 2)).toAffineMap +
      AffineMap.const ℝ _ (z, (0 : BPPoint 2)))

private lemma bp_section_apply {n d : ℕ}
    (e : BPPoint n ≃ᵃ[ℝ] (BPPoint d × BPPoint 2))
    (z : BPPoint d) (y : BPPoint 2) :
    e (bp_section_map e z y) = (z, y) := by
  change e (e.symm (((0 : BPPoint d), y) + (z, (0 : BPPoint 2)))) = _
  rw [e.apply_symm_apply]
  simp

private lemma bp_section_injective {n d : ℕ}
    (e : BPPoint n ≃ᵃ[ℝ] (BPPoint d × BPPoint 2)) (z : BPPoint d) :
    Function.Injective (bp_section_map e z) := by
  intro x y h
  have he := congrArg e h
  rw [bp_section_apply, bp_section_apply] at he
  exact congrArg Prod.snd he

private lemma bp_section_image {n d : ℕ} {P : Set (BPPoint n)}
    (e : BPPoint n ≃ᵃ[ℝ] (BPPoint d × BPPoint 2))
    (z : BPPoint d) :
    bp_section_map e z '' sectionAt (e '' P) z =
      {p ∈ P | (e p).1 = z} := by
  ext p
  constructor
  · rintro ⟨y, hy, rfl⟩
    have h : e (bp_section_map e z y) ∈ e '' P := by
      rw [bp_section_apply]
      exact hy
    exact ⟨(coordinate_mem e P _).1 h, congrArg Prod.fst (bp_section_apply e z y)⟩
  · rintro ⟨hp, hz⟩
    have he : e p = (z, (e p).2) := Prod.ext hz rfl
    exact ⟨(e p).2, ⟨p, hp, he⟩,
      e.injective ((bp_section_apply e z _).trans he.symm)⟩

private noncomputable def bp_pack {n d : ℕ} (g : Fin d → BPHeight n) :
    BPPoint n →ᵃ[ℝ] BPPoint d where
  toFun x i := g i x
  linear := LinearMap.pi fun i => (g i).linear
  map_vadd' := by
    intro x v
    funext i
    exact (g i).map_vadd' x v

private lemma bp_factor_equiv {n d : ℕ} {P F : Set (BPPoint n)}
    (e : BPPoint n ≃ᵃ[ℝ] (BPPoint d × BPPoint 2))
    (hk : ∀ x y, (e x).1 = (e y).1 ↔ x - y ∈ vectorSpan ℝ F)
    (B : BPFamily P F d)
    (hall : ∀ t : BPPoint d, BPCorner t →
      ∃ u ∈ P.extremePoints ℝ, ∀ i, B.g i u = t i) :
    ∃ b : BPPoint d ≃ᵃ[ℝ] BPPoint d, ∀ x i, b (e x).1 i = B.g i x := by
  let j : BPPoint d →ᵃ[ℝ] BPPoint n :=
    e.symm.toAffineMap.comp
      (LinearMap.inl ℝ (BPPoint d) (BPPoint 2)).toAffineMap
  let f := (bp_pack B.g).comp j
  have hj (z : BPPoint d) : e (j z) = (z, 0) := e.apply_symm_apply _
  have hf (x : BPPoint n) (i : Fin d) : f (e x).1 i = B.g i x := by
    have he : (e (j (e x).1)).1 = (e x).1 := by rw [hj]
    have h : (B.g i).linear (j (e x).1 - x) = 0 :=
      bp_span_ker (B.g i) (fun _ hx => (B.vanishes i hx).2) ((hk _ _).1 he)
    rw [bp_diff] at h
    exact sub_eq_zero.mp h
  have hs (t : BPPoint d) (ht : BPCorner t) : ∃ z, f z = t := by
    obtain ⟨u, _, hu⟩ := hall t ht
    exact ⟨(e u).1, funext fun i => (hf u i).trans (hu i)⟩
  obtain ⟨z, hz⟩ := hs 0 (fun _ => Or.inl rfl)
  have hsurj : Function.Surjective f.linear := by
    have htop : LinearMap.range f.linear = ⊤ := by
      apply top_unique
      intro x _
      have he : (∑ i, x i • (Pi.single i 1 : BPPoint d)) = x := by
        ext i
        simp [Finset.sum_apply, Pi.single_apply]
      rw [← he]
      apply Submodule.sum_mem
      intro i _
      apply Submodule.smul_mem
      have hbit : BPCorner (Pi.single i 1 : BPPoint d) := by
        intro j
        by_cases h : j = i <;> simp [Pi.single_apply, h, Ne.symm]
      obtain ⟨y, hy⟩ := hs _ hbit
      refine ⟨y - z, ?_⟩
      rw [map_sub]
      rw [affine_value f y] at hy
      rw [affine_value f z] at hz
      calc
        _ = (f.linear y + f 0) - (f.linear z + f 0) := by abel
        _ = _ := by rw [hy, hz, sub_zero]
    exact LinearMap.range_eq_top.mp htop
  have hinj : Function.Injective f.linear := by
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := f.linear) rfl).2 hsurj
  let L := LinearEquiv.ofBijective f.linear ⟨hinj, hsurj⟩
  let b : BPPoint d ≃ᵃ[ℝ] BPPoint d :=
    { toFun := f
      invFun := fun y => L.symm (y - f 0)
      left_inv := by
        intro x
        dsimp only
        rw [affine_value f x, add_sub_cancel_right]
        exact L.symm_apply_apply x
      right_inv := by
        intro y
        rw [affine_value f _]
        change L (L.symm (y - f 0)) + f 0 = y
        rw [L.apply_symm_apply, sub_add_cancel]
      linear := L
      map_vadd' := f.map_vadd' }
  exact ⟨b, hf⟩

private lemma bp_base {n d : ℕ} {P F : Set (BPPoint n)}
    (hP : IsFullDimPolytope P)
    (e : BPPoint n ≃ᵃ[ℝ] (BPPoint d × BPPoint 2))
    (B : BPFamily P F d)
    (b : BPPoint d ≃ᵃ[ℝ] BPPoint d)
    (hb : ∀ x i, b (e x).1 i = B.g i x)
    (hall : ∀ t : BPPoint d, BPCorner t →
      ∃ u ∈ P.extremePoints ℝ, ∀ i, B.g i u = t i)
    (hint : ∀ x ∈ P.extremePoints ℝ, (e x).1 ∈ integerLattice d) :
    let V := bp_proj e '' P.extremePoints ℝ
    IsLatticePolytope (integerLattice d) (convexHull ℝ V) ∧
      HasNoTriangularTwoFace (convexHull ℝ V) := by
  classical
  let V := bp_proj e '' P.extremePoints ℝ
  let D := convexHull ℝ V
  have hD : D = bp_proj e '' P := by
    unfold D V
    rw [bp_hull_image, (bp_vertices hP.1).2]
  have hf : V.Finite := (bp_vertices hP.1).1.image _
  have hp : IsPolytope D := by
    refine ⟨hf.toFinset, ?_⟩
    simp [D]
  have hi : (interior D).Nonempty := by
    obtain ⟨_, _, ⟨p, hp'⟩⟩ := coordinate_geometry e hP.1 hP.2
    let j : BPPoint d → BPPoint d × BPPoint 2 := fun z => (z, p.2)
    have hj : Continuous j := continuous_id.prodMk continuous_const
    have hsub : j ⁻¹' interior (e '' P) ⊆ D := by
      intro z hz
      obtain ⟨x, hx, he⟩ := interior_subset hz
      rw [hD]
      exact ⟨x, hx, congrArg Prod.fst he⟩
    exact ⟨p.1, interior_maximal hsub (isOpen_interior.preimage hj) hp'⟩
  have hlat : ∀ z ∈ D.extremePoints ℝ, z ∈ integerLattice d := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := bp_extreme_subset V hz
    exact hint x hx
  have hc : IsCompact D := by
    first
    | exact hf.isCompact_convexHull ℝ
    | exact hf.isCompact_convexHull
  obtain ⟨z, hz⟩ := compact_extreme_witness hc (hi.mono interior_subset)
  have hpar : IsParallelotope D := by
    have hbox : b '' D = unitCube d := by
      apply Set.Subset.antisymm
      · rw [hD]
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ i
        change b (e x).1 i ∈ Set.Icc (0 : ℝ) 1
        rw [hb]
        exact (B.normalized i).1 x hx
      · apply bp_cube_min
        · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a c ha hc' hac
          exact ⟨_, (convex_convexHull ℝ V) hx hy ha hc' hac,
            coordinate_mix b.toAffineMap x y hac⟩
        · intro t ht
          obtain ⟨u, hu, he⟩ := hall t ht
          exact ⟨(e u).1, subset_convexHull ℝ V ⟨u, hu, rfl⟩,
            funext fun i => (hb u i).trans (he i)⟩
    refine ⟨b.symm, ?_⟩
    rw [← hbox]
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨b x, ⟨x, hx, rfl⟩, b.symm_apply_apply x⟩
  exact ⟨⟨⟨hp, hi⟩, ⟨Pi.basisFun ℝ (Fin d),
    (Pi.basisFun ℝ (Fin d)).linearIndependent, integer_basis_span d⟩,
    z, hz, fun y hy => (integerLattice d).sub_mem (hlat y hy) (hlat z hz)⟩,
    bp_parallel_no_triangle hpar⟩

private lemma bp_fiber_face {n d : ℕ} {P F : Set (BPPoint n)}
    (e : BPPoint n ≃ᵃ[ℝ] (BPPoint d × BPPoint 2))
    (B : BPFamily P F d)
    (b : BPPoint d ≃ᵃ[ℝ] BPPoint d)
    (hb : ∀ x i, b (e x).1 i = B.g i x)
    {x : BPPoint n} (hx : x ∈ P.extremePoints ℝ) :
    IsFace P {p ∈ P | (e p).1 = (e x).1} := by
  let g : Fin d → BPHeight n :=
    fun i => bp_bit_slack (B.g i) (B.g i x)
  have hn (p) (hp : p ∈ P) (i : Fin d) : 0 ≤ g i p :=
    bp_bit_nonneg (B.normalized i) _ hp
  refine ⟨fun _ hp => hp.1, ⟨x, hx.1, rfl⟩, bp_sum g, ?_, ?_⟩
  · intro p hp
    change 0 ≤ ∑ i, g i p
    exact Finset.sum_nonneg fun i _ => hn p hp i
  · ext p
    change (p ∈ P ∧ (e p).1 = (e x).1) ↔
      (p ∈ P ∧ (∑ i, g i p) = 0)
    refine and_congr_right fun hp => ?_
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn p hp i)]
    constructor
    · intro he i _
      apply (bp_bit_zero _ _ (B.binary i x hx) p).2
      rw [← hb p i, ← hb x i, he]
    · intro h
      apply b.injective
      ext i
      rw [hb, hb]
      exact (bp_bit_zero _ _ (B.binary i x hx) p).1 (h i (Finset.mem_univ _))

private lemma bp_fiber_vertices {n d : ℕ} {P : Set (BPPoint n)}
    (hP : IsPolytope P)
    (e : BPPoint n ≃ᵃ[ℝ] (BPPoint d × BPPoint 2))
    (z : BPPoint d)
    (hface : IsFace P {p ∈ P | (e p).1 = z}) :
    IsPolytope (sectionAt (e '' P) z) ∧
      ∀ y ∈ (sectionAt (e '' P) z).extremePoints ℝ,
        ∃ x ∈ P.extremePoints ℝ, e x = (z, y) := by
  classical
  let A := {p ∈ P | (e p).1 = z}
  let S := P.extremePoints ℝ ∩ A
  let T := bp_vertical e '' S
  have hf : T.Finite :=
    ((bp_vertices hP).1.subset (show S ⊆ P.extremePoints ℝ from
      fun _ hx => hx.1)).image _
  have he : sectionAt (e '' P) z = convexHull ℝ T := by
    unfold T S
    rw [bp_hull_image, bp_face_hull hP hface]
    ext y
    constructor
    · intro hy
      change (z, y) ∈ e '' P at hy
      obtain ⟨x, hx, he⟩ := hy
      exact ⟨x, ⟨hx, congrArg Prod.fst he⟩, congrArg Prod.snd he⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx.1, Prod.ext hx.2 rfl⟩
  constructor
  · exact ⟨hf.toFinset, by simpa using he⟩
  · intro y hy
    rw [he] at hy
    obtain ⟨x, hx, rfl⟩ := bp_extreme_subset T hy
    exact ⟨x, hx.1, Prod.ext hx.2.2 rfl⟩

private lemma bp_vertical_extreme {n d : ℕ} {P : Set (BPPoint n)}
    (e : BPPoint n ≃ᵃ[ℝ] (BPPoint d × BPPoint 2))
    {x : BPPoint n} (hx : x ∈ P.extremePoints ℝ) :
    (e x).2 ∈ (sectionAt (e '' P) (e x).1).extremePoints ℝ := by
  have he := coordinate_extreme e hx
  refine ⟨he.1, ?_⟩
  rintro u hu v hv ⟨a, b, ha, hb, hab, huv⟩
  have hseg : e x ∈ openSegment ℝ ((e x).1, u) ((e x).1, v) := by
    refine ⟨a, b, ha, hb, hab, Prod.ext ?_ huv⟩
    change a • (e x).1 + b • (e x).1 = (e x).1
    rw [← add_smul, hab, one_smul]
  have h := he.2 (show ((e x).1, u) ∈ e '' P from hu)
    (show ((e x).1, v) ∈ e '' P from hv) hseg
  have h₁ : ((e x).1, u) = e x → u = (e x).2 :=
    fun h' => congrArg Prod.snd h'
  have h₂ : ((e x).1, v) = e x → v = (e x).2 :=
    fun h' => congrArg Prod.snd h'
  have h₃ : ((e x).1, u) = ((e x).1, v) → u = v :=
    fun h' => congrArg Prod.snd h'
  grind

private def BPDominates (K A : Set (BPPoint 2)) : Prop :=
  ∀ x ∈ K.extremePoints ℝ, ∃ u ∈ A.extremePoints ℝ,
    ∀ y ∈ A, y - u ∈ Sec2.tangentCone K x

private lemma bp_fiber_dominates {n d : ℕ} {P F : Set (BPPoint n)}
    (hn : 1 ≤ n) (hP : IsFullDimPolytope P)
    (hnt : HasNoTriangularTwoFace P) (hcs : IsCentrallySymmetric P)
    (hF : F.Nonempty)
    (e : BPPoint n ≃ᵃ[ℝ] (BPPoint d × BPPoint 2))
    (B : BPFamily P F d)
    (b : BPPoint d ≃ᵃ[ℝ] BPPoint d)
    (hb : ∀ x i, b (e x).1 i = B.g i x)
    {p q : BPPoint n} (hp : p ∈ P.extremePoints ℝ)
    (hq : q ∈ P.extremePoints ℝ) :
    BPDominates (sectionAt (e '' P) (e p).1)
      (sectionAt (e '' P) (e q).1) := by
  intro x hx
  obtain ⟨v, hv, hev⟩ :=
    (bp_fiber_vertices hP.1 e _ (bp_fiber_face e B b hb hp)).2 x hx
  let t : BPPoint d := fun i => B.g i q
  have ht : BPCorner t := fun i => B.binary i q hq
  obtain ⟨u, hu, hut, _, hcone⟩ :=
    bp_move hn hP hnt hcs hF B t ht Finset.univ v hv
  have heu : (e u).1 = (e q).1 := by
    apply b.injective
    ext i
    rw [hb, hb]
    exact hut i (Finset.mem_univ _)
  have hu' := bp_vertical_extreme e hu
  rw [heu] at hu'
  refine ⟨(e u).2, hu', ?_⟩
  intro y hy
  change ((e q).1, y) ∈ e '' P at hy
  obtain ⟨w, hw, hew⟩ := hy
  have hwu : (e w).1 = (e u).1 :=
    (congrArg Prod.fst hew).trans heu.symm
  have hsame (i) : B.g i w = B.g i u := by
    rw [← hb w i, ← hb u i, hwu]
  obtain ⟨r, a, hr, ha, hd⟩ := hcone w hw hsame
  have hlinear (s t : BPPoint n) :
      e.linear (s - t) = e s - e t := by
    have hs : e s = e.linear s + e 0 := affine_value e.toAffineMap s
    have ht' : e t = e.linear t + e 0 := affine_value e.toAffineMap t
    rw [map_sub, hs, ht']
    abel
  have hdiff := congrArg e.linear hd
  rw [hlinear, map_smul, hlinear, hev, hew] at hdiff
  have hsecond : y - (e u).2 = r • ((e a).2 - x) :=
    congrArg Prod.snd hdiff
  by_cases hr0 : r = 0
  · rw [hsecond, hr0, zero_smul]
    exact ⟨0, x, le_rfl, hx.1, by simp⟩
  have hfirst : (e q).1 - (e u).1 = r • ((e a).1 - (e p).1) :=
    congrArg Prod.fst hdiff
  rw [heu, sub_self] at hfirst
  have heqa : (e a).1 = (e p).1 :=
    sub_eq_zero.mp ((smul_eq_zero.mp hfirst.symm).resolve_left hr0)
  exact ⟨r, (e a).2, hr, ⟨a, ha, Prod.ext heqa rfl⟩, hsecond⟩

private def BPInwardCone (X : Set (BPPoint 2)) (x : BPPoint 2) :
    Set (BPPoint 2 →ₗ[ℝ] ℝ) :=
  {ℓ | ∀ z ∈ X, ℓ x ≤ ℓ z}

private lemma bp_strict_support {X : Set (BPPoint 2)} (hX : IsPolytope X)
    {x : BPPoint 2} (hx : x ∈ X.extremePoints ℝ) :
    ∃ ℓ : BPPoint 2 →ₗ[ℝ] ℝ, ∀ z ∈ X, z ≠ x → ℓ x < ℓ z := by
  let S := X.extremePoints ℝ \ {x}
  let U := convexHull ℝ S
  have hSfin : S.Finite := (bp_vertices hX).1.subset Set.diff_subset
  have hUc : IsCompact U := hSfin.isCompact_convexHull ℝ
  have hxU : x ∉ U := by
    intro hm
    have hUsub : U ⊆ X := by
      rw [← (bp_vertices hX).2]
      exact convexHull_mono Set.diff_subset
    have hxext : x ∈ U.extremePoints ℝ :=
      ⟨hm, fun u hu v hv hseg => hx.2 (hUsub hu) (hUsub hv) hseg⟩
    exact (bp_extreme_subset S hxext).2 rfl
  obtain ⟨f, u, hfx, hfu⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ S) hUc.isClosed hxU
  refine ⟨f.toLinearMap, ?_⟩
  let M := {z ∈ X | z = x ∨ f x < f z}
  have hXconv : Convex ℝ X := by
    obtain ⟨T, rfl⟩ := hX; exact convex_convexHull ℝ _
  have hMconv : Convex ℝ M := by
    intro p hp q hq a b ha hb hab
    refine ⟨hXconv hp.1 hq.1 ha hb hab, ?_⟩
    have hle (z : BPPoint 2) (hz : z ∈ M) : f x ≤ f z := by
      rcases hz.2 with rfl | hlt
      · exact le_rfl
      · exact hlt.le
    rcases hp.2 with rfl | hplt
    · rcases hq.2 with rfl | hqlt
      · left; rw [← add_smul, hab, one_smul]
      · by_cases hb0 : b = 0
        · left; subst b; have ha1 : a = 1 := by linarith
          rw [ha1, one_smul, zero_smul, add_zero]
        · right
          have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
          have hfp_eq : f p = (a + b) * f p := by rw [hab, one_mul]
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          nlinarith
    · by_cases ha0 : a = 0
      · subst a; have hb1 : b = 1 := by linarith
        simpa [hb1] using hq.2
      · right
        have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have hqle := hle q hq
        have hfx_eq : f x = (a + b) * f x := by rw [hab, one_mul]
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        nlinarith
  have hXsub : X ⊆ M := by
    rw [← (bp_vertices hX).2]
    apply convexHull_min _ hMconv
    intro z hz
    refine ⟨hz.1, ?_⟩
    by_cases hzx : z = x
    · exact Or.inl hzx
    · right
      exact hfx.trans (hfu z (subset_convexHull ℝ S ⟨hz, hzx⟩))
  intro z hz hne
  exact (hXsub hz).2.resolve_left hne

private lemma bp_vertex_isFace {X : Set (BPPoint 2)} (hX : IsPolytope X)
    {x : BPPoint 2} (hx : x ∈ X.extremePoints ℝ) :
    IsFace X {x} := by
  obtain ⟨ℓ, hℓ⟩ := bp_strict_support hX hx
  let g : BPHeight 2 :=
    { toFun := fun z => ℓ z - ℓ x
      linear := ℓ
      map_vadd' := fun z v => by simp only [vadd_eq_add, map_add]; ring }
  refine ⟨Set.singleton_subset_iff.mpr hx.1, ⟨x, rfl⟩, g, ?_, ?_⟩
  · intro z hz
    by_cases hzx : z = x
    · subst hzx; exact (sub_self _).ge
    · exact sub_nonneg.mpr (hℓ z hz hzx).le
  · ext z
    constructor
    · rintro rfl; exact ⟨hx.1, sub_self _⟩
    · rintro ⟨hz, hg⟩
      by_contra hne
      have hlt := hℓ z hz hne
      change ℓ z - ℓ x = 0 at hg
      linarith

private lemma bp_cone_inj {X : Set (BPPoint 2)} (hX : IsPolytope X)
    {x₁ x₂ : BPPoint 2} (hx₁ : x₁ ∈ X.extremePoints ℝ) (hx₂ : x₂ ∈ X.extremePoints ℝ)
    (hsub : BPInwardCone X x₁ ⊆ BPInwardCone X x₂) : x₁ = x₂ := by
  obtain ⟨ℓ, hℓ⟩ := bp_strict_support hX hx₁
  have hmem : ℓ ∈ BPInwardCone X x₁ := by
    intro z hz
    by_cases h : z = x₁
    · subst h; exact le_rfl
    · exact (hℓ z hz h).le
  have h2 := hsub hmem x₁ hx₁.1
  by_contra hne
  exact (not_lt_of_ge h2) (hℓ x₂ hx₂.1 (Ne.symm hne))

private lemma bp_dom_cone {X Y : Set (BPPoint 2)} {x u : BPPoint 2}
    (h : ∀ y ∈ Y, y - u ∈ Sec2.tangentCone X x) :
    BPInwardCone X x ⊆ BPInwardCone Y u := by
  intro ℓ hℓ y hy
  obtain ⟨r, k, hr, hk, heq⟩ := h y hy
  have h1 := congrArg ℓ heq
  rw [map_sub, map_smul, smul_eq_mul, map_sub] at h1
  have h2 : 0 ≤ r * (ℓ k - ℓ x) := mul_nonneg hr (sub_nonneg.mpr (hℓ k hk))
  linarith

private lemma bp_mutual_dom_bijection {X Y : Set (BPPoint 2)}
    (hX : IsPolytope X) (hY : IsPolytope Y)
    (hXY : BPDominates X Y) (hYX : BPDominates Y X) :
    ∀ x ∈ X.extremePoints ℝ, ∃ u ∈ Y.extremePoints ℝ,
      BPInwardCone X x = BPInwardCone Y u := by
  intro x hx
  obtain ⟨u, hu, hxu⟩ := hXY x hx
  obtain ⟨x', hx', hux'⟩ := hYX u hu
  have h1 := bp_dom_cone hxu
  have h2 := bp_dom_cone hux'
  have heq : x = x' := bp_cone_inj hX hx hx' (h1.trans h2)
  subst heq
  exact ⟨u, hu, Set.Subset.antisymm h1 h2⟩

private lemma bp_full_of_dim2 {X : Set (BPPoint 2)}
    (hX : IsPolytope X) (hd : affineDim X = 2) :
    IsFullDimPolytope X := by
  refine ⟨hX, ?_⟩
  have hconv : Convex ℝ X := by obtain ⟨S, rfl⟩ := hX; exact convex_convexHull ℝ _
  have hne : X.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h] at hd
    unfold affineDim at hd
    rw [vectorSpan_empty, finrank_bot] at hd
    omega
  have hvec : vectorSpan ℝ X = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    simpa [affineDim] using hd
  have haff : affineSpan ℝ X = ⊤ := by
    obtain ⟨x, hx⟩ := hne
    apply top_unique
    intro y _
    have hm : y - x ∈ (affineSpan ℝ X).direction := by
      rw [direction_affineSpan, hvec]; trivial
    have h1 := (affineSpan ℝ X).vadd_mem_of_mem_direction hm (subset_affineSpan ℝ X hx)
    change y - x + x ∈ affineSpan ℝ X at h1
    rwa [sub_add_cancel] at h1
  exact hconv.interior_nonempty_iff_affineSpan_eq_top.mpr haff

private lemma bp_even_card_of_involution {α : Type*} [DecidableEq α]
    (S : Finset α) (τ : α → α)
    (hmem : ∀ x ∈ S, τ x ∈ S)
    (hinv : ∀ x ∈ S, τ (τ x) = x)
    (hne : ∀ x ∈ S, τ x ≠ x) : Even S.card := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    by_cases h0 : S = ∅
    · rw [← hn, h0]; exact ⟨0, by simp⟩
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr h0
    let S' := (S.erase x).erase (τ x)
    have hτx : τ x ∈ S.erase x := Finset.mem_erase.mpr ⟨hne x hx, hmem x hx⟩
    have hcard : S'.card + 2 = S.card := by
      unfold S'
      rw [Finset.card_erase_of_mem hτx, Finset.card_erase_of_mem hx]
      have h2 : 2 ≤ S.card := by
        have hsub : ({x, τ x} : Finset α) ⊆ S := by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl; exact hx; exact hmem x hx
        have hc := Finset.card_le_card hsub
        rwa [Finset.card_pair (hne x hx).symm] at hc
      omega
    have hS'sub : S' ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have hmem' : ∀ y ∈ S', τ y ∈ S' := by
      intro y hy
      have hyS := hS'sub hy
      have hy1 : y ≠ τ x := (Finset.mem_erase.mp hy).1
      have hy2 : y ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem y hyS⟩⟩
      · intro h; apply hy2; rw [← hinv y hyS, h, hinv x hx]
      · intro h; apply hy1; rw [← hinv y hyS, h]
    obtain ⟨m, hm⟩ := ih S'.card (by omega) S' hmem'
      (fun y hy => hinv y (hS'sub hy)) (fun y hy => hne y (hS'sub hy)) rfl
    exact ⟨m + 1, by omega⟩

private lemma bp_no_three_collinear {X : Set (BPPoint 2)}
    (g : BPHeight 2) (hg : g.linear ≠ 0) (c : ℝ)
    (t : Finset (BPPoint 2)) (ht : ∀ x ∈ t, x ∈ X.extremePoints ℝ) :
    (t.filter fun x => g x = c).card ≤ 2 := by
  by_contra hgt
  have h3 : 3 ≤ (t.filter fun x => g x = c).card := by omega
  obtain ⟨u, hu, hu'⟩ := Finset.exists_subset_card_eq h3
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < u.card)
  obtain ⟨y, hy⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem hx]; omega : 0 < (u.erase x).card)
  have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
  have hyu : y ∈ u := (Finset.mem_erase.mp hy).2
  obtain ⟨z, hz⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx]; omega :
      0 < ((u.erase x).erase y).card)
  have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
  have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
  have hzu : z ∈ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
  have hmem (p : BPPoint 2) (hp : p ∈ u) : p ∈ X.extremePoints ℝ ∧ g p = c := by
    have hf := Finset.mem_filter.mp (hu hp)
    exact ⟨ht p hf.1, hf.2⟩
  obtain ⟨hxE, hxg⟩ := hmem x hx
  obtain ⟨hyE, hyg⟩ := hmem y hyu
  obtain ⟨hzE, hzg⟩ := hmem z hzu
  have hker_ne : LinearMap.ker g.linear ≠ ⊤ := by
    intro h; apply hg; apply LinearMap.ext; intro v
    have hv : v ∈ LinearMap.ker g.linear := by rw [h]; exact Submodule.mem_top
    exact hv
  have hker_rank : Module.finrank ℝ (LinearMap.ker g.linear) = 1 := by
    have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le_top hker_ne)
    have hlt2 : Module.finrank ℝ (LinearMap.ker g.linear) < 2 :=
      lt_of_lt_of_eq hlt (by simp)
    have hmem1 : y - x ∈ LinearMap.ker g.linear := by
      change g.linear (y - x) = 0; rw [bp_diff, hyg, hxg, sub_self]
    have hsub : Submodule.span ℝ ({y - x} : Set (BPPoint 2)) ≤ LinearMap.ker g.linear :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem1)
    have h1 : 1 ≤ Module.finrank ℝ (LinearMap.ker g.linear) := by
      have h := Submodule.finrank_mono hsub
      rwa [finrank_span_singleton (sub_ne_zero.mpr hyx)] at h
    omega
  have hspan : Submodule.span ℝ ({y - x} : Set (BPPoint 2)) = LinearMap.ker g.linear := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_le.mpr
      rintro _ rfl
      change g.linear (y - x) = 0; rw [bp_diff, hyg, hxg, sub_self]
    · rw [hker_rank, finrank_span_singleton (sub_ne_zero.mpr hyx)]
  have hzx_ker : z - x ∈ LinearMap.ker g.linear := by
    change g.linear (z - x) = 0; rw [bp_diff, hzg, hxg, sub_self]
  rw [← hspan, Submodule.mem_span_singleton] at hzx_ker
  obtain ⟨r, hr⟩ := hzx_ker
  have hr0 : r ≠ 0 := by
    intro h; rw [h, zero_smul] at hr; exact hzx (sub_eq_zero.mp hr.symm)
  have hr1 : r ≠ 1 := by
    intro h; rw [h, one_smul] at hr
    apply hzy; exact sub_left_inj.mp hr.symm
  have hnotmid (a b c_pt : BPPoint 2) (ha : a ∈ X) (hb : b ∈ X)
      (hc : c_pt ∈ X.extremePoints ℝ) (hab : a ≠ b)
      (s t_r : ℝ) (hs : 0 < s) (ht_r : 0 < t_r) (hst : s + t_r = 1)
      (heq : s • a + t_r • b = c_pt) : False := by
    have ha_eq : a = c_pt := hc.2 ha hb ⟨s, t_r, hs, ht_r, hst, heq⟩
    have h1 : t_r • (b - a) = 0 := by
      calc
        t_r • (b - a) = (s • a + t_r • b) - (s + t_r) • a := by module
        _ = a - a := by rw [heq, ← ha_eq, hst, one_smul]
        _ = 0 := sub_self a
    exact hab ((sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left ht_r.ne')).symm)
  rcases lt_or_gt_of_ne hr0 with hrneg | hrpos
  · have hden : (1 : ℝ) - r ≠ 0 := by linarith
    apply hnotmid y z x hyE.1 hzE.1 hxE hzy.symm (-r / (1 - r)) (1 / (1 - r))
      (div_pos (by linarith) (by linarith)) (div_pos one_pos (by linarith))
      (by field_simp [hden]; ring)
    have h1 : z = x + r • (y - x) := by rw [hr]; abel
    rw [h1]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp [hden]; ring
  · rcases lt_or_gt_of_ne hr1 with hrlt | hrgt
    · apply hnotmid x y z hxE.1 hyE.1 hzE hyx.symm (1 - r) r (by linarith) hrpos (by ring)
      have h1 : z = x + r • (y - x) := by rw [hr]; abel
      rw [h1]; module
    · apply hnotmid x z y hxE.1 hzE.1 hyE hzx.symm (1 - r⁻¹) r⁻¹
        (by rw [sub_pos]; exact inv_lt_one_of_one_lt₀ hrgt) (inv_pos.mpr hrpos) (by ring)
      have h1 : z = x + r • (y - x) := by rw [hr]; abel
      rw [h1]
      ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp [hrpos.ne']; ring

private lemma bp_planar_area
    {A C K : Set (BPPoint 2)}
    (hA : IsPolytope A) (hd : affineDim A = 2)
    (hnp : ¬ IsParallelotope A)
    (hK : IsPolytope K) (hne : K.Nonempty)
    (hint : ∀ x ∈ K.extremePoints ℝ, x ∈ integerLattice 2)
    (href : ∃ c : BPPoint 2, ∀ x, c - x ∈ C ↔ x ∈ A)
    (hKA : BPDominates K A) (hAK : BPDominates A K)
    (hKC : BPDominates K C) (hCK : BPDominates C K) :
    (3 : ℝ) ≤ volume.real K := by
  classical
  obtain ⟨c, hc⟩ := href
  have hKc : IsCompact K := by obtain ⟨S, rfl⟩ := hK; exact S.finite_toSet.isCompact_convexHull ℝ
  obtain ⟨x₀, hx₀⟩ := compact_extreme_witness hKc hne
  have hdK : affineDim K = 2 := by
    obtain ⟨u₀, _, hdom⟩ := hKA x₀ hx₀
    have hle : vectorSpan ℝ A ≤ vectorSpan ℝ K := by
      change Submodule.span ℝ (A -ᵥ A) ≤ vectorSpan ℝ K
      apply Submodule.span_le.mpr
      rintro _ ⟨y, hy, z, hz, rfl⟩
      have hmem (p : BPPoint 2) (hp : p ∈ A) : p - u₀ ∈ vectorSpan ℝ K := by
        obtain ⟨r, k, _, hk, heq⟩ := hdom p hp
        rw [heq]; exact (vectorSpan ℝ K).smul_mem r (bp_span_mem hk hx₀.1)
      change y - z ∈ vectorSpan ℝ K
      rw [show y - z = (y - u₀) - (z - u₀) by abel]
      exact (vectorSpan ℝ K).sub_mem (hmem y hy) (hmem z hz)
    have h2 : affineDim A ≤ affineDim K := Submodule.finrank_mono hle
    have htop : affineDim K ≤ 2 := by
      have h := Submodule.finrank_mono (le_top : vectorSpan ℝ K ≤ ⊤)
      simpa [affineDim] using h
    omega
  have hAfull : IsFullDimPolytope A := bp_full_of_dim2 hA hd
  have hKfull : IsFullDimPolytope K := bp_full_of_dim2 hK hdK
  let rAff : BPPoint 2 ≃ᵃ[ℝ] BPPoint 2 :=
    (LinearEquiv.neg ℝ).toAffineEquiv.trans (AffineEquiv.vaddConst ℝ c)
  have hrAff (x : BPPoint 2) : rAff x = c - x := by
    change -x + c = c - x; abel
  have hCeq : C = rAff '' A := by
    ext y
    constructor
    · intro hy
      refine ⟨c - y, (hc (c - y)).1 (by simpa [sub_sub_cancel] using hy), ?_⟩
      rw [hrAff, sub_sub_cancel]
    · rintro ⟨x, hx, rfl⟩
      rw [hrAff]; exact (hc x).2 hx
  have hCpoly : IsPolytope C := by
    obtain ⟨S, hS⟩ := hA
    rw [hCeq, hS]
    change IsPolytope (rAff.toAffineMap '' convexHull ℝ (S : Set (BPPoint 2)))
    rw [← bp_hull_image rAff.toAffineMap]
    exact ⟨S.image rAff, by simp⟩
  have hCext (x : BPPoint 2) : x ∈ A.extremePoints ℝ ↔ c - x ∈ C.extremePoints ℝ := by
    rw [hCeq, ← hrAff]
    constructor
    · exact coordinate_extreme rAff
    · intro h
      have h1 := coordinate_extreme rAff.symm h
      have h2 : rAff.symm '' (rAff '' A) = A := by
        ext z; simp
      rw [h2, rAff.symm_apply_apply] at h1
      exact h1
  have hCcone (u : BPPoint 2) (ℓ : BPPoint 2 →ₗ[ℝ] ℝ) :
      ℓ ∈ BPInwardCone C (c - u) ↔ -ℓ ∈ BPInwardCone A u := by
    constructor
    · intro h z hz
      have h1 := h (c - z) ((hc z).2 hz)
      change -ℓ u ≤ -ℓ z
      rw [map_sub, map_sub] at h1; linarith
    · intro h y hy
      have hz : c - y ∈ A := (hc (c - y)).1 (by simpa [sub_sub_cancel] using hy)
      have h1 := h (c - y) hz
      change -ℓ u ≤ -ℓ (c - y) at h1
      rw [map_sub] at h1
      change ℓ (c - u) ≤ ℓ y
      rw [map_sub]; linarith
  have hKA_bij := bp_mutual_dom_bijection hK hA hKA hAK
  have hAK_bij := bp_mutual_dom_bijection hA hK hAK hKA
  have hKC_bij := bp_mutual_dom_bijection hK hCpoly hKC hCK
  have hCK_bij := bp_mutual_dom_bijection hCpoly hK hCK hKC
  have hA_inv_ex (u : BPPoint 2) (hu : u ∈ A.extremePoints ℝ) :
      ∃ v ∈ A.extremePoints ℝ, ∀ ℓ, ℓ ∈ BPInwardCone A v ↔ -ℓ ∈ BPInwardCone A u := by
    obtain ⟨x, hx, h1⟩ := hCK_bij (c - u) ((hCext u).1 hu)
    obtain ⟨v, hv, h2⟩ := hKA_bij x hx
    refine ⟨v, hv, fun ℓ => ?_⟩
    rw [← h2, ← h1, hCcone]
  choose τA hτA_mem hτA_cone using fun u : {u // u ∈ A.extremePoints ℝ} => hA_inv_ex u.1 u.2
  let τ : BPPoint 2 → BPPoint 2 := fun u => if h : u ∈ A.extremePoints ℝ then τA ⟨u, h⟩ else u
  have hτ_mem (u : BPPoint 2) (hu : u ∈ A.extremePoints ℝ) : τ u ∈ A.extremePoints ℝ := by
    simp [τ, hu, hτA_mem]
  have hτ_cone (u : BPPoint 2) (hu : u ∈ A.extremePoints ℝ) (ℓ : BPPoint 2 →ₗ[ℝ] ℝ) :
      ℓ ∈ BPInwardCone A (τ u) ↔ -ℓ ∈ BPInwardCone A u := by
    simp [τ, hu, hτA_cone]
  have hτ_inv (u : BPPoint 2) (hu : u ∈ A.extremePoints ℝ) : τ (τ u) = u := by
    apply bp_cone_inj hA (hτ_mem _ (hτ_mem u hu)) hu
    intro ℓ hℓ
    have h1 := (hτ_cone (τ u) (hτ_mem u hu) ℓ).1 hℓ
    have h2 := (hτ_cone u hu (-ℓ)).1 h1
    simpa using h2
  have hτ_ne (u : BPPoint 2) (hu : u ∈ A.extremePoints ℝ) : τ u ≠ u := by
    intro h
    obtain ⟨ℓ, hℓ⟩ := bp_strict_support hA hu
    have hmem : ℓ ∈ BPInwardCone A u := fun z hz =>
      if hzu : z = u then hzu ▸ le_rfl else (hℓ z hz hzu).le
    have hneg : -ℓ ∈ BPInwardCone A u := by
      rw [← hτ_cone u hu, h]; exact hmem
    have hex : ∃ z ∈ A, z ≠ u := by
      by_contra h1; push Not at h1
      have hsub : A ⊆ {u} := fun z hz => h1 z hz
      have hle := Submodule.finrank_mono (vectorSpan_mono ℝ hsub)
      rw [vectorSpan_singleton, finrank_bot] at hle
      change affineDim A ≤ 0 at hle; omega
    obtain ⟨z, hz, hzu⟩ := hex
    have h1 := hℓ z hz hzu
    have h2 := hneg z hz
    change -ℓ u ≤ -ℓ z at h2
    linarith
  let VA := (bp_vertices hA).1.toFinset
  let VK := (bp_vertices hK).1.toFinset
  have hVAK_card : VK.card = VA.card := by
    choose f hf_mem hf_cone using fun x : {x // x ∈ K.extremePoints ℝ} => hKA_bij x.1 x.2
    refine Finset.card_bij (fun x hx => f ⟨x, (bp_vertices hK).1.mem_toFinset.mp hx⟩) ?_ ?_ ?_
    · intro x hx; exact (bp_vertices hA).1.mem_toFinset.mpr (hf_mem _)
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 := (bp_vertices hK).1.mem_toFinset.mp hx₁
      have h2 := (bp_vertices hK).1.mem_toFinset.mp hx₂
      apply bp_cone_inj hK h1 h2
      rw [hf_cone ⟨x₁, h1⟩, hf_cone ⟨x₂, h2⟩, heq]
    · intro u hu
      have hu' := (bp_vertices hA).1.mem_toFinset.mp hu
      obtain ⟨x, hx, hcone⟩ := hAK_bij u hu'
      refine ⟨x, (bp_vertices hK).1.mem_toFinset.mpr hx, ?_⟩
      apply bp_cone_inj hA (hf_mem ⟨x, hx⟩) hu'
      rw [← hf_cone ⟨x, hx⟩, hcone]
  have hVA_even : Even VA.card :=
    bp_even_card_of_involution VA τ
      (fun u hu => (bp_vertices hA).1.mem_toFinset.mpr (hτ_mem u ((bp_vertices hA).1.mem_toFinset.mp hu)))
      (fun u hu => hτ_inv u ((bp_vertices hA).1.mem_toFinset.mp hu))
      (fun u hu => hτ_ne u ((bp_vertices hA).1.mem_toFinset.mp hu))
  have hVA_ge3 : 3 ≤ VA.card := by
    by_contra hlt
    have hle2 : VA.card ≤ 2 := by omega
    have hdimle : affineDim A ≤ 1 := by
      by_cases h0 : VA = ∅
      · have hAe : A = ∅ := by
          rw [← (bp_vertices hA).2]
          have : A.extremePoints ℝ = ∅ := by
            ext z; simpa [VA, h0] using (bp_vertices hA).1.mem_toFinset (a := z)
          rw [this]; simp
        rw [hAe]; unfold affineDim; rw [vectorSpan_empty, finrank_bot]; omega
      obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr h0
      have hle1 : (VA.erase p).card ≤ 1 := by
        rw [Finset.card_erase_of_mem hp]; omega
      have hspan : vectorSpan ℝ A ≤ Submodule.span ℝ {u | ∃ q ∈ VA.erase p, u = q - p} := by
        have hsub : A ⊆ {x | x - p ∈ Submodule.span ℝ {u | ∃ q ∈ VA.erase p, u = q - p}} := by
          rw [← (bp_vertices hA).2]
          apply convexHull_min
          · intro x hx
            have hxV : x ∈ VA := (bp_vertices hA).1.mem_toFinset.mpr hx
            by_cases hxp : x = p
            · subst hxp; simp
            · exact Submodule.subset_span ⟨x, Finset.mem_erase.mpr ⟨hxp, hxV⟩, rfl⟩
          · intro x hx y hy a b _ _ hab
            show (a • x + b • y) - p ∈ Submodule.span ℝ {u | ∃ q ∈ VA.erase p, u = q - p}
            have he : (a • x + b • y) - p = a • (x - p) + b • (y - p) := by
              calc
                (a • x + b • y) - p = (a • x + b • y) - (a + b) • p := by rw [hab, one_smul]
                _ = a • (x - p) + b • (y - p) := by module
            rw [he]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _ hy)
        change Submodule.span ℝ (A -ᵥ A) ≤ _
        apply Submodule.span_le.mpr
        rintro _ ⟨x, hx, y, hy, rfl⟩
        change x - y ∈ _
        rw [show x - y = (x - p) - (y - p) by abel]
        exact Submodule.sub_mem _ (hsub hx) (hsub hy)
      have hfin := Submodule.finrank_mono hspan
      by_cases he : VA.erase p = ∅
      · have hse : ({u : BPPoint 2 | ∃ q ∈ VA.erase p, u = q - p}) = ∅ := by simp [he]
        rw [hse, Submodule.span_empty, finrank_bot] at hfin
        change affineDim A ≤ 0 at hfin; omega
      · obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr he
        have hsing : VA.erase p = {q} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hq, fun z hz => by
            by_contra hzq
            have h2 := Finset.card_le_card (show ({q, z} : Finset (BPPoint 2)) ⊆ VA.erase p from
              fun w hw => by rcases Finset.mem_insert.mp hw with rfl | hw; exact hq; exact (Finset.mem_singleton.mp hw) ▸ hz)
            rw [Finset.card_pair (Ne.symm hzq)] at h2; omega⟩
        have hset : ({u : BPPoint 2 | ∃ r ∈ VA.erase p, u = r - p}) = {q - p} := by
          ext u; simp [hsing]
        rw [hset] at hfin
        have h1 : Module.finrank ℝ (Submodule.span ℝ ({q - p} : Set (BPPoint 2))) ≤ 1 := by
          by_cases hqp0 : q - p = 0
          · rw [hqp0, Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]; omega
          · rw [finrank_span_singleton hqp0]
        have hfin' : affineDim A ≤ Module.finrank ℝ (Submodule.span ℝ ({q - p} : Set (BPPoint 2))) := hfin
        omega
    omega
  have hVA_ne4 : VA.card ≠ 4 := by
    intro h4
    obtain ⟨p, hpV⟩ := Finset.card_pos.mp (by omega : 0 < VA.card)
    have hp : p ∈ A.extremePoints ℝ := (bp_vertices hA).1.mem_toFinset.mp hpV
    have hy_ex : ∃ y ∈ A, y ≠ p := by
      by_contra h; push Not at h
      have hle := Submodule.finrank_mono (vectorSpan_mono ℝ (show A ⊆ {p} from fun z hz => h z hz))
      rw [vectorSpan_singleton, finrank_bot] at hle
      change affineDim A ≤ 0 at hle; omega
    obtain ⟨y, hyA, hyp⟩ := hy_ex
    obtain ⟨g₁, hg₁, hE₁p, _⟩ := bp_facet_through hAfull (bp_vertex_isFace hA hp) hyA hyp
    let E₁ := {x ∈ A | g₁ x = 0}
    have hE₁ : IsFacet A E₁ := hg₁.2.2.2
    have hE₁d : affineDim E₁ = 1 := by
      have h := hE₁.2.2; rw [hd] at h; omega
    have hq_ex : ∃ q ∈ A.extremePoints ℝ, q ∈ E₁ ∧ q ≠ p := by
      by_contra h; push Not at h
      have hsub : A.extremePoints ℝ ∩ E₁ ⊆ {p} := fun q hq => h q hq.1 hq.2
      have hEsub : E₁ ⊆ {p} := by
        rw [← bp_face_hull hA hE₁.1]
        exact convexHull_min hsub (convex_singleton p)
      have hle := Submodule.finrank_mono (vectorSpan_mono ℝ hEsub)
      rw [vectorSpan_singleton, finrank_bot] at hle
      change affineDim E₁ ≤ 0 at hle; omega
    obtain ⟨q, hq, hqE₁, hqp⟩ := hq_ex
    have hg₁_max (u : BPPoint 2) (hu : u ∈ A.extremePoints ℝ) (hu0 : g₁ u = 0) :
        g₁ (τ u) = 1 := by
      have hmem : g₁.linear ∈ BPInwardCone A u := by
        intro z hz
        have h := bp_diff g₁ z u; rw [hu0, sub_zero, map_sub] at h
        have h0 := (hg₁.1 z hz).1; linarith
      have hneg : -g₁.linear ∈ BPInwardCone A (τ u) :=
        (hτ_cone u hu (-g₁.linear)).2 (by simpa using hmem)
      obtain ⟨m, hmA, hm1⟩ := hg₁.2.2.1
      have hle := hneg m hmA
      change -g₁.linear (τ u) ≤ -g₁.linear m at hle
      have hdiff := bp_diff g₁ m (τ u)
      have h1 : g₁ m ≤ g₁ (τ u) := by
        rw [map_sub] at hdiff; linarith
      have h2 := (hg₁.1 (τ u) (hτ_mem u hu).1).2
      linarith
    have hp0 : g₁ p = 0 := (hE₁p rfl).2
    have hq0 : g₁ q = 0 := hqE₁.2
    have hτp1 : g₁ (τ p) = 1 := hg₁_max p hp hp0
    have hτq1 : g₁ (τ q) = 1 := hg₁_max q hq hq0
    have hτpq_ne : τ p ≠ τ q := fun h => hqp.symm (by rw [← hτ_inv p hp, ← hτ_inv q hq, h])
    let T4 : Finset (BPPoint 2) := {p, q, τ q, τ p}
    have hT4sub : T4 ⊆ VA := by
      intro z hz
      simp only [T4, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact hpV
      · exact (bp_vertices hA).1.mem_toFinset.mpr hq
      · exact (bp_vertices hA).1.mem_toFinset.mpr (hτ_mem q hq)
      · exact (bp_vertices hA).1.mem_toFinset.mpr (hτ_mem p hp)
    have hT4card : T4.card = 4 := by
      have hp_τq : p ≠ τ q := fun h => by rw [h, hτq1] at hp0; norm_num at hp0
      have hp_τp : p ≠ τ p := (hτ_ne p hp).symm
      have hq_τq : q ≠ τ q := (hτ_ne q hq).symm
      have hq_τp : q ≠ τ p := fun h => by rw [h, hτp1] at hq0; norm_num at hq0
      simp [T4, hqp.symm, hp_τq, hp_τp, hq_τq, hq_τp, hτpq_ne.symm]
    have hVA_eq : VA = T4 := (Finset.eq_of_subset_of_card_le hT4sub (by omega)).symm
    obtain ⟨g₂, hg₂, hE₂p, hg₂q_pos⟩ := bp_facet_through hAfull (bp_vertex_isFace hA hp) hq.1 hqp
    let E₂ := {x ∈ A | g₂ x = 0}
    have hE₂ : IsFacet A E₂ := hg₂.2.2.2
    have hE₂d : affineDim E₂ = 1 := by
      have h := hE₂.2.2; rw [hd] at h; omega
    have hr_ex : ∃ r ∈ A.extremePoints ℝ, r ∈ E₂ ∧ r ≠ p := by
      by_contra h; push Not at h
      have hsub : A.extremePoints ℝ ∩ E₂ ⊆ {p} := fun r hr => h r hr.1 hr.2
      have hEsub : E₂ ⊆ {p} := by
        rw [← bp_face_hull hA hE₂.1]
        exact convexHull_min hsub (convex_singleton p)
      have hle := Submodule.finrank_mono (vectorSpan_mono ℝ hEsub)
      rw [vectorSpan_singleton, finrank_bot] at hle
      change affineDim E₂ ≤ 0 at hle; omega
    obtain ⟨r, hr, hrE₂, hrp⟩ := hr_ex
    have hg₂_max (u : BPPoint 2) (hu : u ∈ A.extremePoints ℝ) (hu0 : g₂ u = 0) :
        g₂ (τ u) = 1 := by
      have hmem : g₂.linear ∈ BPInwardCone A u := by
        intro z hz
        have h := bp_diff g₂ z u; rw [hu0, sub_zero, map_sub] at h
        have h0 := (hg₂.1 z hz).1; linarith
      have hneg : -g₂.linear ∈ BPInwardCone A (τ u) :=
        (hτ_cone u hu (-g₂.linear)).2 (by simpa using hmem)
      obtain ⟨m, hmA, hm1⟩ := hg₂.2.2.1
      have hle := hneg m hmA
      change -g₂.linear (τ u) ≤ -g₂.linear m at hle
      have hdiff := bp_diff g₂ m (τ u)
      have h1 : g₂ m ≤ g₂ (τ u) := by
        rw [map_sub] at hdiff; linarith
      have h2 := (hg₂.1 (τ u) (hτ_mem u hu).1).2
      linarith
    have hp20 : g₂ p = 0 := (hE₂p rfl).2
    have hτp21 : g₂ (τ p) = 1 := hg₂_max p hp hp20
    have hr_in : r ∈ T4 := by rw [← hVA_eq]; exact (bp_vertices hA).1.mem_toFinset.mpr hr
    have hr_eq : r = τ q := by
      simp only [T4, Finset.mem_insert, Finset.mem_singleton] at hr_in
      rcases hr_in with rfl | rfl | rfl | rfl
      · exact (hrp rfl).elim
      · linarith [hrE₂.2]
      · rfl
      · linarith [hrE₂.2, hτp21]
    have hτq20 : g₂ (τ q) = 0 := hr_eq ▸ hrE₂.2
    have hq21 : g₂ q = 1 := by
      have h := hg₂_max (τ q) (hτ_mem q hq) hτq20
      rwa [hτ_inv q hq] at h
    let φLin : BPPoint 2 →ₗ[ℝ] BPPoint 2 :=
      LinearMap.pi ![g₁.linear, g₂.linear]
    let φ : BPPoint 2 →ᵃ[ℝ] BPPoint 2 :=
      { toFun := fun x => ![g₁ x, g₂ x]
        linear := φLin
        map_vadd' := fun x v => by
          ext i; fin_cases i
          · change g₁ (v + x) = g₁.linear v + g₁ x; exact g₁.map_vadd' x v
          · change g₂ (v + x) = g₂.linear v + g₂ x; exact g₂.map_vadd' x v }
    have hφ_surj : Function.Surjective φLin := by
      intro w
      refine ⟨w 0 • (τ q - p) + w 1 • (q - p), ?_⟩
      ext i; fin_cases i
      · simp [φLin, map_add, map_smul, bp_diff, hτq1, hp0, hq0]
      · simp [φLin, map_add, map_smul, bp_diff, hτq20, hp20, hq21]
    have hφ_inj : Function.Injective φLin :=
      LinearMap.injective_iff_surjective.mpr hφ_surj
    let φLinEq : BPPoint 2 ≃ₗ[ℝ] BPPoint 2 :=
      LinearEquiv.ofBijective φLin ⟨hφ_inj, hφ_surj⟩
    let φEq : BPPoint 2 ≃ᵃ[ℝ] BPPoint 2 :=
      { toEquiv :=
          { toFun := φ
            invFun := fun y => φLinEq.symm (y - φ 0)
            left_inv := fun x => by
              have hx := affine_value φ x
              change φLinEq.symm (φ x - φ 0) = x
              rw [hx, add_sub_cancel_right]
              exact φLinEq.symm_apply_apply x
            right_inv := fun y => by
              have hy := affine_value φ (φLinEq.symm (y - φ 0))
              change φ (φLinEq.symm (y - φ 0)) = y
              rw [hy]
              have h1 : φ.linear (φLinEq.symm (y - φ 0)) = y - φ 0 :=
                φLinEq.apply_symm_apply (y - φ 0)
              rw [h1, sub_add_cancel] }
        linear := φLinEq
        map_vadd' := φ.map_vadd' }
    have him : φEq '' A = unitCube 2 := by
      have hA_hull : A = convexHull ℝ (T4 : Set (BPPoint 2)) := by
        rw [← (bp_vertices hA).2, ← (bp_vertices hA).1.coe_toFinset]
        exact congrArg (convexHull ℝ) (congrArg (fun S : Finset (BPPoint 2) => (S : Set (BPPoint 2))) hVA_eq)
      rw [hA_hull]
      change φEq.toAffineMap '' convexHull ℝ (T4 : Set (BPPoint 2)) = unitCube 2
      rw [← bp_hull_image φEq.toAffineMap]
      have hT4im : φEq.toAffineMap '' (T4 : Set (BPPoint 2)) =
          {![0, 0], ![0, 1], ![1, 0], ![1, 1]} := by
        ext y
        simp only [Set.mem_image, Finset.mem_coe, T4, Finset.mem_insert, Finset.mem_singleton,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨x, hx, rfl⟩
          rcases hx with hx | hx | hx | hx
          · subst x; exact Or.inl (by change ![g₁ p, g₂ p] = _; simp [hp0, hp20])
          · subst x; exact Or.inr (Or.inl (by change ![g₁ q, g₂ q] = _; simp [hq0, hq21]))
          · subst x; exact Or.inr (Or.inr (Or.inl (by change ![g₁ (τ q), g₂ (τ q)] = _; simp [hτq1, hτq20])))
          · subst x; exact Or.inr (Or.inr (Or.inr (by change ![g₁ (τ p), g₂ (τ p)] = _; simp [hτp1, hτp21])))
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨p, Or.inl rfl, by change ![g₁ p, g₂ p] = _; simp [hp0, hp20]⟩
          · exact ⟨q, Or.inr (Or.inl rfl), by change ![g₁ q, g₂ q] = _; simp [hq0, hq21]⟩
          · exact ⟨τ q, Or.inr (Or.inr (Or.inl rfl)),
              by change ![g₁ (τ q), g₂ (τ q)] = _; simp [hτq1, hτq20]⟩
          · exact ⟨τ p, Or.inr (Or.inr (Or.inr rfl)),
              by change ![g₁ (τ p), g₂ (τ p)] = _; simp [hτp1, hτp21]⟩
      rw [hT4im]
      apply Set.Subset.antisymm
      · apply convexHull_min
        · rintro y (rfl | rfl | rfl | rfl) i <;> fin_cases i <;> simp
        · intro u hu v hv a b ha hb hab i
          change a * u i + b * v i ∈ Set.Icc (0 : ℝ) 1
          exact ⟨add_nonneg (mul_nonneg ha (hu i).1) (mul_nonneg hb (hv i).1),
            by linarith [mul_le_mul_of_nonneg_left (hu i).2 ha,
              mul_le_mul_of_nonneg_left (hv i).2 hb]⟩
      · apply bp_cube_min (convex_convexHull ℝ _)
        intro x hx
        apply subset_convexHull ℝ _
        have hx2 : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
        rw [hx2]
        rcases hx 0 with h0 | h0 <;> rcases hx 1 with h1 | h1 <;> simp [h0, h1]
    apply hnp
    refine ⟨φEq.symm, ?_⟩
    rw [← him, ← Set.image_comp]
    ext z; simp
  have hVK_ge6 : 6 ≤ VK.card := by
    rw [hVAK_card]
    obtain ⟨m, hm⟩ := hVA_even
    omega
  have hK_lat : IsLatticePolytope (integerLattice 2) K := by
    refine ⟨hKfull, ⟨⇑(Pi.basisFun ℝ (Fin 2)), (Pi.basisFun ℝ (Fin 2)).linearIndependent,
      integer_basis_span 2⟩, x₀, hx₀, fun v hv => (integerLattice 2).sub_mem (hint v hv) (hint x₀ hx₀)⟩
  have hK_nt : HasNoTriangularTwoFace K := by
    intro F hF
    have hFeq : F = K := bp_whole_face hF.1 hF.2
    rw [hFeq, ← (bp_vertices hK).1.coe_toFinset, Set.ncard_coe_finset]
    change 4 ≤ VK.card
    omega
  let FK : Finset (Set (BPPoint 2)) :=
    (VK.powerset.image (fun S : Finset (BPPoint 2) => convexHull ℝ (S : Set (BPPoint 2)))).filter
      (IsFacet K)
  have hmem_FK (E : Set (BPPoint 2)) : E ∈ FK ↔ IsFacet K E := by
    simp only [FK, Finset.mem_filter, Finset.mem_image, Finset.mem_powerset]
    constructor
    · exact fun h => h.2
    · intro hE
      refine ⟨⟨VK.filter (· ∈ E), Finset.filter_subset _ _, ?_⟩, hE⟩
      have he : (VK.filter (· ∈ E) : Set (BPPoint 2)) = K.extremePoints ℝ ∩ E := by
        ext z; simp [VK, (bp_vertices hK).1.mem_toFinset]
      rw [he, bp_face_hull hK hE.1]
  have hFK_vert_le (E : Set (BPPoint 2)) (hE : E ∈ FK) :
      (VK.filter (· ∈ E)).card ≤ 2 := by
    have hEf := (hmem_FK E).1 hE
    obtain ⟨_, _, g, _, hEeq⟩ := hEf.1
    have hgl : g.linear ≠ 0 := by
      intro hz
      obtain ⟨a, haE⟩ := hEf.1.2.1
      have hga : g a = 0 := by rw [hEeq] at haE; exact haE.2
      apply hEf.2.1
      apply Set.Subset.antisymm hEf.1.1
      intro z hzK
      rw [hEeq]
      refine ⟨hzK, ?_⟩
      have hd := bp_diff g z a
      rw [hz, LinearMap.zero_apply, hga, sub_zero] at hd
      exact hd.symm
    have hfilt : VK.filter (· ∈ E) = VK.filter (fun z => g z = 0) := by
      ext z
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hzV, hzE⟩; rw [hEeq] at hzE; exact ⟨hzV, hzE.2⟩
      · rintro ⟨hzV, hzg⟩
        rw [hEeq]
        exact ⟨hzV, ((bp_vertices hK).1.mem_toFinset.mp hzV).1, hzg⟩
    rw [hfilt]
    exact bp_no_three_collinear g hgl 0 VK (fun z hz => (bp_vertices hK).1.mem_toFinset.mp hz)
  have hVK_facet_ge (v : BPPoint 2) (hv : v ∈ VK) :
      2 ≤ (FK.filter (fun E => v ∈ E)).card := by
    have hvE := (bp_vertices hK).1.mem_toFinset.mp hv
    have hy_ex : ∃ y ∈ K, y ≠ v := by
      by_contra h; push Not at h
      have hle := Submodule.finrank_mono (vectorSpan_mono ℝ (show K ⊆ {v} from fun z hz => h z hz))
      rw [vectorSpan_singleton, finrank_bot] at hle
      change affineDim K ≤ 0 at hle; omega
    obtain ⟨y, hyK, hyv⟩ := hy_ex
    obtain ⟨g₁, hg₁, hE₁v, _⟩ := bp_facet_through hKfull (bp_vertex_isFace hK hvE) hyK hyv
    let E₁ := {x ∈ K | g₁ x = 0}
    have hE₁ : IsFacet K E₁ := hg₁.2.2.2
    have hE₁d : affineDim E₁ = 1 := by have h := hE₁.2.2; rw [hdK] at h; omega
    have hu_ex : ∃ u ∈ K.extremePoints ℝ, u ∈ E₁ ∧ u ≠ v := by
      by_contra h; push Not at h
      have hsub : K.extremePoints ℝ ∩ E₁ ⊆ {v} := fun u hu => h u hu.1 hu.2
      have hEsub : E₁ ⊆ {v} := by
        rw [← bp_face_hull hK hE₁.1]
        exact convexHull_min hsub (convex_singleton v)
      have hle := Submodule.finrank_mono (vectorSpan_mono ℝ hEsub)
      rw [vectorSpan_singleton, finrank_bot] at hle
      change affineDim E₁ ≤ 0 at hle; omega
    obtain ⟨u, hu, huE₁, huv⟩ := hu_ex
    obtain ⟨g₂, hg₂, hE₂v, hg₂u⟩ := bp_facet_through hKfull (bp_vertex_isFace hK hvE) hu.1 huv
    let E₂ := {x ∈ K | g₂ x = 0}
    have hE₂ : IsFacet K E₂ := hg₂.2.2.2
    have hneE : E₁ ≠ E₂ := by
      intro heq
      have huE₂ : u ∈ E₂ := heq ▸ huE₁
      linarith [huE₂.2]
    have hsub : ({E₁, E₂} : Finset (Set (BPPoint 2))) ⊆ FK.filter (fun E => v ∈ E) := by
      intro E hE
      simp only [Finset.mem_insert, Finset.mem_singleton] at hE
      rcases hE with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨(hmem_FK E₁).2 hE₁, hE₁v rfl⟩
      · exact Finset.mem_filter.mpr ⟨(hmem_FK E₂).2 hE₂, hE₂v rfl⟩
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_pair hneE] at hcard
  have hFK_ge6 : 6 ≤ FK.card := by
    have h1 : 2 * VK.card ≤ ∑ v ∈ VK, (FK.filter (fun E => v ∈ E)).card := by
      calc
        2 * VK.card = ∑ _v ∈ VK, (2 : ℕ) := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum hVK_facet_ge
    have h2 : (∑ v ∈ VK, (FK.filter (fun E => v ∈ E)).card) =
        ∑ E ∈ FK, (VK.filter (· ∈ E)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have h3 : (∑ E ∈ FK, (VK.filter (· ∈ E)).card) ≤ 2 * FK.card := by
      calc
        _ ≤ ∑ _E ∈ FK, (2 : ℕ) := Finset.sum_le_sum hFK_vert_le
        _ = 2 * FK.card := by simp [mul_comm]
    omega
  obtain ⟨t, htSub, htCard⟩ := Finset.exists_subset_card_eq hVK_ge6
  obtain ⟨s, hsSub, hsCard⟩ := Finset.exists_subset_card_eq hFK_ge6
  have ht_ext (v : BPPoint 2) (hv : v ∈ t) : v ∈ K.extremePoints ℝ :=
    (bp_vertices hK).1.mem_toFinset.mp (htSub hv)
  have hs_fac (E : Set (BPPoint 2)) (hE : E ∈ s) : IsFacet K E :=
    (hmem_FK E).1 (hsSub hE)
  choose g w Γ fc rc hg_nn hE_eq hg_nat hg_cone _ _ _ hQ_lat hQ_nt hw_eq using
    fun E : {E // E ∈ s} =>
      lattice_facet_datum_export (by omega : 2 ≤ 2) hK_lat hK_nt (hs_fac E.1 E.2)
  have hw_ge1 (E : {E // E ∈ s}) : (1 : ℝ) ≤ w E := by
    rw [hw_eq E]
    exact theorem_1_1_a_proof (by omega : 1 ≤ 2 - 1) (hQ_lat E) (hQ_nt E)
  choose a ha using fun (E : {E // E ∈ s}) (v : {v // v ∈ t}) =>
    hg_nat E v.1 (ht_ext v.1 v.2)
  let sA : Finset {E // E ∈ s} := s.attach
  let tA : Finset {v // v ∈ t} := t.attach
  have hcol (E : {E // E ∈ s}) : 6 ≤ ∑ v ∈ tA, a E v := by
    have hgl : (g E).linear ≠ 0 := by
      intro hz
      have hEf := hs_fac E.1 E.2
      obtain ⟨p, hpE⟩ := hEf.1.2.1
      have hgp : g E p = 0 := by rw [hE_eq E] at hpE; exact hpE.2
      apply hEf.2.1
      apply Set.Subset.antisymm hEf.1.1
      intro z hzK
      rw [hE_eq E]
      refine ⟨hzK, ?_⟩
      have hd := bp_diff (g E) z p
      rw [hz, LinearMap.zero_apply, hgp, sub_zero] at hd
      exact hd.symm
    have hlev (k : ℕ) : (tA.filter fun v => a E v = k).card ≤ 2 := by
      have hle : (tA.filter fun v => a E v = k).card ≤ (t.filter fun x => g E x = (k : ℝ)).card := by
        refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
        · intro v hv
          have hvf := (Finset.mem_filter.mp hv).2
          refine Finset.mem_filter.mpr ⟨v.2, ?_⟩
          rw [ha E v, hvf]
        · intro v₁ _ v₂ _ h; exact Subtype.ext h
      exact hle.trans (bp_no_three_collinear (g E) hgl (k : ℝ) t ht_ext)
    have hsum : (∑ _v ∈ tA, (2 : ℕ)) ≤
        ∑ v ∈ tA, (a E v + 2 * (if a E v = 0 then 1 else 0) +
          (if a E v = 1 then 1 else 0)) := by
      apply Finset.sum_le_sum; intro v _; split_ifs <;> omega
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have h0 : (∑ v ∈ tA, if a E v = 0 then (1 : ℕ) else 0) = (tA.filter fun v => a E v = 0).card := by
      rw [← Finset.sum_filter]; simp
    have h1 : (∑ v ∈ tA, if a E v = 1 then (1 : ℕ) else 0) = (tA.filter fun v => a E v = 1).card := by
      rw [← Finset.sum_filter]; simp
    rw [h0, h1] at hsum
    have htAc : tA.card = 6 := by simp [tA, htCard]
    simp only [Finset.sum_const, smul_eq_mul, htAc] at hsum
    have hl0 := hlev 0
    have hl1 := hlev 1
    omega
  have htot : 36 ≤ ∑ v ∈ tA, ∑ E ∈ sA, a E v := by
    rw [Finset.sum_comm]
    calc
      36 = ∑ _E ∈ sA, (6 : ℕ) := by simp [sA, hsCard]
      _ ≤ ∑ E ∈ sA, ∑ v ∈ tA, a E v := Finset.sum_le_sum fun E _ => hcol E
  have hv_ex : ∃ v ∈ tA, 6 ≤ ∑ E ∈ sA, a E v := by
    by_contra h; push Not at h
    have hlt : (∑ v ∈ tA, ∑ E ∈ sA, a E v) ≤ ∑ _v ∈ tA, (5 : ℕ) :=
      Finset.sum_le_sum fun v hv => Nat.lt_succ_iff.mp (h v hv)
    have htAc : tA.card = 6 := by simp [tA, htCard]
    simp only [Finset.sum_const, smul_eq_mul, htAc] at hlt
    omega
  obtain ⟨v, _, hv6⟩ := hv_ex
  let s' := sA.filter fun E => v.1 ∉ E.1
  have hv6' : 6 ≤ ∑ E ∈ s', a E v := by
    have heq : ∑ E ∈ sA, a E v = ∑ E ∈ s', a E v := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro E hE hnot
      have hvE : v.1 ∈ E.1 := by
        by_contra h; exact hnot (Finset.mem_filter.mpr ⟨hE, h⟩)
      have h0 : g E v.1 = 0 := by rw [hE_eq E] at hvE; exact hvE.2
      rw [ha E v] at h0
      exact_mod_cast h0
    omega
  let T (E : {E // E ∈ s}) : Set (BPPoint 2) := convexHull ℝ (insert v.1 E.1)
  have hT_sub (E : {E // E ∈ s}) : T E ⊆ K := by
    apply convexHull_min _ (by obtain ⟨S, rfl⟩ := hK; exact convex_convexHull ℝ _)
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hxE
    · exact (ht_ext v.1 v.2).1
    · exact (hs_fac E.1 E.2).1.1 hxE
  have hT_comp (E : {E // E ∈ s}) : IsCompact (T E) := by
    have hEpoly : IsPolytope E.1 := by
      have h1 := (bp_vertices hK).1.subset (Set.inter_subset_left : K.extremePoints ℝ ∩ E.1 ⊆ _)
      exact ⟨h1.toFinset, by rw [h1.coe_toFinset, bp_face_hull hK (hs_fac E.1 E.2).1]⟩
    obtain ⟨SE, hSE⟩ := hEpoly
    have hTeq : T E = convexHull ℝ ((insert v.1 SE : Finset (BPPoint 2)) : Set (BPPoint 2)) := by
      unfold T
      rw [hSE, Finset.coe_insert]
      apply Set.Subset.antisymm
      · apply convexHull_min _ (convex_convexHull ℝ _)
        rintro x (rfl | hx)
        · exact subset_convexHull ℝ _ (Set.mem_insert _ _)
        · exact convexHull_mono (Set.subset_insert _ _) hx
      · apply convexHull_min _ (convex_convexHull ℝ _)
        rintro x (rfl | hx)
        · exact subset_convexHull ℝ _ (Set.mem_insert _ _)
        · exact subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (subset_convexHull ℝ _ hx))
    rw [hTeq]
    exact (insert v.1 SE).finite_toSet.isCompact_convexHull ℝ
  have hT_int_vol (E : {E // E ∈ s}) : volume (interior (T E)) = volume (T E) := by
    have hcl : closure (T E) = T E := (hT_comp E).isClosed.closure_eq
    have hfr : volume (frontier (T E)) = 0 :=
      (convex_convexHull ℝ (insert v.1 E.1)).addHaar_frontier (μ := volume)
    have hun : T E = interior (T E) ∪ frontier (T E) := by
      ext x; simp only [Set.mem_union, frontier, hcl, Set.mem_sdiff]
      constructor
      · intro hx; by_cases hi : x ∈ interior (T E); exact Or.inl hi; exact Or.inr ⟨hx, hi⟩
      · rintro (hi | ⟨hx, _⟩); exact interior_subset hi; exact hx
    have hdisj : Disjoint (interior (T E)) (frontier (T E)) := by
      rw [Set.disjoint_left]; intro x hx hfrx; exact hfrx.2 hx
    conv_rhs => rw [hun]
    rw [measure_union hdisj isClosed_frontier.measurableSet, hfr, add_zero]
  have hT_param (E : {E // E ∈ s}) {z : BPPoint 2} (hz : z ∈ T E) :
      ∃ y ∈ E.1, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = (1 - t) • v.1 + t • y := by
    have hKconv : Convex ℝ K := by obtain ⟨S, rfl⟩ := hK; exact convex_convexHull ℝ _
    have hEc : Convex ℝ E.1 := by
      rw [hE_eq E]
      intro x hx y hy a b ha hb hab
      refine ⟨hKconv hx.1 hy.1 ha hb hab, ?_⟩
      rw [affine_mix_value (g E) x y hab, hx.2, hy.2]; ring
    let M := {z : BPPoint 2 | ∃ y ∈ E.1, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = (1 - t) • v.1 + t • y}
    have hMconv : Convex ℝ M := by
      rintro _ ⟨y₁, hy₁, t₁, ht₁0, ht₁1, rfl⟩ _ ⟨y₂, hy₂, t₂, ht₂0, ht₂1, rfl⟩ a b ha hb hab
      let t := a * t₁ + b * t₂
      have ht0 : 0 ≤ t := add_nonneg (mul_nonneg ha ht₁0) (mul_nonneg hb ht₂0)
      have ht1 : t ≤ 1 := by nlinarith
      by_cases htz : t = 0
      · obtain ⟨y₀, hy₀⟩ := (hs_fac E.1 E.2).1.2.1
        refine ⟨y₀, hy₀, 0, le_rfl, zero_le_one, ?_⟩
        have hat1 : a * t₁ = 0 := by
          have h1 : a * t₁ + b * t₂ = 0 := htz
          nlinarith [mul_nonneg ha ht₁0, mul_nonneg hb ht₂0]
        have hbt2 : b * t₂ = 0 := by
          have h1 : a * t₁ + b * t₂ = 0 := htz; linarith
        rw [show a • ((1 - t₁) • v.1 + t₁ • y₁) + b • ((1 - t₂) • v.1 + t₂ • y₂) =
            (a + b - (a * t₁ + b * t₂)) • v.1 + (a * t₁) • y₁ + (b * t₂) • y₂ by module,
          hab, hat1, hbt2]
        simp
      · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htz)
        let y := (a * t₁ / t) • y₁ + (b * t₂ / t) • y₂
        have hyM : y ∈ E.1 := hEc hy₁ hy₂ (div_nonneg (mul_nonneg ha ht₁0) htpos.le)
          (div_nonneg (mul_nonneg hb ht₂0) htpos.le)
          (by rw [← add_div, div_self htpos.ne'])
        refine ⟨y, hyM, t, ht0, ht1, ?_⟩
        ext i; simp only [y, t, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hden : a * t₁ + b * t₂ ≠ 0 := htpos.ne'
        field_simp [hden]
        linear_combination v.1 i * hab
    have hsub : insert v.1 E.1 ⊆ M := by
      rintro x (rfl | hx)
      · obtain ⟨y₀, hy₀⟩ := (hs_fac E.1 E.2).1.2.1
        exact ⟨y₀, hy₀, 0, le_rfl, zero_le_one, by simp⟩
      · exact ⟨x, hx, 1, zero_le_one, le_rfl, by simp⟩
    exact convexHull_min hsub hMconv hz
  have hdisj : Set.PairwiseDisjoint (s' : Set {E // E ∈ s}) (fun E => interior (T E)) := by
    intro E₁ hE₁ E₂ hE₂ hne
    change Disjoint (interior (T E₁)) (interior (T E₂))
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    have hv_not1 : v.1 ∉ E₁.1 := (Finset.mem_filter.mp hE₁).2
    have hv_not2 : v.1 ∉ E₂.1 := (Finset.mem_filter.mp hE₂).2
    have hgv1 : 0 < g E₁ v.1 := lt_of_le_of_ne (hg_nn E₁ v.1 (ht_ext v.1 v.2).1)
      (fun h => hv_not1 (by rw [hE_eq E₁]; exact ⟨(ht_ext v.1 v.2).1, h.symm⟩))
    have hgv2 : 0 < g E₂ v.1 := lt_of_le_of_ne (hg_nn E₂ v.1 (ht_ext v.1 v.2).1)
      (fun h => hv_not2 (by rw [hE_eq E₂]; exact ⟨(ht_ext v.1 v.2).1, h.symm⟩))
    have hray (E : {E // E ∈ s}) (hgv : 0 < g E v.1) {w : BPPoint 2}
        (hw : w ∈ interior (T E)) :
        g E w < g E v.1 ∧
          v.1 + (g E v.1 / (g E v.1 - g E w)) • (w - v.1) ∈ E.1 := by
      have hle_max (p : BPPoint 2) (hp : p ∈ T E) : g E p ≤ g E v.1 := by
        obtain ⟨y, hyE, t, ht0, _, rfl⟩ := hT_param E hp
        have hy0 : g E y = 0 := by rw [hE_eq E] at hyE; exact hyE.2
        rw [affine_mix_value (g E) v.1 y (sub_add_cancel 1 t), hy0, mul_zero, add_zero]
        nlinarith
      have hlt : g E w < g E v.1 := by
        apply lt_of_le_of_ne (hle_max w (interior_subset hw))
        intro heq
        obtain ⟨y₀, hy₀⟩ := (hs_fac E.1 E.2).1.2.1
        have hy0 : g E y₀ = 0 := by rw [hE_eq E] at hy₀; exact hy₀.2
        have hcont : Continuous (fun ε : ℝ => w + ε • (v.1 - y₀)) := by fun_prop
        have hev : ∀ᶠ ε : ℝ in nhds 0, w + ε • (v.1 - y₀) ∈ interior (T E) :=
          hcont.continuousAt.eventually (isOpen_interior.eventually_mem (by simpa using hw))
        have hpos_ev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < ε := self_mem_nhdsWithin
        obtain ⟨ε, hεpos, hεmem⟩ :=
          (hpos_ev.and (hev.filter_mono nhdsWithin_le_nhds)).exists
        have hge := hle_max _ (interior_subset hεmem)
        have hval : g E (w + ε • (v.1 - y₀)) = g E w + ε * g E v.1 := by
          have hd := bp_diff (g E) (w + ε • (v.1 - y₀)) w
          rw [add_sub_cancel_left, map_smul, smul_eq_mul, bp_diff, hy0, sub_zero] at hd
          linarith
        linarith [mul_pos hεpos hgv]
      obtain ⟨y, hyE, t, ht0, _, hw_eq⟩ := hT_param E (interior_subset hw)
      have hy0 : g E y = 0 := by rw [hE_eq E] at hyE; exact hyE.2
      have hgw : g E w = (1 - t) * g E v.1 := by
        rw [hw_eq, affine_mix_value (g E) v.1 y (sub_add_cancel 1 t), hy0, mul_zero, add_zero]
      have htpos : 0 < t := by nlinarith
      have ht_val : g E v.1 / (g E v.1 - g E w) = t⁻¹ := by
        rw [hgw]
        have h1 : g E v.1 - (1 - t) * g E v.1 = t * g E v.1 := by ring
        rw [h1]
        field_simp [hgv.ne', htpos.ne']
      refine ⟨hlt, ?_⟩
      rw [ht_val]
      have hy_eq : v.1 + t⁻¹ • (w - v.1) = y := by
        rw [hw_eq]
        have h1 : (1 - t) • v.1 + t • y - v.1 = t • (y - v.1) := by module
        rw [h1, inv_smul_smul₀ htpos.ne', add_sub_cancel]
      rwa [hy_eq]
    have hhit (w : BPPoint 2) (hw : w ∈ interior (T E₁) ∩ interior (T E₂)) :
        ∃ r : ℝ, 0 < r ∧ v.1 + r • (w - v.1) ∈ E₁.1 ∩ E₂.1 := by
      obtain ⟨hlt1, hy1⟩ := hray E₁ hgv1 hw.1
      obtain ⟨hlt2, hy2⟩ := hray E₂ hgv2 hw.2
      let r₁ := g E₁ v.1 / (g E₁ v.1 - g E₁ w)
      let r₂ := g E₂ v.1 / (g E₂ v.1 - g E₂ w)
      have hr₁pos : 0 < r₁ := div_pos hgv1 (sub_pos.mpr hlt1)
      have hr₂pos : 0 < r₂ := div_pos hgv2 (sub_pos.mpr hlt2)
      have h12 : r₁ ≤ r₂ := by
        have hnn := hg_nn E₂ _ ((hs_fac E₁.1 E₁.2).1.1 hy1)
        have hval : g E₂ (v.1 + r₁ • (w - v.1)) = g E₂ v.1 - r₁ * (g E₂ v.1 - g E₂ w) := by
          have hd := bp_diff (g E₂) (v.1 + r₁ • (w - v.1)) v.1
          rw [add_sub_cancel_left, map_smul, smul_eq_mul, bp_diff] at hd; linarith
        rw [hval] at hnn
        exact (le_div_iff₀ (sub_pos.mpr hlt2)).mpr (by linarith)
      have h21 : r₂ ≤ r₁ := by
        have hnn := hg_nn E₁ _ ((hs_fac E₂.1 E₂.2).1.1 hy2)
        have hval : g E₁ (v.1 + r₂ • (w - v.1)) = g E₁ v.1 - r₂ * (g E₁ v.1 - g E₁ w) := by
          have hd := bp_diff (g E₁) (v.1 + r₂ • (w - v.1)) v.1
          rw [add_sub_cancel_left, map_smul, smul_eq_mul, bp_diff] at hd; linarith
        rw [hval] at hnn
        exact (le_div_iff₀ (sub_pos.mpr hlt1)).mpr (by linarith)
      have heq : r₁ = r₂ := le_antisymm h12 h21
      exact ⟨r₁, hr₁pos, hy1, heq ▸ hy2⟩
    obtain ⟨r₀, _, hy₀⟩ := hhit z ⟨hz₁, hz₂⟩
    let p₀ := v.1 + r₀ • (z - v.1)
    have huniq : ∀ p ∈ E₁.1 ∩ E₂.1, p = p₀ := by
      intro p hp
      by_contra hpne
      have hker1 : p - p₀ ∈ LinearMap.ker (g E₁).linear := by
        change (g E₁).linear (p - p₀) = 0
        have hp1 : g E₁ p = 0 := by rw [hE_eq E₁] at hp; exact hp.1.2
        have hp01 : g E₁ p₀ = 0 := by rw [hE_eq E₁] at hy₀; exact hy₀.1.2
        rw [bp_diff, hp1, hp01, sub_self]
      have hker2 : p - p₀ ∈ LinearMap.ker (g E₂).linear := by
        change (g E₂).linear (p - p₀) = 0
        have hp2 : g E₂ p = 0 := by rw [hE_eq E₂] at hp; exact hp.2.2
        have hp02 : g E₂ p₀ = 0 := by rw [hE_eq E₂] at hy₀; exact hy₀.2.2
        rw [bp_diff, hp2, hp02, sub_self]
      have hgl1 : (g E₁).linear ≠ 0 := by
        intro hz
        have h1 := bp_diff (g E₁) v.1 p₀
        have hp01 : g E₁ p₀ = 0 := by rw [hE_eq E₁] at hy₀; exact hy₀.1.2
        rw [hz, LinearMap.zero_apply, hp01, sub_zero] at h1; linarith
      have hgl2 : (g E₂).linear ≠ 0 := by
        intro hz
        have h2 := bp_diff (g E₂) v.1 p₀
        have hp02 : g E₂ p₀ = 0 := by rw [hE_eq E₂] at hy₀; exact hy₀.2.2
        rw [hz, LinearMap.zero_apply, hp02, sub_zero] at h2; linarith
      have hker_eq : LinearMap.ker (g E₁).linear = LinearMap.ker (g E₂).linear := by
        have hspan_k (E : {E // E ∈ s}) (hgl : (g E).linear ≠ 0)
            (hm : p - p₀ ∈ LinearMap.ker (g E).linear) :
            Submodule.span ℝ ({p - p₀} : Set (BPPoint 2)) = LinearMap.ker (g E).linear := by
          apply Submodule.eq_of_le_of_finrank_le
          · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hm)
          · have hlt := Submodule.finrank_lt_finrank_of_lt
              (lt_of_le_of_ne (le_top : LinearMap.ker (g E).linear ≤ ⊤)
                (fun h => hgl (LinearMap.ext fun w => by
                  have hw : w ∈ LinearMap.ker (g E).linear := by rw [h]; exact Submodule.mem_top
                  exact hw)))
            rw [finrank_span_singleton (sub_ne_zero.mpr hpne)]
            have hlt2 : Module.finrank ℝ (LinearMap.ker (g E).linear) < 2 :=
              lt_of_lt_of_eq hlt (by simp)
            exact Nat.lt_succ_iff.mp hlt2
        rw [← hspan_k E₁ hgl1 hker1, hspan_k E₂ hgl2 hker2]
      have hprop : ∀ x : BPPoint 2, g E₂ x = (g E₂ v.1 / g E₁ v.1) * g E₁ x := by
        intro x
        let u := (x - p₀) - (g E₁ x / g E₁ v.1) • (v.1 - p₀)
        have hp01 : g E₁ p₀ = 0 := by rw [hE_eq E₁] at hy₀; exact hy₀.1.2
        have hp02 : g E₂ p₀ = 0 := by rw [hE_eq E₂] at hy₀; exact hy₀.2.2
        have hu1 : u ∈ LinearMap.ker (g E₁).linear := by
          change (g E₁).linear u = 0
          unfold u
          rw [map_sub, map_smul, smul_eq_mul, bp_diff, bp_diff, hp01, sub_zero, sub_zero,
            div_mul_cancel₀ _ hgv1.ne', sub_self]
        rw [hker_eq] at hu1
        change (g E₂).linear u = 0 at hu1
        unfold u at hu1
        rw [map_sub, map_smul, smul_eq_mul, bp_diff, bp_diff, hp02, sub_zero, sub_zero] at hu1
        have h1 : g E₂ x = (g E₁ x / g E₁ v.1) * g E₂ v.1 := by linarith
        rw [h1]; ring
      apply hne
      apply Subtype.ext
      rw [hE_eq E₁, hE_eq E₂]
      ext x
      simp only [Set.mem_setOf_eq, hprop x]
      have hratio : g E₂ v.1 / g E₁ v.1 ≠ 0 := (div_pos hgv2 hgv1).ne'
      simp [hratio]
    let U := interior (T E₁) ∩ interior (T E₂)
    have hUopen : IsOpen U := isOpen_interior.inter isOpen_interior
    have hUsub : vectorSpan ℝ U ≤ Submodule.span ℝ ({p₀ - v.1} : Set (BPPoint 2)) := by
      have hmem (w : BPPoint 2) (hw : w ∈ U) : w - v.1 ∈ Submodule.span ℝ ({p₀ - v.1} : Set (BPPoint 2)) := by
        obtain ⟨r, hr, hry⟩ := hhit w hw
        have heq := huniq _ hry
        have h1 : w - v.1 = r⁻¹ • (p₀ - v.1) := by
          rw [← heq, add_sub_cancel_left, inv_smul_smul₀ hr.ne']
        rw [h1]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      change Submodule.span ℝ (U -ᵥ U) ≤ _
      apply Submodule.span_le.mpr
      rintro _ ⟨w₁, hw₁, w₂, hw₂, rfl⟩
      change w₁ - w₂ ∈ _
      rw [show w₁ - w₂ = (w₁ - v.1) - (w₂ - v.1) by abel]
      exact Submodule.sub_mem _ (hmem w₁ hw₁) (hmem w₂ hw₂)
    have hUfull : vectorSpan ℝ U = ⊤ :=
      bp_full_span ⟨z, by rw [hUopen.interior_eq]; exact ⟨hz₁, hz₂⟩⟩
    have hfin := Submodule.finrank_mono hUsub
    rw [hUfull] at hfin
    have h1 : Module.finrank ℝ (Submodule.span ℝ ({p₀ - v.1} : Set (BPPoint 2))) ≤ 1 := by
      by_cases h0 : p₀ - v.1 = 0
      · rw [h0, Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]; omega
      · rw [finrank_span_singleton h0]
    have hfin' : 2 ≤ Module.finrank ℝ (Submodule.span ℝ ({p₀ - v.1} : Set (BPPoint 2))) :=
      le_trans (by simp : 2 ≤ Module.finrank ℝ (⊤ : Submodule ℝ (BPPoint 2))) hfin
    omega
  have hvol_sum : (∑ E ∈ s', volume.real (T E)) ≤ volume.real K := by
    have h1 : (∑ E ∈ s', volume (interior (T E))) = volume (⋃ E ∈ s', interior (T E)) :=
      (measure_biUnion_finset hdisj (fun E _ => isOpen_interior.measurableSet)).symm
    have h2 : volume (⋃ E ∈ s', interior (T E)) ≤ volume K :=
      measure_mono (Set.iUnion₂_subset fun E _ => interior_subset.trans (hT_sub E))
    have hfin_E (E : {E // E ∈ s}) : volume (T E) ≠ ⊤ := (hT_comp E).measure_lt_top.ne
    have h3 : (∑ E ∈ s', volume.real (T E)) = (∑ E ∈ s', volume (interior (T E))).toReal := by
      rw [ENNReal.toReal_sum (fun E _ => by rw [hT_int_vol E]; exact hfin_E E)]
      apply Finset.sum_congr rfl
      intro E _; unfold Measure.real; rw [hT_int_vol E]
    rw [h3, h1]
    exact ENNReal.toReal_mono hKc.measure_lt_top.ne h2
  have hsum_real : (6 : ℝ) ≤ 2 * ∑ E ∈ s', volume.real (T E) := by
    have h6r : (6 : ℝ) ≤ ∑ E ∈ s', (a E v : ℝ) := by exact_mod_cast hv6'
    calc
      (6 : ℝ) ≤ ∑ E ∈ s', (a E v : ℝ) := h6r
      _ ≤ ∑ E ∈ s', g E v.1 * w E := by
        apply Finset.sum_le_sum
        intro E _
        rw [ha E v]
        exact le_mul_of_one_le_right (Nat.cast_nonneg _) (hw_ge1 E)
      _ = ∑ E ∈ s', (2 : ℝ) * volume.real (T E) := by
        apply Finset.sum_congr rfl
        intro E _
        have hc := hg_cone E v.1 (ht_ext v.1 v.2).1
        rw [integer_normalized_volume] at hc
        simpa [T] using hc
      _ = 2 * ∑ E ∈ s', volume.real (T E) := by rw [← Finset.mul_sum]
  linarith

private lemma bp_fiber_floor {n d : ℕ} {P F : Set (BPPoint n)}
    (hn : 1 ≤ n) (hP : IsFullDimPolytope P)
    (hnt : HasNoTriangularTwoFace P) (hcs : IsCentrallySymmetric P)
    (hF : IsTwoFace P F) (hnp : ¬ IsParallelogram F)
    (e : BPPoint n ≃ᵃ[ℝ] (BPPoint d × BPPoint 2))
    (B : BPFamily P F d)
    (b : BPPoint d ≃ᵃ[ℝ] BPPoint d)
    (hb : ∀ x i, b (e x).1 i = B.g i x)
    (hint : ∀ x ∈ P.extremePoints ℝ, (e x).2 ∈ integerLattice 2)
    {a : BPPoint n} (ha : a ∈ P.extremePoints ℝ)
    (hfiber : ∀ p, p ∈ F ↔ p ∈ P ∧ (e p).1 = (e a).1)
    {p : BPPoint n} (hp : p ∈ P.extremePoints ℝ) :
    (3 : ℝ) ≤ volume.real (sectionAt (e '' P) (e p).1) := by
  let A := sectionAt (e '' P) (e a).1
  let K := sectionAt (e '' P) (e p).1
  let j := bp_section_map e (e a).1
  have hji : Function.Injective j := bp_section_injective _ _
  have him : j '' A = F := by
    unfold j A
    rw [bp_section_image]
    exact Set.ext fun x => (hfiber x).symm
  have hd : affineDim A = 2 := by
    rw [← embedding_affine_dim j hji, him]
    exact hF.2
  have hnpa : ¬ IsParallelotope A := by
    rintro ⟨f, hf⟩
    apply hnp
    refine ⟨hF.2, box_embedding_face (j.comp f.toAffineMap)
      (hji.comp f.injective) ?_⟩
    change (j ∘ f) '' unitCube 2 = F
    rw [Set.image_comp, hf, him]
  have hA : IsPolytope A :=
    (bp_fiber_vertices hP.1 e _ (bp_fiber_face e B b hb ha)).1
  obtain ⟨hK, hKv⟩ :=
    bp_fiber_vertices hP.1 e _ (bp_fiber_face e B b hb hp)
  have hKi : ∀ y ∈ K.extremePoints ℝ, y ∈ integerLattice 2 := by
    intro y hy
    obtain ⟨x, hx, he⟩ := hKv y hy
    have h := hint x hx
    rw [he] at h
    exact h
  obtain ⟨o, ho⟩ := hcs
  let q := (2 : ℝ) • o - a
  have hq : q ∈ P.extremePoints ℝ := reflection_extreme_aux ho ha
  let C := sectionAt (e '' P) (e q).1
  have href : ∃ c : BPPoint 2, ∀ x, c - x ∈ C ↔ x ∈ A := by
    refine ⟨(2 : ℝ) • (e o).2, ?_⟩
    intro x
    have he : e q = (2 : ℝ) • e o - e a := coordinate_reflect e.toAffineMap o a
    unfold C A
    rw [he]
    exact coordinate_reflection_mem e ho ((e a).1, x)
  have hdom (u v : BPPoint n) (hu : u ∈ P.extremePoints ℝ)
      (hv : v ∈ P.extremePoints ℝ) :
      BPDominates (sectionAt (e '' P) (e u).1)
        (sectionAt (e '' P) (e v).1) :=
    bp_fiber_dominates hn hP hnt ⟨o, ho⟩ hF.1.2.1 e B b hb hu hv
  exact bp_planar_area hA hd hnpa hK
    ⟨(e p).2, (bp_vertical_extreme e hp).1⟩ hKi href
    (hdom p a hp ha) (hdom a p ha hp) (hdom p q hp hq) (hdom q p hq hp)

private lemma binary_lattice_projection
    {n : ℕ} (hn : 1 ≤ n)
    {Λ : AddSubgroup (Fin n → ℝ)} {P F : Set (Fin n → ℝ)}
    (hP : IsLatticePolytope Λ P) (hnt : HasNoTriangularTwoFace P)
    (hcs : IsCentrallySymmetric P) (hF : IsTwoFace P F)
    (hnp : ¬ IsParallelogram F)
    (hbinary : ∀ g : (Fin n → ℝ) →ᵃ[ℝ] ℝ, IsNormalizedFacetSlack P g →
      F ⊆ {x ∈ P | g x = 0} →
      ∀ x ∈ P.extremePoints ℝ, g x = 0 ∨ g x = 1) :
    ∃ (d : ℕ) (e : (Fin n → ℝ) ≃ᵃ[ℝ] ((Fin d → ℝ) × (Fin 2 → ℝ)))
      (V : Set (Fin d → ℝ)) (a : Fin n → ℝ),
      a ∈ P.extremePoints ℝ ∧
      (∀ p, p ∈ F ↔ p ∈ P ∧ (e p).1 = (e a).1) ∧
      (∀ p ∈ P.extremePoints ℝ, (e p).1 ∈ V) ∧
      volume.real (e '' P) ≤ normalizedLatticeVolume Λ P ∧
      IsLatticePolytope (integerLattice d) (convexHull ℝ V) ∧
      HasNoTriangularTwoFace (convexHull ℝ V) ∧
      ∀ z ∈ V, (3 : ℝ) ≤ volume.real (sectionAt (e '' P) z) := by
  obtain ⟨a, ha, haF⟩ := bp_face_vertex hP.1.1 hF.1
  obtain ⟨d, e, hd, hk, hvol, hint⟩ := bp_frame hP hF
  have hfiber := bp_frame_face hF.1 e hk haF
  obtain ⟨B⟩ := bp_family_exists hn hP.1 hnt hcs hF hbinary d hd.le
  have hall := bp_all_corners hn hP.1 hnt hcs hF.1.2.1 B ha
  obtain ⟨b, hb⟩ := bp_factor_equiv e hk B hall
  obtain ⟨hD, hntD⟩ := bp_base hP.1 e B b hb hall (fun x hx => (hint x hx).1)
  refine ⟨d, e, bp_proj e '' P.extremePoints ℝ, a, ha, hfiber,
    fun p hp => ⟨p, hp, rfl⟩, hvol, hD, hntD, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact bp_fiber_floor hn hP.1 hnt hcs hF hnp e B b hb
    (fun x hx => (hint x hx).2) ha hfiber hp

private lemma binary_coordinates
    {n : ℕ} (hn : 1 ≤ n)
    {Λ : AddSubgroup (Fin n → ℝ)} {P F : Set (Fin n → ℝ)}
    (hP : IsLatticePolytope Λ P) (hnt : HasNoTriangularTwoFace P)
    (hcs : IsCentrallySymmetric P) (hF : IsTwoFace P F)
    (hnp : ¬ IsParallelogram F)
    (hbinary : ∀ g : (Fin n → ℝ) →ᵃ[ℝ] ℝ, IsNormalizedFacetSlack P g →
      F ⊆ {x ∈ P | g x = 0} →
      ∀ x ∈ P.extremePoints ℝ, g x = 0 ∨ g x = 1) :
    ∃ (d : ℕ) (V : Set (Fin d → ℝ))
      (T : Set ((Fin d → ℝ) × (Fin 2 → ℝ)))
      (x y : Fin d → ℝ) (c : Fin 2 → ℝ),
      x ∈ V ∧ y ∈ V ∧
      IsCompact T ∧ Convex ℝ T ∧
      volume.real T ≤ normalizedLatticeVolume Λ P ∧
      IsCompact (convexHull ℝ V) ∧ (interior (convexHull ℝ V)).Nonempty ∧
      (1 : ℝ) ≤ volume.real (convexHull ℝ V) ∧
      (∀ z ∈ V, (3 : ℝ) ≤ volume.real (sectionAt T z)) ∧
      (∀ p, c - p ∈ sectionAt T y ↔ p ∈ sectionAt T x) ∧
      (IsCentrallySymmetric (sectionAt T x) → IsCentrallySymmetric F) := by
  obtain ⟨d, e, V, a, ha, hfiber, hverts, hvol, hD, hntD, hfloor⟩ :=
    binary_lattice_projection hn hP hnt hcs hF hnp hbinary
  obtain ⟨hTk, hTc, _⟩ := coordinate_geometry e hP.1.1 hP.1.2
  have hDk : IsCompact (convexHull ℝ V) := by
    obtain ⟨S, he⟩ := hD.1.1
    rw [he]
    first
    | exact S.finite_toSet.isCompact_convexHull ℝ
    | exact S.finite_toSet.isCompact_convexHull
  obtain ⟨o, ho⟩ := hcs
  let x := (e a).1
  let y := (2 : ℝ) • (e o).1 - x
  let c := (2 : ℝ) • (e o).2
  have hy : y ∈ V := by
    have he : e ((2 : ℝ) • o - a) = (2 : ℝ) • e o - e a :=
      coordinate_reflect e.toAffineMap o a
    have hv := hverts _ (reflection_extreme_aux ho ha)
    rw [he] at hv
    exact hv
  refine ⟨d, V, e '' P, x, y, c, hverts a ha, hy, hTk, hTc, hvol,
    hDk, hD.1.2, projected_volume_one hD hntD, hfloor, ?_,
    (coordinate_fiber_symmetric e x hfiber).2⟩
  intro p
  exact coordinate_reflection_mem e ho (x, p)

private lemma binary_section_data
    {n : ℕ} (hn : 1 ≤ n)
    {Λ : AddSubgroup (Fin n → ℝ)} {P F : Set (Fin n → ℝ)}
    (hP : IsLatticePolytope Λ P) (hnt : HasNoTriangularTwoFace P)
    (hcs : IsCentrallySymmetric P) (hF : IsTwoFace P F)
    (hnp : ¬ IsParallelogram F)
    (hV : normalizedLatticeVolume Λ P ≤ 3)
    (hbinary : ∀ g : (Fin n → ℝ) →ᵃ[ℝ] ℝ, IsNormalizedFacetSlack P g →
      F ⊆ {x ∈ P | g x = 0} →
      ∀ x ∈ P.extremePoints ℝ, g x = 0 ∨ g x = 1) :
    ∃ (d : ℕ) (V : Set (Fin d → ℝ))
      (K : (Fin d → ℝ) → Set (Fin 2 → ℝ))
      (x y : Fin d → ℝ) (c : Fin 2 → ℝ),
      x ∈ V ∧ y ∈ V ∧
      (∀ z ∈ convexHull ℝ V, Convex ℝ (K z) ∧ IsCompact (K z)) ∧
      (∀ u ∈ convexHull ℝ V, ∀ v ∈ convexHull ℝ V,
        ∀ s : ℝ, 0 < s → s < 1 →
          (1 - s) • K u + s • K v ⊆ K ((1 - s) • u + s • v)) ∧
      (∀ z ∈ V, (3 : ℝ) ≤ volume.real (K z)) ∧
      (∀ p, c - p ∈ K y ↔ p ∈ K x) ∧
      (IsCentrallySymmetric (K x) → IsCentrallySymmetric F) ∧
      ((∀ z ∈ convexHull ℝ V, (3 : ℝ) ≤ volume.real (K z)) →
        ∀ z ∈ convexHull ℝ V, volume.real (K z) ≤ 3) := by
  obtain ⟨d, V, T, x, y, c, hx, hy, hTk, hTc, hvol, hDk, hDi,
    hDvol, hfloor, href, hsym⟩ :=
    binary_coordinates hn hP hnt hcs hF hnp hbinary
  refine ⟨d, V, sectionAt T, x, y, c, hx, hy, ?_, ?_,
    hfloor, href, hsym, ?_⟩
  · intro z _
    exact ⟨sectionAt_convex hTc z, sectionAt_compact hTk z⟩
  · intro u _ v _ s hs hs1
    exact sectionAt_mix hTc u v s hs hs1
  · exact planar_section_upper hTk hTc hDk (convex_convexHull ℝ V)
      hDi hDvol (hvol.trans hV)

private lemma binary_two_face_symmetric (hBM : SliceBM)
    {n : ℕ} (hn : 1 ≤ n)
    {Λ : AddSubgroup (Fin n → ℝ)} {P F : Set (Fin n → ℝ)}
    (hP : IsLatticePolytope Λ P) (hnt : HasNoTriangularTwoFace P)
    (hcs : IsCentrallySymmetric P) (hF : IsTwoFace P F)
    (hV : normalizedLatticeVolume Λ P ≤ 3)
    (hbinary : ∀ g : (Fin n → ℝ) →ᵃ[ℝ] ℝ, IsNormalizedFacetSlack P g →
      F ⊆ {x ∈ P | g x = 0} →
      ∀ x ∈ P.extremePoints ℝ, g x = 0 ∨ g x = 1) :
    IsCentrallySymmetric F := by
  by_cases hp : IsParallelogram F
  · exact parallelogram_symmetric hF hp
  obtain ⟨d, V, K, x, y, c, hx, hy, hK, hmix, hfloor,
    href, hsym, hupper⟩ :=
    binary_section_data hn hP hnt hcs hF hp hV hbinary
  have hall := section_hull_floor hBM (by norm_num : 1 ≤ 2)
    V K hK hmix (by norm_num : (0 : ℝ) < 3) hfloor
  have hx' : x ∈ convexHull ℝ V := subset_convexHull ℝ _ hx
  have hy' : y ∈ convexHull ℝ V := subset_convexHull ℝ _ hy
  let s : ℝ := 1 / 2
  have hs : 0 < s := by norm_num [s]
  have hs1 : s < 1 := by norm_num [s]
  have hz : (1 - s) • x + s • y ∈ convexHull ℝ V :=
    (convex_convexHull ℝ V) hx' hy' (sub_nonneg.mpr hs1.le)
      hs.le (sub_add_cancel 1 s)
  obtain ⟨hxc, hxk⟩ := hK x hx'
  obtain ⟨hyc, hyk⟩ := hK y hy'
  obtain ⟨hlow, heq⟩ := hBM 2 (by norm_num) (K x) (K y)
    hxc hxk hyc hyk 3 s (by norm_num) (hfloor x hx) (hfloor y hy) hs hs1
  have hle := compact_volume_mono_aux
    (hmix x hx' y hy' s hs hs1) (hK _ hz).2
  have he : volume.real ((1 - s) • K x + s • K y) = 3 :=
    le_antisymm (hle.trans (hupper hall _ hz)) hlow
  exact hsym (heq he c href)

private lemma model_volume_bound {n : ℕ}
    {Λ : AddSubgroup (Fin n → ℝ)} {P F : Set (Fin n → ℝ)}
    {g : (Fin n → ℝ) →ᵃ[ℝ] ℝ}
    (D : FacetModel Λ P F g) (hnp : ¬ IsParallelogram F) :
    (3 : ℝ) / 2 ≤ normalizedLatticeVolume D.Γ D.Q :=
  (theorem_1_1_b_proof D.hm D.lattice D.noTri).1 (D.nonpar hnp)

private lemma model_forced_equality {n : ℕ}
    {Λ : AddSubgroup (Fin n → ℝ)} {P F : Set (Fin n → ℝ)}
    {g : (Fin n → ℝ) →ᵃ[ℝ] ℝ}
    (D : FacetModel Λ P F g) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hw : a ≤ (D.w : ℝ))
    (hQ : b ≤ normalizedLatticeVolume D.Γ D.Q)
    (hP : normalizedLatticeVolume Λ P ≤ a * b) :
    normalizedLatticeVolume D.Γ D.Q = b ∧
      IsCentrallySymmetric D.Q ∧
      ∀ x ∈ P.extremePoints ℝ, g x = 0 ∨ g x = 1 := by
  have hQpos := hb.trans_le hQ
  have h₁ := mul_le_mul_of_nonneg_right hw hQpos.le
  have h₂ := mul_le_mul_of_nonneg_left hQ ha.le
  have h₃ := D.bound
  have he :
      (D.w : ℝ) * normalizedLatticeVolume D.Γ D.Q =
        normalizedLatticeVolume Λ P := by
    linarith
  have hQeq : normalizedLatticeVolume D.Γ D.Q = b := by
    apply le_antisymm _ hQ
    apply le_of_mul_le_mul_left _ ha
    linarith
  exact ⟨hQeq, D.rigid he⟩

private lemma low_volume_faces_symmetric (hBM : SliceBM)
    {n : ℕ} (hn : 1 ≤ n)
    {Λ : AddSubgroup (Fin n → ℝ)} {P : Set (Fin n → ℝ)}
    (hP : IsLatticePolytope Λ P) (hnt : HasNoTriangularTwoFace P)
    (hcs : IsCentrallySymmetric P) (hV : normalizedLatticeVolume Λ P ≤ 3) :
    ∀ F : Set (Fin n → ℝ), IsTwoFace P F → IsCentrallySymmetric F := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro F hF
    by_cases hp : IsParallelogram F
    · exact parallelogram_symmetric hF hp
    apply binary_two_face_symmetric hBM hn hP hnt hcs hF hV
    intro g hg hsub
    obtain ⟨D⟩ := facet_model_exists hBM hn hP hnt hcs hF g hg hsub
    have hw : D.w ≤ 1 := by
      by_contra! hwide
      have hw' : (2 : ℝ) ≤ D.w := by
        exact_mod_cast (show 2 ≤ D.w by omega)
      obtain ⟨hvol, hsym, _⟩ := model_forced_equality D
        (a := 2) (b := (3 : ℝ) / 2) (by norm_num) (by norm_num)
        hw' (model_volume_bound D hp) (by linarith)
      have hfaces := ih D.m D.hlt D.hm D.lattice D.noTri hsym (by linarith)
      have hlow := (Sec2.lemma_2_1_c D.hm D.lattice hfaces (D.nonpar hp)).1
      linarith
    have hw1 : D.w = 1 := le_antisymm hw D.positive
    intro x hx
    obtain ⟨j, hj, he⟩ := D.levels x hx
    rw [hw1] at hj he
    interval_cases j <;> simp [he]

/-- **Theorem 1.1(d):** Centrally symmetric nonparallelotope bound `V(P) ≥ 3` and uniqueness of
`H × [0, 1]^{n-2}` at equality. Uses `SchneiderBrunnMinkowskiEq`. -/
theorem theorem_1_1_d_proof (hBM : SchneiderBrunnMinkowskiEq)
    {n : ℕ} (hn : 1 ≤ n)
    {Λ : AddSubgroup (Fin n → ℝ)} {P : Set (Fin n → ℝ)}
    (hP : IsLatticePolytope Λ P) (hnt : HasNoTriangularTwoFace P)
    (hcs : IsCentrallySymmetric P) (hnp : ¬ IsParallelotope P) :
    (3 : ℝ) ≤ normalizedLatticeVolume Λ P ∧
    ∃ hn2 : 2 ≤ n,
      normalizedLatticeVolume Λ P = 3 ↔
        IsLatticeAffineEquiv Λ P (zonogonHPrism hn2) := by
  by_cases h2cs : ∀ F : Set (Fin n → ℝ), IsTwoFace P F → IsCentrallySymmetric F
  · exact Sec2.lemma_2_1_c hn hP h2cs hnp
  have hgt : 3 < normalizedLatticeVolume Λ P := by
    by_contra! hle
    exact h2cs (low_volume_faces_symmetric (sliceBM_of_schneider hBM)
      hn hP hnt hcs hle)
  have hn2 : 2 ≤ n := by
    by_contra! hnlt
    apply h2cs
    intro F hF
    have hdim : affineDim F ≤ n := by
      unfold affineDim
      simpa using (Submodule.finrank_le (vectorSpan ℝ F))
    have he := hF.2
    omega
  refine ⟨hgt.le, hn2, ?_⟩
  constructor
  · intro he
    exact (ne_of_gt hgt he).elim
  · intro he
    exact (h2cs (prism_equiv_faces_symmetric he)).elim

private lemma three_grid_ncard {S : Set ℝ}
    (hS : S ⊆ ({0, (1 : ℝ) / 2, 1} : Set ℝ)) :
    S.ncard ≤ 3 := by
  let T : Finset ℝ := {0, (1 : ℝ) / 2, 1}
  have hsub : S ⊆ (T : Set ℝ) := by
    intro x hx
    simpa [T] using hS hx
  have h := Set.ncard_le_ncard hsub T.finite_toSet
  rw [Set.ncard_coe_finset] at h
  have ht : T.card ≤ 3 := by
    have h₁ := Finset.card_insert_le (0 : ℝ) ({(1 : ℝ) / 2, 1} : Finset ℝ)
    have h₂ := Finset.card_insert_le ((1 : ℝ) / 2) ({1} : Finset ℝ)
    change ({0, (1 : ℝ) / 2, 1} : Finset ℝ).card ≤ 3
    rw [Finset.card_singleton] at h₂
    omega
  exact h.trans ht

private lemma binary_heights {n : ℕ} {P : Set (Fin n → ℝ)}
    {g : (Fin n → ℝ) →ᵃ[ℝ] ℝ}
    (h : ∀ x ∈ P.extremePoints ℝ, g x = 0 ∨ g x = 1) :
    (g '' (P.extremePoints ℝ)).ncard ≤ 3 := by
  apply three_grid_ncard
  rintro _ ⟨x, hx, rfl⟩
  rcases h x hx with he | he <;> simp [he]

private lemma model_four_heights {n : ℕ}
    {Λ : AddSubgroup (Fin n → ℝ)} {P F : Set (Fin n → ℝ)}
    {g : (Fin n → ℝ) →ᵃ[ℝ] ℝ}
    (D : FacetModel Λ P F g) (hw : D.w ≤ 3) :
    (g '' (P.extremePoints ℝ)).ncard ≤ 3 ∨
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧ (1 : ℝ) / 2 ≤ b ∧
      g '' (P.extremePoints ℝ) ⊆ {0, a, b, 1} := by
  by_cases hw3 : D.w = 3
  · right
    refine ⟨1 / 3, 2 / 3, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨j, hj, he⟩ := D.levels x hx
    rw [hw3] at hj he
    rw [he]
    interval_cases j <;> norm_num
  · left
    apply three_grid_ncard
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨j, hj, he⟩ := D.levels x hx
    have hp := D.positive
    have hw12 : D.w = 1 ∨ D.w = 2 := by omega
    rcases hw12 with h | h
    · rw [h] at hj he
      rw [he]
      interval_cases j <;> norm_num
    · rw [h] at hj he
      rw [he]
      interval_cases j <;> norm_num

/-- **Theorem 1.2(a):** `V(P) ≤ 6` implies `I(P) ≤ 2^n` with parallelotope rigidity. -/
theorem theorem_1_2_a_proof (hBM : SchneiderBrunnMinkowskiEq)
    {n : ℕ} (hn : 1 ≤ n)
    {Λ : AddSubgroup (Fin n → ℝ)} {P : Set (Fin n → ℝ)}
    (hP : IsLatticePolytope Λ P) (hcs : IsCentrallySymmetric P)
    (hnt : HasNoTriangularTwoFace P) (hV : normalizedLatticeVolume Λ P ≤ 6) :
    illuminationNumber P ≤ 2 ^ n ∧
    (illuminationNumber P = 2 ^ n ↔ IsParallelotope P) := by
  apply Sec2.lemma_2_4_i hn hP.1 hnt
  rintro B _ ⟨F, hF, hsub, hnp⟩ g hg hB
  rw [← hB] at hsub
  obtain ⟨D⟩ := facet_model_exists (sliceBM_of_schneider hBM)
    hn hP hnt hcs hF g hg hsub
  apply model_four_heights D
  by_contra! hw
  have hw' : (4 : ℝ) ≤ D.w := by
    exact_mod_cast (show 4 ≤ D.w by omega)
  obtain ⟨hvol, hsym, _⟩ := model_forced_equality D
    (a := 4) (b := (3 : ℝ) / 2) (by norm_num) (by norm_num)
    hw' (model_volume_bound D hnp) (by linarith)
  have hlow := (theorem_1_1_d_proof hBM D.hm D.lattice D.noTri
    hsym (D.nonpar hnp)).1
  linarith

/-- **Theorem 1.2(b):** `V(P) ≤ 8` and every `2`-face is a parallelogram or has `≥ 5` vertices. -/
theorem theorem_1_2_b_proof (hBM : SchneiderBrunnMinkowskiEq)
    {n : ℕ} (hn : 1 ≤ n)
    {Λ : AddSubgroup (Fin n → ℝ)} {P : Set (Fin n → ℝ)}
    (hP : IsLatticePolytope Λ P) (hcs : IsCentrallySymmetric P)
    (hnt : HasNoTriangularTwoFace P) (hV : normalizedLatticeVolume Λ P ≤ 8)
    (h2f : ∀ F : Set (Fin n → ℝ), IsTwoFace P F →
      IsParallelogram F ∨ 5 ≤ (F.extremePoints ℝ).ncard) :
    illuminationNumber P ≤ 2 ^ n ∧
    (illuminationNumber P = 2 ^ n ↔ IsParallelotope P) := by
  apply Sec2.lemma_2_4_ii hn hP.1 hnt h2f
  rintro B _ ⟨F, hF, hsub, hlarge⟩ g hg hB
  rw [← hB] at hsub
  obtain ⟨D⟩ := facet_model_exists (sliceBM_of_schneider hBM)
    hn hP hnt hcs hF g hg hsub
  apply model_four_heights D
  have hlow := theorem_1_1_c_proof D.hm D.lattice D.noTri (D.large hlarge)
  by_contra! hw
  have hw' : (4 : ℝ) ≤ D.w := by
    exact_mod_cast (show 4 ≤ D.w by omega)
  have hmul := mul_le_mul_of_nonneg_right hw'
    (show 0 ≤ normalizedLatticeVolume D.Γ D.Q by linarith)
  linarith [D.bound]

private lemma poly_convex_aux {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hP : IsPolytope P) : Convex ℝ P := by
  obtain ⟨S, rfl⟩ := hP
  exact convex_convexHull ℝ _

private lemma poly_compact_aux {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hP : IsPolytope P) : IsCompact P := by
  obtain ⟨S, rfl⟩ := hP
  first
  | exact S.finite_toSet.isCompact_convexHull ℝ
  | exact S.finite_toSet.isCompact_convexHull

private lemma poly_extreme_finite_aux {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hP : IsPolytope P) : (P.extremePoints ℝ).Finite := by
  obtain ⟨S, rfl⟩ := hP
  apply S.finite_toSet.subset
  intro x hx
  by_contra hnot
  let K := convexHull ℝ (S : Set E)
  have hconv : Convex ℝ (K \ {x}) := by
    intro y hy z hz a b ha hb hab
    refine ⟨(convex_convexHull ℝ (S : Set E)) hy.1 hz.1 ha hb hab, ?_⟩
    change a • y + b • z ≠ x
    intro he
    have hyx : y ≠ x := hy.2
    have hzx : z ≠ x := hz.2
    by_cases ha0 : a = 0
    · subst a
      have hb1 : b = 1 := by linarith
      simp [hb1] at he
      exact hzx he
    by_cases hb0 : b = 0
    · subst b
      have ha1 : a = 1 := by linarith
      simp [ha1] at he
      exact hyx he
    have hyz : y ≠ z := by
      intro h
      subst z
      rw [← add_smul, hab, one_smul] at he
      exact hyx he
    have ho : x ∈ openSegment ℝ y z :=
      ⟨a, b, lt_of_le_of_ne ha (Ne.symm ha0),
        lt_of_le_of_ne hb (Ne.symm hb0), hab, he⟩
    have hext := hx.2 hy.1 hz.1 ho
    grind
  have hsub : (S : Set E) ⊆ K \ {x} := by
    intro y hy
    refine ⟨subset_convexHull ℝ _ hy, ?_⟩
    change y ≠ x
    intro h
    subst y
    exact hnot hy
  have hK : K ⊆ K \ {x} := convexHull_min hsub hconv
  exact (hK hx.1).2 rfl

private lemma face_polytope_aux {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P F : Set E} (hP : IsPolytope P) (hF : IsFace P F) :
    IsPolytope F := by
  classical
  obtain ⟨S, rfl⟩ := hP
  obtain ⟨_, _, φ, hφ, rfl⟩ := hF
  let K := convexHull ℝ (S : Set E)
  let T := S.filter fun x => φ x = 0
  let C := convexHull ℝ (T : Set E)
  have hK : Convex ℝ K := convex_convexHull ℝ _
  have hC : Convex ℝ C := convex_convexHull ℝ _
  have hface : Convex ℝ {x ∈ K | φ x = 0} := by
    intro x hx y hy a b ha hb hab
    exact ⟨hK hx.1 hy.1 ha hb hab, by
      rw [affine_mix_value φ x y hab, hx.2, hy.2]
      ring⟩
  have hsub : C ⊆ {x ∈ K | φ x = 0} := by
    apply convexHull_min _ hface
    intro x hx
    obtain ⟨hxS, hx0⟩ := Finset.mem_filter.mp hx
    exact ⟨subset_convexHull ℝ _ hxS, hx0⟩
  let U := {x ∈ K | φ x = 0 → x ∈ C}
  have hU : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    refine ⟨hK hx.1 hy.1 ha hb hab, ?_⟩
    intro he
    by_cases ha0 : a = 0
    · subst a
      have hb1 : b = 1 := by linarith
      simp [hb1] at he ⊢
      exact hy.2 he
    by_cases hb0 : b = 0
    · subst b
      have ha1 : a = 1 := by linarith
      simp [ha1] at he ⊢
      exact hx.2 he
    rw [affine_mix_value φ x y hab] at he
    have hxpos := hφ x hx.1
    have hypos := hφ y hy.1
    have hxm : a * φ x = 0 := by
      linarith [mul_nonneg ha hxpos, mul_nonneg hb hypos]
    have hym : b * φ y = 0 := by linarith
    have hx0 := (mul_eq_zero.mp hxm).resolve_left ha0
    have hy0 := (mul_eq_zero.mp hym).resolve_left hb0
    exact hC (hx.2 hx0) (hy.2 hy0) ha hb hab
  have hKU : K ⊆ U := by
    apply convexHull_min _ hU
    intro x hx
    refine ⟨subset_convexHull ℝ _ hx, ?_⟩
    intro hx0
    apply subset_convexHull ℝ (T : Set E)
    exact Finset.mem_filter.mpr ⟨hx, hx0⟩
  refine ⟨T, Set.Subset.antisymm ?_ hsub⟩
  intro x hx
  exact (hKU hx.1).2 hx.2

private lemma vg_decompose {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hvg : IsVertexGenerated P) {x : E} (hx : x ∈ P) :
    ∃ y ∈ P, ∃ v ∈ P.extremePoints ℝ, y + v = (2 : ℝ) • x := by
  have h : (2 : ℝ) • x ∈ P + P.extremePoints ℝ := by
    unfold IsVertexGenerated at hvg
    rw [hvg]
    exact ⟨x, hx, rfl⟩
  exact h

private lemma vg_face_aux {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P F : Set E} (hP : IsPolytope P) (hvg : IsVertexGenerated P)
    (hF : IsFace P F) :
    IsVertexGenerated F := by
  have hc := poly_convex_aux (face_polytope_aux hP hF)
  obtain ⟨hsub, _, φ, hφ, he⟩ := hF
  unfold IsVertexGenerated
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    refine ⟨(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y,
      hc hx hy.1 (by norm_num) (by norm_num) (by norm_num), ?_⟩
    module
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, v, hv, hyv⟩ := vg_decompose hvg (hsub hx)
    have hx0 : φ x = 0 := by
      rw [he] at hx
      exact hx.2
    have hdouble := affine_double_value φ hyv
    have hy0 : φ y = 0 := by linarith [hφ y hy, hφ v hv.1]
    have hv0 : φ v = 0 := by linarith
    have hyF : y ∈ F := by rw [he]; exact ⟨hy, hy0⟩
    have hvF : v ∈ F := by rw [he]; exact ⟨hv.1, hv0⟩
    refine ⟨y, hyF, v, ⟨hvF, ?_⟩, hyv⟩
    intro a ha b hb hab
    exact hv.2 (hsub ha) (hsub hb) hab

private lemma pad_three_aux {α : Type*} (S : Set α)
    (hf : S.Finite) (hne : S.Nonempty) (hc : S.ncard < 4) :
    ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, ∀ w ∈ S, w = x ∨ w = y ∨ w = z := by
  classical
  obtain ⟨x, hx⟩ := hne
  by_cases h₁ : ∀ w ∈ S, w = x
  · exact ⟨x, hx, x, hx, x, hx, fun w hw => Or.inl (h₁ w hw)⟩
  push Not at h₁
  obtain ⟨y, hy, hyx⟩ := h₁
  by_cases h₂ : ∀ w ∈ S, w = x ∨ w = y
  · refine ⟨x, hx, y, hy, y, hy, ?_⟩
    intro w hw
    rcases h₂ w hw with hw' | hw'
    · exact Or.inl hw'
    · exact Or.inr (Or.inl hw')
  push Not at h₂
  obtain ⟨z, hz, hzx, hzy⟩ := h₂
  refine ⟨x, hx, y, hy, z, hz, ?_⟩
  intro w hw
  by_contra h
  push Not at h
  obtain ⟨hwx, hwy, hwz⟩ := h
  let T : Finset α := {w, z, y, x}
  have hsub : (T : Set α) ⊆ S := by
    intro u hu
    simp only [T, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> assumption
  have hle := Set.ncard_le_ncard hsub hf
  rw [Set.ncard_coe_finset] at hle
  have hcard : T.card = 4 := by
    simp [T, hwz, hwy, hwx, hzy, hzx, hyx]
  omega

private lemma collapse_pair_aux {n : ℕ} (y z : Fin n → ℝ) :
    ∃ L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ),
      L y = L z ∧ Module.finrank ℝ (LinearMap.ker L) ≤ 1 := by
  classical
  by_cases he : y = z
  · refine ⟨LinearMap.id, he, ?_⟩
    let R : ℝ →ₗ[ℝ] (Fin n → ℝ) := 0
    have hker :
        LinearMap.ker (LinearMap.id : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) ≤
          LinearMap.range R := by
      intro u hu
      change u = 0 at hu
      exact ⟨0, by rw [map_zero, hu]⟩
    apply (Submodule.finrank_mono hker).trans
    simpa using R.finrank_range_le
  have hne : ∃ i, y i ≠ z i := by
    by_contra! h
    exact he (funext h)
  obtain ⟨i, hi⟩ := hne
  let a := (y i - z i)⁻¹ • (y - z)
  let f : (Fin n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    LinearMap.id - f.smulRight a
  let R : ℝ →ₗ[ℝ] (Fin n → ℝ) :=
    (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight a
  have hker : LinearMap.ker L ≤ LinearMap.range R := by
    intro u hu
    rw [LinearMap.mem_ker] at hu
    change u - u i • a = 0 at hu
    exact ⟨u i, (sub_eq_zero.mp hu).symm⟩
  have hL : L (y - z) = 0 := by
    change y - z - (y i - z i) • ((y i - z i)⁻¹ • (y - z)) = 0
    rw [smul_inv_smul₀ (sub_ne_zero.mpr hi), sub_self]
  rw [map_sub] at hL
  refine ⟨L, sub_eq_zero.mp hL, (Submodule.finrank_mono hker).trans ?_⟩
  simpa using R.finrank_range_le

private lemma vg_norm_bound_aux {n : ℕ} {F : Set (Fin n → ℝ)}
    (hc : IsCompact F) (hne : F.Nonempty) (hvg : IsVertexGenerated F)
    (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (v : Fin n → ℝ) (r : ℝ)
    (hbound : ∀ w ∈ F.extremePoints ℝ, ‖L w - L v‖ ≤ r) :
    ∀ u ∈ F, ‖L u - L v‖ ≤ r := by
  obtain ⟨x, hx, hmax⟩ := hc.exists_isMaxOn hne
    (show ContinuousOn (fun u => ‖L u - L v‖) F from
      (L.continuous_of_finiteDimensional.sub continuous_const).norm.continuousOn)
  obtain ⟨p, hp, w, hw, he⟩ := vg_decompose hvg hx
  have hpmax : ‖L p - L v‖ ≤ ‖L x - L v‖ := hmax hp
  have he' : (2 : ℝ) • (L x - L v) = (L p - L v) + (L w - L v) := by
    rw [smul_sub, ← map_smul, ← he, map_add, two_smul]
    abel
  have hineq := norm_add_le (L p - L v) (L w - L v)
  rw [← he', norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    at hineq
  have hxbound : ‖L x - L v‖ ≤ r := by linarith [hbound w hw]
  intro u hu
  exact le_trans (hmax hu) hxbound

private lemma vg_three_impossible_aux {n : ℕ} {F : Set (Fin n → ℝ)}
    (hc : IsCompact F) (hne : F.Nonempty) (hdim : affineDim F = 2)
    (hvg : IsVertexGenerated F) (v y z p : Fin n → ℝ)
    (hp : p ∈ F)
    (hcover : ∀ w ∈ F.extremePoints ℝ, w = v ∨ w = y ∨ w = z)
    (he : (3 : ℝ) • (p + v) = (2 : ℝ) • (v + y + z)) :
    False := by
  obtain ⟨L, hL, hrank⟩ := collapse_pair_aux y z
  have hbound : ∀ u ∈ F, ‖L u - L v‖ ≤ ‖L y - L v‖ := by
    apply vg_norm_bound_aux hc hne hvg L v
    intro w hw
    rcases hcover w hw with rfl | rfl | rfl
    · simp
    · exact le_rfl
    · rw [hL]
  have heL := congrArg L he
  simp only [map_smul, map_add, ← hL] at heL
  have he' : (3 : ℝ) • (L p - L v) = (4 : ℝ) • (L y - L v) := by
    calc
      (3 : ℝ) • (L p - L v) =
          (3 : ℝ) • (L p + L v) - (6 : ℝ) • L v := by module
      _ = _ := by rw [heL]; module
  have hn := congrArg norm he'
  norm_num [norm_smul, Real.norm_eq_abs] at hn
  have hzero : ‖L y - L v‖ = 0 := by
    linarith [hbound p hp, norm_nonneg (L y - L v)]
  have hall (u) (hu : u ∈ F) : L u = L v := by
    have hu' := hbound u hu
    rw [hzero] at hu'
    exact sub_eq_zero.mp (norm_eq_zero.mp
      (le_antisymm hu' (norm_nonneg _)))
  have hsub : vectorSpan ℝ F ≤ LinearMap.ker L := by
    change Submodule.span ℝ (F -ᵥ F) ≤ LinearMap.ker L
    apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, b, hb, rfl⟩
    change L (a - b) = 0
    rw [map_sub, hall a ha, hall b hb, sub_self]
  have hle := (Submodule.finrank_mono hsub).trans hrank
  change affineDim F ≤ 1 at hle
  omega

private lemma vg_two_face_card_aux {n : ℕ} {F : Set (Fin n → ℝ)}
    (hpoly : IsPolytope F) (hne : F.Nonempty)
    (hdim : affineDim F = 2) (hvg : IsVertexGenerated F) :
    4 ≤ (F.extremePoints ℝ).ncard := by
  have hf := poly_extreme_finite_aux hpoly
  have hc := poly_compact_aux hpoly
  have hconv := poly_convex_aux hpoly
  have hVne : (F.extremePoints ℝ).Nonempty := by
    obtain ⟨u, hu⟩ := hne
    obtain ⟨_, _, v, hv, _⟩ := vg_decompose hvg hu
    exact ⟨v, hv⟩
  by_contra! hlt
  obtain ⟨x, hx, y, hy, z, hz, hcover⟩ :=
    pad_three_aux _ hf hVne hlt
  let t := (1 / 3 : ℝ) • x +
    (2 / 3 : ℝ) • ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z)
  have ht : t ∈ F := by
    have hyz : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z ∈ F :=
      hconv hy.1 hz.1 (by norm_num) (by norm_num) (by norm_num)
    exact hconv hx.1 hyz (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨p, hp, v, hv, he⟩ := vg_decompose hvg ht
  have he' : (3 : ℝ) • (p + v) = (2 : ℝ) • (x + y + z) := by
    rw [he]
    dsimp [t]
    module
  rcases hcover v hv with hvx | hvy | hvz <;> subst v
  · exact vg_three_impossible_aux hc hne hdim hvg x y z p hp hcover he'
  · apply vg_three_impossible_aux hc hne hdim hvg y x z p hp
    · intro w hw
      rcases hcover w hw with h | h | h <;> simp [h]
    · rw [he']
      congr 1
      abel
  · apply vg_three_impossible_aux hc hne hdim hvg z x y p hp
    · intro w hw
      rcases hcover w hw with h | h | h <;> simp [h]
    · rw [he']
      congr 1
      abel

/-- **Theorem 1.2(b) (vertex-generated specialization):** `V(P) ≤ 8` and `P + vert(P) = 2P`. -/
theorem theorem_1_2_b_vg_proof (hBM : SchneiderBrunnMinkowskiEq)
    {n : ℕ} (hn : 1 ≤ n)
    {Λ : AddSubgroup (Fin n → ℝ)} {P : Set (Fin n → ℝ)}
    (hP : IsLatticePolytope Λ P) (hcs : IsCentrallySymmetric P)
    (hvg : IsVertexGenerated P) (hV : normalizedLatticeVolume Λ P ≤ 8) :
    illuminationNumber P ≤ 2 ^ n ∧
    (illuminationNumber P = 2 ^ n ↔ IsParallelotope P) := by
  have hpoly : IsPolytope P := hP.1.1
  have hnt : HasNoTriangularTwoFace P := by
    intro F hF
    exact vg_two_face_card_aux (face_polytope_aux hpoly hF.1)
      hF.1.2.1 hF.2 (vg_face_aux hpoly hvg hF.1)
  apply theorem_1_2_b_proof hBM hn hP hcs hnt hV
  intro F hF
  by_cases h5 : 5 ≤ (F.extremePoints ℝ).ncard
  · exact Or.inr h5
  · left
    have h4 : (F.extremePoints ℝ).ncard = 4 := by
      have := hnt F hF
      omega
    exact Sec2.lemma_2_2_b_rel (face_polytope_aux hpoly hF.1)
      hF.2 h4 (vg_face_aux hpoly hvg hF.1)

/-- **Theorem 1.2(c):** `V(P) ≤ 12` and every facet is centrally symmetric. -/
theorem theorem_1_2_c_proof (hBM : SchneiderBrunnMinkowskiEq)
    {n : ℕ} (hn : 1 ≤ n)
    {Λ : AddSubgroup (Fin n → ℝ)} {P : Set (Fin n → ℝ)}
    (hP : IsLatticePolytope Λ P) (hcs : IsCentrallySymmetric P)
    (hnt : HasNoTriangularTwoFace P) (hV : normalizedLatticeVolume Λ P ≤ 12)
    (hfac : ∀ F : Set (Fin n → ℝ), IsFacet P F → IsCentrallySymmetric F) :
    illuminationNumber P ≤ 2 ^ n ∧
    (illuminationNumber P = 2 ^ n ↔ IsParallelotope P) := by
  apply Sec2.lemma_2_4_i hn hP.1 hnt
  rintro B hB ⟨F, hF, hsub, hnp⟩ g hg he
  rw [← he] at hsub
  obtain ⟨D⟩ := facet_model_exists (sliceBM_of_schneider hBM)
    hn hP hnt hcs hF g hg hsub
  have hBcs : IsCentrallySymmetric {x ∈ P | g x = 0} := by
    rw [he]
    exact hfac B hB
  have hlow := (theorem_1_1_d_proof hBM D.hm D.lattice D.noTri
    (D.symmetric hBcs) (D.nonpar hnp)).1
  by_cases hw : D.w ≤ 3
  · exact model_four_heights D hw
  · have hw' : (4 : ℝ) ≤ D.w := by
      exact_mod_cast (show 4 ≤ D.w by omega)
    obtain ⟨_, _, hbinary⟩ := model_forced_equality D
      (a := 4) (b := 3) (by norm_num) (by norm_num) hw' hlow (by linarith)
    exact Or.inl (binary_heights hbinary)

end LatticeVolumesIllumination.Sec3
