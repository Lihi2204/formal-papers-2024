module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Bagarello, Sergiusz Kuzel, "On
   Positive Vectors in Indefinite Inner Product Spaces", arXiv:2411.04247,
   https://arxiv.org/abs/2411.04247. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_04247/README.md.
-/

public import Papers.arxiv_2411_04247.Defs
public import PaperLib.Analysis.FunctionalEquation.ExponentialCauchy

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Operators Preserving Positive Vectors and One-Parameter Semigroups

Formalization of Sections 2.1–2.3 and spectral conclusions in Bagarello–Kużel,
*"On Positive Vectors in Indefinite Inner Product Spaces"* (`arXiv:2411.04247`).

## Main declarations

- **Linear extension from $\mathcal{F}_{++}$**: `posShiftSet`, `posShiftSet_contains_large_norm`,
  `exists_add_posVecSet`, `linearExtOfPos`, `linearMap_eq_of_eqOn_posVecSet`,
  `existsUnique_linearMap_of_isLinearOnPos`, `eigenvector_neg_determined_by_posVecSet`.
- **Bijections on $\mathcal{F}_{++}$**: `posRatioSet`, `posScale`,
  `set_bijOn_posVecSet_iff_linearEquiv_mapsTo`, `ups30_bijective`, `ups30_posScale_pos`,
  `ups30_ratio_eq_posScale`, `ups30_form_eq`, `ups30_bijOn_negVecSet`,
  `ups30_isFormUnitary_rescaled`.
- **Diagonal criteria**: `isNondegenerateForm_of_orthogonal_span`,
  `exists_pos_and_neg_of_orthogonal_span`, `bijOn_posVecSet_iff_norm_const_of_orthogonal_span`,
  and the definite pre-Hilbert counterexample `definite_counterexample_uf46`.
- **Semigroups, unitary groups, duality, and spectrum**: `linearExtSemigroup`,
  `posScale_eq_exp_of_continuous`, `unitaryGroupOfSemigroup`, `unitaryGroupOfSemigroup_add`,
  `unitaryGroupOfSemigroup_isFormUnitary`, negative-vector duality transfers,
  `generator_eigenvalue_re_eq`, and `neutral_eigenvector_sharpness`.

## Source correspondence

From `main.tex` (`arXiv:2411.04247v1`):
- Lemma `\ref{uf5b}` (`L310–361`), Theorem `\ref{ups30}` (`L370–386`), Remark (`L388–392`).
- Proposition `\ref{uf46}` (`L425–458`), Remark (`L459–460`).
- Section 2.3 (`L462–502`), Theorem `\ref{thm1}` (`L477–490`), Remark (`L548`).
- Conclusions (`L1165`, `L1178–1186`) and neutral sharpness counterexample.
-/

public section

noncomputable section

open scoped ComplexConjugate Topology

namespace Papers.arxiv_2411_04247

section Helpers

variable {H : Type*} [AddCommGroup H] [Module ℂ H]

private theorem herm_smul_left (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (c : ℂ) (x y : H) :
    B (c • x) y = starRingEnd ℂ c * B x y := by
  rw [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]

private theorem herm_smul_right (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (c : ℂ) (x y : H) :
    B x (c • y) = c * B x y := by rw [map_smul, smul_eq_mul]

private theorem conj_mul_self_ofReal (c : ℂ) :
    starRingEnd ℂ c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.conj_mul']; norm_cast

private theorem re_herm_add_smul (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (hB : B.IsSymm) (f g : H) (c : ℂ) :
    (B (f + c • g) (f + c • g)).re =
      (B f f).re + 2 * (c * B f g).re + ‖c‖ ^ 2 * (B g g).re := by
  rw [re_herm_add_self B hB, re_herm_smul_self B hB, herm_smul_right]

private theorem re_herm_add_real_smul (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (hB : B.IsSymm)
    (u v : H) (t : ℝ) :
    (B (u + (t : ℂ) • v) (u + (t : ℂ) • v)).re =
      (B u u).re + 2 * (B u v).re * t + (B v v).re * t ^ 2 := by
  rw [re_herm_add_smul B hB, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.re_ofReal_mul]
  ring

private def extGroup {G : Type*} [Group G] (f : NNReal → G) (t : ℝ) : G :=
  if 0 ≤ t then f t.toNNReal else (f (-t).toNNReal)⁻¹

private theorem extGroup_neg {G : Type*} [Group G] (f : NNReal → G) (hf0 : f 0 = 1) (t : ℝ) :
    extGroup f (-t) = (extGroup f t)⁻¹ := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · simp [extGroup, (by linarith : 0 ≤ -t), not_le.mpr ht]
  · simp [extGroup, hf0]
  · simp [extGroup, (by linarith : ¬ 0 ≤ -t), ht.le]

private theorem extGroup_add {G : Type*} [Group G] (f : NNReal → G) (hf0 : f 0 = 1)
    (hfadd : ∀ s t : NNReal, f (s + t) = f s * f t) (s t : ℝ) :
    extGroup f (s + t) = extGroup f s * extGroup f t := by
  have hnn : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      extGroup f (a + b) = extGroup f a * extGroup f b := fun ha hb ↦ by
    simp only [extGroup, add_nonneg ha hb, ha, hb, ↓reduceIte, Real.toNNReal_add ha hb]
    exact hfadd _ _
  have hcm0 : ∀ a b : NNReal, Commute (f a) (f b) := fun a b ↦ by
    change f a * f b = f b * f a; rw [← hfadd, add_comm, hfadd]
  have hcm : ∀ x y : ℝ, Commute (extGroup f x) (extGroup f y) := fun x y ↦ by
    by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y <;> simp only [extGroup, hx, hy, ↓reduceIte]
    · exact hcm0 _ _
    · exact (hcm0 _ _).inv_right
    · exact (hcm0 _ _).inv_left
    · exact (hcm0 _ _).inv_left.inv_right
  have hleft : ∀ {x y : ℝ}, 0 ≤ x →
      extGroup f (x + y) = extGroup f x * extGroup f y := fun {x y} hx ↦ by
    by_cases hy : 0 ≤ y
    · exact hnn hx hy
    · by_cases hxy : 0 ≤ x + y
      · have h := hnn hxy (by linarith : 0 ≤ -y)
        rw [show (x + y) + -y = x by ring, extGroup_neg f hf0 y] at h
        exact eq_mul_of_mul_inv_eq h.symm
      · have h := hnn hx (by linarith : 0 ≤ -(x + y))
        rw [show x + -(x + y) = -y by ring, extGroup_neg f hf0 y, extGroup_neg f hf0 (x + y)] at h
        have hi := congrArg Inv.inv h; rw [mul_inv_rev, inv_inv, inv_inv] at hi
        rw [mul_inv_eq_iff_eq_mul.mp hi.symm, (hcm _ _).eq]
  by_cases hs : 0 ≤ s
  · exact hleft hs
  · by_cases ht : 0 ≤ t
    · rw [add_comm, hleft ht, (hcm s t).eq]
    · have h := hnn (by linarith : 0 ≤ -s) (by linarith : 0 ≤ -t)
      rw [show -s + -t = -(s + t) by ring, extGroup_neg f hf0 _, extGroup_neg f hf0 s,
        extGroup_neg f hf0 t] at h
      have hi := congrArg Inv.inv h; rw [inv_inv, mul_inv_rev, inv_inv, inv_inv] at hi
      rwa [(hcm t s).eq] at hi

end Helpers

section LinearExtension

variable {H : Type*} [AddCommGroup H] [Module ℂ H]

/-- The set of scalars `c : ℂ` for which `f + c • fp ∈ posVecSet B`. -/
def posShiftSet (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (f fp : H) : Set ℂ :=
  {c : ℂ | f + c • fp ∈ posVecSet B}

theorem posShiftSet_def (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (f fp : H) :
    posShiftSet B f fp = {c : ℂ | f + c • fp ∈ posVecSet B} := by rw [posShiftSet]

@[simp]
theorem mem_posShiftSet_iff (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (f fp : H) (c : ℂ) :
    c ∈ posShiftSet B f fp ↔ f + c • fp ∈ posVecSet B := by
  rw [posShiftSet_def, Set.mem_ofPred_eq]

/-- If `fp ∈ posVecSet B`, then `f + c • fp ∈ posVecSet B` for all large `‖c‖`. -/
theorem posShiftSet_contains_large_norm (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (hB : B.IsSymm)
    (f : H) {fp : H} (hfp : fp ∈ posVecSet B) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ c : ℂ, R < ‖c‖ → c ∈ posShiftSet B f fp := by
  have ha : 0 < (B fp fp).re := (mem_posVecSet_iff B).mp hfp
  refine ⟨max 1 ((2 * ‖B f fp‖ + |(B f f).re| + 1) / (B fp fp).re),
    le_trans zero_le_one (le_max_left _ _), fun c hc ↦ ?_⟩
  rw [mem_posShiftSet_iff, mem_posVecSet_iff, re_herm_add_smul B hB]
  have hc1 : 1 < ‖c‖ := lt_of_le_of_lt (le_max_left _ _) hc
  have hmul : 2 * ‖B f fp‖ + |(B f f).re| + 1 < ‖c‖ * (B fp fp).re :=
    (div_lt_iff₀ ha).mp (lt_of_le_of_lt (le_max_right _ _) hc)
  have hsq : ‖c‖ * (2 * ‖B f fp‖ + |(B f f).re| + 1) < ‖c‖ ^ 2 * (B fp fp).re := by
    have := mul_lt_mul_of_pos_left hmul (lt_trans zero_lt_one hc1); nlinarith
  have hre2 : -(‖c‖ * ‖B f fp‖) ≤ (c * B f fp).re := by
    linarith [neg_abs_le (c * B f fp).re,
      (Complex.abs_re_le_norm (c * B f fp)).trans_eq (norm_mul c (B f fp))]
  have h1c : |(B f f).re| < ‖c‖ * (|(B f f).re| + 1) := by nlinarith [abs_nonneg (B f f).re]
  linarith [neg_abs_le (B f f).re]

private theorem exists_real_mem_posShiftSet (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (hB : B.IsSymm)
    (f : H) {fp : H} (hfp : fp ∈ posVecSet B) (M : ℝ) :
    ∃ r : ℝ, M < r ∧ 0 < r ∧ ((r : ℂ) ∈ posShiftSet B f fp) := by
  obtain ⟨R, _, hshift⟩ := posShiftSet_contains_large_norm B hB f hfp
  let r := max M R + 1; have hrpos : 0 < r := by linarith [le_max_right M R]
  exact ⟨r, by linarith [le_max_left M R], hrpos, hshift (r : ℂ)
    (by rw [Complex.norm_of_nonneg hrpos.le]; linarith [le_max_right M R])⟩

/-- Every vector in a space carrying a positive vector is a sum of two positive vectors. -/
theorem exists_add_posVecSet (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (hB : B.IsSymm)
    (hpos : (posVecSet B).Nonempty) (f : H) :
    ∃ f₁ ∈ posVecSet B, ∃ f₂ ∈ posVecSet B, f = f₁ + f₂ := by
  obtain ⟨fp, hfp⟩ := hpos; obtain ⟨r, _, hrpos, hr⟩ := exists_real_mem_posShiftSet B hB f hfp 0
  exact ⟨f + (r : ℂ) • fp, (mem_posShiftSet_iff B f fp r).mp hr, -(r : ℂ) • fp,
    posVecSet.smul hB (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hrpos.ne')) hfp,
    by simp [add_assoc]⟩

/-- Corollary of `exists_add_posVecSet` for indefinite Hermitian forms. -/
theorem exists_add_posVecSet_of_isIndefiniteForm (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (hB : B.IsSymm)
    (hind : IsIndefiniteForm B) (f : H) :
    ∃ f₁ ∈ posVecSet B, ∃ f₂ ∈ posVecSet B, f = f₁ + f₂ :=
  exists_add_posVecSet B hB (isIndefiniteForm_iff.mp hind).1 f

/-- Independence of `W (f + c • fp) - c • W fp` on `c ∈ posShiftSet B f fp`. -/
theorem posShiftExt_indep_scalar (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (hB : B.IsSymm)
    {W : H → H} (hW : IsLinearOnPos B W) (f : H) {fp : H} (hfp : fp ∈ posVecSet B)
    {c c' : ℂ} (hc : c ∈ posShiftSet B f fp) (hc' : c' ∈ posShiftSet B f fp) :
    W (f + c • fp) - c • W fp = W (f + c' • fp) - c' • W fp := by
  by_cases hcc' : c = c'
  · rw [hcc']
  · have hW' := isLinearOnPos_iff.mp hW; have hd : c - c' ≠ 0 := sub_ne_zero.mpr hcc'
    have hsum : (f + c' • fp) + (c - c') • fp = f + c • fp := by rw [sub_smul]; abel
    have hadd := hW'.2 _ ((mem_posShiftSet_iff B f fp c').mp hc') _ (posVecSet.smul hB hd hfp)
      (by rwa [hsum, ← mem_posShiftSet_iff])
    rw [hsum] at hadd; rw [hadd, hW'.1 (c - c') hd fp hfp, sub_smul]; abel

/-- Independence of `W (f + c • fp) - c • W fp` on `fp ∈ posVecSet B`. -/
theorem posShiftExt_indep_vec (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (hB : B.IsSymm)
    {W : H → H} (hW : IsLinearOnPos B W) (f : H)
    {fp fp' : H} (hfp : fp ∈ posVecSet B) (hfp' : fp' ∈ posVecSet B)
    {c c' : ℂ} (hc : c ∈ posShiftSet B f fp) (hc' : c' ∈ posShiftSet B f fp') :
    W (f + c • fp) - c • W fp = W (f + c' • fp') - c' • W fp' := by
  have hW' := isLinearOnPos_iff.mp hW
  obtain ⟨r₁, _, hr₁pos, hr₁⟩ := exists_real_mem_posShiftSet B hB f hfp 0
  let c₁ : ℂ := (r₁ : ℂ); have hc₁ne : c₁ ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁pos.ne'
  obtain ⟨R₂, _, hshift₂⟩ := posShiftSet_contains_large_norm B hB f hfp'
  obtain ⟨r₂, hr₂gt, hr₂pos, hr₂d⟩ := exists_real_mem_posShiftSet B hB (-(c₁ • fp)) hfp' R₂
  let c₂ : ℂ := (r₂ : ℂ); have hc₂ne : c₂ ≠ 0 := Complex.ofReal_ne_zero.mpr hr₂pos.ne'
  have hc₂ : c₂ ∈ posShiftSet B f fp' :=
    hshift₂ c₂ (by rw [Complex.norm_of_nonneg hr₂pos.le]; exact hr₂gt)
  have hd_pos : c₂ • fp' - c₁ • fp ∈ posVecSet B := by
    have h3 := (mem_posShiftSet_iff B (-(c₁ • fp)) fp' c₂).mp hr₂d; rwa [neg_add_eq_sub] at h3
  have hsum1 : c₁ • fp + (c₂ • fp' - c₁ • fp) = c₂ • fp' := by abel
  have hadd1 := hW'.2 _ (posVecSet.smul hB hc₁ne hfp) _ hd_pos
    (by rw [hsum1]; exact posVecSet.smul hB hc₂ne hfp')
  rw [hsum1, hW'.1 c₂ hc₂ne fp' hfp', hW'.1 c₁ hc₁ne fp hfp] at hadd1
  have hWdiff : W (c₂ • fp' - c₁ • fp) = c₂ • W fp' - c₁ • W fp := eq_sub_of_add_eq' hadd1.symm
  have hsum2 : (f + c₁ • fp) + (c₂ • fp' - c₁ • fp) = f + c₂ • fp' := by abel
  have hadd2 := hW'.2 _ ((mem_posShiftSet_iff B f fp c₁).mp hr₁) _ hd_pos
    (by rw [hsum2, ← mem_posShiftSet_iff]; exact hc₂)
  rw [hsum2] at hadd2
  have hmid : W (f + c₁ • fp) - c₁ • W fp = W (f + c₂ • fp') - c₂ • W fp' := by
    rw [hadd2, hWdiff]; abel
  rw [posShiftExt_indep_scalar B hB hW f hfp hc hr₁, hmid,
    posShiftExt_indep_scalar B hB hW f hfp' hc₂ hc']

private def extFun (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (hB : B.IsSymm)
    (hpos : (posVecSet B).Nonempty) (W : H → H) (f : H) : H :=
  let c : ℂ := ((posShiftSet_contains_large_norm B hB f hpos.some_mem).choose + 1 : ℝ)
  W (f + c • hpos.some) - c • W hpos.some

private theorem extFun_eq_shift (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (hB : B.IsSymm)
    (hpos : (posVecSet B).Nonempty) {W : H → H} (hW : IsLinearOnPos B W)
    (f : H) {fp : H} (hfp : fp ∈ posVecSet B) {c : ℂ} (hc : c ∈ posShiftSet B f fp) :
    extFun B hB hpos W f = W (f + c • fp) - c • W fp := by
  have hspec := (posShiftSet_contains_large_norm B hB f hpos.some_mem).choose_spec
  exact posShiftExt_indep_vec B hB hW f hpos.some_mem hfp
    (hspec.2 _ (by rw [Complex.norm_of_nonneg (by linarith [hspec.1])]; linarith)) hc

private theorem extFun_mem_pos (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (hB : B.IsSymm)
    (hpos : (posVecSet B).Nonempty) {W : H → H} (hW : IsLinearOnPos B W)
    {f : H} (hf : f ∈ posVecSet B) : extFun B hB hpos W f = W f := by
  obtain ⟨r, _, hrpos, hr⟩ := exists_real_mem_posShiftSet B hB f hf 0
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrpos.ne'
  have hW' := isLinearOnPos_iff.mp hW
  rw [extFun_eq_shift B hB hpos hW f hf hr,
    hW'.2 f hf ((r : ℂ) • f) (posVecSet.smul hB hrc hf) ((mem_posShiftSet_iff B f f r).mp hr),
    hW'.1 (r : ℂ) hrc f hf]; abel

private theorem extFun_add (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (hB : B.IsSymm)
    (hpos : (posVecSet B).Nonempty) {W : H → H} (hW : IsLinearOnPos B W) (f g : H) :
    extFun B hB hpos W (f + g) = extFun B hB hpos W f + extFun B hB hpos W g := by
  let fp := hpos.some; have hfp := hpos.some_mem
  obtain ⟨R₁, hR₁, hshift₁⟩ := posShiftSet_contains_large_norm B hB f hfp
  obtain ⟨R₂, _, hshift₂⟩ := posShiftSet_contains_large_norm B hB g hfp
  obtain ⟨R₃, _, hshift₃⟩ := posShiftSet_contains_large_norm B hB (f + g) hfp
  let r := max R₁ (max R₂ R₃) + 1
  have hrpos : 0 < r := by linarith [hR₁, le_max_left R₁ (max R₂ R₃)]
  have hnorm1 : ‖(r : ℂ)‖ = r := Complex.norm_of_nonneg hrpos.le
  have hnorm2 : ‖(r : ℂ) + (r : ℂ)‖ = 2 * r := by
    rw [show (r : ℂ) + (r : ℂ) = ((2 * r : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_of_nonneg (by linarith)]
  have hc₁ : (r : ℂ) ∈ posShiftSet B f fp :=
    hshift₁ _ (by rw [hnorm1]; linarith [le_max_left R₁ (max R₂ R₃)])
  have hc₂ : (r : ℂ) ∈ posShiftSet B g fp :=
    hshift₂ _ (by rw [hnorm1]; linarith [le_max_left R₂ R₃, le_max_right R₁ (max R₂ R₃)])
  have hc₃ : (r : ℂ) + (r : ℂ) ∈ posShiftSet B (f + g) fp :=
    hshift₃ _ (by rw [hnorm2]; linarith [le_max_right R₂ R₃, le_max_right R₁ (max R₂ R₃)])
  have hsum : (f + (r : ℂ) • fp) + (g + (r : ℂ) • fp) = (f + g) + ((r : ℂ) + (r : ℂ)) • fp := by
    rw [add_smul]; abel
  have hWadd := (isLinearOnPos_iff.mp hW).2 _ ((mem_posShiftSet_iff B f fp r).mp hc₁)
    _ ((mem_posShiftSet_iff B g fp r).mp hc₂) (by rw [hsum, ← mem_posShiftSet_iff]; exact hc₃)
  rw [extFun_eq_shift B hB hpos hW (f + g) hfp hc₃, extFun_eq_shift B hB hpos hW f hfp hc₁,
    extFun_eq_shift B hB hpos hW g hfp hc₂, ← hsum, hWadd, add_smul]; abel

private theorem extFun_smul (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (hB : B.IsSymm)
    (hpos : (posVecSet B).Nonempty) {W : H → H} (hW : IsLinearOnPos B W) (a : ℂ) (f : H) :
    extFun B hB hpos W (a • f) = a • extFun B hB hpos W f := by
  by_cases ha : a = 0
  · subst ha; rw [zero_smul, zero_smul]
    have h0 := extFun_add B hB hpos hW (0 : H) 0
    rw [add_zero] at h0; exact add_eq_left.mp h0.symm
  · let fp := hpos.some; have hfp := hpos.some_mem
    obtain ⟨r, _, _, hr⟩ := exists_real_mem_posShiftSet B hB f hfp 0
    have hfc := (mem_posShiftSet_iff B f fp r).mp hr
    have hac : a * (r : ℂ) ∈ posShiftSet B (a • f) fp := by
      rw [mem_posShiftSet_iff, mul_smul, ← smul_add]; exact posVecSet.smul hB ha hfc
    rw [extFun_eq_shift B hB hpos hW (a • f) hfp hac, extFun_eq_shift B hB hpos hW f hfp hr,
      mul_smul, ← smul_add, (isLinearOnPos_iff.mp hW).1 a ha _ hfc, smul_sub, mul_smul]

/-- The unique `ℂ`-linear extension to `H` of a map `W : H → H` linear on `posVecSet B`. -/
def linearExtOfPos (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (hB : B.IsSymm)
    (hpos : (posVecSet B).Nonempty) (W : H → H) (hW : IsLinearOnPos B W) : H →ₗ[ℂ] H where
  toFun := extFun B hB hpos W
  map_add' := extFun_add B hB hpos hW
  map_smul' := extFun_smul B hB hpos hW

theorem linearExtOfPos_apply_shift (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (hB : B.IsSymm)
    (hpos : (posVecSet B).Nonempty) {W : H → H} (hW : IsLinearOnPos B W)
    (f : H) {fp : H} (hfp : fp ∈ posVecSet B) {c : ℂ} (hc : c ∈ posShiftSet B f fp) :
    linearExtOfPos B hB hpos W hW f = W (f + c • fp) - c • W fp :=
  extFun_eq_shift B hB hpos hW f hfp hc

@[simp]
theorem linearExtOfPos_apply_mem (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (hB : B.IsSymm)
    (hpos : (posVecSet B).Nonempty) {W : H → H} (hW : IsLinearOnPos B W)
    {f : H} (hf : f ∈ posVecSet B) : linearExtOfPos B hB hpos W hW f = W f :=
  extFun_mem_pos B hB hpos hW hf

/-- Two `ℂ`-linear operators agreeing on `posVecSet B` are equal on `H`. -/
theorem linearMap_eq_of_eqOn_posVecSet (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (hB : B.IsSymm)
    (hpos : (posVecSet B).Nonempty) {T₁ T₂ : H →ₗ[ℂ] H}
    (heq : ∀ f ∈ posVecSet B, T₁ f = T₂ f) : T₁ = T₂ := by
  ext f; obtain ⟨f₁, hf₁, f₂, hf₂, rfl⟩ := exists_add_posVecSet B hB hpos f
  rw [map_add, map_add, heq f₁ hf₁, heq f₂ hf₂]

/-- Every map `W : H → H` linear on `posVecSet B` has a unique `ℂ`-linear extension. -/
theorem existsUnique_linearMap_of_isLinearOnPos (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (hB : B.IsSymm)
    (hpos : (posVecSet B).Nonempty) (W : H → H) (hW : IsLinearOnPos B W) :
    ∃! T : H →ₗ[ℂ] H, ∀ f ∈ posVecSet B, T f = W f :=
  ⟨linearExtOfPos B hB hpos W hW, fun _ hf ↦ linearExtOfPos_apply_mem B hB hpos hW hf,
    fun _ hT ↦ linearMap_eq_of_eqOn_posVecSet B hB hpos fun f hf ↦
      (hT f hf).trans (linearExtOfPos_apply_mem B hB hpos hW hf).symm⟩

/-- Two `ℂ`-linear operators agreeing on `posVecSet B` share every negative eigenvector and its
eigenvalue (`main.tex:1165`). -/
theorem eigenvector_neg_determined_by_posVecSet (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (hB : B.IsSymm)
    (hpos : (posVecSet B).Nonempty) {T₁ T₂ : H →ₗ[ℂ] H}
    (heq : ∀ f ∈ posVecSet B, T₁ f = T₂ f)
    {v : H} (hv : v ∈ negVecSet B) {μ : ℂ} (h₁ : T₁ v = μ • v) :
    v ≠ 0 ∧ T₂ v = μ • v ∧ ∀ μ' : ℂ, T₂ v = μ' • v → μ' = μ := by
  have hvne : v ≠ 0 := fun h0 ↦ zero_notMem_negVecSet B (h0 ▸ hv)
  have h₂ : T₂ v = μ • v := by rwa [← linearMap_eq_of_eqOn_posVecSet B hB hpos heq]
  refine ⟨hvne, h₂, fun μ' h' ↦ ?_⟩
  exact (smul_eq_zero.mp (show (μ' - μ) • v = 0 by rw [sub_smul, ← h', ← h₂, sub_self])).elim
    (sub_eq_zero.mp ·) (False.elim ∘ hvne)

end LinearExtension

section Proportionality

variable {H : Type*} [AddCommGroup H] [Module ℂ H]

/-- The set of ratios `Re [W f, W f] / Re [f, f]` over `f ∈ posVecSet B`. -/
def posRatioSet (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (W : H → H) : Set ℝ :=
  (fun f ↦ (B (W f) (W f)).re / (B f f).re) '' posVecSet B

theorem posRatioSet_def (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (W : H → H) :
    posRatioSet B W =
      (fun f ↦ (B (W f) (W f)).re / (B f f).re) '' posVecSet B := by rw [posRatioSet]

@[simp]
theorem mem_posRatioSet_iff (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (W : H → H) (r : ℝ) :
    r ∈ posRatioSet B W ↔ ∃ f ∈ posVecSet B, (B (W f) (W f)).re / (B f f).re = r := by
  rw [posRatioSet_def, Set.mem_image]

/-- The scaling factor `θ = inf_{f ∈ F_{++}} Re [W f, W f] / Re [f, f]`. -/
def posScale (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (W : H → H) : ℝ := sInf (posRatioSet B W)

theorem posScale_def (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (W : H → H) :
    posScale B W = sInf (posRatioSet B W) := by rw [posScale]

/-- If `W` maps `posVecSet B` into itself, then `posRatioSet B W` is bounded below by `0`. -/
theorem posRatioSet_bddBelow (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) {W : H → H}
    (hWmaps : Set.MapsTo W (posVecSet B) (posVecSet B)) : BddBelow (posRatioSet B W) := by
  refine ⟨0, fun r hr ↦ ?_⟩
  obtain ⟨f, hf, rfl⟩ := (mem_posRatioSet_iff B W r).mp hr
  exact (div_pos ((mem_posVecSet_iff B).mp (hWmaps hf)) ((mem_posVecSet_iff B).mp hf)).le

private theorem linearMap_injective_of_bijOn_posVecSet (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ)
    (hB : B.IsSymm) (hpos : (posVecSet B).Nonempty) {T : H →ₗ[ℂ] H}
    (hTbij : Set.BijOn T (posVecSet B) (posVecSet B)) : Function.Injective T := by
  rw [injective_iff_map_eq_zero]; intro x hx; by_contra hxne
  obtain ⟨f, hf⟩ := hpos; have hfpos : 0 < (B f f).re := (mem_posVecSet_iff B).mp hf
  let M : ℝ := 2 * |(B f x).re| + |(B x x).re| + 1
  let ε : ℝ := min 1 ((B f f).re / (2 * M))
  have hεpos : 0 < ε := lt_min zero_lt_one (div_pos hfpos (by positivity))
  have hfx_pos : f + (ε : ℂ) • x ∈ posVecSet B := by
    rw [mem_posVecSet_iff, re_herm_add_real_smul B hB]
    have hε1 : ε ≤ 1 := min_le_left _ _
    have hεM : ε * (2 * M) ≤ (B f f).re := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have hb1 : -ε * |(B f x).re| ≤ (B f x).re * ε := by nlinarith [neg_abs_le (B f x).re]
    have hb2 : -(ε ^ 2 * |(B x x).re|) ≤ (B x x).re * ε ^ 2 := by
      nlinarith [sq_nonneg ε, neg_abs_le (B x x).re]
    nlinarith [abs_nonneg (B f x).re, abs_nonneg (B x x).re]
  have hTeq : T (f + (ε : ℂ) • x) = T f := by rw [map_add, map_smul, hx, smul_zero, add_zero]
  have hsmul0 : (ε : ℂ) • x = 0 :=
    add_left_cancel ((hTbij.injOn hfx_pos hf hTeq).trans (add_zero f).symm)
  exact (smul_eq_zero.mp hsmul0).elim (Complex.ofReal_ne_zero.mpr hεpos.ne') hxne

private theorem linearMap_bijective_of_bijOn_posVecSet (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ)
    (hB : B.IsSymm) (hpos : (posVecSet B).Nonempty) {T : H →ₗ[ℂ] H}
    (hTbij : Set.BijOn T (posVecSet B) (posVecSet B)) : Function.Bijective T := by
  refine ⟨linearMap_injective_of_bijOn_posVecSet B hB hpos hTbij, fun y ↦ ?_⟩
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := exists_add_posVecSet B hB hpos y
  obtain ⟨x₁, _, hx₁⟩ := hTbij.surjOn hy₁; obtain ⟨x₂, _, hx₂⟩ := hTbij.surjOn hy₂
  exact ⟨x₁ + x₂, by rw [map_add, hx₁, hx₂]⟩

/-- Characterization of linear bijections on `posVecSet B` via invertible operators whose
forward and inverse maps preserve `posVecSet B` (`main.tex:388-392`). -/
theorem set_bijOn_posVecSet_iff_linearEquiv_mapsTo (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (hB : B.IsSymm)
    (hpos : (posVecSet B).Nonempty) (T : H →ₗ[ℂ] H) :
    Set.BijOn T (posVecSet B) (posVecSet B) ↔
      ∃ e : H ≃ₗ[ℂ] H, (e : H →ₗ[ℂ] H) = T ∧
        Set.MapsTo e (posVecSet B) (posVecSet B) ∧
        Set.MapsTo e.symm (posVecSet B) (posVecSet B) := by
  constructor
  · intro hTbij
    let e := LinearEquiv.ofBijective T (linearMap_bijective_of_bijOn_posVecSet B hB hpos hTbij)
    refine ⟨e, rfl, hTbij.mapsTo, fun y hy ↦ ?_⟩
    obtain ⟨x, hx, hTx⟩ := hTbij.surjOn hy; change e x = y at hTx; rwa [← hTx, e.symm_apply_apply]
  · rintro ⟨e, rfl, he, he_symm⟩
    exact ⟨he, e.injective.injOn, fun y hy ↦ ⟨e.symm y, he_symm hy, e.apply_symm_apply y⟩⟩

private theorem quad_root_proportionality (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (hB : B.IsSymm)
    {L : H →ₗ[ℂ] H} (hLpos : ∀ x : H, L x ∈ posVecSet B ↔ x ∈ posVecSet B)
    {u v : H} (hu : u ∈ posVecSet B) (hv : v ∈ negVecSet B) :
    (B (L u) (L u)).re / (B u u).re = (B (L v) (L v)).re / (B v v).re ∧
      (B (L u) (L v)).re = ((B (L u) (L u)).re / (B u u).re) * (B u v).re ∧
      L v ∈ negVecSet B := by
  let a := (B u u).re; let b := (B u v).re; let c := (B v v).re
  have ha : 0 < a := (mem_posVecSet_iff B).mp hu; have hc : c < 0 := (mem_negVecSet_iff B).mp hv
  let disc := b ^ 2 - a * c; have hdisc : 0 < disc := by nlinarith [sq_nonneg b]
  let r := Real.sqrt disc; have hr_sq : r ^ 2 = disc := Real.sq_sqrt hdisc.le
  have hr_abs : |b| < r := by
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hdisc
    have hlt : b ^ 2 < r ^ 2 := by rw [hr_sq]; nlinarith
    rw [← sq_abs b] at hlt; nlinarith [abs_nonneg b]
  let t₁ := (-b + r) / c; let t₂ := (-b - r) / c
  have ht₁ : t₁ < 0 := div_neg_of_pos_of_neg (by linarith [abs_lt.mp hr_abs]) hc
  have ht₂ : 0 < t₂ := div_pos_of_neg_of_neg (by linarith [abs_lt.mp hr_abs]) hc
  let P : ℝ → ℝ := fun t ↦ (B (u + (t : ℂ) • v) (u + (t : ℂ) • v)).re
  have hP_eq : ∀ t : ℝ, P t = a + 2 * b * t + c * t ^ 2 := re_herm_add_real_smul B hB u v
  have hP_fac : ∀ t : ℝ, P t = c * (t - t₁) * (t - t₂) := fun t ↦ by
    rw [hP_eq t]; dsimp [t₁, t₂]; field_simp [hc.ne]
    have hca : c * a = b ^ 2 - r ^ 2 := by rw [hr_sq]; dsimp [disc]; ring
    linear_combination hca
  have hP_pos : ∀ t : ℝ, 0 < P t ↔ t ∈ Set.Ioo t₁ t₂ := fun t ↦ by
    rw [hP_fac t, Set.mem_Ioo]
    refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
    · rcases mul_neg_iff.mp (show (t - t₁) * (t - t₂) < 0 by nlinarith) with h1 | h2
      · exact ⟨by linarith, by linarith⟩
      · exfalso; linarith
    · have hneg : (t - t₁) * (t - t₂) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
      nlinarith
  let A := (B (L u) (L u)).re; let B' := (B (L u) (L v)).re; let C := (B (L v) (L v)).re
  let Q : ℝ → ℝ := fun t ↦ (B (L u + (t : ℂ) • L v) (L u + (t : ℂ) • L v)).re
  have hQ_eq : ∀ t : ℝ, Q t = A + 2 * B' * t + C * t ^ 2 := re_herm_add_real_smul B hB _ _
  have hQ_pos : ∀ t : ℝ, 0 < Q t ↔ t ∈ Set.Ioo t₁ t₂ := fun t ↦ by
    have hLuv : L u + (t : ℂ) • L v = L (u + (t : ℂ) • v) := by rw [map_add, map_smul]
    calc 0 < Q t ↔ L (u + (t : ℂ) • v) ∈ posVecSet B := by rw [← hLuv, ← mem_posVecSet_iff B]
      _ ↔ u + (t : ℂ) • v ∈ posVecSet B := hLpos _
      _ ↔ t ∈ Set.Ioo t₁ t₂ := (mem_posVecSet_iff B).trans (hP_pos t)
  have hQ0 : 0 < Q 0 := (hQ_pos 0).mpr ⟨ht₁, ht₂⟩
  have hQt₁_le : Q t₁ ≤ 0 := not_lt.mp fun h ↦ ((hQ_pos t₁).mp h).1.ne rfl
  have hQt₂_le : Q t₂ ≤ 0 := not_lt.mp fun h ↦ ((hQ_pos t₂).mp h).2.ne rfl
  have hgap : 0 < t₂ - t₁ := by linarith
  have hC_neg : C < 0 := by
    have hcomb : (t₂ / (t₂ - t₁)) * Q t₁ + ((-t₁) / (t₂ - t₁)) * Q t₂ =
        Q 0 + C * (-t₁ * t₂) := by rw [hQ_eq t₁, hQ_eq t₂, hQ_eq 0]; field_simp [hgap.ne']; ring
    have h1 := mul_nonpos_of_nonneg_of_nonpos (div_pos ht₂ hgap).le hQt₁_le
    have h2 := mul_nonpos_of_nonneg_of_nonpos (div_pos (neg_pos.mpr ht₁) hgap).le hQt₂_le
    have hprod : 0 < -t₁ * t₂ := mul_pos (neg_pos.mpr ht₁) ht₂; nlinarith
  have hQ_cont : Continuous Q := by
    rw [show Q = fun t ↦ A + 2 * B' * t + C * t ^ 2 from funext hQ_eq]; fun_prop
  have hQt₁ : Q t₁ = 0 := by
    by_contra hne
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc ht₁.le hQ_cont.continuousOn
      ⟨(lt_of_le_of_ne hQt₁_le hne).le, hQ0.le⟩
    linarith [(hQ_pos s).mpr ⟨lt_of_le_of_ne hs.1 fun h ↦ hne (h ▸ hs0),
      (lt_of_le_of_ne hs.2 fun h ↦ hQ0.ne' (h ▸ hs0)).trans ht₂⟩]
  have hQt₂ : Q t₂ = 0 := by
    by_contra hne
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht₂.le hQ_cont.continuousOn
      ⟨(lt_of_le_of_ne hQt₂_le hne).le, hQ0.le⟩
    linarith [(hQ_pos s).mpr ⟨ht₁.trans (lt_of_le_of_ne hs.1 fun h ↦ hQ0.ne' (h.symm ▸ hs0)),
      lt_of_le_of_ne hs.2 fun h ↦ hne (h.symm ▸ hs0)⟩]
  let α := C / c; have hCα : C = α * c := by dsimp [α]; field_simp [hc.ne]
  have hR : ∀ {t : ℝ}, Q t = 0 → P t = 0 → (2 * B' - α * (2 * b)) * t + (A - α * a) = 0 := by
    intro t hQt hPt
    have h := congrArg₂ (· - α * ·) hQt hPt; rw [hQ_eq, hP_eq, hCα] at h
    linear_combination h
  have hR₁ := hR hQt₁ (by rw [hP_fac t₁]; ring); have hR₂ := hR hQt₂ (by rw [hP_fac t₂]; ring)
  have hB' : B' = α * b := by
    linarith [(mul_eq_zero.mp (show (2 * B' - α * (2 * b)) * (t₂ - t₁) = 0 by
      linarith)).resolve_right hgap.ne']
  have hA : A = α * a := by
    rw [show 2 * B' - α * (2 * b) = 0 by linarith, zero_mul, zero_add] at hR₁; linarith
  exact ⟨by change A / a = C / c; rw [hA, mul_div_cancel_right₀ _ ha.ne'],
    by change B' = (A / a) * b; rw [hA, mul_div_cancel_right₀ _ ha.ne', hB'],
    (mem_negVecSet_iff B).mpr hC_neg⟩

section Ups30

variable (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (hB : B.IsSymm) (hind : IsIndefiniteForm B)
  {W : H → H} (hWlin : IsLinearOnPos B W)
  (hWbij : Set.BijOn W (posVecSet B) (posVecSet B))

include hB hind hWlin hWbij

/-- The linear extension of a bijection on `posVecSet B` is bijective on `H`. -/
theorem ups30_bijective :
    Function.Bijective (linearExtOfPos B hB (isIndefiniteForm_iff.mp hind).1 W hWlin) :=
  linearMap_bijective_of_bijOn_posVecSet B hB (isIndefiniteForm_iff.mp hind).1
    (hWbij.congr fun _ hf ↦
      (linearExtOfPos_apply_mem B hB (isIndefiniteForm_iff.mp hind).1 hWlin hf).symm)

private theorem ups30_ratio_eq_const :
    ∃ θ : ℝ, 0 < θ ∧ (∀ u ∈ posVecSet B, (B (W u) (W u)).re / (B u u).re = θ) ∧
      ∀ f : H, B (linearExtOfPos B hB (isIndefiniteForm_iff.mp hind).1 W hWlin f)
          (linearExtOfPos B hB (isIndefiniteForm_iff.mp hind).1 W hWlin f) =
        ((θ : ℝ) : ℂ) * B f f := by
  let T := linearExtOfPos B hB (isIndefiniteForm_iff.mp hind).1 W hWlin
  have hTbij : Set.BijOn T (posVecSet B) (posVecSet B) := hWbij.congr fun _ hf ↦
    (linearExtOfPos_apply_mem B hB (isIndefiniteForm_iff.mp hind).1 hWlin hf).symm
  have hbij := linearMap_bijective_of_bijOn_posVecSet B hB (isIndefiniteForm_iff.mp hind).1 hTbij
  let e := LinearEquiv.ofBijective T hbij
  have he_iff : ∀ x : H, T x ∈ posVecSet B ↔ x ∈ posVecSet B := fun x ↦
    ⟨fun hTx ↦ let ⟨_, hy, hyT⟩ := hTbij.surjOn hTx; hbij.injective hyT ▸ hy, (hTbij.mapsTo ·)⟩
  have he_symm_iff : ∀ x : H, (e.symm : H →ₗ[ℂ] H) x ∈ posVecSet B ↔ x ∈ posVecSet B := fun x ↦
    by change e.symm x ∈ posVecSet B ↔ x ∈ posVecSet B
       rw [← he_iff (e.symm x), show T (e.symm x) = x from e.apply_symm_apply x]
  obtain ⟨u₀, hu₀⟩ := (isIndefiniteForm_iff.mp hind).1
  obtain ⟨v₀, hv₀⟩ := (isIndefiniteForm_iff.mp hind).2
  let θ := (B (T u₀) (T u₀)).re / (B u₀ u₀).re
  have hθ_pos : 0 < θ :=
    div_pos ((mem_posVecSet_iff B).mp (hTbij.mapsTo hu₀)) ((mem_posVecSet_iff B).mp hu₀)
  have hv₀_r := (quad_root_proportionality B hB he_iff hu₀ hv₀).1.symm
  have hu_all : ∀ u ∈ posVecSet B, (B (T u) (T u)).re / (B u u).re = θ := fun u hu ↦
    (quad_root_proportionality B hB he_iff hu hv₀).1.trans hv₀_r
  have hv_all : ∀ v ∈ negVecSet B, (B (T v) (T v)).re / (B v v).re = θ := fun v hv ↦
    (quad_root_proportionality B hB he_iff hu₀ hv).1.symm
  have hTsymm_neg : ∀ v ∈ negVecSet B, (e.symm : H →ₗ[ℂ] H) v ∈ negVecSet B := fun v hv ↦
    (quad_root_proportionality B hB he_symm_iff hu₀ hv).2.2
  refine ⟨θ, hθ_pos, fun u hu ↦ ?_, fun f ↦ ?_⟩
  · rw [← linearExtOfPos_apply_mem B hB (isIndefiniteForm_iff.mp hind).1 hWlin hu]
    exact hu_all u hu
  · rw [← ofReal_re_herm_self B hB (T f), ← ofReal_re_herm_self B hB f]
    have hre : (B (T f) (T f)).re = θ * (B f f).re := by
      rcases lt_trichotomy (B f f).re 0 with hfneg | hf0 | hfpos
      · exact (div_eq_iff hfneg.ne).mp (hv_all f ((mem_negVecSet_iff B).mpr hfneg))
      · have h1 : ¬ 0 < (B (T f) (T f)).re := fun h ↦ by
          linarith [(mem_posVecSet_iff B).mp ((he_iff f).mp ((mem_posVecSet_iff B).mpr h))]
        have h2 : ¬ (B (T f) (T f)).re < 0 := fun h ↦ by
          have hfneg : f ∈ negVecSet B := by
            rw [← e.symm_apply_apply f]; exact hTsymm_neg (T f) ((mem_negVecSet_iff B).mpr h)
          linarith [(mem_negVecSet_iff B).mp hfneg]
        rw [hf0, mul_zero]; linarith
      · exact (div_eq_iff hfpos.ne').mp (hu_all f ((mem_posVecSet_iff B).mpr hfpos))
    rw [hre]; push_cast; rfl

/-- Every ratio `(B (W f) (W f)).re / (B f f).re` on `posVecSet B` equals `posScale B W`. -/
theorem ups30_ratio_eq_posScale :
    ∀ f ∈ posVecSet B, (B (W f) (W f)).re / (B f f).re = posScale B W := by
  obtain ⟨θ, _, hθ, _⟩ := ups30_ratio_eq_const B hB hind hWlin hWbij
  obtain ⟨u₀, hu₀⟩ := (isIndefiniteForm_iff.mp hind).1
  have himg : posRatioSet B W = {θ} := by
    ext r; rw [mem_posRatioSet_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨f, hf, hr⟩ ↦ hr ▸ hθ f hf, fun hr ↦ ⟨u₀, hu₀, (hθ u₀ hu₀).trans hr.symm⟩⟩
  intro f hf; rw [posScale_def, himg, csInf_singleton, hθ f hf]

/-- The scaling factor `posScale B W` is strictly positive. -/
theorem ups30_posScale_pos : 0 < posScale B W := by
  obtain ⟨u₀, hu₀⟩ := (isIndefiniteForm_iff.mp hind).1
  rw [← ups30_ratio_eq_posScale B hB hind hWlin hWbij u₀ hu₀]
  exact div_pos ((mem_posVecSet_iff B).mp (hWbij.mapsTo hu₀)) ((mem_posVecSet_iff B).mp hu₀)

/-- Theorem `ups30` (`main.tex:370-386`): a map linear on `posVecSet B` and bijecting
`posVecSet B` onto itself extends to a bijective operator scaling `B` by `posScale B W > 0`
(non-degeneracy of `main.tex:281` holds in applications and is not required algebraically). -/
theorem ups30_form_eq :
    ∀ f g : H, B (linearExtOfPos B hB (isIndefiniteForm_iff.mp hind).1 W hWlin f)
        (linearExtOfPos B hB (isIndefiniteForm_iff.mp hind).1 W hWlin g) =
      ((posScale B W : ℝ) : ℂ) * B f g := by
  let T := linearExtOfPos B hB (isIndefiniteForm_iff.mp hind).1 W hWlin
  obtain ⟨θ, _, hθu, hθform⟩ := ups30_ratio_eq_const B hB hind hWlin hWbij
  obtain ⟨u₀, hu₀⟩ := (isIndefiniteForm_iff.mp hind).1
  rw [show posScale B W = θ from
    (ups30_ratio_eq_posScale B hB hind hWlin hWbij u₀ hu₀).symm.trans (hθu u₀ hu₀)]
  have hre : ∀ x y : H, (B (T x) (T y)).re = θ * (B x y).re := fun x y ↦ by
    have h1 := congrArg Complex.re (hθform (x + y))
    have h2 := congrArg Complex.re (hθform x); have h3 := congrArg Complex.re (hθform y)
    change ((B (T (x + y))) (T (x + y))).re = _ at h1
    change ((B (T x)) (T x)).re = _ at h2; change ((B (T y)) (T y)).re = _ at h3
    rw [map_add] at h1; simp only [Complex.re_ofReal_mul] at h1 h2 h3
    rw [re_herm_add_self B hB (T x) (T y), re_herm_add_self B hB x y] at h1; linarith
  intro f g; change B (T f) (T g) = ((θ : ℝ) : ℂ) * B f g
  apply Complex.ext
  · rw [Complex.re_ofReal_mul]; exact hre f g
  · have hiy := hre f (Complex.I • g)
    rw [map_smul, herm_smul_right, herm_smul_right, Complex.I_mul_re, Complex.I_mul_re] at hiy
    rw [Complex.im_ofReal_mul]; linarith

/-- The linear extension `T` also maps `negVecSet B` bijectively onto itself. -/
theorem ups30_bijOn_negVecSet :
    Set.BijOn (linearExtOfPos B hB (isIndefiniteForm_iff.mp hind).1 W hWlin)
      (negVecSet B) (negVecSet B) := by
  let T := linearExtOfPos B hB (isIndefiniteForm_iff.mp hind).1 W hWlin
  have hbij := ups30_bijective B hB hind hWlin hWbij
  have hform := ups30_form_eq B hB hind hWlin hWbij
  have hpos := ups30_posScale_pos B hB hind hWlin hWbij
  have hiff : ∀ x : H, T x ∈ negVecSet B ↔ x ∈ negVecSet B := fun x ↦ by
    rw [mem_negVecSet_iff, mem_negVecSet_iff, hform x x, Complex.re_ofReal_mul]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hpos h⟩
  refine ⟨fun x hx ↦ (hiff x).mpr hx, hbij.injective.injOn, fun y hy ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hbij.surjective y; exact ⟨x, (hiff x).mp hy, rfl⟩

/-- Rescaling `T` by `(Real.sqrt (posScale B W))⁻¹` yields a `B`-unitary operator. -/
theorem ups30_isFormUnitary_rescaled :
    IsFormUnitary B ((((Real.sqrt (posScale B W))⁻¹ : ℝ) : ℂ) •
      linearExtOfPos B hB (isIndefiniteForm_iff.mp hind).1 W hWlin) := by
  let T := linearExtOfPos B hB (isIndefiniteForm_iff.mp hind).1 W hWlin
  let θ := posScale B W; have hθ : 0 < θ := ups30_posScale_pos B hB hind hWlin hWbij
  let s := (Real.sqrt θ)⁻¹
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr hθ).ne')
  have hTbij := ups30_bijective B hB hind hWlin hWbij
  have hform := ups30_form_eq B hB hind hWlin hWbij
  rw [isFormUnitary_iff]
  refine ⟨⟨fun _ _ hxy ↦ hTbij.injective (smul_right_injective H hs_ne hxy), fun y ↦ ?_⟩,
    fun f g ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hTbij.surjective ((s⁻¹ : ℂ) • y)
    exact ⟨x, by change (s : ℂ) • T x = y; rw [hx, smul_smul, mul_inv_cancel₀ hs_ne, one_smul]⟩
  · change B ((s : ℂ) • T f) ((s : ℂ) • T g) = B f g
    rw [herm_smul_left, herm_smul_right, Complex.conj_ofReal, hform f g]
    have hs2 : ((s : ℂ) * (s : ℂ)) * ((θ : ℝ) : ℂ) = 1 := by
      norm_cast; dsimp [s]; rw [← mul_inv, Real.mul_self_sqrt hθ.le, inv_mul_cancel₀ hθ.ne']
    linear_combination (B f g) * hs2

end Ups30

end Proportionality

section DiagonalCriteria

variable {H : Type*} [AddCommGroup H] [Module ℂ H]

private theorem diag_form_re (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) {f : ℕ → H}
    (horth : ∀ n m : ℕ, n ≠ m → B (f n) (f m) = 0) (s : Finset ℕ) (c : ℕ → ℂ) :
    (B (∑ n ∈ s, c n • f n) (∑ n ∈ s, c n • f n)).re =
      ∑ n ∈ s, ‖c n‖ ^ 2 * (B (f n) (f n)).re := by
  rw [map_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [map_sum, LinearMap.sum_apply, Complex.re_sum, Finset.sum_eq_single j]
  · rw [herm_smul_left, herm_smul_right, ← mul_assoc, conj_mul_self_ofReal, Complex.re_ofReal_mul]
  · intro i _ hij
    rw [herm_smul_left, herm_smul_right, horth i j hij, mul_zero, mul_zero, Complex.zero_re]
  · exact fun hj' ↦ False.elim (hj' hj)

/-- An orthogonal spanning sequence `{f n}` with `|(B (f n) (f n)).re| = 1` forces `B` to be
non-degenerate. -/
theorem isNondegenerateForm_of_orthogonal_span (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ)
    {f : ℕ → H} (horth : ∀ n m : ℕ, n ≠ m → B (f n) (f m) = 0)
    (hnorm : ∀ n : ℕ, |(B (f n) (f n)).re| = 1)
    (hspan : Submodule.span ℂ (Set.range f) = ⊤) : IsNondegenerateForm B := by
  rw [isNondegenerateForm_def]; intro x hx
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (hspan ▸ Submodule.mem_top : x ∈ Submodule.span ℂ (Set.range f))
  rw [← hc, Finsupp.sum]; refine Finset.sum_eq_zero fun n hn ↦ ?_
  have h0 := hx (f n)
  rw [← hc, Finsupp.sum, map_sum, LinearMap.sum_apply, Finset.sum_eq_single n] at h0
  · rw [herm_smul_left] at h0
    have hBne : B (f n) (f n) ≠ 0 := fun hB0 ↦ by
      have h1 := hnorm n; rw [hB0, Complex.zero_re, abs_zero] at h1; norm_num at h1
    rw [show c n = 0 by simpa using (mul_eq_zero.mp h0).resolve_right hBne, zero_smul]
  · intro m _ hmn; rw [herm_smul_left, horth m n hmn, mul_zero]
  · exact fun hn' ↦ False.elim (hn' hn)

/-- Under indefiniteness, an orthogonal spanning sequence with `|(B (f n) (f n)).re| = 1`
contains both a `+1`-norm vector and a `-1`-norm vector. -/
theorem exists_pos_and_neg_of_orthogonal_span (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ)
    (hind : IsIndefiniteForm B) {f : ℕ → H}
    (horth : ∀ n m : ℕ, n ≠ m → B (f n) (f m) = 0)
    (hnorm : ∀ n : ℕ, |(B (f n) (f n)).re| = 1)
    (hspan : Submodule.span ℂ (Set.range f) = ⊤) :
    (∃ n : ℕ, (B (f n) (f n)).re = 1) ∧ (∃ m : ℕ, (B (f m) (f m)).re = -1) := by
  have hpm : ∀ n : ℕ, (B (f n) (f n)).re = 1 ∨ (B (f n) (f n)).re = -1 :=
    fun n ↦ (abs_eq (zero_le_one' ℝ)).mp (hnorm n)
  have hdiag : ∀ u : H, ∃ c : ℕ →₀ ℂ,
      (B u u).re = ∑ n ∈ c.support, ‖c n‖ ^ 2 * (B (f n) (f n)).re := fun u ↦ by
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
      (hspan ▸ Submodule.mem_top : u ∈ Submodule.span ℂ (Set.range f))
    exact ⟨c, by rw [← hc, Finsupp.sum, diag_form_re B horth c.support c]⟩
  constructor
  · by_contra hno; push Not at hno; obtain ⟨u, hu⟩ := (isIndefiniteForm_iff.mp hind).1
    obtain ⟨c, hcu⟩ := hdiag u; have hu_re := (mem_posVecSet_iff B).mp hu
    have hle : ∑ n ∈ c.support, ‖c n‖ ^ 2 * (B (f n) (f n)).re ≤ 0 :=
      Finset.sum_nonpos fun n _ ↦ by
        rw [(hpm n).resolve_left (hno n)]; nlinarith [sq_nonneg ‖c n‖]
    linarith
  · by_contra hno; push Not at hno; obtain ⟨v, hv⟩ := (isIndefiniteForm_iff.mp hind).2
    obtain ⟨c, hcv⟩ := hdiag v; have hv_re := (mem_negVecSet_iff B).mp hv
    have hge : 0 ≤ ∑ n ∈ c.support, ‖c n‖ ^ 2 * (B (f n) (f n)).re :=
      Finset.sum_nonneg fun n _ ↦ by
        rw [(hpm n).resolve_right (hno n)]; nlinarith [sq_nonneg ‖c n‖]
    linarith

private theorem linearIndependent_of_orthogonal_norm (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ)
    {f : ℕ → H} (horth : ∀ n m : ℕ, n ≠ m → B (f n) (f m) = 0)
    (hnorm : ∀ n : ℕ, |(B (f n) (f n)).re| = 1) : LinearIndependent ℂ f := by
  rw [linearIndependent_iff']; intro s c hsum n hn
  have h0 : B (∑ m ∈ s, c m • f m) (f n) = 0 := by rw [hsum, map_zero, LinearMap.zero_apply]
  rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single n] at h0
  · rw [herm_smul_left] at h0
    have hBne : B (f n) (f n) ≠ 0 := fun hB0 ↦ by
      have h1 := hnorm n; rw [hB0, Complex.zero_re, abs_zero] at h1; norm_num at h1
    simpa using (mul_eq_zero.mp h0).resolve_right hBne
  · intro m _ hmn; rw [herm_smul_left, horth m n hmn, mul_zero]
  · exact fun hn' ↦ False.elim (hn' hn)

/-- Proposition `uf46` (`main.tex:425-458`): a diagonal operator on a `B`-orthogonal spanning
sequence with nonzero eigenvalues bijects `posVecSet B` onto itself iff `‖μ n‖ = c > 0`. -/
theorem bijOn_posVecSet_iff_norm_const_of_orthogonal_span (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ)
    (hB : B.IsSymm) (hind : IsIndefiniteForm B) {f : ℕ → H}
    (horth : ∀ n m : ℕ, n ≠ m → B (f n) (f m) = 0)
    (hnorm : ∀ n : ℕ, |(B (f n) (f n)).re| = 1)
    (hspan : Submodule.span ℂ (Set.range f) = ⊤)
    (W : H →ₗ[ℂ] H) (μ : ℕ → ℂ) (hW : ∀ n : ℕ, W (f n) = μ n • f n)
    (hμ : ∀ n : ℕ, μ n ≠ 0) :
    Set.BijOn W (posVecSet B) (posVecSet B) ↔ ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ‖μ n‖ = c := by
  constructor
  · intro hWbij
    have hWlin : IsLinearOnPos B W :=
      isLinearOnPos_iff.mpr ⟨fun c _ x _ ↦ map_smul W c x, fun x _ y _ _ ↦ map_add W x y⟩
    have hExt : linearExtOfPos B hB (isIndefiniteForm_iff.mp hind).1 W hWlin = W :=
      linearMap_eq_of_eqOn_posVecSet B hB (isIndefiniteForm_iff.mp hind).1 fun x hx ↦
        linearExtOfPos_apply_mem B hB (isIndefiniteForm_iff.mp hind).1 hWlin hx
    have hform := ups30_form_eq B hB hind hWlin hWbij; rw [hExt] at hform
    refine ⟨Real.sqrt (posScale B W),
      Real.sqrt_pos.mpr (ups30_posScale_pos B hB hind hWlin hWbij), fun n ↦ ?_⟩
    have hfn := congrArg Complex.re (hform (f n) (f n))
    rw [hW n, re_herm_smul_self B hB, Complex.re_ofReal_mul] at hfn
    have hBne : (B (f n) (f n)).re ≠ 0 := fun h0 ↦ by
      have h1 := hnorm n; rw [h0, abs_zero] at h1; norm_num at h1
    rw [← mul_right_cancel₀ hBne hfn, Real.sqrt_sq (norm_nonneg _)]
  · rintro ⟨c, hcpos, hc⟩
    have hsp : ∀ g : H, ∃ a : ℕ →₀ ℂ, g = ∑ n ∈ a.support, a n • f n := fun g ↦ by
      obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
        (hspan ▸ Submodule.mem_top : g ∈ Submodule.span ℂ (Set.range f))
      exact ⟨a, ha.symm⟩
    have hWg_eq : ∀ a : ℕ →₀ ℂ,
        W (∑ n ∈ a.support, a n • f n) = ∑ n ∈ a.support, (a n * μ n) • f n := fun a ↦ by
      rw [map_sum]; exact Finset.sum_congr rfl fun n _ ↦ by rw [map_smul, hW n, smul_smul]
    have hform : ∀ g : H, (B (W g) (W g)).re = c ^ 2 * (B g g).re := fun g ↦ by
      obtain ⟨a, rfl⟩ := hsp g
      rw [hWg_eq, diag_form_re B horth, diag_form_re B horth, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [norm_mul, hc n, mul_pow]; ring
    have hbij : Function.Bijective W := ⟨by
        rw [injective_iff_map_eq_zero]; intro g hg; obtain ⟨a, rfl⟩ := hsp g
        have hsum0 : ∑ n ∈ a.support, (a n * μ n) • f n = 0 := by rw [← hWg_eq, hg]
        have hli := linearIndependent_iff'.mp
          (linearIndependent_of_orthogonal_norm B horth hnorm) a.support (fun n ↦ a n * μ n) hsum0
        exact Finset.sum_eq_zero fun n hn ↦ by
          rw [(mul_eq_zero.mp (hli n hn)).resolve_right (hμ n), zero_smul],
      fun y ↦ by
        obtain ⟨a, rfl⟩ := hsp y; refine ⟨∑ n ∈ a.support, (a n / μ n) • f n, ?_⟩
        rw [map_sum]; exact Finset.sum_congr rfl fun n _ ↦ by
          rw [map_smul, hW n, smul_smul, div_mul_cancel₀ _ (hμ n)]⟩
    have hiff : ∀ g : H, W g ∈ posVecSet B ↔ g ∈ posVecSet B := fun g ↦ by
      rw [mem_posVecSet_iff, mem_posVecSet_iff, hform g]
      exact ⟨fun h ↦ by nlinarith [sq_pos_of_pos hcpos], fun h ↦ mul_pos (sq_pos_of_pos hcpos) h⟩
    refine ⟨fun g hg ↦ (hiff g).mpr hg, hbij.injective.injOn, fun y hy ↦ ?_⟩
    obtain ⟨g, rfl⟩ := hbij.surjective y; exact ⟨g, (hiff g).mp hy, rfl⟩

/-- Standard positive-definite sesquilinear form on `ℕ →₀ ℂ`. -/
def definiteSeqForm : (ℕ →₀ ℂ) →ₗ⋆[ℂ] (ℕ →₀ ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun g h ↦ g.sum fun n a ↦ starRingEnd ℂ a * h n)
    (fun _ _ _ ↦ by
      rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [map_add, add_mul])])
    (fun c _ h ↦ by
      rw [Finsupp.sum_smul_index' (fun _ ↦ by simp), smul_eq_mul, Finsupp.mul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by dsimp only; rw [smul_eq_mul, map_mul, mul_assoc])
    (fun _ _ _ ↦ by
      simp only [Finsupp.coe_add, Pi.add_apply, mul_add]; exact Finset.sum_add_distrib)
    (fun _ _ _ ↦ by
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finsupp.sum,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by ring)

@[simp]
theorem definiteSeqForm_apply (g h : ℕ →₀ ℂ) :
    definiteSeqForm g h = g.sum fun n a ↦ starRingEnd ℂ a * h n := by rw [definiteSeqForm]; rfl

theorem definiteSeqForm_isSymm : definiteSeqForm.IsSymm := ⟨fun g h ↦ by
  simp only [definiteSeqForm_apply, Finsupp.sum, map_sum]
  have hL : ∑ n ∈ g.support, starRingEnd ℂ (starRingEnd ℂ (g n) * h n) =
      ∑ n ∈ g.support ∪ h.support, g n * starRingEnd ℂ (h n) :=
    Finset.sum_subset Finset.subset_union_left (fun _ _ hn ↦ by
      simp [Finsupp.notMem_support_iff.mp hn]) |>.trans
      (Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm])
  have hR : ∑ n ∈ h.support, starRingEnd ℂ (h n) * g n =
      ∑ n ∈ g.support ∪ h.support, g n * starRingEnd ℂ (h n) :=
    Finset.sum_subset Finset.subset_union_right (fun _ _ hn ↦ by
      simp [Finsupp.notMem_support_iff.mp hn]) |>.trans
      (Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [hL, hR]⟩

theorem posVecSet_definiteSeqForm : posVecSet definiteSeqForm = {g : ℕ →₀ ℂ | g ≠ 0} := by
  ext g
  rw [mem_posVecSet_iff, Set.mem_ofPred_eq, definiteSeqForm_apply, Finsupp.sum, Complex.re_sum,
    Finset.sum_congr rfl fun n _ ↦ by rw [conj_mul_self_ofReal, Complex.ofReal_re]]
  refine ⟨fun hpos h0 ↦ by subst h0; simp at hpos, fun hne ↦ ?_⟩
  obtain ⟨n, hn⟩ := Finsupp.support_nonempty_iff.mpr hne
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨n, hn, sq_pos_of_pos (norm_pos_iff.mpr (Finsupp.mem_support_iff.mp hn))⟩

theorem definiteSeqForm_not_isIndefiniteForm : ¬ IsIndefiniteForm definiteSeqForm := by
  intro hind; obtain ⟨v, hv⟩ := (isIndefiniteForm_iff.mp hind).2
  rw [mem_negVecSet_iff, definiteSeqForm_apply, Finsupp.sum, Complex.re_sum] at hv
  have hnonneg : 0 ≤ ∑ n ∈ v.support, (starRingEnd ℂ (v n) * v n).re :=
    Finset.sum_nonneg fun n _ ↦ by rw [conj_mul_self_ofReal, Complex.ofReal_re]; exact sq_nonneg _
  linarith

private def seqEigen (n : ℕ) : ℂ := ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ)

private theorem seqEigen_pos_re (n : ℕ) : 0 < (1 - 1 / ((n : ℝ) + 2) : ℝ) := by
  linarith [one_div_le_one_div_of_le (by norm_num)
    (show (2 : ℝ) ≤ (n : ℝ) + 2 by linarith [Nat.cast_nonneg (α := ℝ) n])]

private theorem seqEigen_ne_zero (n : ℕ) : seqEigen n ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (seqEigen_pos_re n).ne'

/-- Diagonal multiplication operator `V (single n 1) = (1 - 1 / (n + 2)) • single n 1`. -/
def definiteSeqOp : (ℕ →₀ ℂ) →ₗ[ℂ] (ℕ →₀ ℂ) where
  toFun g := ⟨g.support, fun n ↦ seqEigen n * g n, fun n ↦ by simp [seqEigen_ne_zero n]⟩
  map_add' _ _ := by ext n; simp [mul_add]
  map_smul' c g := by
    ext n; simp only [Finsupp.coe_mk, RingHom.id_apply, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul]; ring

/-- Counterexample showing `uf46` fails without indefiniteness (`main.tex:459-460`). -/
theorem definite_counterexample_uf46 :
    ∃ (B : (ℕ →₀ ℂ) →ₗ⋆[ℂ] (ℕ →₀ ℂ) →ₗ[ℂ] ℂ) (f : ℕ → (ℕ →₀ ℂ)) (γ : ℕ → ℂ)
      (V : (ℕ →₀ ℂ) →ₗ[ℂ] (ℕ →₀ ℂ)),
      B.IsSymm ∧ ¬ IsIndefiniteForm B ∧ (∀ n m : ℕ, n ≠ m → B (f n) (f m) = 0) ∧
      (∀ n : ℕ, |(B (f n) (f n)).re| = 1) ∧ Submodule.span ℂ (Set.range f) = ⊤ ∧
      (∀ n : ℕ, V (f n) = γ n • f n) ∧ (∀ n : ℕ, γ n ≠ 0) ∧
      Set.BijOn V (posVecSet B) (posVecSet B) ∧
      StrictMono (fun n ↦ ‖γ n‖) ∧ ¬ (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ‖γ n‖ = c) := by
  let f : ℕ → (ℕ →₀ ℂ) := fun n ↦ Finsupp.single n 1
  refine ⟨definiteSeqForm, f, seqEigen, definiteSeqOp, definiteSeqForm_isSymm,
    definiteSeqForm_not_isIndefiniteForm,
    fun n m hnm ↦ by simp [f, definiteSeqForm_apply, Finsupp.single_apply, hnm.symm],
    fun n ↦ by simp [f, definiteSeqForm_apply], ?_, ?_, seqEigen_ne_zero, ?_, ?_, ?_⟩
  · rw [eq_top_iff]; intro g _; rw [← Finsupp.sum_single g, Finsupp.sum]
    refine Submodule.sum_mem _ fun n _ ↦ ?_
    rw [show Finsupp.single n (g n) = g n • Finsupp.single n (1 : ℂ) by
      simp [Finsupp.smul_single]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
  · intro n; ext m; by_cases h : n = m <;> simp [f, definiteSeqOp, Finsupp.single_apply, h]
  · rw [posVecSet_definiteSeqForm]
    have hV_bij : Function.Bijective definiteSeqOp := ⟨by
        rw [injective_iff_map_eq_zero]; intro g hg; ext n
        exact (mul_eq_zero.mp (congrArg (fun z : ℕ →₀ ℂ ↦ z n) hg)).resolve_left
          (seqEigen_ne_zero n),
      fun y ↦ ⟨⟨y.support, fun n ↦ (seqEigen n)⁻¹ * y n, fun n ↦ by simp [seqEigen_ne_zero n]⟩,
        by ext n; change seqEigen n * ((seqEigen n)⁻¹ * y n) = y n
           rw [← mul_assoc, mul_inv_cancel₀ (seqEigen_ne_zero n), one_mul]⟩⟩
    refine ⟨fun g hg h0 ↦ hg (hV_bij.injective (h0.trans (map_zero definiteSeqOp).symm)),
      hV_bij.injective.injOn, fun y hy ↦ ?_⟩
    obtain ⟨g, hg⟩ := hV_bij.surjective y
    exact ⟨g, fun hg0 ↦ hy (by rw [← hg, hg0, map_zero]), hg⟩
  · intro m n hmn; dsimp only [seqEigen]
    rw [Complex.norm_of_nonneg (seqEigen_pos_re m).le,
      Complex.norm_of_nonneg (seqEigen_pos_re n).le]
    linarith [one_div_lt_one_div_of_lt (by positivity : (0 : ℝ) < (m : ℝ) + 2)
      (show (m : ℝ) + 2 < (n : ℝ) + 2 by exact_mod_cast Nat.add_lt_add_right hmn 2)]
  · rintro ⟨c, _, hc⟩; have h01 := (hc 0).trans (hc 1).symm; dsimp [seqEigen] at h01
    rw [Complex.norm_of_nonneg (seqEigen_pos_re 0).le,
      Complex.norm_of_nonneg (seqEigen_pos_re 1).le] at h01; norm_num at h01

end DiagonalCriteria

section SemigroupAndGroup

variable {H : Type*} [AddCommGroup H] [Module ℂ H]

/-- The linear extension `W_lin t : H →ₗ[ℂ] H` of `W t` from `posVecSet B`. -/
def linearExtSemigroup (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (hB : B.IsSymm) (hind : IsIndefiniteForm B)
    (W : NNReal → H → H) (hWlin : ∀ t : NNReal, IsLinearOnPos B (W t)) (t : NNReal) :
    H →ₗ[ℂ] H :=
  linearExtOfPos B hB (isIndefiniteForm_iff.mp hind).1 (W t) (hWlin t)

theorem linearExtSemigroup_apply_mem (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (hB : B.IsSymm)
    (hind : IsIndefiniteForm B) (W : NNReal → H → H)
    (hWlin : ∀ t : NNReal, IsLinearOnPos B (W t)) (t : NNReal) {f : H} (hf : f ∈ posVecSet B) :
    linearExtSemigroup B hB hind W hWlin t f = W t f :=
  linearExtOfPos_apply_mem B hB (isIndefiniteForm_iff.mp hind).1 (hWlin t) hf

theorem linearExtSemigroup_zero (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (hB : B.IsSymm)
    (hind : IsIndefiniteForm B) (W : NNReal → H → H) (hW0 : W 0 = id)
    (hWlin : ∀ t : NNReal, IsLinearOnPos B (W t)) :
    linearExtSemigroup B hB hind W hWlin 0 = LinearMap.id := by
  apply linearMap_eq_of_eqOn_posVecSet B hB (isIndefiniteForm_iff.mp hind).1; intro f hf
  rw [linearExtSemigroup_apply_mem B hB hind W hWlin 0 hf, hW0, id_eq, LinearMap.id_apply]

theorem linearExtSemigroup_add (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (hB : B.IsSymm)
    (hind : IsIndefiniteForm B) (W : NNReal → H → H)
    (hWadd : ∀ s t : NNReal, W (s + t) = W s ∘ W t)
    (hWlin : ∀ t : NNReal, IsLinearOnPos B (W t))
    (hWbij : ∀ t : NNReal, Set.BijOn (W t) (posVecSet B) (posVecSet B)) (s t : NNReal) :
    linearExtSemigroup B hB hind W hWlin (s + t) =
      (linearExtSemigroup B hB hind W hWlin s).comp
        (linearExtSemigroup B hB hind W hWlin t) := by
  apply linearMap_eq_of_eqOn_posVecSet B hB (isIndefiniteForm_iff.mp hind).1; intro f hf
  rw [linearExtSemigroup_apply_mem B hB hind W hWlin (s + t) hf, hWadd s t, Function.comp_apply,
    LinearMap.comp_apply, linearExtSemigroup_apply_mem B hB hind W hWlin t hf,
    linearExtSemigroup_apply_mem B hB hind W hWlin s ((hWbij t).mapsTo hf)]

private theorem linearExtSemigroup_bijective (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (hB : B.IsSymm)
    (hind : IsIndefiniteForm B) (W : NNReal → H → H)
    (hWlin : ∀ t : NNReal, IsLinearOnPos B (W t))
    (hWbij : ∀ t : NNReal, Set.BijOn (W t) (posVecSet B) (posVecSet B)) (t : NNReal) :
    Function.Bijective (linearExtSemigroup B hB hind W hWlin t) :=
  ups30_bijective B hB hind (hWlin t) (hWbij t)

private theorem linearExtSemigroup_form_eq (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (hB : B.IsSymm)
    (hind : IsIndefiniteForm B) (W : NNReal → H → H)
    (hWlin : ∀ t : NNReal, IsLinearOnPos B (W t))
    (hWbij : ∀ t : NNReal, Set.BijOn (W t) (posVecSet B) (posVecSet B)) (t : NNReal) (f g : H) :
    B (linearExtSemigroup B hB hind W hWlin t f) (linearExtSemigroup B hB hind W hWlin t g) =
      ((posScale B (W t) : ℝ) : ℂ) * B f g :=
  ups30_form_eq B hB hind (hWlin t) (hWbij t) f g

theorem posScale_zero (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (hB : B.IsSymm)
    (hind : IsIndefiniteForm B) (W : NNReal → H → H) (hW0 : W 0 = id)
    (hWlin : ∀ t : NNReal, IsLinearOnPos B (W t))
    (hWbij : ∀ t : NNReal, Set.BijOn (W t) (posVecSet B) (posVecSet B)) :
    posScale B (W 0) = 1 := by
  obtain ⟨u₀, hu₀⟩ := (isIndefiniteForm_iff.mp hind).1
  rw [← ups30_ratio_eq_posScale B hB hind (hWlin 0) (hWbij 0) u₀ hu₀, hW0, id_eq]
  exact div_self ((mem_posVecSet_iff B).mp hu₀).ne'

theorem posScale_add (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (hB : B.IsSymm)
    (hind : IsIndefiniteForm B) (W : NNReal → H → H)
    (hWadd : ∀ s t : NNReal, W (s + t) = W s ∘ W t)
    (hWlin : ∀ t : NNReal, IsLinearOnPos B (W t))
    (hWbij : ∀ t : NNReal, Set.BijOn (W t) (posVecSet B) (posVecSet B)) (s t : NNReal) :
    posScale B (W (s + t)) = posScale B (W s) * posScale B (W t) := by
  obtain ⟨u₀, hu₀⟩ := (isIndefiniteForm_iff.mp hind).1
  have h1 := linearExtSemigroup_form_eq B hB hind W hWlin hWbij (s + t) u₀ u₀
  have h2 := linearExtSemigroup_form_eq B hB hind W hWlin hWbij s
    (linearExtSemigroup B hB hind W hWlin t u₀) (linearExtSemigroup B hB hind W hWlin t u₀)
  have h3 := linearExtSemigroup_form_eq B hB hind W hWlin hWbij t u₀ u₀
  rw [linearExtSemigroup_add B hB hind W hWadd hWlin hWbij s t, LinearMap.comp_apply,
    h2, h3] at h1
  have hre := congrArg Complex.re h1; simp only [Complex.re_ofReal_mul] at hre
  exact mul_right_cancel₀ ((mem_posVecSet_iff B).mp hu₀).ne' (by linarith)

theorem continuous_posScale_of_continuous_form (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (hB : B.IsSymm)
    (hind : IsIndefiniteForm B) (W : NNReal → H → H)
    (hWlin : ∀ t : NNReal, IsLinearOnPos B (W t))
    (hWbij : ∀ t : NNReal, Set.BijOn (W t) (posVecSet B) (posVecSet B))
    (hcont : ∃ f ∈ posVecSet B, Continuous (fun t : NNReal ↦ (B (W t f) (W t f)).re)) :
    Continuous (fun t : NNReal ↦ posScale B (W t)) := by
  obtain ⟨f, hf, hfcont⟩ := hcont
  rw [show (fun t : NNReal ↦ posScale B (W t)) =
      fun t : NNReal ↦ (B (W t f) (W t f)).re / (B f f).re from
    funext fun t ↦ (ups30_ratio_eq_posScale B hB hind (hWlin t) (hWbij t) f hf).symm]
  exact hfcont.div_const _

/-- Theorem `thm1` (`main.tex:477-490`): a continuous one-parameter semigroup preserving
`posVecSet B` has `posScale B (W t) = Real.exp (α * t)` for some `α : ℝ`. -/
theorem posScale_eq_exp_of_continuous (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (hB : B.IsSymm)
    (hind : IsIndefiniteForm B) (W : NNReal → H → H)
    (hW0 : W 0 = id) (hWadd : ∀ s t : NNReal, W (s + t) = W s ∘ W t)
    (hWlin : ∀ t : NNReal, IsLinearOnPos B (W t))
    (hWbij : ∀ t : NNReal, Set.BijOn (W t) (posVecSet B) (posVecSet B))
    (hcont : ∃ f ∈ posVecSet B, Continuous (fun t : NNReal ↦ (B (W t f) (W t f)).re)) :
    ∃ α : ℝ, ∀ t : NNReal, posScale B (W t) = Real.exp (α * (t : ℝ)) := by
  let θ : NNReal → ℝ := fun t ↦ posScale B (W t)
  have hθpos : ∀ t : NNReal, 0 < θ t := fun t ↦
    ups30_posScale_pos B hB hind (hWlin t) (hWbij t)
  have hθ0 : θ 0 = 1 := posScale_zero B hB hind W hW0 hWlin hWbij
  have hθadd : ∀ s t : NNReal, θ (s + t) = θ s * θ t :=
    posScale_add B hB hind W hWadd hWlin hWbij
  have hθcont := continuous_posScale_of_continuous_form B hB hind W hWlin hWbij hcont
  let g : NNReal → ℂˣ := fun t ↦
    Units.mk0 ((θ t : ℝ) : ℂ) (Complex.ofReal_ne_zero.mpr (hθpos t).ne')
  have hg0 : g 0 = 1 := Units.ext (by simp [g, hθ0])
  have hgadd : ∀ s t : NNReal, g (s + t) = g s * g t := fun s t ↦ Units.ext (by simp [g, hθadd])
  let φ : ℝ → ℂ := fun t ↦ ((extGroup g t : ℂˣ) : ℂ)
  have hφ_cauchy : Complex.IsExponentialCauchy φ := fun s t ↦ by
    simpa [φ] using congrArg Units.val (extGroup_add g hg0 hgadd s t)
  have hφ_cont : Continuous φ := by
    rw [show φ = fun t : ℝ ↦ if 0 ≤ t then ((θ t.toNNReal : ℝ) : ℂ)
        else (((θ (-t).toNNReal)⁻¹ : ℝ) : ℂ) from by
      ext t; dsimp [φ, extGroup]; split_ifs <;> simp [g]]
    exact Continuous.if_le (Complex.continuous_ofReal.comp (hθcont.comp continuous_real_toNNReal))
      (Complex.continuous_ofReal.comp
        (Continuous.inv₀ (hθcont.comp (continuous_real_toNNReal.comp continuous_neg))
          fun _ ↦ (hθpos _).ne'))
      continuous_const continuous_id fun x hx ↦ by subst hx; simp [hθ0]
  obtain ⟨c, hc⟩ := hφ_cauchy.exists_eq_exp_of_continuous hφ_cont (by simp [φ, extGroup, hg0])
  refine ⟨c.re, fun t ↦ ?_⟩
  have hnorm := congrArg norm (hc (t : ℝ))
  have hLHS : ‖φ (t : ℝ)‖ = θ t := by
    simp only [φ, extGroup, t.coe_nonneg, ↓reduceIte, Real.toNNReal_coe, g, Units.val_mk0]
    exact Complex.norm_of_nonneg (hθpos t).le
  rwa [hLHS, show ‖Complex.exp (c * (t : ℝ))‖ = Real.exp (c.re * (t : ℝ)) by
    rw [Complex.norm_exp]; simp] at hnorm

section UnitaryGroup

variable (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (hB : B.IsSymm) (hind : IsIndefiniteForm B)
  (W : NNReal → H → H) (hW0 : W 0 = id) (hWadd : ∀ s t : NNReal, W (s + t) = W s ∘ W t)
  (hWlin : ∀ t : NNReal, IsLinearOnPos B (W t))
  (hWbij : ∀ t : NNReal, Set.BijOn (W t) (posVecSet B) (posVecSet B))
  (hcont : ∃ f ∈ posVecSet B, Continuous (fun t : NNReal ↦ (B (W t f) (W t f)).re))

include hB hind hW0 hWadd hWlin hWbij hcont

/-- Exponential growth rate `α : ℝ` of `posScale B (W t)`. -/
def semigroupExpRate : ℝ :=
  (posScale_eq_exp_of_continuous B hB hind W hW0 hWadd hWlin hWbij hcont).choose

theorem posScale_eq_exp_semigroupExpRate (t : NNReal) :
    posScale B (W t) =
      Real.exp (semigroupExpRate B hB hind W hW0 hWadd hWlin hWbij hcont * (t : ℝ)) :=
  (posScale_eq_exp_of_continuous B hB hind W hW0 hWadd hWlin hWbij hcont).choose_spec t

private def unitaryPos (t : NNReal) : H ≃ₗ[ℂ] H :=
  let α := semigroupExpRate B hB hind W hW0 hWadd hWlin hWbij hcont
  let c : ℂ := ((Real.exp (-(α / 2) * (t : ℝ)) : ℝ) : ℂ)
  have hcne : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hW_bij := linearExtSemigroup_bijective B hB hind W hWlin hWbij t
  LinearEquiv.ofBijective (c • linearExtSemigroup B hB hind W hWlin t)
    ⟨fun _ _ hxy ↦ hW_bij.injective (smul_right_injective H hcne hxy), fun y ↦ by
      obtain ⟨x, hx⟩ := hW_bij.surjective (c⁻¹ • y)
      exact ⟨x, by change c • linearExtSemigroup B hB hind W hWlin t x = y
                   rw [hx, smul_smul, mul_inv_cancel₀ hcne, one_smul]⟩⟩

private theorem unitaryPos_zero :
    unitaryPos B hB hind W hW0 hWadd hWlin hWbij hcont 0 = 1 := by
  ext f; change ((Real.exp _ : ℝ) : ℂ) • linearExtSemigroup B hB hind W hWlin 0 f = f
  rw [NNReal.coe_zero, mul_zero, Real.exp_zero, Complex.ofReal_one, one_smul,
    linearExtSemigroup_zero B hB hind W hW0 hWlin, LinearMap.id_apply]

private theorem unitaryPos_add (s t : NNReal) :
    unitaryPos B hB hind W hW0 hWadd hWlin hWbij hcont (s + t) =
      unitaryPos B hB hind W hW0 hWadd hWlin hWbij hcont s *
        unitaryPos B hB hind W hW0 hWadd hWlin hWbij hcont t := by
  let α := semigroupExpRate B hB hind W hW0 hWadd hWlin hWbij hcont; ext f
  change ((Real.exp (-(α / 2) * ((s + t : NNReal) : ℝ)) : ℝ) : ℂ) •
      linearExtSemigroup B hB hind W hWlin (s + t) f =
    ((Real.exp (-(α / 2) * (s : ℝ)) : ℝ) : ℂ) • linearExtSemigroup B hB hind W hWlin s
      (((Real.exp (-(α / 2) * (t : ℝ)) : ℝ) : ℂ) • linearExtSemigroup B hB hind W hWlin t f)
  rw [linearExtSemigroup_add B hB hind W hWadd hWlin hWbij s t, LinearMap.comp_apply, map_smul,
    smul_smul, NNReal.coe_add, mul_add, Real.exp_add]; push_cast; rfl

private theorem unitaryPos_isFormUnitary (t : NNReal) :
    IsFormUnitary B (unitaryPos B hB hind W hW0 hWadd hWlin hWbij hcont t : H →ₗ[ℂ] H) := by
  let α := semigroupExpRate B hB hind W hW0 hWadd hWlin hWbij hcont
  refine isFormUnitary_iff.mpr
    ⟨(unitaryPos B hB hind W hW0 hWadd hWlin hWbij hcont t).bijective, fun f g ↦ ?_⟩
  change B (((Real.exp (-(α / 2) * (t : ℝ)) : ℝ) : ℂ) •
      linearExtSemigroup B hB hind W hWlin t f)
    (((Real.exp (-(α / 2) * (t : ℝ)) : ℝ) : ℂ) •
      linearExtSemigroup B hB hind W hWlin t g) = B f g
  rw [herm_smul_left, herm_smul_right, Complex.conj_ofReal,
    linearExtSemigroup_form_eq B hB hind W hWlin hWbij t f g,
    posScale_eq_exp_semigroupExpRate B hB hind W hW0 hWadd hWlin hWbij hcont t]
  have hexp : ((Real.exp (-(α / 2) * (t : ℝ)) : ℝ) : ℂ) *
      ((Real.exp (-(α / 2) * (t : ℝ)) : ℝ) : ℂ) * ((Real.exp (α * (t : ℝ)) : ℝ) : ℂ) = 1 := by
    norm_cast; rw [← Real.exp_add, ← Real.exp_add,
      show -(α / 2) * (t : ℝ) + -(α / 2) * (t : ℝ) + α * (t : ℝ) = 0 by ring, Real.exp_zero]
  linear_combination (B f g) * hexp

/-- The `B`-unitary one-parameter group `U : ℝ → H ≃ₗ[ℂ] H` from `W` (`main.tex:492-502`). -/
def unitaryGroupOfSemigroup (t : ℝ) : H ≃ₗ[ℂ] H :=
  extGroup (unitaryPos B hB hind W hW0 hWadd hWlin hWbij hcont) t

theorem unitaryGroupOfSemigroup_nonneg_apply (t : NNReal) (f : H) :
    unitaryGroupOfSemigroup B hB hind W hW0 hWadd hWlin hWbij hcont t f =
      ((Real.exp (-(semigroupExpRate B hB hind W hW0 hWadd hWlin hWbij hcont / 2) *
          (t : ℝ)) : ℝ) : ℂ) • linearExtSemigroup B hB hind W hWlin t f := by
  simp only [unitaryGroupOfSemigroup, extGroup, t.coe_nonneg, ↓reduceIte, Real.toNNReal_coe]; rfl

theorem unitaryGroupOfSemigroup_zero :
    unitaryGroupOfSemigroup B hB hind W hW0 hWadd hWlin hWbij hcont 0 = 1 := by
  simp [unitaryGroupOfSemigroup, extGroup, unitaryPos_zero]

theorem unitaryGroupOfSemigroup_neg (t : ℝ) :
    unitaryGroupOfSemigroup B hB hind W hW0 hWadd hWlin hWbij hcont (-t) =
      (unitaryGroupOfSemigroup B hB hind W hW0 hWadd hWlin hWbij hcont t)⁻¹ :=
  extGroup_neg _ (unitaryPos_zero B hB hind W hW0 hWadd hWlin hWbij hcont) t

theorem unitaryGroupOfSemigroup_add (s t : ℝ) :
    unitaryGroupOfSemigroup B hB hind W hW0 hWadd hWlin hWbij hcont (s + t) =
      unitaryGroupOfSemigroup B hB hind W hW0 hWadd hWlin hWbij hcont s *
        unitaryGroupOfSemigroup B hB hind W hW0 hWadd hWlin hWbij hcont t :=
  extGroup_add _ (unitaryPos_zero B hB hind W hW0 hWadd hWlin hWbij hcont)
    (unitaryPos_add B hB hind W hW0 hWadd hWlin hWbij hcont) s t

theorem unitaryGroupOfSemigroup_isFormUnitary (t : ℝ) :
    IsFormUnitary B
      (unitaryGroupOfSemigroup B hB hind W hW0 hWadd hWlin hWbij hcont t : H →ₗ[ℂ] H) := by
  by_cases ht : 0 ≤ t
  · simp only [unitaryGroupOfSemigroup, extGroup, ht, ↓reduceIte]
    exact unitaryPos_isFormUnitary B hB hind W hW0 hWadd hWlin hWbij hcont t.toNNReal
  · simp only [unitaryGroupOfSemigroup, extGroup, ht, ↓reduceIte]
    let e := unitaryPos B hB hind W hW0 hWadd hWlin hWbij hcont (-t).toNNReal
    have he := (isFormUnitary_iff.mp
      (unitaryPos_isFormUnitary B hB hind W hW0 hWadd hWlin hWbij hcont (-t).toNNReal)).2
    exact isFormUnitary_iff.mpr ⟨(e⁻¹ : H ≃ₗ[ℂ] H).bijective, fun f g ↦ by
      simpa [e, e.apply_symm_apply f, e.apply_symm_apply g] using (he (e⁻¹ f) (e⁻¹ g)).symm⟩

end UnitaryGroup

end SemigroupAndGroup

section NegativeVectorDuality

variable {H : Type*} [AddCommGroup H] [Module ℂ H]

@[simp] theorem neg_isSymm_iff (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) : (-B).IsSymm ↔ B.IsSymm :=
  ⟨fun h ↦ ⟨fun x y ↦ neg_inj.mp (by simpa [LinearMap.neg_apply, map_neg] using h.eq x y)⟩,
   fun h ↦ ⟨fun x y ↦ by simp only [LinearMap.neg_apply, map_neg, h.eq x y]⟩⟩

@[simp] theorem posVecSet_neg (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) : posVecSet (-B) = negVecSet B := by
  ext f; simp [mem_posVecSet_iff, mem_negVecSet_iff]

@[simp] theorem negVecSet_neg (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) : negVecSet (-B) = posVecSet B := by
  ext f; simp [mem_posVecSet_iff, mem_negVecSet_iff]

@[simp] theorem isNondegenerateForm_neg_iff (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) :
    IsNondegenerateForm (-B) ↔ IsNondegenerateForm B := by simp [isNondegenerateForm_def]

@[simp] theorem isIndefiniteForm_neg_iff (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) :
    IsIndefiniteForm (-B) ↔ IsIndefiniteForm B := by simp [isIndefiniteForm_iff, and_comm]

@[simp] theorem isFormUnitary_neg_iff (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (U : H →ₗ[ℂ] H) :
    IsFormUnitary (-B) U ↔ IsFormUnitary B U := by simp [isFormUnitary_iff]

/-- A map `W : H → H` is *linear on `negVecSet B`* if it commutes with nonzero scalars and sums
remaining in `negVecSet B`. -/
def IsLinearOnNeg (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (W : H → H) : Prop :=
  (∀ c : ℂ, c ≠ 0 → ∀ f ∈ negVecSet B, W (c • f) = c • W f) ∧
    (∀ f ∈ negVecSet B, ∀ g ∈ negVecSet B, f + g ∈ negVecSet B → W (f + g) = W f + W g)

theorem isLinearOnNeg_def (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (W : H → H) :
    IsLinearOnNeg B W =
      ((∀ c : ℂ, c ≠ 0 → ∀ f ∈ negVecSet B, W (c • f) = c • W f) ∧
        (∀ f ∈ negVecSet B, ∀ g ∈ negVecSet B, f + g ∈ negVecSet B → W (f + g) = W f + W g)) := by
  rw [IsLinearOnNeg]

@[simp]
theorem isLinearOnNeg_iff_isLinearOnPos_neg (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (W : H → H) :
    IsLinearOnNeg B W ↔ IsLinearOnPos (-B) W := by
  rw [isLinearOnNeg_def, isLinearOnPos_iff, posVecSet_neg]

theorem exists_add_negVecSet (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (hB : B.IsSymm)
    (hneg : (negVecSet B).Nonempty) (f : H) :
    ∃ f₁ ∈ negVecSet B, ∃ f₂ ∈ negVecSet B, f = f₁ + f₂ := by
  simpa [posVecSet_neg] using exists_add_posVecSet (-B) ((neg_isSymm_iff B).mpr hB)
    (by simpa [posVecSet_neg] using hneg) f

theorem existsUnique_linearMap_of_isLinearOnNeg (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (hB : B.IsSymm)
    (hneg : (negVecSet B).Nonempty) (W : H → H) (hW : IsLinearOnNeg B W) :
    ∃! T : H →ₗ[ℂ] H, ∀ f ∈ negVecSet B, T f = W f := by
  simpa [posVecSet_neg] using existsUnique_linearMap_of_isLinearOnPos (-B)
    ((neg_isSymm_iff B).mpr hB) (by simpa [posVecSet_neg] using hneg) W
    ((isLinearOnNeg_iff_isLinearOnPos_neg B W).mp hW)

theorem ups30_negVecSet_form_eq (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (hB : B.IsSymm)
    (hind : IsIndefiniteForm B) {W : H → H} (hWlin : IsLinearOnNeg B W)
    (hWbij : Set.BijOn W (negVecSet B) (negVecSet B)) :
    let hneg : (posVecSet (-B)).Nonempty := by
      simpa [posVecSet_neg] using (isIndefiniteForm_iff.mp hind).2
    let T := linearExtOfPos (-B) ((neg_isSymm_iff B).mpr hB) hneg W
      ((isLinearOnNeg_iff_isLinearOnPos_neg B W).mp hWlin)
    Function.Bijective T ∧ 0 < posScale (-B) W ∧
      ∀ f g : H, B (T f) (T g) = ((posScale (-B) W : ℝ) : ℂ) * B f g := by
  have hB' := (neg_isSymm_iff B).mpr hB
  have hind' := (isIndefiniteForm_neg_iff B).mpr hind
  have hWlin' := (isLinearOnNeg_iff_isLinearOnPos_neg B W).mp hWlin
  have hWbij' : Set.BijOn W (posVecSet (-B)) (posVecSet (-B)) := by
    simpa [posVecSet_neg] using hWbij
  refine ⟨ups30_bijective (-B) hB' hind' hWlin' hWbij',
    ups30_posScale_pos (-B) hB' hind' hWlin' hWbij', fun f g ↦ ?_⟩
  have hform := ups30_form_eq (-B) hB' hind' hWlin' hWbij' f g
  simp only [LinearMap.neg_apply] at hform; exact neg_inj.mp (by simpa [mul_neg] using hform)

end NegativeVectorDuality

section Conclusions

variable {H : Type*} [AddCommGroup H] [Module ℂ H]

/-- Algebraic non-neutral spectral constraint (`main.tex:1178-1186`): if `[f, f] ≠ 0`,
`[f, (W(t) f - f) / t] → lam [f, f]`, and `t⁻¹ [W(t) f - f, W(t) f - f] → 0`, then
`2 * lam.re = α`. -/
theorem generator_eigenvalue_re_eq_of_form_tendsto (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (hB : B.IsSymm)
    (hind : IsIndefiniteForm B) (W : NNReal → H → H)
    (hWlin : ∀ t : NNReal, IsLinearOnPos B (W t))
    (hWbij : ∀ t : NNReal, Set.BijOn (W t) (posVecSet B) (posVecSet B))
    {α : ℝ} (hθ : ∀ t : NNReal, posScale B (W t) = Real.exp (α * (t : ℝ)))
    {f : H} (hf : B f f ≠ 0) {lam : ℂ}
    (hlim : Filter.Tendsto
      (fun t : ℝ ↦
        B f (((t⁻¹ : ℝ) : ℂ) • (linearExtSemigroup B hB hind W hWlin t.toNNReal f - f)))
      (𝓝[>] 0) (𝓝 (lam * B f f)))
    (hquad : Filter.Tendsto
      (fun t : ℝ ↦ ((t⁻¹ : ℝ) : ℂ) *
        B (linearExtSemigroup B hB hind W hWlin t.toNNReal f - f)
          (linearExtSemigroup B hB hind W hWlin t.toNNReal f - f))
      (𝓝[>] 0) (𝓝 0)) : 2 * lam.re = α := by
  let Wlin := linearExtSemigroup B hB hind W hWlin
  let q : ℝ → ℂ := fun t ↦ B f (((t⁻¹ : ℝ) : ℂ) • (Wlin t.toNNReal f - f))
  let r : ℝ → ℂ := fun t ↦ ((t⁻¹ : ℝ) : ℂ) * B (Wlin t.toNNReal f - f) (Wlin t.toNNReal f - f)
  have hRHS := (hlim.add (Complex.continuous_conj.continuousAt.tendsto.comp hlim)).add hquad
  have hslope : Filter.Tendsto (fun t : ℝ ↦ (Real.exp (α * t) - 1) / t) (𝓝[>] 0) (𝓝 α) := by
    simpa [slope_def_field, mul_zero, Real.exp_zero, sub_zero, div_eq_inv_mul] using
      (by simpa using ((hasDerivAt_id (0 : ℝ)).const_mul α).exp :
        HasDerivAt (fun t : ℝ ↦ Real.exp (α * t)) α 0).tendsto_slope_zero_right
  have hLHS := (Complex.continuous_ofReal.continuousAt.tendsto.comp hslope).mul_const (B f f)
  have hev : (fun t : ℝ ↦ (((Real.exp (α * t) - 1) / t : ℝ) : ℂ) * B f f) =ᶠ[𝓝[>] 0]
      (fun t : ℝ ↦ q t + starRingEnd ℂ (q t) + r t) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    let u := Wlin t.toNNReal f - f
    have hform := linearExtSemigroup_form_eq B hB hind W hWlin hWbij t.toNNReal f f
    rw [hθ t.toNNReal, Real.coe_toNNReal t ht.le, show Wlin t.toNNReal f = f + u from
      (add_sub_cancel f _).symm] at hform
    rw [show B (f + u) (f + u) = B f f + B f u + B u f + B u u by
      simp only [map_add, LinearMap.add_apply]; ring] at hform
    have hsub : ((Real.exp (α * t) - 1 : ℝ) : ℂ) * B f f = B f u + B u f + B u u := by
      rw [Complex.ofReal_sub, Complex.ofReal_one]; linear_combination -hform
    have hBfu : ((t⁻¹ : ℝ) : ℂ) * B f u = q t := by
      change ((t⁻¹ : ℝ) : ℂ) * B f u = B f (((t⁻¹ : ℝ) : ℂ) • u); rw [herm_smul_right]
    have hBuf : ((t⁻¹ : ℝ) : ℂ) * B u f = starRingEnd ℂ (q t) := by
      rw [← hB.eq f u, ← Complex.conj_ofReal t⁻¹, ← map_mul, hBfu]
    rw [div_eq_inv_mul, Complex.ofReal_mul, mul_assoc, hsub, mul_add, mul_add, hBfu, hBuf]
  have heqlim := tendsto_nhds_unique (hLHS.congr' hev) hRHS
  have hconj : lam * B f f + starRingEnd ℂ (lam * B f f) + 0 =
      ((2 * lam.re : ℝ) : ℂ) * B f f := by
    rw [add_zero, map_mul, ← ofReal_re_herm_self B hB f, Complex.conj_ofReal, ← add_mul]
    congr 1; exact Complex.ext (by simp; ring) (by simp)
  rw [hconj] at heqlim
  simpa using (congrArg Complex.re (mul_right_cancel₀ hf heqlim)).symm

/-- Non-neutral generator eigenvalue identity: in any topology on `H` where `B f ·` and `B · ·`
are continuous at `lam • f`, a non-neutral eigenvector `[f, f] ≠ 0` of the generator satisfies
`2 * lam.re = α`. -/
theorem generator_eigenvalue_re_eq [TopologicalSpace H]
    (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (hB : B.IsSymm)
    (hind : IsIndefiniteForm B) (W : NNReal → H → H)
    (hWlin : ∀ t : NNReal, IsLinearOnPos B (W t))
    (hWbij : ∀ t : NNReal, Set.BijOn (W t) (posVecSet B) (posVecSet B))
    {α : ℝ} (hθ : ∀ t : NNReal, posScale B (W t) = Real.exp (α * (t : ℝ)))
    {f : H} (hf : B f f ≠ 0) {lam : ℂ}
    (hBcont₁ : ContinuousAt (fun x : H ↦ B f x) (lam • f))
    (hBcont₂ : ContinuousAt (fun x : H ↦ B x x) (lam • f))
    (hgen : Filter.Tendsto
      (fun t : ℝ ↦ ((t⁻¹ : ℝ) : ℂ) • (linearExtSemigroup B hB hind W hWlin t.toNNReal f - f))
      (𝓝[>] 0) (𝓝 (lam • f))) : 2 * lam.re = α := by
  have hlim : Filter.Tendsto (fun t : ℝ ↦
      B f (((t⁻¹ : ℝ) : ℂ) • (linearExtSemigroup B hB hind W hWlin t.toNNReal f - f)))
      (𝓝[>] 0) (𝓝 (lam * B f f)) := by
    simpa [Function.comp_def, herm_smul_right] using hBcont₁.tendsto.comp hgen
  have hquad_mul : Filter.Tendsto (fun t : ℝ ↦ (t : ℂ) *
      B (((t⁻¹ : ℝ) : ℂ) • (linearExtSemigroup B hB hind W hWlin t.toNNReal f - f))
        (((t⁻¹ : ℝ) : ℂ) • (linearExtSemigroup B hB hind W hWlin t.toNNReal f - f)))
      (𝓝[>] 0) (𝓝 0) := by
    have h0 : Filter.Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] 0) (𝓝 0) :=
      (Complex.continuous_ofReal.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    simpa [zero_mul] using h0.mul (hBcont₂.tendsto.comp hgen)
  have hquad : Filter.Tendsto (fun t : ℝ ↦ ((t⁻¹ : ℝ) : ℂ) *
      B (linearExtSemigroup B hB hind W hWlin t.toNNReal f - f)
        (linearExtSemigroup B hB hind W hWlin t.toNNReal f - f)) (𝓝[>] 0) (𝓝 0) := by
    refine hquad_mul.congr' ?_; filter_upwards [self_mem_nhdsWithin] with t ht
    have htne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
    rw [herm_smul_left, herm_smul_right, Complex.conj_ofReal,
      show (t : ℂ) * (((t⁻¹ : ℝ) : ℂ) * (((t⁻¹ : ℝ) : ℂ) * B _ _)) =
        ((t : ℂ) * (t : ℂ)⁻¹) * ((t⁻¹ : ℝ) : ℂ) * B _ _ by push_cast; ring,
      mul_inv_cancel₀ htne, one_mul]
  exact generator_eigenvalue_re_eq_of_form_tendsto B hB hind W hWlin hWbij hθ hf hlim hquad

private def antiDiagForm : (Fin 2 → ℂ) →ₗ⋆[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun x y ↦ starRingEnd ℂ (x 0) * y 1 + starRingEnd ℂ (x 1) * y 0)
    (fun _ _ _ ↦ by simp only [Pi.add_apply, map_add]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, map_mul]; ring)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring)

private def antiDiagSemigroup (t : NNReal) (x : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![Complex.exp (t : ℝ) * x 0, Complex.exp (2 * (t : ℝ)) * x 1]

/-- Sharpness counterexample for neutral eigenvectors (`[f, f] = 0`): on `Fin 2 → ℂ` with
`B(x, y) = star x₀ * y₁ + star x₁ * y₀` and `W(t)(x₀, x₁) = (e^t x₀, e^{2t} x₁)`, `θ(t) = e^{3t}`
(`α = 3`), yet the neutral eigenvector `(1, 0)` has eigenvalue `lam = 1` (`2 * Re lam ≠ 3`). -/
theorem neutral_eigenvector_sharpness :
    ∃ (B : (Fin 2 → ℂ) →ₗ⋆[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] ℂ)
      (W : NNReal → (Fin 2 → ℂ) → (Fin 2 → ℂ)) (f : Fin 2 → ℂ) (lam : ℂ),
      B.IsSymm ∧ IsNondegenerateForm B ∧ IsIndefiniteForm B ∧
      W 0 = id ∧ (∀ s t : NNReal, W (s + t) = W s ∘ W t) ∧
      (∀ t : NNReal, IsLinearOnPos B (W t)) ∧
      (∀ t : NNReal, Set.BijOn (W t) (posVecSet B) (posVecSet B)) ∧
      (∀ t : NNReal, posScale B (W t) = Real.exp (3 * (t : ℝ))) ∧
      f ≠ 0 ∧ B f f = 0 ∧
      Filter.Tendsto (fun t : ℝ ↦ ((t⁻¹ : ℝ) : ℂ) • (W t.toNNReal f - f)) (𝓝[>] 0)
        (𝓝 (lam • f)) ∧
      2 * lam.re ≠ 3 := by
  let B := antiDiagForm; let W := antiDiagSemigroup; let f : Fin 2 → ℂ := ![1, 0]
  have hB : B.IsSymm := ⟨fun x y ↦ by simp [B, antiDiagForm, mul_comm, add_comm]⟩
  have hnd : IsNondegenerateForm B := by
    rw [isNondegenerateForm_def]; intro x hx; ext i; fin_cases i
    · simpa [B, antiDiagForm] using hx ![0, 1]
    · simpa [B, antiDiagForm] using hx ![1, 0]
  have hind : IsIndefiniteForm B := isIndefiniteForm_iff.mpr
    ⟨⟨![1, 1], by simp [mem_posVecSet_iff, B, antiDiagForm]⟩,
     ⟨![1, -1], by simp [mem_negVecSet_iff, B, antiDiagForm]⟩⟩
  have hW0 : W 0 = id := by ext x i; fin_cases i <;> simp [W, antiDiagSemigroup]
  have hWadd : ∀ s t : NNReal, W (s + t) = W s ∘ W t := fun s t ↦ by
    ext x i; dsimp [W, antiDiagSemigroup]; fin_cases i
    · simp [Complex.exp_add, mul_assoc]
    · simp [mul_add, Complex.exp_add, mul_assoc]
  have hWlin : ∀ t : NNReal, IsLinearOnPos B (W t) := fun t ↦ isLinearOnPos_iff.mpr
    ⟨fun c _ x _ ↦ by ext i; fin_cases i <;> simp [W, antiDiagSemigroup] <;> ring,
     fun x _ y _ _ ↦ by ext i; fin_cases i <;> simp [W, antiDiagSemigroup] <;> ring⟩
  have hB_scale : ∀ (t : NNReal) (x y : Fin 2 → ℂ),
      B (W t x) (W t y) = ((Real.exp (3 * (t : ℝ)) : ℝ) : ℂ) * B x y := fun t x y ↦ by
    change starRingEnd ℂ (Complex.exp (t : ℝ) * x 0) * (Complex.exp (2 * (t : ℝ)) * y 1) +
        starRingEnd ℂ (Complex.exp (2 * (t : ℝ)) * x 1) * (Complex.exp (t : ℝ) * y 0) =
      ((Real.exp (3 * (t : ℝ)) : ℝ) : ℂ) * (starRingEnd ℂ (x 0) * y 1 + starRingEnd ℂ (x 1) * y 0)
    have hconj1 : starRingEnd ℂ (Complex.exp (t : ℝ)) = Complex.exp (t : ℝ) := by
      rw [← Complex.ofReal_exp, Complex.conj_ofReal]
    have hconj2 : starRingEnd ℂ (Complex.exp (2 * (t : ℝ))) = Complex.exp (2 * (t : ℝ)) := by
      rw [show (2 * (t : ℝ) : ℂ) = ((2 * (t : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_exp, Complex.conj_ofReal]
    have hexp3 : Complex.exp (t : ℝ) * Complex.exp (2 * (t : ℝ)) =
        ((Real.exp (3 * (t : ℝ)) : ℝ) : ℂ) := by
      rw [← Complex.exp_add, Complex.ofReal_exp]; congr 1; push_cast; ring
    simp only [map_mul, hconj1, hconj2]
    linear_combination (starRingEnd ℂ (x 0) * y 1 + starRingEnd ℂ (x 1) * y 0) * hexp3
  have hWbij : ∀ t : NNReal, Set.BijOn (W t) (posVecSet B) (posVecSet B) := fun t ↦ by
    have hbij : Function.Bijective (W t) := ⟨fun x y hxy ↦ by
        ext i; fin_cases i
        · exact mul_left_cancel₀ (Complex.exp_ne_zero _) (congrArg (· 0) hxy)
        · exact mul_left_cancel₀ (Complex.exp_ne_zero _) (congrArg (· 1) hxy),
      fun y ↦ ⟨![Complex.exp (-(t : ℝ)) * y 0, Complex.exp (-(2 * (t : ℝ))) * y 1], by
        ext i; fin_cases i <;>
          simp only [W, antiDiagSemigroup, Matrix.cons_val_zero, Matrix.cons_val_one,
            ← mul_assoc, ← Complex.exp_add] <;> simp⟩⟩
    have hiff : ∀ x : Fin 2 → ℂ, W t x ∈ posVecSet B ↔ x ∈ posVecSet B := fun x ↦ by
      rw [mem_posVecSet_iff, mem_posVecSet_iff, hB_scale t x x, Complex.re_ofReal_mul]
      exact mul_pos_iff_of_pos_left (Real.exp_pos _)
    refine ⟨fun x hx ↦ (hiff x).mpr hx, hbij.injective.injOn, fun y hy ↦ ?_⟩
    obtain ⟨x, rfl⟩ := hbij.surjective y; exact ⟨x, (hiff x).mp hy, rfl⟩
  have hθ : ∀ t : NNReal, posScale B (W t) = Real.exp (3 * (t : ℝ)) := fun t ↦ by
    obtain ⟨u₀, hu₀⟩ := (isIndefiniteForm_iff.mp hind).1
    rw [← ups30_ratio_eq_posScale B hB hind (hWlin t) (hWbij t) u₀ hu₀,
      hB_scale t u₀ u₀, Complex.re_ofReal_mul,
      mul_div_cancel_right₀ _ ((mem_posVecSet_iff B).mp hu₀).ne']
  have hslope : Filter.Tendsto (fun t : ℝ ↦ (Real.exp t - 1) / t) (𝓝[>] 0) (𝓝 1) := by
    simpa [slope_def_field, Real.exp_zero, sub_zero, div_eq_inv_mul] using
      (Real.hasDerivAt_exp (0 : ℝ)).tendsto_slope_zero_right
  have hgen : Filter.Tendsto
      (fun t : ℝ ↦ ((t⁻¹ : ℝ) : ℂ) • (W t.toNNReal f - f)) (𝓝[>] 0) (𝓝 ((1 : ℂ) • f)) := by
    refine ((Complex.continuous_ofReal.continuousAt.tendsto.comp hslope).smul_const f).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht; ext i; fin_cases i
    · simp [W, antiDiagSemigroup, f, Real.coe_toNNReal t ht.le, ← Complex.ofReal_exp,
        div_eq_inv_mul]
    · simp [W, antiDiagSemigroup, f]
  exact ⟨B, W, f, 1, hB, hnd, hind, hW0, hWadd, hWlin, hWbij, hθ,
    fun h0 ↦ by simpa [f] using congrArg (· 0) h0, by simp [B, antiDiagForm, f],
    hgen, by norm_num⟩

end Conclusions

end Papers.arxiv_2411_04247
