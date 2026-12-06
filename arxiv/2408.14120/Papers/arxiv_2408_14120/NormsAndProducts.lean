module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Cristina Câmara, Jonathan R. Partington,
   "Kernels of paired operators and their adjoints", arXiv:2408.14120 (v1),
   https://arxiv.org/abs/2408.14120. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14120.DilationAndBezout

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.InnerProductSpace.Schmidt
import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint

/-!
# Norms, Compactness, Products, and Adjoints of Paired Operators

Establishes optimal operator norm estimates and sharpness witnesses, multiplication-operator
characterizations, non-compactness of nonzero paired and transposed paired operators, closure
and vanishing criteria for products of paired and transposed paired operators, and criteria for
the Hilbert-space adjoint of a paired operator to be paired or self-adjoint.

## Main declarations

- Norm estimates and witnesses:
  `Papers.arxiv_2408_14120.norm_pairedOp_eq_norm_transposedPairedOp_star`,
  `Papers.arxiv_2408_14120.norm_transposedPairedOp_eq_norm_pairedOp_star`,
  `Papers.arxiv_2408_14120.max_norm_le_norm_pairedOp`,
  `Papers.arxiv_2408_14120.norm_pairedOp_le_min`,
  `Papers.arxiv_2408_14120.norm_pairedOp_bounds`,
  `Papers.arxiv_2408_14120.norm_transposedPairedOp_bounds`,
  `Papers.arxiv_2408_14120.norm_pairedOp_eq_max_witness`,
  `Papers.arxiv_2408_14120.norm_pairedOp_eq_sqrt_two_witness`.
- Multiplication operator and compactness characterizations:
  `Papers.arxiv_2408_14120.exists_multiplicationOperator_eq_pairedOp_iff`,
  `Papers.arxiv_2408_14120.exists_multiplicationOperator_eq_transposedPairedOp_iff`,
  `Papers.arxiv_2408_14120.isCompactOperator_pairedOp_iff`,
  `Papers.arxiv_2408_14120.isCompactOperator_transposedPairedOp_iff`.
- Products and zero-product criteria: `Papers.arxiv_2408_14120.pairedOp_comp_eq_pairedOp_iff`,
  `Papers.arxiv_2408_14120.exists_pairedOp_eq_comp_iff`,
  `Papers.arxiv_2408_14120.pairedOp_comp_eq_pairedOp_iff_of_isNondegeneratePair`,
  `Papers.arxiv_2408_14120.exists_pairedOp_eq_comp_iff_of_isNondegeneratePair`,
  `Papers.arxiv_2408_14120.transposedPairedOp_comp_eq_transposedPairedOp_iff`,
  `Papers.arxiv_2408_14120.exists_transposedPairedOp_eq_comp_iff`,
  `Papers.arxiv_2408_14120.transposedPairedOp_comp_eq_iff_of_isNondegeneratePair`,
  `Papers.arxiv_2408_14120.exists_transposedPairedOp_eq_comp_iff_of_isNondegeneratePair`,
  `Papers.arxiv_2408_14120.pairedOp_comp_eq_zero_iff`,
  `Papers.arxiv_2408_14120.pairedOp_comp_eq_zero_iff_of_isNondegeneratePair`,
  `Papers.arxiv_2408_14120.pairedOp_comp_eq_zero_witness`,
  `Papers.arxiv_2408_14120.pairedOp_comp_ne_zero_of_isNondegeneratePair`.
- Adjoint pairedness and self-adjointness:
  `Papers.arxiv_2408_14120.adjoint_pairedOp_eq_pairedOp_iff`,
  `Papers.arxiv_2408_14120.exists_pairedOp_eq_adjoint_pairedOp_iff`,
  `Papers.arxiv_2408_14120.adjoint_pairedOp_eq_pairedOp_star_of_sub_mem_range`,
  `Papers.arxiv_2408_14120.isSelfAdjoint_pairedOp_iff`,
  `Papers.arxiv_2408_14120.isSelfAdjoint_transposedPairedOp_iff`.

## Source correspondence

- M. Cristina Câmara and Jonathan R. Partington, *Kernels of paired operators and their adjoints*,
  `arXiv:2408.14120v1` (`main.tex`), Section 2: lines 225–232,
  252–275, `\label{prop:16jul2.3}` (lines 292–306), `\label{eq:aug3A}` (lines 474–499).

## Formalization Notes

None in this module.
-/

public section
noncomputable section

namespace Papers.arxiv_2408_14120

open Filter MeasureTheory Submodule TauCeti CircleHardy ContinuousLinearMap Topology
open scoped ENNReal ComplexConjugate InnerProductSpace

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)
private abbrev L2T := Lp ℂ 2 μT
private abbrev LinfT := Lp ℂ ∞ μT

private lemma eq_zero_of_smul_fourierBasis_eq_zero {r : LinfT} (k : ℤ)
    (hr : r • fourierBasis (T := 1) k = 0) : r = 0 := by
  rw [Lp.eq_zero_iff_ae_eq_zero] at hr ⊢
  filter_upwards [hr, Lp.coeFn_lpSMul (r := 2) r (fourierBasis (T := 1) k),
    coeFn_fourierLp (T := 1) 2 k] with t hsm h1 hk
  rw [h1, Pi.smul_apply', smul_eq_mul, coe_fourierBasis, hk, Pi.zero_apply] at hsm
  rw [Pi.zero_apply]; exact (mul_eq_zero.mp hsm).resolve_right (fourier_apply_ne_zero k t)

/-! ### 1. Optimal Operator Norm Bounds and Sharpness Witnesses -/

/-- The operator norm of $S_{a,b}$ equals that of $\Sigma_{\bar a, \bar b}$. -/
theorem norm_pairedOp_eq_norm_transposedPairedOp_star
    (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ‖pairedOp a b‖ = ‖transposedPairedOp (star a) (star b)‖ := by
  rw [← adjoint_pairedOp, ContinuousLinearMap.adjoint.norm_map]

/-- The operator norm of $\Sigma_{a,b}$ equals that of $S_{\bar a, \bar b}$. -/
theorem norm_transposedPairedOp_eq_norm_pairedOp_star
    (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ‖transposedPairedOp a b‖ = ‖pairedOp (star a) (star b)‖ := by
  rw [← adjoint_transposedPairedOp, ContinuousLinearMap.adjoint.norm_map]

private lemma norm_left_le_norm_pairedOp (a b : LinfT) : ‖a‖ ≤ ‖pairedOp a b‖ := by
  rw [← norm_toeplitz a, ← toeplitz_eq_comp_pairedOp a b]
  refine ((opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))).trans
    (le_of_le_of_eq ?_ (by ring : 1 * (‖pairedOp a b‖ * 1) = ‖pairedOp a b‖))
  gcongr
  · exact hardySubmodule.orthogonalProjectionOnto_norm_le
  · exact Submodule.norm_subtypeL_le _

/-- Lower bound $\max(\|a\|_\infty, \|b\|_\infty) \le \|S_{a,b}\|$. -/
theorem max_norm_le_norm_pairedOp (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    max ‖a‖ ‖b‖ ≤ ‖pairedOp a b‖ := by
  refine max_le (norm_left_le_norm_pairedOp a b) ?_
  have hflip : ‖pairedOp (star b) (star a)‖ ≤ ‖pairedOp a b‖ :=
    opNorm_le_bound _ (norm_nonneg _) fun f ↦ by
      have hsym := (star_pairedOp_apply a b (l2ConjFlip f)).1
      rw [l2ConjFlip_involutive] at hsym
      rw [← Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one (ae_norm_fourierLp_eq_one ∞ 1)
        (pairedOp (star b) (star a) f), Lp.multiplicationOperator_apply, ← hsym, norm_star]
      simpa only [norm_l2ConjFlip] using le_opNorm (pairedOp a b) (l2ConjFlip f)
  simpa only [norm_star] using (norm_left_le_norm_pairedOp (star b) (star a)).trans hflip

private lemma norm_starProjection_le_one (S : Submodule ℂ L2T) [S.HasOrthogonalProjection] :
    ‖S.starProjection‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun f ↦ by
  rw [one_mul, Submodule.starProjection_apply]; exact S.norm_orthogonalProjectionOnto_apply_le f

/-- Upper bound $\|S_{a,b}\| \le \min(\|a\|_\infty + \|b\|_\infty, \sqrt{2}\max(\|a\|_\infty,
\|b\|_\infty))$. -/
theorem norm_pairedOp_le_min (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ‖pairedOp a b‖ ≤ min (‖a‖ + ‖b‖) (Real.sqrt 2 * max ‖a‖ ‖b‖) := by
  refine le_min ?_ ?_
  · rw [pairedOp_def]
    have h1 := (opNorm_comp_le (Lp.multiplicationOperator (E := ℂ) a)
      hardySubmodule.starProjection).trans
      (mul_le_mul_of_nonneg_right (Lp.norm_multiplicationOperator_le a) (norm_nonneg _))
    have h2 := (opNorm_comp_le (Lp.multiplicationOperator (E := ℂ) b)
      hardySubmoduleᗮ.starProjection).trans
      (mul_le_mul_of_nonneg_right (Lp.norm_multiplicationOperator_le b) (norm_nonneg _))
    have hadd := norm_add_le (Lp.multiplicationOperator (E := ℂ) a ∘L hardySubmodule.starProjection)
      (Lp.multiplicationOperator (E := ℂ) b ∘L hardySubmoduleᗮ.starProjection)
    nlinarith [norm_starProjection_le_one hardySubmodule,
      norm_starProjection_le_one hardySubmoduleᗮ, norm_nonneg a, norm_nonneg b]
  · have hm0 : 0 ≤ max ‖a‖ ‖b‖ := le_max_of_le_left (norm_nonneg a)
    refine opNorm_le_bound _ (by positivity) fun f ↦ ?_
    let f₁ := hardySubmodule.starProjection f; let f₂ := hardySubmoduleᗮ.starProjection f
    have hinner : ⟪f₁, f₂⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal
      (Submodule.starProjection_apply_mem _ f) (Submodule.starProjection_apply_mem _ f)
    have hpyth : ‖f₁‖ ^ 2 + ‖f₂‖ ^ 2 = ‖f‖ ^ 2 := by
      have hsum : f₁ + f₂ = f := hardySubmodule.starProjection_add_starProjection_orthogonal f
      simp only [sq, ← hsum, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero f₁ f₂ hinner]
    have hsum_le : ‖f₁‖ + ‖f₂‖ ≤ Real.sqrt 2 * ‖f‖ := le_of_sq_le_sq
      (by rw [mul_pow, Real.sq_sqrt (by norm_num), ← hpyth]; nlinarith [sq_nonneg (‖f₁‖ - ‖f₂‖)])
      (by positivity)
    have hp1 := Lp.norm_multiplicationOperator_apply_le a f₁
    have hp2 := Lp.norm_multiplicationOperator_apply_le b f₂
    rw [Lp.multiplicationOperator_apply] at hp1 hp2
    have hval := (pairedOp_apply a b f).symm ▸ norm_add_le (a • f₁) (b • f₂)
    nlinarith [le_max_left ‖a‖ ‖b‖, le_max_right ‖a‖ ‖b‖, norm_nonneg f₁, norm_nonneg f₂]

/-- Optimal operator norm bounds for $S_{a,b}$. -/
theorem norm_pairedOp_bounds (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    max ‖a‖ ‖b‖ ≤ ‖pairedOp a b‖ ∧ ‖pairedOp a b‖ ≤ min (‖a‖ + ‖b‖) (Real.sqrt 2 * max ‖a‖ ‖b‖) :=
  ⟨max_norm_le_norm_pairedOp a b, norm_pairedOp_le_min a b⟩

/-- Optimal operator norm bounds for $\Sigma_{a,b}$. -/
theorem norm_transposedPairedOp_bounds (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    max ‖a‖ ‖b‖ ≤ ‖transposedPairedOp a b‖ ∧
      ‖transposedPairedOp a b‖ ≤ min (‖a‖ + ‖b‖) (Real.sqrt 2 * max ‖a‖ ‖b‖) := by
  simpa only [← norm_transposedPairedOp_eq_norm_pairedOp_star, norm_star] using
    norm_pairedOp_bounds (star a) (star b)

private lemma norm_fourierLp_natCast (n : ℕ) : ‖fourierLp (T := 1) ∞ (n : ℤ)‖ = 1 := by
  rw [← norm_toeplitz]
  have hiso := isometry_toeplitz_fourierLp_natCast n
  refine le_antisymm (opNorm_le_bound _ zero_le_one fun f ↦ by
    rw [one_mul, hiso.norm_map_of_map_zero (map_zero _)]) ?_
  have h1 := le_opNorm (toeplitz (fourierLp (T := 1) ∞ (n : ℤ))) (hardyBasis 0)
  rwa [hiso.norm_map_of_map_zero (map_zero _), hardyBasis.orthonormal.norm_eq_one 0, mul_one] at h1

private lemma norm_one_linfT : ‖(1 : LinfT)‖ = 1 := by
  have h01 : (fourierLp (T := 1) ∞ 0 : LinfT) = 1 := Lp.ext <| by
    filter_upwards [coeFn_fourierLp (T := 1) ∞ 0, Lp.coeFn_one (E := ℂ) (μ := μT)]
      with t h0 h1; rw [h0, h1, Pi.one_apply, fourier_zero]
  rw [← h01]; exact_mod_cast norm_fourierLp_natCast 0

/-- Sharpness witness for the lower norm bound: $S_{1,1} = I$ attains $\|S_{1,1}\| = 1$. -/
theorem norm_pairedOp_eq_max_witness :
    ‖pairedOp (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) 1‖ =
        max ‖(1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖
          ‖(1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ∧
      ‖pairedOp (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) 1‖ = 1 := by
  have hnorm : ‖pairedOp (1 : LinfT) 1‖ = 1 := by
    rw [pairedOp_self, Lp.norm_multiplicationOperator (E := ℂ) (1 : LinfT), norm_one_linfT]
  exact ⟨by rw [hnorm, norm_one_linfT, max_self], hnorm⟩

/-- Sharpness witness for the upper norm bound: $S_{1,z}$ attains $\|S_{1,z}\| = \sqrt{2}$. -/
theorem norm_pairedOp_eq_sqrt_two_witness :
    ‖pairedOp (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (fourierLp (T := 1) ∞ 1)‖ =
        Real.sqrt 2 *
          max ‖(1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ‖fourierLp (T := 1) ∞ 1‖ ∧
      ‖pairedOp (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (fourierLp (T := 1) ∞ 1)‖ =
        Real.sqrt 2 := by
  have hn1 : ‖(1 : LinfT)‖ = 1 := norm_one_linfT
  have hnz : ‖fourierLp (T := 1) ∞ 1‖ = 1 := by simp
  have hupper : ‖pairedOp (1 : LinfT) (fourierLp (T := 1) ∞ 1)‖ ≤ Real.sqrt 2 := by
    have hle := (norm_pairedOp_le_min (1 : LinfT) (fourierLp (T := 1) ∞ 1)).trans (min_le_right _ _)
    rwa [hn1, hnz, max_self, mul_one] at hle
  let f : L2T := (hardyBasis 0 : L2T) + (negativeHardyBasis 0 : L2T)
  have hf_norm : ‖f‖ = Real.sqrt 2 := by
    have horth : ⟪(hardyBasis 0 : L2T), (negativeHardyBasis 0 : L2T)⟫_ℂ = 0 :=
      Submodule.inner_right_of_mem_orthogonal
        (hardyBasis 0).property (negativeHardyBasis 0).property
    have hsq : ‖f‖ ^ 2 = 2 := by
      simp only [f, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth,
        Submodule.norm_coe, hardyBasis.orthonormal.norm_eq_one 0,
        negativeHardyBasis.orthonormal.norm_eq_one 0]; norm_num
    simpa [Real.sqrt_sq (norm_nonneg f)] using congrArg Real.sqrt hsq
  have hval : pairedOp (1 : LinfT) (fourierLp (T := 1) ∞ 1) f =
      (2 : ℂ) • (hardyBasis 0 : L2T) := by
    rw [pairedOp_apply, map_add, map_add,
      Submodule.starProjection_eq_self_iff.mpr (hardyBasis 0).property,
      starProjection_eq_zero_iff.mpr (negativeHardyBasis 0).property,
      Submodule.starProjection_orthogonal_apply_eq_zero (hardyBasis 0).property,
      Submodule.starProjection_eq_self_iff.mpr (negativeHardyBasis 0).property, add_zero, zero_add,
      one_lpSMul, coe_negativeHardyBasis, coe_hardyBasis, Nat.cast_zero, neg_zero, zero_sub,
      fourierLp_smul_fourierBasis, add_neg_cancel, two_smul]
  have hlower : Real.sqrt 2 ≤ ‖pairedOp (1 : LinfT) (fourierLp (T := 1) ∞ 1)‖ := by
    have hle := le_opNorm (pairedOp (1 : LinfT) (fourierLp (T := 1) ∞ 1)) f
    rw [hval, norm_smul, Complex.norm_ofNat, Submodule.norm_coe,
      hardyBasis.orthonormal.norm_eq_one 0, mul_one, hf_norm] at hle
    conv_lhs at hle => rw [← Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    exact le_of_mul_le_mul_right hle (Real.sqrt_pos.mpr (by norm_num))
  have heq := le_antisymm hupper hlower
  exact ⟨by rw [heq, hn1, hnz, max_self, mul_one], heq⟩

/-! ### 2. Multiplication Operator Characterizations -/

/-- A paired operator $S_{a,b}$ is a multiplication operator $M_\eta$ iff $a = b$. -/
theorem exists_multiplicationOperator_eq_pairedOp_iff
    (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    (∃ η : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)),
      pairedOp a b = Lp.multiplicationOperator (E := ℂ) η) ↔ a = b :=
  ⟨fun ⟨η, hη⟩ ↦ by
      rw [← pairedOp_self η, pairedOp_eq_pairedOp_iff] at hη; exact hη.1.trans hη.2.symm,
    fun h ↦ h ▸ ⟨a, pairedOp_self a⟩⟩

/-- A transposed paired operator $\Sigma_{a,b}$ is a multiplication operator $M_\eta$ iff $a = b$.
-/
theorem exists_multiplicationOperator_eq_transposedPairedOp_iff
    (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    (∃ η : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)),
      transposedPairedOp a b = Lp.multiplicationOperator (E := ℂ) η) ↔ a = b :=
  ⟨fun ⟨η, hη⟩ ↦ by
      rw [← transposedPairedOp_self η, transposedPairedOp_eq_transposedPairedOp_iff] at hη
      exact hη.1.trans hη.2.symm,
    fun h ↦ h ▸ ⟨a, transposedPairedOp_self a⟩⟩

/-! ### 3. Compactness Characterization -/

private lemma eq_zero_of_tendsto_smul_fourierBasis {c : LinfT} {idx : ℕ → ℤ}
    (htend : Tendsto (fun n : ℕ ↦ ‖c • fourierBasis (T := 1) (idx n)‖) cofinite (𝓝 0)) :
    c = 0 := by
  have hconst : ∀ n : ℕ, ‖c • fourierBasis (T := 1) (idx n)‖ =
      ‖c • fourierBasis (T := 1) 0‖ := fun n ↦ by
    rw [show fourierBasis (T := 1) (idx n) = fourierLp (T := 1) ∞ (idx n) • fourierBasis (T := 1) 0
      by rw [fourierLp_smul_fourierBasis, add_zero], lpSMul_lpSMul, mul_comm c _, ← lpSMul_lpSMul,
      ← Lp.multiplicationOperator_apply,
      Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one (ae_norm_fourierLp_eq_one ∞ (idx n))]
  simp_rw [hconst] at htend
  exact eq_zero_of_smul_fourierBasis_eq_zero 0
    (norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds htend))

/-- A paired operator $S_{a,b}$ on $L^2(\mathbb{T})$ is compact if and only if $a = b = 0$. -/
theorem isCompactOperator_pairedOp_iff {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} :
    IsCompactOperator (pairedOp a b) ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun hc ↦ ⟨?_, ?_⟩, fun ⟨ha, hb⟩ ↦ by rw [ha, hb, pairedOp_zero_zero]; exact
    isCompactOperator_zero⟩
  · have htend := ((hardySubmodule.subtypeₗᵢ.orthonormal_comp_iff).mpr
      hardyBasis.orthonormal).tendsto_norm_apply_cofinite hc
    have hfun : (fun i ↦ ‖pairedOp a b ((hardySubmodule.subtypeₗᵢ ∘ hardyBasis) i)‖) =
        fun n : ℕ ↦ ‖a • fourierBasis (T := 1) (n : ℤ)‖ := funext fun n ↦ congrArg norm <| by
      change pairedOp a b (hardyBasis n : L2T) = a • fourierBasis (T := 1) (n : ℤ)
      rw [pairedOp_apply_of_mem_hardySubmodule a b (hardyBasis n).property, coe_hardyBasis]
    rw [hfun] at htend; exact eq_zero_of_tendsto_smul_fourierBasis htend
  · have htend := ((hardySubmoduleᗮ.subtypeₗᵢ.orthonormal_comp_iff).mpr
      negativeHardyBasis.orthonormal).tendsto_norm_apply_cofinite hc
    have hfun : (fun i ↦ ‖pairedOp a b ((hardySubmoduleᗮ.subtypeₗᵢ ∘ negativeHardyBasis) i)‖) =
        fun n : ℕ ↦ ‖b • fourierBasis (T := 1) (-(n : ℤ) - 1)‖ := funext fun n ↦ congrArg norm <| by
      change pairedOp a b (negativeHardyBasis n : L2T) = b • fourierBasis (T := 1) (-(n : ℤ) - 1)
      rw [pairedOp_apply_of_mem_orthogonal a b (negativeHardyBasis n).property,
        coe_negativeHardyBasis]
    rw [hfun] at htend; exact eq_zero_of_tendsto_smul_fourierBasis htend

/-- A transposed paired operator $\Sigma_{a,b}$ on $L^2(\mathbb{T})$ is compact iff $a = b = 0$. -/
theorem isCompactOperator_transposedPairedOp_iff {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} :
    IsCompactOperator (transposedPairedOp a b) ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun hc ↦ ?_, fun ⟨ha, hb⟩ ↦ by rw [ha, hb, transposedPairedOp_zero_zero]; exact
    isCompactOperator_zero⟩
  have hc_adj : IsCompactOperator (pairedOp (star a) (star b)) := by
    rw [← adjoint_transposedPairedOp]; exact hc.adjoint
  obtain ⟨ha', hb'⟩ := isCompactOperator_pairedOp_iff.mp hc_adj
  exact ⟨star_eq_zero.mp ha', star_eq_zero.mp hb'⟩

/-! ### 4. Products of Paired and Transposed Paired Operators -/

private lemma smul_mem_hardySubmodule_of_mem {h : LinfT} (hh : h ∈ hardyMultiplierAlgebra)
    {g : L2T} (hg : g ∈ hardySubmodule) : h • g ∈ hardySubmodule := by
  rw [← (coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hh ⟨g, hg⟩).trans
    (Lp.multiplicationOperator_apply h g)]
  exact (toeplitz h ⟨g, hg⟩).2

private lemma smul_mem_orthogonal_of_mem_coanalytic {h : LinfT}
    (hh : h ∈ coanalyticMultiplierSubalgebra) {g : L2T} (hg : g ∈ hardySubmoduleᗮ) :
    h • g ∈ hardySubmoduleᗮ := by
  have h0 := (dualHankel_eq_zero_iff_star_mem_hardyMultiplierAlgebra h).mpr
    ((mem_coanalyticMultiplierSubalgebra_iff_star h).mp hh)
  have hsplit := coe_dualToeplitz_add_coe_dualHankel h ⟨g, hg⟩
  rw [h0, zero_apply, ZeroMemClass.coe_zero, add_zero] at hsplit
  rw [← hsplit]; exact (dualToeplitz h ⟨g, hg⟩).2

private lemma ae_cancel_sub_shift {a b r : LinfT} (hab : ∀ᵐ t ∂μT, a t ≠ b t) {k : ℤ}
    {e₀ eₙ S₀ Sₙ : L2T} (he : eₙ = fourierLp (T := 1) ∞ k • e₀)
    (h₀ : r • e₀ = (a - b) • S₀) (hₙ : r • eₙ = (a - b) • Sₙ) :
    Sₙ = fourierLp (T := 1) ∞ k • S₀ := by
  have huv : (a - b) • Sₙ = (a - b) • (fourierLp (T := 1) ∞ k • S₀) := by
    rw [← hₙ, he, lpSMul_lpSMul, mul_comm r _, ← lpSMul_lpSMul, h₀, lpSMul_lpSMul,
      mul_comm _ (a - b), ← lpSMul_lpSMul]
  have huv_ae : (((a - b) • Sₙ : L2T) : UnitAddCircle → ℂ) =ᵐ[μT]
      (((a - b) • (fourierLp (T := 1) ∞ k • S₀) : L2T) : UnitAddCircle → ℂ) := by rw [huv]
  apply Lp.ext
  filter_upwards [hab, huv_ae, Lp.coeFn_sub a b, Lp.coeFn_lpSMul (r := 2) (a - b) Sₙ,
    Lp.coeFn_lpSMul (r := 2) (a - b) (fourierLp (T := 1) ∞ k • S₀)] with t hne heq hsub hu hv
  rw [hu, hv, Pi.smul_apply', Pi.smul_apply', smul_eq_mul, smul_eq_mul] at heq
  exact mul_left_cancel₀ (by rw [hsub, Pi.sub_apply, sub_ne_zero]; exact hne) heq

private lemma pairedOp_comp_analytic_part {a b a' c : LinfT} (hab : ∀ᵐ t ∂μT, a t ≠ b t)
    (hpos : ∀ n : ℕ, (c - a * a') • (hardyBasis n : L2T) =
      -((a - b) • hardySubmoduleᗮ.starProjection (a' • (hardyBasis n : L2T)))) :
    a' ∈ hardyMultiplierAlgebra ∧ c = a * a' := by
  let g₀ : L2T := hardySubmoduleᗮ.starProjection (a' • (hardyBasis 0 : L2T))
  have hneg : ∀ n : ℕ, (-(c - a * a')) • (hardyBasis n : L2T) =
      (a - b) • hardySubmoduleᗮ.starProjection (a' • (hardyBasis n : L2T)) := fun n ↦ by
    rw [neg_lpSMul, hpos n, neg_neg]
  have hg₀_shift : ∀ n : ℕ, hardySubmoduleᗮ.starProjection (a' • (hardyBasis n : L2T)) =
      fourierLp (T := 1) ∞ (n : ℤ) • g₀ := fun n ↦ ae_cancel_sub_shift hab (by
    rw [coe_hardyBasis, coe_hardyBasis, Nat.cast_zero, fourierLp_smul_fourierBasis, add_zero])
    (hneg 0) (hneg n)
  have hg₀_zero : g₀ = 0 := congrArg Subtype.val (show
      (⟨g₀, Submodule.starProjection_apply_mem _ _⟩ : ↥hardySubmoduleᗮ) = 0 from
    negativeHardyBasis.repr.injective (lp.ext (funext fun m ↦ by
      rw [map_zero negativeHardyBasis.repr, lp.coeFn_zero, Pi.zero_apply, negativeHardyBasis_repr]
      have hcoeff := congrArg (fun f : L2T ↦ fourierCoeff (f : UnitAddCircle → ℂ) 0)
        (hg₀_shift (m + 1))
      have hzero : fourierCoeff (hardySubmoduleᗮ.starProjection
          (a' • (hardyBasis (m + 1) : L2T)) : UnitAddCircle → ℂ) 0 = 0 :=
        (mem_hardySubmodule_orthogonal_iff _).mp (Submodule.starProjection_apply_mem _ _) 0
      rw [hzero, fourierCoeff_fourierLp_smul, Nat.cast_add, Nat.cast_one,
        show (0 : ℤ) - ((m : ℤ) + 1) = -(m : ℤ) - 1 by ring] at hcoeff; exact hcoeff.symm)))
  refine ⟨(mem_hardyMultiplierAlgebra_iff a').mpr fun k hk ↦ ?_, ?_⟩
  · simpa only [coe_hardyBasis, Nat.cast_zero, fourierCoeff_smul_fourierBasis, sub_zero] using
      (mem_hardySubmodule_iff _).mp (starProjection_orthogonal_eq_zero_iff.mp hg₀_zero) k hk
  · have hr : (c - a * a') • (hardyBasis 0 : L2T) = 0 := by
      rw [hpos 0]; change -((a - b) • g₀) = 0; rw [hg₀_zero, lpSMul_zero, neg_zero]
    rw [coe_hardyBasis] at hr; exact sub_eq_zero.mp (eq_zero_of_smul_fourierBasis_eq_zero 0 hr)

private lemma star_mul_linf (x y : LinfT) : star (x * y) = star x * star y := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (x * y), Lp.coeFn_mul x y, Lp.coeFn_mul (star x) (star y),
    Lp.coeFn_star x, Lp.coeFn_star y] with t hst hmul hmul2 hsx hsy
  rw [hst, Pi.star_apply, hmul, Pi.mul_apply, star_mul', hmul2, Pi.mul_apply, hsx, hsy,
    Pi.star_apply, Pi.star_apply, mul_comm]

private lemma l2ConjFlip_pairedOp_l2ConjFlip (x y : LinfT) (f : L2T) :
    l2ConjFlip (pairedOp x y (l2ConjFlip f)) = pairedOp (star y) (star x) f := by
  have hs := (star_pairedOp_apply x y (l2ConjFlip f)).1
  rw [l2ConjFlip_involutive] at hs
  have hmul := congrArg (fourierLp (T := 1) ∞ (-1) • ·) hs
  have hprod : (fourierLp (T := 1) ∞ (-1) * fourierLp (T := 1) ∞ 1 : LinfT) = 1 := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_mul (fourierLp (T := 1) ∞ (-1)) (fourierLp (T := 1) ∞ 1),
      coeFn_fourierLp (T := 1) ∞ (-1), coeFn_fourierLp (T := 1) ∞ 1,
      Lp.coeFn_one (E := ℂ) (μ := μT)] with t hm h_1 h1 h_one
    rw [hm, Pi.mul_apply, h_1, h1, h_one, Pi.one_apply, ← fourier_add, neg_add_cancel,
      fourier_zero]
  rwa [lpSMul_lpSMul, hprod, one_lpSMul, ← l2ConjFlip_def] at hmul

/-- Characterization of when $S_{a,b} S_{\tilde a, \tilde b} = S_{c,d}$ when $a \ne b$ a.e. -/
theorem pairedOp_comp_eq_pairedOp_iff
    {a b a' b' c d : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hab : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ b t) :
    pairedOp a b ∘L pairedOp a' b' = pairedOp c d ↔
      a' ∈ hardyMultiplierAlgebra ∧ b' ∈ coanalyticMultiplierSubalgebra ∧
        c = a * a' ∧ d = b * b' := by
  have hleft : ∀ {x y x' y' u v : LinfT}, (∀ᵐ t ∂μT, x t ≠ y t) →
      pairedOp x y ∘L pairedOp x' y' = pairedOp u v → x' ∈ hardyMultiplierAlgebra ∧ u = x * x' := by
    intro x y x' y' u v hxy heq
    refine pairedOp_comp_analytic_part hxy fun n ↦ ?_
    have h1 := congrArg (fun T : L2T →L[ℂ] L2T ↦ T (hardyBasis n : L2T))
      (pairedOp_comp_sub_pairedOp_mul x y x' y')
    rw [heq] at h1
    simpa only [sub_apply, comp_apply, Lp.multiplicationOperator_apply, ← pairedOp_sub,
      pairedOp_apply, Submodule.starProjection_eq_self_iff.mpr (hardyBasis n).property,
      Submodule.starProjection_orthogonal_apply_eq_zero (hardyBasis n).property,
      lpSMul_zero, add_zero, map_zero, zero_sub, lpSMul_neg] using h1
  constructor
  · intro heq
    obtain ⟨ha', hc⟩ := hleft hab heq
    have hba : ∀ᵐ t ∂μT, (star b) t ≠ (star a) t := by
      filter_upwards [hab, Lp.coeFn_star a, Lp.coeFn_star b] with t hne ha_s hb_s
      rw [ha_s, hb_s, Pi.star_apply, Pi.star_apply]; exact fun h ↦ hne (star_injective h.symm)
    have hflip : pairedOp (star b) (star a) ∘L pairedOp (star b') (star a') =
        pairedOp (star d) (star c) := ContinuousLinearMap.ext fun f ↦ by
      have heq_f := congrArg (fun T : L2T →L[ℂ] L2T ↦ l2ConjFlip (T (l2ConjFlip f))) heq
      dsimp only [comp_apply] at heq_f
      have h1 : l2ConjFlip (pairedOp a b (pairedOp a' b' (l2ConjFlip f))) =
          pairedOp (star b) (star a) (pairedOp (star b') (star a') f) := by
        calc l2ConjFlip (pairedOp a b (pairedOp a' b' (l2ConjFlip f)))
            = l2ConjFlip
                (pairedOp a b (l2ConjFlip (l2ConjFlip (pairedOp a' b' (l2ConjFlip f))))) := by
              rw [l2ConjFlip_involutive]
          _ = pairedOp (star b) (star a) (l2ConjFlip (pairedOp a' b' (l2ConjFlip f))) :=
              l2ConjFlip_pairedOp_l2ConjFlip a b _
          _ = pairedOp (star b) (star a) (pairedOp (star b') (star a') f) := by
              rw [l2ConjFlip_pairedOp_l2ConjFlip a' b' f]
      dsimp only [comp_apply]
      rw [← h1, heq_f, l2ConjFlip_pairedOp_l2ConjFlip c d f]
    obtain ⟨hsb', hsd⟩ := hleft hba hflip
    exact ⟨ha', (mem_coanalyticMultiplierSubalgebra_iff_star b').mpr hsb', hc,
      star_injective (by rwa [star_mul_linf])⟩
  · rintro ⟨ha', hb', rfl, rfl⟩
    rw [← sub_eq_zero, pairedOp_comp_sub_pairedOp_mul]
    refine ContinuousLinearMap.ext fun f ↦ ?_
    simp only [comp_apply, sub_apply, Lp.multiplicationOperator_apply,
      starProjection_eq_zero_iff.mpr
        (smul_mem_orthogonal_of_mem_coanalytic hb' (Submodule.starProjection_apply_mem _ f)),
      Submodule.starProjection_orthogonal_apply_eq_zero
        (smul_mem_hardySubmodule_of_mem ha' (Submodule.starProjection_apply_mem _ f)),
      sub_self, lpSMul_zero, zero_apply]

/-- Existence characterization for $S_{a,b} S_{\tilde a, \tilde b}$ to be paired when $a \ne b$
almost everywhere. -/
theorem exists_pairedOp_eq_comp_iff {a b a' b' : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hab : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ b t) :
    (∃ c d : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)),
      pairedOp a b ∘L pairedOp a' b' = pairedOp c d) ↔
      a' ∈ hardyMultiplierAlgebra ∧ b' ∈ coanalyticMultiplierSubalgebra :=
  ⟨fun ⟨_, _, hcd⟩ ↦ let h := (pairedOp_comp_eq_pairedOp_iff hab).mp hcd; ⟨h.1, h.2.1⟩,
    fun ⟨ha', hb'⟩ ↦ ⟨a * a', b * b', (pairedOp_comp_eq_pairedOp_iff hab).mpr ⟨ha', hb', rfl, rfl⟩⟩⟩

/-- Product characterization $S_{a,b} S_{\tilde a, \tilde b} = S_{c,d}$ for nondegenerate $(a,b)$.
-/
theorem pairedOp_comp_eq_pairedOp_iff_of_isNondegeneratePair
    {a b a' b' c d : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hab : IsNondegeneratePair a b) :
    pairedOp a b ∘L pairedOp a' b' = pairedOp c d ↔
      a' ∈ hardyMultiplierAlgebra ∧ b' ∈ coanalyticMultiplierSubalgebra ∧
        c = a * a' ∧ d = b * b' := pairedOp_comp_eq_pairedOp_iff hab.ae_ne

/-- Existence characterization for $S_{a,b} S_{\tilde a, \tilde b}$ to be paired for nondegenerate
$(a,b)$. -/
theorem exists_pairedOp_eq_comp_iff_of_isNondegeneratePair
    {a b a' b' : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hab : IsNondegeneratePair a b) :
    (∃ c d : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)),
      pairedOp a b ∘L pairedOp a' b' = pairedOp c d) ↔
      a' ∈ hardyMultiplierAlgebra ∧ b' ∈ coanalyticMultiplierSubalgebra :=
  exists_pairedOp_eq_comp_iff hab.ae_ne

/-- Characterization of when $\Sigma_{a,b} \Sigma_{\tilde a, \tilde b} = \Sigma_{c,d}$ when
$\tilde a \ne \tilde b$ almost everywhere. -/
theorem transposedPairedOp_comp_eq_transposedPairedOp_iff
    {a b a' b' c d : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha'b' : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a' t ≠ b' t) :
    transposedPairedOp a b ∘L transposedPairedOp a' b' = transposedPairedOp c d ↔
      a ∈ coanalyticMultiplierSubalgebra ∧ b ∈ hardyMultiplierAlgebra ∧
        c = a * a' ∧ d = b * b' := by
  have hstar_ne : ∀ᵐ t ∂μT, (star a') t ≠ (star b') t := by
    filter_upwards [ha'b', Lp.coeFn_star a', Lp.coeFn_star b'] with t hne hsa hsb
    rw [hsa, hsb, Pi.star_apply, Pi.star_apply]; exact fun heq ↦ hne (star_injective heq)
  have hadj_iff : transposedPairedOp a b ∘L transposedPairedOp a' b' = transposedPairedOp c d ↔
      pairedOp (star a') (star b') ∘L pairedOp (star a) (star b) = pairedOp (star c) (star d) :=
    ⟨fun h ↦ by
        have h1 := congrArg ContinuousLinearMap.adjoint h
        rwa [ContinuousLinearMap.adjoint_comp, adjoint_transposedPairedOp,
          adjoint_transposedPairedOp, adjoint_transposedPairedOp] at h1,
      fun h ↦ by
        simpa only [ContinuousLinearMap.adjoint_comp, adjoint_pairedOp, star_star] using
          congrArg ContinuousLinearMap.adjoint h⟩
  rw [hadj_iff, pairedOp_comp_eq_pairedOp_iff hstar_ne,
    ← mem_coanalyticMultiplierSubalgebra_iff_star a, star_mem_coanalyticMultiplierSubalgebra_iff b]
  refine ⟨fun ⟨ha, hb, hc, hd⟩ ↦ ⟨ha, hb,
    star_injective (by rwa [star_mul_linf, mul_comm (star a)]),
    star_injective (by rwa [star_mul_linf, mul_comm (star b)])⟩, fun ⟨ha, hb, hc, hd⟩ ↦ ?_⟩
  subst hc hd; exact ⟨ha, hb, by rw [star_mul_linf, mul_comm], by rw [star_mul_linf, mul_comm]⟩

/-- Existence characterization for $\Sigma_{a,b} \Sigma_{\tilde a, \tilde b}$ to be transposed
paired when $\tilde a \ne \tilde b$ almost everywhere. -/
theorem exists_transposedPairedOp_eq_comp_iff
    {a b a' b' : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha'b' : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a' t ≠ b' t) :
    (∃ c d : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)),
      transposedPairedOp a b ∘L transposedPairedOp a' b' = transposedPairedOp c d) ↔
      a ∈ coanalyticMultiplierSubalgebra ∧ b ∈ hardyMultiplierAlgebra :=
  ⟨fun ⟨_, _, hcd⟩ ↦ let h := (transposedPairedOp_comp_eq_transposedPairedOp_iff ha'b').mp hcd
      ⟨h.1, h.2.1⟩,
    fun ⟨ha, hb⟩ ↦ ⟨a * a', b * b',
      (transposedPairedOp_comp_eq_transposedPairedOp_iff ha'b').mpr ⟨ha, hb, rfl, rfl⟩⟩⟩

/-- Product characterization $\Sigma_{a,b} \Sigma_{\tilde a, \tilde b} = \Sigma_{c,d}$ for
nondegenerate $(\tilde a, \tilde b)$. -/
theorem transposedPairedOp_comp_eq_iff_of_isNondegeneratePair
    {a b a' b' c d : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha'b' : IsNondegeneratePair a' b') :
    transposedPairedOp a b ∘L transposedPairedOp a' b' = transposedPairedOp c d ↔
      a ∈ coanalyticMultiplierSubalgebra ∧ b ∈ hardyMultiplierAlgebra ∧
        c = a * a' ∧ d = b * b' := transposedPairedOp_comp_eq_transposedPairedOp_iff ha'b'.ae_ne

/-- Existence characterization for $\Sigma_{a,b} \Sigma_{\tilde a, \tilde b}$ to be transposed
paired when $(\tilde a, \tilde b)$ is nondegenerate. -/
theorem exists_transposedPairedOp_eq_comp_iff_of_isNondegeneratePair
    {a b a' b' : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (ha'b' : IsNondegeneratePair a' b') :
    (∃ c d : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)),
      transposedPairedOp a b ∘L transposedPairedOp a' b' = transposedPairedOp c d) ↔
      a ∈ coanalyticMultiplierSubalgebra ∧ b ∈ hardyMultiplierAlgebra :=
  exists_transposedPairedOp_eq_comp_iff ha'b'.ae_ne

/-- Zero-product characterization $S_{a,b} S_{\tilde a, \tilde b} = 0$ when $a \ne b$ a.e. -/
theorem pairedOp_comp_eq_zero_iff {a b a' b' : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hab : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ b t) :
    pairedOp a b ∘L pairedOp a' b' = 0 ↔
      a' ∈ hardyMultiplierAlgebra ∧ b' ∈ coanalyticMultiplierSubalgebra ∧
        a * a' = 0 ∧ b * b' = 0 := by
  rw [← pairedOp_zero_zero, pairedOp_comp_eq_pairedOp_iff hab]
  simp only [eq_comm (a := (0 : LinfT))]

/-- Zero-product characterization $S_{a,b} S_{\tilde a, \tilde b} = 0$ for nondegenerate $(a,b)$.
-/
theorem pairedOp_comp_eq_zero_iff_of_isNondegeneratePair
    {a b a' b' : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hab : IsNondegeneratePair a b) :
    pairedOp a b ∘L pairedOp a' b' = 0 ↔
      a' ∈ hardyMultiplierAlgebra ∧ b' ∈ coanalyticMultiplierSubalgebra ∧
        a * a' = 0 ∧ b * b' = 0 := pairedOp_comp_eq_zero_iff hab.ae_ne

/-- Concrete non-vacuous witness $S_{0,1} S_{1,0} = P^- P^+ = 0$ with $0 \ne 1$ a.e. -/
theorem pairedOp_comp_eq_zero_witness :
    pairedOp (0 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) 1 ∘L
      pairedOp (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) 0 = 0 ∧
      (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
        (0 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) t ≠
          (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) t) := by
  have h01 : ∀ᵐ t ∂μT, (0 : LinfT) t ≠ (1 : LinfT) t := by
    filter_upwards [Lp.coeFn_zero ℂ ∞ μT, Lp.coeFn_one (E := ℂ) (μ := μT)] with t h0 h1
    rw [h0, h1, Pi.zero_apply, Pi.one_apply]; exact zero_ne_one
  exact ⟨(pairedOp_comp_eq_zero_iff h01).mpr ⟨one_mem hardyMultiplierAlgebra,
    zero_mem coanalyticMultiplierSubalgebra, zero_mul 1, mul_zero 1⟩, h01⟩

/-- For a nondegenerate pair $(a,b)$ and a standing pair $(\tilde a, \tilde b)$, the product
$S_{a,b} S_{\tilde a, \tilde b}$ is nonzero. -/
theorem pairedOp_comp_ne_zero_of_isNondegeneratePair
    {a b a' b' : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hab : IsNondegeneratePair a b) (ha'b' : IsStandingPair a' b') :
    pairedOp a b ∘L pairedOp a' b' ≠ 0 := by
  intro h0
  obtain ⟨_, _, haa', _⟩ := (pairedOp_comp_eq_zero_iff hab.ae_ne).mp h0
  have haa'_ae : ((a * a' : LinfT) : UnitAddCircle → ℂ) =ᵐ[μT] 0 := haa' ▸ Lp.coeFn_zero ℂ ∞ μT
  obtain ⟨t, hat, ha't, hmul, hzero⟩ :=
    ((isStandingPair_iff.mp (isNondegeneratePair_iff.mp hab).1).1.and
      ((isStandingPair_iff.mp ha'b').1.and ((Lp.coeFn_mul a a').and haa'_ae))).exists
  rw [hmul, Pi.mul_apply] at hzero; exact (mul_ne_zero hat ha't) hzero

/-! ### 5. Adjoint Pairedness and Self-Adjointness -/

private lemma starProjection_fourierLp_neg_one_smul (u : L2T) :
    fourierLp (T := 1) ∞ (-1) • hardySubmodule.starProjection u -
        hardySubmodule.starProjection (fourierLp (T := 1) ∞ (-1) • u) =
      fourierCoeff (u : UnitAddCircle → ℂ) 0 • fourierBasis (T := 1) (-1) := by
  apply fourierBasis.repr.injective; ext n
  rw [map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    fourierBasis_repr, fourierBasis_repr, fourierBasis_repr, fourierCoeff_fourierLp_smul,
    fourierCoeff_hardySubmodule_starProjection, fourierCoeff_hardySubmodule_starProjection,
    fourierCoeff_fourierLp_smul, coe_fourierBasis, fourierCoeff_fourierLp,
    show n - -1 = n + 1 by ring]
  by_cases hn : n = -1
  · subst hn; norm_num
  · split_ifs <;> first | omega | simp

private lemma star_algebraMap_linfT (k : ℂ) :
    star (algebraMap ℂ LinfT k) = algebraMap ℂ LinfT (star k) := by
  rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one, ← Algebra.algebraMap_eq_smul_one]

private lemma algebraMap_lpSMul (k : ℂ) (f : L2T) : algebraMap ℂ LinfT k • f = k • f := by
  rw [← Lp.multiplicationOperator_apply, Lp.multiplicationOperator_algebraMap, smul_apply,
    ContinuousLinearMap.id_apply]

private lemma pairedOp_add_algebraMap_eq_transposedPairedOp (d : LinfT) (k : ℂ) :
    pairedOp (d + algebraMap ℂ LinfT k) d = transposedPairedOp (d + algebraMap ℂ LinfT k) d := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have hsplit1 : d • hardySubmodule.starProjection f + d • hardySubmoduleᗮ.starProjection f =
      d • f := by rw [← lpSMul_add, hardySubmodule.starProjection_add_starProjection_orthogonal]
  have hsplit2 := hardySubmodule.starProjection_add_starProjection_orthogonal (d • f)
  rw [pairedOp_apply, transposedPairedOp_apply, add_lpSMul, add_lpSMul, map_add,
    algebraMap_lpSMul, algebraMap_lpSMul, map_smul]
  conv_lhs => rw [add_assoc, add_comm (k • _), ← add_assoc, hsplit1]
  conv_rhs => rw [add_assoc, add_comm (k • _), ← add_assoc, hsplit2]

/-- Exact characterization of when $S_{a,b}^* = S_{c,d}$: this holds iff
$a - b \in \mathbb{C}\cdot 1$, $c = \bar a$, and $d = \bar b$. -/
theorem adjoint_pairedOp_eq_pairedOp_iff
    (a b c d : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ContinuousLinearMap.adjoint (pairedOp a b) = pairedOp c d ↔
      a - b ∈ Set.range (algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) ∧
        c = star a ∧ d = star b := by
  constructor
  · intro heq
    rw [adjoint_pairedOp] at heq
    let e0 : L2T := (hardyBasis 0 : L2T); let em1 : L2T := (negativeHardyBasis 0 : L2T)
    have hem1_eq : em1 = fourierBasis (T := 1) (-1) := by
      dsimp [em1]; rw [coe_negativeHardyBasis]; simp
    have hem1_shift : em1 = fourierLp (T := 1) ∞ (-1) • e0 := by
      rw [hem1_eq, show e0 = fourierBasis (T := 1) 0 from coe_hardyBasis 0,
        fourierLp_smul_fourierBasis, add_zero]
    have h_f1 := congrArg (fun T : L2T →L[ℂ] L2T ↦ T e0) heq
    rw [transposedPairedOp_apply,
      pairedOp_apply_of_mem_hardySubmodule c d (hardyBasis 0).property] at h_f1
    have h_fz := congrArg (fun T : L2T →L[ℂ] L2T ↦ T em1) heq
    rw [transposedPairedOp_apply,
      pairedOp_apply_of_mem_orthogonal c d (negativeHardyBasis 0).property] at h_fz
    let u : L2T := star a • e0; let v : L2T := star b • e0
    let k : ℂ := fourierCoeff (u : UnitAddCircle → ℂ) 0 - fourierCoeff (v : UnitAddCircle → ℂ) 0
    have hsum_diff : fourierLp (T := 1) ∞ (-1) •
          (hardySubmodule.starProjection u + hardySubmoduleᗮ.starProjection v) -
        (hardySubmodule.starProjection (star a • em1) +
          hardySubmoduleᗮ.starProjection (star b • em1)) = k • em1 := by
      have hQ1 := eq_sub_of_add_eq' (hardySubmodule.starProjection_add_starProjection_orthogonal
        (fourierLp (T := 1) ∞ (-1) • v))
      have hQ2 := eq_sub_of_add_eq' (hardySubmodule.starProjection_add_starProjection_orthogonal v)
      rw [show fourierLp (T := 1) ∞ (-1) •
              (hardySubmodule.starProjection u + hardySubmoduleᗮ.starProjection v) -
            (hardySubmodule.starProjection (star a • em1) +
              hardySubmoduleᗮ.starProjection (star b • em1)) =
            (fourierLp (T := 1) ∞ (-1) • hardySubmodule.starProjection u -
              hardySubmodule.starProjection (fourierLp (T := 1) ∞ (-1) • u)) -
            (fourierLp (T := 1) ∞ (-1) • hardySubmodule.starProjection v -
              hardySubmodule.starProjection (fourierLp (T := 1) ∞ (-1) • v)) by
          rw [show star a • em1 = fourierLp (T := 1) ∞ (-1) • u by
            rw [hem1_shift, lpSMul_lpSMul, mul_comm (star a) _, ← lpSMul_lpSMul],
            show star b • em1 = fourierLp (T := 1) ∞ (-1) • v by
            rw [hem1_shift, lpSMul_lpSMul, mul_comm (star b) _, ← lpSMul_lpSMul],
            hQ1, hQ2, lpSMul_add, lpSMul_sub]; abel,
        starProjection_fourierLp_neg_one_smul u, starProjection_fourierLp_neg_one_smul v,
        ← hem1_eq, ← sub_smul]
    have hc_eq : c = d + algebraMap ℂ LinfT k := by
      rw [h_f1, lpSMul_lpSMul, mul_comm (fourierLp (T := 1) ∞ (-1)) c, ← lpSMul_lpSMul,
        ← hem1_shift, h_fz, ← sub_lpSMul, ← algebraMap_lpSMul k em1, hem1_eq] at hsum_diff
      have hcd : (c - d - algebraMap ℂ LinfT k) • fourierBasis (T := 1) (-1) = 0 := by
        rw [sub_lpSMul, hsum_diff, sub_self]
      have h1 := eq_add_of_sub_eq (sub_eq_zero.mp (eq_zero_of_smul_fourierBasis_eq_zero (-1) hcd))
      rwa [add_comm] at h1
    rw [hc_eq, pairedOp_add_algebraMap_eq_transposedPairedOp,
      transposedPairedOp_eq_transposedPairedOp_iff] at heq
    obtain ⟨hsa, hsb⟩ := heq
    exact ⟨⟨star k, (by rw [show a - b = star (star a - star b) by
      rw [star_sub, star_star, star_star], hsa, hsb, add_sub_cancel_left,
      star_algebraMap_linfT] : a - b = algebraMap ℂ LinfT (star k)).symm⟩,
      by rw [hc_eq, hsa], hsb.symm⟩
  · rintro ⟨⟨k, hk⟩, rfl, rfl⟩
    rw [adjoint_pairedOp, show star a = star b + algebraMap ℂ LinfT (star k) by
      rw [show star a = star (b + (a - b)) by rw [add_sub_cancel], star_add, ← hk,
        star_algebraMap_linfT], ← pairedOp_add_algebraMap_eq_transposedPairedOp]

/-- A paired operator $S_{a,b}$ has a paired adjoint iff $a - b \in \mathbb{C}\cdot 1$. -/
theorem exists_pairedOp_eq_adjoint_pairedOp_iff
    (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    (∃ c d : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)),
      ContinuousLinearMap.adjoint (pairedOp a b) = pairedOp c d) ↔
      a - b ∈ Set.range (algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) :=
  ⟨fun ⟨c, d, hcd⟩ ↦ ((adjoint_pairedOp_eq_pairedOp_iff a b c d).mp hcd).1,
    fun h ↦ ⟨star a, star b, (adjoint_pairedOp_eq_pairedOp_iff a b (star a) (star b)).mpr
      ⟨h, rfl, rfl⟩⟩⟩

/-- When $a - b \in \mathbb{C}\cdot 1$, the adjoint $S_{a,b}^*$ equals $S_{\bar a, \bar b}$. -/
theorem adjoint_pairedOp_eq_pairedOp_star_of_sub_mem_range
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (h : a - b ∈ Set.range (algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))))) :
    ContinuousLinearMap.adjoint (pairedOp a b) = pairedOp (star a) (star b) :=
  (adjoint_pairedOp_eq_pairedOp_iff a b (star a) (star b)).mpr ⟨h, rfl, rfl⟩

/-- A paired operator $S_{a,b}$ is self-adjoint iff $\bar a = a$, $\bar b = b$, and
$a - b \in \mathbb{R}\cdot 1$. -/
theorem isSelfAdjoint_pairedOp_iff (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    IsSelfAdjoint (pairedOp a b) ↔
      star a = a ∧ star b = b ∧
        ∃ r : ℝ, a - b = algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (r : ℂ) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, adjoint_pairedOp_eq_pairedOp_iff]
  refine ⟨fun ⟨⟨k, hk⟩, ha, hb⟩ ↦ ?_, fun ⟨ha, hb, r, hr⟩ ↦ ⟨⟨(r : ℂ), hr.symm⟩, ha.symm, hb.symm⟩⟩
  have hk_eq : algebraMap ℂ LinfT (star k) = algebraMap ℂ LinfT k := by
    rw [← star_algebraMap_linfT, hk, star_sub, ha.symm, hb.symm]
  have hae : (algebraMap ℂ LinfT (star k) : UnitAddCircle → ℂ) =ᵐ[μT]
      (algebraMap ℂ LinfT k : UnitAddCircle → ℂ) := by rw [hk_eq]
  obtain ⟨t, ht, h1, h2⟩ := (hae.and ((Lp.coeFn_algebraMap (R := ℂ) (μ := μT) (star k)).and
    (Lp.coeFn_algebraMap (R := ℂ) (μ := μT) k))).exists
  rw [h1, h2] at ht
  have hk_conj : star k = k := by simpa only [Algebra.algebraMap_self, RingHom.id_apply] using ht
  have him : k.im = 0 := by
    have h_im := congrArg Complex.im hk_conj
    simp only [RCLike.star_def, Complex.conj_im] at h_im; linarith
  refine ⟨ha.symm, hb.symm, k.re, ?_⟩
  rw [← hk]; congr 1; apply Complex.ext <;> simp [him]

/-- A transposed paired operator $\Sigma_{a,b}$ is self-adjoint iff $\bar a = a$, $\bar b = b$, and
$a - b \in \mathbb{R}\cdot 1$. -/
theorem isSelfAdjoint_transposedPairedOp_iff
    (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    IsSelfAdjoint (transposedPairedOp a b) ↔
      star a = a ∧ star b = b ∧
        ∃ r : ℝ, a - b = algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (r : ℂ) := by
  have his : IsSelfAdjoint (transposedPairedOp a b) ↔
      IsSelfAdjoint (pairedOp (star a) (star b)) := by
    simp only [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, adjoint_transposedPairedOp,
      adjoint_pairedOp, star_star, eq_comm]
  simp_rw [his, isSelfAdjoint_pairedOp_iff, star_star]
  exact ⟨fun ⟨ha, hb, r, hr⟩ ↦ ⟨ha.symm, hb.symm, r, by rw [← ha, ← hb] at hr; exact hr⟩,
    fun ⟨ha, hb, r, hr⟩ ↦ ⟨ha.symm, hb.symm, r, by rw [ha, hb]; exact hr⟩⟩

end Papers.arxiv_2408_14120
