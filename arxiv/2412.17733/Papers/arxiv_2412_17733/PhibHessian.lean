module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy E. Faver, Hermen Jan Hupkes, J.
   Douglas Wright, "Small-amplitude periodic traveling waves in dimer Fermi-Pasta-Ulam-Tsingou
   lattices", arXiv:2412.17733, https://arxiv.org/abs/2412.17733v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_17733.GradientProperties
public import Papers.arxiv_2412_17733.LinearAnalysisProofs
public import Papers.arxiv_2412_17733.Quantitative
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Base-Space Derivatives and Uniform Second-Derivative Estimates for `Phib`

This module formalizes under standard Lean axioms the Lipschitz and norm estimates for `linL`,
`linLPrime`, and `nub1`, identifies `quantLinOp` and `quantLinDeriv` for `Phib`, and constructs
the explicit second spatial Fréchet derivative `PhibSecondFDeriv` together with uniform
zero-derivative-loss norm and Lipschitz bounds on bounded balls in `SobolevPair 2`.

## Main declarations

* `Papers.arxiv_2412_17733.norm_linL_sub_le`, `norm_nub1_le`, `norm_linLPrime_le`
* `Papers.arxiv_2412_17733.fderiv_Phib_zero_eq_linL`, `deriv_linL_eq_linLPrime`
* `Papers.arxiv_2412_17733.PhibSecondFDeriv`, `hasFDerivAt_fderiv_Phib_fst`,
  `quantHessian_Phib_eq`, `norm_PhibSecondFDeriv_le`, `norm_PhibSecondFDeriv_sub_le`,
  `continuous_PhibSecondFDeriv`, `continuous_quantHessian_Phib`

## Source correspondence

* `arXiv:2412.17733v1`, Section 6.2 (`sec: app of abstract quant`) and Appendices A.4–A.5:
  base-space frequency derivative bounds and uniform `H²` Hessian estimates for `Phib_c`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real Sobolev Topology TauCeti
open scoped InnerProductSpace NNReal Sobolev.CircleRealSobolev

namespace Papers.arxiv_2412_17733

section Helpers

private theorem pair_ext {s : ℝ} {a b : SobolevPair s} (h1 : a.fst = b.fst) (h2 : a.snd = b.snd) :
    a = b :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

private theorem norm_fst_le {s : ℝ} (p : SobolevPair s) : ‖p.fst‖ ≤ ‖p‖ :=
  (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 <| by
    rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖p.snd‖]

private theorem norm_snd_le {s : ℝ} (p : SobolevPair s) : ‖p.snd‖ ≤ ‖p‖ :=
  (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 <| by
    rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖p.fst‖]

private theorem norm_pair_le_two_mul {s : ℝ} {p : SobolevPair s} {B : ℝ} (hB : 0 ≤ B)
    (h1 : ‖p.fst‖ ≤ B) (h2 : ‖p.snd‖ ≤ B) : ‖p‖ ≤ 2 * B :=
  (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 <| by
    rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2, pow_le_pow_left₀ (norm_nonneg _) h2 2,
      sq_nonneg B]

private theorem contDiff_deriv_nat {n : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ (n + 1 : ℕ) g) :
    ContDiff ℝ n (deriv g) :=
  (by exact_mod_cast hg : ContDiff ℝ ((n : WithTop ℕ∞) + 1) g).deriv'

private theorem contDiff_deriv_top {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv g) :=
  contDiff_infty.2 fun n ↦ contDiff_deriv_nat (contDiff_infty.1 hg (n + 1))

private theorem opNorm_pairOffDiagCLM_le {r s : ℝ}
    (T₁ T₂ : CircleRealSobolev s →L[ℝ] CircleRealSobolev r) :
    ‖pairOffDiagCLM T₁ T₂‖ ≤ max ‖T₁‖ ‖T₂‖ := by
  have hm : 0 ≤ max ‖T₁‖ ‖T₂‖ := le_max_of_le_left (norm_nonneg T₁)
  refine ContinuousLinearMap.opNorm_le_bound _ hm fun φ ↦
    (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hm (norm_nonneg φ)) two_ne_zero).1 ?_
  rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2 (x := φ),
    pairOffDiagCLM_apply]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  have h1 : ‖T₁ φ.snd‖ ^ 2 ≤ (max ‖T₁‖ ‖T₂‖) ^ 2 * ‖φ.snd‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((T₁.le_opNorm φ.snd).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) 2
  have h2 : ‖T₂ φ.fst‖ ^ 2 ≤ (max ‖T₁‖ ‖T₂‖) ^ 2 * ‖φ.fst‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((T₂.le_opNorm φ.fst).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))) 2
  linarith

private theorem opNorm_mulMassMatrix_comp_pairSecondDeriv_le {r s : ℝ} (h : r + 2 ≤ s) (m : ℝ) :
    ‖(mulMassMatrix (s := r) m).comp (pairSecondDeriv h)‖ ≤ max 1 |m| := by
  have hid : ‖ContinuousLinearMap.id ℝ (CircleRealSobolev r)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun φ ↦ ?_
  rw [ContinuousLinearMap.comp_apply]
  have h2 : max ‖ContinuousLinearMap.id ℝ (CircleRealSobolev r)‖
      ‖m • ContinuousLinearMap.id ℝ (CircleRealSobolev r)‖ ≤ max 1 |m| :=
    max_le (hid.trans (le_max_left _ _)) <| by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg m) hid).trans (le_max_right _ _)
  exact (norm_pairDiagCLM_apply_le _ _ _).trans (mul_le_mul h2
    ((norm_pairDeriv_le _ _).trans (norm_pairDeriv_le _ _)) (norm_nonneg _) (by positivity))

private theorem shiftInclusionCLM_neg_sub_norm_le {r s : ℝ} (h : r + 1 ≤ s) (ω₁ ω₂ : ℝ) :
    ‖CircleRealSobolev.shiftInclusionCLM (by linarith : r ≤ s) (-ω₁) -
      CircleRealSobolev.shiftInclusionCLM (by linarith) (-ω₂)‖ ≤ |ω₁ - ω₂| := by
  have h0 := CircleRealSobolev.norm_shiftInclusionCLM_sub_le h (-ω₁) (-ω₂)
  rwa [show -ω₁ - -ω₂ = -(ω₁ - ω₂) by ring, abs_neg] at h0

end Helpers

/-! ### Base-space derivatives and uniform Hessian estimates -/

section PhibHessian

/-- Lipschitz operator-norm bound on `ω ↦ linL r s h κ m c ω`. -/
theorem norm_linL_sub_le {r s : ℝ} (h : r + 2 ≤ s) (κ m c ω₁ ω₂ : ℝ) :
    ‖linL r s h κ m c ω₁ - linL r s h κ m c ω₂‖ ≤
      (c ^ 2 * (|ω₁| + |ω₂|) * max 1 |m| + (1 + |κ|)) * |ω₁ - ω₂| := by
  have hp := CircleRealSobolev.norm_shiftInclusionCLM_sub_le (by linarith : r + 1 ≤ s) ω₁ ω₂
  have hm := shiftInclusionCLM_neg_sub_norm_le (by linarith : r + 1 ≤ s) ω₁ ω₂
  set d₁ := (CircleRealSobolev.shiftInclusionCLM (by linarith : r ≤ s) ω₁ -
      CircleRealSobolev.shiftInclusionCLM (by linarith) ω₂) +
    κ • (CircleRealSobolev.shiftInclusionCLM (by linarith) (-ω₁) -
      CircleRealSobolev.shiftInclusionCLM (by linarith) (-ω₂))
  set d₂ := κ • (CircleRealSobolev.shiftInclusionCLM (by linarith : r ≤ s) ω₁ -
      CircleRealSobolev.shiftInclusionCLM (by linarith) ω₂) +
    (CircleRealSobolev.shiftInclusionCLM (by linarith) (-ω₁) -
      CircleRealSobolev.shiftInclusionCLM (by linarith) (-ω₂))
  have hsplit : linL r s h κ m c ω₁ - linL r s h κ m c ω₂ =
      (c ^ 2 * (ω₁ ^ 2 - ω₂ ^ 2)) • (mulMassMatrix m).comp (pairSecondDeriv h) -
        pairOffDiagCLM d₁ d₂ := by
    ext φ : 1; apply ext_coeffPair; intro n
    simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, coeffPair_sub,
      coeffPair_smul, coeffPair_linL, coeffPair_mulMassMatrix, coeffPair_pairSecondDeriv,
      coeffPair_pairOffDiagCLM, d₁, d₂, add_apply, CircleRealSobolev.coeff_add,
      CircleRealSobolev.coeff_sub, CircleRealSobolev.coeff_smul,
      CircleRealSobolev.coeff_shiftInclusionCLM]
    ext i; fin_cases i <;>
      simp only [PiLp.sub_apply, PiLp.smul_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, symbolL_zero_zero, symbolL_zero_one, symbolL_one_zero,
        symbolL_one_one, dimerMassMatrix_zero_zero, dimerMassMatrix_zero_one,
        dimerMassMatrix_one_zero, dimerMassMatrix_one_one, Matrix.map_apply, coeffPair_zero_coord,
        coeffPair_one_coord, Complex.real_smul, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_pow, Complex.ofReal_intCast, Complex.ofReal_one, Complex.ofReal_zero,
        Complex.ofReal_neg] <;>
      simp only [
        show ∀ a : ℝ, Complex.exp (I * (n : ℂ) * -a) = Complex.exp (-I * (a : ℂ) * n) by
          intros; congr 1; ring,
        show ∀ a : ℝ, Complex.exp (I * (n : ℂ) * a) = Complex.exp (I * (a : ℂ) * n) by
          intros; congr 1; ring] <;>
      ring
  have hd₁ : ‖d₁‖ ≤ (1 + |κ|) * |ω₁ - ω₂| := (norm_add_le _ _).trans (by
    rw [norm_smul, Real.norm_eq_abs]; linarith [mul_le_mul_of_nonneg_left hm (abs_nonneg κ)])
  have hd₂ : ‖d₂‖ ≤ (1 + |κ|) * |ω₁ - ω₂| := (norm_add_le _ _).trans (by
    rw [norm_smul, Real.norm_eq_abs]; linarith [mul_le_mul_of_nonneg_left hp (abs_nonneg κ)])
  have hωsq : |ω₁ ^ 2 - ω₂ ^ 2| ≤ (|ω₁| + |ω₂|) * |ω₁ - ω₂| := by
    rw [show ω₁ ^ 2 - ω₂ ^ 2 = (ω₁ + ω₂) * (ω₁ - ω₂) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_add_le ω₁ ω₂) (abs_nonneg _)
  rw [hsplit]
  refine (norm_sub_le _ _).trans ?_
  have ht1 : ‖(c ^ 2 * (ω₁ ^ 2 - ω₂ ^ 2)) • (mulMassMatrix m).comp (pairSecondDeriv h)‖ ≤
      c ^ 2 * (|ω₁| + |ω₂|) * max 1 |m| * |ω₁ - ω₂| := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg c)]
    calc c ^ 2 * |ω₁ ^ 2 - ω₂ ^ 2| * ‖(mulMassMatrix (s := r) m).comp (pairSecondDeriv h)‖
        ≤ c ^ 2 * ((|ω₁| + |ω₂|) * |ω₁ - ω₂|) * max 1 |m| :=
          mul_le_mul (mul_le_mul_of_nonneg_left hωsq (sq_nonneg c))
            (opNorm_mulMassMatrix_comp_pairSecondDeriv_le h m) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  linarith [(opNorm_pairOffDiagCLM_le d₁ d₂).trans (max_le hd₁ hd₂)]

/-- Explicit norm bound `‖nub1 (s := r) κ m c‖ ≤ 2 ^ r` for every `r : ℝ`. -/
theorem norm_nub1_le (r : ℝ) {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) :
    ‖nub1 (s := r) κ m c‖ ≤ (2 : ℝ) ^ r := by
  have h1 : ‖nub1 (s := 0) κ m c‖ = 1 := by
    have h := (nub0_orthonormal_nub1_nub2 (m := m) (Nu_c_pos hκ hm hhet hc).ne').2.1
    rw [real_inner_self_eq_norm_sq] at h
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (h.trans (by norm_num))
  refine (norm_le_of_forall_le fun n ↦ ?_).trans (by rw [h1, mul_one])
  by_cases h1n : n = 1 ∨ n = -1
  · have hw0 : CircleSobolev.weight 0 n = 1 := by simp [CircleSobolev.weight_def]
    have hwr : CircleSobolev.weight r n = (2 : ℝ) ^ r := by
      rw [CircleSobolev.weight_def]; rcases h1n with rfl | rfl <;> norm_num
    have hc_eq : coeffPair (nub1 (s := r) κ m c) n = coeffPair (nub1 (s := 0) κ m c) n := by
      rcases h1n with rfl | rfl
      · simp [nub1_def]
      · ext i; rw [coeffPair_neg_coord, coeffPair_neg_coord]; simp [nub1_def]
    rw [hwr, hw0, one_mul, hc_eq]
  · push Not at h1n
    have hz : coeffPair (nub1 (s := r) κ m c) n = 0 := by
      simp [nub1_def, coeffPair_pairRealMode_of_ne h1n.1 h1n.2]
    rw [hz, norm_zero, mul_zero]
    exact mul_nonneg (by positivity) (mul_nonneg (CircleSobolev.weight_nonneg 0 n) (norm_nonneg _))

/-- Identification `quantLinOp (fun δ φ θ ↦ Phib V₁ V₂ m (cFn δ) φ θ) ε ω = linL 0 2 ...`. -/
theorem fderiv_Phib_zero_eq_linL {V₁ V₂ : ℝ → ℝ} {κ : ℝ} (hV₁ : ContDiff ℝ 4 V₁)
    (hV₂ : ContDiff ℝ 4 V₂) (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    (m : ℝ) (cFn : ℝ → ℝ) (ε ω : ℝ) :
    quantLinOp (fun δ φ θ ↦ Phib V₁ V₂ m (cFn δ) φ θ) ε ω =
      linL 0 2 (by norm_num) κ m (cFn ε) ω := by
  rw [quantLinOp_def, fderiv_Phib_zero hV₁ hV₂ hV₁'' hV₂'' m (cFn ε) ω]

/-- Identification `quantLinDeriv (fun δ φ θ ↦ Phib V₁ V₂ m (cFn δ) φ θ) ε ω = linLPrime 0 2 ...`.
-/
theorem deriv_linL_eq_linLPrime {V₁ V₂ : ℝ → ℝ} {κ : ℝ} (hV₁ : ContDiff ℝ 4 V₁)
    (hV₂ : ContDiff ℝ 4 V₂) (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    (m : ℝ) (cFn : ℝ → ℝ) (ε ω : ℝ) :
    quantLinDeriv (fun δ φ θ ↦ Phib V₁ V₂ m (cFn δ) φ θ) ε ω =
      linLPrime 0 2 (by norm_num) κ m (cFn ε) ω := by
  rw [quantLinDeriv_def, show (fun θ ↦ quantLinOp (fun δ φ η ↦ Phib V₁ V₂ m (cFn δ) φ η) ε θ) =
      fun θ ↦ linL 0 2 (by norm_num) κ m (cFn ε) θ from
    funext fun θ ↦ fderiv_Phib_zero_eq_linL hV₁ hV₂ hV₁'' hV₂'' m cFn ε θ]
  exact (hasDerivAt_linL 0 2 (by norm_num) κ m (cFn ε) ω).deriv

/-- Operator-norm bound `‖linLPrime r s h κ m c ω‖ ≤ 2 c² |ω| max 1 |m| + (1 + |κ|)`. -/
theorem norm_linLPrime_le (r s : ℝ) (h : r + 2 ≤ s) (κ m c ω : ℝ) :
    ‖linLPrime r s h κ m c ω‖ ≤ 2 * c ^ 2 * |ω| * max 1 |m| + (1 + |κ|) := by
  set d₁ := CircleRealSobolev.shiftDerivCLM (by linarith : r + 1 ≤ s) ω -
    κ • CircleRealSobolev.shiftDerivCLM (by linarith) (-ω)
  set d₂ := κ • CircleRealSobolev.shiftDerivCLM (by linarith : r + 1 ≤ s) ω -
    CircleRealSobolev.shiftDerivCLM (by linarith) (-ω)
  have heq : linLPrime r s h κ m c ω =
      (2 * c ^ 2 * ω) • (mulMassMatrix m).comp (pairSecondDeriv h) - pairOffDiagCLM d₁ d₂ :=
    ContinuousLinearMap.ext fun φ ↦ linLPrime_apply r s h κ m c ω φ
  have hd₁ : ‖d₁‖ ≤ 1 + |κ| := (norm_sub_le _ _).trans (by
    rw [norm_smul, Real.norm_eq_abs]
    linarith [CircleRealSobolev.opNorm_shiftDerivCLM_le (by linarith : r + 1 ≤ s) ω,
      mul_le_mul_of_nonneg_left
        (CircleRealSobolev.opNorm_shiftDerivCLM_le (by linarith : r + 1 ≤ s) (-ω)) (abs_nonneg κ)])
  have hd₂ : ‖d₂‖ ≤ 1 + |κ| := (norm_sub_le _ _).trans (by
    rw [norm_smul, Real.norm_eq_abs]
    linarith [CircleRealSobolev.opNorm_shiftDerivCLM_le (by linarith : r + 1 ≤ s) (-ω),
      mul_le_mul_of_nonneg_left
        (CircleRealSobolev.opNorm_shiftDerivCLM_le (by linarith : r + 1 ≤ s) ω) (abs_nonneg κ)])
  rw [heq]; refine (norm_sub_le _ _).trans ?_
  have hM : ‖(2 * c ^ 2 * ω) • (mulMassMatrix (s := r) m).comp (pairSecondDeriv h)‖ ≤
      2 * c ^ 2 * |ω| * max 1 |m| := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg zero_le_two,
      abs_of_nonneg (sq_nonneg c)]
    exact mul_le_mul_of_nonneg_left (opNorm_mulMassMatrix_comp_pairSecondDeriv_le h m)
      (by positivity)
  linarith [(opNorm_pairOffDiagCLM_le d₁ d₂).trans (max_le hd₁ hd₂)]

private def fst2CLM : SobolevPair 2 →L[ℝ] CircleRealSobolev 2 :=
  (ContinuousLinearMap.fst ℝ _ _).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (CircleRealSobolev 2) _).toContinuousLinearMap

private def snd2CLM : SobolevPair 2 →L[ℝ] CircleRealSobolev 2 :=
  (ContinuousLinearMap.snd ℝ _ _).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (CircleRealSobolev 2) _).toContinuousLinearMap

private def in1CLM2 : CircleRealSobolev 2 →L[ℝ] SobolevPair 2 :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (CircleRealSobolev 2) _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ _ _)

private def in2CLM2 : CircleRealSobolev 2 →L[ℝ] SobolevPair 2 :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (CircleRealSobolev 2) _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ _ _)

private theorem fst2CLM_apply (q : SobolevPair 2) : fst2CLM q = q.fst := rfl
private theorem snd2CLM_apply (q : SobolevPair 2) : snd2CLM q = q.snd := rfl
private theorem in1CLM2_apply (x : CircleRealSobolev 2) : in1CLM2 x = WithLp.toLp 2 (x, 0) := rfl
private theorem in2CLM2_apply (x : CircleRealSobolev 2) : in2CLM2 x = WithLp.toLp 2 (0, x) := rfl

private def diagLift1CLM :
    (CircleRealSobolev 2 →L[ℝ] CircleRealSobolev 2) →L[ℝ] (SobolevPair 2 →L[ℝ] SobolevPair 2) :=
  (ContinuousLinearMap.compL ℝ (SobolevPair 2) (CircleRealSobolev 2) (SobolevPair 2) in1CLM2).comp
    ((ContinuousLinearMap.compL ℝ (SobolevPair 2) (CircleRealSobolev 2)
      (CircleRealSobolev 2)).flip fst2CLM)

private def diagLift2CLM :
    (CircleRealSobolev 2 →L[ℝ] CircleRealSobolev 2) →L[ℝ] (SobolevPair 2 →L[ℝ] SobolevPair 2) :=
  (ContinuousLinearMap.compL ℝ (SobolevPair 2) (CircleRealSobolev 2) (SobolevPair 2) in2CLM2).comp
    ((ContinuousLinearMap.compL ℝ (SobolevPair 2) (CircleRealSobolev 2)
      (CircleRealSobolev 2)).flip snd2CLM)

private def phibSecondOutCLM (ω : ℝ) :
    (SobolevPair 2 →L[ℝ] SobolevPair 2) →L[ℝ] (SobolevPair 2 →L[ℝ] SobolevPair 0) :=
  (ContinuousLinearMap.compL ℝ (SobolevPair 2) (SobolevPair 2) (SobolevPair 0)
    (-(DeltaMinus ω).comp (pairInclusion (by norm_num : (0 : ℝ) ≤ 2)))).comp
    ((ContinuousLinearMap.compL ℝ (SobolevPair 2) (SobolevPair 2) (SobolevPair 2)).flip
      (DeltaPlus ω))

/-- Explicit second spatial Fréchet derivative `D²_{φφ} Phib(φ, ω)` as a continuous bilinear map
`SobolevPair 2 →L[ℝ] SobolevPair 2 →L[ℝ] SobolevPair 0`. -/
def PhibSecondFDeriv (V₁ V₂ : ℝ → ℝ) (φ : SobolevPair 2) (ω : ℝ) :
    SobolevPair 2 →L[ℝ] SobolevPair 2 →L[ℝ] SobolevPair 0 :=
  (phibSecondOutCLM ω).comp
    ((diagLift1CLM.comp
        (CircleRealSobolev.nemytskiiSecondDeriv (by norm_num : (1 / 2 : ℝ) < 2)
          (deriv V₁) (DeltaPlus ω φ).fst)).comp (fst2CLM.comp (DeltaPlus ω)) +
      (diagLift2CLM.comp
        (CircleRealSobolev.nemytskiiSecondDeriv (by norm_num : (1 / 2 : ℝ) < 2)
          (deriv V₂) (DeltaPlus ω φ).snd)).comp (snd2CLM.comp (DeltaPlus ω)))

@[simp]
theorem PhibSecondFDeriv_apply (V₁ V₂ : ℝ → ℝ) (φ u v : SobolevPair 2) (ω : ℝ) :
    PhibSecondFDeriv V₁ V₂ φ ω u v =
      -DeltaMinus ω (pairInclusion (by norm_num : (0 : ℝ) ≤ 2)
        (pairMul (by norm_num : (1 / 2 : ℝ) < 2)
          (pairMul (by norm_num : (1 / 2 : ℝ) < 2)
            (forceMap (by norm_num : (1 / 2 : ℝ) < 2) (deriv (deriv V₁)) (deriv (deriv V₂))
              (DeltaPlus ω φ))
            (DeltaPlus ω u))
          (DeltaPlus ω v))) := by
  simp only [PhibSecondFDeriv, phibSecondOutCLM, diagLift1CLM, diagLift2CLM,
    ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply, neg_apply, CircleRealSobolev.nemytskiiSecondDeriv_apply,
    fst2CLM_apply, snd2CLM_apply, in1CLM2_apply, in2CLM2_apply]
  refine congrArg (fun x ↦ -DeltaMinus ω (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) x))
    (pair_ext ?_ ?_) <;>
    simp only [WithLp.add_fst, WithLp.add_snd, WithLp.toLp_fst, WithLp.toLp_snd, pairMul_fst,
      pairMul_snd, forceMap_fst, forceMap_snd, add_zero, zero_add]

/-- Second spatial Fréchet differentiability of `φ ↦ fderiv ℝ (fun ψ ↦ Phib V₁ V₂ m c ψ ω) φ`
for smooth potentials `V₁, V₂ ∈ C^∞`. -/
theorem hasFDerivAt_fderiv_Phib_fst {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) (m c : ℝ) (φ : SobolevPair 2) (ω : ℝ) :
    HasFDerivAt (fun ψ ↦ fderiv ℝ (fun χ ↦ Phib V₁ V₂ m c χ ω) ψ)
      (PhibSecondFDeriv V₁ V₂ φ ω) φ := by
  have h1 := (CircleRealSobolev.hasFDerivAt_fderiv_nemytskii_of_contDiff_top le_rfl
    (contDiff_deriv_top hV₁) (DeltaPlus ω φ).fst).comp φ (fst2CLM.comp (DeltaPlus ω)).hasFDerivAt
  have h2 := (CircleRealSobolev.hasFDerivAt_fderiv_nemytskii_of_contDiff_top le_rfl
    (contDiff_deriv_top hV₂) (DeltaPlus ω φ).snd).comp φ (snd2CLM.comp (DeltaPlus ω)).hasFDerivAt
  have hcomb := (hasFDerivAt_const
    ((c ^ 2 * ω ^ 2) • (mulMassMatrix m).comp (pairSecondDeriv (by norm_num))) φ).add
    ((phibSecondOutCLM ω).hasFDerivAt.comp φ
      ((diagLift1CLM.hasFDerivAt.comp φ h1).add (diagLift2CLM.hasFDerivAt.comp φ h2)))
  refine (hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ψ ↦ ?_)).congr_fderiv ?_
  · rw [fderiv_Phib_fst (hV₁.of_le (by simp)) (hV₂.of_le (by simp)) m c ψ ω]
    ext η : 1
    rw [PhibFDerivFst_apply]
    simp only [Pi.add_apply, add_apply, phibSecondOutCLM, diagLift1CLM, diagLift2CLM,
      sub_eq_add_neg]
    refine congrArg (_ + ·) (congrArg (fun x ↦ -DeltaMinus ω
      (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) x)) (pair_ext ?_ ?_)) <;>
      simp [CircleRealSobolev.fderiv_nemytskii_of_contDiff_top le_rfl (contDiff_deriv_top hV₁),
        CircleRealSobolev.fderiv_nemytskii_of_contDiff_top le_rfl (contDiff_deriv_top hV₂),
        CircleRealSobolev.nemytskiiFDeriv_apply, fst2CLM_apply, snd2CLM_apply,
        in1CLM2_apply, in2CLM2_apply]
  · rw [zero_add]; rfl

theorem fderiv_fderiv_Phib_fst {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) (m c : ℝ) (φ : SobolevPair 2) (ω : ℝ) :
    fderiv ℝ (fun ψ ↦ fderiv ℝ (fun χ ↦ Phib V₁ V₂ m c χ ω) ψ) φ = PhibSecondFDeriv V₁ V₂ φ ω :=
  (hasFDerivAt_fderiv_Phib_fst hV₁ hV₂ m c φ ω).fderiv

theorem quantHessian_Phib_eq {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) (m : ℝ) (cFn : ℝ → ℝ) (ε : ℝ) (φ : SobolevPair 2) (ω : ℝ) :
    quantHessian (fun δ ψ θ ↦ Phib V₁ V₂ m (cFn δ) ψ θ) ε φ ω =
      PhibSecondFDeriv V₁ V₂ φ ω := by
  rw [quantHessian_def, fderiv_fderiv_Phib_fst hV₁ hV₂ m (cFn ε) φ ω]

private def shiftDiffC (t_sign s_sign : ℝ) (L₁ L₂ : SobolevPair 2 →L[ℝ] CircleRealSobolev 2)
    (φ : SobolevPair 2) (ω : ℝ) : C(AddCircle (2 * π), ℝ) :=
  t_sign • CircleRealSobolev.toRealContinuousMap (by norm_num : (1 / 2 : ℝ) < 1)
    (CircleRealSobolev.shiftInclusionCLM (by norm_num : (1 : ℝ) ≤ 2) (s_sign * ω) (L₁ φ) -
      CircleRealSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (L₂ φ))

private def shiftDiff0 (t_sign s_sign : ℝ) (L₁ L₂ : SobolevPair 2 →L[ℝ] CircleRealSobolev 2)
    (φ : SobolevPair 2) (ω : ℝ) : CircleRealSobolev 0 :=
  t_sign • (CircleRealSobolev.shiftInclusionCLM (by norm_num : (0 : ℝ) ≤ 2) (s_sign * ω) (L₁ φ) -
    CircleRealSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (L₂ φ))

private def secondTerm (g : ℝ → ℝ) (hg : Continuous g) (t_sign s_sign : ℝ)
    (L₁ L₂ : SobolevPair 2 →L[ℝ] CircleRealSobolev 2) (φ : SobolevPair 2) (ω : ℝ)
    (u v : SobolevPair 2) : CircleRealSobolev 0 :=
  CircleRealSobolev.mulContinuous
    (((⟨g, hg⟩ : C(ℝ, ℝ)).comp (shiftDiffC t_sign s_sign L₁ L₂ φ ω)) *
      shiftDiffC t_sign s_sign L₁ L₂ u ω)
    (shiftDiff0 t_sign s_sign L₁ L₂ v ω)

private theorem PhibSecondFDeriv_eq_secondTerm {V₁ V₂ : ℝ → ℝ}
    (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    (φ u v : SobolevPair 2) (ω : ℝ) :
    PhibSecondFDeriv V₁ V₂ φ ω u v = WithLp.toLp 2
      (secondTerm (deriv (deriv (deriv V₂)))
          (contDiff_deriv_top (contDiff_deriv_top (contDiff_deriv_top hV₂))).continuous
          (-1) (-1) snd2CLM fst2CLM φ ω u v -
        secondTerm (deriv (deriv (deriv V₁)))
          (contDiff_deriv_top (contDiff_deriv_top (contDiff_deriv_top hV₁))).continuous
          1 1 snd2CLM fst2CLM φ ω u v,
       secondTerm (deriv (deriv (deriv V₁)))
          (contDiff_deriv_top (contDiff_deriv_top (contDiff_deriv_top hV₁))).continuous
          (-1) (-1) fst2CLM snd2CLM φ ω u v -
        secondTerm (deriv (deriv (deriv V₂)))
          (contDiff_deriv_top (contDiff_deriv_top (contDiff_deriv_top hV₂))).continuous
          1 1 fst2CLM snd2CLM φ ω u v) := by
  have hs2 : (1 / 2 : ℝ) < 2 := by norm_num
  have hterm (g : ℝ → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (t_sign s_sign : ℝ)
      (L₁ L₂ : SobolevPair 2 →L[ℝ] CircleRealSobolev 2) :
      secondTerm g hg.continuous t_sign s_sign L₁ L₂ φ ω u v =
        CircleRealSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
          (CircleRealSobolev.mul hs2 (CircleRealSobolev.mul hs2
            (CircleRealSobolev.nemytskii hs2 g
              (t_sign • (CircleRealSobolev.shift (s_sign * ω) (L₁ φ) - L₂ φ)))
            (t_sign • (CircleRealSobolev.shift (s_sign * ω) (L₁ u) - L₂ u)))
            (t_sign • (CircleRealSobolev.shift (s_sign * ω) (L₁ v) - L₂ v))) := by
    have hC (q : SobolevPair 2) : shiftDiffC t_sign s_sign L₁ L₂ q ω =
        CircleRealSobolev.toRealContinuousMap hs2
          (t_sign • (CircleRealSobolev.shift (s_sign * ω) (L₁ q) - L₂ q)) := by
      rw [shiftDiffC, map_sub, CircleRealSobolev.shiftInclusionCLM_apply,
        ← CircleRealSobolev.inclusion_shift, CircleRealSobolev.toRealContinuousMap_inclusion,
        CircleRealSobolev.toRealContinuousMap_inclusion, ← map_sub, ← map_smul]
    have h0 : shiftDiff0 t_sign s_sign L₁ L₂ v ω =
        CircleRealSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
          (t_sign • (CircleRealSobolev.shift (s_sign * ω) (L₁ v) - L₂ v)) := by
      simp [shiftDiff0, CircleRealSobolev.shiftInclusionCLM_apply,
        ← CircleRealSobolev.inclusion_shift]
    have hcomp : ((⟨g, hg.continuous⟩ : C(ℝ, ℝ)).comp (shiftDiffC t_sign s_sign L₁ L₂ φ ω)) *
        shiftDiffC t_sign s_sign L₁ L₂ u ω = CircleRealSobolev.toRealContinuousMap hs2
          (CircleRealSobolev.mul hs2 (CircleRealSobolev.nemytskii hs2 g
              (t_sign • (CircleRealSobolev.shift (s_sign * ω) (L₁ φ) - L₂ φ)))
            (t_sign • (CircleRealSobolev.shift (s_sign * ω) (L₁ u) - L₂ u))) := by
      ext x
      rw [ContinuousMap.mul_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk, hC φ, hC u,
        CircleRealSobolev.toRealContinuousMap_mul, ContinuousMap.mul_apply,
        CircleRealSobolev.toRealContinuousMap_nemytskii_of_contDiff_top le_rfl hg]
    rw [secondTerm, hcomp, h0, CircleRealSobolev.mulContinuous_toRealContinuousMap_inclusion]
  rw [PhibSecondFDeriv_apply,
    hterm _ (contDiff_deriv_top (contDiff_deriv_top (contDiff_deriv_top hV₂))) (-1) (-1)
      snd2CLM fst2CLM,
    hterm _ (contDiff_deriv_top (contDiff_deriv_top (contDiff_deriv_top hV₁))) 1 1
      snd2CLM fst2CLM,
    hterm _ (contDiff_deriv_top (contDiff_deriv_top (contDiff_deriv_top hV₁))) (-1) (-1)
      fst2CLM snd2CLM,
    hterm _ (contDiff_deriv_top (contDiff_deriv_top (contDiff_deriv_top hV₂))) 1 1
      fst2CLM snd2CLM]
  refine pair_ext ?_ ?_
  · simp only [WithLp.neg_fst, WithLp.toLp_fst, WithLp.toLp_snd, DeltaMinus_fst,
      pairInclusion_apply, pairMul_fst, pairMul_snd, forceMap_fst, forceMap_snd, DeltaPlus_fst,
      DeltaPlus_snd, fst2CLM_apply, snd2CLM_apply, neg_mul, one_mul, neg_one_smul, one_smul,
      neg_add_eq_sub, neg_sub]
  · have hm_l : ∀ x y : CircleRealSobolev 2, -(x - y) = -x + y := fun _ _ ↦ by abel
    have hsm (θ : ℝ) (g : ℝ → ℝ) (a b c : CircleRealSobolev 2) :
        CircleRealSobolev.shift θ (CircleRealSobolev.mul hs2 (CircleRealSobolev.mul hs2
          (CircleRealSobolev.nemytskii hs2 g a) b) c) =
        CircleRealSobolev.mul hs2 (CircleRealSobolev.mul hs2
          (CircleRealSobolev.nemytskii hs2 g (CircleRealSobolev.shift θ a))
          (CircleRealSobolev.shift θ b)) (CircleRealSobolev.shift θ c) := by
      simp only [CircleRealSobolev.shift_mul, CircleRealSobolev.shift_nemytskii]
    have hs1 (q : SobolevPair 2) :
        CircleRealSobolev.shift (-ω) (-q.fst + CircleRealSobolev.shift ω q.snd) =
          -CircleRealSobolev.shift (-ω) q.fst + q.snd := by
      rw [map_add, map_neg, ← CircleRealSobolev.shift_add, neg_add_cancel,
        CircleRealSobolev.shift_zero]
    have hs2' (q : SobolevPair 2) :
        CircleRealSobolev.shift ω (q.fst - CircleRealSobolev.shift (-ω) q.snd) =
          CircleRealSobolev.shift ω q.fst - q.snd := by
      rw [map_sub, ← CircleRealSobolev.shift_add, add_neg_cancel, CircleRealSobolev.shift_zero]
    simp only [WithLp.neg_snd, WithLp.toLp_fst, WithLp.toLp_snd, DeltaMinus_snd,
      pairInclusion_apply, pairMul_fst, pairMul_snd, forceMap_fst, forceMap_snd, DeltaPlus_fst,
      DeltaPlus_snd, fst2CLM_apply, snd2CLM_apply, neg_mul, one_mul, neg_one_smul, one_smul,
      hm_l, ← CircleRealSobolev.inclusion_shift]
    rw [neg_add, neg_neg, ← sub_eq_add_neg, hsm, hsm, hs1, hs1, hs1, hs2', hs2', hs2']

private theorem norm_shift_L_le {r : ℝ} (hr : r ≤ 2) {L : SobolevPair 2 →L[ℝ] CircleRealSobolev 2}
    (hL : ‖L‖ ≤ 1) (θ : ℝ) (q : SobolevPair 2) :
    ‖CircleRealSobolev.shiftInclusionCLM hr θ (L q)‖ ≤ ‖q‖ :=
  ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
    (CircleRealSobolev.opNorm_shiftInclusionCLM_le hr θ))).trans
    ((L.le_opNorm q).trans (mul_le_of_le_one_left (norm_nonneg _) hL))

private theorem norm_incl_L_le {r : ℝ} (hr : r ≤ 2) {L : SobolevPair 2 →L[ℝ] CircleRealSobolev 2}
    (hL : ‖L‖ ≤ 1) (q : SobolevPair 2) :
    ‖CircleRealSobolev.inclusion hr (L q)‖ ≤ ‖q‖ :=
  (CircleRealSobolev.norm_inclusion_le hr _).trans
    ((L.le_opNorm q).trans (mul_le_of_le_one_left (norm_nonneg _) hL))

private theorem norm_shiftDiffC_le {t_sign s_sign : ℝ}
    {L₁ L₂ : SobolevPair 2 →L[ℝ] CircleRealSobolev 2} (hL₁ : ‖L₁‖ ≤ 1) (hL₂ : ‖L₂‖ ≤ 1)
    (q : SobolevPair 2) (ω : ℝ) :
    ‖shiftDiffC t_sign s_sign L₁ L₂ q ω‖ ≤
      |t_sign| * (2 * √(∑' n, CircleSobolev.weight (-(2 * (1 : ℝ))) n)) * ‖q‖ := by
  have ht := CircleRealSobolev.norm_toRealContinuousMap_le (by norm_num : (1 / 2 : ℝ) < 1)
    (CircleRealSobolev.shiftInclusionCLM (by norm_num : (1 : ℝ) ≤ 2) (s_sign * ω) (L₁ q) -
      CircleRealSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (L₂ q))
  have h1 := norm_shift_L_le (by norm_num : (1 : ℝ) ≤ 2) hL₁ (s_sign * ω) q
  have h2 := norm_incl_L_le (by norm_num : (1 : ℝ) ≤ 2) hL₂ q
  rw [shiftDiffC, norm_smul, Real.norm_eq_abs]
  calc |t_sign| * ‖_‖ ≤ |t_sign| * (√(∑' n, CircleSobolev.weight (-(2 * (1 : ℝ))) n) *
        (‖q‖ + ‖q‖)) := mul_le_mul_of_nonneg_left
          (ht.trans (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h1 h2))
            (Real.sqrt_nonneg _))) (abs_nonneg _)
    _ = _ := by ring

private theorem norm_shiftDiffC_sub_le {t_sign s_sign : ℝ}
    {L₁ L₂ : SobolevPair 2 →L[ℝ] CircleRealSobolev 2} (hL₁ : ‖L₁‖ ≤ 1) (hL₂ : ‖L₂‖ ≤ 1)
    (q₁ q₂ : SobolevPair 2) (ω₁ ω₂ : ℝ) :
    ‖shiftDiffC t_sign s_sign L₁ L₂ q₁ ω₁ - shiftDiffC t_sign s_sign L₁ L₂ q₂ ω₂‖ ≤
      |t_sign| * √(∑' n, CircleSobolev.weight (-(2 * (1 : ℝ))) n) *
        (2 * ‖q₁ - q₂‖ + |s_sign| * ‖q₂‖ * |ω₁ - ω₂|) := by
  have hdiff : shiftDiffC t_sign s_sign L₁ L₂ q₁ ω₁ - shiftDiffC t_sign s_sign L₁ L₂ q₂ ω₂ =
      t_sign • CircleRealSobolev.toRealContinuousMap (by norm_num : (1 / 2 : ℝ) < 1)
        ((CircleRealSobolev.shiftInclusionCLM (by norm_num : (1 : ℝ) ≤ 2) (s_sign * ω₁)
            (L₁ (q₁ - q₂)) -
          CircleRealSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (L₂ (q₁ - q₂))) +
         (CircleRealSobolev.shiftInclusionCLM (by norm_num : (1 : ℝ) ≤ 2) (s_sign * ω₁) -
          CircleRealSobolev.shiftInclusionCLM (by norm_num : (1 : ℝ) ≤ 2) (s_sign * ω₂))
            (L₁ q₂)) := by
    rw [shiftDiffC, shiftDiffC, ← smul_sub,
      ← map_sub (CircleRealSobolev.toRealContinuousMap (by norm_num : (1 / 2 : ℝ) < 1))]
    congr 2; simp only [map_sub, sub_apply]; abel
  have ht1 : ‖CircleRealSobolev.shiftInclusionCLM (by norm_num : (1 : ℝ) ≤ 2) (s_sign * ω₁)
        (L₁ (q₁ - q₂)) -
      CircleRealSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (L₂ (q₁ - q₂))‖ ≤ 2 * ‖q₁ - q₂‖ := by
    linarith [norm_sub_le (CircleRealSobolev.shiftInclusionCLM (by norm_num : (1 : ℝ) ≤ 2)
      (s_sign * ω₁) (L₁ (q₁ - q₂)))
      (CircleRealSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (L₂ (q₁ - q₂))),
      norm_shift_L_le (by norm_num : (1 : ℝ) ≤ 2) hL₁ (s_sign * ω₁) (q₁ - q₂),
      norm_incl_L_le (by norm_num : (1 : ℝ) ≤ 2) hL₂ (q₁ - q₂)]
  have ht2 : ‖(CircleRealSobolev.shiftInclusionCLM (by norm_num : (1 : ℝ) ≤ 2) (s_sign * ω₁) -
      CircleRealSobolev.shiftInclusionCLM (by norm_num : (1 : ℝ) ≤ 2) (s_sign * ω₂)) (L₁ q₂)‖ ≤
      |s_sign| * ‖q₂‖ * |ω₁ - ω₂| := by
    have hs := CircleRealSobolev.norm_shiftInclusionCLM_sub_le (by norm_num : (1 : ℝ) + 1 ≤ 2)
      (s_sign * ω₁) (s_sign * ω₂)
    rw [← mul_sub, abs_mul] at hs
    exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hs
      ((L₁.le_opNorm q₂).trans (mul_le_of_le_one_left (norm_nonneg _) hL₁)) (norm_nonneg _)
      (by positivity))).trans_eq (by ring)
  rw [hdiff, norm_smul, Real.norm_eq_abs]
  have htr := CircleRealSobolev.norm_toRealContinuousMap_le (by norm_num : (1 / 2 : ℝ) < 1)
    ((CircleRealSobolev.shiftInclusionCLM (by norm_num : (1 : ℝ) ≤ 2) (s_sign * ω₁) (L₁ (q₁ - q₂)) -
      CircleRealSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (L₂ (q₁ - q₂))) +
      (CircleRealSobolev.shiftInclusionCLM (by norm_num : (1 : ℝ) ≤ 2) (s_sign * ω₁) -
        CircleRealSobolev.shiftInclusionCLM (by norm_num : (1 : ℝ) ≤ 2) (s_sign * ω₂)) (L₁ q₂))
  exact (mul_le_mul_of_nonneg_left (htr.trans (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add ht1 ht2)) (Real.sqrt_nonneg _))) (abs_nonneg _)).trans_eq
    (by ring)

private theorem norm_shiftDiff0_le {t_sign s_sign : ℝ}
    {L₁ L₂ : SobolevPair 2 →L[ℝ] CircleRealSobolev 2} (hL₁ : ‖L₁‖ ≤ 1) (hL₂ : ‖L₂‖ ≤ 1)
    (v : SobolevPair 2) (ω : ℝ) :
    ‖shiftDiff0 t_sign s_sign L₁ L₂ v ω‖ ≤ |t_sign| * 2 * ‖v‖ := by
  have h1 := norm_shift_L_le (by norm_num : (0 : ℝ) ≤ 2) hL₁ (s_sign * ω) v
  have h2 := norm_incl_L_le (by norm_num : (0 : ℝ) ≤ 2) hL₂ v
  rw [shiftDiff0, norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h1 h2))
    (abs_nonneg _)).trans_eq (by ring)

private theorem norm_shiftDiff0_sub_le {t_sign s_sign : ℝ}
    {L₁ : SobolevPair 2 →L[ℝ] CircleRealSobolev 2} (hL₁ : ‖L₁‖ ≤ 1)
    (L₂ : SobolevPair 2 →L[ℝ] CircleRealSobolev 2) (v : SobolevPair 2) (ω₁ ω₂ : ℝ) :
    ‖shiftDiff0 t_sign s_sign L₁ L₂ v ω₁ - shiftDiff0 t_sign s_sign L₁ L₂ v ω₂‖ ≤
      |t_sign| * |s_sign| * ‖v‖ * |ω₁ - ω₂| := by
  have hs := CircleRealSobolev.norm_shiftInclusionCLM_sub_le (by norm_num : (0 : ℝ) + 1 ≤ 2)
    (s_sign * ω₁) (s_sign * ω₂)
  rw [← mul_sub, abs_mul] at hs
  have hsub : shiftDiff0 t_sign s_sign L₁ L₂ v ω₁ - shiftDiff0 t_sign s_sign L₁ L₂ v ω₂ =
      t_sign • ((CircleRealSobolev.shiftInclusionCLM (by norm_num : (0 : ℝ) ≤ 2) (s_sign * ω₁) -
        CircleRealSobolev.shiftInclusionCLM (by norm_num : (0 : ℝ) ≤ 2) (s_sign * ω₂)) (L₁ v)) := by
    simp only [shiftDiff0, ← smul_sub, sub_apply]; congr 1; abel
  rw [hsub, norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hs
    ((L₁.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) hL₁)) (norm_nonneg _)
    (by positivity))) (abs_nonneg _)).trans_eq (by ring)

private theorem exists_bound_abs_on_Icc {h : ℝ → ℝ} (hh : Continuous h) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, |y| ≤ M → |h y| ≤ C := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hh.continuousOn : ContinuousOn h (Set.Icc (-M) M))
  refine ⟨max B 0, le_max_right _ _, fun y hy ↦ ?_⟩
  have hyI : y ∈ Set.Icc (-M) M := abs_le.1 hy
  exact (by simpa [Real.norm_eq_abs] using hB y hyI : |h y| ≤ B).trans (le_max_left _ _)

private theorem norm_secondTerm_bound_and_lip {V : ℝ → ℝ} (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    {t_sign s_sign : ℝ} (ht : |t_sign| = 1) (hs : |s_sign| = 1)
    {L₁ L₂ : SobolevPair 2 →L[ℝ] CircleRealSobolev 2} (hL₁ : ‖L₁‖ ≤ 1) (hL₂ : ‖L₂‖ ≤ 1)
    {R : ℝ} (_hR : 0 ≤ R) :
    let g := deriv (deriv (deriv V))
    let hg : Continuous g :=
      (contDiff_deriv_top (contDiff_deriv_top (contDiff_deriv_top hV))).continuous
    (∃ K > 0, ∀ (φ : SobolevPair 2) (ω : ℝ) (u v : SobolevPair 2), ‖φ‖ ≤ R →
      ‖secondTerm g hg t_sign s_sign L₁ L₂ φ ω u v‖ ≤ K * ‖u‖ * ‖v‖) ∧
    (∃ L > 0, ∀ {φ₁ φ₂ : SobolevPair 2} {ω₁ ω₂ : ℝ} (u v : SobolevPair 2),
      ‖φ₁‖ ≤ R → ‖φ₂‖ ≤ R →
      ‖secondTerm g hg t_sign s_sign L₁ L₂ φ₁ ω₁ u v -
          secondTerm g hg t_sign s_sign L₁ L₂ φ₂ ω₂ u v‖ ≤
        L * (‖φ₁ - φ₂‖ + |ω₁ - ω₂|) * ‖u‖ * ‖v‖) := by
  have hg1 : ContDiff ℝ 1 (deriv (deriv (deriv V))) :=
    contDiff_infty.1 (contDiff_deriv_top (contDiff_deriv_top (contDiff_deriv_top hV))) 1
  let g := deriv (deriv (deriv V))
  let C₁ : ℝ := √(∑' n, CircleSobolev.weight (-(2 * (1 : ℝ))) n)
  let M_φ : ℝ := 2 * C₁ * R
  obtain ⟨B, hB0, hB⟩ := exists_bound_abs_on_Icc hg1.continuous M_φ
  obtain ⟨B', hB'0, hB'⟩ :=
    exists_bound_abs_on_Icc (hg1.continuous_deriv le_rfl) M_φ
  have hCφ (q : SobolevPair 2) (hq : ‖q‖ ≤ R) (ω : ℝ) :
      ‖shiftDiffC t_sign s_sign L₁ L₂ q ω‖ ≤ M_φ :=
    (norm_shiftDiffC_le hL₁ hL₂ q ω).trans (by rw [ht, one_mul]; dsimp [M_φ, C₁]; gcongr)
  have hG_bd (φ : SobolevPair 2) (hφ : ‖φ‖ ≤ R) (ω : ℝ) :
      ‖(⟨g, hg1.continuous⟩ : C(ℝ, ℝ)).comp (shiftDiffC t_sign s_sign L₁ L₂ φ ω)‖ ≤ B :=
    (ContinuousMap.norm_le _ hB0).2 fun x ↦ by
      rw [ContinuousMap.comp_apply, ContinuousMap.coe_mk, Real.norm_eq_abs]
      exact hB _ (((Real.norm_eq_abs _).symm.trans_le
        (ContinuousMap.norm_coe_le_norm _ x)).trans (hCφ φ hφ ω))
  have hG_sub (φ₁ φ₂ : SobolevPair 2) (hφ₁ : ‖φ₁‖ ≤ R) (hφ₂ : ‖φ₂‖ ≤ R) (ω₁ ω₂ : ℝ) :
      ‖(⟨g, hg1.continuous⟩ : C(ℝ, ℝ)).comp (shiftDiffC t_sign s_sign L₁ L₂ φ₁ ω₁) -
          (⟨g, hg1.continuous⟩ : C(ℝ, ℝ)).comp (shiftDiffC t_sign s_sign L₁ L₂ φ₂ ω₂)‖ ≤
        B' * C₁ * max 2 R * (‖φ₁ - φ₂‖ + |ω₁ - ω₂|) := by
    have hdiff : ‖(⟨g, hg1.continuous⟩ : C(ℝ, ℝ)).comp (shiftDiffC t_sign s_sign L₁ L₂ φ₁ ω₁) -
          (⟨g, hg1.continuous⟩ : C(ℝ, ℝ)).comp (shiftDiffC t_sign s_sign L₁ L₂ φ₂ ω₂)‖ ≤
        B' * ‖shiftDiffC t_sign s_sign L₁ L₂ φ₁ ω₁ - shiftDiffC t_sign s_sign L₁ L₂ φ₂ ω₂‖ :=
      (ContinuousMap.norm_le _ (by positivity)).2 fun x ↦ by
        rw [ContinuousMap.sub_apply, ContinuousMap.comp_apply, ContinuousMap.comp_apply,
          ContinuousMap.coe_mk, Real.norm_eq_abs]
        have hx₁ : |shiftDiffC t_sign s_sign L₁ L₂ φ₁ ω₁ x| ≤ M_φ :=
          ((Real.norm_eq_abs _).symm.trans_le (ContinuousMap.norm_coe_le_norm _ x)).trans
            (hCφ φ₁ hφ₁ ω₁)
        have hx₂ : |shiftDiffC t_sign s_sign L₁ L₂ φ₂ ω₂ x| ≤ M_φ :=
          ((Real.norm_eq_abs _).symm.trans_le (ContinuousMap.norm_coe_le_norm _ x)).trans
            (hCφ φ₂ hφ₂ ω₂)
        have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (G := ℝ)
          (fun y _ ↦ hg1.differentiable one_ne_zero y)
          (fun y hy ↦ by rw [Real.norm_eq_abs]; exact hB' y (abs_le.2 hy))
          (convex_Icc (-M_φ) M_φ) (abs_le.1 hx₂) (abs_le.1 hx₁)
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
        exact hmvt.trans (mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).symm.trans_le
          (ContinuousMap.norm_coe_le_norm
            (shiftDiffC t_sign s_sign L₁ L₂ φ₁ ω₁ - shiftDiffC t_sign s_sign L₁ L₂ φ₂ ω₂) x)) hB'0)
    have hlip : ‖shiftDiffC t_sign s_sign L₁ L₂ φ₁ ω₁ - shiftDiffC t_sign s_sign L₁ L₂ φ₂ ω₂‖ ≤
        C₁ * (max 2 R * (‖φ₁ - φ₂‖ + |ω₁ - ω₂|)) :=
      (norm_shiftDiffC_sub_le (t_sign := t_sign) (s_sign := s_sign) hL₁ hL₂ φ₁ φ₂ ω₁ ω₂).trans
        (by
          rw [ht, hs, one_mul, one_mul]
          refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
          nlinarith [le_max_left 2 R, le_max_right 2 R, norm_nonneg (φ₁ - φ₂),
            abs_nonneg (ω₁ - ω₂)])
    exact hdiff.trans ((mul_le_mul_of_nonneg_left hlip hB'0).trans_eq (by ring))
  refine ⟨⟨max 1 (4 * B * C₁), by positivity, fun φ ω u v hφ ↦ ?_⟩,
    ⟨max 1 (4 * B' * C₁ ^ 2 * max 2 R + 4 * B * C₁), by positivity,
      fun {φ₁ φ₂ ω₁ ω₂} u v hφ₁ hφ₂ ↦ ?_⟩⟩
  · have hm := CircleRealSobolev.norm_mulContinuous_le
      (((⟨g, hg1.continuous⟩ : C(ℝ, ℝ)).comp (shiftDiffC t_sign s_sign L₁ L₂ φ ω)) *
        shiftDiffC t_sign s_sign L₁ L₂ u ω) (shiftDiff0 t_sign s_sign L₁ L₂ v ω)
    have h_u : ‖shiftDiffC t_sign s_sign L₁ L₂ u ω‖ ≤ 2 * C₁ * ‖u‖ :=
      (norm_shiftDiffC_le (t_sign := t_sign) (s_sign := s_sign) hL₁ hL₂ u ω).trans_eq
        (by rw [ht, one_mul])
    have hmul := (norm_mul_le _ _).trans
      (mul_le_mul (hG_bd φ hφ ω) h_u (norm_nonneg _) hB0)
    have hv := (norm_shiftDiff0_le (t_sign := t_sign) (s_sign := s_sign) hL₁ hL₂ v ω).trans_eq
      (by rw [ht, one_mul])
    exact (hm.trans (mul_le_mul hmul hv (norm_nonneg _) (by positivity))).trans (by
      calc B * (2 * C₁ * ‖u‖) * (2 * ‖v‖) = 4 * B * C₁ * ‖u‖ * ‖v‖ := by ring
        _ ≤ max 1 (4 * B * C₁) * ‖u‖ * ‖v‖ := by gcongr; exact le_max_right _ _)
  · set a₁ := (⟨g, hg1.continuous⟩ : C(ℝ, ℝ)).comp (shiftDiffC t_sign s_sign L₁ L₂ φ₁ ω₁)
    set a₂ := (⟨g, hg1.continuous⟩ : C(ℝ, ℝ)).comp (shiftDiffC t_sign s_sign L₁ L₂ φ₂ ω₂)
    set b₁ := shiftDiffC t_sign s_sign L₁ L₂ u ω₁
    set b₂ := shiftDiffC t_sign s_sign L₁ L₂ u ω₂
    set c₁ := shiftDiff0 t_sign s_sign L₁ L₂ v ω₁
    set c₂ := shiftDiff0 t_sign s_sign L₁ L₂ v ω₂
    have hdecomp : CircleRealSobolev.mulContinuous (a₁ * b₁) c₁ -
        CircleRealSobolev.mulContinuous (a₂ * b₂) c₂ =
        CircleRealSobolev.mulContinuous ((a₁ - a₂) * b₁) c₁ +
        CircleRealSobolev.mulContinuous (a₂ * (b₁ - b₂)) c₁ +
        CircleRealSobolev.mulContinuous (a₂ * b₂) (c₁ - c₂) := by
      have hm : a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) := by ring
      rw [← sub_add_sub_cancel (CircleRealSobolev.mulContinuous (a₁ * b₁) c₁)
          (CircleRealSobolev.mulContinuous (a₂ * b₂) c₁)
          (CircleRealSobolev.mulContinuous (a₂ * b₂) c₂),
        ← sub_apply, ← map_sub, hm, map_add, add_apply, map_sub]
    have hb1 : ‖b₁‖ ≤ 2 * C₁ * ‖u‖ :=
      (norm_shiftDiffC_le hL₁ hL₂ u ω₁).trans_eq (by rw [ht, one_mul])
    have hb2 : ‖b₂‖ ≤ 2 * C₁ * ‖u‖ :=
      (norm_shiftDiffC_le hL₁ hL₂ u ω₂).trans_eq (by rw [ht, one_mul])
    have hc1 : ‖c₁‖ ≤ 2 * ‖v‖ :=
      (norm_shiftDiff0_le (t_sign := t_sign) (s_sign := s_sign) hL₁ hL₂ v ω₁).trans_eq
        (by rw [ht, one_mul])
    have hω_le : |ω₁ - ω₂| ≤ ‖φ₁ - φ₂‖ + |ω₁ - ω₂| := le_add_of_nonneg_left (norm_nonneg _)
    have hb_sub : ‖b₁ - b₂‖ ≤ C₁ * (‖φ₁ - φ₂‖ + |ω₁ - ω₂|) * ‖u‖ := by
      have h0 := norm_shiftDiffC_sub_le (t_sign := t_sign) (s_sign := s_sign) hL₁ hL₂ u u ω₁ ω₂
      rw [ht, hs, one_mul, one_mul, sub_self, norm_zero, mul_zero, zero_add] at h0
      calc ‖b₁ - b₂‖ ≤ C₁ * (‖u‖ * |ω₁ - ω₂|) := h0
        _ ≤ C₁ * (‖u‖ * (‖φ₁ - φ₂‖ + |ω₁ - ω₂|)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hω_le (norm_nonneg _))
              (Real.sqrt_nonneg _)
        _ = C₁ * (‖φ₁ - φ₂‖ + |ω₁ - ω₂|) * ‖u‖ := by ring
    have hc_sub : ‖c₁ - c₂‖ ≤ (‖φ₁ - φ₂‖ + |ω₁ - ω₂|) * ‖v‖ := by
      have h0 := norm_shiftDiff0_sub_le (t_sign := t_sign) (s_sign := s_sign) hL₁ L₂ v ω₁ ω₂
      rw [ht, hs, one_mul, one_mul] at h0
      calc ‖c₁ - c₂‖ ≤ ‖v‖ * |ω₁ - ω₂| := h0
        _ ≤ ‖v‖ * (‖φ₁ - φ₂‖ + |ω₁ - ω₂|) := mul_le_mul_of_nonneg_left hω_le (norm_nonneg _)
        _ = (‖φ₁ - φ₂‖ + |ω₁ - ω₂|) * ‖v‖ := by ring
    have ht1 : ‖CircleRealSobolev.mulContinuous ((a₁ - a₂) * b₁) c₁‖ ≤
        4 * B' * C₁ ^ 2 * max 2 R * (‖φ₁ - φ₂‖ + |ω₁ - ω₂|) * ‖u‖ * ‖v‖ :=
      ((CircleRealSobolev.norm_mulContinuous_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul (hG_sub φ₁ φ₂ hφ₁ hφ₂ ω₁ ω₂) hb1 (norm_nonneg _) (by positivity))) hc1
        (norm_nonneg _) (by positivity))).trans_eq (by ring)
    have ht2 : ‖CircleRealSobolev.mulContinuous (a₂ * (b₁ - b₂)) c₁‖ ≤
        2 * B * C₁ * (‖φ₁ - φ₂‖ + |ω₁ - ω₂|) * ‖u‖ * ‖v‖ :=
      ((CircleRealSobolev.norm_mulContinuous_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul (hG_bd φ₂ hφ₂ ω₂) hb_sub (norm_nonneg _) hB0)) hc1 (norm_nonneg _)
        (by positivity))).trans_eq (by ring)
    have ht3 : ‖CircleRealSobolev.mulContinuous (a₂ * b₂) (c₁ - c₂)‖ ≤
        2 * B * C₁ * (‖φ₁ - φ₂‖ + |ω₁ - ω₂|) * ‖u‖ * ‖v‖ :=
      ((CircleRealSobolev.norm_mulContinuous_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul (hG_bd φ₂ hφ₂ ω₂) hb2 (norm_nonneg _) hB0)) hc_sub (norm_nonneg _)
        (by positivity))).trans_eq (by ring)
    dsimp only [secondTerm]; rw [hdecomp]
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    calc _ ≤ (4 * B' * C₁ ^ 2 * max 2 R + 4 * B * C₁) *
          (‖φ₁ - φ₂‖ + |ω₁ - ω₂|) * ‖u‖ * ‖v‖ := by linarith
      _ ≤ _ := by gcongr; exact le_max_right _ _

private theorem norm_fst2CLM_le : ‖fst2CLM‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ ↦ by rw [one_mul]; exact norm_fst_le φ

private theorem norm_snd2CLM_le : ‖snd2CLM‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ ↦ by rw [one_mul]; exact norm_snd_le φ

/-- Uniform operator-norm bound `‖PhibSecondFDeriv V₁ V₂ φ ω‖ ≤ K` on `‖φ‖ ≤ R`, independent of
`ω : ℝ`. -/
theorem norm_PhibSecondFDeriv_le {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K > 0, ∀ (φ : SobolevPair 2) (ω : ℝ), ‖φ‖ ≤ R → ‖PhibSecondFDeriv V₁ V₂ φ ω‖ ≤ K := by
  obtain ⟨K₁, hK₁, hb1⟩ := (norm_secondTerm_bound_and_lip hV₂ (t_sign := -1) (s_sign := -1)
    (by norm_num) (by norm_num) norm_snd2CLM_le norm_fst2CLM_le hR).1
  obtain ⟨K₂, hK₂, hb2⟩ := (norm_secondTerm_bound_and_lip hV₁ (t_sign := 1) (s_sign := 1)
    (by norm_num) (by norm_num) norm_snd2CLM_le norm_fst2CLM_le hR).1
  obtain ⟨K₃, hK₃, hb3⟩ := (norm_secondTerm_bound_and_lip hV₁ (t_sign := -1) (s_sign := -1)
    (by norm_num) (by norm_num) norm_fst2CLM_le norm_snd2CLM_le hR).1
  obtain ⟨K₄, hK₄, hb4⟩ := (norm_secondTerm_bound_and_lip hV₂ (t_sign := 1) (s_sign := 1)
    (by norm_num) (by norm_num) norm_fst2CLM_le norm_snd2CLM_le hR).1
  let K : ℝ := 2 * (K₁ + K₂ + K₃ + K₄)
  refine ⟨K, by positivity, fun φ ω hφ ↦ ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity)
    fun u v ↦ ?_⟩
  rw [PhibSecondFDeriv_eq_secondTerm hV₁ hV₂]
  refine (norm_pair_le_two_mul (B := (K₁ + K₂ + K₃ + K₄) * ‖u‖ * ‖v‖)
    (by positivity) ?_ ?_).trans_eq (by dsimp [K]; ring)
  · have huv : 0 ≤ ‖u‖ * ‖v‖ := by positivity
    exact (norm_sub_le _ _).trans ((add_le_add (hb1 φ ω u v hφ) (hb2 φ ω u v hφ)).trans
      (by nlinarith))
  · have huv : 0 ≤ ‖u‖ * ‖v‖ := by positivity
    exact (norm_sub_le _ _).trans ((add_le_add (hb3 φ ω u v hφ) (hb4 φ ω u v hφ)).trans
      (by nlinarith))

/-- Uniform zero-derivative-loss Lipschitz estimate for `PhibSecondFDeriv` on `‖φ‖ ≤ R`. -/
theorem norm_PhibSecondFDeriv_sub_le {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) {R : ℝ} (hR : 0 ≤ R) :
    ∃ L > 0, ∀ {φ₁ φ₂ : SobolevPair 2} {ω₁ ω₂ : ℝ}, ‖φ₁‖ ≤ R → ‖φ₂‖ ≤ R →
      ‖PhibSecondFDeriv V₁ V₂ φ₁ ω₁ - PhibSecondFDeriv V₁ V₂ φ₂ ω₂‖ ≤
        L * (‖φ₁ - φ₂‖ + |ω₁ - ω₂|) := by
  obtain ⟨L₁, hL₁, hb1⟩ := (norm_secondTerm_bound_and_lip hV₂ (t_sign := -1) (s_sign := -1)
    (by norm_num) (by norm_num) norm_snd2CLM_le norm_fst2CLM_le hR).2
  obtain ⟨L₂, hL₂, hb2⟩ := (norm_secondTerm_bound_and_lip hV₁ (t_sign := 1) (s_sign := 1)
    (by norm_num) (by norm_num) norm_snd2CLM_le norm_fst2CLM_le hR).2
  obtain ⟨L₃, hL₃, hb3⟩ := (norm_secondTerm_bound_and_lip hV₁ (t_sign := -1) (s_sign := -1)
    (by norm_num) (by norm_num) norm_fst2CLM_le norm_snd2CLM_le hR).2
  obtain ⟨L₄, hL₄, hb4⟩ := (norm_secondTerm_bound_and_lip hV₂ (t_sign := 1) (s_sign := 1)
    (by norm_num) (by norm_num) norm_fst2CLM_le norm_snd2CLM_le hR).2
  let L : ℝ := 2 * (L₁ + L₂ + L₃ + L₄)
  refine ⟨L, by positivity, fun {φ₁ φ₂ ω₁ ω₂} hφ₁ hφ₂ ↦ ContinuousLinearMap.opNorm_le_bound₂ _
    (by positivity) fun u v ↦ ?_⟩
  simp only [sub_apply, PhibSecondFDeriv_eq_secondTerm hV₁ hV₂]
  refine (norm_pair_le_two_mul
    (B := (L₁ + L₂ + L₃ + L₄) * (‖φ₁ - φ₂‖ + |ω₁ - ω₂|) * ‖u‖ * ‖v‖)
    (by positivity) ?_ ?_).trans_eq (by dsimp [L]; ring)
  · rw [WithLp.sub_fst, WithLp.toLp_fst, WithLp.toLp_fst, sub_sub_sub_comm]
    have d0 : 0 ≤ (‖φ₁ - φ₂‖ + |ω₁ - ω₂|) * ‖u‖ * ‖v‖ := by positivity
    exact (norm_sub_le _ _).trans (by
      nlinarith [hb1 (ω₁ := ω₁) (ω₂ := ω₂) u v hφ₁ hφ₂, hb2 (ω₁ := ω₁) (ω₂ := ω₂) u v hφ₁ hφ₂])
  · rw [WithLp.sub_snd, WithLp.toLp_snd, WithLp.toLp_snd, sub_sub_sub_comm]
    have d0 : 0 ≤ (‖φ₁ - φ₂‖ + |ω₁ - ω₂|) * ‖u‖ * ‖v‖ := by positivity
    exact (norm_sub_le _ _).trans (by
      nlinarith [hb3 (ω₁ := ω₁) (ω₂ := ω₂) u v hφ₁ hφ₂, hb4 (ω₁ := ω₁) (ω₂ := ω₂) u v hφ₁ hφ₂])

theorem continuous_PhibSecondFDeriv {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) :
    Continuous (fun p : SobolevPair 2 × ℝ ↦ PhibSecondFDeriv V₁ V₂ p.1 p.2) := by
  refine continuous_iff_continuousAt.2 fun p₀ ↦ tendsto_iff_norm_sub_tendsto_zero.2 ?_
  obtain ⟨L, _, hsub⟩ := norm_PhibSecondFDeriv_sub_le hV₁ hV₂ (R := ‖p₀.1‖ + 1) (by positivity)
  have h1 : Tendsto (fun p : SobolevPair 2 × ℝ ↦ ‖p.1 - p₀.1‖) (𝓝 p₀) (𝓝 0) := by
    simpa [sub_self, norm_zero] using
      ((continuous_fst.sub continuous_const).norm.continuousAt :
        ContinuousAt (fun p : SobolevPair 2 × ℝ ↦ ‖p.1 - p₀.1‖) p₀).tendsto
  have h2 : Tendsto (fun p : SobolevPair 2 × ℝ ↦ |p.2 - p₀.2|) (𝓝 p₀) (𝓝 0) := by
    simpa [sub_self, abs_zero] using
      ((continuous_snd.sub continuous_const).abs.continuousAt :
        ContinuousAt (fun p : SobolevPair 2 × ℝ ↦ |p.2 - p₀.2|) p₀).tendsto
  have hbound : Tendsto (fun p : SobolevPair 2 × ℝ ↦ L * (‖p.1 - p₀.1‖ + |p.2 - p₀.2|)) (𝓝 p₀)
      (𝓝 0) := by
    simpa [add_zero, mul_zero] using tendsto_const_nhds.mul (h1.add h2)
  have hev : ∀ᶠ p in 𝓝 p₀,
      ‖PhibSecondFDeriv V₁ V₂ p.1 p.2 - PhibSecondFDeriv V₁ V₂ p₀.1 p₀.2‖ ≤
        L * (‖p.1 - p₀.1‖ + |p.2 - p₀.2|) := by
    refine Filter.eventually_of_mem
      ((isOpen_lt (continuous_fst.sub continuous_const).norm continuous_const).mem_nhds
        (by simp : ‖p₀.1 - p₀.1‖ < 1))
      fun p hp ↦ ?_
    exact hsub ((norm_le_norm_sub_add p.1 p₀.1).trans (by
      linarith [show ‖p.1 - p₀.1‖ < 1 from hp])) (by linarith)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun _ ↦ norm_nonneg _) hev

theorem continuous_quantHessian_Phib {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) (m : ℝ) (cFn : ℝ → ℝ) (ε : ℝ) :
    Continuous (fun p : SobolevPair 2 × ℝ ↦
      quantHessian (fun δ ψ θ ↦ Phib V₁ V₂ m (cFn δ) ψ θ) ε p.1 p.2) := by
  simpa only [show (fun p : SobolevPair 2 × ℝ ↦
      quantHessian (fun δ ψ θ ↦ Phib V₁ V₂ m (cFn δ) ψ θ) ε p.1 p.2) =
      fun p : SobolevPair 2 × ℝ ↦ PhibSecondFDeriv V₁ V₂ p.1 p.2 from
    funext fun p ↦ quantHessian_Phib_eq hV₁ hV₂ m cFn ε p.1 p.2] using
    continuous_PhibSecondFDeriv hV₁ hV₂


end PhibHessian

end Papers.arxiv_2412_17733
