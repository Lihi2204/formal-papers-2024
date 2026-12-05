module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebecca Maria Kuntz, Heinrich von Campe,
   Tobias Röspel, Maximilian Philipp Herzog, Björn Malte Schäfer, "Partition function approach
   to non-Gaussian likelihoods: information theory and state variables for Bayesian inference",
   arXiv:2411.13625 (v1), https://arxiv.org/abs/2411.13625, DOI:
   https://doi.org/10.33232/001c.131858. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_13625.GaussianThermodynamics
public import TauCeti.Probability.Distributions.Gaussian.QuadraticForm

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.Tilted
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Gaussian Shifted-Potential Variance and Heat Capacities

Formalizes the second half of Subsection 3.1 (`sect_differential`, `partition_info_new.tex`,
lines 442–471, Eqs. (44)–(47)) of `arXiv:2411.13625v1` under standard Lean axioms, together with
joint intended-domain non-vacuity checks on a non-diagonal `2 × 2` Fisher matrix.

## Main declarations

* `gaussian_expectation_shiftedPotential_eq`: exact Gaussian ensemble expectation
  `⟨Φ_J⟩_{T, J} = H_G(T, J) = n T / 2 - (1 / 2) Jᵀ F⁻¹ J` (Eqs. (34), (38), (44)).
* `gaussian_variance_shiftedPotential_eq`, `gaussian_variance_shiftedPotential_eq_zero_source`:
  exact variance of the shifted potential `Var(Φ_J)_Gauss = ⟨(Φ_J - H_G)^2⟩_{T, J} = n T^2 / 2` and
  source invariance `Var(Φ_J)_Gauss = Var(Φ_0)_Gauss` (Eq. (44)).
* `gaussian_fluctuation_dissipation_eq`, `gaussianHeatCapacity_constSource`,
  `gaussianHeatCapacity_constCov`: fluctuation-dissipation relation
  `T^2 (∂_T H_G)_J = n T^2 / 2 = Var(Φ_J)_Gauss` and heat capacities `C_{JJ} = C_{F⁻¹} = n / 2`
  (Eqs. (45)–(47)).
* `nonDiagonalFisher2`: non-diagonal `2 × 2` positive-definite Fisher matrix witness verifying
  joint satisfiability of the Gaussian thermodynamic and fluctuation theorems.

## Source correspondence

* Subsection 3.1 (`partition_info_new.tex`, lines 442–471, Eqs. (51)–(54)): shifted-potential
  variance `Var(Φ_J)_Gauss = n T^2 / 2`, source invariance, caloric equation of state, and heat
  capacities `C_{JJ} = C_{F⁻¹} = n / 2`.
-/

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability

open scoped BigOperators Topology RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2411_13625

public section

private lemma gaussian_centered_shiftedPotential_eq {n : ℕ} {F : Matrix (Fin n) (Fin n) ℝ}
    (hF : F.PosDef) (J : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    shiftedPotential (gaussianQuadraticPotential F) J x.ofLp =
      (1 / 2 : ℝ) *
        ⟪x - WithLp.toLp 2 (F⁻¹.mulVec J),
          F.toEuclideanLin (x - WithLp.toLp 2 (F⁻¹.mulVec J))⟫ -
      (1 / 2 : ℝ) * (J ⬝ᵥ F⁻¹.mulVec J) := by
  have hF_symm : F.transpose = F := hF.isHermitian
  have hdetF : IsUnit F.det := (Matrix.isUnit_iff_isUnit_det F).mp hF.isUnit
  have hFFinv : F.mulVec (F⁻¹.mulVec J) = J := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv F hdetF, Matrix.one_mulVec]
  have hinner :
      ⟪x - WithLp.toLp 2 (F⁻¹.mulVec J),
        F.toEuclideanLin (x - WithLp.toLp 2 (F⁻¹.mulVec J))⟫ =
      (x.ofLp - F⁻¹.mulVec J) ⬝ᵥ F.mulVec (x.ofLp - F⁻¹.mulVec J) := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsub : (x - WithLp.toLp 2 (F⁻¹.mulVec J)).ofLp = x.ofLp - F⁻¹.mulVec J := rfl
    rw [hsub, Pi.sub_apply]
    ring
  have hquad_sym : x.ofLp ⬝ᵥ F.mulVec (F⁻¹.mulVec J) = J ⬝ᵥ x.ofLp := by
    rw [hFFinv, dotProduct_comm]
  have hquad_sym' : F⁻¹.mulVec J ⬝ᵥ F.mulVec x.ofLp = J ⬝ᵥ x.ofLp := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hF_symm, hFFinv]
  have hquad_expand :
      (x.ofLp - F⁻¹.mulVec J) ⬝ᵥ F.mulVec (x.ofLp - F⁻¹.mulVec J) =
        x.ofLp ⬝ᵥ F.mulVec x.ofLp - 2 * (J ⬝ᵥ x.ofLp) + J ⬝ᵥ F⁻¹.mulVec J := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hquad_sym, hquad_sym',
      hFFinv, dotProduct_comm (F⁻¹.mulVec J) J]
    ring
  rw [hinner, hquad_expand, shiftedPotential_apply, gaussianQuadraticPotential_apply]
  change (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ F.mulVec x.ofLp) - J ⬝ᵥ x.ofLp = _
  ring

private lemma gaussian_ensemble_eq_integral_multivariateGaussian {n : ℕ}
    {F : Matrix (Fin n) (Fin n) ℝ} (hF : F.PosDef) {T : ℝ} (hT : 0 < T) (J : Fin n → ℝ)
    (g : (Fin n → ℝ) → ℝ) :
    ensembleExpectation (jeffreysMeasure (fun _ ↦ F)) (gaussianQuadraticPotential F) T J g =
      ∫ x : EuclideanSpace ℝ (Fin n),
        g x.ofLp ∂multivariateGaussian (WithLp.toLp 2 (F⁻¹.mulVec J)) (T • F⁻¹) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hTne : T ≠ 0 := hT.ne'
  let S : Matrix (Fin n) (Fin n) ℝ := T • F⁻¹
  let m : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (F⁻¹.mulVec J)
  have hS : S.PosDef := hF.inv.smul hT
  have hdetF : IsUnit F.det := (Matrix.isUnit_iff_isUnit_det F).mp hF.isUnit
  have hFFinv : F.mulVec (F⁻¹.mulVec J) = J := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv F hdetF, Matrix.one_mulVec]
  have : Invertible T := invertibleOfNonzero hTne
  have hdetFinv : IsUnit F⁻¹.det := (Matrix.isUnit_iff_isUnit_det F⁻¹).mp hF.inv.isUnit
  have hinv_smul : S⁻¹ = T⁻¹ • F := by
    dsimp only [S]
    rw [Matrix.inv_smul F⁻¹ T hdetFinv, Matrix.nonsing_inv_nonsing_inv F hdetF, invOf_eq_inv]
  have hdetS : S.det = T ^ n * F.det⁻¹ := by simp [S, Fintype.card_fin]
  have hcoeff :
      (2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) =
        (Real.sqrt ((2 * Real.pi * T) ^ n))⁻¹ * jeffreysDensity F := by
    have hdetF_pos : 0 < F.det := hF.det_pos
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have h2piT_pos : 0 < 2 * Real.pi * T := by positivity
    rw [Fintype.card_fin, hdetS, jeffreysDensity_apply,
      Real.mul_rpow (pow_nonneg hT.le n) (inv_nonneg.mpr hdetF_pos.le),
      Real.inv_rpow hdetF_pos.le,
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_neg (pow_nonneg h2piT_pos.le n),
      ← Real.rpow_neg hdetF_pos.le,
      mul_pow (2 * Real.pi) T n,
      Real.mul_rpow (pow_nonneg h2pi_pos.le n) (pow_nonneg hT.le n),
      ← Real.rpow_natCast (2 * Real.pi) n, ← Real.rpow_natCast T n,
      ← Real.rpow_mul h2pi_pos.le, ← Real.rpow_mul hT.le, ← Real.rpow_mul hT.le]
    have he1 : -(n : ℝ) / 2 = (n : ℝ) * -(1 / 2) := by ring
    have he2 : (n : ℝ) * (-1 / 2) = (n : ℝ) * -(1 / 2) := by ring
    have he3 : -(-1 / 2 : ℝ) = 1 / 2 := by ring
    rw [he1, he2, he3]
    ring
  have hdens :
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        (gaussianPartitionVal n T J F)⁻¹ *
          (jeffreysDensity F *
            Real.exp (-(shiftedPotential (gaussianQuadraticPotential F) J x.ofLp) / T))) =
      multivariateGaussianPDFReal m S := by
    ext x
    have hquad := gaussian_centered_shiftedPotential_eq hF J x
    have hinner_S :
        ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ =
          T⁻¹ * ⟪x - m, F.toEuclideanLin (x - m)⟫ := by
      rw [hinv_smul, PiLp.inner_apply, PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, Matrix.smul_mulVec,
        Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hexp_arg :
        -(shiftedPotential (gaussianQuadraticPotential F) J x.ofLp) / T =
          (1 / (2 * T)) * (J ⬝ᵥ F⁻¹.mulVec J) +
            (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2) := by
      rw [hquad, hinner_S]
      field_simp [hTne]
      ring
    rw [multivariateGaussianPDFReal_def, gaussianPartitionVal_apply, hexp_arg, Real.exp_add,
      hcoeff, mul_inv]
    have hexp_ne : Real.exp ((1 / (2 * T)) * (J ⬝ᵥ F⁻¹.mulVec J)) ≠ 0 := Real.exp_ne_zero _
    calc
      ((Real.sqrt ((2 * Real.pi * T) ^ n))⁻¹ *
          (Real.exp ((1 / (2 * T)) * (J ⬝ᵥ F⁻¹.mulVec J)))⁻¹) *
          (jeffreysDensity F *
            (Real.exp ((1 / (2 * T)) * (J ⬝ᵥ F⁻¹.mulVec J)) *
              Real.exp (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2)))
        = ((Real.exp ((1 / (2 * T)) * (J ⬝ᵥ F⁻¹.mulVec J)))⁻¹ *
            Real.exp ((1 / (2 * T)) * (J ⬝ᵥ F⁻¹.mulVec J))) *
            ((Real.sqrt ((2 * Real.pi * T) ^ n))⁻¹ * jeffreysDensity F *
              Real.exp (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2)) := by ring
      _ = (Real.sqrt ((2 * Real.pi * T) ^ n))⁻¹ * jeffreysDensity F *
            Real.exp (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2) := by
          rw [inv_mul_cancel₀ hexp_ne, one_mul]
  rw [ensembleExpectation_def, potentialPartition_gaussian_eq hF hT J, jeffreysMeasure_def,
    integral_withDensity_eq_integral_toReal_smul measurable_const
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hnonneg : 0 ≤ jeffreysDensity F := by
    rw [jeffreysDensity_apply]; exact Real.sqrt_nonneg F.det
  have hrew :
      (gaussianPartitionVal n T J F)⁻¹ *
        ∫ θ : Fin n → ℝ,
          (ENNReal.ofReal (jeffreysDensity F)).toReal •
            (g θ * Real.exp (-(shiftedPotential (gaussianQuadraticPotential F) J θ) / T)) =
      ∫ x : EuclideanSpace ℝ (Fin n),
        g x.ofLp *
          ((gaussianPartitionVal n T J F)⁻¹ *
            (jeffreysDensity F *
              Real.exp (-(shiftedPotential (gaussianQuadraticPotential F) J x.ofLp) / T))) := by
    let e : EuclideanSpace ℝ (Fin n) ≃ᵐ (Fin n → ℝ) :=
      { toEquiv := WithLp.equiv 2 (Fin n → ℝ)
        measurable_toFun := (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).measurable
        measurable_invFun := (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable }
    have hmp : MeasurePreserving e := PiLp.volume_preserving_ofLp (Fin n)
    have hlp :=
      (hmp.integral_comp'
        (fun θ : Fin n → ℝ ↦
          (gaussianPartitionVal n T J F)⁻¹ *
            ((ENNReal.ofReal (jeffreysDensity F)).toReal •
              (g θ * Real.exp (-(shiftedPotential (gaussianQuadraticPotential F) J θ) / T))))).symm
    rw [← integral_const_mul]
    refine hlp.trans ?_
    congr 1 with x
    change (gaussianPartitionVal n T J F)⁻¹ *
        ((ENNReal.ofReal (jeffreysDensity F)).toReal •
          (g x.ofLp * Real.exp (-(shiftedPotential (gaussianQuadraticPotential F) J x.ofLp) / T))) =
      g x.ofLp * ((gaussianPartitionVal n T J F)⁻¹ *
        (jeffreysDensity F *
          Real.exp (-(shiftedPotential (gaussianQuadraticPotential F) J x.ofLp) / T)))
    rw [ENNReal.toReal_ofReal hnonneg, smul_eq_mul]
    ring
  rw [hrew, multivariateGaussian_eq_withDensity hS m,
    integral_withDensity_eq_integral_toReal_smul (measurable_multivariateGaussianPDF m S)
      (Filter.Eventually.of_forall fun _ ↦ multivariateGaussianPDF_lt_top m S _)]
  congr 1 with x
  have hdens_x := congrFun hdens x
  dsimp only at hdens_x
  rw [hdens_x, toReal_multivariateGaussianPDF, smul_eq_mul, mul_comm]

/-- Gaussian ensemble expectation of the shifted potential `⟨Φ_J⟩_{T, J} = H_G(T, J)`
(Eqs. (34), (38)). -/
theorem gaussian_expectation_shiftedPotential_eq {n : ℕ} {F : Matrix (Fin n) (Fin n) ℝ}
    (hF : F.PosDef) {T : ℝ} (hT : 0 < T) (J : Fin n → ℝ) :
    ensembleExpectation (jeffreysMeasure (fun _ ↦ F)) (gaussianQuadraticPotential F) T J
      (shiftedPotential (gaussianQuadraticPotential F) J) =
      gaussianEnthalpy n T J F := by
  let S : Matrix (Fin n) (Fin n) ℝ := T • F⁻¹
  let m : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (F⁻¹.mulVec J)
  have hS : S.PosDef := hF.inv.smul hT
  have hTne : T ≠ 0 := hT.ne'
  have hdetF : IsUnit F.det := (Matrix.isUnit_iff_isUnit_det F).mp hF.isUnit
  have hmean : ∫ y : EuclideanSpace ℝ (Fin n), y ∂multivariateGaussian m S = m :=
    integral_id_multivariateGaussian
  have hquad_int :
      Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        (1 / 2 : ℝ) * ⟪x - m, F.toEuclideanLin (x - m)⟫)
        (multivariateGaussian m S) := by
    have hmemLp : MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 2
        (multivariateGaussian m S) := IsGaussian.memLp_two_id
    have hsub : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ x - m) 2 (multivariateGaussian m S) :=
      hmemLp.sub (memLp_const m)
    have hf_meas :
        Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x - m, F.toEuclideanLin (x - m)⟫) :=
      ((continuous_id.sub continuous_const).inner
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) F).continuous.comp
          (continuous_id.sub continuous_const))).measurable
    have hinner_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        ⟪x - m, F.toEuclideanLin (x - m)⟫) (multivariateGaussian m S) := by
      refine ((MemLp.integrable_norm_pow hsub (by norm_num)).const_mul
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) F‖).mono'
        hf_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs]
      have h1 : |⟪x - m, (Matrix.toEuclideanCLM (𝕜 := ℝ) F) (x - m)⟫| ≤
          ‖x - m‖ * ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) F) (x - m)‖ :=
        abs_real_inner_le_norm _ _
      have h2 : ‖x - m‖ * ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) F) (x - m)‖ ≤
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) F‖ * ‖x - m‖ ^ 2 := by
        calc
          ‖x - m‖ * ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) F) (x - m)‖
            ≤ ‖x - m‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) F‖ * ‖x - m‖) :=
                mul_le_mul_of_nonneg_left ((Matrix.toEuclideanCLM (𝕜 := ℝ) F).le_opNorm _)
                  (norm_nonneg _)
          _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) F‖ * ‖x - m‖ ^ 2 := by ring
      exact h1.trans h2
    exact hinner_int.const_mul (1 / 2 : ℝ)
  have htrace := TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix
    (multivariateGaussian m S) IsGaussian.memLp_two_id F
  rw [hmean, covMatrix_multivariateGaussian m hS.posSemidef] at htrace
  have hFS : F * S = T • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    dsimp only [S]
    rw [Matrix.mul_smul, Matrix.mul_nonsing_inv F hdetF]
  have htr_val : (F * S).trace = (n : ℝ) * T := by
    simp [hFS, Matrix.trace_smul, Fintype.card_fin, mul_comm]
  rw [gaussian_ensemble_eq_integral_multivariateGaussian hF hT J]
  simp_rw [gaussian_centered_shiftedPotential_eq hF J]
  have htrace' : (∫ x : EuclideanSpace ℝ (Fin n), ⟪x - m, F.toEuclideanLin (x - m)⟫
      ∂multivariateGaussian m S) = (F * S).trace := by
    simpa only [real_inner_comm] using htrace
  rw [integral_sub hquad_int (integrable_const _), integral_const_mul, htrace', htr_val,
    integral_const, probReal_univ, one_smul, gaussianEnthalpy_apply]
  ring

private lemma gaussian_centered_quad_iteratedDeriv_two {n : ℕ} {F : Matrix (Fin n) (Fin n) ℝ}
    (hF : F.PosDef) {T : ℝ} (hT : 0 < T) :
    let S : Matrix (Fin n) (Fin n) ℝ := T • F⁻¹
    iteratedDeriv 2
      (cgf (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ⟪z, F.toEuclideanLin z⟫)
        (multivariateGaussian 0 S)) 0 = (n : ℝ) * T ^ 2 / 2 := by
  intro S
  have hS : S.PosDef := hF.inv.smul hT
  have hTne : T ≠ 0 := hT.ne'
  have hdetF : IsUnit F.det := (Matrix.isUnit_iff_isUnit_det F).mp hF.isUnit
  have hFS : F * S = T • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    dsimp only [S]
    rw [Matrix.mul_smul, Matrix.mul_nonsing_inv F hdetF]
  have hsqrt_conj : CFC.sqrt S * F * CFC.sqrt S = T • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    have hRR : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
    have hRdet : (CFC.sqrt S).det ≠ 0 := by
      have hSdet : 0 < S.det := hS.det_pos
      have : (CFC.sqrt S).det = √S.det := by simpa using hS.posSemidef.det_sqrt
      rw [this]; positivity
    have hRunit : IsUnit (CFC.sqrt S) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hRdet)
    apply hRunit.mul_left_cancel
    calc
      CFC.sqrt S * (CFC.sqrt S * F * CFC.sqrt S)
        = (CFC.sqrt S * CFC.sqrt S) * F * CFC.sqrt S := by simp [Matrix.mul_assoc]
      _ = S * F * CFC.sqrt S := by rw [hRR]
      _ = (T • (1 : Matrix (Fin n) (Fin n) ℝ)) * CFC.sqrt S := by
          dsimp only [S]
          rw [Matrix.smul_mul, Matrix.nonsing_inv_mul F hdetF]
      _ = CFC.sqrt S * (T • (1 : Matrix (Fin n) (Fin n) ℝ)) := by simp
  have hev :
      cgf (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ⟪z, F.toEuclideanLin z⟫)
        (multivariateGaussian 0 S) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ -((n : ℝ) / 2) * Real.log (1 - t * T) := by
    have hopen : IsOpen {t : ℝ | 1 - t * T > 0} :=
      isOpen_lt continuous_const (continuous_const.sub (continuous_id.mul continuous_const))
    have h0mem : (0 : ℝ) ∈ {t : ℝ | 1 - t * T > 0} := by simp
    filter_upwards [hopen.mem_nhds h0mem] with t ht
    have hpos_mat : (1 - t • (CFC.sqrt S * F * CFC.sqrt S)).PosDef := by
      have hmat_eq : (1 : Matrix (Fin n) (Fin n) ℝ) - t • (CFC.sqrt S * F * CFC.sqrt S) =
          (1 - t * T) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
        rw [hsqrt_conj, smul_smul, sub_smul, one_smul]
      rw [hmat_eq]
      exact Matrix.PosDef.one.smul ht
    have hpos_mat' : (1 - (2 * (t / 2)) • (CFC.sqrt S * F * CFC.sqrt S)).PosDef := by
      have h2t : 2 * (t / 2) = t := by ring
      rwa [h2t]
    have hcgf_half :
        cgf (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ⟪z, F.toEuclideanLin z⟫)
          (multivariateGaussian 0 S) t =
        cgf (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪z, F.toEuclideanLin z⟫)
          (multivariateGaussian 0 S) (t / 2) := by
      simp only [cgf, mgf]
      congr 3 with z
      ring
    have hcgf := cgf_inner_toEuclideanLin_multivariateGaussian hS.posSemidef hF.isHermitian
      hpos_mat'
    have hmat_fs : (1 : Matrix (Fin n) (Fin n) ℝ) - (2 * (t / 2)) • (F * S) =
        (1 - t * T) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [hFS, smul_smul, sub_smul, one_smul]
      congr 1
      ring
    rw [hcgf_half, hcgf, hmat_fs, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_fin, Real.log_pow]
    ring
  rw [hev.iteratedDeriv_eq 2, iteratedDeriv_succ', iteratedDeriv_one]
  have h1 : ∀ t ∈ {s : ℝ | 1 - s * T > 0},
      HasDerivAt (fun s : ℝ ↦ -((n : ℝ) / 2) * Real.log (1 - s * T))
        (((n : ℝ) * T / 2) * (1 - t * T)⁻¹) t := by
    intro t ht
    have ht_pos : 0 < 1 - t * T := ht
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s * T) (-T) t := by
      simpa using ((hasDerivAt_id t).mul_const T).const_sub 1
    have hlog := hlin.log ht_pos.ne'
    convert hlog.const_mul (-((n : ℝ) / 2)) using 1
    field_simp [ht_pos.ne']
  have hopen : IsOpen {s : ℝ | 1 - s * T > 0} :=
    isOpen_lt continuous_const (continuous_const.sub (continuous_id.mul continuous_const))
  have h0mem : (0 : ℝ) ∈ {s : ℝ | 1 - s * T > 0} := by simp
  have hd1_ev :
      deriv (fun s : ℝ ↦ -((n : ℝ) / 2) * Real.log (1 - s * T)) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ ↦ ((n : ℝ) * T / 2) * (1 - t * T)⁻¹ := by
    filter_upwards [hopen.mem_nhds h0mem] with t ht using (h1 t ht).deriv
  rw [hd1_ev.deriv_eq]
  have hlin0 : HasDerivAt (fun s : ℝ ↦ 1 - s * T) (-T) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const T).const_sub 1
  have hinv0 := (hlin0.inv (by simp)).const_mul ((n : ℝ) * T / 2)
  have hinv0' : HasDerivAt (fun t : ℝ ↦ ((n : ℝ) * T / 2) * (1 - t * T)⁻¹)
      (((n : ℝ) * T / 2) * (-(-T) / (1 - 0 * T) ^ 2)) 0 := hinv0
  rw [hinv0'.deriv]
  simp
  ring

/-- Variance of the shifted potential in the Gaussian ensemble (Eq. (44)):
`Var(Φ_J)_Gauss = ⟨(Φ_J - H_G)^2⟩_{T, J} = n T^2 / 2`. -/
theorem gaussian_variance_shiftedPotential_eq {n : ℕ} {F : Matrix (Fin n) (Fin n) ℝ}
    (hF : F.PosDef) {T : ℝ} (hT : 0 < T) (J : Fin n → ℝ) :
    ensembleExpectation (jeffreysMeasure (fun _ ↦ F)) (gaussianQuadraticPotential F) T J
      (fun θ ↦ (shiftedPotential (gaussianQuadraticPotential F) J θ -
        gaussianEnthalpy n T J F) ^ 2) =
      (n : ℝ) * T ^ 2 / 2 := by
  let S : Matrix (Fin n) (Fin n) ℝ := T • F⁻¹
  let m : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (F⁻¹.mulVec J)
  have hS : S.PosDef := hF.inv.smul hT
  have hTne : T ≠ 0 := hT.ne'
  have hdetF : IsUnit F.det := (Matrix.isUnit_iff_isUnit_det F).mp hF.isUnit
  have hFS : F * S = T • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    dsimp only [S]
    rw [Matrix.mul_smul, Matrix.mul_nonsing_inv F hdetF]
  have hsqrt_conj : CFC.sqrt S * F * CFC.sqrt S = T • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    have hRR : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
    have hRdet : (CFC.sqrt S).det ≠ 0 := by
      have hSdet : 0 < S.det := hS.det_pos
      have : (CFC.sqrt S).det = √S.det := by simpa using hS.posSemidef.det_sqrt
      rw [this]; positivity
    have hRunit : IsUnit (CFC.sqrt S) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hRdet)
    apply hRunit.mul_left_cancel
    calc
      CFC.sqrt S * (CFC.sqrt S * F * CFC.sqrt S)
        = (CFC.sqrt S * CFC.sqrt S) * F * CFC.sqrt S := by simp [Matrix.mul_assoc]
      _ = S * F * CFC.sqrt S := by rw [hRR]
      _ = (T • (1 : Matrix (Fin n) (Fin n) ℝ)) * CFC.sqrt S := by
          dsimp only [S]
          rw [Matrix.smul_mul, Matrix.nonsing_inv_mul F hdetF]
      _ = CFC.sqrt S * (T • (1 : Matrix (Fin n) (Fin n) ℝ)) := by simp
  let Q : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun z ↦ (1 / 2 : ℝ) * ⟪z, F.toEuclideanLin z⟫
  have h0_int : (0 : ℝ) ∈ interior (integrableExpSet Q (multivariateGaussian 0 S)) := by
    have hsub : {t : ℝ | 1 - t * T > 0} ⊆ integrableExpSet Q (multivariateGaussian 0 S) := by
      intro t ht
      have hpos_mat : (1 - t • (CFC.sqrt S * F * CFC.sqrt S)).PosDef := by
        have hmat_eq : (1 : Matrix (Fin n) (Fin n) ℝ) - t • (CFC.sqrt S * F * CFC.sqrt S) =
            (1 - t * T) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
          rw [hsqrt_conj, smul_smul, sub_smul, one_smul]
        rw [hmat_eq]
        exact Matrix.PosDef.one.smul ht
      have hpos_mat' : (1 - (2 * (t / 2)) • (CFC.sqrt S * F * CFC.sqrt S)).PosDef := by
        have h2t : 2 * (t / 2) = t := by ring
        rwa [h2t]
      have hmem := (mem_integrableExpSet_inner_toEuclideanLin_multivariateGaussian_iff
        S hF.isHermitian (t / 2)).mpr hpos_mat'
      have hQ : (fun z : EuclideanSpace ℝ (Fin n) ↦ Real.exp (t * Q z)) =
          fun z : EuclideanSpace ℝ (Fin n) ↦ Real.exp ((t / 2) * ⟪z, F.toEuclideanLin z⟫) := by
        ext z; congr 1; dsimp only [Q]; ring
      change Integrable (fun z ↦ Real.exp (t * Q z)) (multivariateGaussian 0 S)
      rw [hQ]
      exact hmem
    have hopen : IsOpen {t : ℝ | 1 - t * T > 0} :=
      isOpen_lt continuous_const (continuous_const.sub (continuous_id.mul continuous_const))
    have h0mem : (0 : ℝ) ∈ {t : ℝ | 1 - t * T > 0} := by simp
    exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hopen.mem_nhds h0mem) hsub)
  have hvar_tilted := ProbabilityTheory.variance_tilted_mul (X := Q) (μ := multivariateGaussian 0 S)
    h0_int
  have hmean_tilted := ProbabilityTheory.integral_tilted_mul_self (X := Q)
    (μ := multivariateGaussian 0 S) h0_int
  have htilt0 : (multivariateGaussian 0 S).tilted ((0 : ℝ) * Q ·) = multivariateGaussian 0 S := by
    simp
  rw [htilt0, gaussian_centered_quad_iteratedDeriv_two hF hT] at hvar_tilted
  rw [htilt0] at hmean_tilted
  have hmean_Q : ∫ z, Q z ∂multivariateGaussian 0 S = (n : ℝ) * T / 2 := by
    have htr := TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix
      (multivariateGaussian 0 S) IsGaussian.memLp_two_id F
    simp only [integral_id_multivariateGaussian, sub_zero,
      covMatrix_multivariateGaussian 0 hS.posSemidef, hFS, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul, real_inner_comm] at htr
    calc
      ∫ z, Q z ∂multivariateGaussian 0 S
        = (1 / 2 : ℝ) * ∫ z, ⟪z, F.toEuclideanLin z⟫ ∂multivariateGaussian 0 S :=
            integral_const_mul _ _
      _ = (n : ℝ) * T / 2 := by rw [htr]; ring
  have hQ_meas : Measurable Q :=
    (continuous_const.mul
      (continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) F).continuous)).measurable
  rw [variance_eq_integral hQ_meas.aemeasurable, hmean_Q] at hvar_tilted
  have hmap :
      (multivariateGaussian m S).map (fun x : EuclideanSpace ℝ (Fin n) ↦ x - m) =
        multivariateGaussian 0 S := by
    have h1 := map_add_smul_multivariateGaussian m hS.posSemidef (-m) 1
    simpa [sub_eq_add_neg, add_comm] using h1
  rw [gaussian_ensemble_eq_integral_multivariateGaussian hF hT J]
  have hrew_integrand :
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        (shiftedPotential (gaussianQuadraticPotential F) J x.ofLp -
          gaussianEnthalpy n T J F) ^ 2) =
      fun x : EuclideanSpace ℝ (Fin n) ↦ (Q (x - m) - (n : ℝ) * T / 2) ^ 2 := by
    ext x
    rw [gaussian_centered_shiftedPotential_eq hF J x, gaussianEnthalpy_apply]
    dsimp only [Q, m]
    ring
  have hsub_meas : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ x - m) :=
    (continuous_id.sub continuous_const).measurable
  have hsq_meas : Measurable (fun z : EuclideanSpace ℝ (Fin n) ↦ (Q z - (n : ℝ) * T / 2) ^ 2) :=
    (hQ_meas.sub measurable_const).pow_const 2
  rw [hrew_integrand, ← hvar_tilted, ← hmap,
    integral_map hsub_meas.aemeasurable hsq_meas.aestronglyMeasurable]

/-- Source invariance of the Gaussian potential variance (Eq. (44)):
`Var(Φ_J)_Gauss = Var(Φ_0)_Gauss`. -/
theorem gaussian_variance_shiftedPotential_eq_zero_source {n : ℕ} {F : Matrix (Fin n) (Fin n) ℝ}
    (hF : F.PosDef) {T : ℝ} (hT : 0 < T) (J : Fin n → ℝ) :
    ensembleExpectation (jeffreysMeasure (fun _ ↦ F)) (gaussianQuadraticPotential F) T J
      (fun θ ↦ (shiftedPotential (gaussianQuadraticPotential F) J θ -
        gaussianEnthalpy n T J F) ^ 2) =
    ensembleExpectation (jeffreysMeasure (fun _ ↦ F)) (gaussianQuadraticPotential F) T 0
      (fun θ ↦ (shiftedPotential (gaussianQuadraticPotential F) 0 θ -
        gaussianEnthalpy n T 0 F) ^ 2) := by
  rw [gaussian_variance_shiftedPotential_eq hF hT J,
    gaussian_variance_shiftedPotential_eq hF hT 0]

/-- Fluctuation-dissipation identity `T^2 (∂_T H_G)_{J} = n T^2 / 2 = Var(Φ_J)_Gauss` linking
the temperature derivative of enthalpy to the shifted-potential variance (lines 442–445). -/
theorem gaussian_fluctuation_dissipation_eq (n : ℕ) (T : ℝ) (J : Fin n → ℝ)
    (F : Matrix (Fin n) (Fin n) ℝ) :
    T ^ 2 * deriv (fun t ↦ gaussianEnthalpy n t J F) T = (n : ℝ) * T ^ 2 / 2 := by
  have hd : HasDerivAt (fun t ↦ gaussianEnthalpy n t J F) ((n : ℝ) / 2) T := by
    simpa using hasDerivAt_gaussianEnthalpy_curve (F := F) (J := fun _ ↦ J) (hasDerivAt_id T)
      (hasDerivAt_const T (J ⬝ᵥ F⁻¹.mulVec J))
  rw [hd.deriv]
  ring

/-- Gaussian heat capacity at fixed source `C_{JJ} := (∂_T H_G)_J = n / 2` (Eq. (47)). -/
theorem gaussianHeatCapacity_constSource (n : ℕ) (T : ℝ) (J : Fin n → ℝ)
    (F : Matrix (Fin n) (Fin n) ℝ) :
    deriv (fun t ↦ gaussianEnthalpy n t J F) T = (n : ℝ) / 2 := by
  have hd : HasDerivAt (fun t ↦ gaussianEnthalpy n t J F) ((n : ℝ) / 2) T := by
    simpa using hasDerivAt_gaussianEnthalpy_curve (F := F) (J := fun _ ↦ J) (hasDerivAt_id T)
      (hasDerivAt_const T (J ⬝ᵥ F⁻¹.mulVec J))
  exact hd.deriv

/-- Gaussian heat capacity at fixed inverse Fisher covariance `C_{F⁻¹} := (∂_T U_G)_{F⁻¹} = n / 2`
(Eq. (47)). -/
theorem gaussianHeatCapacity_constCov (n : ℕ) (T : ℝ) :
    deriv (fun t ↦ gaussianInternalEnergy n t) T = (n : ℝ) / 2 :=
  (hasDerivAt_gaussianInternalEnergy n T).deriv

/-! ### Non-Diagonal `2 × 2` Joint Non-Vacuity Witness -/

/-- Non-diagonal `2 × 2` symmetric Fisher matrix `[[2, 1], [1, 2]]` with determinant `3 > 0`. -/
def nonDiagonalFisher2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else 1

theorem nonDiagonalFisher2_def :
    nonDiagonalFisher2 = Matrix.of fun i j : Fin 2 ↦ if i = j then 2 else 1 := by rfl

@[simp]
theorem nonDiagonalFisher2_apply (i j : Fin 2) :
    nonDiagonalFisher2 i j = if i = j then 2 else 1 := by rfl

/-- The non-diagonal `2 × 2` Fisher matrix `[[2, 1], [1, 2]]` is positive definite. -/
theorem nonDiagonalFisher2_posDef : nonDiagonalFisher2.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [nonDiagonalFisher2_apply]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      nonDiagonalFisher2_apply, ↓reduceIte, zero_ne_one, one_ne_zero]
    have hsq :
        x 0 * (2 * x 0 + 1 * x 1) + x 1 * (1 * x 0 + 2 * x 1) =
          (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by ring
    rw [hsq]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      ext i
      fin_cases i <;> simp [h]
    rcases hne with h0 | h1
    · positivity
    · positivity

/-- Joint instantiation of the Gaussian partition function, shifted-potential mean, and
shifted-potential variance on `nonDiagonalFisher2` at `T = 2` and nonzero source `J = ![1, -1]`. -/
theorem nonDiagonalFisher2_joint_instantiation :
    let J : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
    potentialPartition (jeffreysMeasure (fun _ ↦ nonDiagonalFisher2))
        (gaussianQuadraticPotential nonDiagonalFisher2) 2 J =
      gaussianPartitionVal 2 2 J nonDiagonalFisher2 ∧
    ensembleExpectation (jeffreysMeasure (fun _ ↦ nonDiagonalFisher2))
        (gaussianQuadraticPotential nonDiagonalFisher2) 2 J
        (shiftedPotential (gaussianQuadraticPotential nonDiagonalFisher2) J) =
      gaussianEnthalpy 2 2 J nonDiagonalFisher2 ∧
    ensembleExpectation (jeffreysMeasure (fun _ ↦ nonDiagonalFisher2))
        (gaussianQuadraticPotential nonDiagonalFisher2) 2 J
        (fun θ ↦ (shiftedPotential (gaussianQuadraticPotential nonDiagonalFisher2) J θ -
          gaussianEnthalpy 2 2 J nonDiagonalFisher2) ^ 2) = 4 := by
  intro J
  refine ⟨potentialPartition_gaussian_eq nonDiagonalFisher2_posDef two_pos J,
    gaussian_expectation_shiftedPotential_eq nonDiagonalFisher2_posDef two_pos J, ?_⟩
  rw [gaussian_variance_shiftedPotential_eq nonDiagonalFisher2_posDef two_pos J]
  norm_num

end

end Papers.arxiv_2411_13625
