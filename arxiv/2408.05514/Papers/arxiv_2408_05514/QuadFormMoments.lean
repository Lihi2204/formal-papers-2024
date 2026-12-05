module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyao Wang and Miles E. Lopes, "Testing
   Elliptical Models in High Dimensions", arXiv:2408.05514, https://arxiv.org/abs/2408.05514.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2408_05514.Background

import PaperLib.Probability.Concentration.GaussianQuadraticForm
import PaperLib.Probability.Concentration.SubGamma
import PaperLib.Probability.Moments.SecondMomentMatrix
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm

/-!
# Gaussian Quadratic-Form Concentration and Exact Moments

Formalizes Bai–Silverstein `L^q` concentration for Gaussian quadratic forms (`lem:8thquadformofz`),
dimension-free upper and lower bounds for `gaussianQuadMoment`, and Magnus exact formulas for
Gaussian quadratic moments of orders `1` through `4` (`lem:momentsofz`).

## Main declarations

* `eLpNorm_inner_sub_trace_stdGaussian_le`: Bai–Silverstein `L^q` concentration
  (`lem:8thquadformofz`, Bai and Silverstein 2010, Lemma B.26).
* `exists_bound_gaussianQuadMoment_of_posSemidef`, `trace_pow_le_gaussianQuadMoment`: dimension-free
  upper bound and Jensen lower bound on `gaussianQuadMoment S k` for positive semidefinite `S`.
* `gaussianQuadMoment_one`, `gaussianQuadMoment_two`, `gaussianQuadMoment_three`,
  `gaussianQuadMoment_four`: Magnus exact higher quadratic moments (`lem:momentsofz`).

## Source correspondence

Formalizes Appendix D lemmas `lem:8thquadformofz` and `lem:momentsofz` of
`JASA_resubmit.tex`.

## Formalization Notes

None in this module.
-/

@[expose] public section
noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace MatrixOrder NNReal Topology

namespace Papers.arxiv_2408_05514

/-! ### 1. Gaussian Quadratic Form `L^q` Bound (`lem:8thquadformofz`) -/

section GaussianQuadConcentration

open scoped Matrix.Norms.L2Operator

private lemma inner_toEuclideanLin_nonneg_of_posSemidef {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) (z : EuclideanSpace ℝ (Fin p)) :
    0 ≤ ⟪z, S.toEuclideanLin z⟫_ℝ := by
  have h := hS.dotProduct_mulVec_nonneg z.ofLp
  rw [PiLp.inner_apply]
  refine h.trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
  simp [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, mulVec, dotProduct, mul_comm]

private lemma memLp_of_integrable_norm_pow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {k : ℕ} (hk : 0 < k) (hf_meas : AEStronglyMeasurable f μ)
    (hf_int : Integrable (fun ω ↦ |f ω| ^ k) μ) : MemLp f (k : ℝ≥0∞) μ := by
  have hk0 : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast hk.ne'
  have hktop : (k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top k
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hk0 hktop hf_meas,
    ENNReal.toReal_natCast]
  have hlt : ∫⁻ ω, ‖f ω‖ₑ ^ (k : ℝ) ∂μ < ⊤ := by
    have heq : (fun ω ↦ ‖f ω‖ₑ ^ (k : ℝ)) = fun ω ↦ ENNReal.ofReal (|f ω| ^ k) := by
      ext ω
      rw [ENNReal.rpow_natCast, ← ofReal_norm, Real.norm_eq_abs,
        ENNReal.ofReal_pow (abs_nonneg _)]
    rw [heq]
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω ↦
      pow_nonneg (abs_nonneg _) k)).mp hf_int.hasFiniteIntegral
  exact ENNReal.rpow_lt_top_iff_of_pos (by positivity) |>.mpr hlt

private lemma inner_toEuclideanLin_transpose {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ)
    (z : EuclideanSpace ℝ (Fin p)) :
    ⟪z, Mᵀ.toEuclideanLin z⟫_ℝ = ⟪z, M.toEuclideanLin z⟫_ℝ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial M,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
    real_inner_comm]

private lemma inner_symmPart_eq {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ)
    (z : EuclideanSpace ℝ (Fin p)) :
    ⟪z, ((1 / 2 : ℝ) • (M + Mᵀ)).toEuclideanLin z⟫_ℝ = ⟪z, M.toEuclideanLin z⟫_ℝ := by
  simp only [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, inner_smul_right,
    inner_add_right, inner_toEuclideanLin_transpose]
  ring

private lemma trace_symmPart_mul_self_le {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) :
    let B := (1 / 2 : ℝ) • (M + Mᵀ)
    B.IsHermitian ∧ (B * B).trace ≤ (M * Mᵀ).trace := by
  intro B
  have hB : B.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    dsimp only [B]
    rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  refine ⟨hB, ?_⟩
  have htr_nonneg : 0 ≤ ((M - Mᵀ)ᵀ * (M - Mᵀ)).trace :=
    Matrix.trace_transpose_mul_self_nonneg (M - Mᵀ)
  have h1 : (Mᵀ * M).trace = (M * Mᵀ).trace := Matrix.trace_mul_comm Mᵀ M
  have h2 : (Mᵀ * Mᵀ).trace = (M * M).trace := by
    calc (Mᵀ * Mᵀ).trace = ((M * M)ᵀ).trace := by rw [Matrix.transpose_mul]
      _ = (M * M).trace := Matrix.trace_transpose _
  have hMM : (M * M).trace ≤ (M * Mᵀ).trace := by
    have hdiff : ((M - Mᵀ)ᵀ * (M - Mᵀ)).trace =
        2 * (M * Mᵀ).trace - 2 * (M * M).trace := by
      rw [Matrix.transpose_sub, Matrix.transpose_transpose, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, h1, h2]
      ring
    linarith
  have hBB : (B * B).trace = ((M * M).trace + (M * Mᵀ).trace) / 2 := by
    dsimp only [B]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_add, h1, h2]
    ring
  rw [hBB]; linarith

private lemma l2_opNorm_le_sqrt_trace_mul_self {p : ℕ} {B : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.IsHermitian) : ‖B‖ ≤ √((B * B).trace) := by
  rw [hB.l2_opNorm_eq_norm_eigenvalues]
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs]
  refine Real.le_sqrt_of_sq_le ?_
  rw [← sq_abs, hB.trace_mul_self_eq_sum_eigenvalues_sq]
  simpa only [sq_abs] using Finset.single_le_sum (fun j _ ↦ sq_nonneg (hB.eigenvalues j))
    (Finset.mem_univ i)

private lemma matrix_eq_zero_of_trace_mul_transpose_eq_zero {p : ℕ}
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : (M * Mᵀ).trace = 0) : M = 0 := by
  have htr : ((Mᵀ)ᵀ * Mᵀ).trace = ∑ k : Fin p, ∑ i : Fin p, Mᵀ k i ^ 2 :=
    Matrix.trace_transpose_mul_self_eq_sum_sq Mᵀ
  rw [Matrix.transpose_transpose] at htr
  have hsq : ∑ k : Fin p, ∑ i : Fin p, M i k ^ 2 = 0 := by
    simpa only [Matrix.transpose_apply] using htr.symm.trans hM
  have h0 : ∀ k ∈ (Finset.univ : Finset (Fin p)), ∑ i : Fin p, M i k ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hsq
  ext i k
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (M j k)).mp
    (h0 k (Finset.mem_univ k)) i (Finset.mem_univ i))

private lemma integral_abs_subGamma_pow_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → ℝ} (hY : HasTwoSidedSubGammaMGF Y 2 2 μ) (m : ℕ) :
    Integrable (fun ω ↦ |Y ω| ^ m) μ ∧
      ∫ ω, |Y ω| ^ m ∂μ ≤ (4 : ℝ) ^ m * (Nat.factorial m : ℝ) * (2 * Real.exp (1 / 8)) := by
  have hct : ((2 : ℝ≥0) : ℝ) * |(1 / 4 : ℝ)| < 1 := by norm_num
  have hct_neg : ((2 : ℝ≥0) : ℝ) * |-(1 / 4 : ℝ)| < 1 := by norm_num
  have hint_pos : Integrable (fun ω ↦ Real.exp ((1 / 4 : ℝ) * Y ω)) μ := hY.integrable_exp_mul hct
  have hint_neg : Integrable (fun ω ↦ Real.exp (-(1 / 4 : ℝ) * Y ω)) μ :=
    hY.integrable_exp_mul hct_neg
  have hmgf_pos : ∫ ω, Real.exp ((1 / 4 : ℝ) * Y ω) ∂μ ≤ Real.exp (1 / 8) := by
    have h := hY.mgf_le hct; rw [mgf] at h
    exact h.trans_eq (congrArg Real.exp (by norm_num))
  have hmgf_neg : ∫ ω, Real.exp (-(1 / 4 : ℝ) * Y ω) ∂μ ≤ Real.exp (1 / 8) := by
    have h := hY.mgf_le hct_neg; rw [mgf] at h
    exact h.trans_eq (congrArg Real.exp (by norm_num))
  have hfact_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hpow_le : ∀ ω : Ω, |Y ω| ^ m ≤
      (4 : ℝ) ^ m * (Nat.factorial m : ℝ) * (Real.exp ((1 / 4 : ℝ) * Y ω) +
        Real.exp (-(1 / 4 : ℝ) * Y ω)) := fun ω ↦ by
    have hdiv : (|Y ω| / 4) ^ m / (Nat.factorial m : ℝ) ≤ Real.exp (|Y ω| / 4) :=
      Real.pow_div_factorial_le_exp (|Y ω| / 4) (by positivity) m
    have hexp_abs : Real.exp (|Y ω| / 4) ≤
        Real.exp ((1 / 4 : ℝ) * Y ω) + Real.exp (-(1 / 4 : ℝ) * Y ω) := by
      rcases le_total 0 (Y ω) with hy | hy
      · have harg : |Y ω| / 4 = (1 / 4 : ℝ) * Y ω := by rw [abs_of_nonneg hy]; ring
        rw [harg]; exact le_add_of_nonneg_right (Real.exp_pos _).le
      · have harg : |Y ω| / 4 = -(1 / 4 : ℝ) * Y ω := by rw [abs_of_nonpos hy]; ring
        rw [harg]; exact le_add_of_nonneg_left (Real.exp_pos _).le
    have hmul : (|Y ω| / 4) ^ m ≤ (Nat.factorial m : ℝ) * Real.exp (|Y ω| / 4) :=
      ((div_le_iff₀ hfact_pos).mp hdiv).trans_eq (mul_comm _ _)
    calc |Y ω| ^ m = (4 : ℝ) ^ m * (|Y ω| / 4) ^ m := by rw [div_pow]; field_simp
      _ ≤ (4 : ℝ) ^ m * ((Nat.factorial m : ℝ) * Real.exp (|Y ω| / 4)) := by gcongr
      _ ≤ (4 : ℝ) ^ m * ((Nat.factorial m : ℝ) * (Real.exp ((1 / 4 : ℝ) * Y ω) +
            Real.exp (-(1 / 4 : ℝ) * Y ω))) := by gcongr
      _ = (4 : ℝ) ^ m * (Nat.factorial m : ℝ) * (Real.exp ((1 / 4 : ℝ) * Y ω) +
            Real.exp (-(1 / 4 : ℝ) * Y ω)) := by ring
  have hint_dom : Integrable (fun ω ↦ (4 : ℝ) ^ m * (Nat.factorial m : ℝ) *
      (Real.exp ((1 / 4 : ℝ) * Y ω) + Real.exp (-(1 / 4 : ℝ) * Y ω))) μ :=
    (hint_pos.add hint_neg).const_mul _
  have hYm : AEStronglyMeasurable Y μ := HasSubGammaMGF.aestronglyMeasurable hY.right
  have hint_pow : Integrable (fun ω ↦ |Y ω| ^ m) μ := by
    refine hint_dom.mono' ((continuous_abs.pow m).comp_aestronglyMeasurable hYm)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) m)]
    exact hpow_le ω
  refine ⟨hint_pow, ?_⟩
  calc ∫ ω, |Y ω| ^ m ∂μ
      ≤ ∫ ω, (4 : ℝ) ^ m * (Nat.factorial m : ℝ) * (Real.exp ((1 / 4 : ℝ) * Y ω) +
          Real.exp (-(1 / 4 : ℝ) * Y ω)) ∂μ :=
        integral_mono hint_pow hint_dom hpow_le
    _ = (4 : ℝ) ^ m * (Nat.factorial m : ℝ) *
          ((∫ ω, Real.exp ((1 / 4 : ℝ) * Y ω) ∂μ) + ∫ ω, Real.exp (-(1 / 4 : ℝ) * Y ω) ∂μ) := by
        rw [integral_const_mul, integral_add hint_pos hint_neg]
    _ ≤ (4 : ℝ) ^ m * (Nat.factorial m : ℝ) * (2 * Real.exp (1 / 8)) := by gcongr; linarith

/-- **Bai–Silverstein `L^q` concentration for Gaussian quadratic forms** (`lem:8thquadformofz`,
Bai and Silverstein 2010, Lemma B.26): for any `q ≥ 1`, there exists a constant `C > 0` depending
only on `q` such that for all dimensions `p` and matrices `M ∈ ℝ^{p × p}`,
`‖zᵀ M z - tr(M)‖_{L^q} ≤ C * (tr(M Mᵀ))^{1/2}`. -/
theorem eLpNorm_inner_sub_trace_stdGaussian_le {q : ℝ} (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ),
      (eLpNorm (fun z : EuclideanSpace ℝ (Fin p) ↦ ⟪z, M.toEuclideanLin z⟫_ℝ - M.trace)
        (ENNReal.ofReal q) (stdGaussian (EuclideanSpace ℝ (Fin p)))).toReal ≤
        C * √((M * Mᵀ).trace) := by
  let m : ℕ := Nat.ceil q
  have hm_pos : 1 ≤ m := Nat.one_le_cast.mp (hq.trans (Nat.le_ceil q))
  have hqm : q ≤ (m : ℝ) := Nat.le_ceil q
  let K : ℝ := (4 : ℝ) ^ m * (Nat.factorial m : ℝ) * (2 * Real.exp (1 / 8))
  have hK : 0 < K := by positivity
  let C : ℝ := K ^ (1 / (m : ℝ))
  have hC : 0 < C := Real.rpow_pos_of_pos hK _
  refine ⟨C, hC, fun {p} M ↦ ?_⟩
  let μ := stdGaussian (EuclideanSpace ℝ (Fin p))
  have htr_nn : 0 ≤ (M * Mᵀ).trace := by
    have htr := Matrix.trace_transpose_mul_self_nonneg Mᵀ
    simpa only [Matrix.transpose_transpose] using htr
  rcases htr_nn.eq_or_lt with hzero | hpos
  · have hM0 : M = 0 := matrix_eq_zero_of_trace_mul_transpose_eq_zero hzero.symm
    subst hM0; simp [Matrix.trace]
  · set σ : ℝ := √((M * Mᵀ).trace)
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hpos
    have hσ_sq : σ ^ 2 = (M * Mᵀ).trace := Real.sq_sqrt hpos.le
    let B : Matrix (Fin p) (Fin p) ℝ := (1 / 2 : ℝ) • (M + Mᵀ)
    obtain ⟨hB, hBB_le⟩ := trace_symmPart_mul_self_le M
    have hB_tr : B.trace = M.trace := by
      simp [B, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_transpose]; ring
    have hdiff_eq (z : EuclideanSpace ℝ (Fin p)) :
        ⟪z, M.toEuclideanLin z⟫_ℝ - M.trace =
          σ * (σ⁻¹ * (⟪z, B.toEuclideanLin z⟫_ℝ - B.trace)) := by
      rw [inner_symmPart_eq, hB_tr]; field_simp [hσ_pos.ne']
    let Y : EuclideanSpace ℝ (Fin p) → ℝ := fun z ↦ σ⁻¹ * (⟪z, B.toEuclideanLin z⟫_ℝ - B.trace)
    have hsg0 := ProbabilityTheory.hasTwoSidedSubGammaMGF_inner_toEuclideanLin_sub_trace_stdGaussian
      (ι := Fin p) hB
    have hsg_scaled := hsg0.const_mul σ⁻¹
    have hv_le : ‖σ⁻¹‖₊ ^ 2 * (2 * Real.toNNReal (B * B).trace) ≤ 2 := by
      rw [← NNReal.coe_le_coe]
      push_cast
      rw [Real.coe_toNNReal _ hB.trace_mul_self_nonneg, Real.norm_eq_abs, abs_inv,
        abs_of_pos hσ_pos]
      have hdiv : (σ⁻¹) ^ 2 * (2 * (B * B).trace) = 2 * ((B * B).trace / σ ^ 2) := by ring
      rw [hdiv, hσ_sq]
      linarith [(div_le_one hpos).mpr hBB_le]
    have hc_le : ‖σ⁻¹‖₊ * (2 * ‖B‖₊) ≤ 2 := by
      rw [← NNReal.coe_le_coe]
      push_cast
      rw [Real.norm_eq_abs, abs_inv, abs_of_pos hσ_pos]
      have hnorm_le : ‖B‖ ≤ σ :=
        (l2_opNorm_le_sqrt_trace_mul_self hB).trans (Real.sqrt_le_sqrt hBB_le)
      have hmul : σ⁻¹ * (2 * ‖B‖) = 2 * (‖B‖ / σ) := by ring
      rw [hmul]
      linarith [(div_le_one hσ_pos).mpr hnorm_le]
    have hY_sg : HasTwoSidedSubGammaMGF Y 2 2 μ := hsg_scaled.mono hv_le hc_le
    obtain ⟨hint_m, hint_mle⟩ := integral_abs_subGamma_pow_le hY_sg m
    have hY_meas : AEStronglyMeasurable Y μ := HasSubGammaMGF.aestronglyMeasurable hY_sg.right
    have heLp_le_m : eLpNorm Y (ENNReal.ofReal q) μ ≤ eLpNorm Y (m : ℝ≥0∞) μ :=
      eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast hqm)
    have hm_ne0 : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm_pos
    have hm_ne_top : (m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top m
    have heLp_m_eq : (eLpNorm Y (m : ℝ≥0∞) μ).toReal = (∫ z, |Y z| ^ m ∂μ) ^ (1 / (m : ℝ)) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hm_ne0 hm_ne_top hY_meas, ENNReal.toReal_natCast,
        ← ENNReal.toReal_rpow, integral_eq_lintegral_of_nonneg_ae
          (Eventually.of_forall fun z ↦ pow_nonneg (abs_nonneg (Y z)) m)
          ((continuous_abs.pow m).comp_aestronglyMeasurable hY_meas)]
      congr 1
      have hl : ∫⁻ z, ENNReal.ofReal (|Y z| ^ m) ∂μ = ∫⁻ z, ‖Y z‖ₑ ^ (m : ℝ) ∂μ := by
        refine lintegral_congr fun z ↦ ?_
        rw [ENNReal.rpow_natCast, ← ofReal_norm, Real.norm_eq_abs,
          ENNReal.ofReal_pow (abs_nonneg _)]
      rw [hl]
    have hY_q_le : (eLpNorm Y (ENNReal.ofReal q) μ).toReal ≤ C := by
      have hfin : eLpNorm Y (m : ℝ≥0∞) μ ≠ ⊤ :=
        (memLp_of_integrable_norm_pow (by omega) hY_meas hint_m).eLpNorm_ne_top
      calc (eLpNorm Y (ENNReal.ofReal q) μ).toReal
          ≤ (eLpNorm Y (m : ℝ≥0∞) μ).toReal := ENNReal.toReal_mono hfin heLp_le_m
        _ = (∫ z, |Y z| ^ m ∂μ) ^ (1 / (m : ℝ)) := heLp_m_eq
        _ ≤ K ^ (1 / (m : ℝ)) :=
            Real.rpow_le_rpow (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _) hint_mle
              (by positivity)
    have heLp_eq_smul :
        (eLpNorm (fun z ↦ ⟪z, M.toEuclideanLin z⟫_ℝ - M.trace) (ENNReal.ofReal q) μ).toReal =
          σ * (eLpNorm Y (ENNReal.ofReal q) μ).toReal := by
      have hfun : (fun z : EuclideanSpace ℝ (Fin p) ↦ ⟪z, M.toEuclideanLin z⟫_ℝ - M.trace) =
          σ • Y := funext hdiff_eq
      rw [hfun, eLpNorm_const_smul, Real.eNorm_of_nonneg hσ_pos.le, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hσ_pos.le]
    rw [heLp_eq_smul, mul_comm C σ]
    exact mul_le_mul_of_nonneg_left hY_q_le hσ_pos.le

/-- Dimension-free upper bound `gaussianQuadMoment S k ≤ C_k * tr(S)^k` for positive semidefinite
`S : Matrix (Fin p) (Fin p) ℝ`. -/
theorem exists_bound_gaussianQuadMoment_of_posSemidef (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}, S.PosSemidef →
      gaussianQuadMoment S k ≤ C * S.trace ^ k := by
  by_cases hk : k = 0
  · subst hk; refine ⟨2, by norm_num, fun {p} {S} _ ↦ ?_⟩
    simp [gaussianQuadMoment_def]
  · obtain ⟨C₀, hC₀, hbound⟩ := eLpNorm_inner_sub_trace_stdGaussian_le (q := (k : ℝ))
      (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hk))
    let C : ℝ := (C₀ + 1) ^ k
    refine ⟨C, by positivity, fun {p} {S} hS ↦ ?_⟩
    let μ := stdGaussian (EuclideanSpace ℝ (Fin p))
    have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
    have hk0 : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast hk_pos.ne'
    have hktop : (k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top k
    let f : EuclideanSpace ℝ (Fin p) → ℝ := fun z ↦ ⟪z, S.toEuclideanLin z⟫_ℝ - S.trace
    let g : EuclideanSpace ℝ (Fin p) → ℝ := fun z ↦ ⟪z, S.toEuclideanLin z⟫_ℝ
    have hf_meas : AEStronglyMeasurable f μ :=
      ((continuous_id.inner S.toEuclideanLin.continuous_of_finiteDimensional).sub
        continuous_const).aestronglyMeasurable
    have hg_meas : AEStronglyMeasurable g μ :=
      (continuous_id.inner S.toEuclideanLin.continuous_of_finiteDimensional).aestronglyMeasurable
    have hg_add : g = f + fun _ ↦ S.trace := funext fun z ↦ by dsimp [f, g]; ring
    have hnorm_diff : (eLpNorm f (k : ℝ≥0∞) μ).toReal ≤ C₀ * S.trace := by
      have hb := hbound S
      have hST : Sᵀ = S := hS.isHermitian.isSymm.eq
      have hss : √((S * Sᵀ).trace) ≤ S.trace := by
        rw [hST]; exact Real.sqrt_le_iff.mpr ⟨hS.trace_nonneg, hS.trace_mul_self_le_trace_sq⟩
      have hcast : ENNReal.ofReal (k : ℝ) = (k : ℝ≥0∞) := by simp
      rw [hcast] at hb
      exact hb.trans (mul_le_mul_of_nonneg_left hss hC₀.le)
    have hnorm_const : (eLpNorm (fun _ : EuclideanSpace ℝ (Fin p) ↦ S.trace) (k : ℝ≥0∞) μ).toReal =
        S.trace := by
      rw [eLpNorm_const S.trace hk0 (IsProbabilityMeasure.ne_zero μ), measure_univ,
        ENNReal.one_rpow, mul_one, Real.eNorm_of_nonneg hS.trace_nonneg,
        ENNReal.toReal_ofReal hS.trace_nonneg]
    have hg_memLp : MemLp g (k : ℝ≥0∞) μ := by
      refine memLp_of_integrable_norm_pow hk_pos hg_meas ?_
      refine (integrable_inner_toEuclideanLin_pow_stdGaussian S k).congr
        (Eventually.of_forall fun z ↦ ?_)
      dsimp only [g]
      rw [abs_of_nonneg (inner_toEuclideanLin_nonneg_of_posSemidef hS z)]
    have hnorm_g_le : (eLpNorm g (k : ℝ≥0∞) μ).toReal ≤ (C₀ + 1) * S.trace := by
      have htri : eLpNorm g (k : ℝ≥0∞) μ ≤
          eLpNorm f (k : ℝ≥0∞) μ + eLpNorm (fun _ ↦ S.trace) (k : ℝ≥0∞) μ := by
        rw [hg_add]
        exact eLpNorm_add_le (by exact_mod_cast hk_pos)
      have htri_real : (eLpNorm g (k : ℝ≥0∞) μ).toReal ≤
          (eLpNorm f (k : ℝ≥0∞) μ).toReal + (eLpNorm (fun _ ↦ S.trace) (k : ℝ≥0∞) μ).toReal := by
        have hf_mem : MemLp f (k : ℝ≥0∞) μ := hg_memLp.sub (memLp_const S.trace)
        rw [← ENNReal.toReal_add hf_mem.eLpNorm_ne_top (memLp_const S.trace).eLpNorm_ne_top]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
          ⟨hf_mem.eLpNorm_ne_top, (memLp_const S.trace).eLpNorm_ne_top⟩) htri
      linarith
    have hg_eq : (eLpNorm g (k : ℝ≥0∞) μ).toReal ^ k = gaussianQuadMoment S k := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hk0 hktop hg_meas, ENNReal.toReal_natCast,
        ← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg,
        one_div_mul_cancel (Nat.cast_ne_zero.mpr hk_pos.ne'), Real.rpow_one,
        gaussianQuadMoment_def, integral_eq_lintegral_of_nonneg_ae
          (Eventually.of_forall fun z ↦
            pow_nonneg (inner_toEuclideanLin_nonneg_of_posSemidef hS z) k) (hg_meas.pow k)]
      congr 1
      have hl : (fun z : EuclideanSpace ℝ (Fin p) ↦ ‖g z‖ₑ ^ (k : ℝ)) =
          fun z ↦ ENNReal.ofReal (g z ^ k) := by
        ext z
        have hnn := inner_toEuclideanLin_nonneg_of_posSemidef hS z
        rw [ENNReal.rpow_natCast, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hnn,
          ENNReal.ofReal_pow hnn]
      rw [hl]
    rw [← hg_eq]
    calc (eLpNorm g (k : ℝ≥0∞) μ).toReal ^ k
        ≤ ((C₀ + 1) * S.trace) ^ k :=
          pow_le_pow_left₀ ENNReal.toReal_nonneg hnorm_g_le k
      _ = C * S.trace ^ k := by dsimp [C]; rw [mul_pow]

/-- Jensen lower bound `S.trace ^ k ≤ gaussianQuadMoment S k` for positive semidefinite `S`. -/
theorem trace_pow_le_gaussianQuadMoment {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) (k : ℕ) : S.trace ^ k ≤ gaussianQuadMoment S k := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin p))
  have hmean : ∫ z : EuclideanSpace ℝ (Fin p), ⟪z, S.toEuclideanLin z⟫_ℝ ∂μ = S.trace :=
    ProbabilityTheory.integral_quadraticForm_stdGaussian S
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ k) := convexOn_pow k
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ k) (Set.Ici (0 : ℝ)) := (continuous_pow k).continuousOn
  have hmem : ∀ᵐ z ∂μ, ⟪z, S.toEuclideanLin z⟫_ℝ ∈ Set.Ici (0 : ℝ) :=
    Eventually.of_forall fun z ↦ inner_toEuclideanLin_nonneg_of_posSemidef hS z
  have hint1 : Integrable (fun z : EuclideanSpace ℝ (Fin p) ↦ ⟪z, S.toEuclideanLin z⟫_ℝ) μ := by
    simpa only [pow_one] using integrable_inner_toEuclideanLin_pow_stdGaussian S 1
  have hintk : Integrable (fun z : EuclideanSpace ℝ (Fin p) ↦ ⟪z, S.toEuclideanLin z⟫_ℝ ^ k) μ :=
    integrable_inner_toEuclideanLin_pow_stdGaussian S k
  have hj := ConvexOn.map_integral_le hconv hcont isClosed_Ici hmem hint1 hintk
  simpa only [hmean, gaussianQuadMoment_def] using hj

end GaussianQuadConcentration

/-! ### 2. Exact Gaussian Quadratic Moments (`lem:momentsofz`, Magnus 1978) -/

section GaussianQuadMoments

/-- `gaussianQuadMoment M 1 = M.trace` for any real matrix `M`. -/
theorem gaussianQuadMoment_one {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) :
    gaussianQuadMoment M 1 = M.trace := by
  rw [gaussianQuadMoment_def]
  simpa only [pow_one] using ProbabilityTheory.integral_quadraticForm_stdGaussian M

/-- `gaussianQuadMoment M 2 = 2 * nu M 2 + nu M 1 ^ 2` for symmetric `M`. -/
theorem gaussianQuadMoment_two {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.IsSymm) :
    gaussianQuadMoment M 2 = 2 * nu M 2 + nu M 1 ^ 2 := by
  rw [gaussianQuadMoment_def, ProbabilityTheory.integral_quadraticForm_sq_stdGaussian M,
    hM.eq, nu_def, nu_def, pow_two M, pow_one]
  ring

private lemma gaussianReal_zero_one_pow_integral (m : ℕ) :
    ∫ x : ℝ, x ^ (2 * m) ∂gaussianReal 0 1 = (Nat.doubleFactorial (2 * m - 1) : ℝ) := by
  simpa only [sub_zero, NNReal.coe_one, one_pow, one_mul] using
    TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 m

private lemma integrable_pow_gaussianReal (m : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ m) (gaussianReal 0 1) := by
  by_cases hm : m = 0
  · simp [hm]
  · have hmem := IsGaussian.memLp_id (gaussianReal (0 : ℝ) 1) m (ENNReal.natCast_ne_top m)
    exact (hmem.integrable_norm_pow hm).mono' (by fun_prop) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_pow, id_eq, Real.norm_eq_abs])

private lemma chi_sq_centered_moments :
    let μ₀ := gaussianReal (0 : ℝ) 1
    let Y : ℝ → ℝ := fun x ↦ x ^ 2 - 1
    (∫ x, Y x ∂μ₀ = 0) ∧ (∫ x, Y x ^ 2 ∂μ₀ = 2) ∧ (∫ x, Y x ^ 3 ∂μ₀ = 8) ∧
      (∫ x, Y x ^ 4 ∂μ₀ = 60) := by
  intro μ₀ Y
  have hi (m : ℕ) : Integrable (fun x : ℝ ↦ x ^ m) μ₀ := integrable_pow_gaussianReal m
  have h2 : ∫ x : ℝ, x ^ 2 ∂μ₀ = 1 := by simpa using gaussianReal_zero_one_pow_integral 1
  have h4 : ∫ x : ℝ, x ^ 4 ∂μ₀ = 3 := by simpa using gaussianReal_zero_one_pow_integral 2
  have h6 : ∫ x : ℝ, x ^ 6 ∂μ₀ = 15 := by
    simpa [show Nat.doubleFactorial 5 = 15 by decide] using gaussianReal_zero_one_pow_integral 3
  have h8 : ∫ x : ℝ, x ^ 8 ∂μ₀ = 105 := by
    simpa [show Nat.doubleFactorial 7 = 105 by decide] using gaussianReal_zero_one_pow_integral 4
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ∫ x, (x ^ 2 - 1) ∂μ₀ = 0
    rw [integral_sub (hi 2) (integrable_const _), h2, integral_const]; simp
  · calc ∫ x, Y x ^ 2 ∂μ₀
        = ∫ x, (x ^ 4 - 2 * x ^ 2 + (1 : ℝ)) ∂μ₀ := by congr 1; ext x; dsimp [Y]; ring
      _ = (∫ x, (x ^ 4 - 2 * x ^ 2) ∂μ₀) + ∫ x, (1 : ℝ) ∂μ₀ :=
          integral_add ((hi 4).sub ((hi 2).const_mul 2)) (integrable_const _)
      _ = ((∫ x, x ^ 4 ∂μ₀) - 2 * ∫ x, x ^ 2 ∂μ₀) + 1 := by
          rw [integral_sub (hi 4) ((hi 2).const_mul 2), integral_const_mul, integral_const]
          simp
      _ = 2 := by rw [h4, h2]; norm_num
  · calc ∫ x, Y x ^ 3 ∂μ₀
        = ∫ x, ((x ^ 6 - 3 * x ^ 4) + (3 * x ^ 2 - 1)) ∂μ₀ := by
          congr 1; ext x; dsimp [Y]; ring
      _ = (∫ x, (x ^ 6 - 3 * x ^ 4) ∂μ₀) + ∫ x, (3 * x ^ 2 - 1) ∂μ₀ :=
          integral_add ((hi 6).sub ((hi 4).const_mul 3))
            (((hi 2).const_mul 3).sub (integrable_const _))
      _ = ((∫ x, x ^ 6 ∂μ₀) - 3 * ∫ x, x ^ 4 ∂μ₀) + (3 * ∫ x, x ^ 2 ∂μ₀ - 1) := by
          rw [integral_sub (hi 6) ((hi 4).const_mul 3),
            integral_sub ((hi 2).const_mul 3) (integrable_const _), integral_const_mul,
            integral_const_mul, integral_const]
          simp
      _ = 8 := by rw [h6, h4, h2]; norm_num
  · have hg1 : Integrable (fun x : ℝ ↦ x ^ 8 - 4 * x ^ 6) μ₀ := (hi 8).sub ((hi 6).const_mul 4)
    have hg2 : Integrable (fun x : ℝ ↦ 6 * x ^ 4 - 4 * x ^ 2) μ₀ :=
      ((hi 4).const_mul 6).sub ((hi 2).const_mul 4)
    have hg12 : Integrable (fun x : ℝ ↦ (x ^ 8 - 4 * x ^ 6) + (6 * x ^ 4 - 4 * x ^ 2)) μ₀ :=
      hg1.add hg2
    calc ∫ x, Y x ^ 4 ∂μ₀
        = ∫ x, ((x ^ 8 - 4 * x ^ 6) + (6 * x ^ 4 - 4 * x ^ 2)) + (1 : ℝ) ∂μ₀ := by
          congr 1; ext x; dsimp [Y]; ring
      _ = (∫ x, (x ^ 8 - 4 * x ^ 6) + (6 * x ^ 4 - 4 * x ^ 2) ∂μ₀) + ∫ x, (1 : ℝ) ∂μ₀ :=
          integral_add hg12 (integrable_const _)
      _ = ((∫ x, x ^ 8 ∂μ₀ - 4 * ∫ x, x ^ 6 ∂μ₀) +
            (6 * ∫ x, x ^ 4 ∂μ₀ - 4 * ∫ x, x ^ 2 ∂μ₀)) + 1 := by
          rw [integral_add hg1 hg2, integral_sub (hi 8) ((hi 6).const_mul 4),
            integral_sub ((hi 4).const_mul 6) ((hi 2).const_mul 4),
            integral_const_mul, integral_const_mul, integral_const_mul, integral_const]
          simp
      _ = 60 := by rw [h8, h6, h4, h2]; norm_num

private lemma gaussianQuadMoment_eq_pi_eigenvalues {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsSymm) (k : ℕ) :
    gaussianQuadMoment M k =
      ∫ c : Fin p → ℝ,
        (∑ j : Fin p, (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues j * c j ^ 2) ^ k
        ∂Measure.pi (fun _ : Fin p ↦ gaussianReal 0 1) := by
  let hMh := Matrix.isHermitian_iff_isSymm.mpr hM
  let b := hMh.eigenvectorBasis
  have hmap := stdGaussian_eq_map_pi_orthonormalBasis b
  have hmeas : Measurable (fun c : Fin p → ℝ ↦ ∑ j : Fin p, c j • b j) := by fun_prop
  have hint : Measurable (fun z : EuclideanSpace ℝ (Fin p) ↦ ⟪z, M.toEuclideanLin z⟫_ℝ ^ k) := by
    fun_prop
  rw [gaussianQuadMoment_def, hmap, integral_map hmeas.aemeasurable hint.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun c ↦ ?_)
  have hq := hMh.inner_toEuclideanLin_sum_smul_eigenvectorBasis c
  simp only [RCLike.ofReal_real_eq_id, id_eq, Real.norm_eq_abs, sq_abs] at hq
  dsimp only [b]; rw [hq]

private lemma iIndepFun_sq_sub_one_pi (p : ℕ) :
    iIndepFun (fun (j : Fin p) (c : Fin p → ℝ) ↦ c j ^ 2 - 1)
      (Measure.pi fun _ : Fin p ↦ gaussianReal 0 1) := by
  have hpi : iIndepFun (fun (j : Fin p) (c : Fin p → ℝ) ↦ c j)
      (Measure.pi fun _ : Fin p ↦ gaussianReal 0 1) :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  simpa only [Function.comp_def] using hpi.comp (fun _ (x : ℝ) ↦ x ^ 2 - 1) (fun _ ↦ by fun_prop)

private lemma integrable_sq_sub_one_pow (m : ℕ) :
    Integrable (fun x : ℝ ↦ (x ^ 2 - 1) ^ m) (gaussianReal 0 1) := by
  have hi2m := integrable_pow_gaussianReal (2 * m)
  have hdom : Integrable (fun x : ℝ ↦ (2 : ℝ) ^ m * (x ^ (2 * m) + 1)) (gaussianReal 0 1) :=
    (hi2m.add (integrable_const 1)).const_mul _
  refine hdom.mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]
  have hbase : |x ^ 2 - 1| ≤ 2 * max (x ^ 2) 1 := by
    have htri : |x ^ 2 - 1| ≤ x ^ 2 + 1 :=
      (abs_sub_le (x ^ 2) 0 1).trans_eq
        (by rw [sub_zero, zero_sub, abs_neg, abs_one, abs_of_nonneg (sq_nonneg x)])
    linarith [le_max_left (x ^ 2) 1, le_max_right (x ^ 2) 1]
  have hmax : max (x ^ 2) 1 ^ m ≤ x ^ (2 * m) + 1 := by
    rcases le_total (x ^ 2) 1 with h | h
    · rw [max_eq_right h, one_pow]; linarith [pow_nonneg (sq_nonneg x) m, pow_mul x 2 m]
    · rw [max_eq_left h, ← pow_mul]; linarith
  calc |x ^ 2 - 1| ^ m ≤ (2 * max (x ^ 2) 1) ^ m := pow_le_pow_left₀ (abs_nonneg _) hbase m
    _ = (2 : ℝ) ^ m * max (x ^ 2) 1 ^ m := mul_pow _ _ _
    _ ≤ (2 : ℝ) ^ m * (x ^ (2 * m) + 1) := mul_le_mul_of_nonneg_left hmax (by positivity)

private lemma integrable_sq_sub_one_pow_pi (p : ℕ) (j : Fin p) (m : ℕ) :
    Integrable (fun c : Fin p → ℝ ↦ (c j ^ 2 - 1) ^ m)
      (Measure.pi fun _ : Fin p ↦ gaussianReal 0 1) := by
  have hmp := measurePreserving_eval (fun _ : Fin p ↦ gaussianReal (0 : ℝ) 1) j
  exact (hmp.integrable_comp (g := fun x : ℝ ↦ (x ^ 2 - 1) ^ m)
    (by fun_prop)).mpr (integrable_sq_sub_one_pow m)

private lemma integrable_prod_sq_sub_one_pi {p d : ℕ} (hd : 1 ≤ d) (f : Fin d → Fin p) :
    Integrable (fun c : Fin p → ℝ ↦ ∏ a : Fin d, (c (f a) ^ 2 - 1))
      (Measure.pi fun _ : Fin p ↦ gaussianReal 0 1) := by
  let ν := Measure.pi (fun _ : Fin p ↦ gaussianReal 0 1)
  have hdom : Integrable (fun c : Fin p → ℝ ↦ ∑ a : Fin d, |(c (f a) ^ 2 - 1) ^ d|) ν :=
    MeasureTheory.integrable_finsetSum Finset.univ fun a _ ↦
      (integrable_sq_sub_one_pow_pi p (f a) d).abs
  have hmeas : AEStronglyMeasurable (fun c : Fin p → ℝ ↦ ∏ a : Fin d, (c (f a) ^ 2 - 1)) ν :=
    (Finset.measurable_prod Finset.univ fun a _ ↦
      ((measurable_pi_apply (f a)).pow_const 2).sub measurable_const).aestronglyMeasurable
  refine hdom.mono' hmeas (Eventually.of_forall fun c ↦ ?_)
  have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0, Nat.pos_of_ne_zero (by omega)⟩, Finset.mem_univ _⟩
  obtain ⟨a₀, _, ha₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin d))
    (fun a ↦ |c (f a) ^ 2 - 1|) hne
  rw [Real.norm_eq_abs, Finset.abs_prod]
  calc ∏ a : Fin d, |c (f a) ^ 2 - 1|
      ≤ ∏ _a : Fin d, |c (f a₀) ^ 2 - 1| :=
        Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) ha₀
    _ = |c (f a₀) ^ 2 - 1| ^ d := by simp
    _ = |(c (f a₀) ^ 2 - 1) ^ d| := (abs_pow _ d).symm
    _ ≤ ∑ a : Fin d, |(c (f a) ^ 2 - 1) ^ d| :=
        Finset.single_le_sum (f := fun a ↦ |(c (f a) ^ 2 - 1) ^ d|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a₀)

private lemma integral_sq_sub_one_pi_pow {p : ℕ} (j : Fin p) (m : ℕ) :
    ∫ c : Fin p → ℝ, (c j ^ 2 - 1) ^ m ∂(Measure.pi fun _ : Fin p ↦ gaussianReal 0 1) =
      ∫ x : ℝ, (x ^ 2 - 1) ^ m ∂gaussianReal 0 1 := by
  have hmp := measurePreserving_eval (fun _ : Fin p ↦ gaussianReal (0 : ℝ) 1) j
  symm
  calc ∫ x : ℝ, (x ^ 2 - 1) ^ m ∂gaussianReal 0 1
      = ∫ x : ℝ, (x ^ 2 - 1) ^ m
          ∂(Measure.pi fun _ : Fin p ↦ gaussianReal 0 1).map (Function.eval j) := by
        rw [hmp.map_eq]
    _ = ∫ c : Fin p → ℝ, (c j ^ 2 - 1) ^ m
          ∂(Measure.pi fun _ : Fin p ↦ gaussianReal 0 1) := by
        rw [integral_map hmp.measurable.aemeasurable (by fun_prop)]

private lemma integrable_finset_prod_sq_sub_one_pi {p : ℕ} (s : Finset (Fin p))
    (k : Fin p → ℕ) :
    Integrable (fun c : Fin p → ℝ ↦ ∏ b ∈ s, (c b ^ 2 - 1) ^ k b)
      (Measure.pi fun _ : Fin p ↦ gaussianReal 0 1) := by
  let ν := Measure.pi (fun _ : Fin p ↦ gaussianReal 0 1)
  let Y : Fin p → (Fin p → ℝ) → ℝ := fun j c ↦ c j ^ 2 - 1
  have hind : iIndepFun Y ν := iIndepFun_sq_sub_one_pi p
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s' hbs ih =>
    have hdisj' : Disjoint ({b} : Finset (Fin p)) s' := Finset.disjoint_singleton_left.mpr hbs
    have hind_b : IndepFun (fun c ↦ Y b c ^ k b) (fun c ↦ ∏ u ∈ s', Y u c ^ k u) ν := by
      have hind_s' := hind.indepFun_finset₀ ({b} : Finset (Fin p)) s' hdisj'
        (fun j ↦ (measurable_pi_apply j |>.pow_const 2 |>.sub measurable_const).aemeasurable)
      let f₁ : (({b} : Finset (Fin p)) → ℝ) → ℝ :=
        fun f ↦ f ⟨b, Finset.mem_singleton_self b⟩ ^ k b
      let f₂ : (s' → ℝ) → ℝ := fun f ↦ ∏ u : s', f u ^ k u.1
      have hc := hind_s'.comp (φ := f₁) (ψ := f₂)
        (by dsimp only [f₁]; fun_prop : Measurable f₁)
        (by dsimp only [f₂]; fun_prop : Measurable f₂)
      exact hc.congr (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun c ↦ by
        dsimp only [Function.comp_def, f₂, Y]
        exact Finset.prod_coe_sort s' (fun u ↦ (c u ^ 2 - 1) ^ k u))
    have h_b : Integrable (fun c ↦ Y b c ^ k b) ν := integrable_sq_sub_one_pow_pi p b (k b)
    have hprod_eq : (fun c ↦ ∏ u ∈ insert b s', (c u ^ 2 - 1) ^ k u) =
        fun c ↦ (Y b c ^ k b) * (∏ u ∈ s', Y u c ^ k u) :=
      funext fun c ↦ Finset.prod_insert hbs
    rw [hprod_eq]
    exact hind_b.integrable_mul h_b ih

private lemma integral_sq_sub_one_isolated_mul {p : ℕ} {a : Fin p} {s : Finset (Fin p)}
    (ha : a ∉ s) {k : Fin p → ℕ} :
    ∫ c : Fin p → ℝ, (c a ^ 2 - 1) * (∏ b ∈ s, (c b ^ 2 - 1) ^ k b)
      ∂(Measure.pi fun _ : Fin p ↦ gaussianReal 0 1) = 0 := by
  let ν := Measure.pi (fun _ : Fin p ↦ gaussianReal 0 1)
  let Y : Fin p → (Fin p → ℝ) → ℝ := fun j c ↦ c j ^ 2 - 1
  have hind : iIndepFun Y ν := iIndepFun_sq_sub_one_pi p
  have hdisj : Disjoint ({a} : Finset (Fin p)) s := Finset.disjoint_singleton_left.mpr ha
  have hind_sub := hind.indepFun_finset₀ ({a} : Finset (Fin p)) s hdisj
    (fun j ↦ (measurable_pi_apply j |>.pow_const 2 |>.sub measurable_const).aemeasurable)
  have hind_fun : IndepFun (Y a) (fun c ↦ ∏ b ∈ s, (Y b c) ^ k b) ν := by
    let g₁ : (({a} : Finset (Fin p)) → ℝ) → ℝ := fun f ↦ f ⟨a, Finset.mem_singleton_self a⟩
    let g₂ : (s → ℝ) → ℝ := fun f ↦ ∏ b : s, (f b) ^ k b.1
    have hc := hind_sub.comp (φ := g₁) (ψ := g₂)
      (by dsimp only [g₁]; fun_prop : Measurable g₁)
      (by dsimp only [g₂]; fun_prop : Measurable g₂)
    refine hc.congr (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun c ↦ ?_)
    dsimp only [Function.comp_def, g₂, Y]
    exact Finset.prod_coe_sort s (fun b ↦ (c b ^ 2 - 1) ^ k b)
  have h1 : Integrable (Y a) ν := (integrable_sq_sub_one_pow_pi p a 1).congr
    (Eventually.of_forall fun c ↦ by simp [Y])
  have h2 : Integrable (fun c ↦ ∏ b ∈ s, (Y b c) ^ k b) ν :=
    integrable_finset_prod_sq_sub_one_pi s k
  rw [hind_fun.integral_fun_mul_eq_mul_integral h1.aestronglyMeasurable h2.aestronglyMeasurable]
  have hzero : ∫ c : Fin p → ℝ, Y a c ∂ν = 0 := by
    have heq : (fun c : Fin p → ℝ ↦ Y a c) = fun c ↦ (c a ^ 2 - 1) ^ 1 :=
      funext fun _ ↦ by simp [Y]
    rw [heq, integral_sq_sub_one_pi_pow a 1]
    simpa only [pow_one] using chi_sq_centered_moments.1
  rw [hzero, zero_mul]

private lemma integral_sq_sub_one_mul_two {p : ℕ} (a b : Fin p) :
    ∫ c : Fin p → ℝ, (c a ^ 2 - 1) * (c b ^ 2 - 1)
      ∂(Measure.pi fun _ : Fin p ↦ gaussianReal 0 1) = if a = b then 2 else 0 := by
  split_ifs with hab
  · subst hab; simp_rw [← sq]; rw [integral_sq_sub_one_pi_pow a 2]
    exact chi_sq_centered_moments.2.1
  · have heq : (fun c : Fin p → ℝ ↦ (c a ^ 2 - 1) * (c b ^ 2 - 1)) =
        fun c ↦ (c a ^ 2 - 1) * ∏ u ∈ ({b} : Finset (Fin p)), (c u ^ 2 - 1) ^ (1 : ℕ) :=
      funext fun c ↦ by simp
    rw [heq]
    exact integral_sq_sub_one_isolated_mul (Finset.notMem_singleton.mpr hab)

private lemma integral_sq_sub_one_mul_three {p : ℕ} (a b d : Fin p) :
    ∫ c : Fin p → ℝ, (c a ^ 2 - 1) * (c b ^ 2 - 1) * (c d ^ 2 - 1)
      ∂(Measure.pi fun _ : Fin p ↦ gaussianReal 0 1) =
      if a = b ∧ b = d then 8 else 0 := by
  by_cases h1 : a = b ∧ b = d
  · rcases h1 with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    have heq : (fun c : Fin p → ℝ ↦ (c a ^ 2 - 1) * (c a ^ 2 - 1) * (c a ^ 2 - 1)) =
        fun c ↦ (c a ^ 2 - 1) ^ 3 := funext fun _ ↦ by ring
    rw [heq, integral_sq_sub_one_pi_pow a 3]; exact chi_sq_centered_moments.2.2.1
  · simp only [h1, ↓reduceIte]
    by_cases hab : a = b
    · subst hab
      have hbd : d ≠ a := fun h ↦ h1 ⟨rfl, h.symm⟩
      have heq : (fun c : Fin p → ℝ ↦ (c a ^ 2 - 1) * (c a ^ 2 - 1) * (c d ^ 2 - 1)) =
          fun c ↦ (c d ^ 2 - 1) * ∏ u ∈ ({a} : Finset (Fin p)), (c u ^ 2 - 1) ^ (2 : ℕ) :=
        funext fun _ ↦ by simp; ring
      rw [heq]; exact integral_sq_sub_one_isolated_mul (Finset.notMem_singleton.mpr hbd)
    · by_cases had : a = d
      · subst had
        have heq : (fun c : Fin p → ℝ ↦ (c a ^ 2 - 1) * (c b ^ 2 - 1) * (c a ^ 2 - 1)) =
            fun c ↦ (c b ^ 2 - 1) * ∏ u ∈ ({a} : Finset (Fin p)), (c u ^ 2 - 1) ^ (2 : ℕ) :=
          funext fun _ ↦ by simp; ring
        rw [heq]; exact integral_sq_sub_one_isolated_mul (Finset.notMem_singleton.mpr (Ne.symm hab))
      · have heq : (fun c : Fin p → ℝ ↦ (c a ^ 2 - 1) * (c b ^ 2 - 1) * (c d ^ 2 - 1)) =
            fun c ↦ (c a ^ 2 - 1) * ∏ u ∈ ({b, d} : Finset (Fin p)),
              (c u ^ 2 - 1) ^ (if u = b ∧ u = d then 2 else 1) := by
          ext c
          by_cases hbd : b = d
          · subst hbd; simp [mul_assoc, sq]
          · rw [Finset.prod_pair hbd]; simp [hbd, Ne.symm hbd, mul_assoc]
        rw [heq]; exact integral_sq_sub_one_isolated_mul (by simp [hab, had])

private lemma integral_sq_sub_one_sq_mul_sq_ne {p : ℕ} {a b : Fin p} (hab : a ≠ b) :
    ∫ c : Fin p → ℝ, (c a ^ 2 - 1) ^ 2 * (c b ^ 2 - 1) ^ 2
      ∂(Measure.pi fun _ : Fin p ↦ gaussianReal 0 1) = 4 := by
  let ν := Measure.pi (fun _ : Fin p ↦ gaussianReal 0 1)
  have hind : IndepFun (fun c : Fin p → ℝ ↦ (c a ^ 2 - 1) ^ 2)
      (fun c : Fin p → ℝ ↦ (c b ^ 2 - 1) ^ 2) ν :=
    ((iIndepFun_sq_sub_one_pi p).indepFun hab).comp
      (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  rw [hind.integral_fun_mul_eq_mul_integral
    (integrable_sq_sub_one_pow_pi p a 2).aestronglyMeasurable
    (integrable_sq_sub_one_pow_pi p b 2).aestronglyMeasurable,
    integral_sq_sub_one_pi_pow a 2, integral_sq_sub_one_pi_pow b 2,
    chi_sq_centered_moments.2.1]
  norm_num

private lemma integral_sq_sub_one_isolated_triple {p : ℕ} (x y z w : Fin p)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) :
    ∫ c : Fin p → ℝ, (c x ^ 2 - 1) * ((c y ^ 2 - 1) * (c z ^ 2 - 1) * (c w ^ 2 - 1))
      ∂(Measure.pi fun _ : Fin p ↦ gaussianReal 0 1) = 0 := by
  let s : Finset (Fin p) := {y, z, w}
  have hx_not : x ∉ s := by simp [s, hxy, hxz, hxw]
  let idx : Fin 3 → Fin p := ![y, z, w]
  let k : Fin p → ℕ := fun u ↦ (Finset.univ.filter fun i : Fin 3 ↦ idx i = u).card
  have hprod (c : Fin p → ℝ) :
      (c y ^ 2 - 1) * (c z ^ 2 - 1) * (c w ^ 2 - 1) = ∏ u ∈ s, (c u ^ 2 - 1) ^ k u := by
    have himg : Finset.univ.image idx = s := by
      ext u; simp [s, idx, Fin.exists_fin_succ, eq_comm]
    have hfib := Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin 3)))
      (t := s) (g := idx) (f := fun i ↦ c (idx i) ^ 2 - 1)
      (fun i _ ↦ by rw [← himg]; exact Finset.mem_image_of_mem idx (Finset.mem_univ i))
    have hinner : ∀ u ∈ s,
        (∏ j ∈ Finset.univ.filter (fun i : Fin 3 ↦ idx i = u), (c (idx j) ^ 2 - 1)) =
          (c u ^ 2 - 1) ^ k u := fun u _ ↦ by
      rw [Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2], Finset.prod_const]
    rw [Finset.prod_congr rfl hinner] at hfib
    simpa [idx, Fin.prod_univ_three, mul_assoc] using hfib.symm
  have heq : (fun c : Fin p → ℝ ↦
      (c x ^ 2 - 1) * ((c y ^ 2 - 1) * (c z ^ 2 - 1) * (c w ^ 2 - 1))) =
      fun c ↦ (c x ^ 2 - 1) * ∏ u ∈ s, (c u ^ 2 - 1) ^ k u :=
    funext fun c ↦ by rw [hprod c]
  rw [heq]
  exact integral_sq_sub_one_isolated_mul hx_not

private lemma integral_sq_sub_one_mul_four {p : ℕ} (a b d e : Fin p) :
    ∫ c : Fin p → ℝ, (c a ^ 2 - 1) * (c b ^ 2 - 1) * (c d ^ 2 - 1) * (c e ^ 2 - 1)
      ∂(Measure.pi fun _ : Fin p ↦ gaussianReal 0 1) =
      (if a = b ∧ a = d ∧ a = e then (48 : ℝ) else 0) +
      (if a = b ∧ d = e then (4 : ℝ) else 0) +
      (if a = d ∧ b = e then (4 : ℝ) else 0) +
      (if a = e ∧ b = d then (4 : ℝ) else 0) := by
  by_cases h4 : a = b ∧ a = d ∧ a = e
  · rcases h4 with ⟨rfl, rfl, rfl⟩
    have heq : (fun c : Fin p → ℝ ↦
        (c a ^ 2 - 1) * (c a ^ 2 - 1) * (c a ^ 2 - 1) * (c a ^ 2 - 1)) =
        fun c ↦ (c a ^ 2 - 1) ^ 4 := funext fun _ ↦ by ring
    rw [heq, integral_sq_sub_one_pi_pow a 4, chi_sq_centered_moments.2.2.2]
    simp; norm_num
  · by_cases habde : a = b ∧ d = e
    · rcases habde with ⟨rfl, rfl⟩
      have had : a ≠ d := fun h ↦ h4 ⟨rfl, h, h⟩
      have heq : (fun c : Fin p → ℝ ↦
          (c a ^ 2 - 1) * (c a ^ 2 - 1) * (c d ^ 2 - 1) * (c d ^ 2 - 1)) =
          fun c ↦ (c a ^ 2 - 1) ^ 2 * (c d ^ 2 - 1) ^ 2 := funext fun _ ↦ by ring
      rw [heq, integral_sq_sub_one_sq_mul_sq_ne had]; simp [had]
    · by_cases hadbe : a = d ∧ b = e
      · rcases hadbe with ⟨rfl, rfl⟩
        have hab : a ≠ b := fun h ↦ h4 ⟨h, rfl, h⟩
        have heq : (fun c : Fin p → ℝ ↦
            (c a ^ 2 - 1) * (c b ^ 2 - 1) * (c a ^ 2 - 1) * (c b ^ 2 - 1)) =
            fun c ↦ (c a ^ 2 - 1) ^ 2 * (c b ^ 2 - 1) ^ 2 := funext fun _ ↦ by ring
        rw [heq, integral_sq_sub_one_sq_mul_sq_ne hab]; simp [hab, hab.symm]
      · by_cases haebd : a = e ∧ b = d
        · rcases haebd with ⟨rfl, rfl⟩
          have hab : a ≠ b := fun h ↦ h4 ⟨h, h, rfl⟩
          have heq : (fun c : Fin p → ℝ ↦
              (c a ^ 2 - 1) * (c b ^ 2 - 1) * (c b ^ 2 - 1) * (c a ^ 2 - 1)) =
              fun c ↦ (c a ^ 2 - 1) ^ 2 * (c b ^ 2 - 1) ^ 2 := funext fun _ ↦ by ring
          rw [heq, integral_sq_sub_one_sq_mul_sq_ne hab]; simp [hab, hab.symm]
        · have hrhs :
              (if a = b ∧ a = d ∧ a = e then (48 : ℝ) else 0) +
              (if a = b ∧ d = e then (4 : ℝ) else 0) +
              (if a = d ∧ b = e then (4 : ℝ) else 0) +
              (if a = e ∧ b = d then (4 : ℝ) else 0) = 0 := by
            simp [h4, habde, hadbe, haebd]
          rw [hrhs]
          by_cases hab : a = b
          · by_cases had : a = d
            · have hae : a ≠ e := fun h ↦ h4 ⟨hab, had, h⟩
              have heq : (fun c : Fin p → ℝ ↦
                  (c a ^ 2 - 1) * (c b ^ 2 - 1) * (c d ^ 2 - 1) * (c e ^ 2 - 1)) =
                  fun c ↦ (c e ^ 2 - 1) * ((c a ^ 2 - 1) * (c b ^ 2 - 1) * (c d ^ 2 - 1)) :=
                funext fun _ ↦ by ring
              rw [heq]
              exact integral_sq_sub_one_isolated_triple e a b d hae.symm (hab ▸ hae.symm)
                (had ▸ hae.symm)
            · by_cases hae : a = e
              · have hbd : b ≠ d := hab ▸ had
                have heq : (fun c : Fin p → ℝ ↦
                    (c a ^ 2 - 1) * (c b ^ 2 - 1) * (c d ^ 2 - 1) * (c e ^ 2 - 1)) =
                    fun c ↦ (c d ^ 2 - 1) * ((c a ^ 2 - 1) * (c b ^ 2 - 1) * (c e ^ 2 - 1)) :=
                  funext fun _ ↦ by ring
                rw [heq]
                exact integral_sq_sub_one_isolated_triple d a b e (Ne.symm had) (Ne.symm hbd)
                  (hae ▸ Ne.symm had)
              · have hde : d ≠ e := fun h ↦ habde ⟨hab, h⟩
                have heq : (fun c : Fin p → ℝ ↦
                    (c a ^ 2 - 1) * (c b ^ 2 - 1) * (c d ^ 2 - 1) * (c e ^ 2 - 1)) =
                    fun c ↦ (c e ^ 2 - 1) * ((c a ^ 2 - 1) * (c b ^ 2 - 1) * (c d ^ 2 - 1)) :=
                  funext fun _ ↦ by ring
                rw [heq]
                exact integral_sq_sub_one_isolated_triple e a b d (Ne.symm hae)
                  (hab ▸ Ne.symm hae) (Ne.symm hde)
          · by_cases had : a = d
            · have hbe : b ≠ e := fun h ↦ hadbe ⟨had, h⟩
              have heq : (fun c : Fin p → ℝ ↦
                  (c a ^ 2 - 1) * (c b ^ 2 - 1) * (c d ^ 2 - 1) * (c e ^ 2 - 1)) =
                  fun c ↦ (c b ^ 2 - 1) * ((c a ^ 2 - 1) * (c d ^ 2 - 1) * (c e ^ 2 - 1)) :=
                funext fun _ ↦ by ring
              rw [heq]
              exact integral_sq_sub_one_isolated_triple b a d e (Ne.symm hab)
                (had ▸ Ne.symm hab) hbe
            · by_cases hae : a = e
              · have hbd : b ≠ d := fun h ↦ haebd ⟨hae, h⟩
                have heq : (fun c : Fin p → ℝ ↦
                    (c a ^ 2 - 1) * (c b ^ 2 - 1) * (c d ^ 2 - 1) * (c e ^ 2 - 1)) =
                    fun c ↦ (c d ^ 2 - 1) * ((c a ^ 2 - 1) * (c b ^ 2 - 1) * (c e ^ 2 - 1)) :=
                  funext fun _ ↦ by ring
                rw [heq]
                exact integral_sq_sub_one_isolated_triple d a b e (Ne.symm had) (Ne.symm hbd)
                  (hae ▸ Ne.symm had)
              · have heq : (fun c : Fin p → ℝ ↦
                    (c a ^ 2 - 1) * (c b ^ 2 - 1) * (c d ^ 2 - 1) * (c e ^ 2 - 1)) =
                    fun c ↦ (c a ^ 2 - 1) * ((c b ^ 2 - 1) * (c d ^ 2 - 1) * (c e ^ 2 - 1)) :=
                  funext fun _ ↦ by ring
                rw [heq]
                exact integral_sq_sub_one_isolated_triple a b d e hab had hae

private lemma spectral_centered_sum_moments {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsSymm) :
    let ν := Measure.pi (fun _ : Fin p ↦ gaussianReal 0 1)
    let lam := (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues
    let S : (Fin p → ℝ) → ℝ := fun c ↦ ∑ j : Fin p, lam j * (c j ^ 2 - 1)
    (∀ k : ℕ, 1 ≤ k → k ≤ 4 → Integrable (fun c ↦ S c ^ k) ν) ∧
    (∫ c, S c ∂ν = 0) ∧
    (∫ c, S c ^ 2 ∂ν = 2 * nu M 2) ∧
    (∫ c, S c ^ 3 ∂ν = 8 * nu M 3) ∧
    (∫ c, S c ^ 4 ∂ν = 48 * nu M 4 + 12 * nu M 2 ^ 2) := by
  intro ν lam S
  have hMh := Matrix.isHermitian_iff_isSymm.mpr hM
  have htr (k : ℕ) : ∑ j : Fin p, lam j ^ k = nu M k := by
    rw [nu_def]
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using (hMh.trace_pow_eq_sum_eigenvalues_pow k).symm
  have hint_prod : ∀ {d : ℕ} (hd : 1 ≤ d) (f : Fin d → Fin p),
      Integrable (fun c ↦ (∏ a : Fin d, lam (f a)) * ∏ a : Fin d, (c (f a) ^ 2 - 1)) ν :=
    fun hd f ↦ (integrable_prod_sq_sub_one_pi hd f).const_mul _
  have heq2 : (fun c ↦ S c ^ 2) = fun c ↦ ∑ j : Fin p, ∑ l : Fin p,
      (lam j * lam l) * ((c j ^ 2 - 1) * (c l ^ 2 - 1)) := funext fun c ↦ by
    dsimp [S]; rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  have heq3 : (fun c ↦ S c ^ 3) = fun c ↦ ∑ j : Fin p, ∑ l : Fin p, ∑ m : Fin p,
      (lam j * lam l * lam m) * ((c j ^ 2 - 1) * (c l ^ 2 - 1) * (c m ^ 2 - 1)) :=
    funext fun c ↦ by
      dsimp [S]; rw [pow_three]; simp_rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦
        Finset.sum_congr rfl fun m _ ↦ by ring
  have heq4 : (fun c ↦ S c ^ 4) = fun c ↦
      ∑ a : Fin p, ∑ b : Fin p, ∑ d : Fin p, ∑ e : Fin p,
      (lam a * lam b * lam d * lam e) *
        ((c a ^ 2 - 1) * (c b ^ 2 - 1) * (c d ^ 2 - 1) * (c e ^ 2 - 1)) :=
    funext fun c ↦ by
      dsimp [S]
      rw [show (4 : ℕ) = 1 + 3 by rfl, pow_add, pow_one, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [pow_three, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ ↦ by ring
  have hi_t1 (j : Fin p) : Integrable (fun c ↦ lam j * (c j ^ 2 - 1)) ν :=
    ((integrable_sq_sub_one_pow_pi p j 1).congr (Eventually.of_forall fun _ ↦ by simp)).const_mul _
  have hi_t2 (j l : Fin p) :
      Integrable (fun c ↦ (lam j * lam l) * ((c j ^ 2 - 1) * (c l ^ 2 - 1))) ν := by
    simpa [Fin.prod_univ_two, mul_assoc] using hint_prod (by omega : 1 ≤ 2) ![j, l]
  have hi_t3 (j l m : Fin p) :
      Integrable (fun c ↦ (lam j * lam l * lam m) *
        ((c j ^ 2 - 1) * (c l ^ 2 - 1) * (c m ^ 2 - 1))) ν := by
    simpa [Fin.prod_univ_three, mul_assoc] using hint_prod (by omega : 1 ≤ 3) ![j, l, m]
  have hi_t4 (a b d e : Fin p) :
      Integrable (fun c ↦ (lam a * lam b * lam d * lam e) *
        ((c a ^ 2 - 1) * (c b ^ 2 - 1) * (c d ^ 2 - 1) * (c e ^ 2 - 1))) ν := by
    simpa [Fin.prod_univ_four, mul_assoc] using hint_prod (by omega : 1 ≤ 4) ![a, b, d, e]
  have hint1 : Integrable S ν := MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hi_t1 j
  have hint2 : Integrable (fun c ↦ S c ^ 2) ν := by
    rw [heq2]; exact MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun l _ ↦ hi_t2 j l
  have hint3 : Integrable (fun c ↦ S c ^ 3) ν := by
    rw [heq3]; exact MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun l _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun m _ ↦ hi_t3 j l m
  have hint4 : Integrable (fun c ↦ S c ^ 4) ν := by
    rw [heq4]; exact MeasureTheory.integrable_finsetSum Finset.univ fun a _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun b _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun d _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun e _ ↦ hi_t4 a b d e
  refine ⟨fun k hk1 hk4 ↦ by
      interval_cases k
      · simpa only [pow_one] using hint1
      · exact hint2
      · exact hint3
      · exact hint4, ?_, ?_, ?_, ?_⟩
  · dsimp [S]
    rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hi_t1 j]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [integral_const_mul]
    have h0 : ∫ c, (c j ^ 2 - 1) ∂ν = 0 := by
      have : (fun c : Fin p → ℝ ↦ c j ^ 2 - 1) = fun c ↦ (c j ^ 2 - 1) ^ 1 :=
        funext fun _ ↦ by simp
      rw [this, integral_sq_sub_one_pi_pow j 1]
      simpa only [pow_one] using chi_sq_centered_moments.1
    rw [h0, mul_zero]
  · rw [heq2, MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun l _ ↦ hi_t2 j l]
    have hsum : (∑ j : Fin p, ∫ c, ∑ l : Fin p,
          (lam j * lam l) * ((c j ^ 2 - 1) * (c l ^ 2 - 1)) ∂ν) =
        ∑ j : Fin p, ∑ l : Fin p,
          (lam j * lam l) * ∫ c, (c j ^ 2 - 1) * (c l ^ 2 - 1) ∂ν := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [MeasureTheory.integral_finsetSum Finset.univ fun l _ ↦ hi_t2 j l]
      exact Finset.sum_congr rfl fun l _ ↦ integral_const_mul _ _
    rw [hsum]; dsimp only [ν]; simp_rw [integral_sq_sub_one_mul_two, ← htr 2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Finset.sum_ite_eq, Finset.mem_univ, sq]; ring
  · rw [heq3, MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun l _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun m _ ↦ hi_t3 j l m]
    have hsum : (∑ j : Fin p, ∫ c, ∑ l : Fin p, ∑ m : Fin p,
          (lam j * lam l * lam m) * ((c j ^ 2 - 1) * (c l ^ 2 - 1) * (c m ^ 2 - 1)) ∂ν) =
        ∑ j : Fin p, ∑ l : Fin p, ∑ m : Fin p,
          (lam j * lam l * lam m) * ∫ c, (c j ^ 2 - 1) * (c l ^ 2 - 1) * (c m ^ 2 - 1) ∂ν := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [MeasureTheory.integral_finsetSum Finset.univ fun l _ ↦
        MeasureTheory.integrable_finsetSum Finset.univ fun m _ ↦ hi_t3 j l m]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [MeasureTheory.integral_finsetSum Finset.univ fun m _ ↦ hi_t3 j l m]
      exact Finset.sum_congr rfl fun m _ ↦ integral_const_mul _ _
    rw [hsum]; dsimp only [ν]; simp_rw [integral_sq_sub_one_mul_three, ← htr 3, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single j (fun m _ hm ↦ by simp [hm.symm]) (by simp)]; simp; ring
    · intro l _ hl; exact Finset.sum_eq_zero fun m _ ↦ by simp [hl.symm]
    · simp
  · rw [heq4, MeasureTheory.integral_finsetSum Finset.univ fun a _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun b _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun d _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun e _ ↦ hi_t4 a b d e]
    have hsum : (∑ a : Fin p, ∫ c, ∑ b : Fin p, ∑ d : Fin p, ∑ e : Fin p,
          (lam a * lam b * lam d * lam e) *
            ((c a ^ 2 - 1) * (c b ^ 2 - 1) * (c d ^ 2 - 1) * (c e ^ 2 - 1)) ∂ν) =
        ∑ a : Fin p, ∑ b : Fin p, ∑ d : Fin p, ∑ e : Fin p,
          (lam a * lam b * lam d * lam e) *
            ∫ c, (c a ^ 2 - 1) * (c b ^ 2 - 1) * (c d ^ 2 - 1) * (c e ^ 2 - 1) ∂ν := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [MeasureTheory.integral_finsetSum Finset.univ fun b _ ↦
        MeasureTheory.integrable_finsetSum Finset.univ fun d _ ↦
        MeasureTheory.integrable_finsetSum Finset.univ fun e _ ↦ hi_t4 a b d e]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [MeasureTheory.integral_finsetSum Finset.univ fun d _ ↦
        MeasureTheory.integrable_finsetSum Finset.univ fun e _ ↦ hi_t4 a b d e]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [MeasureTheory.integral_finsetSum Finset.univ fun e _ ↦ hi_t4 a b d e]
      exact Finset.sum_congr rfl fun e _ ↦ integral_const_mul _ _
    rw [hsum]; dsimp only [ν]
    simp_rw [integral_sq_sub_one_mul_four, mul_add, Finset.sum_add_distrib]
    have hT4 : (∑ a : Fin p, ∑ b : Fin p, ∑ d : Fin p, ∑ e : Fin p,
        lam a * lam b * lam d * lam e * (if a = b ∧ a = d ∧ a = e then (48 : ℝ) else 0)) =
        48 * nu M 4 := by
      rw [← htr 4, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single a (fun e _ he ↦ by simp [he.symm]) (by simp)]; simp; ring
        · intro d _ hd; exact Finset.sum_eq_zero fun e _ ↦ by simp [hd.symm]
        · simp
      · intro b _ hb; exact Finset.sum_eq_zero fun d _ ↦ Finset.sum_eq_zero fun e _ ↦ by
          simp [hb.symm]
      · simp
    have hP1 : (∑ a : Fin p, ∑ b : Fin p, ∑ d : Fin p, ∑ e : Fin p,
        lam a * lam b * lam d * lam e * (if a = b ∧ d = e then (4 : ℝ) else 0)) =
        4 * nu M 2 ^ 2 := by
      have hL : (∑ a : Fin p, ∑ b : Fin p, ∑ d : Fin p, ∑ e : Fin p,
          lam a * lam b * lam d * lam e * (if a = b ∧ d = e then (4 : ℝ) else 0)) =
          ∑ a : Fin p, ∑ d : Fin p, lam a ^ 2 * lam d ^ 2 * 4 := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_eq_single a]
        · refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [Finset.sum_eq_single d (fun e _ he ↦ by simp [he.symm]) (by simp)]
          simp; ring
        · intro b _ hb; exact Finset.sum_eq_zero fun d _ ↦ Finset.sum_eq_zero fun e _ ↦ by
            simp [hb.symm]
        · simp
      rw [hL, ← htr 2, sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
    have hP2 : (∑ a : Fin p, ∑ b : Fin p, ∑ d : Fin p, ∑ e : Fin p,
        lam a * lam b * lam d * lam e * (if a = d ∧ b = e then (4 : ℝ) else 0)) =
        4 * nu M 2 ^ 2 := by
      have hL : (∑ a : Fin p, ∑ b : Fin p, ∑ d : Fin p, ∑ e : Fin p,
          lam a * lam b * lam d * lam e * (if a = d ∧ b = e then (4 : ℝ) else 0)) =
          ∑ a : Fin p, ∑ b : Fin p, lam a ^ 2 * lam b ^ 2 * 4 := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b (fun e _ he ↦ by simp [he.symm]) (by simp)]; simp; ring
        · intro d _ hd; exact Finset.sum_eq_zero fun e _ ↦ by simp [hd.symm]
        · simp
      rw [hL, ← htr 2, sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    have hP3 : (∑ a : Fin p, ∑ b : Fin p, ∑ d : Fin p, ∑ e : Fin p,
        lam a * lam b * lam d * lam e * (if a = e ∧ b = d then (4 : ℝ) else 0)) =
        4 * nu M 2 ^ 2 := by
      have hL : (∑ a : Fin p, ∑ b : Fin p, ∑ d : Fin p, ∑ e : Fin p,
          lam a * lam b * lam d * lam e * (if a = e ∧ b = d then (4 : ℝ) else 0)) =
          ∑ a : Fin p, ∑ b : Fin p, lam a ^ 2 * lam b ^ 2 * 4 := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single a (fun e _ he ↦ by simp [he.symm]) (by simp)]; simp; ring
        · intro d _ hd; exact Finset.sum_eq_zero fun e _ ↦ by simp [hd.symm]
        · simp
      rw [hL, ← htr 2, sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hT4, hP1, hP2, hP3]; ring

/-- `gaussianQuadMoment M 3 = 8 * nu M 3 + 6 * nu M 2 * nu M 1 + nu M 1 ^ 3` (`lem:momentsofz`,
Magnus 1978, Lemma 2.2) for symmetric `M`. -/
theorem gaussianQuadMoment_three {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.IsSymm) :
    gaussianQuadMoment M 3 = 8 * nu M 3 + 6 * nu M 2 * nu M 1 + nu M 1 ^ 3 := by
  rw [gaussianQuadMoment_eq_pi_eigenvalues hM 3]
  obtain ⟨hint, hS1, hS2, hS3, _⟩ := spectral_centered_sum_moments hM
  let ν := Measure.pi (fun _ : Fin p ↦ gaussianReal 0 1)
  let hMh := Matrix.isHermitian_iff_isSymm.mpr hM
  let S : (Fin p → ℝ) → ℝ := fun c ↦ ∑ j : Fin p, hMh.eigenvalues j * (c j ^ 2 - 1)
  have htr : M.trace = ∑ j : Fin p, hMh.eigenvalues j := hMh.trace_eq_sum_eigenvalues
  have hdecomp (c : Fin p → ℝ) : ∑ j : Fin p, hMh.eigenvalues j * c j ^ 2 = nu M 1 + S c := by
    rw [nu_one, htr]; dsimp [S]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hdecomp]
  have hexp (c : Fin p → ℝ) :
      (nu M 1 + S c) ^ 3 =
        nu M 1 ^ 3 + (3 * nu M 1 ^ 2) * S c + (3 * nu M 1) * S c ^ 2 + S c ^ 3 := by ring
  simp_rw [hexp]
  have i0 : Integrable (fun _ : Fin p → ℝ ↦ nu M 1 ^ 3) ν := integrable_const _
  have i1 : Integrable (fun c : Fin p → ℝ ↦ (3 * nu M 1 ^ 2) * S c) ν :=
    by simpa only [pow_one] using (hint 1 le_rfl (by omega)).const_mul (3 * nu M 1 ^ 2)
  have i2 : Integrable (fun c : Fin p → ℝ ↦ (3 * nu M 1) * S c ^ 2) ν :=
    (hint 2 (by omega) (by omega)).const_mul _
  have i3 : Integrable (fun c : Fin p → ℝ ↦ S c ^ 3) ν := hint 3 (by omega) (by omega)
  have i01 : Integrable (fun c : Fin p → ℝ ↦ nu M 1 ^ 3 + (3 * nu M 1 ^ 2) * S c) ν :=
    i0.add i1
  have i012 : Integrable
      (fun c : Fin p → ℝ ↦ nu M 1 ^ 3 + (3 * nu M 1 ^ 2) * S c + (3 * nu M 1) * S c ^ 2) ν :=
    i01.add i2
  rw [integral_add i012 i3, integral_add i01 i2, integral_add i0 i1,
    integral_const, integral_const_mul, integral_const_mul, hS1, hS2, hS3, probReal_univ, one_smul]
  ring

/-- `gaussianQuadMoment M 4` formula (`lem:momentsofz`, Magnus 1978, Lemma 2.2) for symmetric
`M`. -/
theorem gaussianQuadMoment_four {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.IsSymm) :
    gaussianQuadMoment M 4 = 48 * nu M 4 + 32 * nu M 3 * nu M 1 + 12 * nu M 2 ^ 2 +
      12 * nu M 2 * nu M 1 ^ 2 + nu M 1 ^ 4 := by
  rw [gaussianQuadMoment_eq_pi_eigenvalues hM 4]
  obtain ⟨hint, hS1, hS2, hS3, hS4⟩ := spectral_centered_sum_moments hM
  let ν := Measure.pi (fun _ : Fin p ↦ gaussianReal 0 1)
  let hMh := Matrix.isHermitian_iff_isSymm.mpr hM
  let S : (Fin p → ℝ) → ℝ := fun c ↦ ∑ j : Fin p, hMh.eigenvalues j * (c j ^ 2 - 1)
  have htr : M.trace = ∑ j : Fin p, hMh.eigenvalues j := hMh.trace_eq_sum_eigenvalues
  have hdecomp (c : Fin p → ℝ) : ∑ j : Fin p, hMh.eigenvalues j * c j ^ 2 = nu M 1 + S c := by
    rw [nu_one, htr]; dsimp [S]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hdecomp]
  have hexp (c : Fin p → ℝ) :
      (nu M 1 + S c) ^ 4 =
        nu M 1 ^ 4 + (4 * nu M 1 ^ 3) * S c + (6 * nu M 1 ^ 2) * S c ^ 2 +
          (4 * nu M 1) * S c ^ 3 + S c ^ 4 := by ring
  simp_rw [hexp]
  have i0 : Integrable (fun _ : Fin p → ℝ ↦ nu M 1 ^ 4) ν := integrable_const _
  have i1 : Integrable (fun c : Fin p → ℝ ↦ (4 * nu M 1 ^ 3) * S c) ν :=
    by simpa only [pow_one] using (hint 1 le_rfl (by omega)).const_mul (4 * nu M 1 ^ 3)
  have i2 : Integrable (fun c : Fin p → ℝ ↦ (6 * nu M 1 ^ 2) * S c ^ 2) ν :=
    (hint 2 (by omega) (by omega)).const_mul _
  have i3 : Integrable (fun c : Fin p → ℝ ↦ (4 * nu M 1) * S c ^ 3) ν :=
    (hint 3 (by omega) (by omega)).const_mul _
  have i4 : Integrable (fun c : Fin p → ℝ ↦ S c ^ 4) ν := hint 4 (by omega) (by omega)
  have i01 : Integrable (fun c : Fin p → ℝ ↦ nu M 1 ^ 4 + (4 * nu M 1 ^ 3) * S c) ν :=
    i0.add i1
  have i012 : Integrable
      (fun c : Fin p → ℝ ↦ nu M 1 ^ 4 + (4 * nu M 1 ^ 3) * S c + (6 * nu M 1 ^ 2) * S c ^ 2) ν :=
    i01.add i2
  have i0123 : Integrable
      (fun c : Fin p → ℝ ↦ nu M 1 ^ 4 + (4 * nu M 1 ^ 3) * S c + (6 * nu M 1 ^ 2) * S c ^ 2 +
        (4 * nu M 1) * S c ^ 3) ν :=
    i012.add i3
  rw [integral_add i0123 i4, integral_add i012 i3, integral_add i01 i2, integral_add i0 i1,
    integral_const, integral_const_mul, integral_const_mul, integral_const_mul,
    hS1, hS2, hS3, hS4, probReal_univ, one_smul]
  ring

end GaussianQuadMoments

end Papers.arxiv_2408_05514
