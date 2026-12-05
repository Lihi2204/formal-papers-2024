module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lianghao Cao, Thomas O'Leary-Roseberry,
   Omar Ghattas, "Derivative-informed neural operator acceleration of geometric MCMC for
   infinite-dimensional Bayesian inverse problems", arXiv:2403.08220v2,
   https://arxiv.org/abs/2403.08220. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import PaperLib.Probability.LogSobolev.Gaussian
public import Papers.arxiv_2403_08220.BayesianInversion
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.Probability.Concentration.Poincare.Gaussian.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Gaussian Sobolev Spaces, Logarithmic Sobolev and Poincaré Inequalities, and Jacobian Isometry

Formalization of Section 3 (`sec_03.tex`) of Cao, O'Leary-Roseberry, and Ghattas
(`arXiv:2403.08220v2`):
1. Weighted `L²_μ(M; Y)` and `H¹_μ(M; Y)` Bochner/Sobolev norms, observable-weighted
   Hilbert–Schmidt norms (`obsHSNorm`, `obsHSNormSq`), and population/empirical operator-learning
   losses (`eq:loss_l2`, `eq:empirical_loss_l2`, `eq:loss_h1`, `eq:empirical_loss_h1`).
2. Smooth cylindrical gradients (`cylindricalGrad`), finite-dimensional Gaussian pushforward
   identification (`map_priorMeasure_eq_map_stdGaussian`), and Bogachev Gaussian Sobolev spaces
   (`MemGaussianH1Scalar`, `MemGaussianH1`).
3. Gaussian logarithmic Sobolev inequality (`gaussian_logSobolev`, repairing `thm:log-sobolev`)
   and scalar/vector-valued Gaussian Poincaré inequalities (`gaussian_poincare_scalar`,
   `gaussian_poincare`, `thm:poincare`).
4. Jacobian matrix representation and Frobenius–Hilbert–Schmidt isometry (`jacobianEntry`,
   `jacobianEntry_eq_adjoint_inner`, `jacobian_frobeniusSq_eq_obsHSNormSq`, `eq:jacobian_def`).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal InnerProduct NNReal Real RealInnerProductSpace Topology

namespace Papers.arxiv_2403_08220

private lemma adjoint_eq_of_isSelfAdjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {T : E →L[ℝ] E} (h : IsSelfAdjoint T) :
    ContinuousLinearMap.adjoint T = T :=
  ContinuousLinearMap.star_eq_adjoint T ▸ h

private lemma isSelfAdjoint_cfcSqrt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (T : E →L[ℝ] E) :
    IsSelfAdjoint (CFC.sqrt T) :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg T)).isSelfAdjoint

private lemma adjoint_cfcSqrt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (T : E →L[ℝ] E) :
    ContinuousLinearMap.adjoint (CFC.sqrt T) = CFC.sqrt T :=
  adjoint_eq_of_isSelfAdjoint (isSelfAdjoint_cfcSqrt T)

private lemma cfcSqrt_comp_cfcSqrt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {T : E →L[ℝ] E} (hT : T.IsPositive) :
    CFC.sqrt T ∘L CFC.sqrt T = T := by
  rw [← ContinuousLinearMap.mul_def]
  exact CFC.sqrt_mul_sqrt_self T (ContinuousLinearMap.nonneg_iff_isPositive.mpr hT)

private lemma sqrt_integral_norm_sq_add_le {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {u v : α → E} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Real.sqrt (∫ x, ‖u x + v x‖ ^ 2 ∂μ) ≤
      Real.sqrt (∫ x, ‖u x‖ ^ 2 ∂μ) + Real.sqrt (∫ x, ‖v x‖ ^ 2 ∂μ) := by
  have hmul : Integrable (fun x ↦ ‖u x‖ * ‖v x‖) μ := hu.norm.integrable_mul hv.norm
  have hcs : ∫ x, ‖u x‖ * ‖v x‖ ∂μ ≤
      Real.sqrt (∫ x, ‖u x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖v x‖ ^ 2 ∂μ) := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hu.norm hv.norm
  have hpt (x : α) : ‖u x + v x‖ ^ 2 ≤ ‖u x‖ ^ 2 + 2 * (‖u x‖ * ‖v x‖) + ‖v x‖ ^ 2 := by
    have htr := norm_add_le (u x) (v x)
    nlinarith [norm_nonneg (u x + v x), norm_nonneg (u x), norm_nonneg (v x)]
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  calc ∫ x, ‖u x + v x‖ ^ 2 ∂μ
      ≤ ∫ x, (‖u x‖ ^ 2 + 2 * (‖u x‖ * ‖v x‖) + ‖v x‖ ^ 2) ∂μ :=
        integral_mono (hu.add hv).norm.integrable_sq
          ((hu.norm.integrable_sq.add (hmul.const_mul 2)).add hv.norm.integrable_sq) hpt
    _ = (∫ x, ‖u x‖ ^ 2 ∂μ) + 2 * (∫ x, ‖u x‖ * ‖v x‖ ∂μ) + (∫ x, ‖v x‖ ^ 2 ∂μ) := by
        rw [integral_add (f := fun x ↦ ‖u x‖ ^ 2 + 2 * (‖u x‖ * ‖v x‖))
            (hu.norm.integrable_sq.add (hmul.const_mul 2)) hv.norm.integrable_sq,
          integral_add (f := fun x ↦ ‖u x‖ ^ 2) hu.norm.integrable_sq (hmul.const_mul 2),
          integral_const_mul]
    _ ≤ Real.sqrt (∫ x, ‖u x‖ ^ 2 ∂μ) ^ 2 +
          2 * (Real.sqrt (∫ x, ‖u x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖v x‖ ^ 2 ∂μ)) +
          Real.sqrt (∫ x, ‖v x‖ ^ 2 ∂μ) ^ 2 := by
        rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
          Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
        linarith
    _ = (Real.sqrt (∫ x, ‖u x‖ ^ 2 ∂μ) + Real.sqrt (∫ x, ‖v x‖ ^ 2 ∂μ)) ^ 2 := by ring

private lemma abs_sqrt_integral_norm_sq_sub_le {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f g : α → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |Real.sqrt (∫ m, ‖f m‖ ^ 2 ∂μ) - Real.sqrt (∫ m, ‖g m‖ ^ 2 ∂μ)| ≤
      Real.sqrt (∫ m, ‖f m - g m‖ ^ 2 ∂μ) := by
  have h1 : Real.sqrt (∫ m, ‖f m‖ ^ 2 ∂μ) ≤
      Real.sqrt (∫ m, ‖g m‖ ^ 2 ∂μ) + Real.sqrt (∫ m, ‖f m - g m‖ ^ 2 ∂μ) := by
    simpa only [Pi.sub_apply, add_sub_cancel] using sqrt_integral_norm_sq_add_le hg (hf.sub hg)
  have h2 : Real.sqrt (∫ m, ‖g m‖ ^ 2 ∂μ) ≤
      Real.sqrt (∫ m, ‖f m‖ ^ 2 ∂μ) + Real.sqrt (∫ m, ‖g m - f m‖ ^ 2 ∂μ) := by
    simpa only [Pi.sub_apply, add_sub_cancel] using sqrt_integral_norm_sq_add_le hf (hg.sub hf)
  have hsym : ∫ m, ‖g m - f m‖ ^ 2 ∂μ = ∫ m, ‖f m - g m‖ ^ 2 ∂μ :=
    integral_congr_ae (ae_of_all _ fun m ↦ by dsimp only; rw [norm_sub_rev])
  rw [hsym] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma tendsto_integral_norm_sq_of_approx {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f : ℕ → α → E} {g : α → E} {eps : ℕ → ℝ}
    (heps_nn : ∀ k, 0 ≤ eps k) (heps_lim : Tendsto eps atTop (𝓝 0))
    (hg : MemLp g 2 μ) (hf : ∀ k, MemLp (f k) 2 μ)
    (hdiff : ∀ k, ∫ m, ‖g m - f k m‖ ^ 2 ∂μ ≤ eps k ^ 2) :
    Tendsto (fun k ↦ ∫ m, ‖f k m‖ ^ 2 ∂μ) atTop (𝓝 (∫ m, ‖g m‖ ^ 2 ∂μ)) := by
  have hsqrt : Tendsto (fun k ↦ Real.sqrt (∫ m, ‖f k m‖ ^ 2 ∂μ)) atTop
      (𝓝 (Real.sqrt (∫ m, ‖g m‖ ^ 2 ∂μ))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds heps_lim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun k ↦ ?_)
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact (abs_sqrt_integral_norm_sq_sub_le hg (hf k)).trans
      ((Real.sqrt_le_sqrt (hdiff k)).trans_eq (Real.sqrt_sq (heps_nn k)))
  have hsq := hsqrt.pow 2
  simp_rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hsq
  exact hsq

/-! ### Part 1: `L²_μ(M; Y)` and `H¹_μ(M; Y)` Norms and Operator Learning Losses -/

section L2PriorNorm

variable {d_y : ℕ} {M : Type*} [MeasurableSpace M]
local notation "Y_obs" => EuclideanSpace ℝ (Fin d_y)

/-- Squared `L²_μ(M; Y)` Bochner norm `∫ ‖T(m)‖_{C_n⁻¹}² dμ(m)`. -/
def l2PriorNormSq (μ : Measure M) (C_n_inv : Y_obs →L[ℝ] Y_obs) (T : M → Y_obs) : ℝ :=
  ∫ m, obsWeightedNormSq C_n_inv (T m) ∂μ

/-- Definitional unfolding of `l2PriorNormSq`. -/
theorem l2PriorNormSq_def (μ : Measure M) (C_n_inv : Y_obs →L[ℝ] Y_obs) (T : M → Y_obs) :
    l2PriorNormSq μ C_n_inv T = ∫ m, obsWeightedNormSq C_n_inv (T m) ∂μ := by rfl

/-- The `L²_μ(M; Y)` Bochner norm `(∫ ‖T(m)‖_{C_n⁻¹}² dμ(m))^(1/2)`. -/
def l2PriorNorm (μ : Measure M) (C_n_inv : Y_obs →L[ℝ] Y_obs) (T : M → Y_obs) : ℝ :=
  Real.sqrt (l2PriorNormSq μ C_n_inv T)

/-- Definitional unfolding of `l2PriorNorm`. -/
theorem l2PriorNorm_def (μ : Measure M) (C_n_inv : Y_obs →L[ℝ] Y_obs) (T : M → Y_obs) :
    l2PriorNorm μ C_n_inv T = Real.sqrt (l2PriorNormSq μ C_n_inv T) := by rfl

/-- Nonnegativity of `l2PriorNormSq` for a positive operator `C_n_inv`. -/
theorem l2PriorNormSq_nonneg (μ : Measure M) {C_n_inv : Y_obs →L[ℝ] Y_obs}
    (hCn : C_n_inv.IsPositive) (T : M → Y_obs) : 0 ≤ l2PriorNormSq μ C_n_inv T :=
  integral_nonneg fun m ↦ obsWeightedNormSq_nonneg hCn (T m)

/-- Nonnegativity of `l2PriorNorm`. -/
theorem l2PriorNorm_nonneg (μ : Measure M) (C_n_inv : Y_obs →L[ℝ] Y_obs) (T : M → Y_obs) :
    0 ≤ l2PriorNorm μ C_n_inv T := Real.sqrt_nonneg _

/-- Squaring `l2PriorNorm` recovers `l2PriorNormSq` when `C_n_inv` is positive. -/
theorem sq_l2PriorNorm (μ : Measure M) {C_n_inv : Y_obs →L[ℝ] Y_obs}
    (hCn : C_n_inv.IsPositive) (T : M → Y_obs) :
    l2PriorNorm μ C_n_inv T ^ 2 = l2PriorNormSq μ C_n_inv T :=
  Real.sq_sqrt (l2PriorNormSq_nonneg μ hCn T)

/-- Zero value of `l2PriorNormSq`. -/
@[simp] theorem l2PriorNormSq_zero (μ : Measure M) (C_n_inv : Y_obs →L[ℝ] Y_obs) :
    l2PriorNormSq μ C_n_inv (fun _ ↦ 0) = 0 := by
  simp [l2PriorNormSq_def]

/-- Zero value of `l2PriorNorm`. -/
@[simp] theorem l2PriorNorm_zero (μ : Measure M) (C_n_inv : Y_obs →L[ℝ] Y_obs) :
    l2PriorNorm μ C_n_inv (fun _ ↦ 0) = 0 := by
  simp [l2PriorNorm_def]

/-- Quadratic scaling of `l2PriorNormSq`. -/
theorem l2PriorNormSq_smul (μ : Measure M) (C_n_inv : Y_obs →L[ℝ] Y_obs) (c : ℝ) (T : M → Y_obs) :
    l2PriorNormSq μ C_n_inv (fun m ↦ c • T m) = c ^ 2 * l2PriorNormSq μ C_n_inv T := by
  rw [l2PriorNormSq_def, l2PriorNormSq_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all μ fun m ↦ ?_)
  simp only [obsWeightedNormSq_apply, map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

/-- Absolute homogeneity of `l2PriorNorm`. -/
theorem l2PriorNorm_smul (μ : Measure M) (C_n_inv : Y_obs →L[ℝ] Y_obs) (c : ℝ) (T : M → Y_obs) :
    l2PriorNorm μ C_n_inv (fun m ↦ c • T m) = |c| * l2PriorNorm μ C_n_inv T := by
  rw [l2PriorNorm_def, l2PriorNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
    l2PriorNorm_def]

/-- Negation invariance of `l2PriorNormSq`. -/
theorem l2PriorNormSq_neg (μ : Measure M) (C_n_inv : Y_obs →L[ℝ] Y_obs) (T : M → Y_obs) :
    l2PriorNormSq μ C_n_inv (fun m ↦ -T m) = l2PriorNormSq μ C_n_inv T := by
  simpa using l2PriorNormSq_smul μ C_n_inv (-1) T

/-- Negation invariance of `l2PriorNorm`. -/
theorem l2PriorNorm_neg (μ : Measure M) (C_n_inv : Y_obs →L[ℝ] Y_obs) (T : M → Y_obs) :
    l2PriorNorm μ C_n_inv (fun m ↦ -T m) = l2PriorNorm μ C_n_inv T := by
  rw [l2PriorNorm_def, l2PriorNormSq_neg, l2PriorNorm_def]

/-- Triangle inequality for `l2PriorNorm` when `T₁, T₂ ∈ L²_μ(M; Y)`. -/
theorem l2PriorNorm_add_le {μ : Measure M} {C_n_inv : Y_obs →L[ℝ] Y_obs}
    (hCn : C_n_inv.IsPositive) {T₁ T₂ : M → Y_obs}
    (hT₁ : MemLp T₁ 2 μ) (hT₂ : MemLp T₂ 2 μ) :
    l2PriorNorm μ C_n_inv (fun m ↦ T₁ m + T₂ m) ≤
      l2PriorNorm μ C_n_inv T₁ + l2PriorNorm μ C_n_inv T₂ := by
  have heq (T : M → Y_obs) :
      l2PriorNorm μ C_n_inv T = Real.sqrt (∫ m, ‖CFC.sqrt C_n_inv (T m)‖ ^ 2 ∂μ) := by
    rw [l2PriorNorm_def, l2PriorNormSq_def]
    congr 1; refine integral_congr_ae (ae_of_all μ fun m ↦ ?_)
    dsimp only; rw [← sq_obsWeightedNorm hCn, obsWeightedNorm_eq_norm_sqrt hCn]
  rw [heq, heq, heq]
  simpa only [Function.comp_apply, map_add] using sqrt_integral_norm_sq_add_le
    ((CFC.sqrt C_n_inv).comp_memLp' hT₁) ((CFC.sqrt C_n_inv).comp_memLp' hT₂)

/-- Triangle inequality for differences in `l2PriorNorm`. -/
theorem l2PriorNorm_sub_le {μ : Measure M} {C_n_inv : Y_obs →L[ℝ] Y_obs}
    (hCn : C_n_inv.IsPositive) {T₁ T₂ : M → Y_obs}
    (hT₁ : MemLp T₁ 2 μ) (hT₂ : MemLp T₂ 2 μ) :
    l2PriorNorm μ C_n_inv (fun m ↦ T₁ m - T₂ m) ≤
      l2PriorNorm μ C_n_inv T₁ + l2PriorNorm μ C_n_inv T₂ := by
  have h := l2PriorNorm_add_le hCn hT₁ hT₂.neg
  have hneg : l2PriorNorm μ C_n_inv (-T₂) = l2PriorNorm μ C_n_inv T₂ := l2PriorNorm_neg μ C_n_inv T₂
  simpa only [Pi.neg_apply, ← sub_eq_add_neg, hneg] using h

/-- Population `L²_μ` operator learning objective `(1 / 2) ‖G - G_tilde‖²_{L²_μ}` (`eq:loss_l2`). -/
def l2OperatorLoss (μ : Measure M) (C_n_inv : Y_obs →L[ℝ] Y_obs)
    (G G_tilde : M → Y_obs) : ℝ :=
  (1 / 2 : ℝ) * l2PriorNormSq μ C_n_inv (fun m ↦ G m - G_tilde m)

/-- Definitional unfolding of `l2OperatorLoss`. -/
theorem l2OperatorLoss_def (μ : Measure M) (C_n_inv : Y_obs →L[ℝ] Y_obs)
    (G G_tilde : M → Y_obs) :
    l2OperatorLoss μ C_n_inv G G_tilde =
      (1 / 2 : ℝ) * l2PriorNormSq μ C_n_inv (fun m ↦ G m - G_tilde m) := by rfl

end L2PriorNorm

section EmpiricalL2Loss

variable {d_y : ℕ} {M : Type*}
local notation "Y_obs" => EuclideanSpace ℝ (Fin d_y)

/-- Empirical `L²_μ` operator learning loss over `n_t` samples (`eq:empirical_loss_l2`). -/
def empiricalL2Loss {n_t : ℕ} (C_n_inv : Y_obs →L[ℝ] Y_obs)
    (G G_tilde : M → Y_obs) (samples : Fin n_t → M) : ℝ :=
  (2 * (n_t : ℝ))⁻¹ * ∑ j : Fin n_t, obsWeightedNormSq C_n_inv (G (samples j) - G_tilde (samples j))

/-- Definitional unfolding of `empiricalL2Loss`. -/
theorem empiricalL2Loss_def {n_t : ℕ} (C_n_inv : Y_obs →L[ℝ] Y_obs)
    (G G_tilde : M → Y_obs) (samples : Fin n_t → M) :
    empiricalL2Loss C_n_inv G G_tilde samples =
      (2 * (n_t : ℝ))⁻¹ *
        ∑ j : Fin n_t, obsWeightedNormSq C_n_inv (G (samples j) - G_tilde (samples j)) := by rfl

end EmpiricalL2Loss

section ObsHSNorm

variable {d_y : ℕ} {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
local notation "Y_obs" => EuclideanSpace ℝ (Fin d_y)

/-- Observable-weighted Hilbert–Schmidt norm `‖√(C_n⁻¹) ∘L L‖_HS` for
`L : CMParamSpace C_pr →L[ℝ] Y_obs`. -/
def obsHSNorm (C_pr : M →L[ℝ] M) (C_n_inv : Y_obs →L[ℝ] Y_obs)
    (L : CMParamSpace C_pr →L[ℝ] Y_obs) : ℝ :=
  (CFC.sqrt C_n_inv ∘L L).hilbertSchmidtNorm

/-- Definitional unfolding of `obsHSNorm`. -/
theorem obsHSNorm_def (C_pr : M →L[ℝ] M) (C_n_inv : Y_obs →L[ℝ] Y_obs)
    (L : CMParamSpace C_pr →L[ℝ] Y_obs) :
    obsHSNorm C_pr C_n_inv L = (CFC.sqrt C_n_inv ∘L L).hilbertSchmidtNorm := by rfl

/-- Squared observable-weighted Hilbert–Schmidt norm `‖L‖²_{HS(H_μ, Y)}`. -/
def obsHSNormSq (C_pr : M →L[ℝ] M) (C_n_inv : Y_obs →L[ℝ] Y_obs)
    (L : CMParamSpace C_pr →L[ℝ] Y_obs) : ℝ :=
  obsHSNorm C_pr C_n_inv L ^ 2

/-- Definitional unfolding of `obsHSNormSq`. -/
theorem obsHSNormSq_def (C_pr : M →L[ℝ] M) (C_n_inv : Y_obs →L[ℝ] Y_obs)
    (L : CMParamSpace C_pr →L[ℝ] Y_obs) :
    obsHSNormSq C_pr C_n_inv L = obsHSNorm C_pr C_n_inv L ^ 2 := by rfl

/-- Nonnegativity of `obsHSNorm`. -/
theorem obsHSNorm_nonneg (C_pr : M →L[ℝ] M) (C_n_inv : Y_obs →L[ℝ] Y_obs)
    (L : CMParamSpace C_pr →L[ℝ] Y_obs) : 0 ≤ obsHSNorm C_pr C_n_inv L :=
  ContinuousLinearMap.hilbertSchmidtNorm_nonneg _

/-- Nonnegativity of `obsHSNormSq`. -/
theorem obsHSNormSq_nonneg (C_pr : M →L[ℝ] M) (C_n_inv : Y_obs →L[ℝ] Y_obs)
    (L : CMParamSpace C_pr →L[ℝ] Y_obs) : 0 ≤ obsHSNormSq C_pr C_n_inv L :=
  sq_nonneg _

/-- Zero value of `obsHSNorm`. -/
@[simp] theorem obsHSNorm_zero (C_pr : M →L[ℝ] M) (C_n_inv : Y_obs →L[ℝ] Y_obs) :
    obsHSNorm C_pr C_n_inv 0 = 0 := by
  simp [obsHSNorm_def]

/-- Zero value of `obsHSNormSq`. -/
@[simp] theorem obsHSNormSq_zero (C_pr : M →L[ℝ] M) (C_n_inv : Y_obs →L[ℝ] Y_obs) :
    obsHSNormSq C_pr C_n_inv 0 = 0 := by
  simp [obsHSNormSq_def]

/-- Absolute homogeneity of `obsHSNorm`. -/
theorem obsHSNorm_smul (C_pr : M →L[ℝ] M) (C_n_inv : Y_obs →L[ℝ] Y_obs) (c : ℝ)
    (L : CMParamSpace C_pr →L[ℝ] Y_obs) :
    obsHSNorm C_pr C_n_inv (c • L) = |c| * obsHSNorm C_pr C_n_inv L := by
  rw [obsHSNorm_def, ContinuousLinearMap.comp_smul, ContinuousLinearMap.hilbertSchmidtNorm_smul,
    Real.norm_eq_abs, obsHSNorm_def]

/-- Quadratic homogeneity of `obsHSNormSq`. -/
theorem obsHSNormSq_smul (C_pr : M →L[ℝ] M) (C_n_inv : Y_obs →L[ℝ] Y_obs) (c : ℝ)
    (L : CMParamSpace C_pr →L[ℝ] Y_obs) :
    obsHSNormSq C_pr C_n_inv (c • L) = c ^ 2 * obsHSNormSq C_pr C_n_inv L := by
  rw [obsHSNormSq_def, obsHSNorm_smul, mul_pow, sq_abs, obsHSNormSq_def]

private lemma isHilbertSchmidt_sqrt_comp (C_pr : M →L[ℝ] M) (C_n_inv : Y_obs →L[ℝ] Y_obs)
    (L : CMParamSpace C_pr →L[ℝ] Y_obs) :
    (CFC.sqrt C_n_inv ∘L L).IsHilbertSchmidt := by
  rw [← ContinuousLinearMap.isHilbertSchmidt_adjoint_iff]
  exact ContinuousLinearMap.isHilbertSchmidt_of_finiteDimensional _

/-- Basis-independent column expansion `obsHSNormSq C_pr C_n_inv L = ∑' k, ‖L(b k)‖²_{C_n⁻¹}`
for any Hilbert basis `b` of `CMParamSpace C_pr`. -/
theorem obsHSNormSq_eq_tsum_onb {ι : Type*} (C_pr : M →L[ℝ] M)
    {C_n_inv : Y_obs →L[ℝ] Y_obs} (hCn : C_n_inv.IsPositive)
    (L : CMParamSpace C_pr →L[ℝ] Y_obs) (b : HilbertBasis ι ℝ (CMParamSpace C_pr)) :
    obsHSNormSq C_pr C_n_inv L = ∑' k : ι, obsWeightedNormSq C_n_inv (L (b k)) := by
  rw [obsHSNormSq_def, obsHSNorm_def,
    ← (isHilbertSchmidt_sqrt_comp C_pr C_n_inv L).tsum_norm_sq_apply b]
  refine tsum_congr fun k ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ← obsWeightedNorm_eq_norm_sqrt hCn, sq_obsWeightedNorm hCn]

private noncomputable def sqrtOrthonormalBasis {C_n_inv : Y_obs →L[ℝ] Y_obs}
    (hCn : C_n_inv.IsPositive) {v : Fin d_y → Y_obs}
    (hv : ∀ j k, obsWeightedInner C_n_inv (v j) (v k) = if j = k then 1 else 0) :
    OrthonormalBasis (Fin d_y) ℝ Y_obs := by
  have horth : Orthonormal ℝ (fun j : Fin d_y ↦ CFC.sqrt C_n_inv (v j)) := by
    rw [orthonormal_iff_ite]; intro j k
    rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_cfcSqrt,
      ← ContinuousLinearMap.comp_apply, cfcSqrt_comp_cfcSqrt hCn]
    exact hv j k
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range (fun j : Fin d_y ↦ CFC.sqrt C_n_inv (v j))) := by
    rw [top_le_iff]
    exact Submodule.eq_top_of_finrank_eq
      ((finrank_span_eq_card horth.linearIndependent).trans (by simp))
  exact (Module.Basis.mk horth.linearIndependent hspan).toOrthonormalBasis
    (by simpa [Module.Basis.coe_mk] using horth)

private lemma sqrtOrthonormalBasis_apply {C_n_inv : Y_obs →L[ℝ] Y_obs}
    (hCn : C_n_inv.IsPositive) {v : Fin d_y → Y_obs}
    (hv : ∀ j k, obsWeightedInner C_n_inv (v j) (v k) = if j = k then 1 else 0) (j : Fin d_y) :
    sqrtOrthonormalBasis hCn hv j = CFC.sqrt C_n_inv (v j) := by
  simp [sqrtOrthonormalBasis]

private lemma isUnit_cfcSqrt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {T : E →L[ℝ] E} (hT : T.IsPositive) (hInv : IsUnit T) :
    IsUnit (CFC.sqrt T) := by
  obtain ⟨u, rfl⟩ := hInv
  set S := CFC.sqrt (u : E →L[ℝ] E)
  have hmul : S * S = (u : E →L[ℝ] E) :=
    CFC.sqrt_mul_sqrt_self (u : E →L[ℝ] E) (ContinuousLinearMap.nonneg_iff_isPositive.mpr hT)
  have hcomm : (↑u⁻¹ : E →L[ℝ] E) * S = S * (↑u⁻¹ : E →L[ℝ] E) := by
    calc (↑u⁻¹ : E →L[ℝ] E) * S = (↑u⁻¹ : E →L[ℝ] E) * S * ((u : E →L[ℝ] E) * ↑u⁻¹) := by
          rw [Units.mul_inv, mul_one]
      _ = (↑u⁻¹ : E →L[ℝ] E) * (S * S) * (S * ↑u⁻¹) := by rw [← hmul]; simp only [mul_assoc]
      _ = S * ↑u⁻¹ := by rw [hmul, Units.inv_mul, one_mul]
  exact ⟨⟨S, S * ↑u⁻¹, by rw [← mul_assoc, hmul, Units.mul_inv],
    by rw [← hcomm, mul_assoc, hmul, Units.inv_mul]⟩, rfl⟩

/-- Existence of a `C_n_inv`-orthonormal basis of `EuclideanSpace ℝ (Fin d_y)` for any positive
invertible operator `C_n_inv`. -/
theorem exists_obsOrthonormalBasis {C_n_inv : Y_obs →L[ℝ] Y_obs}
    (hCn : C_n_inv.IsPositive) (hInv : IsUnit C_n_inv) :
    ∃ v : Fin d_y → Y_obs,
      ∀ j k, obsWeightedInner C_n_inv (v j) (v k) = if j = k then 1 else 0 := by
  have hSu := isUnit_cfcSqrt hCn hInv
  let Sinv : Y_obs →L[ℝ] Y_obs := (hSu.unit⁻¹ : (Y_obs →L[ℝ] Y_obs)ˣ)
  let e := EuclideanSpace.basisFun (Fin d_y) ℝ
  refine ⟨fun j ↦ Sinv (e j), fun j k ↦ ?_⟩
  have hSS : CFC.sqrt C_n_inv ∘L Sinv = 1 := by
    rw [← ContinuousLinearMap.mul_def]; exact hSu.mul_val_inv
  have happly (x : Y_obs) : CFC.sqrt C_n_inv (Sinv x) = x := DFunLike.congr_fun hSS x
  rw [obsWeightedInner_apply, ← cfcSqrt_comp_cfcSqrt hCn, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_left, adjoint_cfcSqrt, happly, happly]
  exact orthonormal_iff_ite.mp e.orthonormal j k

/-- Parseval expansion of `obsWeightedNormSq` in any `C_n_inv`-orthonormal basis `v`. -/
theorem obsWeightedNormSq_eq_sum_yONB {C_n_inv : Y_obs →L[ℝ] Y_obs}
    (hCn : C_n_inv.IsPositive) {v : Fin d_y → Y_obs}
    (hv : ∀ j k, obsWeightedInner C_n_inv (v j) (v k) = if j = k then 1 else 0) (y : Y_obs) :
    obsWeightedNormSq C_n_inv y = ∑ j : Fin d_y, obsWeightedInner C_n_inv (v j) y ^ 2 := by
  let e := sqrtOrthonormalBasis hCn hv
  rw [← sq_obsWeightedNorm hCn, obsWeightedNorm_eq_norm_sqrt hCn, ← e.sum_sq_inner_right]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sqrtOrthonormalBasis_apply hCn hv j, ← ContinuousLinearMap.adjoint_inner_right,
    adjoint_cfcSqrt, ← ContinuousLinearMap.comp_apply, cfcSqrt_comp_cfcSqrt hCn,
    obsWeightedInner_apply]

/-- Observable-basis formula `obsHSNormSq C_pr C_n_inv L = ∑ j, ‖L* (v j)‖²` for any
`C_n_inv`-orthonormal basis `v : Fin d_y → Y_obs`. -/
theorem obsHSNormSq_eq_sum_yONB (C_pr : M →L[ℝ] M) {C_n_inv : Y_obs →L[ℝ] Y_obs}
    (hCn : C_n_inv.IsPositive) (L : CMParamSpace C_pr →L[ℝ] Y_obs) {v : Fin d_y → Y_obs}
    (hv : ∀ j k, obsWeightedInner C_n_inv (v j) (v k) = if j = k then 1 else 0) :
    obsHSNormSq C_pr C_n_inv L = ∑ j : Fin d_y, ‖stochasticAdjoint C_pr C_n_inv L (v j)‖ ^ 2 := by
  let e := sqrtOrthonormalBasis hCn hv
  have hS : (ContinuousLinearMap.adjoint (CFC.sqrt C_n_inv ∘L L)).IsHilbertSchmidt :=
    ContinuousLinearMap.isHilbertSchmidt_of_finiteDimensional _
  rw [obsHSNormSq_def, obsHSNorm_def, ← ContinuousLinearMap.hilbertSchmidtNorm_adjoint,
    ← hS.tsum_norm_sq_apply e.toHilbertBasis, tsum_fintype]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [e.coe_toHilbertBasis, sqrtOrthonormalBasis_apply hCn hv j,
    ContinuousLinearMap.adjoint_comp, adjoint_cfcSqrt, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.comp_apply (CFC.sqrt C_n_inv), cfcSqrt_comp_cfcSqrt hCn,
    stochasticAdjoint_apply]

/-- `stochasticAdjoint C_pr C_n_inv L ∘L L` belongs to the trace-class ideal on
`CMParamSpace C_pr`. -/
theorem stochasticAdjoint_comp_mem_traceClass (C_pr : M →L[ℝ] M) {C_n_inv : Y_obs →L[ℝ] Y_obs}
    (hCn : C_n_inv.IsPositive) (L : CMParamSpace C_pr →L[ℝ] Y_obs) :
    stochasticAdjoint C_pr C_n_inv L ∘L L ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
        (CMParamSpace C_pr) (CMParamSpace C_pr)).finiteSubmodule := by
  have hfac : stochasticAdjoint C_pr C_n_inv L ∘L L =
      ContinuousLinearMap.adjoint (CFC.sqrt C_n_inv ∘L L) ∘L (CFC.sqrt C_n_inv ∘L L) := by
    rw [ContinuousLinearMap.adjoint_comp, adjoint_cfcSqrt, stochasticAdjoint_def]
    ext x; simp only [ContinuousLinearMap.comp_apply]
    rw [← ContinuousLinearMap.comp_apply (CFC.sqrt C_n_inv), cfcSqrt_comp_cfcSqrt hCn]
  rw [hfac]
  exact (isHilbertSchmidt_sqrt_comp C_pr C_n_inv L).adjoint.comp_mem_traceClass
    (isHilbertSchmidt_sqrt_comp C_pr C_n_inv L)

/-- Trace identity
`obsHSNormSq C_pr C_n_inv L = (stochasticAdjoint C_pr C_n_inv L ∘L L).operatorTrace`. -/
theorem obsHSNormSq_eq_operatorTrace_ppGNH (C_pr : M →L[ℝ] M) {C_n_inv : Y_obs →L[ℝ] Y_obs}
    (hCn : C_n_inv.IsPositive) (L : CMParamSpace C_pr →L[ℝ] Y_obs) :
    obsHSNormSq C_pr C_n_inv L = (stochasticAdjoint C_pr C_n_inv L ∘L L).operatorTrace := by
  let b₀ := (exists_hilbertBasis ℝ (CMParamSpace C_pr)).choose_spec.choose
  rw [obsHSNormSq_eq_tsum_onb C_pr hCn L b₀, ContinuousLinearMap.operatorTrace_def]
  refine tsum_congr fun k ↦ ?_
  rw [ContinuousLinearMap.comp_apply, real_inner_comm,
    inner_stochasticAdjoint C_pr hCn.isSelfAdjoint L (L (b₀ k)) (b₀ k), obsWeightedNormSq_def]

/-- Triangle inequality for `obsHSNorm`. -/
theorem obsHSNorm_add_le (C_pr : M →L[ℝ] M) (C_n_inv : Y_obs →L[ℝ] Y_obs)
    (L₁ L₂ : CMParamSpace C_pr →L[ℝ] Y_obs) :
    obsHSNorm C_pr C_n_inv (L₁ + L₂) ≤
      obsHSNorm C_pr C_n_inv L₁ + obsHSNorm C_pr C_n_inv L₂ := by
  let b₀ := (exists_hilbertBasis ℝ (CMParamSpace C_pr)).choose_spec.choose
  rw [obsHSNorm_def, obsHSNorm_def, obsHSNorm_def, ContinuousLinearMap.comp_add]
  exact ContinuousLinearMap.hilbertSchmidtNorm_add_le _ _ b₀
    ((isHilbertSchmidt_sqrt_comp C_pr C_n_inv L₁).hilbertSchmidtEnergy_ne_top b₀)

/-- Quadratic bound `obsHSNormSq (L₁ + L₂) ≤ 2 * obsHSNormSq L₁ + 2 * obsHSNormSq L₂`. -/
theorem obsHSNormSq_add_le (C_pr : M →L[ℝ] M) (C_n_inv : Y_obs →L[ℝ] Y_obs)
    (L₁ L₂ : CMParamSpace C_pr →L[ℝ] Y_obs) :
    obsHSNormSq C_pr C_n_inv (L₁ + L₂) ≤
      2 * obsHSNormSq C_pr C_n_inv L₁ + 2 * obsHSNormSq C_pr C_n_inv L₂ := by
  have htri := obsHSNorm_add_le C_pr C_n_inv L₁ L₂
  have h1 := obsHSNorm_nonneg C_pr C_n_inv L₁
  have h2 := obsHSNorm_nonneg C_pr C_n_inv L₂
  have h0 := obsHSNorm_nonneg C_pr C_n_inv (L₁ + L₂)
  rw [obsHSNormSq_def, obsHSNormSq_def, obsHSNormSq_def]
  nlinarith [sq_nonneg (obsHSNorm C_pr C_n_inv L₁ - obsHSNorm C_pr C_n_inv L₂)]

end ObsHSNorm

section H1PriorNorm

variable {d_y : ℕ} {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
  [MeasurableSpace M]
local notation "Y_obs" => EuclideanSpace ℝ (Fin d_y)

/-- Squared derivative norm `∫ ‖DT(m)‖²_{HS(H_μ, Y)} dμ(m)`. -/
def h1DerivNormSq (μ : Measure M) (C_pr : M →L[ℝ] M) (C_n_inv : Y_obs →L[ℝ] Y_obs)
    (DT : M → CMParamSpace C_pr →L[ℝ] Y_obs) : ℝ :=
  ∫ m, obsHSNormSq C_pr C_n_inv (DT m) ∂μ

/-- Definitional unfolding of `h1DerivNormSq`. -/
theorem h1DerivNormSq_def (μ : Measure M) (C_pr : M →L[ℝ] M) (C_n_inv : Y_obs →L[ℝ] Y_obs)
    (DT : M → CMParamSpace C_pr →L[ℝ] Y_obs) :
    h1DerivNormSq μ C_pr C_n_inv DT = ∫ m, obsHSNormSq C_pr C_n_inv (DT m) ∂μ := by rfl

/-- Derivative norm `(∫ ‖DT(m)‖²_{HS(H_μ, Y)} dμ(m))^(1/2)`. -/
def h1DerivNorm (μ : Measure M) (C_pr : M →L[ℝ] M) (C_n_inv : Y_obs →L[ℝ] Y_obs)
    (DT : M → CMParamSpace C_pr →L[ℝ] Y_obs) : ℝ :=
  Real.sqrt (h1DerivNormSq μ C_pr C_n_inv DT)

/-- Definitional unfolding of `h1DerivNorm`. -/
theorem h1DerivNorm_def (μ : Measure M) (C_pr : M →L[ℝ] M) (C_n_inv : Y_obs →L[ℝ] Y_obs)
    (DT : M → CMParamSpace C_pr →L[ℝ] Y_obs) :
    h1DerivNorm μ C_pr C_n_inv DT = Real.sqrt (h1DerivNormSq μ C_pr C_n_inv DT) := by rfl

/-- Squared `H¹_μ(M; Y)` Sobolev norm `‖T‖²_{L²_μ} + ‖DT‖²_{L²_μ(HS)}`. -/
def h1PriorNormSq (μ : Measure M) (C_pr : M →L[ℝ] M) (C_n_inv : Y_obs →L[ℝ] Y_obs)
    (T : M → Y_obs) (DT : M → CMParamSpace C_pr →L[ℝ] Y_obs) : ℝ :=
  l2PriorNormSq μ C_n_inv T + h1DerivNormSq μ C_pr C_n_inv DT

/-- Definitional unfolding of `h1PriorNormSq`. -/
theorem h1PriorNormSq_def (μ : Measure M) (C_pr : M →L[ℝ] M) (C_n_inv : Y_obs →L[ℝ] Y_obs)
    (T : M → Y_obs) (DT : M → CMParamSpace C_pr →L[ℝ] Y_obs) :
    h1PriorNormSq μ C_pr C_n_inv T DT =
      l2PriorNormSq μ C_n_inv T + h1DerivNormSq μ C_pr C_n_inv DT := by rfl

/-- The `H¹_μ(M; Y)` Sobolev norm `(‖T‖²_{L²_μ} + ‖DT‖²_{L²_μ(HS)})^(1/2)`. -/
def h1PriorNorm (μ : Measure M) (C_pr : M →L[ℝ] M) (C_n_inv : Y_obs →L[ℝ] Y_obs)
    (T : M → Y_obs) (DT : M → CMParamSpace C_pr →L[ℝ] Y_obs) : ℝ :=
  Real.sqrt (h1PriorNormSq μ C_pr C_n_inv T DT)

/-- Definitional unfolding of `h1PriorNorm`. -/
theorem h1PriorNorm_def (μ : Measure M) (C_pr : M →L[ℝ] M) (C_n_inv : Y_obs →L[ℝ] Y_obs)
    (T : M → Y_obs) (DT : M → CMParamSpace C_pr →L[ℝ] Y_obs) :
    h1PriorNorm μ C_pr C_n_inv T DT = Real.sqrt (h1PriorNormSq μ C_pr C_n_inv T DT) := by rfl

/-- Nonnegativity of `h1DerivNormSq`. -/
theorem h1DerivNormSq_nonneg (μ : Measure M) (C_pr : M →L[ℝ] M) (C_n_inv : Y_obs →L[ℝ] Y_obs)
    (DT : M → CMParamSpace C_pr →L[ℝ] Y_obs) : 0 ≤ h1DerivNormSq μ C_pr C_n_inv DT :=
  integral_nonneg fun m ↦ obsHSNormSq_nonneg C_pr C_n_inv (DT m)

/-- Squaring `h1DerivNorm` recovers `h1DerivNormSq`. -/
theorem sq_h1DerivNorm (μ : Measure M) (C_pr : M →L[ℝ] M) (C_n_inv : Y_obs →L[ℝ] Y_obs)
    (DT : M → CMParamSpace C_pr →L[ℝ] Y_obs) :
    h1DerivNorm μ C_pr C_n_inv DT ^ 2 = h1DerivNormSq μ C_pr C_n_inv DT :=
  Real.sq_sqrt (h1DerivNormSq_nonneg μ C_pr C_n_inv DT)

/-- Nonnegativity of `h1PriorNormSq` for positive `C_n_inv`. -/
theorem h1PriorNormSq_nonneg (μ : Measure M) (C_pr : M →L[ℝ] M)
    {C_n_inv : Y_obs →L[ℝ] Y_obs} (hCn : C_n_inv.IsPositive)
    (T : M → Y_obs) (DT : M → CMParamSpace C_pr →L[ℝ] Y_obs) :
    0 ≤ h1PriorNormSq μ C_pr C_n_inv T DT :=
  add_nonneg (l2PriorNormSq_nonneg μ hCn T) (h1DerivNormSq_nonneg μ C_pr C_n_inv DT)

/-- Squaring `h1PriorNorm` recovers `h1PriorNormSq` for positive `C_n_inv`. -/
theorem sq_h1PriorNorm (μ : Measure M) (C_pr : M →L[ℝ] M)
    {C_n_inv : Y_obs →L[ℝ] Y_obs} (hCn : C_n_inv.IsPositive)
    (T : M → Y_obs) (DT : M → CMParamSpace C_pr →L[ℝ] Y_obs) :
    h1PriorNorm μ C_pr C_n_inv T DT ^ 2 = h1PriorNormSq μ C_pr C_n_inv T DT :=
  Real.sq_sqrt (h1PriorNormSq_nonneg μ C_pr hCn T DT)

/-- Population `H¹_μ` operator learning objective (`eq:loss_h1`). -/
def h1OperatorLoss (μ : Measure M) (C_pr : M →L[ℝ] M) (C_n_inv : Y_obs →L[ℝ] Y_obs)
    (G G_tilde : M → Y_obs) (DG DG_tilde : M → CMParamSpace C_pr →L[ℝ] Y_obs) : ℝ :=
  (1 / 2 : ℝ) * h1PriorNormSq μ C_pr C_n_inv (fun m ↦ G m - G_tilde m) (fun m ↦ DG m - DG_tilde m)

/-- Definitional unfolding of `h1OperatorLoss`. -/
theorem h1OperatorLoss_def (μ : Measure M) (C_pr : M →L[ℝ] M) (C_n_inv : Y_obs →L[ℝ] Y_obs)
    (G G_tilde : M → Y_obs) (DG DG_tilde : M → CMParamSpace C_pr →L[ℝ] Y_obs) :
    h1OperatorLoss μ C_pr C_n_inv G G_tilde DG DG_tilde =
      (1 / 2 : ℝ) *
        h1PriorNormSq μ C_pr C_n_inv (fun m ↦ G m - G_tilde m) (fun m ↦ DG m - DG_tilde m) := by rfl

end H1PriorNorm

section EmpiricalH1Loss

variable {d_y : ℕ} {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
local notation "Y_obs" => EuclideanSpace ℝ (Fin d_y)

/-- Empirical `H¹_μ` operator learning loss over `n_t` samples (`eq:empirical_loss_h1`). -/
def empiricalH1Loss {n_t : ℕ} (C_pr : M →L[ℝ] M) (C_n_inv : Y_obs →L[ℝ] Y_obs)
    (G G_tilde : M → Y_obs) (DG DG_tilde : M → CMParamSpace C_pr →L[ℝ] Y_obs)
    (samples : Fin n_t → M) : ℝ :=
  (2 * (n_t : ℝ))⁻¹ *
    ∑ j : Fin n_t,
      (obsWeightedNormSq C_n_inv (G (samples j) - G_tilde (samples j)) +
        obsHSNormSq C_pr C_n_inv (DG (samples j) - DG_tilde (samples j)))

/-- Definitional unfolding of `empiricalH1Loss`. -/
theorem empiricalH1Loss_def {n_t : ℕ} (C_pr : M →L[ℝ] M) (C_n_inv : Y_obs →L[ℝ] Y_obs)
    (G G_tilde : M → Y_obs) (DG DG_tilde : M → CMParamSpace C_pr →L[ℝ] Y_obs)
    (samples : Fin n_t → M) :
    empiricalH1Loss C_pr C_n_inv G G_tilde DG DG_tilde samples =
      (2 * (n_t : ℝ))⁻¹ *
        ∑ j : Fin n_t,
          (obsWeightedNormSq C_n_inv (G (samples j) - G_tilde (samples j)) +
            obsHSNormSq C_pr C_n_inv (DG (samples j) - DG_tilde (samples j))) := by rfl

end EmpiricalH1Loss

/-! ### Part 2: Smooth Cylindrical Functions and Bogachev Gaussian Sobolev Spaces -/

section CylindricalAndSobolev

variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]

/-- Cameron–Martin gradient `D_{H_μ}(φ ∘ L)(m)` of a cylindrical function `φ ∘ L`. -/
def cylindricalGrad (C_pr : M →L[ℝ] M) {n : ℕ}
    (L : M →L[ℝ] EuclideanSpace ℝ (Fin n)) (φ : EuclideanSpace ℝ (Fin n) → ℝ) (m : M) :
    CMParamSpace C_pr :=
  ContinuousLinearMap.adjoint (L ∘L cmEmbedding C_pr)
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ φ (L m)))

/-- Definitional unfolding of `cylindricalGrad`. -/
theorem cylindricalGrad_def (C_pr : M →L[ℝ] M) {n : ℕ}
    (L : M →L[ℝ] EuclideanSpace ℝ (Fin n)) (φ : EuclideanSpace ℝ (Fin n) → ℝ) (m : M) :
    cylindricalGrad C_pr L φ m =
      ContinuousLinearMap.adjoint (L ∘L cmEmbedding C_pr)
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ φ (L m))) := by rfl

/-- Cameron–Martin directional pairing of `cylindricalGrad`. -/
theorem inner_cylindricalGrad (C_pr : M →L[ℝ] M) {n : ℕ}
    (L : M →L[ℝ] EuclideanSpace ℝ (Fin n)) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (m : M) (δm : CMParamSpace C_pr) :
    ⟪cylindricalGrad C_pr L φ m, δm⟫_ℝ = fderiv ℝ φ (L m) (L (cmEmbedding C_pr δm)) := by
  rw [cylindricalGrad_def, ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.comp_apply,
    InnerProductSpace.toDual_symm_apply]

/-- Squared Cameron–Martin norm of `cylindricalGrad` via the covariance square root
`CFC.sqrt (L ∘L C_pr ∘L L†)`. -/
theorem norm_sq_cylindricalGrad_eq {C_pr : M →L[ℝ] M} (hC : 0 ≤ C_pr) {n : ℕ}
    (L : M →L[ℝ] EuclideanSpace ℝ (Fin n)) (φ : EuclideanSpace ℝ (Fin n) → ℝ) (m : M) :
    ‖cylindricalGrad C_pr L φ m‖ ^ 2 =
      ‖CFC.sqrt (L ∘L C_pr ∘L ContinuousLinearMap.adjoint L)
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ φ (L m)))‖ ^ 2 := by
  set u := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ φ (L m))
  set Q := L ∘L C_pr ∘L ContinuousLinearMap.adjoint L
  have hQ : Q.IsPositive := (ContinuousLinearMap.nonneg_iff_isPositive.mp hC).conj_adjoint L
  rw [cylindricalGrad_def, ← real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.comp_apply (L ∘L cmEmbedding C_pr), ContinuousLinearMap.adjoint_comp]
  have hcomp : (L ∘L cmEmbedding C_pr) ∘L
      (ContinuousLinearMap.adjoint (cmEmbedding C_pr) ∘L ContinuousLinearMap.adjoint L) = Q := by
    rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (cmEmbedding C_pr),
      cmEmbedding_comp_adjoint hC]
  rw [hcomp]
  nth_rw 1 [← cfcSqrt_comp_cfcSqrt hQ]
  rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left, adjoint_cfcSqrt,
    real_inner_self_eq_norm_sq]

/-- Pullback gradient norm identity for `g(z) = φ (A z)` with self-adjoint `A`. -/
theorem norm_fderiv_comp_sqrt_eq {n : ℕ}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} (hSa : IsSelfAdjoint A)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {z : EuclideanSpace ℝ (Fin n)}
    (hφ : DifferentiableAt ℝ φ (A z)) :
    ‖fderiv ℝ (fun w ↦ φ (A w)) z‖ =
      ‖A ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ φ (A z)))‖ := by
  have hhd : HasFDerivAt (fun w ↦ φ (A w)) ((fderiv ℝ φ (A z)).comp A) z :=
    hφ.hasFDerivAt.comp z A.hasFDerivAt
  rw [hhd.fderiv]
  set u := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ φ (A z))
  have heq : (fderiv ℝ φ (A z)).comp A = innerSL ℝ (A u) := by
    ext w
    rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      ← ContinuousLinearMap.adjoint_inner_right, adjoint_eq_of_isSelfAdjoint hSa,
      InnerProductSpace.toDual_symm_apply]
  rw [heq, innerSL_apply_norm]

/-- Smooth cylindrical functions are everywhere stochastically Gâteaux differentiable with
Cameron–Martin gradient `cylindricalGrad`. -/
theorem hasStochasticDeriv_cylindrical (C_pr : M →L[ℝ] M) {n : ℕ}
    (L : M →L[ℝ] EuclideanSpace ℝ (Fin n)) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (δm : CMParamSpace C_pr) (m : M) :
    Tendsto
      (fun t : ℝ ↦ |t⁻¹ * (φ (L (m + t • cmEmbedding C_pr δm)) - φ (L m)) -
        ⟪cylindricalGrad C_pr L φ m, δm⟫_ℝ|)
      (𝓝[≠] 0) (𝓝 0) := by
  let v := L (cmEmbedding C_pr δm)
  have hline : HasDerivAt (fun t : ℝ ↦ L m + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (L m)
  have hφ' : HasFDerivAt φ (fderiv ℝ φ (L m)) (L m + (0 : ℝ) • v) := by
    simpa using (hφ.differentiable (by simp) (L m)).hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ φ (L m + t • v)) (fderiv ℝ φ (L m) v) 0 :=
    hφ'.comp_hasDerivAt 0 hline
  rw [hasDerivAt_iff_tendsto_slope_zero] at hcomp
  have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ * (φ (L (m + t • cmEmbedding C_pr δm)) - φ (L m)) -
      ⟪cylindricalGrad C_pr L φ m, δm⟫_ℝ) (𝓝[≠] 0) (𝓝 0) := by
    have hcomp' : Tendsto
        (fun t : ℝ ↦ t⁻¹ • (φ (L m + (0 + t) • v) - φ (L m + (0 : ℝ) • v)) -
          fderiv ℝ φ (L m) v) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [sub_self] using hcomp.sub_const (fderiv ℝ φ (L m) v)
    refine hcomp'.congr fun t ↦ ?_
    rw [inner_cylindricalGrad]; simp [v, smul_eq_mul]
  simpa using hlim.abs

/-- Finite-dimensional Gaussian pushforward identification:
`(priorMeasure C_pr).map L = (stdGaussian _).map (CFC.sqrt (L ∘L C_pr ∘L L†))`. -/
theorem map_priorMeasure_eq_map_stdGaussian [SecondCountableTopology M] [MeasurableSpace M]
    [BorelSpace M] {C_pr : M →L[ℝ] M} (hPos : C_pr.IsPositive)
    (htc : C_pr ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {n : ℕ} (L : M →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    (priorMeasure C_pr).map L =
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).map
        (⇑(CFC.sqrt (L ∘L C_pr ∘L ContinuousLinearMap.adjoint L))) := by
  set Q := L ∘L C_pr ∘L ContinuousLinearMap.adjoint L
  set A := CFC.sqrt Q
  have hQ : Q.IsPositive := hPos.conj_adjoint L
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_apply, charFun_apply, integral_map L.continuous.measurable.aemeasurable (by fun_prop),
    integral_map A.continuous.measurable.aemeasurable (by fun_prop)]
  have h1 (m : M) : Complex.exp (⟪L m, t⟫_ℝ * Complex.I) =
      Complex.exp (⟪m, ContinuousLinearMap.adjoint L t⟫_ℝ * Complex.I) := by
    rw [ContinuousLinearMap.adjoint_inner_right]
  have h2 (z : EuclideanSpace ℝ (Fin n)) : Complex.exp (⟪A z, t⟫_ℝ * Complex.I) =
      Complex.exp (⟪z, A t⟫_ℝ * Complex.I) := by
    rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_cfcSqrt]
  simp_rw [h1, h2, ← charFun_apply]
  rw [priorMeasure_def, ProbabilityTheory.charFun_hilbertGaussian 0 hPos htc,
    ProbabilityTheory.charFun_stdGaussian, inner_zero_right, Complex.ofReal_zero, zero_mul,
    zero_sub, neg_div]
  congr 1
  have hinner : ⟪C_pr (ContinuousLinearMap.adjoint L t), ContinuousLinearMap.adjoint L t⟫_ℝ =
      ‖A t‖ ^ 2 := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_adjoint,
      ← ContinuousLinearMap.comp_apply L, ← ContinuousLinearMap.comp_apply (L ∘L C_pr),
      ContinuousLinearMap.comp_assoc, show L ∘L C_pr ∘L ContinuousLinearMap.adjoint L = Q from rfl,
      ← cfcSqrt_comp_cfcSqrt hQ, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_right, adjoint_cfcSqrt, real_inner_self_eq_norm_sq]
  rw [hinner, Complex.ofReal_pow]

/-- Scalar Bogachev Gaussian Sobolev space membership `S ∈ H¹_μ(M; ℝ)` with Cameron–Martin
gradient `DS : M → CMParamSpace C_pr` (Bogachev 1998, §5.2). -/
structure MemGaussianH1Scalar [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    (C_pr : M →L[ℝ] M) (S : M → ℝ) (DS : M → CMParamSpace C_pr) : Prop where
  /-- Square-integrability of `S` under `priorMeasure C_pr`. -/
  memLp_val : MemLp S 2 (priorMeasure C_pr)
  /-- Square-integrability of the Cameron–Martin gradient `DS` under `priorMeasure C_pr`. -/
  memLp_deriv : MemLp DS 2 (priorMeasure C_pr)
  /-- Almost-everywhere stochastic Gâteaux differentiability of `S` with gradient `DS`. -/
  hasStochDeriv : ∀ δm : CMParamSpace C_pr, ∀ᵐ m ∂(priorMeasure C_pr),
    Tendsto
      (fun t : ℝ ↦ |t⁻¹ * (S (m + t • cmEmbedding C_pr δm) - S m) - ⟪DS m, δm⟫_ℝ|)
      (𝓝[≠] 0) (𝓝 0)
  /-- `H¹_μ`-approximation by bounded smooth cylindrical functions with bounded derivative. -/
  approx_cyl : ∀ ε > 0, ∃ (n : ℕ) (L : M →L[ℝ] EuclideanSpace ℝ (Fin n))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ),
    ContDiff ℝ ∞ φ ∧ (∃ B, ∀ z, |φ z| ≤ B) ∧ (∃ B₁, ∀ z, ‖fderiv ℝ φ z‖ ≤ B₁) ∧
    (∫ m, (S m - φ (L m)) ^ 2 ∂(priorMeasure C_pr)) < ε ^ 2 ∧
    (∫ m, ‖DS m - cylindricalGrad C_pr L φ m‖ ^ 2 ∂(priorMeasure C_pr)) < ε ^ 2

/-- Every bounded smooth cylindrical function with bounded derivative belongs to
`MemGaussianH1Scalar`. -/
theorem memGaussianH1Scalar_of_cylindrical [SecondCountableTopology M] [MeasurableSpace M]
    [BorelSpace M] (C_pr : M →L[ℝ] M) {n : ℕ} (L : M →L[ℝ] EuclideanSpace ℝ (Fin n))
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hB : ∃ B, ∀ z, |φ z| ≤ B) (hB₁ : ∃ B₁, ∀ z, ‖fderiv ℝ φ z‖ ≤ B₁) :
    MemGaussianH1Scalar C_pr (fun m ↦ φ (L m)) (cylindricalGrad C_pr L φ) where
  memLp_val := by
    obtain ⟨B, hB⟩ := hB
    exact MemLp.of_bound (hφ.continuous.comp L.continuous).aestronglyMeasurable B
      (ae_of_all _ fun m ↦ by simpa [Real.norm_eq_abs] using hB (L m))
  memLp_deriv := by
    obtain ⟨B₁, hB₁⟩ := hB₁
    have hcont : Continuous (cylindricalGrad C_pr L φ) := by
      have heq : cylindricalGrad C_pr L φ = fun m ↦
          ContinuousLinearMap.adjoint (L ∘L cmEmbedding C_pr)
            ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ φ (L m))) :=
        funext fun m ↦ cylindricalGrad_def C_pr L φ m
      rw [heq]
      exact (ContinuousLinearMap.adjoint (L ∘L cmEmbedding C_pr)).continuous.comp
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
          ((hφ.continuous_fderiv (by simp)).comp L.continuous))
    refine MemLp.of_bound hcont.aestronglyMeasurable
      (‖ContinuousLinearMap.adjoint (L ∘L cmEmbedding C_pr)‖ * B₁) (ae_of_all _ fun m ↦ ?_)
    rw [cylindricalGrad_def]
    refine ((ContinuousLinearMap.adjoint (L ∘L cmEmbedding C_pr)).le_opNorm _).trans ?_
    rw [(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.norm_map]
    exact mul_le_mul_of_nonneg_left (hB₁ (L m)) (norm_nonneg _)
  hasStochDeriv := fun δm ↦ ae_of_all _ fun m ↦ hasStochasticDeriv_cylindrical C_pr L hφ δm m
  approx_cyl := fun ε hε ↦ ⟨n, L, φ, hφ, hB, hB₁, by simp [sq_pos_of_pos hε],
    by simp [sq_pos_of_pos hε]⟩

/-- Every constant scalar function belongs to `MemGaussianH1Scalar` with gradient `0`. -/
theorem memGaussianH1Scalar_const [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    (C_pr : M →L[ℝ] M) (c : ℝ) :
    MemGaussianH1Scalar C_pr (fun _ ↦ c) (fun _ ↦ 0) := by
  have h := memGaussianH1Scalar_of_cylindrical C_pr (0 : M →L[ℝ] EuclideanSpace ℝ (Fin 0))
    (φ := fun _ ↦ c) contDiff_const ⟨|c|, fun _ ↦ le_rfl⟩ ⟨0, fun _ ↦ by simp⟩
  have hgrad : cylindricalGrad C_pr (0 : M →L[ℝ] EuclideanSpace ℝ (Fin 0)) (fun _ ↦ c) =
      fun _ ↦ 0 := funext fun m ↦ by simp [cylindricalGrad_def]
  rwa [hgrad] at h

/-- Every continuous linear functional `m ↦ ⟪a, m⟫_ℝ` belongs to `MemGaussianH1Scalar` with
constant Cameron–Martin gradient `C_pr.energyEmbedding a`. -/
theorem memGaussianH1Scalar_inner [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    (C_pr : M →L[ℝ] M) (a : M) :
    MemGaussianH1Scalar C_pr (fun m ↦ ⟪a, m⟫_ℝ) (fun _ ↦ C_pr.energyEmbedding a) where
  memLp_val := (innerSL ℝ a).comp_memLp' (IsGaussian.memLp_two_id (μ := priorMeasure C_pr))
  memLp_deriv := memLp_const _
  hasStochDeriv := fun δm ↦ ae_of_all _ fun m ↦ by
    have hpt : ∀ᶠ t : ℝ in 𝓝[≠] 0,
        |t⁻¹ * (⟪a, m + t • cmEmbedding C_pr δm⟫_ℝ - ⟪a, m⟫_ℝ) -
          ⟪C_pr.energyEmbedding a, δm⟫_ℝ| = 0 := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      rw [inner_add_right, real_inner_smul_right, add_sub_cancel_left, ← mul_assoc,
        inv_mul_cancel₀ ht, one_mul, real_inner_comm (cmEmbedding C_pr δm) a,
        inner_cmEmbedding_energyEmbedding, real_inner_comm δm, sub_self, abs_zero]
    exact tendsto_const_nhds.congr' (hpt.mono fun _ h ↦ h.symm)
  approx_cyl := by
    intro ε hε
    let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.basisFun (Fin 1) ℝ 0
    let L : M →L[ℝ] EuclideanSpace ℝ (Fin 1) := (innerSL ℝ a).smulRight e0
    let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
    have hL0 (x : M) : p0 (L x) = ⟪a, x⟫_ℝ := by
      simp [L, e0, p0, EuclideanSpace.basisFun_apply]
    let φ : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun k z ↦ ((k : ℝ) + 1) * Real.arctan (p0 z / ((k : ℝ) + 1))
    have hφ_smooth (k : ℕ) : ContDiff ℝ ∞ (φ k) :=
      contDiff_const.mul (Real.contDiff_arctan.comp (p0.contDiff.div_const _))
    have hφ_fderiv (k : ℕ) (z : EuclideanSpace ℝ (Fin 1)) :
        fderiv ℝ (φ k) z = (1 + (p0 z / ((k : ℝ) + 1)) ^ 2)⁻¹ • p0 := by
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hd1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ p0 w / ((k : ℝ) + 1))
          (((k : ℝ) + 1)⁻¹ • p0) z := by
        simpa [div_eq_inv_mul] using (p0.hasFDerivAt (x := z)).const_mul ((k : ℝ) + 1)⁻¹
      have hd2 : HasFDerivAt (fun w ↦ Real.arctan (p0 w / ((k : ℝ) + 1)))
          ((1 / (1 + (p0 z / ((k : ℝ) + 1)) ^ 2)) • (((k : ℝ) + 1)⁻¹ • p0)) z :=
        (Real.hasDerivAt_arctan _).comp_hasFDerivAt z hd1
      have hd3 := hd2.const_mul ((k : ℝ) + 1)
      rw [hd3.fderiv, smul_smul, smul_smul]; congr 1; field_simp [hk.ne']
    have hφ_bdd (k : ℕ) : ∃ B, ∀ z, |φ k z| ≤ B :=
      ⟨((k : ℝ) + 1) * (Real.pi / 2), fun z ↦ by
        have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        dsimp only [φ]; rw [abs_mul, abs_of_pos hk]
        exact mul_le_mul_of_nonneg_left (abs_le.mpr
          ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩) hk.le⟩
    have hφ_dbdd (k : ℕ) : ∃ B₁, ∀ z, ‖fderiv ℝ (φ k) z‖ ≤ B₁ :=
      ⟨‖p0‖, fun z ↦ by
        rw [hφ_fderiv k z, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        have hinv : (1 + (p0 z / ((k : ℝ) + 1)) ^ 2)⁻¹ ≤ 1 :=
          (inv_le_one₀ (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))).mpr
            (le_add_of_nonneg_right (sq_nonneg _))
        exact (mul_le_mul_of_nonneg_right hinv (norm_nonneg p0)).trans_eq (one_mul _)⟩
    have hgrad_eq (k : ℕ) (m : M) :
        cylindricalGrad C_pr L (φ k) m =
          (1 + (⟪a, m⟫_ℝ / ((k : ℝ) + 1)) ^ 2)⁻¹ • C_pr.energyEmbedding a := by
      refine ext_inner_right ℝ fun δm ↦ ?_
      rw [inner_cylindricalGrad, hφ_fderiv, smul_apply, smul_eq_mul, inner_smul_left,
        RCLike.conj_to_real, hL0 m, hL0 _, real_inner_comm (cmEmbedding C_pr δm) a,
        inner_cmEmbedding_energyEmbedding, real_inner_comm δm]
    have habs_atan (u : ℝ) : |Real.arctan u| ≤ |u| := by
      have hlip : LipschitzWith 1 Real.arctan :=
        lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (Real.hasDerivAt_arctan x).differentiableAt)
          fun x ↦ by
            rw [(Real.hasDerivAt_arctan x).deriv, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one,
              Real.norm_eq_abs, abs_of_pos (by positivity)]
            exact div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg x)) (by positivity)
      simpa [Real.arctan_zero, Real.dist_eq] using hlip.dist_le_mul u 0
    have hval_tend (m : M) : Tendsto (fun k : ℕ ↦ (⟪a, m⟫_ℝ - φ k (L m)) ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ φ k (L m)) atTop (𝓝 ⟪a, m⟫_ℝ) := by
        simp only [φ, hL0 m]
        by_cases hm0 : ⟪a, m⟫_ℝ = 0
        · simp [hm0]
        · have hd := (hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_arctan 0))
          have hseq : Tendsto (fun k : ℕ ↦ ⟪a, m⟫_ℝ / ((k : ℝ) + 1)) atTop (𝓝[≠] 0) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨?_, Eventually.of_forall fun k ↦ div_ne_zero hm0 (by positivity)⟩
            simpa [div_eq_mul_inv] using
              tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
          have hmul := (hd.comp hseq).const_mul ⟪a, m⟫_ℝ
          have hlim_eq : ⟪a, m⟫_ℝ * (1 / (1 + (0 : ℝ) ^ 2)) = ⟪a, m⟫_ℝ := by norm_num
          rw [hlim_eq] at hmul
          refine hmul.congr fun k ↦ ?_
          have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          simp only [Function.comp_apply, zero_add, Real.arctan_zero, sub_zero, smul_eq_mul]
          field_simp [hm0, hk.ne']
      simpa using ((tendsto_const_nhds (x := ⟪a, m⟫_ℝ)).sub h1).pow 2
    have hval_int : Tendsto
        (fun k : ℕ ↦ ∫ m, (⟪a, m⟫_ℝ - φ k (L m)) ^ 2 ∂(priorMeasure C_pr)) atTop (𝓝 0) := by
      have hdom : Integrable (fun m : M ↦ 4 * ⟪a, m⟫_ℝ ^ 2) (priorMeasure C_pr) :=
        (((innerSL ℝ a).comp_memLp'
          (IsGaussian.memLp_two_id (μ := priorMeasure C_pr))).integrable_sq).const_mul 4
      have hcont_v (k : ℕ) : Continuous (fun m : M ↦ (⟪a, m⟫_ℝ - φ k (L m)) ^ 2) :=
        ((continuous_const.inner continuous_id).sub
          ((hφ_smooth k).continuous.comp L.continuous)).pow 2
      have hbound_v (k : ℕ) (m : M) : ‖(⟪a, m⟫_ℝ - φ k (L m)) ^ 2‖ ≤ 4 * ⟪a, m⟫_ℝ ^ 2 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hle : |φ k (L m)| ≤ |⟪a, m⟫_ℝ| := by
          dsimp only [φ]; rw [hL0 m, abs_mul, abs_of_pos hk]
          calc ((k : ℝ) + 1) * |Real.arctan (⟪a, m⟫_ℝ / ((k : ℝ) + 1))|
              ≤ ((k : ℝ) + 1) * |⟪a, m⟫_ℝ / ((k : ℝ) + 1)| :=
                mul_le_mul_of_nonneg_left (habs_atan _) hk.le
            _ = |⟪a, m⟫_ℝ| := by rw [abs_div, abs_of_pos hk, mul_div_cancel₀ _ hk.ne']
        have hab : |⟪a, m⟫_ℝ - φ k (L m)| ≤ 2 * |⟪a, m⟫_ℝ| :=
          (abs_sub _ _).trans (by linarith)
        rw [← sq_abs (⟪a, m⟫_ℝ - φ k (L m))]
        calc |⟪a, m⟫_ℝ - φ k (L m)| ^ 2 ≤ (2 * |⟪a, m⟫_ℝ|) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hab 2
          _ = 4 * ⟪a, m⟫_ℝ ^ 2 := by rw [mul_pow, sq_abs]; ring
      simpa using tendsto_integral_of_dominated_convergence (fun m : M ↦ 4 * ⟪a, m⟫_ℝ ^ 2)
        (fun k ↦ (hcont_v k).aestronglyMeasurable)
        hdom (fun k ↦ ae_of_all _ (hbound_v k)) (ae_of_all _ hval_tend)
    have hgrad_int : Tendsto
        (fun k : ℕ ↦ ∫ m, ‖C_pr.energyEmbedding a - cylindricalGrad C_pr L (φ k) m‖ ^ 2
          ∂(priorMeasure C_pr)) atTop (𝓝 0) := by
      have hpt (k : ℕ) (m : M) :
          ‖C_pr.energyEmbedding a - cylindricalGrad C_pr L (φ k) m‖ ^ 2 =
            (1 - (1 + (⟪a, m⟫_ℝ / ((k : ℝ) + 1)) ^ 2)⁻¹) ^ 2 * ‖C_pr.energyEmbedding a‖ ^ 2 := by
        rw [hgrad_eq k m]
        nth_rw 1 [← one_smul ℝ (C_pr.energyEmbedding a)]
        rw [← sub_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      simp_rw [hpt]
      have hdom : Integrable (fun _ : M ↦ ‖C_pr.energyEmbedding a‖ ^ 2) (priorMeasure C_pr) :=
        integrable_const _
      have htend (m : M) : Tendsto
          (fun k : ℕ ↦ (1 - (1 + (⟪a, m⟫_ℝ / ((k : ℝ) + 1)) ^ 2)⁻¹) ^ 2 *
            ‖C_pr.energyEmbedding a‖ ^ 2) atTop (𝓝 0) := by
        have hq : Tendsto (fun k : ℕ ↦ ⟪a, m⟫_ℝ / ((k : ℝ) + 1)) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using
            tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        have hinv : Tendsto (fun k : ℕ ↦ (1 + (⟪a, m⟫_ℝ / ((k : ℝ) + 1)) ^ 2)⁻¹) atTop (𝓝 1) := by
          have hadd : Tendsto (fun k : ℕ ↦ 1 + (⟪a, m⟫_ℝ / ((k : ℝ) + 1)) ^ 2) atTop (𝓝 1) := by
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hq.pow 2)
          simpa using hadd.inv₀ one_ne_zero
        simpa using
          (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).pow 2).mul_const
            (‖C_pr.energyEmbedding a‖ ^ 2)
      have hcont (k : ℕ) : Continuous (fun m : M ↦
          (1 - (1 + (⟪a, m⟫_ℝ / ((k : ℝ) + 1)) ^ 2)⁻¹) ^ 2 * ‖C_pr.energyEmbedding a‖ ^ 2) :=
        ((continuous_const.sub ((continuous_const.add
          (((continuous_const.inner continuous_id).div_const _).pow 2)).inv₀
            fun _ ↦ (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)).ne')).pow 2).mul
          continuous_const
      have hbound_g (k : ℕ) (m : M) :
          ‖(1 - (1 + (⟪a, m⟫_ℝ / ((k : ℝ) + 1)) ^ 2)⁻¹) ^ 2 * ‖C_pr.energyEmbedding a‖ ^ 2‖ ≤
            ‖C_pr.energyEmbedding a‖ ^ 2 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        have h0 : (0 : ℝ) ≤ (1 + (⟪a, m⟫_ℝ / ((k : ℝ) + 1)) ^ 2)⁻¹ := by positivity
        have h1 : (1 + (⟪a, m⟫_ℝ / ((k : ℝ) + 1)) ^ 2)⁻¹ ≤ 1 :=
          (inv_le_one₀ (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))).mpr
            (le_add_of_nonneg_right (sq_nonneg _))
        have hsq : (1 - (1 + (⟪a, m⟫_ℝ / ((k : ℝ) + 1)) ^ 2)⁻¹) ^ 2 ≤ 1 := by nlinarith
        exact (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)).trans_eq (one_mul _)
      simpa using tendsto_integral_of_dominated_convergence
        (fun _ : M ↦ ‖C_pr.energyEmbedding a‖ ^ 2) (fun k ↦ (hcont k).aestronglyMeasurable)
        hdom (fun k ↦ ae_of_all _ (hbound_g k)) (ae_of_all _ htend)
    obtain ⟨k, hk1, hk2⟩ := ((hval_int.eventually (gt_mem_nhds (sq_pos_of_pos hε))).and
      (hgrad_int.eventually (gt_mem_nhds (sq_pos_of_pos hε)))).exists
    exact ⟨1, L, φ k, hφ_smooth k, hφ_bdd k, hφ_dbdd k, hk1, hk2⟩

/-- Vector-valued Bogachev Gaussian Sobolev space membership `T ∈ H¹_μ(M; Y)` with stochastic
derivative `DT : M → CMParamSpace C_pr →L[ℝ] Y_obs`. -/
structure MemGaussianH1 {d_y : ℕ} [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    (C_pr : M →L[ℝ] M)
    (C_n_inv : EuclideanSpace ℝ (Fin d_y) →L[ℝ] EuclideanSpace ℝ (Fin d_y))
    (T : M → EuclideanSpace ℝ (Fin d_y))
    (DT : M → CMParamSpace C_pr →L[ℝ] EuclideanSpace ℝ (Fin d_y)) : Prop where
  /-- Stochastic Gâteaux differentiability of `T` with derivative `DT`. -/
  hasStochDeriv : HasStochasticDeriv (priorMeasure C_pr) C_pr C_n_inv T DT
  /-- Every observable-weighted scalar coordinate `m ↦ ⟪v, C_n⁻¹ T(m)⟫` lies in scalar `H¹_μ`. -/
  coord_mem : ∀ v : EuclideanSpace ℝ (Fin d_y),
    MemGaussianH1Scalar C_pr (fun m ↦ obsWeightedInner C_n_inv v (T m))
      (fun m ↦ stochasticAdjoint C_pr C_n_inv (DT m) v)

private lemma memLp_finset_sum_local {α ι E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {p : ℝ≥0∞} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, MemLp (f i) p μ) : MemLp (fun x ↦ ∑ i ∈ s, f i x) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- For positive invertible `C_n_inv`, `MemGaussianH1` implies `MemLp T 2 (priorMeasure C_pr)`. -/
theorem MemGaussianH1.memLp_val {d_y : ℕ} [SecondCountableTopology M] [MeasurableSpace M]
    [BorelSpace M] {C_pr : M →L[ℝ] M}
    {C_n_inv : EuclideanSpace ℝ (Fin d_y) →L[ℝ] EuclideanSpace ℝ (Fin d_y)}
    (hCn : C_n_inv.IsPositive) (hInv : IsUnit C_n_inv)
    {T : M → EuclideanSpace ℝ (Fin d_y)}
    {DT : M → CMParamSpace C_pr →L[ℝ] EuclideanSpace ℝ (Fin d_y)}
    (hT : MemGaussianH1 C_pr C_n_inv T DT) :
    MemLp T 2 (priorMeasure C_pr) := by
  obtain ⟨v, hv⟩ := exists_obsOrthonormalBasis hCn hInv
  let e := sqrtOrthonormalBasis hCn hv
  have hSu := isUnit_cfcSqrt hCn hInv
  let Sinv : EuclideanSpace ℝ (Fin d_y) →L[ℝ] EuclideanSpace ℝ (Fin d_y) :=
    (hSu.unit⁻¹ : (EuclideanSpace ℝ (Fin d_y) →L[ℝ] EuclideanSpace ℝ (Fin d_y))ˣ)
  have hS_left : Sinv ∘L CFC.sqrt C_n_inv = 1 := by
    rw [← ContinuousLinearMap.mul_def]; exact hSu.val_inv_mul
  have hT_eq : T = fun m ↦ ∑ j : Fin d_y, obsWeightedInner C_n_inv (v j) (T m) • v j := by
    funext m
    have h1 := (e.sum_repr' (CFC.sqrt C_n_inv (T m))).symm
    have h2 := congrArg Sinv h1
    rw [← ContinuousLinearMap.comp_apply Sinv, hS_left, one_apply_eq_self, map_sum] at h2
    refine h2.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [map_smul, sqrtOrthonormalBasis_apply hCn hv j, ← ContinuousLinearMap.comp_apply Sinv,
      hS_left, one_apply_eq_self, ← ContinuousLinearMap.adjoint_inner_right,
      adjoint_cfcSqrt, ← ContinuousLinearMap.comp_apply, cfcSqrt_comp_cfcSqrt hCn,
      obsWeightedInner_apply]
  rw [hT_eq]
  exact memLp_finset_sum_local Finset.univ fun j _ ↦
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (v j)).comp_memLp' (hT.coord_mem (v j)).memLp_val

/-- For positive invertible `C_n_inv`, `MemGaussianH1` implies integrability of
`m ↦ obsHSNormSq C_pr C_n_inv (DT m)`. -/
theorem MemGaussianH1.integrable_obsHSNormSq {d_y : ℕ} [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M] {C_pr : M →L[ℝ] M}
    {C_n_inv : EuclideanSpace ℝ (Fin d_y) →L[ℝ] EuclideanSpace ℝ (Fin d_y)}
    (hCn : C_n_inv.IsPositive) (hInv : IsUnit C_n_inv)
    {T : M → EuclideanSpace ℝ (Fin d_y)}
    {DT : M → CMParamSpace C_pr →L[ℝ] EuclideanSpace ℝ (Fin d_y)}
    (hT : MemGaussianH1 C_pr C_n_inv T DT) :
    Integrable (fun m ↦ obsHSNormSq C_pr C_n_inv (DT m)) (priorMeasure C_pr) := by
  obtain ⟨v, hv⟩ := exists_obsOrthonormalBasis hCn hInv
  simp_rw [obsHSNormSq_eq_sum_yONB C_pr hCn _ hv]
  exact integrable_finsetSum _ fun j _ ↦ (hT.coord_mem (v j)).memLp_deriv.norm.integrable_sq

end CylindricalAndSobolev

/-! ### Part 3: Gaussian Logarithmic Sobolev and Poincaré Inequalities -/

section FunctionalInequalities

variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

private lemma sq_mul_log_sq_eq (x : ℝ) :
    x ^ 2 * Real.log (x ^ 2) = 2 * (x ^ 2 * Real.log |x|) := by
  rw [← sq_abs x, Real.log_pow]; ring

private lemma sq_mul_log_abs_add_const_nonneg (t : ℝ) :
    0 ≤ t ^ 2 * Real.log |t| + (2 * Real.exp 1)⁻¹ := by
  by_cases ht : t = 0
  · subst ht; rw [zero_pow two_ne_zero, zero_mul, zero_add]; positivity
  · have hpos : 0 < Real.exp 1 * t ^ 2 := mul_pos (Real.exp_pos 1) (sq_pos_of_ne_zero ht)
    have h1 := Real.self_sub_one_le_mul_log hpos.le
    rw [Real.log_mul (Real.exp_pos 1).ne' (sq_pos_of_ne_zero ht).ne', Real.log_exp] at h1
    have hr : Real.exp 1 * t ^ 2 * (1 + Real.log (t ^ 2)) =
        Real.exp 1 * t ^ 2 + Real.exp 1 * (t ^ 2 * Real.log (t ^ 2)) := by ring
    rw [hr, sq_mul_log_sq_eq t] at h1
    have h2 : -1 ≤ 2 * Real.exp 1 * (t ^ 2 * Real.log |t|) := by linarith
    have he : 0 < 2 * Real.exp 1 := by positivity
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr he.le)
    rw [mul_neg_one, ← mul_assoc, inv_mul_cancel₀ he.ne', one_mul] at h3
    linarith

private lemma integral_cylindrical_eq_stdGaussian {C_pr : M →L[ℝ] M} (hPos : C_pr.IsPositive)
    (htc : C_pr ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {n : ℕ} (L : M →L[ℝ] EuclideanSpace ℝ (Fin n)) {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : Continuous ψ) :
    ∫ m, ψ (L m) ∂(priorMeasure C_pr) =
      ∫ z, ψ (CFC.sqrt (L ∘L C_pr ∘L ContinuousLinearMap.adjoint L) z)
        ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  set A := CFC.sqrt (L ∘L C_pr ∘L ContinuousLinearMap.adjoint L)
  rw [← integral_map L.continuous.measurable.aemeasurable hψ.aestronglyMeasurable,
    map_priorMeasure_eq_map_stdGaussian hPos htc L,
    integral_map A.continuous.measurable.aemeasurable hψ.aestronglyMeasurable]

private lemma cylindrical_pullback_grad_data {C_pr : M →L[ℝ] M} (hPos : C_pr.IsPositive)
    (htc : C_pr ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {n : ℕ} (L : M →L[ℝ] EuclideanSpace ℝ (Fin n)) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hB₁ : ∃ B₁, ∀ z, ‖fderiv ℝ φ z‖ ≤ B₁) :
    let A := CFC.sqrt (L ∘L C_pr ∘L ContinuousLinearMap.adjoint L)
    let g : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ φ (A z)
    MemLp (fun z ↦ ‖fderiv ℝ g z‖) 2
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) ∧
      ∫ m, ‖cylindricalGrad C_pr L φ m‖ ^ 2 ∂(priorMeasure C_pr) =
        ∫ z, ‖fderiv ℝ g z‖ ^ 2 ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨B₁, hB₁⟩ := hB₁
  set Q := L ∘L C_pr ∘L ContinuousLinearMap.adjoint L
  set A := CFC.sqrt Q
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ φ (A z)
  have hg : ContDiff ℝ ∞ g := hφ.comp A.contDiff
  have hg_fderiv (z : EuclideanSpace ℝ (Fin n)) :
      ‖fderiv ℝ g z‖ =
        ‖A ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ φ (A z)))‖ :=
    norm_fderiv_comp_sqrt_eq (isSelfAdjoint_cfcSqrt Q) (hφ.differentiable (by simp) (A z))
  refine ⟨?_, ?_⟩
  · refine MemLp.of_bound ((hg.continuous_fderiv (by simp)).norm).aestronglyMeasurable
      (‖A‖ * B₁) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), hg_fderiv z]
    refine (A.le_opNorm _).trans ?_
    rw [(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.norm_map]
    exact mul_le_mul_of_nonneg_left (hB₁ (A z)) (norm_nonneg A)
  · have hC : 0 ≤ C_pr := ContinuousLinearMap.nonneg_iff_isPositive.mpr hPos
    let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
      ‖A ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ φ y))‖ ^ 2
    have hψ_cont : Continuous ψ :=
      ((A.continuous.comp
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
          (hφ.continuous_fderiv (by simp)))).norm).pow 2
    have hlhs : (fun m ↦ ‖cylindricalGrad C_pr L φ m‖ ^ 2) = fun m ↦ ψ (L m) :=
      funext fun m ↦ norm_sq_cylindricalGrad_eq hC L φ m
    have hrhs : (fun z ↦ ‖fderiv ℝ g z‖ ^ 2) = fun z ↦ ψ (A z) :=
      funext fun z ↦ by rw [hg_fderiv z]
    rw [hlhs, hrhs]; exact integral_cylindrical_eq_stdGaussian hPos htc L hψ_cont

/-- Logarithmic Sobolev inequality for bounded smooth cylindrical functions with bounded
derivative. -/
theorem cylindrical_logSobolev {C_pr : M →L[ℝ] M} (hPos : C_pr.IsPositive)
    (htc : C_pr ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {n : ℕ} (L : M →L[ℝ] EuclideanSpace ℝ (Fin n)) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hB : ∃ B, ∀ z, |φ z| ≤ B) (hB₁ : ∃ B₁, ∀ z, ‖fderiv ℝ φ z‖ ≤ B₁) :
    ∫ m, φ (L m) ^ 2 * Real.log |φ (L m)| ∂(priorMeasure C_pr) ≤
      ∫ m, ‖cylindricalGrad C_pr L φ m‖ ^ 2 ∂(priorMeasure C_pr) +
        (1 / 2 : ℝ) * (∫ m, φ (L m) ^ 2 ∂(priorMeasure C_pr)) *
          Real.log (∫ m, φ (L m) ^ 2 ∂(priorMeasure C_pr)) := by
  obtain ⟨B, hB⟩ := hB
  set A := CFC.sqrt (L ∘L C_pr ∘L ContinuousLinearMap.adjoint L)
  let γ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ φ (A z)
  have hg : ContDiff ℝ ∞ g := hφ.comp A.contDiff
  obtain ⟨hgd, h3⟩ := cylindrical_pullback_grad_data hPos htc L hφ hB₁
  have hg2 : Integrable (fun z ↦ g z ^ 2) γ :=
    Integrable.of_bound (hg.continuous.pow 2).aestronglyMeasurable (B ^ 2) (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB (A z)) 2)
  have hg2log : Integrable (fun z ↦ g z ^ 2 * Real.log (g z ^ 2)) γ := by
    obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := B ^ 2)).exists_bound_of_continuousOn
      Real.continuous_mul_log.continuousOn
    refine Integrable.of_bound
      (Real.continuous_mul_log.comp (hg.continuous.pow 2)).aestronglyMeasurable K
      (ae_of_all _ fun z ↦ hK _ ⟨sq_nonneg _, by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB (A z)) 2⟩)
  have hlsi := (ProbabilityTheory.logSobolevInequality_stdGaussian
    (EuclideanSpace ℝ (Fin n))).apply g hg hgd hg2 hg2log
  rw [Measure.entropy_def, mul_one] at hlsi
  have h1 : ∫ m, φ (L m) ^ 2 ∂(priorMeasure C_pr) = ∫ z, g z ^ 2 ∂γ :=
    integral_cylindrical_eq_stdGaussian hPos htc L (hφ.continuous.pow 2)
  have h2 : ∫ m, φ (L m) ^ 2 * Real.log |φ (L m)| ∂(priorMeasure C_pr) =
      ∫ z, g z ^ 2 * Real.log |g z| ∂γ := by
    have hcont : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦ φ y ^ 2 * Real.log |φ y| := by
      have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ φ y ^ 2 * Real.log |φ y|) =
          fun y ↦ (1 / 2 : ℝ) * (φ y ^ 2 * Real.log (φ y ^ 2)) :=
        funext fun y ↦ by rw [sq_mul_log_sq_eq]; ring
      rw [heq]; exact continuous_const.mul (Real.continuous_mul_log.comp (hφ.continuous.pow 2))
    exact integral_cylindrical_eq_stdGaussian hPos htc L hcont
  have hlog2 : ∫ z, g z ^ 2 * Real.log (g z ^ 2) ∂γ = 2 * ∫ z, g z ^ 2 * Real.log |g z| ∂γ := by
    simp_rw [sq_mul_log_sq_eq, integral_const_mul]
  rw [h1, h2, h3]; linarith

/-- Gaussian Poincaré inequality for bounded smooth cylindrical functions with bounded
derivative. -/
theorem cylindrical_poincare {C_pr : M →L[ℝ] M} (hPos : C_pr.IsPositive)
    (htc : C_pr ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {n : ℕ} (L : M →L[ℝ] EuclideanSpace ℝ (Fin n)) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hB : ∃ B, ∀ z, |φ z| ≤ B) (hB₁ : ∃ B₁, ∀ z, ‖fderiv ℝ φ z‖ ≤ B₁) :
    ∫ m, (φ (L m) - ∫ x, φ (L x) ∂(priorMeasure C_pr)) ^ 2 ∂(priorMeasure C_pr) ≤
      ∫ m, ‖cylindricalGrad C_pr L φ m‖ ^ 2 ∂(priorMeasure C_pr) := by
  obtain ⟨B, hB⟩ := hB
  set A := CFC.sqrt (L ∘L C_pr ∘L ContinuousLinearMap.adjoint L)
  let γ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ φ (A z)
  have hg : ContDiff ℝ ∞ g := hφ.comp A.contDiff
  obtain ⟨hgd, hgrad⟩ := cylindrical_pullback_grad_data hPos htc L hφ hB₁
  have hg_lp : MemLp g 2 γ := MemLp.of_bound hg.continuous.aestronglyMeasurable B
    (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using hB (A z))
  have hpoin := (TauCeti.Probability.poincareInequality_stdGaussian
    (EuclideanSpace ℝ (Fin n))).apply g hg hg_lp hgd
  rw [variance_eq_integral hg.continuous.aemeasurable, one_mul] at hpoin
  have hmean : ∫ x, φ (L x) ∂(priorMeasure C_pr) = ∫ z, g z ∂γ :=
    integral_cylindrical_eq_stdGaussian hPos htc L hφ.continuous
  have hvar : ∫ m, (φ (L m) - ∫ x, φ (L x) ∂(priorMeasure C_pr)) ^ 2 ∂(priorMeasure C_pr) =
      ∫ z, (g z - ∫ w, g w ∂γ) ^ 2 ∂γ := by
    rw [hmean]
    exact integral_cylindrical_eq_stdGaussian hPos htc L
      ((hφ.continuous.sub continuous_const).pow 2)
  rw [hvar, hgrad]; exact hpoin

private lemma memGaussianH1Scalar_exists_approx {C_pr : M →L[ℝ] M} (hPos : C_pr.IsPositive)
    (htc : C_pr ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {S : M → ℝ} {DS : M → CMParamSpace C_pr} (hS : MemGaussianH1Scalar C_pr S DS) :
    ∃ (f : ℕ → M → ℝ) (Df : ℕ → M → CMParamSpace C_pr),
      (∀ k, MemGaussianH1Scalar C_pr (f k) (Df k)) ∧
      (∀ k, Continuous (f k) ∧ ∃ B, ∀ m, |f k m| ≤ B) ∧
      (∀ k, ∫ m, (S m - f k m) ^ 2 ∂(priorMeasure C_pr) ≤ ((2 : ℝ)⁻¹ ^ (k + 1)) ^ 2) ∧
      Tendsto (fun k ↦ ∫ m, f k m ^ 2 ∂(priorMeasure C_pr)) atTop
        (𝓝 (∫ m, S m ^ 2 ∂(priorMeasure C_pr))) ∧
      Tendsto (fun k ↦ ∫ m, ‖Df k m‖ ^ 2 ∂(priorMeasure C_pr)) atTop
        (𝓝 (∫ m, ‖DS m‖ ^ 2 ∂(priorMeasure C_pr))) ∧
      (∀ k, ∫ m, f k m ^ 2 * Real.log |f k m| ∂(priorMeasure C_pr) ≤
        ∫ m, ‖Df k m‖ ^ 2 ∂(priorMeasure C_pr) +
          (1 / 2 : ℝ) * (∫ m, f k m ^ 2 ∂(priorMeasure C_pr)) *
            Real.log (∫ m, f k m ^ 2 ∂(priorMeasure C_pr))) ∧
      (∀ k, ∫ m, (f k m - ∫ x, f k x ∂(priorMeasure C_pr)) ^ 2 ∂(priorMeasure C_pr) ≤
        ∫ m, ‖Df k m‖ ^ 2 ∂(priorMeasure C_pr)) := by
  let μ := priorMeasure C_pr
  let eps : ℕ → ℝ := fun k ↦ ((2 : ℝ)⁻¹) ^ (k + 1)
  have heps_nn (k : ℕ) : 0 ≤ eps k := by dsimp [eps]; positivity
  have hchoose (k : ℕ) := hS.approx_cyl (eps k) (by dsimp [eps]; positivity)
  let n_k : ℕ → ℕ := fun k ↦ (hchoose k).choose
  let L_k : ∀ k, M →L[ℝ] EuclideanSpace ℝ (Fin (n_k k)) := fun k ↦ (hchoose k).choose_spec.choose
  let φ_k : ∀ k, EuclideanSpace ℝ (Fin (n_k k)) → ℝ :=
    fun k ↦ (hchoose k).choose_spec.choose_spec.choose
  have hspec (k : ℕ) := (hchoose k).choose_spec.choose_spec.choose_spec
  let f : ℕ → M → ℝ := fun k m ↦ φ_k k (L_k k m)
  let Df : ℕ → M → CMParamSpace C_pr := fun k ↦ cylindricalGrad C_pr (L_k k) (φ_k k)
  have hf_mem (k : ℕ) : MemGaussianH1Scalar C_pr (f k) (Df k) :=
    memGaussianH1Scalar_of_cylindrical C_pr (L_k k) (hspec k).1 (hspec k).2.1 (hspec k).2.2.1
  have hdiff_val (k : ℕ) : ∫ m, (S m - f k m) ^ 2 ∂μ ≤ eps k ^ 2 := (hspec k).2.2.2.1.le
  have hdiff_grad (k : ℕ) : ∫ m, ‖DS m - Df k m‖ ^ 2 ∂μ ≤ eps k ^ 2 := (hspec k).2.2.2.2.le
  have heps_lim : Tendsto eps atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  refine ⟨f, Df, hf_mem, fun k ↦ ⟨(hspec k).1.continuous.comp (L_k k).continuous,
      let ⟨B, hB⟩ := (hspec k).2.1; ⟨B, fun m ↦ hB (L_k k m)⟩⟩,
    hdiff_val, ?_, ?_,
    fun k ↦ cylindrical_logSobolev hPos htc (L_k k) (hspec k).1 (hspec k).2.1 (hspec k).2.2.1,
    fun k ↦ cylindrical_poincare hPos htc (L_k k) (hspec k).1 (hspec k).2.1 (hspec k).2.2.1⟩
  · simpa [Real.norm_eq_abs, sq_abs] using tendsto_integral_norm_sq_of_approx heps_nn heps_lim
      hS.memLp_val (fun k ↦ (hf_mem k).memLp_val)
      (fun k ↦ by simpa [Real.norm_eq_abs, sq_abs] using hdiff_val k)
  · exact tendsto_integral_norm_sq_of_approx heps_nn heps_lim hS.memLp_deriv
      (fun k ↦ (hf_mem k).memLp_deriv) hdiff_grad

/-- **Gaussian Logarithmic Sobolev Inequality (`thm:log-sobolev`, repaired Bogachev 5.5.1)**:
for positive trace-class `C_pr` and `S ∈ H¹_μ(M; ℝ)` with gradient `DS`, `S^2 * log |S|` is
`priorMeasure C_pr`-integrable and satisfies
`E[S^2 log |S|] ≤ E[‖DS‖²] + (1 / 2) E[S^2] log (E[S^2])`. -/
theorem gaussian_logSobolev {C_pr : M →L[ℝ] M} (hPos : C_pr.IsPositive)
    (htc : C_pr ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {S : M → ℝ} {DS : M → CMParamSpace C_pr} (hS : MemGaussianH1Scalar C_pr S DS) :
    Integrable (fun m ↦ S m ^ 2 * Real.log |S m|) (priorMeasure C_pr) ∧
      ∫ m, S m ^ 2 * Real.log |S m| ∂(priorMeasure C_pr) ≤
        ∫ m, ‖DS m‖ ^ 2 ∂(priorMeasure C_pr) +
          (1 / 2 : ℝ) * (∫ m, S m ^ 2 ∂(priorMeasure C_pr)) *
            Real.log (∫ m, S m ^ 2 ∂(priorMeasure C_pr)) := by
  set μ := priorMeasure C_pr
  let eps : ℕ → ℝ := fun k ↦ ((2 : ℝ)⁻¹) ^ (k + 1)
  obtain ⟨f, Df, hf_mem, hf_cb, hdiff_val, hval_sq_lim, hgrad_sq_lim, hlsi, _⟩ :=
    memGaussianH1Scalar_exists_approx hPos htc hS
  have hae_lim : ∀ᵐ m ∂μ, Tendsto (fun k ↦ f k m) atTop (𝓝 (S m)) := by
    have hmeas (k : ℕ) : AEMeasurable (fun m ↦ ENNReal.ofReal ((S m - f k m) ^ 2)) μ :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        (((hS.memLp_val.aestronglyMeasurable.sub
          (hf_mem k).memLp_val.aestronglyMeasurable).aemeasurable).pow_const 2)
    have hlint : ∫⁻ m, ∑' k : ℕ, ENNReal.ofReal ((S m - f k m) ^ 2) ∂μ < ⊤ := by
      rw [lintegral_tsum hmeas]
      have hterm (k : ℕ) : ∫⁻ m, ENNReal.ofReal ((S m - f k m) ^ 2) ∂μ ≤
          ENNReal.ofReal (eps k ^ 2) := by
        have hsq : Integrable (fun m ↦ (S m - f k m) ^ 2) μ :=
          (hS.memLp_val.sub (hf_mem k).memLp_val).integrable_sq
        rw [← ofReal_integral_eq_lintegral_ofReal hsq (ae_of_all _ fun _ ↦ sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hdiff_val k)
      refine (tsum_le_tsum hterm).trans_lt ?_
      have hsum : Summable (fun k : ℕ ↦ eps k ^ 2) :=
        ((summable_geometric_of_lt_one (r := (4 : ℝ)⁻¹) (by norm_num) (by norm_num)).mul_left
          (4 : ℝ)⁻¹).congr fun k ↦ by
            dsimp [eps]; rw [← pow_mul, mul_comm (k + 1) 2, pow_mul, pow_succ']; norm_num
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum]; exact ENNReal.ofReal_lt_top
    have hae_fin : ∀ᵐ m ∂μ, ∑' k : ℕ, ENNReal.ofReal ((S m - f k m) ^ 2) < ⊤ :=
      ae_lt_top' (AEMeasurable.tsum hmeas) hlint.ne
    filter_upwards [hae_fin] with m hm
    have hsum_m : Summable (fun k : ℕ ↦ (S m - f k m) ^ 2) := by
      refine summable_of_sum_range_le (fun _ ↦ sq_nonneg _)
        (c := (∑' k : ℕ, ENNReal.ofReal ((S m - f k m) ^ 2)).toReal) fun N ↦ ?_
      rw [← ENNReal.ofReal_le_iff_le_toReal hm.ne,
        ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
      exact sum_le_tsum (Finset.range N)
    have hsqrt : Tendsto (fun k ↦ Real.sqrt ((S m - f k m) ^ 2)) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero] using hsum_m.tendsto_atTop_zero.sqrt
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact hsqrt.congr fun k ↦ by rw [Real.sqrt_sq_eq_abs, Real.norm_eq_abs, abs_sub_comm]
  let c₀ : ℝ := (2 * Real.exp 1)⁻¹
  let ψ : ℝ → ℝ := fun t ↦ t ^ 2 * Real.log |t| + c₀
  have hψ_cont : Continuous ψ := by
    have heq : ψ = fun t ↦ (1 / 2 : ℝ) * (t ^ 2 * Real.log (t ^ 2)) + c₀ :=
      funext fun t ↦ by dsimp [ψ]; rw [sq_mul_log_sq_eq]; ring
    rw [heq]
    exact (continuous_const.mul (Real.continuous_mul_log.comp (continuous_id.pow 2))).add
      continuous_const
  have hψ_nn (t : ℝ) : 0 ≤ ψ t := sq_mul_log_abs_add_const_nonneg t
  let Rseq : ℕ → ℝ := fun k ↦ (∫ m, ‖Df k m‖ ^ 2 ∂μ) +
    (1 / 2 : ℝ) * (∫ m, f k m ^ 2 ∂μ) * Real.log (∫ m, f k m ^ 2 ∂μ) + c₀
  let Rlim : ℝ := (∫ m, ‖DS m‖ ^ 2 ∂μ) +
    (1 / 2 : ℝ) * (∫ m, S m ^ 2 ∂μ) * Real.log (∫ m, S m ^ 2 ∂μ) + c₀
  have hR_lim : Tendsto Rseq atTop (𝓝 Rlim) := by
    have hmul := (Real.continuous_mul_log.continuousAt.tendsto.comp hval_sq_lim).const_mul
      (1 / 2 : ℝ)
    simpa [Rseq, Rlim, mul_assoc] using (hgrad_sq_lim.add hmul).add_const c₀
  have hψ_int_fk (k : ℕ) : Integrable (fun m ↦ ψ (f k m)) μ := by
    obtain ⟨B, hB⟩ := (hf_cb k).2
    obtain ⟨K, hK⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn
      hψ_cont.continuousOn
    exact Integrable.of_bound (hψ_cont.comp (hf_cb k).1).aestronglyMeasurable K
      (ae_of_all _ fun m ↦ hK _ (abs_le.mp (hB m)))
  have hle_Rseq (k : ℕ) : ∫ m, ψ (f k m) ∂μ ≤ Rseq k := by
    have h1 : Integrable (fun m ↦ f k m ^ 2 * Real.log |f k m|) μ :=
      ((hψ_int_fk k).sub (integrable_const c₀)).congr (ae_of_all _ fun m ↦ by dsimp [ψ]; ring)
    have hadd : ∫ m, ψ (f k m) ∂μ = (∫ m, f k m ^ 2 * Real.log |f k m| ∂μ) + c₀ := by
      simpa only [integral_const, probReal_univ, one_smul] using
        integral_add h1 (integrable_const c₀)
    have hlk := hlsi k
    rw [hadd]; dsimp only [Rseq]; linarith
  have hfatou : ∫⁻ m, ENNReal.ofReal (ψ (S m)) ∂μ ≤ ENNReal.ofReal Rlim := by
    have hlim_ae : ∀ᵐ m ∂μ, Tendsto (fun k ↦ ENNReal.ofReal (ψ (f k m))) atTop
        (𝓝 (ENNReal.ofReal (ψ (S m)))) :=
      hae_lim.mono fun m hm ↦ ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((hψ_cont.tendsto (S m)).comp hm)
    calc ∫⁻ m, ENNReal.ofReal (ψ (S m)) ∂μ
        = ∫⁻ m, liminf (fun k ↦ ENNReal.ofReal (ψ (f k m))) atTop ∂μ :=
          lintegral_congr_ae (hlim_ae.mono fun m hm ↦ hm.liminf_eq.symm)
      _ ≤ liminf (fun k ↦ ∫⁻ m, ENNReal.ofReal (ψ (f k m)) ∂μ) atTop :=
          lintegral_liminf_le' fun k ↦
            (ENNReal.continuous_ofReal.comp (hψ_cont.comp (hf_cb k).1)).aemeasurable
      _ ≤ liminf (fun k ↦ ENNReal.ofReal (Rseq k)) atTop :=
          liminf_le_liminf (Eventually.of_forall fun k ↦ by
            rw [← ofReal_integral_eq_lintegral_ofReal (hψ_int_fk k) (ae_of_all _ fun _ ↦ hψ_nn _)]
            exact ENNReal.ofReal_le_ofReal (hle_Rseq k))
            (by isBoundedDefault) (by isBoundedDefault)
      _ = ENNReal.ofReal Rlim :=
          (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hR_lim).liminf_eq
  have hψ_int_S : Integrable (fun m ↦ ψ (S m)) μ := by
    refine ⟨hψ_cont.comp_aestronglyMeasurable hS.memLp_val.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun m ↦ ‖ψ (S m)‖ₑ) = fun m ↦ ENNReal.ofReal (ψ (S m)) := by
      ext m; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hψ_nn _)]
    rw [heq]; exact hfatou.trans_lt ENNReal.ofReal_lt_top
  have hint_log : Integrable (fun m ↦ S m ^ 2 * Real.log |S m|) μ :=
    (hψ_int_S.sub (integrable_const c₀)).congr (ae_of_all _ fun m ↦ by dsimp [ψ]; ring)
  refine ⟨hint_log, ?_⟩
  have hRlim_nn : 0 ≤ Rlim :=
    ge_of_tendsto' hR_lim fun k ↦ (integral_nonneg fun m ↦ hψ_nn _).trans (hle_Rseq k)
  have hle_ψ : ∫ m, ψ (S m) ∂μ ≤ Rlim := by
    rw [← ENNReal.ofReal_le_ofReal_iff hRlim_nn,
      ofReal_integral_eq_lintegral_ofReal hψ_int_S (ae_of_all _ fun m ↦ hψ_nn _)]
    exact hfatou
  have hadd_S : ∫ m, ψ (S m) ∂μ = (∫ m, S m ^ 2 * Real.log |S m| ∂μ) + c₀ := by
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_add hint_log (integrable_const c₀)
  rw [hadd_S] at hle_ψ; dsimp only [Rlim] at hle_ψ; linarith

/-- **Scalar Gaussian Poincaré Inequality (Bogachev 5.5.6)**: for positive trace-class `C_pr` and
`S ∈ H¹_μ(M; ℝ)` with gradient `DS`, `Var_μ(S) ≤ E[‖DS‖²]`. -/
theorem gaussian_poincare_scalar {C_pr : M →L[ℝ] M} (hPos : C_pr.IsPositive)
    (htc : C_pr ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {S : M → ℝ} {DS : M → CMParamSpace C_pr} (hS : MemGaussianH1Scalar C_pr S DS) :
    ∫ m, (S m - ∫ x, S x ∂(priorMeasure C_pr)) ^ 2 ∂(priorMeasure C_pr) ≤
      ∫ m, ‖DS m‖ ^ 2 ∂(priorMeasure C_pr) := by
  set μ := priorMeasure C_pr
  let eps : ℕ → ℝ := fun k ↦ ((2 : ℝ)⁻¹) ^ (k + 1)
  have heps_nn (k : ℕ) : 0 ≤ eps k := by dsimp [eps]; positivity
  have heps_lim : Tendsto eps atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  obtain ⟨f, Df, hf_mem, _, hdiff_val, hval_sq_lim, hgrad_sq_lim, _, hpoin⟩ :=
    memGaussianH1Scalar_exists_approx hPos htc hS
  have hmean_lim : Tendsto (fun k ↦ ∫ m, f k m ∂μ) atTop (𝓝 (∫ m, S m ∂μ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds heps_lim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun k ↦ ?_)
    rw [Real.norm_eq_abs, abs_sub_comm, ← integral_sub (hS.memLp_val.integrable one_le_two)
      ((hf_mem k).memLp_val.integrable one_le_two)]
    refine abs_integral_le_integral_abs.trans (le_of_sq_le_sq ?_ (heps_nn k))
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
      (hS.memLp_val.sub (hf_mem k).memLp_val).norm (memLp_const (1 : ℝ))
    have hsq : (∫ m, |S m - f k m| ∂μ) ^ 2 ≤ ∫ m, (S m - f k m) ^ 2 ∂μ := by
      simpa [Real.norm_eq_abs, sq_abs] using hcs
    exact hsq.trans (hdiff_val k)
  have hvar_eq (u : M → ℝ) (hu : MemLp u 2 μ) :
      ∫ m, (u m - ∫ x, u x ∂μ) ^ 2 ∂μ = (∫ m, u m ^ 2 ∂μ) - (∫ x, u x ∂μ) ^ 2 := by
    set c := ∫ x, u x ∂μ
    have hexp : (fun m ↦ (u m - c) ^ 2) = fun m ↦ u m ^ 2 + (-2 * c) * u m + c ^ 2 :=
      funext fun m ↦ by ring
    rw [hexp, integral_add (f := fun m ↦ u m ^ 2 + (-2 * c) * u m)
        (hu.integrable_sq.add ((hu.integrable one_le_two).const_mul _)) (integrable_const _),
      integral_add (f := fun m ↦ u m ^ 2) hu.integrable_sq
        ((hu.integrable one_le_two).const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    change (∫ m, u m ^ 2 ∂μ) + (-2 * c) * c + c ^ 2 = (∫ m, u m ^ 2 ∂μ) - c ^ 2; ring
  have hvar_lim : Tendsto (fun k ↦ ∫ m, (f k m - ∫ x, f k x ∂μ) ^ 2 ∂μ) atTop
      (𝓝 (∫ m, (S m - ∫ x, S x ∂μ) ^ 2 ∂μ)) := by
    simp_rw [hvar_eq _ (hf_mem _).memLp_val, hvar_eq _ hS.memLp_val]
    exact hval_sq_lim.sub (hmean_lim.pow 2)
  exact le_of_tendsto_of_tendsto hvar_lim hgrad_sq_lim (Eventually.of_forall hpoin)

/-- **Vector-valued Gaussian Poincaré Inequality (`thm:poincare`, Bogachev 5.5.6)**:
for positive trace-class `C_pr`, positive invertible `C_n_inv`, and `T ∈ H¹_μ(M; Y)` with
stochastic derivative `DT`, `‖T - E[T]‖²_{L²_μ(M; Y)} ≤ ‖DT‖²_{L²_μ(M; HS(H_μ, Y))}`. -/
theorem gaussian_poincare {d_y : ℕ} {C_pr : M →L[ℝ] M} (hPos : C_pr.IsPositive)
    (htc : C_pr ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {C_n_inv : EuclideanSpace ℝ (Fin d_y) →L[ℝ] EuclideanSpace ℝ (Fin d_y)}
    (hCn : C_n_inv.IsPositive) (hInv : IsUnit C_n_inv)
    {T : M → EuclideanSpace ℝ (Fin d_y)}
    {DT : M → CMParamSpace C_pr →L[ℝ] EuclideanSpace ℝ (Fin d_y)}
    (hT : MemGaussianH1 C_pr C_n_inv T DT) :
    l2PriorNormSq (priorMeasure C_pr) C_n_inv (fun m ↦ T m - ∫ x, T x ∂(priorMeasure C_pr)) ≤
      h1DerivNormSq (priorMeasure C_pr) C_pr C_n_inv DT := by
  set μ := priorMeasure C_pr
  obtain ⟨v, hv⟩ := exists_obsOrthonormalBasis hCn hInv
  have hT_int : Integrable T μ := (hT.memLp_val hCn hInv).integrable one_le_two
  have hcoord_mean (j : Fin d_y) :
      obsWeightedInner C_n_inv (v j) (∫ x, T x ∂μ) =
        ∫ x, obsWeightedInner C_n_inv (v j) (T x) ∂μ := by
    let φ : EuclideanSpace ℝ (Fin d_y) →L[ℝ] ℝ := (innerSL ℝ (v j)).comp C_n_inv
    simpa [φ, obsWeightedInner_apply] using (φ.integral_comp_comm hT_int).symm
  have hcoord_sub (j : Fin d_y) (m : M) :
      obsWeightedInner C_n_inv (v j) (T m - ∫ x, T x ∂μ) =
        obsWeightedInner C_n_inv (v j) (T m) - ∫ x, obsWeightedInner C_n_inv (v j) (T x) ∂μ := by
    rw [← hcoord_mean j, obsWeightedInner_apply, obsWeightedInner_apply, obsWeightedInner_apply,
      map_sub, inner_sub_right]
  rw [l2PriorNormSq_def, h1DerivNormSq_def]
  have hlhs : ∫ m, obsWeightedNormSq C_n_inv (T m - ∫ x, T x ∂μ) ∂μ =
      ∑ j : Fin d_y,
        ∫ m, (obsWeightedInner C_n_inv (v j) (T m) -
          ∫ x, obsWeightedInner C_n_inv (v j) (T x) ∂μ) ^ 2 ∂μ := by
    simp_rw [obsWeightedNormSq_eq_sum_yONB hCn hv, hcoord_sub]
    exact integral_finsetSum _ fun j _ ↦
      ((hT.coord_mem (v j)).memLp_val.sub (memLp_const _)).integrable_sq
  have hrhs : ∫ m, obsHSNormSq C_pr C_n_inv (DT m) ∂μ =
      ∑ j : Fin d_y, ∫ m, ‖stochasticAdjoint C_pr C_n_inv (DT m) (v j)‖ ^ 2 ∂μ := by
    simp_rw [obsHSNormSq_eq_sum_yONB C_pr hCn _ hv]
    exact integral_finsetSum _ fun j _ ↦ (hT.coord_mem (v j)).memLp_deriv.norm.integrable_sq
  rw [hlhs, hrhs]
  exact Finset.sum_le_sum fun j _ ↦ gaussian_poincare_scalar hPos htc (hT.coord_mem (v j))

end FunctionalInequalities

/-! ### Part 4: Matrix Representation of the Stochastic Derivative (`eq:jacobian_def`) -/

section JacobianRepresentation

variable {d_y : ℕ} {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
local notation "Y_obs" => EuclideanSpace ℝ (Fin d_y)

/-- `(j, k)`-entry of the Jacobian matrix representation `J(m)_{jk} = ⟪v_j, C_n⁻¹ DG(m) ψ_k⟫`
relative to bases `{v_j}` of `Y_obs` and `{ψ_k}` of `CMParamSpace C_pr`
(`eq:jacobian_components`). -/
def jacobianEntry {ι : Type*} {C_pr : M →L[ℝ] M} (C_n_inv : Y_obs →L[ℝ] Y_obs)
    (v : Fin d_y → Y_obs) (ψ : ι → CMParamSpace C_pr)
    (DG : M → CMParamSpace C_pr →L[ℝ] Y_obs) (m : M) (j : Fin d_y) (k : ι) : ℝ :=
  obsWeightedInner C_n_inv (v j) (DG m (ψ k))

/-- Definitional unfolding of `jacobianEntry`. -/
theorem jacobianEntry_def {ι : Type*} {C_pr : M →L[ℝ] M} (C_n_inv : Y_obs →L[ℝ] Y_obs)
    (v : Fin d_y → Y_obs) (ψ : ι → CMParamSpace C_pr)
    (DG : M → CMParamSpace C_pr →L[ℝ] Y_obs) (m : M) (j : Fin d_y) (k : ι) :
    jacobianEntry C_n_inv v ψ DG m j k = obsWeightedInner C_n_inv (v j) (DG m (ψ k)) := by rfl

/-- Adjoint transpose identity (`eq:jacobian_transp`):
`J(m)_{jk} = ⟪ψ_k, (DG(m))* v_j⟫_{H_μ}` for self-adjoint `C_n_inv`. -/
theorem jacobianEntry_eq_adjoint_inner {ι : Type*} {C_pr : M →L[ℝ] M}
    {C_n_inv : Y_obs →L[ℝ] Y_obs} (hSa : IsSelfAdjoint C_n_inv)
    (v : Fin d_y → Y_obs) (ψ : ι → CMParamSpace C_pr)
    (DG : M → CMParamSpace C_pr →L[ℝ] Y_obs) (m : M) (j : Fin d_y) (k : ι) :
    jacobianEntry C_n_inv v ψ DG m j k =
      ⟪ψ k, stochasticAdjoint C_pr C_n_inv (DG m) (v j)⟫_ℝ := by
  rw [jacobianEntry_def, obsWeightedInner_comm hSa, ← inner_stochasticAdjoint C_pr hSa,
    real_inner_comm]

/-- **Frobenius–Hilbert–Schmidt isometry (`eq:isometry`)**: for any `C_n_inv`-orthonormal basis
`v : Fin d_y → Y_obs` and any Hilbert basis `ψ` of `CMParamSpace C_pr`,
`∑ j, ∑' k, J(m)_{jk}² = ‖DG(m)‖²_{HS(H_μ, Y)}`. -/
theorem jacobian_frobeniusSq_eq_obsHSNormSq {ι : Type*} {C_pr : M →L[ℝ] M}
    {C_n_inv : Y_obs →L[ℝ] Y_obs} (hCn : C_n_inv.IsPositive)
    {v : Fin d_y → Y_obs}
    (hv : ∀ j₁ j₂, obsWeightedInner C_n_inv (v j₁) (v j₂) = if j₁ = j₂ then 1 else 0)
    (ψ : HilbertBasis ι ℝ (CMParamSpace C_pr))
    (DG : M → CMParamSpace C_pr →L[ℝ] Y_obs) (m : M) :
    ∑ j : Fin d_y, ∑' k : ι, jacobianEntry C_n_inv v ψ DG m j k ^ 2 =
      obsHSNormSq C_pr C_n_inv (DG m) := by
  rw [obsHSNormSq_eq_sum_yONB C_pr hCn (DG m) hv]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let u : CMParamSpace C_pr := stochasticAdjoint C_pr C_n_inv (DG m) (v j)
  have hpt (k : ι) : jacobianEntry C_n_inv v ψ DG m j k ^ 2 = ⟪u, ψ k⟫_ℝ * ⟪ψ k, u⟫_ℝ := by
    rw [jacobianEntry_eq_adjoint_inner hCn.isSelfAdjoint, real_inner_comm u, sq]
  simp_rw [hpt]
  have hpar := ψ.tsum_inner_mul_inner u u
  rwa [real_inner_self_eq_norm_sq] at hpar

end JacobianRepresentation

end Papers.arxiv_2403_08220

end
