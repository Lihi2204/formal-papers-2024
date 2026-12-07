module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lakshman Mahto, "Introduction to
   probability and statistics: a computational framework of randomness", arXiv:2401.08622 (v2),
   https://arxiv.org/abs/2401.08622. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2401_08622.ConcentrationInequalities
public import TauCeti.Probability.Distributions.Dirichlet.Density

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Point Estimation: MLE, Method of Moments, and MAP

Formalization of Chapter "Statistical Methods", Section "Point estimation" (sample statistics,
likelihood and log-likelihood, maximum likelihood estimation, method of moments, Beta and
Dirichlet distributions, and maximum a posteriori estimation) under standard Lean axioms.

Includes counterexamples and sharp repairs for source discrepancies:
- Missing minus sign in the Poisson likelihood product (`exp(4θ)` vs `exp(-4θ)`).
- Exponential MLE inversion (`θ̂ = x̄` refuted on `![2, 2]`; sharp repair `θ̂ = x̄⁻¹`).
- Uniform `(0, θ)` MLE stationary-point step (`-n / θ^(n+1) = 0` has no positive root; sharp
  repair `θ̂ = max x_i` via monotonicity on `[max x_i, ∞)`).
- Discrete MAP arithmetic typos in the uniform-prior (`(1/3) * 0.7 * 0.3^3 = 0.0063 ≠ 0.00441`)
  and non-uniform-prior examples (`0.2 * 0.8^3 = 0.1024 ≠ 0.01024`, so the true restricted MLE
  is `0.2`, not `0.5`; `0.10 * 0.2 * 0.8^3 = 0.01024 ≠ 0.001024`;
  `0.89 * 0.7 * 0.3^3 = 0.016821 ≠ 0.16821`, with MAP remaining `0.7`).

Short wrappers around upstream Mathlib/TauCeti results: `bernoulliPMF_eq_bernoulliMeasure_real`
(`bernoulliMeasure_real_apply_*`), `poissonPMF_eq_poissonMeasure_real`
(`poissonMeasure_real_singleton`), `kthMoment_one_exponential` (`integral_id_expMeasure`), and
`kthMoment_one_poisson` (`integral_id_map_cast_poissonMeasure`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory unitInterval

namespace Papers.arxiv_2401_08622

/-! ### Private Optimization Helpers -/

private lemma rpow_mul_one_sub_rpow_le {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ^ a * (1 - x) ^ b ≤ (a / (a + b)) ^ a * (b / (a + b)) ^ b := by
  have hab : 0 < a + b := add_pos ha hb
  have hp : 0 < a / (a + b) := div_pos ha hab
  have hq : 0 < b / (a + b) := div_pos hb hab
  have hrhs_pos : 0 < (a / (a + b)) ^ a * (b / (a + b)) ^ b :=
    mul_pos (Real.rpow_pos_of_pos hp a) (Real.rpow_pos_of_pos hq b)
  rcases eq_or_lt_of_le hx0 with rfl | hx0'
  · rw [Real.zero_rpow ha.ne', zero_mul]; exact hrhs_pos.le
  rcases eq_or_lt_of_le hx1 with rfl | hx1'
  · rw [sub_self, Real.zero_rpow hb.ne', mul_zero]; exact hrhs_pos.le
  have h1x : 0 < 1 - x := sub_pos.mpr hx1'
  have hlog : a * Real.log (x / (a / (a + b))) + b * Real.log ((1 - x) / (b / (a + b))) ≤ 0 := by
    have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hx0' hp)) ha.le
    have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos h1x hq)) hb.le
    have hsum : a * (x / (a / (a + b)) - 1) + b * ((1 - x) / (b / (a + b)) - 1) = 0 := by
      field_simp [ha.ne', hb.ne', hab.ne']; ring
    linarith
  have hle : a * Real.log x + b * Real.log (1 - x) ≤
      a * Real.log (a / (a + b)) + b * Real.log (b / (a + b)) := by
    rw [Real.log_div hx0'.ne' hp.ne', Real.log_div h1x.ne' hq.ne'] at hlog; linarith
  have hexp := Real.exp_le_exp.mpr hle
  rwa [Real.exp_add, Real.exp_add, mul_comm a, mul_comm b, mul_comm a, mul_comm b,
    ← Real.rpow_def_of_pos hx0', ← Real.rpow_def_of_pos h1x,
    ← Real.rpow_def_of_pos hp, ← Real.rpow_def_of_pos hq] at hexp

private lemma neg_mul_add_mul_log_le {c d θ : ℝ} (hc : 0 < c) (hd : 0 < d) (hθ : 0 < θ) :
    -c * θ + d * Real.log θ ≤ -d + d * Real.log (d / c) := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos hθ (div_pos hd hc))
  have h2 := mul_le_mul_of_nonneg_left h1 hd.le
  rw [Real.log_div hθ.ne' (div_pos hd hc).ne'] at h2
  have h3 : d * (θ / (d / c) - 1) = c * θ - d := by field_simp [hc.ne', hd.ne']
  linarith

private lemma prod_rpow_le_simplex {ι : Type*} [Fintype ι] [Nonempty ι]
    {w x : ι → ℝ} (hw : ∀ i, 0 < w i) (hx0 : ∀ i, 0 ≤ x i) (hxsum : ∑ i, x i = 1) :
    ∏ i, x i ^ w i ≤ ∏ i, (w i / ∑ j, w j) ^ w i := by
  have hW : 0 < ∑ j, w j := Finset.sum_pos (fun j _ ↦ hw j) Finset.univ_nonempty
  have hmode_pos : ∀ i, 0 < w i / ∑ j, w j := fun i ↦ div_pos (hw i) hW
  by_cases hpos : ∀ i, 0 < x i
  · have hlog : ∑ i, w i * Real.log (x i / (w i / ∑ j, w j)) ≤ 0 := by
      calc ∑ i, w i * Real.log (x i / (w i / ∑ j, w j))
          ≤ ∑ i, w i * (x i / (w i / ∑ j, w j) - 1) :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left
                (Real.log_le_sub_one_of_pos (div_pos (hpos i) (hmode_pos i))) (hw i).le
        _ = ∑ i, ((∑ j, w j) * x i - w i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            field_simp [(hw i).ne', hW.ne']
        _ = (∑ j, w j) * (∑ i, x i) - ∑ i, w i := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = 0 := by rw [hxsum, mul_one, sub_self]
    have hsum_le : ∑ i, w i * Real.log (x i) ≤ ∑ i, w i * Real.log (w i / ∑ j, w j) := by
      have hsplit : ∑ i, w i * Real.log (x i / (w i / ∑ j, w j)) =
          (∑ i, w i * Real.log (x i)) - ∑ i, w i * Real.log (w i / ∑ j, w j) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.log_div (hpos i).ne' (hmode_pos i).ne', mul_sub]
      linarith
    have hexp := Real.exp_le_exp.mpr hsum_le
    rw [Real.exp_sum, Real.exp_sum] at hexp
    convert hexp using 1 <;>
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [Real.rpow_def_of_pos (by first | exact hpos i | exact hmode_pos i), mul_comm]
  · push Not at hpos
    rcases hpos with ⟨i₀, hi₀⟩
    have hxi₀ : x i₀ = 0 := le_antisymm hi₀ (hx0 i₀)
    have hprod0 : ∏ i, x i ^ w i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [hxi₀, Real.zero_rpow (hw i₀).ne'])
    rw [hprod0]
    exact Finset.prod_nonneg fun i _ ↦ (Real.rpow_pos_of_pos (hmode_pos i) (w i)).le

/-! ### 1. Sample Statistics and Likelihood -/
section Likelihood

/-- Computational formula for `unbiasedSampleStdDev` via the sum of squared observations. -/
theorem unbiasedSampleStdDev_eq_sqrt_sub_sq {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    unbiasedSampleStdDev x =
      √(((∑ i : ι, x i ^ 2) - (Fintype.card ι : ℝ) * sampleMean x ^ 2) /
        ((Fintype.card ι : ℝ) - 1)) := by
  rw [unbiasedSampleStdDev_def, unbiasedSampleVariance_eq_sub_sq]

/-- Likelihood $L(\theta \mid x) = \prod_i p(x_i \mid \theta)$ of an i.i.d. sample `x`. -/
def likelihood {Θ α ι : Type*} [Fintype ι] (pmf : Θ → α → ℝ) (θ : Θ) (x : ι → α) : ℝ :=
  ∏ i : ι, pmf θ (x i)

/-- Definitional unfolding of `likelihood`. -/
theorem likelihood_def {Θ α ι : Type*} [Fintype ι] :
    (likelihood : (Θ → α → ℝ) → Θ → (ι → α) → ℝ) = fun pmf θ x ↦ ∏ i : ι, pmf θ (x i) := by
  rfl

/-- Pointwise evaluation of `likelihood`. -/
@[simp] theorem likelihood_apply {Θ α ι : Type*} [Fintype ι]
    (pmf : Θ → α → ℝ) (θ : Θ) (x : ι → α) :
    likelihood pmf θ x = ∏ i : ι, pmf θ (x i) := by rfl

/-- Log-likelihood $\ell(\theta \mid x) = \sum_i \log p(x_i \mid \theta)$ of a sample `x`. -/
noncomputable def logLikelihood {Θ α ι : Type*} [Fintype ι]
    (pmf : Θ → α → ℝ) (θ : Θ) (x : ι → α) : ℝ :=
  ∑ i : ι, Real.log (pmf θ (x i))

/-- Definitional unfolding of `logLikelihood`. -/
theorem logLikelihood_def {Θ α ι : Type*} [Fintype ι] :
    (logLikelihood : (Θ → α → ℝ) → Θ → (ι → α) → ℝ) =
      fun pmf θ x ↦ ∑ i : ι, Real.log (pmf θ (x i)) := by rfl

/-- Pointwise evaluation of `logLikelihood`. -/
@[simp] theorem logLikelihood_apply {Θ α ι : Type*} [Fintype ι]
    (pmf : Θ → α → ℝ) (θ : Θ) (x : ι → α) :
    logLikelihood pmf θ x = ∑ i : ι, Real.log (pmf θ (x i)) := by rfl

/-- If every factor is positive, the likelihood is strictly positive. -/
theorem likelihood_pos {Θ α ι : Type*} [Fintype ι] {pmf : Θ → α → ℝ} {θ : Θ} {x : ι → α}
    (hpos : ∀ i, 0 < pmf θ (x i)) : 0 < likelihood pmf θ x :=
  Finset.prod_pos fun i _ ↦ hpos i

/-- If every factor is nonzero, $\log L(\theta \mid x) = \ell(\theta \mid x)$. -/
theorem log_likelihood_eq_logLikelihood {Θ α ι : Type*} [Fintype ι]
    {pmf : Θ → α → ℝ} {θ : Θ} {x : ι → α} (hne : ∀ i, pmf θ (x i) ≠ 0) :
    Real.log (likelihood pmf θ x) = logLikelihood pmf θ x :=
  Real.log_prod fun i _ ↦ hne i

/-- Bernoulli PMF $p(k \mid \theta) = \theta^k (1 - \theta)^{1 - k}$ for $k \in \{0, 1\}$. -/
def bernoulliPMF (θ : ℝ) (k : ℕ) : ℝ := θ ^ k * (1 - θ) ^ (1 - k)

/-- Definitional unfolding of `bernoulliPMF`. -/
theorem bernoulliPMF_def : bernoulliPMF = fun θ k ↦ θ ^ k * (1 - θ) ^ (1 - k) := by rfl

/-- Pointwise evaluation of `bernoulliPMF`. -/
@[simp] theorem bernoulliPMF_apply (θ : ℝ) (k : ℕ) :
    bernoulliPMF θ k = θ ^ k * (1 - θ) ^ (1 - k) := by rfl

/-- On $\{0, 1\}$, `bernoulliPMF` matches Mathlib's `bernoulliMeasure` probability masses. -/
theorem bernoulliPMF_eq_bernoulliMeasure_real (p : I) {k : ℕ} (hk : k = 0 ∨ k = 1) :
    bernoulliPMF (p : ℝ) k = Ber((1 : ℕ), 0, p).real {k} := by
  rcases hk with rfl | rfl
  · rw [bernoulliPMF_apply,
      bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton 0)
        (by simp) (by simp)]; simp
  · rw [bernoulliPMF_apply,
      bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton 1)
        (by simp) (by simp)]; simp

/-- Poisson PMF $p(k \mid \theta) = e^{-\theta} \theta^k / k!$. -/
noncomputable def poissonPMF (θ : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-θ) * θ ^ k / (Nat.factorial k : ℝ)

/-- Definitional unfolding of `poissonPMF`. -/
theorem poissonPMF_def :
    poissonPMF = fun θ k ↦ Real.exp (-θ) * θ ^ k / (Nat.factorial k : ℝ) := by rfl

/-- Pointwise evaluation of `poissonPMF`. -/
@[simp] theorem poissonPMF_apply (θ : ℝ) (k : ℕ) :
    poissonPMF θ k = Real.exp (-θ) * θ ^ k / (Nat.factorial k : ℝ) := by rfl

/-- For $\theta \ge 0$, `poissonPMF` agrees with Mathlib's `poissonMeasure` singleton mass. -/
theorem poissonPMF_eq_poissonMeasure_real (θ : ℝ≥0) (k : ℕ) :
    poissonPMF (θ : ℝ) k = Po(θ).real {k} :=
  (poissonMeasure_real_singleton θ k).symm

/-- Continuous uniform PDF on $[0, \theta]$: $\theta^{-1} \mathbf{1}_{[0, \theta]}(x)$. -/
noncomputable def uniformPDFReal (θ x : ℝ) : ℝ := if 0 ≤ x ∧ x ≤ θ then θ⁻¹ else 0

/-- Definitional unfolding of `uniformPDFReal`. -/
theorem uniformPDFReal_def :
    uniformPDFReal = fun θ x ↦ if 0 ≤ x ∧ x ≤ θ then θ⁻¹ else 0 := by rfl

/-- Pointwise evaluation of `uniformPDFReal`. -/
@[simp] theorem uniformPDFReal_apply (θ x : ℝ) :
    uniformPDFReal θ x = if 0 ≤ x ∧ x ≤ θ then θ⁻¹ else 0 := by rfl

/-- For $\theta > 0$, `uniformPDFReal θ` equals the `toReal` of Mathlib's `uniformPDF (Icc 0 θ)`. -/
theorem uniformPDFReal_eq_toReal_uniformPDF {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    uniformPDFReal θ x = (MeasureTheory.pdf.uniformPDF (Set.Icc 0 θ) x volume).toReal := by
  rw [MeasureTheory.pdf.uniformPDF_ite, Real.volume_Icc, sub_zero, uniformPDFReal_apply]
  simp only [Set.mem_Icc]
  split_ifs with hx
  · rw [← ENNReal.ofReal_inv_of_pos hθ, ENNReal.toReal_ofReal (inv_nonneg.mpr hθ.le)]
  · simp

/-- Bernoulli likelihood example for sample `(1, 0, 1)`:
$L(\theta \mid x) = \theta^2 (1 - \theta)$. -/
theorem bernoulli_likelihood_ex_101 (θ : ℝ) :
    likelihood bernoulliPMF θ (![1, 0, 1] : Fin 3 → ℕ) = θ ^ 2 * (1 - θ) := by
  simp [likelihood_apply, Fin.prod_univ_three]; ring

/-- Poisson likelihood example for sample `(3, 0, 2, 7)`. -/
theorem poisson_likelihood_ex_3027 (θ : ℝ) :
    likelihood poissonPMF θ (![3, 0, 2, 7] : Fin 4 → ℕ) =
      Real.exp (-4 * θ) * θ ^ 12 /
        ((Nat.factorial 2 : ℝ) * (Nat.factorial 3 : ℝ) * (Nat.factorial 7 : ℝ)) := by
  simp only [likelihood_apply, poissonPMF_apply, Fin.prod_univ_four, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  have hexp : Real.exp (-θ) * Real.exp (-θ) * Real.exp (-θ) * Real.exp (-θ) =
      Real.exp (-4 * θ) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hfac0 : (Nat.factorial 0 : ℝ) = 1 := by norm_num
  rw [hfac0]
  calc (Real.exp (-θ) * θ ^ 3 / ↑(Nat.factorial 3)) * (Real.exp (-θ) * θ ^ 0 / 1) *
        (Real.exp (-θ) * θ ^ 2 / ↑(Nat.factorial 2)) *
        (Real.exp (-θ) * θ ^ 7 / ↑(Nat.factorial 7))
      = (Real.exp (-θ) * Real.exp (-θ) * Real.exp (-θ) * Real.exp (-θ)) * θ ^ 12 /
          ((Nat.factorial 2 : ℝ) * (Nat.factorial 3 : ℝ) * (Nat.factorial 7 : ℝ)) := by ring
    _ = _ := by rw [hexp]

/-- Refutation of the sign error in the Poisson likelihood product (`exp(4θ) ≠ exp(-4θ)`). -/
theorem poisson_likelihood_sign_erratum_refutation :
    let x : Fin 4 → ℕ := ![3, 0, 2, 7]
    (∏ i : Fin 4, Real.exp (1 : ℝ) * (1 : ℝ) ^ x i / (Nat.factorial (x i) : ℝ)) ≠
      Real.exp (-4 * (1 : ℝ)) * (1 : ℝ) ^ 12 /
        ((Nat.factorial 2 : ℝ) * (Nat.factorial 3 : ℝ) * (Nat.factorial 7 : ℝ)) := by
  dsimp only
  simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    one_pow, mul_one]
  intro h
  have hfac_pos : (0 : ℝ) < (Nat.factorial 2 : ℝ) * (Nat.factorial 3 : ℝ) *
      (Nat.factorial 7 : ℝ) := by positivity
  have hexp4 : Real.exp (1 : ℝ) * Real.exp 1 * Real.exp 1 * Real.exp 1 = Real.exp 4 := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; norm_num
  have hEq : Real.exp (4 : ℝ) = Real.exp (-4 : ℝ) := by
    have hfac0 : (Nat.factorial 0 : ℝ) = 1 := by norm_num
    rw [hfac0, div_one] at h
    have h1 : Real.exp 4 / ((Nat.factorial 2 : ℝ) * Nat.factorial 3 * Nat.factorial 7) =
        Real.exp (-4) / ((Nat.factorial 2 : ℝ) * Nat.factorial 3 * Nat.factorial 7) := by
      calc _ = (Real.exp 1 / ↑(Nat.factorial 3)) * Real.exp 1 *
                (Real.exp 1 / ↑(Nat.factorial 2)) * (Real.exp 1 / ↑(Nat.factorial 7)) := by
              rw [← hexp4]; ring
        _ = _ := by simpa using h
    exact (div_left_inj₀ hfac_pos.ne').mp h1
  have h4 : (4 : ℝ) = -4 := Real.exp_injective hEq
  norm_num at h4

end Likelihood

/-! ### 2. Maximum Likelihood Estimation -/
section MLE

/-- `θ₀` is a maximum likelihood estimate on parameter space `S` for model `pmf` and sample `x`. -/
def IsMLE {Θ α ι : Type*} [Fintype ι] (pmf : Θ → α → ℝ) (x : ι → α)
    (S : Set Θ) (θ₀ : Θ) : Prop :=
  θ₀ ∈ S ∧ IsMaxOn (likelihood pmf · x) S θ₀

/-- Definitional unfolding of `IsMLE`. -/
theorem isMLE_def {Θ α ι : Type*} [Fintype ι] :
    (IsMLE : (Θ → α → ℝ) → (ι → α) → Set Θ → Θ → Prop) =
      fun pmf x S θ₀ ↦ θ₀ ∈ S ∧ IsMaxOn (likelihood pmf · x) S θ₀ := by rfl

/-- Characterization of `IsMLE`. -/
@[simp] theorem isMLE_iff {Θ α ι : Type*} [Fintype ι] (pmf : Θ → α → ℝ) (x : ι → α)
    (S : Set Θ) (θ₀ : Θ) :
    IsMLE pmf x S θ₀ ↔ θ₀ ∈ S ∧ IsMaxOn (likelihood pmf · x) S θ₀ := by rfl

/-- Strict monotonicity of `Real.log` preserves maximizers of strictly positive functions. -/
theorem isMaxOn_iff_log_comp {Θ : Type*} {f : Θ → ℝ} {S : Set Θ} {θ₀ : Θ}
    (hθ₀ : θ₀ ∈ S) (hpos : ∀ θ ∈ S, 0 < f θ) :
    IsMaxOn f S θ₀ ↔ IsMaxOn (fun θ ↦ Real.log (f θ)) S θ₀ := by
  constructor
  · intro h θ hθ
    exact Real.log_le_log (hpos θ hθ) (h hθ)
  · intro h θ hθ
    exact (Real.log_le_log_iff (hpos θ hθ) (hpos θ₀ hθ₀)).mp (h hθ)

/-- Maximizing likelihood and log-likelihood are equivalent when the model is positive on `S`. -/
theorem isMLE_iff_logLikelihood {Θ α ι : Type*} [Fintype ι]
    {pmf : Θ → α → ℝ} {x : ι → α} {S : Set Θ} {θ₀ : Θ}
    (hpos : ∀ θ ∈ S, ∀ i, 0 < pmf θ (x i)) :
    IsMLE pmf x S θ₀ ↔ θ₀ ∈ S ∧ IsMaxOn (logLikelihood pmf · x) S θ₀ := by
  refine and_congr_right fun hθ₀ ↦ ?_
  rw [isMaxOn_iff_log_comp hθ₀ (fun θ hθ ↦ likelihood_pos (hpos θ hθ))]
  have hcongr : ∀ θ ∈ S, Real.log (likelihood pmf θ x) = logLikelihood pmf θ x :=
    fun θ hθ ↦ log_likelihood_eq_logLikelihood fun i ↦ (hpos θ hθ i).ne'
  exact ⟨fun h θ hθ ↦ by
      simp only [Set.mem_ofPred_eq]
      rw [← hcongr θ hθ, ← hcongr θ₀ hθ₀]; exact h hθ,
    fun h θ hθ ↦ by
      simp only [Set.mem_ofPred_eq]
      rw [hcongr θ hθ, hcongr θ₀ hθ₀]; exact h hθ⟩

/-- Product representation of the Bernoulli likelihood on binary samples. -/
theorem likelihood_bernoulli_eq {ι : Type*} [Fintype ι] {x : ι → ℕ}
    (hx : ∀ i, x i = 0 ∨ x i = 1) (θ : ℝ) :
    likelihood bernoulliPMF θ x =
      θ ^ (∑ i : ι, x i) * (1 - θ) ^ (Fintype.card ι - ∑ i : ι, x i) := by
  have hle : ∑ i : ι, x i ≤ Fintype.card ι := by
    calc ∑ i : ι, x i ≤ ∑ _i : ι, 1 := Finset.sum_le_sum fun i _ ↦ by
          rcases hx i with h | h <;> simp [h]
      _ = Fintype.card ι := by simp
  have hsum_sub : ∑ i : ι, (1 - x i) = Fintype.card ι - ∑ i : ι, x i := by
    have hadd : (∑ i : ι, (1 - x i)) + ∑ i : ι, x i = Fintype.card ι := by
      rw [← Finset.sum_add_distrib]
      calc ∑ i : ι, (1 - x i + x i) = ∑ _i : ι, 1 := Finset.sum_congr rfl fun i _ ↦ by
            rcases hx i with h | h <;> simp [h]
        _ = Fintype.card ι := by simp
    omega
  rw [likelihood_apply]
  simp only [bernoulliPMF_apply, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum_sub]

/-- First derivative of the Bernoulli log-likelihood on $(0, 1)$. -/
theorem hasDerivAt_logLikelihood_bernoulli {ι : Type*} [Fintype ι] {x : ι → ℕ}
    (hx : ∀ i, x i = 0 ∨ x i = 1) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    HasDerivAt (logLikelihood bernoulliPMF · x)
      (((∑ i : ι, (x i : ℝ)) - (Fintype.card ι : ℝ) * θ) / (θ * (1 - θ))) θ := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have heq : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      logLikelihood bernoulliPMF t x =
        (∑ i : ι, (x i : ℝ)) * Real.log t +
          (∑ i : ι, (1 - (x i : ℝ))) * Real.log (1 - t) := by
    intro t ⟨ht0, ht1⟩
    rw [logLikelihood_apply, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases hx i with h | h <;> simp [h, bernoulliPMF_apply]
  have hd : HasDerivAt (fun t ↦ (∑ i : ι, (x i : ℝ)) * Real.log t +
      (∑ i : ι, (1 - (x i : ℝ))) * Real.log (1 - t))
      ((∑ i : ι, (x i : ℝ)) * θ⁻¹ + (∑ i : ι, (1 - (x i : ℝ))) * (-1 / (1 - θ))) θ := by
    have h1 : HasDerivAt (fun t ↦ (∑ i : ι, (x i : ℝ)) * Real.log t)
        ((∑ i : ι, (x i : ℝ)) * θ⁻¹) θ :=
      (Real.hasDerivAt_log hθ0.ne').const_mul _
    have h2 : HasDerivAt (fun t ↦ Real.log (1 - t)) (-1 / (1 - θ)) θ := by
      have hs : HasDerivAt (fun t ↦ 1 - t) (-1) θ := (hasDerivAt_id θ).const_sub 1
      simpa using hs.log h1θ.ne'
    exact h1.add (h2.const_mul _)
  have hval : (∑ i : ι, (x i : ℝ)) * θ⁻¹ + (∑ i : ι, (1 - (x i : ℝ))) * (-1 / (1 - θ)) =
      ((∑ i : ι, (x i : ℝ)) - (Fintype.card ι : ℝ) * θ) / (θ * (1 - θ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    field_simp [hθ0.ne', h1θ.ne']; ring
  rw [hval] at hd
  exact hd.congr_of_eventuallyEq
    (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioo 0 1, Ioo_mem_nhds hθ0 hθ1, heq⟩)

/-- Second derivative of the Bernoulli log-likelihood on $(0, 1)$, and its nonpositivity. -/
theorem hasDerivAt_deriv_logLikelihood_bernoulli {ι : Type*} [Fintype ι] {x : ι → ℕ}
    (hx : ∀ i, x i = 0 ∨ x i = 1) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    HasDerivAt (fun t ↦ ((∑ i : ι, (x i : ℝ)) - (Fintype.card ι : ℝ) * t) / (t * (1 - t)))
      (-(∑ i : ι, (x i : ℝ)) / θ ^ 2 - (∑ i : ι, (1 - (x i : ℝ))) / (1 - θ) ^ 2) θ ∧
      -(∑ i : ι, (x i : ℝ)) / θ ^ 2 - (∑ i : ι, (1 - (x i : ℝ))) / (1 - θ) ^ 2 ≤ 0 := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have heq : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ((∑ i : ι, (x i : ℝ)) - (Fintype.card ι : ℝ) * t) / (t * (1 - t)) =
        (∑ i : ι, (x i : ℝ)) * t⁻¹ - (∑ i : ι, (1 - (x i : ℝ))) * (1 - t)⁻¹ := by
    intro t ⟨ht0, ht1⟩
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    field_simp [ht0.ne', (sub_pos.mpr ht1).ne']; ring
  have hd : HasDerivAt (fun t ↦ (∑ i : ι, (x i : ℝ)) * t⁻¹ -
      (∑ i : ι, (1 - (x i : ℝ))) * (1 - t)⁻¹)
      ((∑ i : ι, (x i : ℝ)) * (-(θ ^ 2)⁻¹) -
        (∑ i : ι, (1 - (x i : ℝ))) * (-(-1) / (1 - θ) ^ 2)) θ := by
    have h1 := (hasDerivAt_inv hθ0.ne').const_mul (∑ i : ι, (x i : ℝ))
    have h2 : HasDerivAt (fun t ↦ (1 - t)⁻¹) (-(-1) / (1 - θ) ^ 2) θ :=
      ((hasDerivAt_id θ).const_sub 1).inv h1θ.ne'
    exact h1.sub (h2.const_mul _)
  have hval : (∑ i : ι, (x i : ℝ)) * (-(θ ^ 2)⁻¹) -
      (∑ i : ι, (1 - (x i : ℝ))) * (-(-1) / (1 - θ) ^ 2) =
      -(∑ i : ι, (x i : ℝ)) / θ ^ 2 - (∑ i : ι, (1 - (x i : ℝ))) / (1 - θ) ^ 2 := by ring
  rw [hval] at hd
  refine ⟨hd.congr_of_eventuallyEq
    (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioo 0 1, Ioo_mem_nhds hθ0 hθ1, heq⟩), ?_⟩
  have hs1 : 0 ≤ ∑ i : ι, (x i : ℝ) := Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg _
  have hs2 : 0 ≤ ∑ i : ι, (1 - (x i : ℝ)) := Finset.sum_nonneg fun i _ ↦ by
    rcases hx i with h | h <;> simp [h]
  have h1 : 0 ≤ (∑ i : ι, (x i : ℝ)) / θ ^ 2 := div_nonneg hs1 (sq_nonneg θ)
  have h2 : 0 ≤ (∑ i : ι, (1 - (x i : ℝ))) / (1 - θ) ^ 2 := div_nonneg hs2 (sq_nonneg _)
  rw [neg_div]
  linarith

/-- General Bernoulli MLE: the sample mean maximizes the Bernoulli likelihood on $[0, 1]$. -/
theorem isMLE_bernoulli {ι : Type*} [Fintype ι] [Nonempty ι] {x : ι → ℕ}
    (hx : ∀ i, x i = 0 ∨ x i = 1) :
    IsMLE bernoulliPMF x (Set.Icc 0 1) (sampleMean (fun i ↦ (x i : ℝ))) := by
  set k : ℕ := ∑ i : ι, x i
  set n : ℕ := Fintype.card ι
  have hn_pos : 0 < n := Fintype.card_pos
  have hn_posR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hkn : k ≤ n := by
    calc k = ∑ i : ι, x i := rfl
      _ ≤ ∑ _i : ι, 1 := Finset.sum_le_sum fun i _ ↦ by rcases hx i with h | h <;> simp [h]
      _ = n := by simp [n]
  have hmean : sampleMean (fun i ↦ (x i : ℝ)) = (k : ℝ) / n := by
    simp [sampleMean_apply, k, n]
  have hmem : sampleMean (fun i ↦ (x i : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hmean]; exact ⟨div_nonneg (Nat.cast_nonneg k) hn_posR.le,
      (div_le_one hn_posR).mpr (Nat.cast_le.mpr hkn)⟩
  refine ⟨hmem, fun θ ⟨hθ0, hθ1⟩ ↦ ?_⟩
  simp only [Set.mem_ofPred_eq]
  rw [likelihood_bernoulli_eq hx θ, likelihood_bernoulli_eq hx (sampleMean _), hmean]
  change θ ^ k * (1 - θ) ^ (n - k) ≤
    ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k)
  rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
  · have hpow : (1 - θ) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    simpa [hk0] using hpow
  rcases eq_or_lt_of_le hkn with hkn_eq | hkn_lt
  · have hpow : θ ^ n ≤ 1 := pow_le_one₀ hθ0 hθ1
    simpa [hkn_eq, hn_posR.ne'] using hpow
  have hnk_pos : (0 : ℝ) < (n - k : ℕ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hkn_lt)
  have hk_posR : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have hsum_kn : (k : ℝ) + ((n - k : ℕ) : ℝ) = (n : ℝ) := by
    rw [← Nat.cast_add, Nat.add_sub_cancel' hkn]
  have h1sub : 1 - (k : ℝ) / n = ((n - k : ℕ) : ℝ) / n := by
    rw [Nat.cast_sub hkn]; field_simp [hn_posR.ne']
  have hineq := rpow_mul_one_sub_rpow_le hk_posR hnk_pos hθ0 hθ1
  rw [hsum_kn, ← h1sub] at hineq
  simpa [Real.rpow_natCast] using hineq

/-- Bernoulli example `(1, 1, 1, 1, 0)`: likelihood formula, derivative, and MLE `4 / 5`. -/
theorem bernoulli_ex_11110 :
    let x : Fin 5 → ℕ := ![1, 1, 1, 1, 0]
    (∀ θ : ℝ, likelihood bernoulliPMF θ x = θ ^ 4 * (1 - θ)) ∧
    (∀ θ : ℝ, HasDerivAt (likelihood bernoulliPMF · x) (θ ^ 3 * (4 - 5 * θ)) θ) ∧
    IsMLE bernoulliPMF x (Set.Icc 0 1) (4 / 5) := by
  dsimp only
  have hlik : ∀ θ : ℝ, likelihood bernoulliPMF θ (![1, 1, 1, 1, 0] : Fin 5 → ℕ) =
      θ ^ 4 * (1 - θ) := by
    intro θ; conv_lhs => simp [likelihood_apply, Fin.prod_univ_five]
    ring
  refine ⟨hlik, fun θ ↦ ?_, ?_⟩
  · have hd : HasDerivAt (fun t : ℝ ↦ t ^ 4 * (1 - t)) (θ ^ 3 * (4 - 5 * θ)) θ := by
      have h1 := hasDerivAt_pow 4 θ
      have h2 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) θ := (hasDerivAt_id θ).const_sub 1
      convert h1.mul h2 using 1; ring
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall hlik)
  · have hmean : sampleMean (fun i : Fin 5 ↦ ((![1, 1, 1, 1, 0] : Fin 5 → ℕ) i : ℝ)) = 4 / 5 := by
      simp [sampleMean_apply, Fin.sum_univ_five]; norm_num
    rw [← hmean]
    exact isMLE_bernoulli fun i ↦ by fin_cases i <;> simp

/-- Bernoulli example `(1, 0, 1)`: the MLE on $[0, 1]$ is `2 / 3`. -/
theorem isMLE_bernoulli_ex_101 :
    IsMLE bernoulliPMF (![1, 0, 1] : Fin 3 → ℕ) (Set.Icc 0 1) (2 / 3) := by
  have hmean : sampleMean (fun i : Fin 3 ↦ ((![1, 0, 1] : Fin 3 → ℕ) i : ℝ)) = 2 / 3 := by
    simp [sampleMean_apply, Fin.sum_univ_three]; norm_num
  rw [← hmean]
  exact isMLE_bernoulli fun i ↦ by fin_cases i <;> simp

/-- Product representation of the Poisson likelihood. -/
theorem likelihood_poisson_eq {ι : Type*} [Fintype ι] (x : ι → ℕ) (θ : ℝ) :
    likelihood poissonPMF θ x =
      Real.exp (-(Fintype.card ι : ℝ) * θ) * θ ^ (∑ i : ι, x i) /
        ∏ i : ι, (Nat.factorial (x i) : ℝ) := by
  simp only [likelihood_apply, poissonPMF_apply, Finset.prod_div_distrib, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← Real.exp_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring_nf

/-- First and second derivatives of the Poisson log-likelihood on $(0, \infty)$. -/
theorem hasDerivAt_logLikelihood_poisson {ι : Type*} [Fintype ι] (x : ι → ℕ)
    {θ : ℝ} (hθ : 0 < θ) :
    HasDerivAt (logLikelihood poissonPMF · x)
      (-(Fintype.card ι : ℝ) + (∑ i : ι, (x i : ℝ)) / θ) θ ∧
    HasDerivAt (fun t ↦ -(Fintype.card ι : ℝ) + (∑ i : ι, (x i : ℝ)) / t)
      (-(∑ i : ι, (x i : ℝ)) / θ ^ 2) θ ∧
    -(∑ i : ι, (x i : ℝ)) / θ ^ 2 ≤ 0 := by
  have heq : ∀ t ∈ Set.Ioi (0 : ℝ), logLikelihood poissonPMF t x =
      -(Fintype.card ι : ℝ) * t + (∑ i : ι, (x i : ℝ)) * Real.log t -
        ∑ i : ι, Real.log (Nat.factorial (x i) : ℝ) := by
    intro t ht
    rw [logLikelihood_apply]
    have hsum : ∑ i : ι, Real.log (poissonPMF t (x i)) =
        ∑ i : ι, (-t + (x i : ℝ) * Real.log t - Real.log (Nat.factorial (x i) : ℝ)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hfac : (0 : ℝ) < Nat.factorial (x i) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      rw [poissonPMF_apply, Real.log_div (mul_pos (Real.exp_pos _) (pow_pos ht _)).ne' hfac.ne',
        Real.log_mul (Real.exp_pos _).ne' (pow_pos ht _).ne', Real.log_exp, Real.log_pow]
    rw [hsum, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.sum_mul]
    ring
  have hd1 : HasDerivAt (fun t ↦ -(Fintype.card ι : ℝ) * t +
      (∑ i : ι, (x i : ℝ)) * Real.log t - ∑ i : ι, Real.log (Nat.factorial (x i) : ℝ))
      (-(Fintype.card ι : ℝ) + (∑ i : ι, (x i : ℝ)) / θ) θ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -(Fintype.card ι : ℝ) * t) (-(Fintype.card ι : ℝ)) θ := by
      simpa using (hasDerivAt_id θ).const_mul (-(Fintype.card ι : ℝ))
    have h2 : HasDerivAt (fun t : ℝ ↦ (∑ i : ι, (x i : ℝ)) * Real.log t)
        ((∑ i : ι, (x i : ℝ)) / θ) θ := by
      simpa [div_eq_mul_inv] using (Real.hasDerivAt_log hθ.ne').const_mul (∑ i : ι, (x i : ℝ))
    exact (h1.add h2).sub_const _
  have hd2 : HasDerivAt (fun t ↦ -(Fintype.card ι : ℝ) + (∑ i : ι, (x i : ℝ)) / t)
      (-(∑ i : ι, (x i : ℝ)) / θ ^ 2) θ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (∑ i : ι, (x i : ℝ)) * t⁻¹)
        ((∑ i : ι, (x i : ℝ)) * (-(θ ^ 2)⁻¹)) θ :=
      (hasDerivAt_inv hθ.ne').const_mul _
    convert (h1.const_add (-(Fintype.card ι : ℝ))) using 1
    · ext t; simp [div_eq_mul_inv]
    · ring
  refine ⟨hd1.congr_of_eventuallyEq
    (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioi 0, Ioi_mem_nhds hθ, heq⟩), hd2, ?_⟩
  have hs : 0 ≤ (∑ i : ι, (x i : ℝ)) / θ ^ 2 :=
    div_nonneg (Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg _) (sq_nonneg θ)
  rw [neg_div]
  linarith

/-- General Poisson MLE: when $\sum x_i > 0$, the sample mean maximizes the Poisson likelihood. -/
theorem isMLE_poisson {ι : Type*} [Fintype ι] [Nonempty ι] {x : ι → ℕ}
    (hsum : 0 < ∑ i : ι, x i) :
    IsMLE poissonPMF x (Set.Ioi 0) (sampleMean (fun i ↦ (x i : ℝ))) := by
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hS_pos : (0 : ℝ) < ∑ i : ι, (x i : ℝ) := by
    simpa [Nat.cast_sum] using (Nat.cast_pos.mpr hsum : (0 : ℝ) < (∑ i : ι, x i : ℕ))
  have hmean_pos : 0 < sampleMean (fun i ↦ (x i : ℝ)) := by
    rw [sampleMean_apply]; exact div_pos hS_pos hn_pos
  rw [isMLE_iff_logLikelihood fun θ (hθ : 0 < θ) i ↦ by
    rw [poissonPMF_apply]; positivity]
  refine ⟨hmean_pos, fun θ (hθ : 0 < θ) ↦ ?_⟩
  have hlog : ∀ t : ℝ, 0 < t → logLikelihood poissonPMF t x =
      -(Fintype.card ι : ℝ) * t + (∑ i : ι, (x i : ℝ)) * Real.log t -
        ∑ i : ι, Real.log (Nat.factorial (x i) : ℝ) := by
    intro t ht
    rw [logLikelihood_apply]
    have h1 : ∑ i : ι, Real.log (poissonPMF t (x i)) =
        ∑ i : ι, (-t + (x i : ℝ) * Real.log t - Real.log (Nat.factorial (x i) : ℝ)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hfac : (0 : ℝ) < Nat.factorial (x i) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      rw [poissonPMF_apply, Real.log_div (mul_pos (Real.exp_pos _) (pow_pos ht _)).ne' hfac.ne',
        Real.log_mul (Real.exp_pos _).ne' (pow_pos ht _).ne', Real.log_exp, Real.log_pow]
    rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.sum_mul]; ring
  simp only [Set.mem_ofPred_eq]
  rw [hlog θ hθ, hlog _ hmean_pos, sampleMean_apply]
  have hineq := neg_mul_add_mul_log_le hn_pos hS_pos hθ
  have hcancel : -(Fintype.card ι : ℝ) * ((∑ i : ι, (x i : ℝ)) / (Fintype.card ι : ℝ)) =
      -(∑ i : ι, (x i : ℝ)) := by field_simp [hn_pos.ne']
  linarith

/-- Poisson example `(3, 0, 2, 7)`: the MLE on $(0, \infty)$ is `3`. -/
theorem isMLE_poisson_ex_3027 :
    IsMLE poissonPMF (![3, 0, 2, 7] : Fin 4 → ℕ) (Set.Ioi 0) 3 := by
  have hmean : sampleMean (fun i : Fin 4 ↦ ((![3, 0, 2, 7] : Fin 4 → ℕ) i : ℝ)) = 3 := by
    simp [sampleMean_apply, Fin.sum_univ_four]; norm_num
  rw [← hmean]
  exact isMLE_poisson (by simp [Fin.sum_univ_four])

/-- Product representation of the exponential likelihood on nonnegative samples. -/
theorem likelihood_exponential_eq {ι : Type*} [Fintype ι] {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (θ : ℝ) :
    likelihood exponentialPDFReal θ x = θ ^ Fintype.card ι * Real.exp (-θ * ∑ i : ι, x i) := by
  have hfac : ∀ i, exponentialPDFReal θ (x i) = θ * Real.exp (-(θ * x i)) := fun i ↦ by
    simp [exponentialPDFReal, gammaPDFReal, hx i]
  simp only [likelihood_apply, hfac, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum, neg_mul]

/-- Refutation of the Exponential MLE inversion error (`θ̂ = x̄` fails on `![2, 2]`). -/
theorem exponential_mle_erratum_refutation :
    let x : Fin 2 → ℝ := ![2, 2]
    sampleMean x = 2 ∧
    likelihood exponentialPDFReal (sampleMean x) x <
      likelihood exponentialPDFReal (sampleMean x)⁻¹ x ∧
    ¬ IsMLE exponentialPDFReal x (Set.Ioi 0) (sampleMean x) := by
  dsimp only
  have hmean : sampleMean (![2, 2] : Fin 2 → ℝ) = 2 := by
    simp [sampleMean_apply, Fin.sum_univ_two]
  have hx : ∀ i : Fin 2, 0 ≤ (![2, 2] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  have hsum : ∑ i : Fin 2, (![2, 2] : Fin 2 → ℝ) i = 4 := by simp [Fin.sum_univ_two]; norm_num
  have hlt : likelihood exponentialPDFReal 2 (![2, 2] : Fin 2 → ℝ) <
      likelihood exponentialPDFReal (2 : ℝ)⁻¹ (![2, 2] : Fin 2 → ℝ) := by
    rw [likelihood_exponential_eq hx 2, likelihood_exponential_eq hx 2⁻¹, hsum]
    simp only [Fintype.card_fin]
    have hexp6 : (16 : ℝ) < Real.exp 6 := by
      have h1 := Real.add_one_lt_exp (by norm_num : (6 : ℝ) ≠ 0)
      have h2 : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      have h3 : (2 : ℝ) ^ 6 < (Real.exp 1) ^ 6 := by gcongr
      rw [← Real.exp_nat_mul] at h3; norm_num at h3; linarith
    have hexp_pos : 0 < Real.exp (-8 : ℝ) := Real.exp_pos _
    have hmul : 16 * Real.exp (-8) < Real.exp 6 * Real.exp (-8) :=
      mul_lt_mul_of_pos_right hexp6 hexp_pos
    rw [← Real.exp_add] at hmul
    norm_num at hmul ⊢
    linarith
  refine ⟨hmean, by rwa [hmean], fun h ↦ ?_⟩
  have hle := h.2 (show (sampleMean (![2, 2] : Fin 2 → ℝ))⁻¹ ∈ Set.Ioi (0 : ℝ) by
    rw [hmean]; norm_num)
  simp only [Set.mem_ofPred_eq] at hle
  rw [hmean] at hle
  linarith

/-- Sharp Exponential MLE: for nonnegative samples with $\sum x_i > 0$,
$\hat\theta = \bar{x}^{-1}$. -/
theorem isMLE_exponential {ι : Type*} [Fintype ι] [Nonempty ι] {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hsum : 0 < ∑ i : ι, x i) :
    IsMLE exponentialPDFReal x (Set.Ioi 0) (sampleMean x)⁻¹ := by
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hmean_pos : 0 < sampleMean x := by rw [sampleMean_apply]; exact div_pos hsum hn_pos
  have hinv_pos : 0 < (sampleMean x)⁻¹ := inv_pos.mpr hmean_pos
  have hfac : ∀ θ : ℝ, 0 < θ → ∀ i, 0 < exponentialPDFReal θ (x i) := fun θ hθ i ↦ by
    have hpos : 0 < θ * Real.exp (-(θ * x i)) := mul_pos hθ (Real.exp_pos _)
    simpa [exponentialPDFReal, gammaPDFReal, hx i] using hpos
  rw [isMLE_iff_logLikelihood hfac]
  refine ⟨hinv_pos, fun θ (hθ : 0 < θ) ↦ ?_⟩
  have hlog : ∀ t : ℝ, 0 < t → logLikelihood exponentialPDFReal t x =
      -(∑ i : ι, x i) * t + (Fintype.card ι : ℝ) * Real.log t := by
    intro t ht
    rw [← log_likelihood_eq_logLikelihood fun i ↦ (hfac t ht i).ne',
      likelihood_exponential_eq hx t,
      Real.log_mul (pow_pos ht _).ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
    ring
  simp only [Set.mem_ofPred_eq]
  rw [hlog θ hθ, hlog _ hinv_pos]
  have hinv_eq : (sampleMean x)⁻¹ = (Fintype.card ι : ℝ) / ∑ i : ι, x i := by
    rw [sampleMean_apply, inv_div]
  rw [hinv_eq]
  have hineq := neg_mul_add_mul_log_le hsum hn_pos hθ
  have hcancel : -(∑ i : ι, x i) * ((Fintype.card ι : ℝ) / ∑ i : ι, x i) =
      -(Fintype.card ι : ℝ) := by field_simp [hsum.ne']
  linarith

/-- Product representation of the continuous uniform $(0, \theta)$ likelihood. -/
theorem likelihood_uniform_eq {ι : Type*} [Fintype ι] [Nonempty ι] {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (θ : ℝ) :
    likelihood uniformPDFReal θ x =
      if Finset.univ.sup' Finset.univ_nonempty x ≤ θ then θ⁻¹ ^ Fintype.card ι else 0 := by
  rw [likelihood_apply]
  split_ifs with hmax
  · have hle : ∀ i : ι, x i ≤ θ := fun i ↦
      le_trans (Finset.le_sup' x (Finset.mem_univ i)) hmax
    simp [uniformPDFReal_apply, hx, hle]
  · rw [Finset.sup'_le_iff] at hmax
    push Not at hmax
    rcases hmax with ⟨i₀, _, hi₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [uniformPDFReal_apply, hi₀.not_ge])

/-- Refutation of the Uniform $(0, \theta)$ MLE stationary-point step: `-n / θ^(n+1) ≠ 0`. -/
theorem uniform_mle_deriv_erratum_refutation {n : ℕ} (hn : 0 < n) {θ : ℝ} (hθ : 0 < θ) :
    HasDerivAt (fun t : ℝ ↦ t⁻¹ ^ n) (-(n : ℝ) / θ ^ (n + 1)) θ ∧
    -(n : ℝ) / θ ^ (n + 1) < 0 ∧
    -(n : ℝ) / θ ^ (n + 1) ≠ 0 := by
  have hd : HasDerivAt (fun t : ℝ ↦ t⁻¹ ^ n) (-(n : ℝ) / θ ^ (n + 1)) θ := by
    rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨m, rfl⟩
    have h1 := (hasDerivAt_inv hθ.ne').pow (m + 1)
    convert h1 using 1
    simp only [Nat.add_sub_cancel, inv_pow, Nat.succ_eq_add_one]
    push_cast
    field_simp [hθ.ne']
    ring
  have hneg : -(n : ℝ) / θ ^ (n + 1) < 0 := by
    have hpos : 0 < (n : ℝ) / θ ^ (n + 1) :=
      div_pos (Nat.cast_pos.mpr hn) (pow_pos hθ _)
    rw [neg_div]
    linarith
  exact ⟨hd, hneg, hneg.ne⟩

/-- Sharp Uniform $(0, \theta)$ MLE: `max x_i` maximizes the likelihood on $(0, \infty)$. -/
theorem isMLE_uniform {ι : Type*} [Fintype ι] [Nonempty ι] {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hmax_pos : 0 < Finset.univ.sup' Finset.univ_nonempty x) :
    IsMLE uniformPDFReal x (Set.Ioi 0) (Finset.univ.sup' Finset.univ_nonempty x) := by
  set m := Finset.univ.sup' Finset.univ_nonempty x
  refine ⟨hmax_pos, fun θ (hθ : 0 < θ) ↦ ?_⟩
  simp only [Set.mem_ofPred_eq]
  rw [likelihood_uniform_eq hx θ, likelihood_uniform_eq hx m, ite_eq_left le_rfl]
  split_ifs with hle
  · exact pow_le_pow_left₀ (inv_nonneg.mpr hθ.le) (inv_anti₀ hmax_pos hle) _
  · exact pow_nonneg (inv_nonneg.mpr hmax_pos.le) _

end MLE

/-! ### 3. Method of Moments -/
section MethodOfMoments

/-- The $k$-th raw moment $\mathbb{E}[X^k]$ of a random variable `X` under `P`. -/
noncomputable def kthMoment {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℝ) (P : Measure Ω) (k : ℕ) : ℝ :=
  ∫ ω, X ω ^ k ∂P

/-- Definitional unfolding of `kthMoment`. -/
theorem kthMoment_def {Ω : Type*} [MeasurableSpace Ω] :
    (kthMoment : (Ω → ℝ) → Measure Ω → ℕ → ℝ) = fun X P k ↦ ∫ ω, X ω ^ k ∂P := by rfl

/-- Pointwise evaluation of `kthMoment`. -/
@[simp] theorem kthMoment_apply {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℝ) (P : Measure Ω) (k : ℕ) :
    kthMoment X P k = ∫ ω, X ω ^ k ∂P := by rfl

/-- The $k$-th moment $\mathbb{E}[(X - c)^k]$ of `X` about a scalar `c`. -/
noncomputable def kthCentralMoment {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℝ) (P : Measure Ω) (c : ℝ) (k : ℕ) : ℝ :=
  ∫ ω, (X ω - c) ^ k ∂P

/-- Definitional unfolding of `kthCentralMoment`. -/
theorem kthCentralMoment_def {Ω : Type*} [MeasurableSpace Ω] :
    (kthCentralMoment : (Ω → ℝ) → Measure Ω → ℝ → ℕ → ℝ) =
      fun X P c k ↦ ∫ ω, (X ω - c) ^ k ∂P := by rfl

/-- Pointwise evaluation of `kthCentralMoment`. -/
@[simp] theorem kthCentralMoment_apply {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℝ) (P : Measure Ω) (c : ℝ) (k : ℕ) :
    kthCentralMoment X P c k = ∫ ω, (X ω - c) ^ k ∂P := by rfl

/-- The second moment about the mean equals the variance. -/
theorem kthCentralMoment_two_eq_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : MemLp X 2 P) :
    kthCentralMoment X P (kthMoment X P 1) 2 = Var[X; P] := by
  simp only [kthCentralMoment_apply, kthMoment_apply, pow_one]
  exact (variance_eq_integral hX.aemeasurable).symm

/-- The $k$-th sample moment $\frac{1}{n} \sum_{i=1}^n x_i^k$. -/
noncomputable def kthSampleMoment {ι : Type*} [Fintype ι] (k : ℕ) (x : ι → ℝ) : ℝ :=
  sampleMean (fun i ↦ x i ^ k)

/-- Definitional unfolding of `kthSampleMoment`. -/
theorem kthSampleMoment_def {ι : Type*} [Fintype ι] :
    (kthSampleMoment : ℕ → (ι → ℝ) → ℝ) = fun k x ↦ sampleMean (fun i ↦ x i ^ k) := by rfl

/-- Pointwise evaluation of `kthSampleMoment`. -/
@[simp] theorem kthSampleMoment_apply {ι : Type*} [Fintype ι] (k : ℕ) (x : ι → ℝ) :
    kthSampleMoment k x = sampleMean (fun i ↦ x i ^ k) := by rfl

/-- The first sample moment is the sample mean. -/
theorem kthSampleMoment_one {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    kthSampleMoment 1 x = sampleMean x := by
  simp [kthSampleMoment_apply]

/-- The $k$-th sample moment about a scalar `c`: $\frac{1}{n} \sum_{i=1}^n (x_i - c)^k$. -/
noncomputable def kthSampleMomentAbout {ι : Type*} [Fintype ι]
    (c : ℝ) (k : ℕ) (x : ι → ℝ) : ℝ :=
  sampleMean (fun i ↦ (x i - c) ^ k)

/-- Definitional unfolding of `kthSampleMomentAbout`. -/
theorem kthSampleMomentAbout_def {ι : Type*} [Fintype ι] :
    (kthSampleMomentAbout : ℝ → ℕ → (ι → ℝ) → ℝ) =
      fun c k x ↦ sampleMean (fun i ↦ (x i - c) ^ k) := by rfl

/-- Pointwise evaluation of `kthSampleMomentAbout`. -/
@[simp] theorem kthSampleMomentAbout_apply {ι : Type*} [Fintype ι]
    (c : ℝ) (k : ℕ) (x : ι → ℝ) :
    kthSampleMomentAbout c k x = sampleMean (fun i ↦ (x i - c) ^ k) := by rfl

/-- The second sample moment about the sample mean equals the population-normalized sample
variance. -/
theorem kthSampleMomentAbout_sampleMean_two {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    kthSampleMomentAbout (sampleMean x) 2 x = sampleVariance x := by
  rw [kthSampleMomentAbout_apply, sampleMean_apply, sampleVariance_def, sampleCentralMoment_def]

/-- First moment of a continuous uniform random variable on $[0, \theta]$ is $\theta / 2$. -/
theorem kthMoment_one_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {θ : ℝ} (hθ : 0 < θ) (hu : MeasureTheory.pdf.IsUniform X (Set.Icc 0 θ) P) :
    kthMoment X P 1 = θ / 2 := by
  simp only [kthMoment_apply, pow_one, hu.integral_eq, Real.volume_Icc, sub_zero]
  rw [← ENNReal.ofReal_inv_of_pos hθ, ENNReal.toReal_ofReal (inv_nonneg.mpr hθ.le),
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hθ.le,
    integral_id]
  field_simp [hθ.ne']
  ring

/-- Method-of-moments equation for $\mathrm{Unif}(0, \theta)$ yields
$\hat\theta_{\mathrm{MoM}} = 2\bar{x}$. -/
theorem uniform_mom_eq_iff {ι : Type*} [Fintype ι] (x : ι → ℝ) (θ : ℝ) :
    θ / 2 = kthSampleMoment 1 x ↔ θ = 2 * sampleMean x := by
  rw [kthSampleMoment_one]; constructor <;> intro h <;> linarith

/-- Concrete sample `![1, 3]` where the Uniform MoM estimate `4` differs from the MLE `3`. -/
theorem uniform_mom_ne_mle_example :
    let x : Fin 2 → ℝ := ![1, 3]
    2 * sampleMean x = 4 ∧
    Finset.univ.sup' Finset.univ_nonempty x = 3 ∧
    2 * sampleMean x ≠ Finset.univ.sup' Finset.univ_nonempty x := by
  dsimp only
  have hm : 2 * sampleMean (![1, 3] : Fin 2 → ℝ) = 4 := by
    simp [sampleMean_apply, Fin.sum_univ_two]; norm_num
  have hsup : Finset.univ.sup' Finset.univ_nonempty (![1, 3] : Fin 2 → ℝ) = 3 := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]; intro i _; fin_cases i <;> norm_num
    · exact le_trans (by norm_num) (Finset.le_sup' (![1, 3] : Fin 2 → ℝ) (Finset.mem_univ 1))
  exact ⟨hm, hsup, by rw [hm, hsup]; norm_num⟩

/-- First moment of $\mathrm{Exp}(\theta)$ is $\theta^{-1}$ (from `integral_id_expMeasure`). -/
theorem kthMoment_one_exponential {θ : ℝ} (hθ : 0 < θ) :
    kthMoment id (expMeasure θ) 1 = θ⁻¹ := by
  simpa [kthMoment_apply] using TauCeti.Probability.integral_id_expMeasure hθ

/-- Method-of-moments equation for $\mathrm{Exp}(\theta)$ yields
$\hat\theta_{\mathrm{MoM}} = \bar{x}^{-1}$, matching the sharp MLE. -/
theorem exponential_mom_eq_iff {ι : Type*} [Fintype ι] {x : ι → ℝ} {θ : ℝ}
    (hθ : 0 < θ) (hx : 0 < sampleMean x) :
    θ⁻¹ = kthSampleMoment 1 x ↔ θ = (sampleMean x)⁻¹ := by
  rw [kthSampleMoment_one]
  constructor <;> intro h <;> field_simp [hθ.ne', hx.ne'] at h ⊢ <;> linarith

/-- First moment of $\mathrm{Pois}(\theta)$ is $\theta$
(from `integral_id_map_cast_poissonMeasure`). -/
theorem kthMoment_one_poisson (θ : ℝ≥0) :
    kthMoment id Po(ℝ, θ) 1 = (θ : ℝ) := by
  simp [kthMoment_apply]

/-- Method-of-moments equation for $\mathrm{Pois}(\theta)$ yields
$\hat\theta_{\mathrm{MoM}} = \bar{x}$, matching the MLE. -/
theorem poisson_mom_eq_iff {ι : Type*} [Fintype ι] (x : ι → ℝ) (θ : ℝ) :
    θ = kthSampleMoment 1 x ↔ θ = sampleMean x := by
  rw [kthSampleMoment_one]

end MethodOfMoments

/-! ### 4. Beta, Dirichlet, and MAP Estimation -/
section BetaDirichletMAP

/-- Closed-form mode of the Beta distribution: for $\alpha > 1$ and $\beta > 1$,
$(\alpha - 1) / (\alpha + \beta - 2)$ maximizes `betaPDFReal α β` on $[0, 1]$ (and on `ℝ`). -/
theorem betaPDFReal_mode {α β : ℝ} (hα : 1 < α) (hβ : 1 < β) :
    ((α - 1) / (α + β - 2)) ∈ Set.Ioo (0 : ℝ) 1 ∧
    IsMaxOn (betaPDFReal α β) (Set.Icc 0 1) ((α - 1) / (α + β - 2)) := by
  have ha : 0 < α - 1 := sub_pos.mpr hα
  have hb : 0 < β - 1 := sub_pos.mpr hβ
  have hab : (α - 1) + (β - 1) = α + β - 2 := by ring
  have hden : 0 < α + β - 2 := by linarith
  have hm0 : 0 < (α - 1) / (α + β - 2) := div_pos ha hden
  have hm1 : (α - 1) / (α + β - 2) < 1 := (div_lt_one hden).mpr (by linarith)
  have hB : 0 < 1 / beta α β := one_div_pos.mpr (beta_pos (by linarith) (by linarith))
  refine ⟨⟨hm0, hm1⟩, fun x ⟨hx0, hx1⟩ ↦ ?_⟩
  simp only [Set.mem_ofPred_eq]
  rw [betaPDFReal, betaPDFReal]
  nth_rw 2 [ite_eq_left ⟨hm0, hm1⟩]
  split_ifs with hx
  · have hineq := rpow_mul_one_sub_rpow_le ha hb hx0 hx1
    have h1sub : 1 - (α - 1) / (α + β - 2) = (β - 1) / (α + β - 2) := by
      field_simp [hden.ne']; ring
    rw [hab] at hineq
    rw [h1sub, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left hineq hB.le
  · exact mul_nonneg (mul_nonneg hB.le (Real.rpow_pos_of_pos hm0 _).le)
      (Real.rpow_pos_of_pos (sub_pos.mpr hm1) _).le

/-- $\mathrm{Beta}(1, 1)$ has constant density $1$ on $(0, 1)$ (no unique mode). -/
theorem betaPDFReal_one_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    betaPDFReal 1 1 x = 1 := by
  have hB : beta 1 1 = 1 := by
    rw [beta, Real.Gamma_one, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]; norm_num
  simp [betaPDFReal, hx0, hx1, hB]

/-- $\mathrm{Beta}(2, 2)$ has mode $1 / 2$ on $[0, 1]$. -/
theorem betaPDFReal_mode_two_two :
    IsMaxOn (betaPDFReal 2 2) (Set.Icc 0 1) (1 / 2) := by
  have h := (betaPDFReal_mode (by norm_num : (1 : ℝ) < 2) (by norm_num : (1 : ℝ) < 2)).2
  have hval : ((2 : ℝ) - 1) / (2 + 2 - 2) = 1 / 2 := by norm_num
  rwa [hval] at h

/-- Coin-flip Beta belief examples: modes of `Beta(9, 3)`, `Beta(81, 21)`, and `Beta(3, 4)`. -/
theorem betaPDFReal_coin_examples :
    IsMaxOn (betaPDFReal 9 3) (Set.Icc 0 1) (4 / 5) ∧
    IsMaxOn (betaPDFReal 81 21) (Set.Icc 0 1) (4 / 5) ∧
    IsMaxOn (betaPDFReal 3 4) (Set.Icc 0 1) (2 / 5) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := (betaPDFReal_mode (by norm_num : (1 : ℝ) < 9) (by norm_num : (1 : ℝ) < 3)).2
    have hval : ((9 : ℝ) - 1) / (9 + 3 - 2) = 4 / 5 := by norm_num
    rwa [hval] at h
  · have h := (betaPDFReal_mode (by norm_num : (1 : ℝ) < 81) (by norm_num : (1 : ℝ) < 21)).2
    have hval : ((81 : ℝ) - 1) / (81 + 21 - 2) = 4 / 5 := by norm_num
    rwa [hval] at h
  · have h := (betaPDFReal_mode (by norm_num : (1 : ℝ) < 3) (by norm_num : (1 : ℝ) < 4)).2
    have hval : ((3 : ℝ) - 1) / (3 + 4 - 2) = 2 / 5 := by norm_num
    rwa [hval] at h

/-- The closed probability simplex
$\Delta(\iota) = \{x \in \mathbb{R}^\iota \mid x_i \ge 0,\; \sum_i x_i = 1\}$. -/
def probSimplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

/-- Definitional unfolding of `probSimplex`. -/
theorem probSimplex_def (ι : Type*) [Fintype ι] :
    probSimplex ι = {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} := by rfl

/-- Membership characterization of `probSimplex`. -/
@[simp] theorem mem_probSimplex_iff {ι : Type*} [Fintype ι] {x : ι → ℝ} :
    x ∈ probSimplex ι ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 := by rfl

/-- Multivariate Beta function
$B(\alpha) = (\prod_i \Gamma(\alpha_i)) / \Gamma(\sum_i \alpha_i)$. -/
noncomputable def dirichletBeta {ι : Type*} [Fintype ι] (α : ι → ℝ) : ℝ :=
  (∏ i, Real.Gamma (α i)) / Real.Gamma (∑ i, α i)

/-- Definitional unfolding of `dirichletBeta`. -/
theorem dirichletBeta_def {ι : Type*} [Fintype ι] :
    (dirichletBeta : (ι → ℝ) → ℝ) = fun α ↦ (∏ i, Real.Gamma (α i)) / Real.Gamma (∑ i, α i) := by
  rfl

/-- Positivity of the multivariate Beta function for positive parameters. -/
theorem dirichletBeta_pos {ι : Type*} [Fintype ι] [Nonempty ι] {α : ι → ℝ}
    (hα : ∀ i, 0 < α i) : 0 < dirichletBeta α := by
  rw [dirichletBeta_def]
  exact div_pos (Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (hα i))
    (Real.Gamma_pos_of_pos (Finset.sum_pos (fun i _ ↦ hα i) Finset.univ_nonempty))

/-- Dirichlet density on the finite probability simplex $\Delta(\iota)$. -/
noncomputable def dirichletPDFReal {ι : Type*} [Fintype ι] (α : ι → ℝ) (x : ι → ℝ) : ℝ :=
  (probSimplex ι).indicator (fun y ↦ (dirichletBeta α)⁻¹ * ∏ i, y i ^ (α i - 1)) x

/-- Definitional unfolding of `dirichletPDFReal`. -/
theorem dirichletPDFReal_def {ι : Type*} [Fintype ι] :
    (dirichletPDFReal : (ι → ℝ) → (ι → ℝ) → ℝ) = fun α x ↦
      (probSimplex ι).indicator (fun y ↦ (dirichletBeta α)⁻¹ * ∏ i, y i ^ (α i - 1)) x := by
  rfl

/-- Pointwise evaluation of `dirichletPDFReal`. -/
@[simp] theorem dirichletPDFReal_apply {ι : Type*} [Fintype ι] (α x : ι → ℝ) :
    dirichletPDFReal α x =
      (probSimplex ι).indicator (fun y ↦ (dirichletBeta α)⁻¹ * ∏ i, y i ^ (α i - 1)) x := by
  rfl

/-- On the open Dirichlet chart, `dirichletPDFReal` coincides with TauCeti's
`dirichletChartPDFReal`. -/
theorem dirichletPDFReal_eq_dirichletChartPDFReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → ℝ) (i₀ : ι) {u : {i // i ≠ i₀} → ℝ}
    (hu : u ∈ TauCeti.Probability.dirichletChartRegion i₀) :
    dirichletPDFReal α (fun i ↦ TauCeti.Probability.dirichletChart i₀ u i) =
      TauCeti.Probability.dirichletChartPDFReal α i₀ u := by
  have hmem : (fun i ↦ TauCeti.Probability.dirichletChart i₀ u i) ∈ probSimplex ι :=
    ⟨fun i ↦ (TauCeti.Probability.dirichletChart_pos hu i).le,
      TauCeti.Probability.sum_dirichletChart i₀ u⟩
  rw [dirichletPDFReal_apply, Set.indicator_of_mem hmem,
    TauCeti.Probability.dirichletChartPDFReal_of_mem α hu, dirichletBeta_def, inv_div]
  have hsplit : ∏ i : ι, (TauCeti.Probability.dirichletChart i₀ u i) ^ (α i - 1) =
      (∏ j : {i // i ≠ i₀}, u j ^ (α j - 1)) * (1 - ∑ j, u j) ^ (α i₀ - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      TauCeti.Probability.dirichletChart_apply_self, mul_comm]
    congr 1
    refine (Finset.prod_nbij (fun j : {i // i ≠ i₀} ↦ (j : ι))
      (fun j _ ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun i hi ↦ ⟨⟨i, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩)
      (fun j _ ↦ by rw [TauCeti.Probability.dirichletChart_apply_coe])).symm
  rw [hsplit, mul_assoc]

/-- Closed-form mode of the Dirichlet density on the simplex for $\alpha_i > 1$. -/
theorem dirichletPDFReal_mode {ι : Type*} [Fintype ι] [Nonempty ι] {α : ι → ℝ}
    (hα : ∀ i, 1 < α i) :
    let xMode : ι → ℝ := fun i ↦ (α i - 1) / (∑ j, α j - (Fintype.card ι : ℝ))
    xMode ∈ probSimplex ι ∧ IsMaxOn (dirichletPDFReal α) (probSimplex ι) xMode := by
  dsimp only
  set w : ι → ℝ := fun i ↦ α i - 1
  have hw : ∀ i, 0 < w i := fun i ↦ sub_pos.mpr (hα i)
  have hsum_w : ∑ j : ι, w j = ∑ j, α j - (Fintype.card ι : ℝ) := by
    simp [w, Finset.sum_sub_distrib]
  have hW : 0 < ∑ j, α j - (Fintype.card ι : ℝ) := by
    rw [← hsum_w]; exact Finset.sum_pos (fun j _ ↦ hw j) Finset.univ_nonempty
  have hmem : (fun i ↦ (α i - 1) / (∑ j, α j - (Fintype.card ι : ℝ))) ∈ probSimplex ι := by
    refine ⟨fun i ↦ div_nonneg (hw i).le hW.le, ?_⟩
    rw [← Finset.sum_div, ← hsum_w, div_self (by rw [hsum_w]; exact hW.ne')]
  refine ⟨hmem, fun x hx ↦ ?_⟩
  simp only [Set.mem_ofPred_eq]
  rw [dirichletPDFReal_apply, Set.indicator_of_mem hx, dirichletPDFReal_apply,
    Set.indicator_of_mem hmem]
  have hB : 0 < (dirichletBeta α)⁻¹ :=
    inv_pos.mpr (dirichletBeta_pos fun i ↦ lt_trans zero_lt_one (hα i))
  refine mul_le_mul_of_nonneg_left ?_ hB.le
  simpa [w, hsum_w] using prod_rpow_le_simplex hw hx.1 hx.2

/-- `θ₀` is a maximum a posteriori (MAP) estimate on `S` for prior `prior`, model `pmf`, and
sample `x`. -/
def IsMAP {Θ α ι : Type*} [Fintype ι] (prior : Θ → ℝ) (pmf : Θ → α → ℝ)
    (x : ι → α) (S : Set Θ) (θ₀ : Θ) : Prop :=
  θ₀ ∈ S ∧ IsMaxOn (fun θ ↦ prior θ * likelihood pmf θ x) S θ₀

/-- Definitional unfolding of `IsMAP`. -/
theorem isMAP_def {Θ α ι : Type*} [Fintype ι] :
    (IsMAP : (Θ → ℝ) → (Θ → α → ℝ) → (ι → α) → Set Θ → Θ → Prop) =
      fun prior pmf x S θ₀ ↦ θ₀ ∈ S ∧ IsMaxOn (fun θ ↦ prior θ * likelihood pmf θ x) S θ₀ := by
  rfl

/-- Characterization of `IsMAP`. -/
@[simp] theorem isMAP_iff {Θ α ι : Type*} [Fintype ι] (prior : Θ → ℝ) (pmf : Θ → α → ℝ)
    (x : ι → α) (S : Set Θ) (θ₀ : Θ) :
    IsMAP prior pmf x S θ₀ ↔
      θ₀ ∈ S ∧ IsMaxOn (fun θ ↦ prior θ * likelihood pmf θ x) S θ₀ := by
  rfl

/-- Under a positive constant (uniform) prior on `S`, MAP and MLE coincide. -/
theorem isMAP_const_prior_iff_isMLE {Θ α ι : Type*} [Fintype ι] {pmf : Θ → α → ℝ} {x : ι → α}
    {S : Set Θ} {c : ℝ} (hc : 0 < c) {θ₀ : Θ} :
    IsMAP (fun _ ↦ c) pmf x S θ₀ ↔ IsMLE pmf x S θ₀ := by
  refine and_congr_right fun _ ↦ ⟨fun h θ hθ ↦ ?_, fun h θ hθ ↦ ?_⟩
  · exact le_of_mul_le_mul_left (h hθ) hc
  · exact mul_le_mul_of_nonneg_left (h hθ) hc.le

/-- Finite-prior uniform example on `{0.2, 0.5, 0.7}` with sample `(0, 0, 1, 1, 0)`:
`MLE = MAP = 0.5`, together with refutation of the exponent typo `(1/3) * 0.7 * 0.3^3 = 0.00441`. -/
theorem finite_prior_uniform_example :
    let x : Fin 5 → ℕ := ![0, 0, 1, 1, 0]
    let S : Set ℝ := {0.2, 0.5, 0.7}
    (∀ θ : ℝ, likelihood bernoulliPMF θ x = θ ^ 2 * (1 - θ) ^ 3) ∧
    IsMLE bernoulliPMF x S 0.5 ∧
    IsMAP (fun _ ↦ (1 / 3 : ℝ)) bernoulliPMF x S 0.5 ∧
    ((1 / 3 : ℝ) * 0.7 * 0.3 ^ 3 = 0.0063 ∧ (0.0063 : ℝ) ≠ 0.00441 ∧
      (1 / 3 : ℝ) * 0.7 ^ 2 * 0.3 ^ 3 = 0.00441) := by
  dsimp only
  have hlik : ∀ θ : ℝ, likelihood bernoulliPMF θ (![0, 0, 1, 1, 0] : Fin 5 → ℕ) =
      θ ^ 2 * (1 - θ) ^ 3 := fun θ ↦ by simp [likelihood_apply, Fin.prod_univ_five]; ring
  have hmle : IsMLE bernoulliPMF (![0, 0, 1, 1, 0] : Fin 5 → ℕ) {0.2, 0.5, 0.7} 0.5 := by
    refine ⟨by simp, fun θ hθ ↦ ?_⟩
    simp only [Set.mem_ofPred_eq]
    rw [hlik θ, hlik 0.5]
    rcases hθ with rfl | rfl | rfl <;> norm_num
  have hmap : IsMAP (fun _ ↦ (1 / 3 : ℝ)) bernoulliPMF (![0, 0, 1, 1, 0] : Fin 5 → ℕ)
      {0.2, 0.5, 0.7} 0.5 :=
    (isMAP_const_prior_iff_isMLE (by norm_num : (0 : ℝ) < 1 / 3)).mpr hmle
  exact ⟨hlik, hmle, hmap, by norm_num, by norm_num, by norm_num⟩

/-- Finite-prior non-uniform example on `{0.2, 0.5, 0.7}` with sample `(0, 0, 1, 0)` and prior
`(0.10, 0.01, 0.89)`: sharp `MLE = 0.2 ≠ 0.7 = MAP`, refuting the decimal-place errors in
`L(0.2 | x)` (`0.1024 ≠ 0.01024`, whence `MLE ≠ 0.5`), `π(0.2) L(0.2 | x)` (`0.01024 ≠ 0.001024`),
and `π(0.7) L(0.7 | x)` (`0.016821 ≠ 0.16821`). -/
theorem finite_prior_nonuniform_example :
    let x : Fin 4 → ℕ := ![0, 0, 1, 0]
    let S : Set ℝ := {0.2, 0.5, 0.7}
    let prior : ℝ → ℝ := fun θ ↦ if θ = 0.2 then 0.10 else if θ = 0.5 then 0.01 else 0.89
    (∀ θ : ℝ, likelihood bernoulliPMF θ x = θ * (1 - θ) ^ 3) ∧
    (¬ IsMLE bernoulliPMF x S 0.5 ∧ IsMLE bernoulliPMF x S 0.2) ∧
    IsMAP prior bernoulliPMF x S 0.7 ∧
    ((0.2 : ℝ) * 0.8 ^ 3 = 0.1024 ∧ (0.1024 : ℝ) ≠ 0.01024) ∧
    ((0.10 : ℝ) * 0.2 * 0.8 ^ 3 = 0.01024 ∧ (0.01024 : ℝ) ≠ 0.001024) ∧
    ((0.89 : ℝ) * 0.7 * 0.3 ^ 3 = 0.016821 ∧ (0.016821 : ℝ) ≠ 0.16821) := by
  dsimp only
  have hlik : ∀ θ : ℝ, likelihood bernoulliPMF θ (![0, 0, 1, 0] : Fin 4 → ℕ) =
      θ * (1 - θ) ^ 3 := fun θ ↦ by simp [likelihood_apply, Fin.prod_univ_four]; ring
  have hnot : ¬ IsMLE bernoulliPMF (![0, 0, 1, 0] : Fin 4 → ℕ) {0.2, 0.5, 0.7} 0.5 := by
    intro h
    have hle := h.2 (by simp : (0.2 : ℝ) ∈ ({0.2, 0.5, 0.7} : Set ℝ))
    simp only [Set.mem_ofPred_eq] at hle
    rw [hlik 0.2, hlik 0.5] at hle
    norm_num at hle
  have hmle : IsMLE bernoulliPMF (![0, 0, 1, 0] : Fin 4 → ℕ) {0.2, 0.5, 0.7} 0.2 := by
    refine ⟨by simp, fun θ hθ ↦ ?_⟩
    simp only [Set.mem_ofPred_eq]
    rw [hlik θ, hlik 0.2]
    rcases hθ with rfl | rfl | rfl <;> norm_num
  have hmap : IsMAP (fun θ ↦ if θ = 0.2 then 0.10 else if θ = 0.5 then 0.01 else 0.89)
      bernoulliPMF (![0, 0, 1, 0] : Fin 4 → ℕ) {0.2, 0.5, 0.7} 0.7 := by
    refine ⟨by simp, fun θ hθ ↦ ?_⟩
    simp only [Set.mem_ofPred_eq]
    rw [hlik θ, hlik 0.7]
    rcases hθ with rfl | rfl | rfl <;> norm_num
  exact ⟨hlik, ⟨hnot, hmle⟩, hmap, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩⟩

end BetaDirichletMAP

end Papers.arxiv_2401_08622
