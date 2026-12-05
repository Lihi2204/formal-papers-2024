module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Taha Sant'Ana, Hui Liu, "Two-spinon
   effects on the thermal Tonks-Girardeau gas", arXiv:2410.20929 (v4),
   https://arxiv.org/abs/2410.20929, DOI: https://doi.org/10.1088/1402-4896/ae24c1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_20929.BetheThermal
public import Papers.arxiv_2410_20929.TwoSpinonFormFactors
public import Papers.arxiv_2410_20929.NumericalQuadrature
public import PaperLib.Analysis.SpecialFunctions.GammaRatioAsymp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Two-Spinon Discretisation, Zero-Temperature Limit, and Gamma Scaling

Formalization of Subsections 4.2 (`Discretisation`, `main.tex:431–485`) and 4.3 (`Scaling`,
`main.tex:488–569`) of Sant'Ana and Liu (`arXiv:2410.20929v4`):

- Two-spinon excitation energy $\omega_{2\mathrm{sp}} = 2k_F^2 - h_1^2 - h_2^2$, momentum
  $k_{2\mathrm{sp}} = -h_1 - h_2$, rescaled form factor
  $\tilde{F}_{2\mathrm{sp}} = F_{2\mathrm{sp}} / \Omega(N, L)$, spectral sum $\Sigma_F$ over
  $N(N+1)/2$ hole pairs (`card_twoSpinonHolePairs`), two-spinon correlator
  $\mathcal{G}_{2\mathrm{sp}}(x, t)$, and the logarithmic product identity
  $\prod_{j > k} (\lambda_j - \lambda_k)^2 = \exp(\sum_{j \ne k} \log |\lambda_j - \lambda_k|)$
  together with its continuum $L \to \infty$ double-integral passage (`main.tex:447`, fn.).
- Strict monotonicity, continuity, and asymptotic limits of the thermal rapidity counting
  function, unique existence of discretized rapidities solving $N_{\mathrm{th}}(\mu_j) = j + 1/2$,
  antisymmetric midpoint symmetrization, and the zero-temperature ($\beta \to +\infty$)
  convergence to the Fermi sea rapidities
  $\lambda_j \to (2\pi / L)(j - (N + 1)/2)$ (`main.tex:456–466`).
- Exact finite-$N$ Gamma-function representation of $\tilde{F}_{2\mathrm{sp}}$ both on the
  unrescaled $1/L$ grid (`main.tex:522–532`) and on the $(2\pi / L)$-spaced Fermi-sea grid
  (`zeroTempHoleGrid`, `main.tex:466`, carrying the $(2\pi)^2$ normalization factor), the
  repaired Stirling $N^{-2}$ asymptotic scaling limit (repairing the spurious $e^{-1/2}$ factor at
  `main.tex:539` to the exact constant $1$), and the Euler reflection transformation
  (`main.tex:545`).

All declarations are proved using standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_20929

open Filter MeasureTheory Topology
open scoped BigOperators Nat

/-! ### 1. Two-Spinon Spectral Sum and Log-Product Identity (`main.tex:434–452, 512, 552`) -/

/-- Excitation energy $\omega_{2\mathrm{sp}} = 2k_F^2 - h_1^2 - h_2^2$ of a two-spinon state
with hole rapidities $h_1, h_2$ relative to Fermi momentum $k_F$ (`main.tex:438`). -/
def twoSpinonEnergy (kF h₁ h₂ : ℝ) : ℝ := 2 * kF ^ 2 - h₁ ^ 2 - h₂ ^ 2

/-- Unapplied defining equation for `twoSpinonEnergy`. -/
theorem twoSpinonEnergy_def :
    twoSpinonEnergy = fun kF h₁ h₂ ↦ 2 * kF ^ 2 - h₁ ^ 2 - h₂ ^ 2 := by
  unfold twoSpinonEnergy; rfl

/-- Evaluation of `twoSpinonEnergy`. -/
@[simp] theorem twoSpinonEnergy_apply (kF h₁ h₂ : ℝ) :
    twoSpinonEnergy kF h₁ h₂ = 2 * kF ^ 2 - h₁ ^ 2 - h₂ ^ 2 := by
  unfold twoSpinonEnergy; rfl

/-- Momentum $k_{2\mathrm{sp}} = -h_1 - h_2$ of a two-spinon state (`main.tex:438`). -/
def twoSpinonMomentum (h₁ h₂ : ℝ) : ℝ := -h₁ - h₂

/-- Unapplied defining equation for `twoSpinonMomentum`. -/
theorem twoSpinonMomentum_def : twoSpinonMomentum = fun h₁ h₂ ↦ -h₁ - h₂ := by
  unfold twoSpinonMomentum; rfl

/-- Evaluation of `twoSpinonMomentum`. -/
@[simp] theorem twoSpinonMomentum_apply (h₁ h₂ : ℝ) :
    twoSpinonMomentum h₁ h₂ = -h₁ - h₂ := by
  unfold twoSpinonMomentum; rfl

/-- Rescaled two-spinon form factor $\tilde{F}_{2\mathrm{sp}} = F_{2\mathrm{sp}} / \Omega(N, L)$
(`main.tex:512`). -/
def twoSpinonRescaledFormFactor {N : ℕ} (barmu : Fin (N + 1) → ℝ) (lam : Fin N → ℝ)
    (h₁ h₂ : ℝ) : ℝ :=
  ((∏ j : Fin N, (lam j - h₁) ^ 2) / dotProdDiff barmu h₁) *
    ((∏ j : Fin N, (lam j - h₂) ^ 2) / dotProdDiff barmu h₂) * (h₁ - h₂) ^ 2

/-- Unapplied defining equation for `twoSpinonRescaledFormFactor`. -/
theorem twoSpinonRescaledFormFactor_def :
    @twoSpinonRescaledFormFactor =
      fun {N : ℕ} (barmu : Fin (N + 1) → ℝ) (lam : Fin N → ℝ) (h₁ h₂ : ℝ) ↦
        ((∏ j : Fin N, (lam j - h₁) ^ 2) / dotProdDiff barmu h₁) *
          ((∏ j : Fin N, (lam j - h₂) ^ 2) / dotProdDiff barmu h₂) * (h₁ - h₂) ^ 2 := by
  unfold twoSpinonRescaledFormFactor; rfl

/-- Evaluation of `twoSpinonRescaledFormFactor`. -/
@[simp] theorem twoSpinonRescaledFormFactor_apply {N : ℕ} (barmu : Fin (N + 1) → ℝ)
    (lam : Fin N → ℝ) (h₁ h₂ : ℝ) :
    twoSpinonRescaledFormFactor barmu lam h₁ h₂ =
      ((∏ j : Fin N, (lam j - h₁) ^ 2) / dotProdDiff barmu h₁) *
        ((∏ j : Fin N, (lam j - h₂) ^ 2) / dotProdDiff barmu h₂) * (h₁ - h₂) ^ 2 := by
  unfold twoSpinonRescaledFormFactor; rfl

/-- Symmetry of `twoSpinonRescaledFormFactor` under exchanging $h_1$ and $h_2$. -/
theorem twoSpinonRescaledFormFactor_symm {N : ℕ} (barmu : Fin (N + 1) → ℝ) (lam : Fin N → ℝ)
    (h₁ h₂ : ℝ) :
    twoSpinonRescaledFormFactor barmu lam h₁ h₂ =
      twoSpinonRescaledFormFactor barmu lam h₂ h₁ := by
  simp only [twoSpinonRescaledFormFactor_apply]
  have hsq : (h₁ - h₂) ^ 2 = (h₂ - h₁) ^ 2 := by ring
  rw [hsq]; ring

/-- Nonnegativity of `twoSpinonRescaledFormFactor`. -/
theorem twoSpinonRescaledFormFactor_nonneg {N : ℕ} (barmu : Fin (N + 1) → ℝ) (lam : Fin N → ℝ)
    (h₁ h₂ : ℝ) : 0 ≤ twoSpinonRescaledFormFactor barmu lam h₁ h₂ := by
  rw [twoSpinonRescaledFormFactor_apply]
  exact mul_nonneg (mul_nonneg
    (div_nonneg (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _) (dotProdDiff_pos barmu h₁).le)
    (div_nonneg (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _) (dotProdDiff_pos barmu h₂).le))
    (sq_nonneg _)

/-- Exact factorization $F_{2\mathrm{sp}} = \Omega(N, L)\,\tilde{F}_{2\mathrm{sp}}$ linking
`twoSpinonDressedFormFactor` at $m = 0$ to `twoSpinonRescaledFormFactor` (`main.tex:443, 512`). -/
theorem twoSpinonFormFactor_eq_prefactor_mul_rescaled {N : ℕ}
    (barmu : Fin (N + 1) → ℝ) (lam : Fin N → ℝ) (h₁ h₂ L : ℝ) :
    twoSpinonDressedFormFactor barmu lam ![h₁, h₂] Fin.elim0 L =
      twoSpinonPrefactor barmu lam L * twoSpinonRescaledFormFactor barmu lam h₁ h₂ := by
  have hV_h : (∏ j : Fin 2, ∏ l ∈ Finset.Iio j,
      (![h₁, h₂] j - ![h₁, h₂] l) ^ 2) = (h₁ - h₂) ^ 2 := by
    rw [Fin.prod_univ_two, show Finset.Iio (0 : Fin 2) = ∅ by ext x; simp,
      show Finset.Iio (1 : Fin 2) = {0} by ext x; fin_cases x <;> simp]
    simp only [Finset.prod_empty, Finset.prod_singleton, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul]; ring
  rw [twoSpinonDressedFormFactor_apply, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, Fin.prod_univ_zero,
    Finset.prod_const_one, div_one]
  rw [hV_h, twoSpinonRescaledFormFactor_apply, mul_assoc]

/-- Sigma term $\Sigma_F := \sum_{i < j} \tilde{F}_{2\mathrm{sp}}(\bar{\mu}_i, \bar{\mu}_j)$
summing the rescaled form factors over all $N(N + 1)/2$ distinct hole pairs (`main.tex:552`). -/
def twoSpinonSigmaSum {N : ℕ} (barmu : Fin (N + 1) → ℝ) (lam : Fin N → ℝ) : ℝ :=
  ∑ j : Fin (N + 1), ∑ i ∈ Finset.Iio j,
    twoSpinonRescaledFormFactor barmu lam (barmu i) (barmu j)

/-- Unapplied defining equation for `twoSpinonSigmaSum`. -/
theorem twoSpinonSigmaSum_def :
    @twoSpinonSigmaSum = fun {N : ℕ} (barmu : Fin (N + 1) → ℝ) (lam : Fin N → ℝ) ↦
      ∑ j : Fin (N + 1), ∑ i ∈ Finset.Iio j,
        twoSpinonRescaledFormFactor barmu lam (barmu i) (barmu j) := by
  unfold twoSpinonSigmaSum; rfl

/-- Evaluation of `twoSpinonSigmaSum`. -/
@[simp] theorem twoSpinonSigmaSum_apply {N : ℕ} (barmu : Fin (N + 1) → ℝ) (lam : Fin N → ℝ) :
    twoSpinonSigmaSum barmu lam = ∑ j : Fin (N + 1), ∑ i ∈ Finset.Iio j,
      twoSpinonRescaledFormFactor barmu lam (barmu i) (barmu j) := by
  unfold twoSpinonSigmaSum; rfl

/-- Nonnegativity of `twoSpinonSigmaSum`. -/
theorem twoSpinonSigmaSum_nonneg {N : ℕ} (barmu : Fin (N + 1) → ℝ) (lam : Fin N → ℝ) :
    0 ≤ twoSpinonSigmaSum barmu lam := by
  rw [twoSpinonSigmaSum_apply]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    twoSpinonRescaledFormFactor_nonneg _ _ _ _

/-- The number of ordered hole pairs $i < j$ in `Fin (N + 1)` equals $N(N + 1)/2$. -/
theorem card_twoSpinonHolePairs (N : ℕ) :
    ∑ j : Fin (N + 1), (Finset.Iio j).card = N * (N + 1) / 2 := by
  simp only [Fin.card_Iio]
  rw [Fin.sum_univ_eq_sum_range (fun x ↦ x), Finset.sum_range_id, Nat.add_sub_cancel,
    Nat.mul_comm]

/-- Two-spinon dynamical correlation function
$\mathcal{G}_{2\mathrm{sp}}(x, t) =
\sum_{i < j} e^{i(\omega_{2\mathrm{sp}} t - k_{2\mathrm{sp}} x)}
F_{2\mathrm{sp}}(\bar{\mu}_i, \bar{\mu}_j)$ (`main.tex:434`). -/
def twoSpinonCorrelator (kF L : ℝ) {N : ℕ} (barmu : Fin (N + 1) → ℝ) (lam : Fin N → ℝ)
    (x t : ℝ) : ℂ :=
  ∑ j : Fin (N + 1), ∑ i ∈ Finset.Iio j,
    Complex.exp (Complex.I * ((twoSpinonEnergy kF (barmu i) (barmu j) * t -
      twoSpinonMomentum (barmu i) (barmu j) * x : ℝ) : ℂ)) *
      ((twoSpinonDressedFormFactor barmu lam ![barmu i, barmu j] Fin.elim0 L : ℝ) : ℂ)

/-- Unapplied defining equation for `twoSpinonCorrelator`. -/
theorem twoSpinonCorrelator_def :
    @twoSpinonCorrelator =
      fun (kF L : ℝ) {N : ℕ} (barmu : Fin (N + 1) → ℝ) (lam : Fin N → ℝ) (x t : ℝ) ↦
        ∑ j : Fin (N + 1), ∑ i ∈ Finset.Iio j,
          Complex.exp (Complex.I * ((twoSpinonEnergy kF (barmu i) (barmu j) * t -
            twoSpinonMomentum (barmu i) (barmu j) * x : ℝ) : ℂ)) *
            ((twoSpinonDressedFormFactor barmu lam ![barmu i, barmu j] Fin.elim0 L : ℝ) : ℂ) := by
  unfold twoSpinonCorrelator; rfl

/-- Evaluation of `twoSpinonCorrelator`. -/
@[simp] theorem twoSpinonCorrelator_apply (kF L : ℝ) {N : ℕ} (barmu : Fin (N + 1) → ℝ)
    (lam : Fin N → ℝ) (x t : ℝ) :
    twoSpinonCorrelator kF L barmu lam x t =
      ∑ j : Fin (N + 1), ∑ i ∈ Finset.Iio j,
        Complex.exp (Complex.I * ((twoSpinonEnergy kF (barmu i) (barmu j) * t -
          twoSpinonMomentum (barmu i) (barmu j) * x : ℝ) : ℂ)) *
          ((twoSpinonDressedFormFactor barmu lam ![barmu i, barmu j] Fin.elim0 L : ℝ) : ℂ) := by
  unfold twoSpinonCorrelator; rfl

/-- At $x = 0, t = 0$, the two-spinon correlator equals $\Omega(N, L)\,\Sigma_F$ (`main.tex:434,
510, 552`). -/
theorem twoSpinonCorrelator_zero_zero (kF L : ℝ) {N : ℕ}
    (barmu : Fin (N + 1) → ℝ) (lam : Fin N → ℝ) :
    twoSpinonCorrelator kF L barmu lam 0 0 =
      ((twoSpinonPrefactor barmu lam L * twoSpinonSigmaSum barmu lam : ℝ) : ℂ) := by
  simp only [twoSpinonCorrelator_apply, mul_zero, sub_self, Complex.ofReal_zero,
    Complex.exp_zero, one_mul, twoSpinonFormFactor_eq_prefactor_mul_rescaled,
    Complex.ofReal_mul, ← Finset.mul_sum, twoSpinonSigmaSum_apply, Complex.ofReal_sum]

private lemma erase_eq_Iio_union_Ioi {N : ℕ} (j : Fin N) :
    Finset.univ.erase j = Finset.Iio j ∪ Finset.Ioi j := by
  ext k; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
    Finset.mem_Iio, Finset.mem_Ioi]; exact ne_iff_lt_or_gt

private lemma sum_Ioi_eq_sum_Iio {N : ℕ} (F : Fin N → Fin N → ℝ) :
    (∑ j : Fin N, ∑ k ∈ Finset.Ioi j, F j k) = ∑ k : Fin N, ∑ j ∈ Finset.Iio k, F j k := by
  have h1 (j : Fin N) : ∑ k ∈ Finset.Ioi j, F j k = ∑ k : Fin N, if j < k then F j k else 0 := by
    rw [← Finset.sum_filter]; congr 1; ext k; simp
  have h2 (k : Fin N) : ∑ j ∈ Finset.Iio k, F j k = ∑ j : Fin N, if j < k then F j k else 0 := by
    rw [← Finset.sum_filter]; congr 1; ext j; simp
  simp_rw [h1, h2]; exact Finset.sum_comm

/-- Logarithmic product identity $\prod_{j > k} (\lambda_j - \lambda_k)^2 =
\exp\!\left(\sum_{j \ne k} \log |\lambda_j - \lambda_k|\right)$ for pairwise distinct rapidities
(`main.tex:447`, fn.). -/
theorem prod_sub_sq_eq_exp_sum_log_abs {N : ℕ} {lam : Fin N → ℝ}
    (hlam : Function.Injective lam) :
    (∏ j : Fin N, ∏ k ∈ Finset.Iio j, (lam j - lam k) ^ 2) =
      Real.exp (∑ j : Fin N, ∑ k ∈ Finset.univ.erase j, Real.log |lam j - lam k|) := by
  have hpos : ∀ j : Fin N, ∀ k ∈ Finset.Iio j, 0 < (lam j - lam k) ^ 2 := fun j k hk ↦
    sq_pos_of_ne_zero (sub_ne_zero.mpr (hlam.ne (Finset.mem_Iio.mp hk).ne'))
  have hP_pos : 0 < ∏ j : Fin N, ∏ k ∈ Finset.Iio j, (lam j - lam k) ^ 2 :=
    Finset.prod_pos fun j _ ↦ Finset.prod_pos fun k hk ↦ hpos j k hk
  have hlogP : Real.log (∏ j : Fin N, ∏ k ∈ Finset.Iio j, (lam j - lam k) ^ 2) =
      2 * ∑ j : Fin N, ∑ k ∈ Finset.Iio j, Real.log |lam j - lam k| := by
    rw [Real.log_prod fun j _ ↦ (Finset.prod_pos fun k hk ↦ hpos j k hk).ne', Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.log_prod fun k hk ↦ (hpos j k hk).ne', Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← sq_abs, Real.log_pow]; push_cast; ring
  have hsplit : (∑ j : Fin N, ∑ k ∈ Finset.univ.erase j, Real.log |lam j - lam k|) =
      (∑ j : Fin N, ∑ k ∈ Finset.Iio j, Real.log |lam j - lam k|) +
        ∑ j : Fin N, ∑ k ∈ Finset.Ioi j, Real.log |lam j - lam k| := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [erase_eq_Iio_union_Ioi j, Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦
      ((Finset.mem_Iio.mp h1).trans (Finset.mem_Ioi.mp h2)).false)]
  rw [← Real.exp_log hP_pos]; congr 1
  rw [hlogP, hsplit, sum_Ioi_eq_sum_Iio (fun j k ↦ Real.log |lam j - lam k|)]
  simp_rw [abs_sub_comm]; ring

/-! ### 2. Thermal Counting Discretization and Zero-Temperature Limit (`main.tex:456–466`) -/

/-- Total thermal particle count
$N_{\mathrm{tot}}(L, \beta, \eta) = (L / (2\pi)) \int_{-\infty}^{\infty}
(1 + e^{\beta(\lambda^2 - \eta)})^{-1}\,d\lambda$. -/
def thermalCountingTotal (L beta eta : ℝ) : ℝ :=
  (L / (2 * Real.pi)) * ∫ lam : ℝ, 1 / (1 + Real.exp (beta * (lam ^ 2 - eta)))

/-- Unapplied defining equation for `thermalCountingTotal`. -/
theorem thermalCountingTotal_def :
    thermalCountingTotal = fun L beta eta ↦ (L / (2 * Real.pi)) *
      ∫ lam : ℝ, 1 / (1 + Real.exp (beta * (lam ^ 2 - eta))) := by
  unfold thermalCountingTotal; rfl

/-- Evaluation of `thermalCountingTotal`. -/
@[simp] theorem thermalCountingTotal_apply (L beta eta : ℝ) :
    thermalCountingTotal L beta eta = (L / (2 * Real.pi)) *
      ∫ lam : ℝ, 1 / (1 + Real.exp (beta * (lam ^ 2 - eta))) := by
  unfold thermalCountingTotal; rfl

private lemma continuous_countingIntegrand (beta eta : ℝ) :
    Continuous (fun lam : ℝ ↦ 1 / (1 + Real.exp (beta * (lam ^ 2 - eta)))) :=
  continuous_const.div (continuous_const.add (Real.continuous_exp.comp
    (continuous_const.mul ((continuous_id.pow 2).sub continuous_const)))) fun _ ↦ by positivity

/-- Nonnegativity of `thermalCountingFn` for $L \ge 0$. -/
theorem thermalCountingFn_nonneg {L : ℝ} (hL : 0 ≤ L) (beta eta mu : ℝ) :
    0 ≤ thermalCountingFn L beta eta mu := by
  rw [thermalCountingFn_apply]
  exact mul_nonneg (div_nonneg hL (by positivity))
    (setIntegral_nonneg measurableSet_Iic fun _ _ ↦ by positivity)

/-- Strict monotonicity of `thermalCountingFn L beta eta` in $\mu$ for $L > 0$ and $\beta > 0$. -/
theorem strictMono_thermalCountingFn {L beta : ℝ} (hL : 0 < L) (hbeta : 0 < beta) (eta : ℝ) :
    StrictMono (thermalCountingFn L beta eta) := by
  intro mu₁ mu₂ hmu
  let f : ℝ → ℝ := fun lam ↦ 1 / (1 + Real.exp (beta * (lam ^ 2 - eta)))
  have hf : Integrable f := integrableOn_countingIntegrand hbeta eta
  have hsplit : ∫ lam in Set.Iic mu₂, f lam =
      (∫ lam in Set.Iic mu₁, f lam) + ∫ lam in Set.Ioc mu₁ mu₂, f lam := by
    rw [← Set.Iic_union_Ioc_eq_Iic hmu.le]
    exact setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      hf.integrableOn hf.integrableOn
  have hpos : 0 < ∫ lam in Set.Ioc mu₁ mu₂, f lam := by
    rw [← intervalIntegral.integral_of_le hmu.le]
    exact intervalIntegral.integral_pos hmu (continuous_countingIntegrand beta eta).continuousOn
      (fun _ _ ↦ by positivity) ⟨mu₁, Set.left_mem_Icc.mpr hmu.le, by positivity⟩
  simp only [thermalCountingFn_apply]
  exact mul_lt_mul_of_pos_left (by
    change ∫ lam in Set.Iic mu₁, f lam < ∫ lam in Set.Iic mu₂, f lam; linarith)
    (div_pos hL (by positivity))

/-- Strict upper bound `thermalCountingFn L beta eta mu < thermalCountingTotal L beta eta` for
$L > 0$ and $\beta > 0$. -/
theorem thermalCountingFn_lt_total {L beta : ℝ} (hL : 0 < L) (hbeta : 0 < beta) (eta mu : ℝ) :
    thermalCountingFn L beta eta mu < thermalCountingTotal L beta eta := by
  let f : ℝ → ℝ := fun lam ↦ 1 / (1 + Real.exp (beta * (lam ^ 2 - eta)))
  have hf : Integrable f := integrableOn_countingIntegrand hbeta eta
  have htotal := intervalIntegral.integral_Iic_add_Ioi hf.integrableOn hf.integrableOn (b := mu)
  have htail : 0 < ∫ lam in Set.Ioi mu, f lam := by
    have hsub : ∫ lam in Set.Ioc mu (mu + 1), f lam ≤ ∫ lam in Set.Ioi mu, f lam :=
      setIntegral_mono_set hf.integrableOn (Eventually.of_forall fun _ ↦ by dsimp [f]; positivity)
        (Eventually.of_forall fun _ hx ↦ Set.Ioc_subset_Ioi_self hx)
    have hpos : 0 < ∫ lam in Set.Ioc mu (mu + 1), f lam := by
      rw [← intervalIntegral.integral_of_le (by linarith)]
      exact intervalIntegral.integral_pos (a := mu) (b := mu + 1) (by linarith)
        (continuous_countingIntegrand beta eta).continuousOn (fun _ _ ↦ by positivity)
        ⟨mu, Set.left_mem_Icc.mpr (by linarith), by positivity⟩
    linarith
  simp only [thermalCountingFn_apply, thermalCountingTotal_apply]
  exact mul_lt_mul_of_pos_left (by change ∫ lam in Set.Iic mu, f lam < ∫ lam, f lam; linarith)
    (div_pos hL (by positivity))

/-- Continuity of `thermalCountingFn L beta eta` for $\beta > 0$. -/
theorem continuous_thermalCountingFn (L : ℝ) {beta : ℝ} (hbeta : 0 < beta) (eta : ℝ) :
    Continuous (thermalCountingFn L beta eta) := by
  let f : ℝ → ℝ := fun lam ↦ 1 / (1 + Real.exp (beta * (lam ^ 2 - eta)))
  have hf : Integrable f := integrableOn_countingIntegrand hbeta eta
  have hsplit (mu : ℝ) : ∫ lam in Set.Iic mu, f lam =
      (∫ lam in Set.Iic (0 : ℝ), f lam) + ∫ lam in (0 : ℝ)..mu, f lam := by
    rcases le_or_gt 0 mu with hmu | hmu
    · rw [intervalIntegral.integral_of_le hmu, ← Set.Iic_union_Ioc_eq_Iic hmu]
      exact setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hf.integrableOn hf.integrableOn
    · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hmu.le,
        ← Set.Iic_union_Ioc_eq_Iic hmu.le, setIntegral_union (Set.Iic_disjoint_Ioc le_rfl)
          measurableSet_Ioc hf.integrableOn hf.integrableOn]; ring
  rw [show thermalCountingFn L beta eta = fun mu ↦ (L / (2 * Real.pi)) *
      ((∫ lam in Set.Iic (0 : ℝ), f lam) + ∫ lam in (0 : ℝ)..mu, f lam) from
    funext fun mu ↦ by simp only [thermalCountingFn_apply]; exact congrArg _ (hsplit mu)]
  exact continuous_const.mul (continuous_const.add
    (intervalIntegral.continuous_primitive (fun a b ↦ hf.intervalIntegrable) 0))

private lemma tendsto_setIntegral_Iic_countingIntegrand {beta : ℝ} (hbeta : 0 < beta) (eta : ℝ)
    (l : Filter ℝ) [l.IsCountablyGenerated] (f₀ : ℝ → ℝ)
    (hf₀ : ∀ lam : ℝ, Tendsto (fun mu : ℝ ↦
      (Set.Iic mu).indicator (fun lam ↦ 1 / (1 + Real.exp (beta * (lam ^ 2 - eta)))) lam)
      l (𝓝 (f₀ lam))) :
    Tendsto (fun mu : ℝ ↦ ∫ lam in Set.Iic mu, 1 / (1 + Real.exp (beta * (lam ^ 2 - eta))))
      l (𝓝 (∫ lam, f₀ lam)) := by
  let f : ℝ → ℝ := fun lam ↦ 1 / (1 + Real.exp (beta * (lam ^ 2 - eta)))
  have hf : Integrable f := integrableOn_countingIntegrand hbeta eta
  rw [show (fun mu : ℝ ↦ ∫ lam in Set.Iic mu, 1 / (1 + Real.exp (beta * (lam ^ 2 - eta)))) =
      fun mu : ℝ ↦ ∫ lam, (Set.Iic mu).indicator f lam from
    funext fun mu ↦ (MeasureTheory.integral_indicator measurableSet_Iic).symm]
  exact MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (F := fun mu : ℝ ↦ (Set.Iic mu).indicator f) (f := f₀) (bound := f) (l := l)
    (Eventually.of_forall fun mu ↦ hf.aestronglyMeasurable.indicator measurableSet_Iic)
    (Eventually.of_forall fun mu ↦ Eventually.of_forall fun lam ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ by positivity) _)]
      exact Set.indicator_le_self' (fun _ _ ↦ by positivity) _) hf (Eventually.of_forall hf₀)

/-- Left asymptotic limit $\lim_{\mu \to -\infty} N_{\mathrm{th}}(\mu) = 0$ for $\beta > 0$. -/
theorem tendsto_thermalCountingFn_atBot (L : ℝ) {beta : ℝ} (hbeta : 0 < beta) (eta : ℝ) :
    Tendsto (thermalCountingFn L beta eta) atBot (𝓝 0) := by
  have hdom := tendsto_setIntegral_Iic_countingIntegrand hbeta eta atBot (fun _ ↦ (0 : ℝ))
    fun lam ↦ tendsto_const_nhds.congr' (by
      filter_upwards [eventually_lt_atBot lam] with mu hmu; simp [Set.notMem_Iic.mpr hmu])
  rw [integral_zero] at hdom
  rw [thermalCountingFn_def, ← mul_zero (L / (2 * Real.pi))]
  exact (tendsto_const_nhds (x := L / (2 * Real.pi))).mul hdom

/-- Right asymptotic limit $\lim_{\mu \to +\infty} N_{\mathrm{th}}(\mu) = N_{\mathrm{tot}}$
for $\beta > 0$. -/
theorem tendsto_thermalCountingFn_atTop (L : ℝ) {beta : ℝ} (hbeta : 0 < beta) (eta : ℝ) :
    Tendsto (thermalCountingFn L beta eta) atTop (𝓝 (thermalCountingTotal L beta eta)) := by
  have hdom := tendsto_setIntegral_Iic_countingIntegrand hbeta eta atTop
    (fun lam ↦ 1 / (1 + Real.exp (beta * (lam ^ 2 - eta)))) fun lam ↦
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop lam] with mu hmu; simp [Set.mem_Iic.mpr hmu])
  rw [thermalCountingFn_def, thermalCountingTotal_apply]
  exact (tendsto_const_nhds (x := L / (2 * Real.pi))).mul hdom

/-- Unique solvability of $N_{\mathrm{th}}(\mu) = y$ for any $0 < y < N_{\mathrm{tot}}$ when
$L > 0$ and $\beta > 0$. -/
theorem existsUnique_thermalCountingFn_eq {L beta : ℝ} (hL : 0 < L) (hbeta : 0 < beta)
    (eta : ℝ) {y : ℝ} (hy0 : 0 < y) (hytot : y < thermalCountingTotal L beta eta) :
    ∃! mu : ℝ, thermalCountingFn L beta eta mu = y := by
  have hmono := strictMono_thermalCountingFn hL hbeta eta
  obtain ⟨a, ha⟩ :=
    ((tendsto_thermalCountingFn_atBot L hbeta eta).eventually (Iio_mem_nhds hy0)).exists
  obtain ⟨b, hb⟩ :=
    ((tendsto_thermalCountingFn_atTop L hbeta eta).eventually (Ioi_mem_nhds hytot)).exists
  have hab : a ≤ b := by by_contra hba; push Not at hba; linarith [hmono hba]
  obtain ⟨mu, _, hmu⟩ := intermediate_value_Icc hab
    (continuous_thermalCountingFn L hbeta eta).continuousOn ⟨ha.le, hb.le⟩
  exact ⟨mu, hmu, fun mu' hmu' ↦ hmono.injective (hmu'.trans hmu.symm)⟩

/-- Unique existence of the discretized thermal rapidities $\mu_0, \dots, \mu_N$ solving
$N_{\mathrm{th}}(\mu_j) = j + 1/2$ whenever $(N + 1/2) < N_{\mathrm{tot}}$ (`main.tex:456`). -/
theorem existsUnique_discretizedRapidities (N : ℕ) {L beta : ℝ} (hL : 0 < L) (hbeta : 0 < beta)
    (eta : ℝ) (htot : (N : ℝ) + 1 / 2 < thermalCountingTotal L beta eta) :
    ∃! mu : Fin (N + 1) → ℝ,
      ∀ j : Fin (N + 1), thermalCountingFn L beta eta (mu j) = (j.1 : ℝ) + 1 / 2 := by
  choose mu hmu huniq using fun j : Fin (N + 1) ↦ existsUnique_thermalCountingFn_eq hL hbeta eta
    (y := (j.1 : ℝ) + 1 / 2) (by positivity) (lt_of_le_of_lt (by
      have hj : (j.1 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (by omega); linarith) htot)
  exact ⟨mu, hmu, fun mu' hmu' ↦ funext fun j ↦ huniq j (mu' j) (hmu' j)⟩

/-- Any tuple solving the thermal counting discretization $N_{\mathrm{th}}(\mu_j) = j + 1/2$ for
$L > 0$ and $\beta > 0$ is strictly increasing. -/
theorem discretizedRapidities_strictMono {N : ℕ} {L beta : ℝ} (hL : 0 < L) (hbeta : 0 < beta)
    {eta : ℝ} {mu : Fin (N + 1) → ℝ}
    (hmu : ∀ j : Fin (N + 1), thermalCountingFn L beta eta (mu j) = (j.1 : ℝ) + 1 / 2) :
    StrictMono mu := fun j k hjk ↦
  (strictMono_thermalCountingFn hL hbeta eta).lt_iff_lt.mp (by
    rw [hmu j, hmu k]; linarith [show (j.1 : ℝ) < (k.1 : ℝ) from Nat.cast_lt.mpr hjk])

/-- Evenness reflection identity $N_{\mathrm{th}}(-\mu) + N_{\mathrm{th}}(\mu) = N_{\mathrm{tot}}$
for $\beta > 0$. -/
theorem thermalCountingFn_neg_add_self (L : ℝ) {beta : ℝ} (hbeta : 0 < beta) (eta mu : ℝ) :
    thermalCountingFn L beta eta (-mu) + thermalCountingFn L beta eta mu =
      thermalCountingTotal L beta eta := by
  let f : ℝ → ℝ := fun lam ↦ 1 / (1 + Real.exp (beta * (lam ^ 2 - eta)))
  have hf : Integrable f := integrableOn_countingIntegrand hbeta eta
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (measurableSet_Iio (a := -mu)) (fun x _ ↦ (hasDerivAt_neg x).hasDerivWithinAt)
    neg_injective.injOn f
  rw [show (fun lam : ℝ ↦ -lam) '' Set.Iio (-mu) = Set.Ioi mu by
      ext y; simp only [Set.mem_image, Set.mem_Iio, Set.mem_Ioi]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ by linarith, fun hy ↦ ⟨-y, by linarith, neg_neg y⟩⟩] at hchg
  simp only [abs_neg, abs_one, one_smul] at hchg
  have hIoi : ∫ lam in Set.Ioi mu, f lam = ∫ lam in Set.Iic (-mu), f lam := by
    rw [hchg, integral_Iic_eq_integral_Iio]
    exact setIntegral_congr_fun measurableSet_Iio fun lam _ ↦ by simp [f]
  have hsum := intervalIntegral.integral_Iic_add_Ioi hf.integrableOn hf.integrableOn (b := mu)
  rw [hIoi] at hsum; simp only [thermalCountingFn_apply, thermalCountingTotal_apply]
  rw [← mul_add, add_comm (∫ lam in Set.Iic (-mu), _)]; exact congrArg _ hsum

/-- When $N_{\mathrm{tot}}(L, \beta, \eta) = N + 1$, the discretized rapidities are already
reflection-antisymmetric: $\mu_{N + 1 - j} = -\mu_j$. -/
theorem discretizedRapidities_rev_eq_neg {N : ℕ} {L beta : ℝ} (hL : 0 < L) (hbeta : 0 < beta)
    {eta : ℝ} (htot : thermalCountingTotal L beta eta = (N + 1 : ℝ))
    {mu : Fin (N + 1) → ℝ}
    (hmu : ∀ j : Fin (N + 1), thermalCountingFn L beta eta (mu j) = (j.1 : ℝ) + 1 / 2)
    (j : Fin (N + 1)) :
    mu j.rev = -mu j := by
  refine (strictMono_thermalCountingFn hL hbeta eta).injective ?_
  have h1 := thermalCountingFn_neg_add_self L hbeta eta (mu j)
  rw [hmu j, htot] at h1
  rw [hmu j.rev, Fin.val_rev, Nat.add_sub_add_right, Nat.cast_sub (Nat.le_of_lt_succ j.2)]
  linarith

/-- Antisymmetric rapidity symmetrization $\mu_j \mapsto (\mu_j - \mu_{N + 2 - j}) / 2$
(`main.tex:461`). -/
def symmetrizedRapidities {N : ℕ} (mu : Fin (N + 1) → ℝ) (j : Fin (N + 1)) : ℝ :=
  (mu j - mu j.rev) / 2

/-- Unapplied defining equation for `symmetrizedRapidities`. -/
theorem symmetrizedRapidities_def :
    @symmetrizedRapidities =
      fun {N : ℕ} (mu : Fin (N + 1) → ℝ) (j : Fin (N + 1)) ↦ (mu j - mu j.rev) / 2 := by
  unfold symmetrizedRapidities; rfl

/-- Evaluation of `symmetrizedRapidities`. -/
@[simp] theorem symmetrizedRapidities_apply {N : ℕ} (mu : Fin (N + 1) → ℝ) (j : Fin (N + 1)) :
    symmetrizedRapidities mu j = (mu j - mu j.rev) / 2 := by
  unfold symmetrizedRapidities; rfl

/-- Reflection antisymmetry of `symmetrizedRapidities` (`main.tex:461`). -/
theorem symmetrizedRapidities_rev {N : ℕ} (mu : Fin (N + 1) → ℝ) (j : Fin (N + 1)) :
    symmetrizedRapidities mu j.rev = -symmetrizedRapidities mu j := by
  simp only [symmetrizedRapidities_apply, Fin.rev_rev]; ring

/-- `symmetrizedRapidities` preserves strict monotonicity. -/
theorem symmetrizedRapidities_strictMono {N : ℕ} {mu : Fin (N + 1) → ℝ}
    (hmu : StrictMono mu) : StrictMono (symmetrizedRapidities mu) := by
  intro j k hjk
  simp only [symmetrizedRapidities_apply]
  linarith [hmu hjk, hmu (Fin.rev_lt_rev.mpr hjk)]

private lemma integrable_zeroTempDom (kF : ℝ) :
    Integrable (fun lam : ℝ ↦
      (Set.Icc (-kF - 1) (kF + 1)).indicator (fun _ ↦ (1 : ℝ)) lam +
        Real.exp (-(lam ^ 2 - kF ^ 2))) :=
  ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc).add
    (by
      rw [show (fun lam : ℝ ↦ Real.exp (-(lam ^ 2 - kF ^ 2))) =
          fun lam : ℝ ↦ Real.exp (kF ^ 2) * Real.exp (-1 * lam ^ 2) from
        funext fun lam ↦ by rw [← Real.exp_add]; congr 1; ring]
      exact (integrable_exp_neg_mul_sq zero_lt_one).const_mul _)

private lemma norm_countingIntegrand_le_zeroTempDom {kF : ℝ} (hkF : 0 ≤ kF)
    {beta : ℝ} (hbeta : 1 ≤ beta) (lam : ℝ) :
    ‖1 / (1 + Real.exp (beta * (lam ^ 2 - kF ^ 2)))‖ ≤
      (Set.Icc (-kF - 1) (kF + 1)).indicator (fun _ ↦ (1 : ℝ)) lam +
        Real.exp (-(lam ^ 2 - kF ^ 2)) := by
  rw [Real.norm_of_nonneg (by positivity)]
  by_cases hmem : lam ∈ Set.Icc (-kF - 1) (kF + 1)
  · simp only [Set.indicator_of_mem hmem]
    have h1 : 1 / (1 + Real.exp (beta * (lam ^ 2 - kF ^ 2))) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Real.exp_pos (beta * (lam ^ 2 - kF ^ 2))]) (by positivity)
    linarith [Real.exp_pos (-(lam ^ 2 - kF ^ 2))]
  · simp only [Set.indicator_of_notMem hmem, zero_add]
    rw [Set.mem_Icc, not_and_or] at hmem
    have hsq : kF ^ 2 ≤ lam ^ 2 := by rcases hmem with h | h <;> push Not at * <;> nlinarith
    calc 1 / (1 + Real.exp (beta * (lam ^ 2 - kF ^ 2)))
        ≤ 1 / Real.exp (lam ^ 2 - kF ^ 2) := div_le_div₀ zero_le_one le_rfl (Real.exp_pos _)
          (by linarith [Real.exp_le_exp.mpr (le_mul_of_one_le_left (sub_nonneg.mpr hsq) hbeta)])
      _ = Real.exp (-(lam ^ 2 - kF ^ 2)) := by rw [one_div, Real.exp_neg]

private lemma ae_tendsto_countingIntegrand_zeroTemp {kF : ℝ} (hkF : 0 ≤ kF) :
    ∀ᵐ lam : ℝ, Tendsto (fun beta : ℝ ↦ 1 / (1 + Real.exp (beta * (lam ^ 2 - kF ^ 2)))) atTop
      (𝓝 ((Set.Ioo (-kF) kF).indicator (fun _ ↦ (1 : ℝ)) lam)) := by
  filter_upwards [compl_mem_ae_iff.mpr (show volume ({-kF, kF} : Set ℝ) = 0 by
    rw [Set.insert_eq, measure_union_null (measure_singleton _) (measure_singleton _)])]
    with lam hlam
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hlam
  have hm (c : ℝ) (hc : Tendsto
      (fun b ↦ 2 * Real.pi * tonksGirardeauParticleDensity b (kF ^ 2) lam) atTop (𝓝 c)) :
      Tendsto (fun b ↦ 1 / (1 + Real.exp (b * (lam ^ 2 - kF ^ 2)))) atTop (𝓝 c) :=
    hc.congr fun b ↦ (countingIntegrand_eq_two_pi_mul_density b (kF ^ 2) lam).symm
  by_cases hin : lam ∈ Set.Ioo (-kF) kF
  · simp only [Set.indicator_of_mem hin]; rw [Set.mem_Ioo] at hin
    exact hm 1 (tendsto_tonksGirardeauParticleDensity_zeroTemp_inside (by nlinarith))
  · simp only [Set.indicator_of_notMem hin]; rw [Set.mem_Ioo, not_and_or] at hin
    have hsq : kF ^ 2 < lam ^ 2 := by
      rcases hin with h | h <;> push Not at * <;>
        [have := lt_of_le_of_ne h hlam.1; have := lt_of_le_of_ne h hlam.2.symm] <;> nlinarith
    exact hm 0 (tendsto_tonksGirardeauParticleDensity_zeroTemp_outside hsq)

private lemma tendsto_setIntegral_countingIntegrand_zeroTemp {kF : ℝ} (hkF : 0 ≤ kF)
    (S : Set ℝ) :
    Tendsto (fun beta : ℝ ↦ ∫ lam in S, 1 / (1 + Real.exp (beta * (lam ^ 2 - kF ^ 2)))) atTop
      (𝓝 (∫ lam in S, (Set.Ioo (-kF) kF).indicator (fun _ ↦ (1 : ℝ)) lam)) :=
  MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict S)
    (F := fun (beta : ℝ) (lam : ℝ) ↦ 1 / (1 + Real.exp (beta * (lam ^ 2 - kF ^ 2))))
    (f := (Set.Ioo (-kF) kF).indicator (fun _ ↦ (1 : ℝ)))
    (bound := fun lam : ℝ ↦
      (Set.Icc (-kF - 1) (kF + 1)).indicator (fun _ ↦ (1 : ℝ)) lam +
        Real.exp (-(lam ^ 2 - kF ^ 2)))
    (l := atTop)
    (Eventually.of_forall fun beta ↦
      (continuous_countingIntegrand beta (kF ^ 2)).aestronglyMeasurable)
    (eventually_ge_atTop (1 : ℝ) |>.mono fun _beta hbeta ↦
      Eventually.of_forall fun lam ↦ norm_countingIntegrand_le_zeroTempDom hkF hbeta lam)
    (integrable_zeroTempDom kF).integrableOn
    (ae_restrict_of_ae (ae_tendsto_countingIntegrand_zeroTemp hkF))

/-- Zero-temperature ($\beta \to +\infty$) limit of the thermal counting function:
$N_{\mathrm{th}}(L, \beta, k_F^2, \mu) \to (L / (2\pi)) \max(0, \min(\mu, k_F) - (-k_F))$ for
$k_F \ge 0$. -/
theorem tendsto_thermalCountingFn_zeroTemp (L : ℝ) {kF : ℝ} (hkF : 0 ≤ kF) (mu : ℝ) :
    Tendsto (fun beta : ℝ ↦ thermalCountingFn L beta (kF ^ 2) mu) atTop
      (𝓝 ((L / (2 * Real.pi)) * max 0 (min mu kF - (-kF)))) := by
  have hlim := tendsto_setIntegral_countingIntegrand_zeroTemp hkF (Set.Iic mu)
  have hint_eq : (∫ lam in Set.Iic mu, (Set.Ioo (-kF) kF).indicator (fun _ ↦ (1 : ℝ)) lam) =
      max 0 (min mu kF - (-kF)) := by
    rw [MeasureTheory.integral_indicator measurableSet_Ioo, MeasureTheory.integral_const,
      Measure.real_def, Measure.restrict_apply_univ, Measure.restrict_apply measurableSet_Ioo,
      smul_eq_mul, mul_one]
    by_cases h1 : mu ≤ -kF
    · rw [(Set.disjoint_left.mpr fun _ hx hb ↦ hx.1.not_ge (hb.trans h1) :
            Disjoint (Set.Ioo (-kF) kF) (Set.Iic mu)).inter_eq,
        measure_empty, ENNReal.toReal_zero, max_eq_left (by linarith [min_le_left mu kF])]
    · push Not at h1; by_cases h2 : mu < kF
      · rw [show Set.Ioo (-kF) kF ∩ Set.Iic mu = Set.Ioc (-kF) mu by
            ext x; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iic, Set.mem_Ioc]
            exact ⟨fun ⟨⟨a, _⟩, b⟩ ↦ ⟨a, b⟩, fun ⟨a, b⟩ ↦ ⟨⟨a, by linarith⟩, b⟩⟩,
          Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith), min_eq_left h2.le,
          max_eq_right (by linarith)]
      · push Not at h2
        have hsub : Set.Ioo (-kF) kF ⊆ Set.Iic mu := fun _ hx ↦ hx.2.le.trans h2
        rw [Set.inter_eq_left.mpr hsub, Real.volume_Ioo,
          ENNReal.toReal_ofReal (by linarith), min_eq_right h2, max_eq_right (by linarith)]
  rw [hint_eq] at hlim; rw [thermalCountingFn_def]
  exact (tendsto_const_nhds (x := L / (2 * Real.pi))).mul hlim

/-- Zero-temperature ($\beta \to +\infty$) limit of the total particle count at Fermi momentum
$k_F = \pi (N + 1) / L$: $N_{\mathrm{tot}}(L, \beta, k_F^2) \to N + 1$. -/
theorem tendsto_thermalCountingTotal_zeroTemp (N : ℕ) {L : ℝ} (hL : 0 < L) :
    Tendsto (fun beta : ℝ ↦
      thermalCountingTotal L beta ((Real.pi * ((N + 1 : ℕ) : ℝ) / L) ^ 2)) atTop
      (𝓝 ((N + 1 : ℕ) : ℝ)) := by
  let kF : ℝ := Real.pi * ((N + 1 : ℕ) : ℝ) / L
  have hlim := tendsto_setIntegral_countingIntegrand_zeroTemp (by positivity : 0 ≤ kF) Set.univ
  simp only [setIntegral_univ] at hlim
  rw [show (∫ lam : ℝ, (Set.Ioo (-kF) kF).indicator (fun _ ↦ (1 : ℝ)) lam) = 2 * kF by
    rw [MeasureTheory.integral_indicator measurableSet_Ioo, MeasureTheory.integral_const,
      Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith [show 0 ≤ kF by positivity]), smul_eq_mul, mul_one]
    ring] at hlim
  have hmul := (tendsto_const_nhds (x := L / (2 * Real.pi))).mul hlim
  rw [show (L / (2 * Real.pi)) * (2 * kF) = ((N + 1 : ℕ) : ℝ) by
    dsimp only [kF]; field_simp [hL.ne', Real.pi_ne_zero]] at hmul
  rw [thermalCountingTotal_def]; exact hmul

/-- Zero-temperature ($\beta \to +\infty$) limit of the discretized hole rapidities solving
$N_{\mathrm{th}}(\mu_j(\beta)) = j + 1/2$ at $k_F = \pi (N + 1) / L$:
$\mu_j(\beta) \to (2\pi / L)\,\mathcal{I}^{(N + 1)}_j$ (`main.tex:465–466`). -/
theorem tendsto_discretizedRapidities_zeroTemp (N : ℕ) {L : ℝ} (hL : 0 < L)
    (muSeq : ℝ → Fin (N + 1) → ℝ)
    (hmuSeq : ∀ᶠ beta : ℝ in atTop, ∀ j : Fin (N + 1),
      thermalCountingFn L beta ((Real.pi * ((N + 1 : ℕ) : ℝ) / L) ^ 2) (muSeq beta j) =
        (j.1 : ℝ) + 1 / 2)
    (j : Fin (N + 1)) :
    Tendsto (fun beta : ℝ ↦ muSeq beta j) atTop
      (𝓝 ((2 * Real.pi / L) * fermiSeaQuantumNumber (N + 1) j)) := by
  let kF : ℝ := Real.pi * ((N + 1 : ℕ) : ℝ) / L
  let mu₀ : ℝ := (2 * Real.pi / L) * fermiSeaQuantumNumber (N + 1) j
  have hkF_pos : 0 < kF := by positivity
  rw [Metric.tendsto_atTop]; intro ε hε
  let δ : ℝ := min (ε / 2) (Real.pi / (2 * L))
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by positivity)
  have hδ_le_eps : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have h2δ : 2 * δ ≤ Real.pi / L := by
    rw [show Real.pi / L = 2 * (Real.pi / (2 * L)) by ring]
    linarith [min_le_right (ε / 2) (Real.pi / (2 * L))]
  have hjN : (j.1 : ℝ) ≤ N := Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.2)
  have hmu₀_add : mu₀ + kF = (2 * Real.pi / L) * ((j.1 : ℝ) + 1 / 2) := by
    dsimp only [mu₀, kF]; simp only [fermiSeaQuantumNumber_apply]; push_cast
    field_simp [hL.ne']; ring
  have hmu₀_sub : kF - mu₀ = (2 * Real.pi / L) * ((N : ℝ) - j.1 + 1 / 2) := by
    dsimp only [mu₀, kF]; simp only [fermiSeaQuantumNumber_apply]; push_cast
    field_simp [hL.ne']; ring
  have h1 : Real.pi / L ≤ mu₀ + kF := by
    rw [hmu₀_add, show Real.pi / L = (2 * Real.pi / L) * (1 / 2) by ring]
    gcongr; linarith [(Nat.cast_nonneg j.1 : (0 : ℝ) ≤ j.1)]
  have h2 : Real.pi / L ≤ kF - mu₀ := by
    rw [hmu₀_sub, show Real.pi / L = (2 * Real.pi / L) * (1 / 2) by ring]; gcongr; linarith
  have hpos_step : 0 < (L / (2 * Real.pi)) * δ := mul_pos (div_pos hL (by positivity)) hδ_pos
  have hscale : (L / (2 * Real.pi)) * (mu₀ + kF) = (j.1 : ℝ) + 1 / 2 := by
    rw [hmu₀_add]; field_simp [hL.ne', Real.pi_ne_zero]
  have hval_lo : (L / (2 * Real.pi)) * max 0 (min (mu₀ - δ) kF - (-kF)) < (j.1 : ℝ) + 1 / 2 := by
    rw [min_eq_left (by linarith), max_eq_right (by linarith),
      show (L / (2 * Real.pi)) * (mu₀ - δ - -kF) =
        (L / (2 * Real.pi)) * (mu₀ + kF) - (L / (2 * Real.pi)) * δ by ring, hscale]; linarith
  have hval_hi : (j.1 : ℝ) + 1 / 2 < (L / (2 * Real.pi)) * max 0 (min (mu₀ + δ) kF - (-kF)) := by
    rw [min_eq_left (by linarith), max_eq_right (by linarith),
      show (L / (2 * Real.pi)) * (mu₀ + δ - -kF) =
        (L / (2 * Real.pi)) * (mu₀ + kF) + (L / (2 * Real.pi)) * δ by ring, hscale]; linarith
  obtain ⟨B, hB⟩ := eventually_atTop.mp ((hmuSeq.and (eventually_gt_atTop (0 : ℝ))).and
    (((tendsto_thermalCountingFn_zeroTemp L hkF_pos.le (mu₀ - δ)).eventually
        (Iio_mem_nhds hval_lo)).and
      ((tendsto_thermalCountingFn_zeroTemp L hkF_pos.le (mu₀ + δ)).eventually
        (Ioi_mem_nhds hval_hi))))
  refine ⟨B, fun beta hbeta ↦ ?_⟩
  obtain ⟨⟨hsol, hbeta_pos⟩, hlt_lo, hgt_hi⟩ := hB beta hbeta
  have hmono := strictMono_thermalCountingFn hL hbeta_pos (kF ^ 2)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hmono.lt_iff_lt.mp (lt_of_lt_of_eq hlt_lo (hsol j).symm)],
    by linarith [hmono.lt_iff_lt.mp (lt_of_eq_of_lt (hsol j) hgt_hi)]⟩

/-- Zero-temperature ($\beta \to +\infty$) limit of the symmetrized rapidities (`main.tex:461,
465–466`). -/
theorem tendsto_symmetrizedRapidities_zeroTemp (N : ℕ) {L : ℝ} (hL : 0 < L)
    (muSeq : ℝ → Fin (N + 1) → ℝ)
    (hmuSeq : ∀ᶠ beta : ℝ in atTop, ∀ j : Fin (N + 1),
      thermalCountingFn L beta ((Real.pi * ((N + 1 : ℕ) : ℝ) / L) ^ 2) (muSeq beta j) =
        (j.1 : ℝ) + 1 / 2)
    (j : Fin (N + 1)) :
    Tendsto (fun beta : ℝ ↦ symmetrizedRapidities (muSeq beta) j) atTop
      (𝓝 ((2 * Real.pi / L) * fermiSeaQuantumNumber (N + 1) j)) := by
  have hlim := ((tendsto_discretizedRapidities_zeroTemp N hL muSeq hmuSeq j).sub
    (tendsto_discretizedRapidities_zeroTemp N hL muSeq hmuSeq j.rev)).div_const (2 : ℝ)
  have hval : ((2 * Real.pi / L) * fermiSeaQuantumNumber (N + 1) j -
      (2 * Real.pi / L) * fermiSeaQuantumNumber (N + 1) j.rev) / 2 =
      (2 * Real.pi / L) * fermiSeaQuantumNumber (N + 1) j := by
    rw [fermiSeaQuantumNumber_rev]; ring
  rw [hval] at hlim; simpa [symmetrizedRapidities_apply] using hlim

/-- Zero-temperature ($\beta \to +\infty$) convergence of the symmetrized midpoint rapidities
$\lambda_j = (\bar{\mu}_j + \bar{\mu}_{j+1})/2$ to the Fermi sea rapidities
$\frac{2\pi}{L}(j - \frac{N + 1}{2})$ (`main.tex:462, 465–466`). -/
theorem tendsto_midpointRapidities_zeroTemp (N : ℕ) {L : ℝ} (hL : 0 < L)
    (muSeq : ℝ → Fin (N + 1) → ℝ)
    (hmuSeq : ∀ᶠ beta : ℝ in atTop, ∀ j : Fin (N + 1),
      thermalCountingFn L beta ((Real.pi * ((N + 1 : ℕ) : ℝ) / L) ^ 2) (muSeq beta j) =
        (j.1 : ℝ) + 1 / 2)
    (j : Fin N) :
    Tendsto (fun beta : ℝ ↦ twoSpinonMidpoints (symmetrizedRapidities (muSeq beta)) j) atTop
      (𝓝 ((2 * Real.pi / L) * fermiSeaQuantumNumber N j)) := by
  have hlim := ((tendsto_symmetrizedRapidities_zeroTemp N hL muSeq hmuSeq j.castSucc).add
    (tendsto_symmetrizedRapidities_zeroTemp N hL muSeq hmuSeq j.succ)).div_const (2 : ℝ)
  have hval : ((2 * Real.pi / L) * fermiSeaQuantumNumber (N + 1) j.castSucc +
      (2 * Real.pi / L) * fermiSeaQuantumNumber (N + 1) j.succ) / 2 =
      (2 * Real.pi / L) * fermiSeaQuantumNumber N j := by
    simp only [fermiSeaQuantumNumber_apply, Fin.val_castSucc, Fin.val_succ]; push_cast; ring
  rw [hval] at hlim; simpa [twoSpinonMidpoints_apply] using hlim

/-- Zero-temperature Fermi-sea hole rapidity grid
$\bar{\mu}_j = \frac{2\pi}{L}\,\mathcal{I}^{(N + 1)}_j$ for $j = 0, \dots, N$ (`main.tex:466`). -/
def zeroTempHoleGrid (N : ℕ) (L : ℝ) (j : Fin (N + 1)) : ℝ :=
  (2 * Real.pi / L) * fermiSeaQuantumNumber (N + 1) j

/-- Unapplied defining equation for `zeroTempHoleGrid`. -/
theorem zeroTempHoleGrid_def :
    zeroTempHoleGrid = fun (N : ℕ) (L : ℝ) (j : Fin (N + 1)) ↦
      (2 * Real.pi / L) * fermiSeaQuantumNumber (N + 1) j := by
  unfold zeroTempHoleGrid; rfl

/-- Evaluation of `zeroTempHoleGrid`. -/
@[simp] theorem zeroTempHoleGrid_apply (N : ℕ) (L : ℝ) (j : Fin (N + 1)) :
    zeroTempHoleGrid N L j = (2 * Real.pi / L) * fermiSeaQuantumNumber (N + 1) j := by
  unfold zeroTempHoleGrid; rfl

/-- The symmetric midpoints of `zeroTempHoleGrid N L` recover the $(2\pi / L)$-spaced Fermi-sea
particle rapidities $\lambda_j = \frac{2\pi}{L}\,\mathcal{I}^{(N)}_j$ (`main.tex:466`). -/
theorem twoSpinonMidpoints_zeroTempHoleGrid (N : ℕ) (L : ℝ) (j : Fin N) :
    twoSpinonMidpoints (zeroTempHoleGrid N L) j =
      (2 * Real.pi / L) * fermiSeaQuantumNumber N j := by
  simp only [twoSpinonMidpoints_apply, zeroTempHoleGrid_apply,
    fermiSeaQuantumNumber_apply, Fin.val_castSucc, Fin.val_succ]
  push_cast; ring

/-! ### 3. Gamma Function Representation and Repaired Stirling Asymptotics (`main.tex:517–545`) -/

/-- Gamma-function representation of the rescaled two-spinon form factor on a uniform grid
(`main.tex:532`). -/
def gammaRescaledTwoSpinon (L h₁ h₂ : ℝ) (N : ℕ) : ℝ :=
  ((Real.Gamma ((N : ℝ) + 3 / 2 - h₁)) ^ 2 / ((Real.Gamma h₁) ^ 2 *
      (Real.Gamma ((N : ℝ) + 2 - h₁)) ^ 2 * (Real.Gamma (3 / 2 - h₁)) ^ 2)) *
    ((Real.Gamma ((N : ℝ) + 3 / 2 - h₂)) ^ 2 / ((Real.Gamma h₂) ^ 2 *
      (Real.Gamma ((N : ℝ) + 2 - h₂)) ^ 2 * (Real.Gamma (3 / 2 - h₂)) ^ 2)) *
    ((h₁ - h₂) / L) ^ 2

/-- Unapplied defining equation for `gammaRescaledTwoSpinon`. -/
theorem gammaRescaledTwoSpinon_def :
    gammaRescaledTwoSpinon = fun L h₁ h₂ (N : ℕ) ↦
      ((Real.Gamma ((N : ℝ) + 3 / 2 - h₁)) ^ 2 / ((Real.Gamma h₁) ^ 2 *
          (Real.Gamma ((N : ℝ) + 2 - h₁)) ^ 2 * (Real.Gamma (3 / 2 - h₁)) ^ 2)) *
        ((Real.Gamma ((N : ℝ) + 3 / 2 - h₂)) ^ 2 / ((Real.Gamma h₂) ^ 2 *
          (Real.Gamma ((N : ℝ) + 2 - h₂)) ^ 2 * (Real.Gamma (3 / 2 - h₂)) ^ 2)) *
        ((h₁ - h₂) / L) ^ 2 := by
  unfold gammaRescaledTwoSpinon; rfl

/-- Evaluation of `gammaRescaledTwoSpinon`. -/
@[simp] theorem gammaRescaledTwoSpinon_apply (L h₁ h₂ : ℝ) (N : ℕ) :
    gammaRescaledTwoSpinon L h₁ h₂ N =
      ((Real.Gamma ((N : ℝ) + 3 / 2 - h₁)) ^ 2 / ((Real.Gamma h₁) ^ 2 *
          (Real.Gamma ((N : ℝ) + 2 - h₁)) ^ 2 * (Real.Gamma (3 / 2 - h₁)) ^ 2)) *
        ((Real.Gamma ((N : ℝ) + 3 / 2 - h₂)) ^ 2 / ((Real.Gamma h₂) ^ 2 *
          (Real.Gamma ((N : ℝ) + 2 - h₂)) ^ 2 * (Real.Gamma (3 / 2 - h₂)) ^ 2)) *
        ((h₁ - h₂) / L) ^ 2 := by
  unfold gammaRescaledTwoSpinon; rfl

private lemma prod_Icc_natCast_sq (M : ℕ) :
    (∏ k ∈ Finset.Icc 1 M, (k : ℝ) ^ 2) = (M ! : ℝ) ^ 2 := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by ext x; simp; omega,
      Finset.prod_insert (by simp), ih, Nat.factorial_succ]; push_cast; ring

/-- Exact product-to-Gamma identity $\prod_{j = 1, j \ne h}^{N + 1} (j - h)^2 =
\Gamma(h)^2 \Gamma(N + 2 - h)^2$ for $1 \le h \le N + 1$ (`main.tex:522`). -/
theorem prod_index_diff_sq_eq_gamma {N h : ℕ} (hh1 : 1 ≤ h) (hhN : h ≤ N + 1) :
    (∏ j ∈ (Finset.Icc 1 (N + 1)).erase h, ((j : ℝ) - (h : ℝ)) ^ 2) =
      (Real.Gamma (h : ℝ)) ^ 2 * (Real.Gamma ((N : ℝ) + 2 - (h : ℝ))) ^ 2 := by
  rw [show (Finset.Icc 1 (N + 1)).erase h = Finset.Ico 1 h ∪ Finset.Ioc h (N + 1) by
      ext j; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico,
        Finset.mem_Ioc]; omega,
    Finset.prod_union (Finset.disjoint_left.mpr fun j h1 h2 ↦ by
      rw [Finset.mem_Ico] at h1; rw [Finset.mem_Ioc] at h2; omega)]
  have hleft : (∏ j ∈ Finset.Ico 1 h, ((j : ℝ) - (h : ℝ)) ^ 2) = (Real.Gamma (h : ℝ)) ^ 2 := by
    trans ∏ k ∈ Finset.Icc 1 (h - 1), (k : ℝ) ^ 2
    · refine Finset.prod_bij (fun j _ ↦ h - j)
        (fun j hj ↦ by rw [Finset.mem_Ico] at hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun _ hj₁ _ hj₂ heq ↦ by rw [Finset.mem_Ico] at hj₁ hj₂; omega)
        (fun k hk ↦ by rw [Finset.mem_Icc] at hk
                       exact ⟨h - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun j hj ↦ by rw [Finset.mem_Ico] at hj; rw [Nat.cast_sub hj.2.le]; ring)
    · rw [prod_Icc_natCast_sq, show (h : ℝ) = ((h - 1 : ℕ) : ℝ) + 1 by
          rw [Nat.cast_sub hh1, Nat.cast_one]; ring, Real.Gamma_nat_eq_factorial]
  have hright : (∏ j ∈ Finset.Ioc h (N + 1), ((j : ℝ) - (h : ℝ)) ^ 2) =
      (Real.Gamma ((N : ℝ) + 2 - (h : ℝ))) ^ 2 := by
    trans ∏ k ∈ Finset.Icc 1 (N + 1 - h), (k : ℝ) ^ 2
    · refine Finset.prod_bij (fun j _ ↦ j - h)
        (fun j hj ↦ by rw [Finset.mem_Ioc] at hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun _ hj₁ _ hj₂ heq ↦ by rw [Finset.mem_Ioc] at hj₁ hj₂; omega)
        (fun k hk ↦ by rw [Finset.mem_Icc] at hk
                       exact ⟨h + k, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun j hj ↦ by rw [Finset.mem_Ioc] at hj; rw [Nat.cast_sub hj.1.le])
    · rw [prod_Icc_natCast_sq, show (N : ℝ) + 2 - (h : ℝ) = ((N + 1 - h : ℕ) : ℝ) + 1 by
          rw [Nat.cast_sub hhN, Nat.cast_add, Nat.cast_one]; ring, Real.Gamma_nat_eq_factorial]
  rw [hleft, hright]

private lemma half_int_shift_ne_zero (h : ℕ) (k : ℤ) : (k : ℝ) + 3 / 2 - (h : ℝ) ≠ 0 := by
  intro h0
  have h1 : ((2 * k + 3 - 2 * (h : ℤ) : ℤ) : ℝ) = 0 := by push_cast; linarith
  exact absurd (Int.cast_eq_zero.mp h1) (by omega)

private lemma gamma_three_half_sub_nat_ne_zero (h : ℕ) : Real.Gamma (3 / 2 - (h : ℝ)) ≠ 0 :=
  Real.Gamma_ne_zero fun m hm ↦ half_int_shift_ne_zero h m (by push_cast at hm ⊢; linarith)

/-- Exact shifted product-to-Gamma identity $\prod_{j = 1}^N (j - h + 1/2)^2 =
(\Gamma(N + 3/2 - h) / \Gamma(3/2 - h))^2$ (`main.tex:527`). -/
theorem prod_shifted_index_sq_eq_gamma (N : ℕ) {h : ℝ}
    (hh : ∀ k : ℕ, k < N → (k : ℝ) + 3 / 2 - h ≠ 0) (hΓ : Real.Gamma (3 / 2 - h) ≠ 0) :
    (∏ j ∈ Finset.Icc 1 N, ((j : ℝ) - h + 1 / 2) ^ 2) =
      (Real.Gamma ((N : ℝ) + 3 / 2 - h) / Real.Gamma (3 / 2 - h)) ^ 2 := by
  induction N with
  | zero => simp [div_self hΓ]
  | succ m ih =>
    rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by ext x; simp; omega,
      Finset.prod_insert (by simp), ih (fun k hk ↦ hh k (Nat.lt_succ_of_lt hk)),
      show ((m + 1 : ℕ) : ℝ) + 3 / 2 - h = ((m : ℝ) + 3 / 2 - h) + 1 by push_cast; ring,
      Real.Gamma_add_one (hh m (Nat.lt_succ_self m)),
      show ((m + 1 : ℕ) : ℝ) - h + 1 / 2 = (m : ℝ) + 3 / 2 - h by push_cast; ring]
    ring

/-- Exact finite-$N$ bridge identifying `twoSpinonRescaledFormFactor` on the paper's unrescaled
$1 / L$-spaced uniform grid $\bar{\mu}_j = (j + 1) / L$ ($j = 0, \dots, N$,
`main.tex:522–532`) with `gammaRescaledTwoSpinon` (`main.tex:532`), rather than the
$(2\pi / L)$-spaced Fermi-sea grid (`zeroTempHoleGrid`, `main.tex:466`). -/
theorem twoSpinonRescaledFormFactor_uniform_eq_gamma {N h₁ h₂ : ℕ}
    (hh₁1 : 1 ≤ h₁) (hh₁N : h₁ ≤ N + 1) (hh₂1 : 1 ≤ h₂) (hh₂N : h₂ ≤ N + 1)
    {L : ℝ} (hL : L ≠ 0) :
    twoSpinonRescaledFormFactor
        (fun j : Fin (N + 1) ↦ ((j.1 + 1 : ℕ) : ℝ) / L)
        (twoSpinonMidpoints (fun j : Fin (N + 1) ↦ ((j.1 + 1 : ℕ) : ℝ) / L))
        ((h₁ : ℝ) / L) ((h₂ : ℝ) / L) =
      gammaRescaledTwoSpinon L (h₁ : ℝ) (h₂ : ℝ) N := by
  let barmu : Fin (N + 1) → ℝ := fun j ↦ ((j.1 + 1 : ℕ) : ℝ) / L
  have hbarmu_inj : Function.Injective barmu := fun j k hjk ↦
    Fin.ext (by have := Nat.cast_inj.mp ((div_left_inj₀ hL).mp hjk); omega)
  have hsingle (h : ℕ) (hh1 : 1 ≤ h) (hhN : h ≤ N + 1) :
      (∏ j : Fin N, (twoSpinonMidpoints barmu j - (h : ℝ) / L) ^ 2) /
          dotProdDiff barmu ((h : ℝ) / L) =
        (Real.Gamma ((N : ℝ) + 3 / 2 - (h : ℝ))) ^ 2 /
          ((Real.Gamma (h : ℝ)) ^ 2 * (Real.Gamma ((N : ℝ) + 2 - (h : ℝ))) ^ 2 *
            (Real.Gamma (3 / 2 - (h : ℝ))) ^ 2) := by
    let idx : Fin (N + 1) := ⟨h - 1, by omega⟩
    have hidx_val : barmu idx = (h : ℝ) / L := by
      dsimp only [barmu, idx]; rw [show h - 1 + 1 = h by omega]
    have hnum : (∏ j : Fin N, (twoSpinonMidpoints barmu j - (h : ℝ) / L) ^ 2) =
        (L ^ 2)⁻¹ ^ N * ∏ j ∈ Finset.Icc 1 N, ((j : ℝ) - h + 1 / 2) ^ 2 := by
      trans ∏ j ∈ Finset.Icc 1 N, ((L ^ 2)⁻¹ * ((j : ℝ) - h + 1 / 2) ^ 2)
      · exact Finset.prod_bij (fun j _ ↦ j.1 + 1) (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, j.2⟩)
          (fun _ _ _ _ hjk ↦ Fin.ext (by omega))
          (fun r hr ↦ by rw [Finset.mem_Icc] at hr
                         exact ⟨⟨r - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩)
          (fun j _ ↦ by
            simp only [twoSpinonMidpoints_apply, barmu, Fin.val_castSucc, Fin.val_succ]
            push_cast; field_simp [hL]; ring)
      · rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
    have hden : dotProdDiff barmu ((h : ℝ) / L) =
        (L ^ 2)⁻¹ ^ N * ∏ j ∈ (Finset.Icc 1 (N + 1)).erase h, ((j : ℝ) - h) ^ 2 := by
      rw [← hidx_val, dotProdDiff_at_idx hbarmu_inj idx]
      trans ∏ j ∈ (Finset.Icc 1 (N + 1)).erase h, ((L ^ 2)⁻¹ * ((j : ℝ) - h) ^ 2)
      · refine Finset.prod_bij (fun j _ ↦ j.1 + 1)
          (fun j hj ↦ by rw [Finset.mem_erase] at hj ⊢
                         exact ⟨fun _ ↦ hj.1 (Fin.ext (by dsimp [idx]; omega)),
                           Finset.mem_Icc.mpr ⟨by omega, j.2⟩⟩)
          (fun _ _ _ _ hjk ↦ Fin.ext (by omega))
          (fun r hr ↦ by
            rw [Finset.mem_erase, Finset.mem_Icc] at hr
            exact ⟨⟨r - 1, by omega⟩, Finset.mem_erase.mpr ⟨fun heq ↦ hr.1 (by
              have := congrArg Fin.val heq; dsimp [idx] at this; omega), Finset.mem_univ _⟩,
              by dsimp; omega⟩)
          (fun j _ ↦ by rw [hidx_val]; dsimp only [barmu]; push_cast; field_simp [hL])
      · rw [Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨hh1, hhN⟩), Nat.card_Icc,
          show N + 1 + 1 - 1 - 1 = N by omega]
    rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero _ (inv_ne_zero (pow_ne_zero 2 hL))),
      prod_shifted_index_sq_eq_gamma N (fun k _ ↦ by simpa using half_int_shift_ne_zero h (k : ℤ))
        (gamma_three_half_sub_nat_ne_zero h),
      prod_index_diff_sq_eq_gamma hh1 hhN, div_pow]; ring
  rw [twoSpinonRescaledFormFactor_apply, gammaRescaledTwoSpinon_apply,
    hsingle h₁ hh₁1 hh₁N, hsingle h₂ hh₂1 hh₂N,
    show ((h₁ : ℝ) / L - (h₂ : ℝ) / L) ^ 2 = (((h₁ : ℝ) - (h₂ : ℝ)) / L) ^ 2 by ring]

/-- Real Gamma-ratio asymptotic $\Gamma(N + a) / (\Gamma(N + b)\,N^{a - b}) \to 1$ as
$N \to \infty$, deduced from `Complex.norm_gamma_ratio_div_cpow_sub_one_le`. -/
theorem tendsto_real_gamma_ratio_div_rpow (a b : ℝ) :
    Tendsto (fun N : ℕ ↦
      Real.Gamma ((N : ℝ) + a) / Real.Gamma ((N : ℝ) + b) / (N : ℝ) ^ (a - b))
      atTop (𝓝 1) := by
  let R : ℝ := max ‖(a : ℂ)‖ ‖(b : ℂ)‖; let C : ℝ := 16 + 12 * R ^ 2 + 4 * R
  have hR : 0 ≤ R := le_trans (norm_nonneg _) (le_max_left _ _)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
      Tendsto (fun N : ℕ ↦ C / (N : ℝ)) atTop (𝓝 0)) ε hε
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (8 + 6 * R ^ 2 + 2 * R)
  refine ⟨max N₁ (max N₂ 1), fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hbound := PaperLib.Complex.norm_gamma_ratio_div_cpow_sub_one_le hR
    (hN₂.trans (Nat.cast_le.mpr (by omega))) (le_max_left _ _) (le_max_right _ _) (n := N)
  have hC := hN₁ N (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (by positivity) hN_pos.le)] at hC
  rw [show Complex.Gamma ((N : ℂ) + a) / Complex.Gamma ((N : ℂ) + b) /
      ((N : ℂ) ^ ((a : ℂ) - b)) - 1 =
      ((Real.Gamma ((N : ℝ) + a) / Real.Gamma ((N : ℝ) + b) / N ^ (a - b) - 1 : ℝ) : ℂ) by
    simp only [← Complex.ofReal_natCast, ← Complex.ofReal_add, ← Complex.ofReal_sub,
      Complex.Gamma_ofReal, ← Complex.ofReal_cpow hN_pos.le, ← Complex.ofReal_div]
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub],
    Complex.norm_real, Real.norm_eq_abs, ← Real.dist_eq] at hbound
  exact hbound.trans_lt hC

private lemma tendsto_natCast_mul_gamma_ratio_sq (h : ℝ) :
    Tendsto (fun N : ℕ ↦
      (N : ℝ) * (Real.Gamma ((N : ℝ) + 3 / 2 - h) / Real.Gamma ((N : ℝ) + 2 - h)) ^ 2)
      atTop (𝓝 1) := by
  have h1 := (tendsto_real_gamma_ratio_div_rpow (3 / 2 - h) (2 - h)).pow 2
  rw [one_pow] at h1; refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hrpow : ((N : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (N : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_pos.mpr hN).le]
    norm_num [Real.rpow_neg_one]
  rw [show (N : ℝ) + 3 / 2 - h = (N : ℝ) + (3 / 2 - h) by ring, show (N : ℝ) + 2 - h =
    (N : ℝ) + (2 - h) by ring, show (3 / 2 - h) - (2 - h) = -(1 / 2 : ℝ) by ring, div_pow,
    hrpow, div_inv_eq_mul, mul_comm]

/-- Repaired large-$N$ Stirling asymptotic scaling of `gammaRescaledTwoSpinon`:
$$
  N^2\,\tilde{F}_{2\mathrm{sp}}(h_1, h_2; N) \xrightarrow{N \to \infty}
  \frac{((h_1 - h_2)/L)^2}{\Gamma(h_1)^2 \Gamma(3/2 - h_1)^2 \Gamma(h_2)^2 \Gamma(3/2 - h_2)^2}.
$$
The true asymptotic proportionality constant is $1$, repairing the spurious $e^{-1/2}$ factor
written at `main.tex:539` of the source paper. -/
theorem tendsto_sq_mul_gammaRescaledTwoSpinon (L h₁ h₂ : ℝ) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 2 * gammaRescaledTwoSpinon L h₁ h₂ N) atTop
      (𝓝 (((h₁ - h₂) / L) ^ 2 /
        ((Real.Gamma h₁) ^ 2 * (Real.Gamma (3 / 2 - h₁)) ^ 2 *
          (Real.Gamma h₂) ^ 2 * (Real.Gamma (3 / 2 - h₂)) ^ 2))) := by
  have hlim := (tendsto_const_nhds (x := ((h₁ - h₂) / L) ^ 2 /
    ((Real.Gamma h₁) ^ 2 * (Real.Gamma (3 / 2 - h₁)) ^ 2 *
      (Real.Gamma h₂) ^ 2 * (Real.Gamma (3 / 2 - h₂)) ^ 2))).mul
    ((tendsto_natCast_mul_gamma_ratio_sq h₁).mul (tendsto_natCast_mul_gamma_ratio_sq h₂))
  rw [mul_one, mul_one] at hlim; refine hlim.congr fun N ↦ ?_
  rw [gammaRescaledTwoSpinon_apply, div_pow, div_pow]; simp only [div_eq_mul_inv, mul_inv]; ring

/-- Euler reflection identity for `gammaRescaledTwoSpinon` (`main.tex:545`), rewriting
$1 / \Gamma(3/2 - h_\ell)^2 = \pi^{-2} \sin^2(\pi(3/2 - h_\ell)) \Gamma(h_\ell - 1/2)^2$ to
avoid poles when $h_\ell$ lies near $N$. -/
theorem gammaRescaledTwoSpinon_reflection (L h₁ h₂ : ℝ) (N : ℕ)
    (hsin₁ : Real.sin (Real.pi * (3 / 2 - h₁)) ≠ 0)
    (hsin₂ : Real.sin (Real.pi * (3 / 2 - h₂)) ≠ 0) :
    gammaRescaledTwoSpinon L h₁ h₂ N =
      ((h₁ - h₂) / L) ^ 2 *
        ((Real.Gamma ((N : ℝ) + 3 / 2 - h₁)) ^ 2 /
          ((Real.Gamma h₁) ^ 2 * (Real.Gamma ((N : ℝ) + 2 - h₁)) ^ 2) *
          Real.pi ^ (-2 : ℤ) * (Real.sin (Real.pi * (3 / 2 - h₁))) ^ 2 *
          (Real.Gamma (h₁ - 1 / 2)) ^ 2) *
        ((Real.Gamma ((N : ℝ) + 3 / 2 - h₂)) ^ 2 /
          ((Real.Gamma h₂) ^ 2 * (Real.Gamma ((N : ℝ) + 2 - h₂)) ^ 2) *
          Real.pi ^ (-2 : ℤ) * (Real.sin (Real.pi * (3 / 2 - h₂))) ^ 2 *
          (Real.Gamma (h₂ - 1 / 2)) ^ 2) := by
  have hrefl (x h : ℝ) (hsin : Real.sin (Real.pi * (3 / 2 - h)) ≠ 0) :
      x / ((Real.Gamma h) ^ 2 * (Real.Gamma ((N : ℝ) + 2 - h)) ^ 2 *
          (Real.Gamma (3 / 2 - h)) ^ 2) =
        x / ((Real.Gamma h) ^ 2 * (Real.Gamma ((N : ℝ) + 2 - h)) ^ 2) *
          Real.pi ^ (-2 : ℤ) * (Real.sin (Real.pi * (3 / 2 - h))) ^ 2 *
          (Real.Gamma (h - 1 / 2)) ^ 2 := by
    have hgam := Real.Gamma_mul_Gamma_one_sub (3 / 2 - h)
    rw [show 1 - (3 / 2 - h) = h - 1 / 2 by ring] at hgam
    have hprod : Real.Gamma (3 / 2 - h) *
        (Real.sin (Real.pi * (3 / 2 - h)) * Real.Gamma (h - 1 / 2) / Real.pi) = 1 := by
      calc _ = (Real.Gamma (3 / 2 - h) * Real.Gamma (h - 1 / 2)) *
              Real.sin (Real.pi * (3 / 2 - h)) / Real.pi := by ring
        _ = 1 := by rw [hgam, div_mul_cancel₀ _ hsin, div_self Real.pi_ne_zero]
    rw [div_eq_mul_inv x, mul_inv _ ((Real.Gamma (3 / 2 - h)) ^ 2), ← inv_pow,
      inv_eq_of_mul_eq_one_right hprod, zpow_neg, zpow_ofNat, div_eq_mul_inv x]
    field_simp [Real.pi_ne_zero]
  rw [gammaRescaledTwoSpinon_apply, hrefl _ h₁ hsin₁, hrefl _ h₂ hsin₂]; ring

private lemma twoSpinonRescaledFormFactor_add_const {N : ℕ} (barmu : Fin (N + 1) → ℝ)
    (lam : Fin N → ℝ) (c h₁ h₂ : ℝ) :
    twoSpinonRescaledFormFactor (fun j ↦ barmu j + c) (fun j ↦ lam j + c)
        (h₁ + c) (h₂ + c) = twoSpinonRescaledFormFactor barmu lam h₁ h₂ := by
  have hdot (h : ℝ) : dotProdDiff (fun j ↦ barmu j + c) (h + c) = dotProdDiff barmu h := by
    simp only [dotProdDiff_apply, ne_eq, add_left_inj, add_sub_add_right_eq_sub]
  simp only [twoSpinonRescaledFormFactor_apply, hdot, add_sub_add_right_eq_sub]

/-- Exact finite-$N$ bridge identifying `twoSpinonRescaledFormFactor` on the $(2\pi / L)$-spaced
Fermi-sea hole grid `zeroTempHoleGrid N L` (`main.tex:466`) with $(2\pi)^2$ times
`gammaRescaledTwoSpinon` (`main.tex:532`). -/
theorem twoSpinonRescaledFormFactor_fermiSea_eq_gamma {N : ℕ} (h₁ h₂ : Fin (N + 1))
    {L : ℝ} (hL : L ≠ 0) :
    twoSpinonRescaledFormFactor (zeroTempHoleGrid N L)
        (twoSpinonMidpoints (zeroTempHoleGrid N L))
        (zeroTempHoleGrid N L h₁) (zeroTempHoleGrid N L h₂) =
      (2 * Real.pi) ^ 2 *
        gammaRescaledTwoSpinon L ((h₁.1 + 1 : ℕ) : ℝ) ((h₂.1 + 1 : ℕ) : ℝ) N := by
  let L' : ℝ := L / (2 * Real.pi); let c : ℝ := (2 * Real.pi / L) * (-((N + 2 : ℕ) : ℝ) / 2)
  have hL' : L' ≠ 0 := div_ne_zero hL (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  let barmu : Fin (N + 1) → ℝ := fun j ↦ ((j.1 + 1 : ℕ) : ℝ) / L'
  have hgrid : zeroTempHoleGrid N L = fun j ↦ barmu j + c := by
    ext j; simp only [zeroTempHoleGrid_apply, fermiSeaQuantumNumber_apply, barmu, c, L']
    push_cast; field_simp [hL, Real.pi_ne_zero]; ring
  have hmid : twoSpinonMidpoints (zeroTempHoleGrid N L) =
      fun j ↦ twoSpinonMidpoints barmu j + c := by
    ext j; simp only [twoSpinonMidpoints_apply, hgrid]; ring
  rw [hmid, show zeroTempHoleGrid N L h₁ = ((h₁.1 + 1 : ℕ) : ℝ) / L' + c from congrFun hgrid h₁,
    show zeroTempHoleGrid N L h₂ = ((h₂.1 + 1 : ℕ) : ℝ) / L' + c from congrFun hgrid h₂,
    hgrid, twoSpinonRescaledFormFactor_add_const,
    twoSpinonRescaledFormFactor_uniform_eq_gamma (by omega) (by omega) (by omega) (by omega) hL']
  simp only [gammaRescaledTwoSpinon_apply, L']; field_simp [hL, Real.pi_ne_zero]

/-- Euler reflection identity for `twoSpinonRescaledFormFactor` on `zeroTempHoleGrid N L`,
combining `twoSpinonRescaledFormFactor_fermiSea_eq_gamma` with
`gammaRescaledTwoSpinon_reflection` (`main.tex:466, 545`). -/
theorem twoSpinonRescaledFormFactor_fermiSea_reflection (N : ℕ) (h₁ h₂ : Fin (N + 1))
    {L : ℝ} (hL : L ≠ 0)
    (hsin₁ : Real.sin (Real.pi * (3 / 2 - ((h₁.1 + 1 : ℕ) : ℝ))) ≠ 0)
    (hsin₂ : Real.sin (Real.pi * (3 / 2 - ((h₂.1 + 1 : ℕ) : ℝ))) ≠ 0) :
    twoSpinonRescaledFormFactor (zeroTempHoleGrid N L)
        (twoSpinonMidpoints (zeroTempHoleGrid N L))
        (zeroTempHoleGrid N L h₁) (zeroTempHoleGrid N L h₂) =
      (2 * Real.pi) ^ 2 * ((((h₁.1 + 1 : ℕ) : ℝ) - ((h₂.1 + 1 : ℕ) : ℝ)) / L) ^ 2 *
        ((Real.Gamma ((N : ℝ) + 3 / 2 - ((h₁.1 + 1 : ℕ) : ℝ))) ^ 2 /
          ((Real.Gamma ((h₁.1 + 1 : ℕ) : ℝ)) ^ 2 *
            (Real.Gamma ((N : ℝ) + 2 - ((h₁.1 + 1 : ℕ) : ℝ))) ^ 2) *
          Real.pi ^ (-2 : ℤ) * (Real.sin (Real.pi * (3 / 2 - ((h₁.1 + 1 : ℕ) : ℝ)))) ^ 2 *
          (Real.Gamma (((h₁.1 + 1 : ℕ) : ℝ) - 1 / 2)) ^ 2) *
        ((Real.Gamma ((N : ℝ) + 3 / 2 - ((h₂.1 + 1 : ℕ) : ℝ))) ^ 2 /
          ((Real.Gamma ((h₂.1 + 1 : ℕ) : ℝ)) ^ 2 *
            (Real.Gamma ((N : ℝ) + 2 - ((h₂.1 + 1 : ℕ) : ℝ))) ^ 2) *
          Real.pi ^ (-2 : ℤ) * (Real.sin (Real.pi * (3 / 2 - ((h₂.1 + 1 : ℕ) : ℝ)))) ^ 2 *
          (Real.Gamma (((h₂.1 + 1 : ℕ) : ℝ) - 1 / 2)) ^ 2) := by
  rw [twoSpinonRescaledFormFactor_fermiSea_eq_gamma h₁ h₂ hL,
    gammaRescaledTwoSpinon_reflection L _ _ N hsin₁ hsin₂]; ring

/-- Repaired large-$N$ Stirling asymptotic scaling of `twoSpinonRescaledFormFactor` on the
$(2\pi / L)$-spaced Fermi-sea hole grid `zeroTempHoleGrid N L` (`main.tex:466, 539`). -/
theorem tendsto_sq_mul_twoSpinonRescaledFormFactor_fermiSea {L : ℝ} (hL : L ≠ 0)
    {h₁ h₂ : ℕ} (hh₁ : 1 ≤ h₁) (hh₂ : 1 ≤ h₂) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 2 * twoSpinonRescaledFormFactor (zeroTempHoleGrid N L)
        (twoSpinonMidpoints (zeroTempHoleGrid N L))
        ((2 * Real.pi / L) * ((h₁ : ℝ) - ((N + 2 : ℕ) : ℝ) / 2))
        ((2 * Real.pi / L) * ((h₂ : ℝ) - ((N + 2 : ℕ) : ℝ) / 2)))
      atTop
      (𝓝 ((2 * Real.pi) ^ 2 * ((((h₁ : ℝ) - h₂) / L) ^ 2 /
        ((Real.Gamma h₁) ^ 2 * (Real.Gamma (3 / 2 - h₁)) ^ 2 *
          (Real.Gamma h₂) ^ 2 * (Real.Gamma (3 / 2 - h₂)) ^ 2)))) := by
  refine ((tendsto_const_nhds (x := (2 * Real.pi) ^ 2)).mul
    (tendsto_sq_mul_gammaRescaledTwoSpinon L h₁ h₂)).congr' ?_
  filter_upwards [eventually_ge_atTop (max h₁ h₂)] with N hN
  let i₁ : Fin (N + 1) := ⟨h₁ - 1, by omega⟩; let i₂ : Fin (N + 1) := ⟨h₂ - 1, by omega⟩
  have hi₁ : i₁.1 + 1 = h₁ := Nat.sub_add_cancel hh₁
  have hi₂ : i₂.1 + 1 = h₂ := Nat.sub_add_cancel hh₂
  have hz (i : Fin (N + 1)) (h : ℕ) (hi : i.1 + 1 = h) :
      zeroTempHoleGrid N L i = (2 * Real.pi / L) * ((h : ℝ) - ((N + 2 : ℕ) : ℝ) / 2) := by
    simp only [zeroTempHoleGrid_apply, fermiSeaQuantumNumber_apply]; push_cast
    rw [show (i.1 : ℝ) + 1 = (h : ℝ) by exact_mod_cast hi]; ring
  rw [← hz i₁ h₁ hi₁, ← hz i₂ h₂ hi₂, twoSpinonRescaledFormFactor_fermiSea_eq_gamma i₁ i₂ hL,
    hi₁, hi₂]; ring

/-! ### 4. Continuum Logarithmic Double-Integral Limit (`main.tex:447`, fn.) -/

private lemma continuousOn_intervalIntegral_of_continuousOn {a b c d : ℝ}
    (hcd : c ≤ d) (hca : a ≤ c) (hdb : d ≤ b) {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc a b ×ˢ Set.Icc a b)) :
    ContinuousOn (fun x ↦ ∫ y in c..d, f x y) (Set.Icc a b) := by
  have huc := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hf)
  rw [Metric.continuousOn_iff]; intro x hx ε hε
  obtain ⟨δ, hδ, hδ_bd⟩ := huc (ε / (d - c + 1)) (by positivity)
  refine ⟨δ, hδ, fun x' hx' hdist ↦ ?_⟩
  have hint (z : ℝ) (hz : z ∈ Set.Icc a b) : IntervalIntegrable (f z) volume c d :=
    (hf.comp (continuous_const.prodMk continuous_id).continuousOn (s := Set.Icc c d)
      fun y hy ↦ ⟨hz, hca.trans hy.1, hy.2.trans hdb⟩).intervalIntegrable_of_Icc hcd
  rw [dist_eq_norm, ← intervalIntegral.integral_sub (hint x' hx') (hint x hx)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (d - c + 1))
    fun y hy ↦ by
      rw [Set.uIoc_of_le hcd] at hy
      have hyab : y ∈ Set.Icc a b := ⟨hca.trans hy.1.le, hy.2.trans hdb⟩
      rw [← dist_eq_norm]
      exact (hδ_bd (x', y) ⟨hx', hyab⟩ (x, y) ⟨hx, hyab⟩
        (by simpa [dist_prod_same_right] using hdist)).le).trans_lt ?_
  rw [abs_of_nonneg (sub_nonneg.mpr hcd), div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
  gcongr; linarith

/-- Off-diagonal 2D Riemann-sum convergence for any continuous kernel on $[a, b]^2$:
$((b - a)/N)^2 \sum_{j \ne k} f(m_j, m_k) \to \int_a^b \int_a^b f(x, y)\,dy\,dx$ as $N \to \infty$
(`main.tex:447`, fn.). -/
theorem tendsto_offDiag_riemannSum_doubleIntegral {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ → ℝ} (hf : ContinuousOn (Function.uncurry f) (Set.Icc a b ×ˢ Set.Icc a b)) :
    Tendsto (fun N : ℕ ↦ ((b - a) / (N : ℝ)) ^ 2 *
        ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j,
          f (a + ((j.1 : ℝ) + 1 / 2) * ((b - a) / (N : ℝ)))
            (a + ((k.1 : ℝ) + 1 / 2) * ((b - a) / (N : ℝ))))
      atTop (𝓝 (∫ x in a..b, ∫ y in a..b, f x y)) := by
  have huc := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hf)
  obtain ⟨p₀, _, hp₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    (s := Set.Icc a b ×ˢ Set.Icc a b)
    ⟨(a, a), ⟨Set.left_mem_Icc.mpr hab.le, Set.left_mem_Icc.mpr hab.le⟩⟩ hf.norm
  let M : ℝ := ‖Function.uncurry f p₀‖; rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, hδ_bd⟩ := huc (ε / (2 * (b - a) ^ 2)) (by positivity)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((b - a) / δ)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * (b - a) ^ 2 * M / ε)
  refine ⟨max 1 (max N₁ N₂), fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let h : ℝ := (b - a) / N; have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) hN_pos
  have hhδ : h < δ := (div_lt_iff₀ hN_pos).mpr <| by
    rw [div_lt_iff₀ hδ] at hN₁; nlinarith [hδ.le, (Nat.cast_le.mpr (by omega) : (N₁ : ℝ) ≤ N)]
  have hdiag : (b - a) ^ 2 * M / N < ε / 2 := (div_lt_iff₀ hN_pos).mpr <| by
    rw [div_lt_iff₀ hε] at hN₂; nlinarith [hε.le, (Nat.cast_le.mpr (by omega) : (N₂ : ℝ) ≤ N)]
  let pts : ℕ → ℝ := fun i ↦ a + (i : ℝ) * h
  let m : Fin N → ℝ := fun j ↦ a + ((j.1 : ℝ) + 1 / 2) * h
  have hpts_le {i₁ i₂ : ℕ} (hi : i₁ ≤ i₂) : pts i₁ ≤ pts i₂ := by dsimp [pts]; gcongr
  have hptsN : pts N = b := by dsimp [pts, h]; field_simp [hN_pos.ne']; ring
  have hpts_mem {i : ℕ} (hi : i ≤ N) : pts i ∈ Set.Icc a b :=
    ⟨by dsimp [pts]; nlinarith, (hpts_le hi).trans_eq hptsN⟩
  have hm_mem (j : Fin N) : m j ∈ Set.Icc a b :=
    ⟨(hpts_mem j.2.le).1.trans (by dsimp [m, pts]; linarith),
      le_trans (by dsimp [m, pts]; push_cast; linarith) (hpts_mem j.2).2⟩
  have hpts_sub {i : ℕ} (hi : i < N) : Set.uIcc (pts i) (pts (i + 1)) ⊆ Set.Icc a b :=
    Set.uIcc_subset_Icc (hpts_mem hi.le) (hpts_mem hi)
  have hfy_int {x : ℝ} (hx : x ∈ Set.Icc a b) {i : ℕ} (hi : i < N) :
      IntervalIntegrable (f x) volume (pts i) (pts (i + 1)) :=
    ((hf.comp (continuous_const.prodMk continuous_id).continuousOn (s := Set.Icc a b)
      fun y hy ↦ ⟨hx, hy⟩).mono (hpts_sub hi)).intervalIntegrable
  have hcell_int (k : Fin N) := continuousOn_intervalIntegral_of_continuousOn
    (hpts_le k.1.le_succ) (hpts_mem k.2.le).1 (hpts_mem k.2).2 hf
  have hI_split : (∫ x in a..b, ∫ y in a..b, f x y) = ∑ j : Fin N, ∑ k : Fin N,
      ∫ x in pts j.1..pts (j.1 + 1), ∫ y in pts k.1..pts (k.1 + 1), f x y := by
    rw [show (∫ x in a..b, ∫ y in a..b, f x y) = ∫ x in pts 0..pts N, ∫ y in a..b, f x y by
        rw [show pts 0 = a by simp [pts], hptsN],
      ← intervalIntegral.sum_integral_adjacent_intervals (a := pts) (n := N) fun j hj ↦
        ((continuousOn_intervalIntegral_of_continuousOn hab.le le_rfl le_rfl hf).mono
          (hpts_sub hj)).intervalIntegrable,
      ← Fin.sum_univ_eq_sum_range (fun j ↦ ∫ x in pts j..pts (j + 1), ∫ y in a..b, f x y)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_congr
      (g := fun x ↦ ∑ k : Fin N, ∫ y in pts k.1..pts (k.1 + 1), f x y) fun x hx ↦ by
        dsimp only; rw [show a = pts 0 by simp [pts], ← hptsN,
          Fin.sum_univ_eq_sum_range (fun k ↦ ∫ y in pts k..pts (k + 1), f x y)]
        exact (intervalIntegral.sum_integral_adjacent_intervals (a := pts) (n := N) fun k hk ↦
          hfy_int (hpts_sub j.2 hx) hk).symm]
    exact intervalIntegral.integral_finsetSum fun k _ ↦
      ((hcell_int k).mono (hpts_sub j.2)).intervalIntegrable
  have hcell_err (j k : Fin N) :
      ‖(∫ x in pts j.1..pts (j.1 + 1), ∫ y in pts k.1..pts (k.1 + 1), f x y) -
          h ^ 2 * f (m j) (m k)‖ ≤ (ε / (2 * (b - a) ^ 2)) * h ^ 2 := by
    have hd (i : ℕ) : pts (i + 1) - pts i = h := by dsimp [pts]; push_cast; ring
    rw [show h ^ 2 * f (m j) (m k) = ∫ _x in pts j.1..pts (j.1 + 1),
        ∫ _y in pts k.1..pts (k.1 + 1), f (m j) (m k) by
        simp only [intervalIntegral.integral_const, hd, smul_eq_mul]; ring,
      ← intervalIntegral.integral_sub ((hcell_int k).mono (hpts_sub j.2)).intervalIntegrable
        intervalIntegrable_const]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := (ε / (2 * (b - a) ^ 2)) * h) fun x hx ↦ ?_).trans_eq
      (by simp [hd, abs_of_pos hh_pos]; ring)
    rw [Set.uIoc_of_le (hpts_le j.1.le_succ)] at hx
    have hxab := hpts_sub j.2 (Set.Icc_subset_uIcc (Set.Ioc_subset_Icc_self hx))
    rw [← intervalIntegral.integral_sub (hfy_int hxab k.2) intervalIntegrable_const]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (2 * (b - a) ^ 2))
      fun y hy ↦ ?_).trans_eq (by simp [hd, abs_of_pos hh_pos])
    rw [Set.uIoc_of_le (hpts_le k.1.le_succ)] at hy
    refine (hδ_bd (x, y) ⟨hxab, hpts_sub k.2 (Set.Icc_subset_uIcc (Set.Ioc_subset_Icc_self hy))⟩
      (m j, m k) ⟨hm_mem j, hm_mem k⟩ ?_).le
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
    dsimp [pts, m] at hx hy ⊢; push_cast at hx hy ⊢
    exact ⟨⟨by linarith [hx.1, hhδ], by linarith [hx.2, hhδ]⟩,
      ⟨by linarith [hy.1, hhδ], by linarith [hy.2, hhδ]⟩⟩
  let Rfull : ℝ := h ^ 2 * ∑ j : Fin N, ∑ k : Fin N, f (m j) (m k)
  let Roff : ℝ := h ^ 2 * ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j, f (m j) (m k)
  have hdiff1 : ‖Rfull - ∫ x in a..b, ∫ y in a..b, f x y‖ ≤ ε / 2 := by
    rw [norm_sub_rev, show (∫ x in a..b, ∫ y in a..b, f x y) - Rfull = ∑ j : Fin N, ∑ k : Fin N,
      ((∫ x in pts j.1..pts (j.1 + 1), ∫ y in pts k.1..pts (k.1 + 1), f x y) -
        h ^ 2 * f (m j) (m k)) by
      dsimp [Rfull]; rw [hI_split, Finset.mul_sum]
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]]
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun k _ ↦ hcell_err j k))).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [h]; field_simp [hN_pos.ne', sub_ne_zero.mpr hab.ne']
  have hdiff2 : ‖Roff - Rfull‖ < ε / 2 := by
    have hsub : Rfull - Roff = h ^ 2 * ∑ j : Fin N, f (m j) (m j) := by
      dsimp [Rfull, Roff]; rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.add_sum_erase Finset.univ (fun k ↦ f (m j) (m k)) (Finset.mem_univ j)]; ring
    rw [norm_sub_rev, hsub, norm_mul, Real.norm_of_nonneg (sq_nonneg h)]
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
      hp₀ (a := (m j, m j)) ⟨hm_mem j, hm_mem j⟩)) (sq_nonneg h)).trans_lt (lt_of_eq_of_lt (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp [h, M]; field_simp [hN_pos.ne']) hdiag)
  rw [Real.dist_eq, ← Real.norm_eq_abs]; change ‖Roff - ∫ x in a..b, ∫ y in a..b, f x y‖ < ε
  exact (norm_sub_le_norm_sub_add_norm_sub Roff Rfull _).trans_lt (by linarith)

private lemma integral_mul_log_zero_right {c : ℝ} (hc : 0 ≤ c) :
    ∫ u in (0 : ℝ)..c, u * Real.log u = c ^ 2 / 2 * Real.log c - c ^ 2 / 4 := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  let G : ℝ → ℝ := fun u ↦ u / 2 * (u * Real.log u) - u ^ 2 / 4
  have hcont : ContinuousOn G (Set.Icc 0 c) := (((continuous_id.div_const 2).mul
    Real.continuous_mul_log).sub ((continuous_pow 2).div_const 4)).continuousOn
  have hderiv : ∀ u ∈ Set.Ioo 0 c, HasDerivAt G (u * Real.log u) u := fun u hu ↦ by
    convert (((hasDerivAt_id' u).div_const 2).mul (Real.hasDerivAt_mul_log hu.1.ne')).sub
      ((hasDerivAt_pow 2 u).div_const 4) using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc_pos.le hcont hderiv
    (Real.continuous_mul_log.intervalIntegrable 0 c)]
  dsimp [G]; simp; ring

/-- Exact closed form of the 2D Coulomb logarithmic integral on $[a, b]^2$:
$\int_a^b \int_a^b \log |x - y|\,dy\,dx = (b - a)^2 (\log(b - a) - 3/2)$ for $a < b$
(`main.tex:447`, fn.). -/
theorem coulombLog_doubleIntegral {a b : ℝ} (hab : a < b) :
    (∫ x in a..b, ∫ y in a..b, Real.log |x - y|) =
      (b - a) ^ 2 * (Real.log (b - a) - 3 / 2) := by
  have hinner (x : ℝ) : (∫ y in a..b, Real.log |x - y|) =
      (x - a) * Real.log (x - a) + (b - x) * Real.log (b - x) - (b - a) := by
    simp_rw [Real.log_abs, intervalIntegral.integral_comp_sub_left Real.log x, integral_log]
    rw [← Real.log_neg_eq_log (x - b), neg_sub]; ring
  have h1 : IntervalIntegrable (fun x ↦ (x - a) * Real.log (x - a)) volume a b :=
    (Real.continuous_mul_log.comp (continuous_id.sub continuous_const)).intervalIntegrable a b
  have h2 : IntervalIntegrable (fun x ↦ (b - x) * Real.log (b - x)) volume a b :=
    (Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).intervalIntegrable a b
  simp_rw [hinner]
  rw [intervalIntegral.integral_sub (h1.add h2) intervalIntegrable_const,
    intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_comp_sub_right (fun u ↦ u * Real.log u) a,
    intervalIntegral.integral_comp_sub_left (fun u ↦ u * Real.log u) b, sub_self, sub_self,
    integral_mul_log_zero_right (sub_nonneg.mpr hab.le), intervalIntegral.integral_const,
    smul_eq_mul]; ring

private lemma sum_offDiag_natAbs (N : ℕ) (g : ℕ → ℝ) :
    (∑ j : Fin N, ∑ k ∈ Finset.univ.erase j, g (Int.natAbs ((j.1 : ℤ) - (k.1 : ℤ)))) =
      2 * ∑ d ∈ Finset.Ico 1 N, ((N - d : ℕ) : ℝ) * g d := by
  have hsum : (∑ j : Fin N, ∑ k ∈ Finset.univ.erase j,
      g (Int.natAbs ((j.1 : ℤ) - (k.1 : ℤ)))) =
      (∑ j : Fin N, ∑ k ∈ Finset.Iio j, g (j.1 - k.1)) +
        ∑ j : Fin N, ∑ k ∈ Finset.Ioi j, g (k.1 - j.1) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [erase_eq_Iio_union_Ioi j, Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦
      ((Finset.mem_Iio.mp h1).trans (Finset.mem_Ioi.mp h2)).false)]
    congr 1 <;> refine Finset.sum_congr rfl fun k hk ↦ congrArg g <| by
      simp only [Finset.mem_Iio, Finset.mem_Ioi, Fin.lt_def] at hk; omega
  have hIio : (∑ j : Fin N, ∑ k ∈ Finset.Iio j, g (j.1 - k.1)) =
      ∑ d ∈ Finset.Ico 1 N, ((N - d : ℕ) : ℝ) * g d := by
    have hinner (j : Fin N) : (∑ k ∈ Finset.Iio j, g (j.1 - k.1)) =
        ∑ d ∈ Finset.Ico 1 N, if d ≤ j.1 then g d else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun k _ ↦ j.1 - k.1)
        (fun k hk ↦ by simp only [Finset.mem_Iio, Fin.lt_def] at hk
                       simp only [Finset.mem_filter, Finset.mem_Ico]; omega)
        (fun k₁ hk₁ k₂ hk₂ _ ↦ Fin.ext <| by
          simp only [Finset.mem_Iio, Fin.lt_def] at hk₁ hk₂; omega)
        (fun d hd ↦ by
          simp only [Finset.mem_filter, Finset.mem_Ico] at hd
          exact ⟨⟨j.1 - d, by omega⟩, Finset.mem_Iio.mpr (Fin.mk_lt_mk.mpr (by omega)),
            by dsimp; omega⟩)
        (fun _ _ ↦ rfl)
    simp_rw [hinner,
      Fin.sum_univ_eq_sum_range (fun j ↦ ∑ d ∈ Finset.Ico 1 N, if d ≤ j then g d else 0)]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Finset.mem_Ico] at hd; rw [← Finset.sum_filter,
      show (Finset.range N).filter (fun j ↦ d ≤ j) = Finset.Ico d N by ext j; simp; omega,
      Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  rw [hsum, sum_Ioi_eq_sum_Iio (fun j k ↦ g (k.1 - j.1)), hIio, two_mul]

private lemma tendsto_antitone_coulombWeight_sum :
    Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * ∑ d ∈ Finset.Ico 1 N,
        (1 - (d : ℝ) / (N : ℝ)) * (-Real.log ((d : ℝ) / (N : ℝ))))
      atTop (𝓝 (3 / 4 : ℝ)) := by
  let h : ℝ → ℝ := fun t ↦ (1 - t) * (-Real.log t)
  have h_eq : h = fun t ↦ -Real.log t + t * Real.log t := funext fun t ↦ by dsimp [h]; ring
  have h_int (a b : ℝ) : IntervalIntegrable h volume a b := by
    rw [h_eq]; exact intervalIntegral.intervalIntegrable_log'.neg.add
      (Real.continuous_mul_log.intervalIntegrable a b)
  have h_int_01 : (∫ t in (0 : ℝ)..1, h t) = 3 / 4 := by
    rw [show (fun t ↦ h t) = fun t ↦ -Real.log t + t * Real.log t from h_eq,
      intervalIntegral.integral_add (f := fun t ↦ -Real.log t)
        intervalIntegral.intervalIntegrable_log'.neg
        (Real.continuous_mul_log.intervalIntegrable 0 1),
      intervalIntegral.integral_neg, integral_log, integral_mul_log_zero_right zero_le_one]
    norm_num
  have h_anti {t₁ t₂ : ℝ} (h1 : 0 < t₁) (h12 : t₁ ≤ t₂) (h2 : t₂ ≤ 1) : h t₂ ≤ h t₁ :=
    mul_le_mul (by linarith) (neg_le_neg (Real.log_le_log h1 h12))
      (neg_nonneg.mpr (Real.log_nonpos (h1.le.trans h12) h2)) (by linarith)
  have h_bounds (N : ℕ) (hN : 2 ≤ N) : (∫ t in (1 / (N : ℝ))..1, h t) ≤
      (1 / (N : ℝ)) * ∑ d ∈ Finset.Ico 1 N, h ((d : ℝ) / (N : ℝ)) ∧
      (1 / (N : ℝ)) * ∑ d ∈ Finset.Ico 1 N, h ((d : ℝ) / (N : ℝ)) ≤
      (1 / (N : ℝ)) * h (1 / (N : ℝ)) + ∫ t in (1 / (N : ℝ))..1, h t := by
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    let p : ℕ → ℝ := fun k ↦ (k : ℝ) / N
    let s : ℕ → ℝ := fun k ↦ (1 / (N : ℝ)) * h (p k)
    have hp_diff (k : ℕ) : p (k + 1) - p k = 1 / (N : ℝ) := by dsimp [p]; push_cast; ring
    have hp_le (k : ℕ) : p k ≤ p (k + 1) := by dsimp [p]; gcongr; norm_num
    have hI : (∫ t in (1 / (N : ℝ))..1, h t) =
        ∑ k ∈ Finset.Ico 1 N, ∫ t in p k..p (k + 1), h t := by
      conv_lhs =>
        rw [show (1 / (N : ℝ)) = p 1 by simp [p], show (1 : ℝ) = p N by simp [p, hN_pos.ne']]
      exact (intervalIntegral.sum_integral_adjacent_intervals_Ico (by omega : 1 ≤ N)
        fun k _ ↦ h_int (p k) (p (k + 1))).symm
    have h_up (k : ℕ) (hk : k ∈ Finset.Ico 1 N) : ∫ t in p k..p (k + 1), h t ≤ s k := by
      rw [Finset.mem_Ico] at hk
      simpa [s, hp_diff, mul_comm] using intervalIntegral.integral_mono_on (hp_le k) (h_int _ _)
        intervalIntegrable_const fun t ht ↦ h_anti (div_pos (Nat.cast_pos.mpr hk.1) hN_pos)
          ht.1 (ht.2.trans (by dsimp [p]; rw [div_le_one hN_pos]; exact_mod_cast hk.2))
    have h_lo (k : ℕ) (hk : k ∈ Finset.Ico 1 N) : s (k + 1) ≤ ∫ t in p k..p (k + 1), h t := by
      rw [Finset.mem_Ico] at hk
      simpa [s, hp_diff, mul_comm] using intervalIntegral.integral_mono_on (hp_le k)
        intervalIntegrable_const (h_int _ _) fun t ht ↦ h_anti (lt_of_lt_of_le
          (div_pos (Nat.cast_pos.mpr hk.1) hN_pos) ht.1) ht.2
          (by dsimp [p]; rw [div_le_one hN_pos]; exact_mod_cast hk.2)
    have hshift : ∑ d ∈ Finset.Ico 2 N, s d = ∑ k ∈ Finset.Ico 1 N, s (k + 1) := by
      have hsN : s N = 0 := by dsimp [s, h, p]; simp [div_self hN_pos.ne']
      rw [← add_zero (∑ d ∈ Finset.Ico 2 N, s d), ← hsN, ← Finset.sum_Ico_succ_top hN s,
        show (2 : ℕ) = 1 + 1 from rfl, ← Finset.sum_Ico_add s 1 N 1]; simp_rw [Nat.add_comm 1]
    refine ⟨by rw [hI, Finset.mul_sum]; exact Finset.sum_le_sum h_up, ?_⟩
    rw [hI]; conv_lhs =>
      rw [show Finset.Ico 1 N = insert 1 (Finset.Ico 2 N) by ext x; simp; omega,
        Finset.sum_insert (by simp)]
    rw [mul_add, Finset.mul_sum, show ((1 : ℕ) : ℝ) / N = 1 / N by norm_num,
      show ∑ d ∈ Finset.Ico 2 N, 1 / (N : ℝ) * h ((d : ℝ) / N) =
        ∑ d ∈ Finset.Ico 2 N, s d from rfl, hshift]
    linarith [Finset.sum_le_sum h_lo]
  have h_lim_int : Tendsto (fun N : ℕ ↦ ∫ t in (1 / (N : ℝ))..1, h t) atTop (𝓝 (3 / 4 : ℝ)) := by
    have hcomp := (intervalIntegral.continuous_primitive h_int 1).neg.continuousAt.tendsto.comp
      tendsto_one_div_atTop_nhds_zero_nat
    rw [show ((-fun b ↦ ∫ x in (1 : ℝ)..b, h x) 0) = 3 / 4 by
      dsimp; rw [intervalIntegral.integral_symm, neg_neg]; exact h_int_01] at hcomp
    exact hcomp.congr fun N ↦ by dsimp; rw [intervalIntegral.integral_symm, neg_neg]
  have h_lim_err : Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * h (1 / (N : ℝ))) atTop (𝓝 0) := by
    have hlogN : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
      simpa [Real.rpow_one, Function.comp_def] using
        (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.comp
          tendsto_natCast_atTop_atTop
    have hprod := ((tendsto_const_nhds (x := (1 : ℝ))).sub
      tendsto_one_div_atTop_nhds_zero_nat).mul hlogN
    rw [sub_zero, mul_zero] at hprod; refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N _
    dsimp [h]; rw [one_div, Real.log_inv, neg_neg]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lim_int
    (by simpa using h_lim_err.add h_lim_int)
    (eventually_ge_atTop 2 |>.mono fun N hN ↦ (h_bounds N hN).1)
    (eventually_ge_atTop 2 |>.mono fun N hN ↦ by simpa only [one_div] using (h_bounds N hN).2)

/-- Continuum $L \to \infty$ double-integral limit for the singular Coulomb logarithmic kernel on
$[a, b]^2$ (`main.tex:447`, fn.):
$((b - a)/N)^2 \sum_{j \ne k} \log |\lambda_j - \lambda_k| \to
\int_a^b \int_a^b \log |x - y|\,dy\,dx$. -/
theorem tendsto_coulombLog_offDiag_sum {a b : ℝ} (hab : a < b) :
    Tendsto (fun N : ℕ ↦
      ((b - a) / (N : ℝ)) ^ 2 *
        ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j,
          Real.log |((a + ((j.1 : ℝ) + 1 / 2) * ((b - a) / (N : ℝ))) -
            (a + ((k.1 : ℝ) + 1 / 2) * ((b - a) / (N : ℝ))))|)
      atTop (𝓝 (∫ x in a..b, ∫ y in a..b, Real.log |x - y|)) := by
  have h1 : Tendsto (fun N : ℕ ↦ ((N : ℝ) - 1) / (N : ℝ) * ((b - a) ^ 2 * Real.log (b - a)))
      atTop (𝓝 ((b - a) ^ 2 * Real.log (b - a))) := by
    have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub
      tendsto_one_div_atTop_nhds_zero_nat).mul
        (tendsto_const_nhds (x := (b - a) ^ 2 * Real.log (b - a)))
    rw [sub_zero, one_mul] at hlim
    exact hlim.congr' (eventually_ge_atTop 1 |>.mono fun N hN ↦ by
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hN0])
  have htot := h1.add ((tendsto_const_nhds (x := -2 * (b - a) ^ 2)).mul
    tendsto_antitone_coulombWeight_sum)
  rw [show (b - a) ^ 2 * Real.log (b - a) + (-2 * (b - a) ^ 2) * (3 / 4) =
      ∫ x in a..b, ∫ y in a..b, Real.log |x - y| by rw [coulombLog_doubleIntegral hab]; ring]
    at htot
  refine htot.congr' (eventually_ge_atTop 1 |>.mono fun N hN ↦ ?_); dsimp only
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hterm (j k : Fin N) (hk : k ∈ Finset.univ.erase j) :
      Real.log |((a + ((j.1 : ℝ) + 1 / 2) * ((b - a) / N)) -
        (a + ((k.1 : ℝ) + 1 / 2) * ((b - a) / N)))| =
        Real.log (b - a) + Real.log ((Int.natAbs ((j.1 : ℤ) - (k.1 : ℤ)) : ℝ) / N) := by
    have hne : j.1 ≠ k.1 := Fin.val_ne_of_ne (Finset.mem_erase.mp hk).1.symm
    have hd_pos : (0 : ℝ) < (Int.natAbs ((j.1 : ℤ) - (k.1 : ℤ)) : ℝ) :=
      Nat.cast_pos.mpr (Int.natAbs_pos.mpr (by omega))
    have hnat : |(j.1 : ℝ) - (k.1 : ℝ)| = (Int.natAbs ((j.1 : ℤ) - (k.1 : ℤ)) : ℝ) := by
      rw [show (j.1 : ℝ) - (k.1 : ℝ) = (((j.1 : ℤ) - (k.1 : ℤ) : ℤ) : ℝ) by push_cast; rfl,
        ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [show (a + ((j.1 : ℝ) + 1 / 2) * ((b - a) / N)) -
        (a + ((k.1 : ℝ) + 1 / 2) * ((b - a) / N)) = ((j.1 : ℝ) - k.1) * ((b - a) / N) by ring,
      abs_mul, abs_of_pos (div_pos hba_pos hN_pos), hnat,
      show (Int.natAbs ((j.1 : ℤ) - (k.1 : ℤ)) : ℝ) * ((b - a) / N) =
        (b - a) * ((Int.natAbs ((j.1 : ℤ) - (k.1 : ℤ)) : ℝ) / N) by ring,
      Real.log_mul hba_pos.ne' (div_pos hd_pos hN_pos).ne']
  rw [Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k hk ↦ hterm j k hk]
  simp_rw [Finset.sum_add_distrib]
  rw [show (∑ j : Fin N, ∑ _k ∈ Finset.univ.erase j, Real.log (b - a)) =
      (N : ℝ) * ((N : ℝ) - 1) * Real.log (b - a) by
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_one]; ring,
    sum_offDiag_natAbs N (fun d ↦ Real.log ((d : ℝ) / N)), mul_add]
  congr 1; · field_simp [hN_pos.ne']
  · rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Finset.mem_Ico] at hd; rw [Nat.cast_sub hd.2.le]; field_simp [hN_pos.ne']

private lemma midpointGrid_injective {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N) :
    Function.Injective (fun j : Fin N ↦ a + ((j.1 : ℝ) + 1 / 2) * ((b - a) / (N : ℝ))) := by
  intro j k hjk; dsimp only at hjk
  have hne : (b - a) / (N : ℝ) ≠ 0 := (div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)).ne'
  exact Fin.ext (Nat.cast_inj (R := ℝ).mp
    (add_right_cancel (mul_right_cancel₀ hne (add_left_cancel hjk))))

/-- Scaled logarithmic product convergence (`main.tex:447`, fn.):
$((b - a)/N)^2 \log \prod_{j > k} (\lambda_j - \lambda_k)^2 \to
\int_a^b \int_a^b \log |x - y|\,dy\,dx$. -/
theorem tendsto_log_prod_sub_sq_scaled {a b : ℝ} (hab : a < b) :
    Tendsto (fun N : ℕ ↦
      ((b - a) / (N : ℝ)) ^ 2 *
        Real.log (∏ j : Fin N, ∏ k ∈ Finset.Iio j,
          ((a + ((j.1 : ℝ) + 1 / 2) * ((b - a) / (N : ℝ))) -
            (a + ((k.1 : ℝ) + 1 / 2) * ((b - a) / (N : ℝ)))) ^ 2))
      atTop (𝓝 (∫ x in a..b, ∫ y in a..b, Real.log |x - y|)) := by
  refine (tendsto_coulombLog_offDiag_sum hab).congr'
    (eventually_ge_atTop 1 |>.mono fun N hN ↦ ?_)
  dsimp only; rw [prod_sub_sq_eq_exp_sum_log_abs (midpointGrid_injective hab hN), Real.log_exp]

/-- Exponential continuum limit of the scaled Vandermonde product (`main.tex:447`, fn.):
$\left(\prod_{j > k} (\lambda_j - \lambda_k)^2\right)^{((b - a)/N)^2} \to
\exp\!\left(\int_a^b \int_a^b \log |x - y|\,dy\,dx\right)$. -/
theorem tendsto_prod_sub_sq_scaled_eq_exp_coulombLog {a b : ℝ} (hab : a < b) :
    Tendsto (fun N : ℕ ↦
      (∏ j : Fin N, ∏ k ∈ Finset.Iio j,
        ((a + ((j.1 : ℝ) + 1 / 2) * ((b - a) / (N : ℝ))) -
          (a + ((k.1 : ℝ) + 1 / 2) * ((b - a) / (N : ℝ)))) ^ 2) ^
        (((b - a) / (N : ℝ)) ^ 2))
      atTop (𝓝 (Real.exp (∫ x in a..b, ∫ y in a..b, Real.log |x - y|))) := by
  refine (Real.continuous_exp.continuousAt.tendsto.comp
    (tendsto_log_prod_sub_sq_scaled hab)).congr' (eventually_ge_atTop 1 |>.mono fun N hN ↦ ?_)
  have hP_pos : 0 < ∏ j : Fin N, ∏ k ∈ Finset.Iio j,
      ((a + ((j.1 : ℝ) + 1 / 2) * ((b - a) / (N : ℝ))) -
        (a + ((k.1 : ℝ) + 1 / 2) * ((b - a) / (N : ℝ)))) ^ 2 :=
    Finset.prod_pos fun j _ ↦ Finset.prod_pos fun k hk ↦ sq_pos_of_ne_zero (sub_ne_zero.mpr
      ((midpointGrid_injective hab hN).ne (Finset.mem_Iio.mp hk).ne'))
  dsimp only [Function.comp_apply]; rw [Real.rpow_def_of_pos hP_pos, mul_comm]

end Papers.arxiv_2410_20929

end
