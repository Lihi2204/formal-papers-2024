module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Sefidgaran, Abdellatif Zaidi, Piotr
   Krasnowski, "Minimal Communication-Cost Statistical Learning", arXiv:2406.08193 (v1),
   https://arxiv.org/abs/2406.08193v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Papers.arxiv_2406_08193.Setup
public import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Importance-Sampling Concentration, MRC Distortion, and Theorem 1 Part i

This module formalizes Section III (Theorem 1 Part i), Section V Part i (Proof of Theorem 1,
lines 232–293), and Appendix A (Proof of Claim (11), lines 369–412) of `arXiv:2406.08193v1`:

* **Quantization kernel and importance weights**: real-valued Radon–Nikodym density
  `rnDensity` ($\rho_w(\hat{w}) = \frac{\mathrm{d}P_{\hat{W}|W=w}}{\mathrm{d}Q}(\hat{w})$),
  pointwise KL divergence `pointwiseKL` ($L_w = D_{\mathrm{KL}}(P_{\hat{W}|W=w} \| Q)$), codebook
  scale `orcCodebookScale` ($N_w = e^{L_w + t}$), truncation threshold `orcCutoff`
  ($a = e^{L_w + t/2}$), error parameter `orcErrorParam` ($b_w$), and first/second quantization
  distortion moments `quantizationMeanDist` ($\mathfrak{I}(w)$) and `quantizationRMS`
  ($\sigma_{0,w}$).
* **Minimal Random Coding (MRC) expectation**: importance-weighted empirical expectations
  `empiricalWeightMean`, `empiricalWeightedDist`, `mrcExpectation`, and `mrcExpectedDist`.
* **Appendix A Claim (11) & Theorem 1 Part i**: $L^1$ concentration bounds
  `claim_empiricalWeightMean_l1_bound` and `claim_empiricalWeightedDist_l1_bound` via truncation at
  $a = e^{L_w + t/2}$, Chatterjee–Diaconis ratio bounds, high-probability distortion bound
  `prob_mrcExpectedDist_le`, repaired Theorem 1 Part i empirical risk guarantee
  `thm1_part_i_empiricalRisk` (and `thm1_part_i_empiricalRisk_of_meanDist_eq_zero`), and the
  counterexample `errata_thm1_part_i_counterexample` to the unshifted formula when
  $\mathfrak{I}(w) > 0$.

## Main declarations

* `Papers.arxiv_2406_08193.rnDensity`
* `Papers.arxiv_2406_08193.pointwiseKL`
* `Papers.arxiv_2406_08193.orcCodebookScale`
* `Papers.arxiv_2406_08193.orcCutoff`
* `Papers.arxiv_2406_08193.orcErrorParam`
* `Papers.arxiv_2406_08193.quantizationMeanDist`
* `Papers.arxiv_2406_08193.quantizationRMS`
* `Papers.arxiv_2406_08193.mrcExpectation`
* `Papers.arxiv_2406_08193.mrcExpectedDist`
* `Papers.arxiv_2406_08193.claim_empiricalWeightMean_l1_bound`
* `Papers.arxiv_2406_08193.claim_empiricalWeightedDist_l1_bound`
* `Papers.arxiv_2406_08193.prob_mrcExpectedDist_le`
* `Papers.arxiv_2406_08193.thm1_part_i_empiricalRisk`
* `Papers.arxiv_2406_08193.thm1_part_i_empiricalRisk_of_meanDist_eq_zero`
* `Papers.arxiv_2406_08193.errata_thm1_part_i_counterexample`

## Source correspondence

* `main.tex`, Section III Theorem 1 Part i (lines 129–137, Eq. (5)),
  Section V Part i (lines 232–293, Eqs. (9)–(17)), and
  Appendix A (lines 369–412).

## Formalization notes

* Equation (16) (`main.tex`, line 286) states the Chatterjee–Diaconis deviation bound for
  $|\mathbb{E}_K[\|w - \tilde{W}_{\mathbf{U}}[K]\|] - \mathfrak{I}(w)|$ as an upper bound on
  $\mathbb{E}_K[\|w - \tilde{W}_{\mathbf{U}}[K]\|]$, omitting $+\mathfrak{I}(w)$ (and $+\mathfrak{L}
  \mathfrak{I}(W)$ in Eq. (5), where $-\mathfrak{L}\mathbb{E}_K[\Delta_{\mathbf{U}}(W,K)]$ also sits
  outside the $1 - \sqrt{b_W}$ denominator per line 250). Formalized with both the repaired bound
  `thm1_part_i_empiricalRisk`, the $\mathfrak{I}(w) = 0$ specialization, and the counterexample
  `errata_thm1_part_i_counterexample`; see `Papers/arxiv_2406_08193/README.md`.
-/
public section
noncomputable section
namespace Papers.arxiv_2406_08193
open MeasureTheory ProbabilityTheory Real Set InformationTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory Papers.arxiv_2406_08193
/-! ### 1. Quantization Kernel, Radon-Nikodym Density, KL Divergence, and Distortion Quantities -/
section QuantizationQuantities
variable {W : Type*} [MeasurableSpace W]
/-- Real-valued Radon-Nikodym density $\rho_w(\hat{w})$ (`main.tex`, Eq. (9), line 234). -/
def rnDensity (P : Kernel W W) (Q : Measure W) (w x : W) : ℝ := ((P w).rnDeriv Q x).toReal
/-- Definitional unfolding of `rnDensity`. -/
theorem rnDensity_def (P : Kernel W W) (Q : Measure W) (w x : W) :
    rnDensity P Q w x = ((P w).rnDeriv Q x).toReal := by rfl
/-- The Radon-Nikodym density $\rho_w(\hat{w})$ is nonnegative everywhere. -/
theorem rnDensity_nonneg (P : Kernel W W) (Q : Measure W) (w x : W) : 0 ≤ rnDensity P Q w x :=
  ENNReal.toReal_nonneg
/-- For fixed $w$, the Radon-Nikodym density $\hat{w} \mapsto \rho_w(\hat{w})$ is measurable. -/
@[fun_prop] theorem measurable_rnDensity (P : Kernel W W) (Q : Measure W) (w : W) :
    Measurable (rnDensity P Q w) := (Measure.measurable_rnDeriv (P w) Q).ennreal_toReal
/-- Radon-Nikodym integrability change-of-measure equivalence under $P_{\hat{W}|W=w} \ll Q$. -/
theorem integrable_mul_rnDensity_iff (P : Kernel W W) (Q : Measure W) (w : W) [SigmaFinite (P w)]
    [SigmaFinite Q] (hac : P w ≪ Q) {g : W → ℝ} : Integrable (fun x ↦ g x * rnDensity P Q w x) Q ↔
    Integrable g (P w) := by
  simpa only [rnDensity, mul_comm (g _)] using MeasureTheory.integrable_toReal_rnDeriv_mul_iff
    (μ := P w) (ν := Q) hac (f := g)
/-- Radon-Nikodym integral identity under $P_{\hat{W}|W=w} \ll Q$. -/
theorem integral_mul_rnDensity (P : Kernel W W) (Q : Measure W) (w : W) [SigmaFinite (P w)]
    [SigmaFinite Q] (hac : P w ≪ Q) (g : W → ℝ) : ∫ x, g x * rnDensity P Q w x ∂Q = ∫ x, g x ∂(P w)
    := by
  simpa only [rnDensity, mul_comm (g _)] using MeasureTheory.integral_toReal_rnDeriv_mul (μ := P w)
    (ν := Q) hac (f := g)
/-- For a probability measure $P_{\hat{W}|W} w \ll Q$, $\int \rho_w\,\mathrm{d}Q = 1$. -/
theorem integral_rnDensity (P : Kernel W W) (Q : Measure W) (w : W) [IsProbabilityMeasure (P w)]
    [SigmaFinite Q] (hac : P w ≪ Q) : ∫ x, rnDensity P Q w x ∂Q = 1 := by
  simpa using integral_mul_rnDensity P Q w hac (fun _ ↦ (1 : ℝ))
/-- Pointwise KL divergence $L_w \coloneqq D_{KL}(P_{\hat{W}|W=w} \| Q)$ (`main.tex`, line 238). -/
def pointwiseKL (P : Kernel W W) (Q : Measure W) (w : W) : ℝ := (klDiv (P w) Q).toReal
/-- Definitional unfolding of `pointwiseKL`. -/
theorem pointwiseKL_def (P : Kernel W W) (Q : Measure W) (w : W) :
    pointwiseKL P Q w = (klDiv (P w) Q).toReal := by rfl
/-- The pointwise KL divergence $L_w$ is nonnegative. -/
theorem pointwiseKL_nonneg (P : Kernel W W) (Q : Measure W) (w : W) : 0 ≤ pointwiseKL P Q w :=
  ENNReal.toReal_nonneg
/-- ORC codebook scale $N_w \coloneqq e^{L_w + t}$ (`main.tex`, Section V, line 238). -/
def orcCodebookScale (P : Kernel W W) (Q : Measure W) (t : ℝ) (w : W) : ℝ :=
  Real.exp (pointwiseKL P Q w + t)
/-- Definitional unfolding of `orcCodebookScale`. -/
theorem orcCodebookScale_def (P : Kernel W W) (Q : Measure W) (t : ℝ) (w : W) :
    orcCodebookScale P Q t w = Real.exp (pointwiseKL P Q w + t) := by rfl
/-- The ORC codebook scale $N_w$ is strictly positive. -/
theorem orcCodebookScale_pos (P : Kernel W W) (Q : Measure W) (t : ℝ) (w : W) :
    0 < orcCodebookScale P Q t w := Real.exp_pos _
/-- Truncation threshold $a \coloneqq e^{L_w + t / 2}$ (`main.tex`, Appendix A, line 372). -/
def orcCutoff (P : Kernel W W) (Q : Measure W) (t : ℝ) (w : W) : ℝ :=
  Real.exp (pointwiseKL P Q w + t / 2)
/-- Definitional unfolding of `orcCutoff`. -/
theorem orcCutoff_def (P : Kernel W W) (Q : Measure W) (t : ℝ) (w : W) :
    orcCutoff P Q t w = Real.exp (pointwiseKL P Q w + t / 2) := by rfl
/-- The truncation threshold $a = e^{L_w + t/2}$ is strictly positive. -/
theorem orcCutoff_pos (P : Kernel W W) (Q : Measure W) (t : ℝ) (w : W) : 0 < orcCutoff P Q t w :=
  Real.exp_pos _
/-- When $e^{L_w + t} \le N$, $a / N = e^{L_w + t/2} / N \le e^{-t/2}$. -/
theorem orcCutoff_div_le_exp_neg {N : ℕ} (P : Kernel W W) (Q : Measure W) (t : ℝ) (w : W) (hN :
    orcCodebookScale P Q t w ≤ (N : ℝ)) : orcCutoff P Q t w / (N : ℝ) ≤ Real.exp (-t / 2) :=
  (div_le_div_of_nonneg_left (orcCutoff_pos P Q t w).le (orcCodebookScale_pos P Q t w)
    hN).trans_eq (by rw [orcCutoff, orcCodebookScale, ← Real.exp_sub]; congr 1; ring)
/-- When $e^{L_w + t} \le N$, $\sqrt{a / N} \le e^{-t / 4}$. -/
theorem sqrt_orcCutoff_div_le_exp_neg {N : ℕ} (P : Kernel W W) (Q : Measure W) (t : ℝ) (w : W) (hN
    : orcCodebookScale P Q t w ≤ (N : ℝ)) : Real.sqrt (orcCutoff P Q t w / (N : ℝ)) ≤ Real.exp (-t
    / 4) := (Real.sqrt_le_sqrt (orcCutoff_div_le_exp_neg P Q t w hN)).trans_eq (by
    rw [show Real.exp (-t / 2) = Real.exp (-t / 4) ^ 2 by rw [sq, ← Real.exp_add]; congr 1; ring,
      Real.sqrt_sq (Real.exp_pos _).le])
/-- ORC concentration error parameter $b_w$ (`main.tex`, Theorem 1, line 135). -/
def orcErrorParam (P : Kernel W W) (Q : Measure W) (t : ℝ) (w : W) : ℝ := Real.exp (-t / 4) + 2 *
    Real.sqrt ((P w).real {x | pointwiseKL P Q w + t / 2 < Real.log (rnDensity P Q w x)})
/-- Definitional unfolding of `orcErrorParam`. -/
theorem orcErrorParam_def (P : Kernel W W) (Q : Measure W) (t : ℝ) (w : W) :
    orcErrorParam P Q t w = Real.exp (-t / 4) + 2 *
      Real.sqrt ((P w).real {x | pointwiseKL P Q w + t / 2 < Real.log (rnDensity P Q w x)}) := by
  rfl
/-- The error parameter $b_w$ is strictly positive. -/
theorem orcErrorParam_pos (P : Kernel W W) (Q : Measure W) (t : ℝ) (w : W) :
    0 < orcErrorParam P Q t w := by rw [orcErrorParam]; positivity
/-- For $t \ge 0$, $\{L_w + t/2 < \log \rho_w(\hat{w})\} = \{a < \rho_w(\hat{w})\}$. -/
theorem setOf_lt_log_rnDensity_eq_setOf_orcCutoff_lt (P : Kernel W W) (Q : Measure W) {t : ℝ} (ht :
    0 ≤ t) (w : W) : {x | pointwiseKL P Q w + t / 2 < Real.log (rnDensity P Q w x)} = {x |
    orcCutoff P Q t w < rnDensity P Q w x} := by
  ext x; simp only [mem_ofPred_eq, orcCutoff]; have hL : 0 ≤ pointwiseKL P Q w + t / 2 :=
    add_nonneg (pointwiseKL_nonneg P Q w) (by positivity)
  rcases eq_or_lt_of_le (rnDensity_nonneg P Q w x) with h0 | hpos
  · rw [← h0, Real.log_zero]; exact ⟨fun h ↦ (not_lt_of_ge hL h).elim,
      fun h ↦ (not_lt_of_ge (Real.exp_pos _).le h).elim⟩
  · exact Real.lt_log_iff_exp_lt hpos
/-- Reformulation of `orcErrorParam` in terms of `orcCutoff` when $t \ge 0$. -/
theorem orcErrorParam_eq_of_nonneg (P : Kernel W W) (Q : Measure W) {t : ℝ} (ht : 0 ≤ t) (w : W) :
    orcErrorParam P Q t w = Real.exp (-t / 4) + 2 * Real.sqrt ((P w).real {x | orcCutoff P Q t w <
    rnDensity P Q w x}) := by
  rw [orcErrorParam, setOf_lt_log_rnDensity_eq_setOf_orcCutoff_lt P Q ht w]
/-- Empirical average importance weight $\bar{\rho}_N(c, w)$ (`main.tex`, line 274). -/
def empiricalWeightMean {N : ℕ} (P : Kernel W W) (Q : Measure W) (w : W) (c : Fin N → W) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, rnDensity P Q w (c i)
/-- Definitional unfolding of `empiricalWeightMean`. -/
theorem empiricalWeightMean_def {N : ℕ} (P : Kernel W W) (Q : Measure W) (w : W) (c : Fin N → W) :
    empiricalWeightMean P Q w c = (N : ℝ)⁻¹ * ∑ i : Fin N, rnDensity P Q w (c i) := by rfl
/-- The empirical average importance weight $\bar{\rho}_N(c, w)$ is nonnegative. -/
theorem empiricalWeightMean_nonneg {N : ℕ} (P : Kernel W W) (Q : Measure W) (w : W) (c : Fin N → W)
    : 0 ≤ empiricalWeightMean P Q w c := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun i _ ↦ rnDensity_nonneg P Q w (c i))
variable [NormedAddCommGroup W]
/-- Expected quantization distortion $\mathfrak{I}(w)$ (`main.tex`, Section V, line 256). -/
def quantizationMeanDist (P : Kernel W W) (w : W) : ℝ := ∫ x, ‖w - x‖ ∂(P w)
/-- Definitional unfolding of `quantizationMeanDist`. -/
theorem quantizationMeanDist_def (P : Kernel W W) (w : W) :
    quantizationMeanDist P w = ∫ x, ‖w - x‖ ∂(P w) := by rfl
/-- The expected quantization distortion $\mathfrak{I}(w)$ is nonnegative. -/
theorem quantizationMeanDist_nonneg (P : Kernel W W) (w : W) : 0 ≤ quantizationMeanDist P w :=
  integral_nonneg fun _ ↦ norm_nonneg _
/-- RMS quantization distortion $\sigma_{0,w}$ (`main.tex`, Section V, line 268). -/
def quantizationRMS (P : Kernel W W) (w : W) : ℝ := Real.sqrt (∫ x, ‖w - x‖ ^ 2 ∂(P w))
/-- Definitional unfolding of `quantizationRMS`. -/
theorem quantizationRMS_def (P : Kernel W W) (w : W) :
    quantizationRMS P w = Real.sqrt (∫ x, ‖w - x‖ ^ 2 ∂(P w)) := by rfl
/-- The RMS quantization distortion $\sigma_{0,w}$ is nonnegative. -/
theorem quantizationRMS_nonneg (P : Kernel W W) (w : W) : 0 ≤ quantizationRMS P w :=
  Real.sqrt_nonneg _
/-- The square of $\sigma_{0,w}$ equals $\int \|w - \hat{w}\|^2\,\mathrm{d}(P_{\hat{W}|W} w)$. -/
theorem sq_quantizationRMS (P : Kernel W W) (w : W) : quantizationRMS P w ^ 2 = ∫ x, ‖w - x‖ ^ 2
    ∂(P w) := Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
/-- By Cauchy-Schwarz, $\mathfrak{I}(w) \le \sigma_{0,w}$. -/
theorem quantizationMeanDist_le_quantizationRMS (P : Kernel W W) (w : W) [IsProbabilityMeasure (P
    w)] (h2 : MemLp (fun x ↦ ‖w - x‖) 2 (P w)) : quantizationMeanDist P w ≤ quantizationRMS P w :=
    by
  rw [quantizationMeanDist, quantizationRMS]; have hcs :=
    TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq h2 (memLp_const (1 : ℝ) (μ := P w))
  simp only [mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul] at hcs
  rw [← Real.sqrt_sq (integral_nonneg fun _ ↦ norm_nonneg _)]; exact Real.sqrt_le_sqrt hcs
/-- Empirical importance-weighted distortion $\mathfrak{I}_N(\mathbf{U}, w)$ (`main.tex`). -/
def empiricalWeightedDist {N : ℕ} (P : Kernel W W) (Q : Measure W) (w : W) (c : Fin N → W) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, ‖w - c i‖ * rnDensity P Q w (c i)
/-- Definitional unfolding of `empiricalWeightedDist`. -/
theorem empiricalWeightedDist_def {N : ℕ} (P : Kernel W W) (Q : Measure W) (w : W)
    (c : Fin N → W) :
    empiricalWeightedDist P Q w c =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ‖w - c i‖ * rnDensity P Q w (c i) := by rfl
/-- The empirical importance-weighted distortion $\mathfrak{I}_N(c, w)$ is nonnegative. -/
theorem empiricalWeightedDist_nonneg {N : ℕ} (P : Kernel W W) (Q : Measure W) (w : W) (c : Fin N →
    W) : 0 ≤ empiricalWeightedDist P Q w c := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (rnDensity_nonneg P Q w (c i)))
end QuantizationQuantities
/-! ### 2. Minimal Random Coding (MRC) Conditional Expectation -/
section MRCExpectation
variable {Z W : Type*} [MeasurableSpace W]
/-- MRC conditional expectation operator $\mathbb{E}_K[f(K)]$ (`main.tex`, Section V, line 254). -/
def mrcExpectation {N : ℕ} (P : Kernel W W) (Q : Measure W) (w : W) (c : Fin N → W) (f : Fin N → ℝ)
    : ℝ := (∑ i : Fin N, f i * rnDensity P Q w (c i)) / ∑ i : Fin N, rnDensity P Q w (c i)
/-- Definitional unfolding of `mrcExpectation`. -/
theorem mrcExpectation_def {N : ℕ} (P : Kernel W W) (Q : Measure W) (w : W) (c : Fin N → W)
    (f : Fin N → ℝ) :
    mrcExpectation P Q w c f =
      (∑ i : Fin N, f i * rnDensity P Q w (c i)) / ∑ i : Fin N, rnDensity P Q w (c i) := by rfl
/-- Permutation invariance of `empiricalWeightMean` (`main.tex`, line 254). -/
theorem empiricalWeightMean_comp_perm {N : ℕ} (P : Kernel W W) (Q : Measure W) (w : W) (c : Fin N →
    W) (σ : Equiv.Perm (Fin N)) : empiricalWeightMean P Q w (c ∘ σ) = empiricalWeightMean P Q w c :=
  congrArg ((N : ℝ)⁻¹ * ·) (Equiv.sum_comp σ fun i ↦ rnDensity P Q w (c i))
/-- Permutation invariance of `mrcExpectation` (`main.tex`, line 254). -/
theorem mrcExpectation_comp_perm {N : ℕ} (P : Kernel W W) (Q : Measure W) (w : W) (c : Fin N → W)
    (f : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) : mrcExpectation P Q w (c ∘ σ) (f ∘ σ) =
    mrcExpectation P Q w c f := by
  simp only [mrcExpectation, Function.comp_apply]; rw [Equiv.sum_comp σ (fun i ↦ f i * rnDensity P
    Q w (c i)), Equiv.sum_comp σ (fun i ↦ rnDensity P Q w (c i))]
/-- `mrcExpectation` preserves constants whenever the total importance weight is nonzero. -/
theorem mrcExpectation_const {N : ℕ} (P : Kernel W W) (Q : Measure W) (w : W) (c : Fin N → W) (a :
    ℝ) (hsum : ∑ i : Fin N, rnDensity P Q w (c i) ≠ 0) : mrcExpectation P Q w c (fun _ ↦ a) = a :=
  by rw [mrcExpectation, ← Finset.mul_sum, mul_div_cancel_right₀ a hsum]
/-- `mrcExpectation` is additive in the observable $f$. -/
theorem mrcExpectation_add {N : ℕ} (P : Kernel W W) (Q : Measure W) (w : W) (c : Fin N → W) (f g :
    Fin N → ℝ) : mrcExpectation P Q w c (fun i ↦ f i + g i) = mrcExpectation P Q w c f +
    mrcExpectation P Q w c g := by simp [mrcExpectation, add_mul, Finset.sum_add_distrib, add_div]
/-- `mrcExpectation` is subtractive in the observable $f$. -/
theorem mrcExpectation_sub {N : ℕ} (P : Kernel W W) (Q : Measure W) (w : W) (c : Fin N → W) (f g :
    Fin N → ℝ) : mrcExpectation P Q w c (fun i ↦ f i - g i) = mrcExpectation P Q w c f -
    mrcExpectation P Q w c g := by simp [mrcExpectation, sub_mul, Finset.sum_sub_distrib, sub_div]
/-- `mrcExpectation` is homogeneous with respect to scalar multiplication. -/
theorem mrcExpectation_const_mul {N : ℕ} (P : Kernel W W) (Q : Measure W) (w : W) (c : Fin N → W)
    (a : ℝ) (f : Fin N → ℝ) : mrcExpectation P Q w c (fun i ↦ a * f i) = a * mrcExpectation P Q w c
    f := by simp only [mrcExpectation, mul_assoc, ← Finset.mul_sum, mul_div_assoc]
/-- `mrcExpectation` is monotone with respect to pointwise inequality of observables. -/
theorem mrcExpectation_mono {N : ℕ} (P : Kernel W W) (Q : Measure W) (w : W) (c : Fin N → W) {f g :
    Fin N → ℝ} (hfg : ∀ i, f i ≤ g i) : mrcExpectation P Q w c f ≤ mrcExpectation P Q w c g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hfg i)
    (rnDensity_nonneg P Q w (c i))) (Finset.sum_nonneg fun i _ ↦ rnDensity_nonneg P Q w (c i))
variable [NormedAddCommGroup W]
/-- MRC expected codeword distortion $\mathbb{E}_K[\|w - \tilde{W}_{\mathbf{U}}[K]\|]$ (Eq. 12). -/
def mrcExpectedDist {N : ℕ} (P : Kernel W W) (Q : Measure W) (w : W) (c : Fin N → W) : ℝ :=
  mrcExpectation P Q w c (fun i ↦ ‖w - c i‖)
/-- Definitional unfolding of `mrcExpectedDist`. -/
theorem mrcExpectedDist_def {N : ℕ} (P : Kernel W W) (Q : Measure W) (w : W) (c : Fin N → W) :
    mrcExpectedDist P Q w c = mrcExpectation P Q w c (fun i ↦ ‖w - c i‖) := by rfl
/-- The MRC expected codeword distortion is nonnegative. -/
theorem mrcExpectedDist_nonneg {N : ℕ} (P : Kernel W W) (Q : Measure W) (w : W) (c : Fin N → W) : 0
    ≤ mrcExpectedDist P Q w c := div_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _)
    (rnDensity_nonneg P Q w (c i))) (Finset.sum_nonneg fun i _ ↦ rnDensity_nonneg P Q w (c i))
/-- Permutation invariance of `empiricalWeightedDist`. -/
theorem empiricalWeightedDist_comp_perm {N : ℕ} (P : Kernel W W) (Q : Measure W) (w : W) (c : Fin N
    → W) (σ : Equiv.Perm (Fin N)) : empiricalWeightedDist P Q w (c ∘ σ) = empiricalWeightedDist P Q
    w c := congrArg ((N : ℝ)⁻¹ * ·) (Equiv.sum_comp σ fun i ↦ ‖w - c i‖ * rnDensity P Q w (c i))
/-- Permutation invariance of `mrcExpectedDist`. -/
theorem mrcExpectedDist_comp_perm {N : ℕ} (P : Kernel W W) (Q : Measure W) (w : W) (c : Fin N → W)
    (σ : Equiv.Perm (Fin N)) : mrcExpectedDist P Q w (c ∘ σ) = mrcExpectedDist P Q w c :=
  mrcExpectation_comp_perm P Q w c (fun i ↦ ‖w - c i‖) σ
/-- For $N \ge 1$, `mrcExpectedDist = empiricalWeightedDist / empiricalWeightMean` (Eq. (13)). -/
theorem mrcExpectedDist_eq_div {N : ℕ} (hN : 1 ≤ N) (P : Kernel W W) (Q : Measure W) (w : W) (c :
    Fin N → W) : mrcExpectedDist P Q w c = empiricalWeightedDist P Q w c / empiricalWeightMean P Q
    w c := by
  rw [mrcExpectedDist, mrcExpectation, empiricalWeightedDist, empiricalWeightMean]
  exact (mul_div_mul_left _ _
    (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hN)))).symm
/-- Pointwise-to-MRC empirical risk bridge (`main.tex`, Section V, line 250). -/
theorem mrcExpectation_empiricalRisk_decodeModel_le {n N : ℕ} {ℓ : Z → W → ℝ} {L : ℝ} (hL :
    IsHypothesisLipschitzLoss ℓ L) (hL_nn : 0 ≤ L) (P : Kernel W W) (Q : Measure W) (s : Fin n → Z)
    (w : W) (c : Fin N → W) (W_eps : W → (Fin N → W) → Fin N → W) (hsum : ∑ i : Fin N, rnDensity P
    Q w (c i) ≠ 0) : mrcExpectation P Q w c (fun k ↦ empiricalRisk ℓ s (decodeModel c k (W_eps w c
    k))) ≤ empiricalRisk ℓ s w + L * (mrcExpectedDist P Q w c - mrcExpectation P Q w c (fun k ↦
    precisionGain w c k (W_eps w c k))) :=
  (mrcExpectation_mono P Q w c fun k ↦ empiricalRisk_decodeModel_le hL hL_nn s w c k (W_eps w c
    k)).trans_eq (by rw [mrcExpectation_add, mrcExpectation_const P Q w c _ hsum,
    mrcExpectation_const_mul, mrcExpectation_sub, mrcExpectedDist])
end MRCExpectation
/-! ### 3. Appendix A: Importance-Sampling $L^1$ Concentration and Proof of Claim (11) -/
section AppendixA
variable {W : Type*} [MeasurableSpace W]
private def trFun (P : Kernel W W) (Q : Measure W) (a : ℝ) (w : W) (f : W → ℝ) (x : W) : ℝ := if a
    < rnDensity P Q w x then 0 else f x
private theorem trFun_ind (P : Kernel W W) (Q : Measure W) (a : ℝ) (w : W) (f : W → ℝ) : trFun P Q
    a w f = {x | rnDensity P Q w x ≤ a}.indicator f := by
  ext x; simp only [trFun, indicator, mem_ofPred_eq, ← not_lt, ite_not]
private theorem sub_trFun_ind (P : Kernel W W) (Q : Measure W) (a : ℝ) (w : W) (f : W → ℝ) : (fun x
    ↦ f x - trFun P Q a w f x) = {x | a < rnDensity P Q w x}.indicator f := by
  ext x; simp only [trFun, indicator, mem_ofPred_eq]; split_ifs <;> ring
/-- Marginal expectation of a single coordinate under `codebookMeasure Q N`. -/
theorem integral_eval_codebookMeasure {N : ℕ} (Q : Measure W) [IsProbabilityMeasure Q] (i : Fin N)
    {g : W → ℝ} (hg : AEStronglyMeasurable g Q) :
    ∫ c : Fin N → W, g (c i) ∂codebookMeasure Q N = ∫ x, g x ∂Q := by
  rw [codebookMeasure_def]; have hpres := MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ Q) i
  have hmap := integral_map (μ := Measure.pi (fun _ : Fin N ↦ Q)) (φ := Function.eval i)
    (Measurable.aemeasurable (measurable_pi_apply i)) (f := g) (by rw [hpres.map_eq]; exact hg)
  rw [hpres.map_eq] at hmap; exact hmap.symm
private alias int_eval_cb := integral_eval_codebookMeasure
private theorem intble_eval_cb {N : ℕ} (Q : Measure W) [IsProbabilityMeasure Q] (i : Fin N) {g : W
    → ℝ} (hg : Integrable g Q) : Integrable (fun c : Fin N → W ↦ g (c i)) (codebookMeasure Q N) :=
  by rw [codebookMeasure_def]; exact (MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ Q)
    i).integrable_comp_of_integrable hg
private theorem intble_avg_cb {N : ℕ} (Q : Measure W) [IsProbabilityMeasure Q] {g : W → ℝ} (hg :
    Integrable g Q) : Integrable (fun c : Fin N → W ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, g (c i))
    (codebookMeasure Q N) := Integrable.const_mul (integrable_finsetSum Finset.univ fun i _ ↦
    intble_eval_cb Q i hg) _
private theorem int_avg_cb {N : ℕ} (hN : 1 ≤ N) (Q : Measure W) [IsProbabilityMeasure Q] {g : W →
    ℝ} (hg : Integrable g Q) : ∫ c : Fin N → W, ((N : ℝ)⁻¹ * ∑ i : Fin N, g (c i)) ∂codebookMeasure
    Q N = ∫ x, g x ∂Q := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [integral_const_mul, integral_finsetSum Finset.univ (fun i _ ↦ intble_eval_cb Q i hg)]; simp
    only [int_eval_cb Q _ hg.aestronglyMeasurable, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul]
/-- Unbiasedness of `empiricalWeightMean` under `codebookMeasure Q N` ($N \ge 1$). -/
theorem integral_empiricalWeightMean_codebookMeasure {N : ℕ} (hN : 1 ≤ N) (P : Kernel W W) (Q :
    Measure W) (w : W) [IsProbabilityMeasure (P w)] [IsProbabilityMeasure Q] (hac : P w ≪ Q) : ∫ c,
    empiricalWeightMean P Q w c ∂codebookMeasure Q N = 1 := by
  rw [← integral_rnDensity P Q w hac]; exact int_avg_cb hN Q (by
    simpa using (integrable_mul_rnDensity_iff P Q w hac (g := fun _ ↦ (1 : ℝ))).mpr
      (integrable_const 1))
private theorem int_sub_trFun_le (P : Kernel W W) (Q : Measure W) (a : ℝ) (w : W)
    [IsProbabilityMeasure (P w)] {f : W → ℝ} (hf2 : MemLp f 2 (P w)) : ∫ x, (f x - trFun P Q a w f
    x) ∂(P w) ≤ Real.sqrt (∫ x, f x ^ 2 ∂(P w)) * Real.sqrt ((P w).real {x | a < rnDensity P Q w
    x}) := by
  let S : Set W := {x | a < rnDensity P Q w x}; have hS : MeasurableSet S := measurableSet_lt
    measurable_const (measurable_rnDensity P Q w)
  have hId : ∀ x, f x - trFun P Q a w f x = f x * S.indicator (fun _ ↦ (1 : ℝ)) x := fun x ↦ by
    simp only [trFun, S, indicator, mem_ofPred_eq]; split_ifs <;> ring
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf2 ((memLp_const (1 :
    ℝ)).indicator hS.nullMeasurableSet)
  have hInd_sq : ∀ x, (S.indicator (fun _ ↦ (1 : ℝ)) x) ^ 2 = S.indicator (fun _ ↦ (1 : ℝ)) x :=
    fun x ↦ by by_cases hx : x ∈ S <;> simp [hx]
  simp_rw [← hId, hInd_sq, integral_indicator_const (1 : ℝ) hS, smul_eq_mul, mul_one] at hcs
  by_cases hpos : 0 ≤ ∫ x, (f x - trFun P Q a w f x) ∂(P w)
  · rw [← Real.sqrt_sq hpos, ← Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact Real.sqrt_le_sqrt hcs
  · exact (le_of_not_ge hpos).trans (by positivity)
private theorem trFun_t1 {N : ℕ} (hN : 1 ≤ N) (P : Kernel W W) (Q : Measure W) (a : ℝ) (w : W)
    [IsProbabilityMeasure (P w)] [IsProbabilityMeasure Q] (hac : P w ≪ Q) {f : W → ℝ} (hf_nn : ∀ x,
    0 ≤ f x) (hf2 : MemLp f 2 (P w)) : ∫ c : Fin N → W, |(N : ℝ)⁻¹ * ∑ i : Fin N, f (c i) *
    rnDensity P Q w (c i) - (N : ℝ)⁻¹ * ∑ i : Fin N, trFun P Q a w f (c i) * rnDensity P Q w (c i)|
    ∂codebookMeasure Q N ≤ Real.sqrt (∫ x, f x ^ 2 ∂(P w)) * Real.sqrt ((P w).real {x | a <
    rnDensity P Q w x}) := by
  have hsub_nn : ∀ x, 0 ≤ f x - trFun P Q a w f x := fun x ↦ by
    simp only [trFun]; split_ifs <;> linarith [hf_nn x]
  have hpt : ∀ c : Fin N → W, |(N : ℝ)⁻¹ * ∑ i : Fin N, f (c i) * rnDensity P Q w (c i) - (N : ℝ)⁻¹
    * ∑ i : Fin N, trFun P Q a w f (c i) * rnDensity P Q w (c i)| = (N : ℝ)⁻¹ * ∑ i : Fin N, (f (c
    i) - trFun P Q a w f (c i)) * rnDensity P Q w (c i) := fun c ↦ by
      rw [← mul_sub, ← Finset.sum_sub_distrib]; simp_rw [← sub_mul]; exact abs_of_nonneg
        (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun i _ ↦ mul_nonneg
        (hsub_nn (c i)) (rnDensity_nonneg P Q w (c i))))
  simp_rw [hpt]; have hS : MeasurableSet {x | a < rnDensity P Q w x} := measurableSet_lt
    measurable_const (measurable_rnDensity P Q w)
  have hsub2 : MemLp (fun x ↦ f x - trFun P Q a w f x) 2 (P w) := by
    rw [sub_trFun_ind]; exact hf2.indicator hS.nullMeasurableSet
  have hg_int := (integrable_mul_rnDensity_iff P Q w hac).mpr (memLp_one_iff_integrable.mp
    (hsub2.mono_exponent one_le_two)); rw [int_avg_cb hN Q hg_int, integral_mul_rnDensity P Q w
    hac]; exact int_sub_trFun_le P Q a w hf2
private theorem trFun_t2 (P : Kernel W W) (Q : Measure W) (a : ℝ) (w : W) [IsProbabilityMeasure (P
    w)] {f : W → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf2 : MemLp f 2 (P w)) : |(∫ x, trFun P Q a w f x ∂(P
    w)) - ∫ x, f x ∂(P w)| ≤ Real.sqrt (∫ x, f x ^ 2 ∂(P w)) * Real.sqrt ((P w).real {x | a <
    rnDensity P Q w x}) := by
  have hS : MeasurableSet {x | rnDensity P Q w x ≤ a} := measurableSet_le (measurable_rnDensity P Q
    w) measurable_const; have hf_int : Integrable f (P w) := memLp_one_iff_integrable.mp
    (hf2.mono_exponent one_le_two)
  have htrunc2 : MemLp (trFun P Q a w f) 2 (P w) := by
    rw [trFun_ind]; exact hf2.indicator hS.nullMeasurableSet
  have htrunc_int : Integrable (trFun P Q a w f) (P w) := memLp_one_iff_integrable.mp
    (htrunc2.mono_exponent one_le_two); have hsub_nn : ∀ x, 0 ≤ f x - trFun P Q a w f x := fun x ↦
    by simp only [trFun]; split_ifs <;> linarith [hf_nn x]
  rw [abs_sub_comm, ← integral_sub hf_int htrunc_int, abs_of_nonneg (integral_nonneg hsub_nn)];
    exact int_sub_trFun_le P Q a w hf2
private theorem int_mul_eval_ne {N : ℕ} (Q : Measure W) [IsProbabilityMeasure Q] {Z : W → ℝ}
    (hZ_meas : AEStronglyMeasurable Z Q) (hZ_zero : ∫ x, Z x ∂Q = 0) {i j : Fin N} (hij : j ≠ i) :
    ∫ c : Fin N → W, Z (c i) * Z (c j) ∂codebookMeasure Q N = 0 := by
  rw [codebookMeasure_def]; let idx_i : {k : Fin N // k = i} := ⟨i, rfl⟩; let idx_j : {k : Fin N //
    k ≠ i} := ⟨j, hij⟩; have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin N ↦ Q) (· =
    i)
  refine (hmp.integral_comp' (fun p : ({k : Fin N // k = i} → W) × ({k : Fin N // k ≠ i} → W) ↦ Z
    (p.1 idx_i) * Z (p.2 idx_j))).trans ?_
  rw [integral_prod_mul (fun u : {k : Fin N // k = i} → W ↦ Z (u idx_i)) (fun v : {k : Fin N // k ≠
    i} → W ↦ Z (v idx_j))]; let _ : Fintype {k : Fin N // k = i} := Subtype.fintype (· = i); have
    hpres := MeasureTheory.measurePreserving_eval (fun _ : {k : Fin N // k = i} ↦ Q) idx_i
  have hmap := integral_map (μ := Measure.pi (fun _ : {k : Fin N // k = i} ↦ Q))
    (φ := Function.eval idx_i) (Measurable.aemeasurable (measurable_pi_apply idx_i))
    (f := Z) (by rw [hpres.map_eq]; exact hZ_meas)
  rw [hpres.map_eq] at hmap; exact mul_eq_zero.mpr (Or.inl (hmap.symm.trans hZ_zero))
private theorem trFun_t3_sq {N : ℕ} (hN : 1 ≤ N) (P : Kernel W W) (Q : Measure W) {a : ℝ} (ha : 0 ≤
    a) (w : W) [IsProbabilityMeasure (P w)] [IsProbabilityMeasure Q] (hac : P w ≪ Q) {f : W → ℝ}
    (hf_meas : AEStronglyMeasurable f Q) (hf_nn : ∀ x, 0 ≤ f x) (hf2 : MemLp f 2 (P w)) : MemLp
    (fun c : Fin N → W ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, trFun P Q a w f (c i) * rnDensity P Q w (c i) - ∫
    x, trFun P Q a w f x ∂(P w)) 2 (codebookMeasure Q N) ∧ ∫ c : Fin N → W, ((N : ℝ)⁻¹ * ∑ i : Fin
    N, trFun P Q a w f (c i) * rnDensity P Q w (c i) - ∫ x, trFun P Q a w f x ∂(P w)) ^ 2
    ∂codebookMeasure Q N ≤ (a / (N : ℝ)) * ∫ x, f x ^ 2 ∂(P w) := by
  let Y : W → ℝ := fun x ↦ trFun P Q a w f x * rnDensity P Q w x; let μ_Y : ℝ := ∫ x, trFun P Q a w
    f x ∂(P w); let Z : W → ℝ := fun x ↦ Y x - μ_Y; have hS : MeasurableSet {x | rnDensity P Q w x
    ≤ a} := measurableSet_le (measurable_rnDensity P Q w) measurable_const
  have hY_meas : AEStronglyMeasurable Y Q := (trFun_ind P Q a w f ▸ hf_meas.indicator hS).mul
    (measurable_rnDensity P Q w).aestronglyMeasurable
  have hY_sq_le : ∀ x, Y x ^ 2 ≤ a * (f x ^ 2 * rnDensity P Q w x) := fun x ↦ by
    have hρ : 0 ≤ rnDensity P Q w x := rnDensity_nonneg P Q w x; have hfx : 0 ≤ f x := hf_nn x;
      dsimp only [Y, trFun]; split_ifs with hlt
    · simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
    · rw [show (f x * rnDensity P Q w x) ^ 2 = rnDensity P Q w x * (f x ^ 2 * rnDensity P Q w x) by
        ring]; exact mul_le_mul_of_nonneg_right (le_of_not_gt hlt) (by positivity)
  have hf_sq_Q : Integrable (fun x ↦ f x ^ 2 * rnDensity P Q w x) Q :=
    (integrable_mul_rnDensity_iff P Q w hac).mpr hf2.integrable_sq; have hY_sq_int : Integrable
    (fun x ↦ Y x ^ 2) Q := (hf_sq_Q.const_mul a).mono' (hY_meas.pow 2) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hY_sq_le x)
  have hY2 : MemLp Y 2 Q := (memLp_two_iff_integrable_sq hY_meas).mpr hY_sq_int; have hZ2 : MemLp Z
    2 Q := hY2.sub (memLp_const μ_Y); have hY_int : Integrable Y Q := memLp_one_iff_integrable.mp
    (hY2.mono_exponent one_le_two); have hY_mean : ∫ x, Y x ∂Q = μ_Y := integral_mul_rnDensity P Q
    w hac (trFun P Q a w f)
  have hZ_zero : ∫ x, Z x ∂Q = 0 := by dsimp only [Z]; rw [integral_sub hY_int
    (integrable_const μ_Y), hY_mean, integral_const, probReal_univ, one_smul, sub_self]
  have hZ_sq_le : ∫ x, Z x ^ 2 ∂Q ≤ a * ∫ x, f x ^ 2 ∂(P w) := by
    have hsub1 : ∫ x, Z x ^ 2 ∂Q = ∫ x, Y x ^ 2 ∂Q - ∫ x, (2 * μ_Y * Y x - μ_Y ^ 2) ∂Q := by
      simp_rw [show ∀ x, Z x ^ 2 = Y x ^ 2 - (2 * μ_Y * Y x - μ_Y ^ 2) by intro x; dsimp [Z]; ring]
      exact integral_sub hY_sq_int ((hY_int.const_mul (2 * μ_Y)).sub (integrable_const (μ_Y ^ 2)))
    rw [integral_sub (hY_int.const_mul (2 * μ_Y)) (integrable_const (μ_Y ^ 2)), integral_const_mul,
      hY_mean, integral_const, probReal_univ, one_smul] at hsub1
    have hmono := (integral_mono hY_sq_int (hf_sq_Q.const_mul a) hY_sq_le).trans_eq (by
      rw [integral_const_mul, integral_mul_rnDensity P Q w hac])
    linarith [sq_nonneg μ_Y]
  have hZi2 : ∀ i : Fin N, MemLp (fun c : Fin N → W ↦ Z (c i)) 2 (codebookMeasure Q N) :=
    fun i ↦ by
      rw [codebookMeasure_def]
      exact hZ2.comp_measurePreserving (MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ Q) i)
  have hprod_int : ∀ i j : Fin N, Integrable (fun c : Fin N → W ↦ Z (c i) * Z (c j))
    (codebookMeasure Q N) := fun i j ↦ by
    refine ((hZi2 i).integrable_sq.fun_add (hZi2 j).integrable_sq).mono' (((hZi2
      i).aestronglyMeasurable).mul ((hZi2 j).aestronglyMeasurable)) (ae_of_all _ fun c ↦ ?_); simp
      only [Real.norm_eq_abs, abs_mul]; nlinarith [sq_nonneg (|Z (c i)| - |Z (c j)|), sq_abs (Z (c
      i)), sq_abs (Z (c j))]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); have hB_eq : ∀ c : Fin N → W, (N :
    ℝ)⁻¹ * ∑ i : Fin N, Y (c i) - μ_Y = (N : ℝ)⁻¹ * ∑ i : Fin N, Z (c i) := fun c ↦ by simp only
    [Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_sub, ← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul]
  have hexpand : ∀ c : Fin N → W, ((N : ℝ)⁻¹ * ∑ i : Fin N, Y (c i) - μ_Y) ^ 2 = ((N : ℝ)⁻¹) ^ 2 *
    ∑ i : Fin N, ∑ j : Fin N, Z (c i) * Z (c j) := fun c ↦ by
    rw [hB_eq c, mul_pow, sq (∑ i : Fin N, Z (c i)), Finset.sum_mul]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  have hB_meas : AEStronglyMeasurable (fun c : Fin N → W ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, Y (c i) - μ_Y)
    (codebookMeasure Q N) := by simp_rw [hB_eq]; exact (Finset.aestronglyMeasurable_fun_sum
    Finset.univ fun i _ ↦ (hZi2 i).aestronglyMeasurable).const_mul _
  have hB2 : MemLp (fun c : Fin N → W ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, Y (c i) - μ_Y) 2 (codebookMeasure
    Q N) := by rw [memLp_two_iff_integrable_sq hB_meas]; simp_rw [hexpand]; exact
    Integrable.const_mul (integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum
    Finset.univ fun j _ ↦ hprod_int i j) _
  refine ⟨hB2, ?_⟩; simp_rw [show ∀ c : Fin N → W, ((N : ℝ)⁻¹ * ∑ i : Fin N, trFun P Q a w f (c i)
    * rnDensity P Q w (c i) - ∫ x, trFun P Q a w f x ∂(P w)) ^ 2 = ((N : ℝ)⁻¹) ^ 2 * ∑ i : Fin N, ∑
    j : Fin N, Z (c i) * Z (c j) from hexpand]; rw [integral_const_mul, integral_finsetSum
    Finset.univ (fun i _ ↦ integrable_finsetSum Finset.univ (fun j _ ↦ hprod_int i j))]
  have hinner : ∀ i : Fin N, ∫ c : Fin N → W, (∑ j : Fin N, Z (c i) * Z (c j)) ∂codebookMeasure Q N
    = ∫ x, Z x ^ 2 ∂Q := fun i ↦ by
    rw [integral_finsetSum Finset.univ (fun j _ ↦ hprod_int i j), Finset.sum_eq_single i (fun j _
      hij ↦ int_mul_eval_ne Q hZ2.aestronglyMeasurable hZ_zero hij) (fun hi ↦ (hi (Finset.mem_univ
      i)).elim)]; simp_rw [← sq]; exact int_eval_cb Q i hZ2.integrable_sq.aestronglyMeasurable
  simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rw [sq
    ((N : ℝ)⁻¹), mul_assoc, inv_mul_cancel_left₀ hN_ne, div_eq_inv_mul, mul_assoc]; exact
    mul_le_mul_of_nonneg_left hZ_sq_le (inv_nonneg.mpr (Nat.cast_nonneg N))
private theorem trFun_t3 {N : ℕ} (hN : 1 ≤ N) (P : Kernel W W) (Q : Measure W) {a : ℝ} (ha : 0 ≤ a)
    (w : W) [IsProbabilityMeasure (P w)] [IsProbabilityMeasure Q] (hac : P w ≪ Q) {f : W → ℝ}
    (hf_meas : AEStronglyMeasurable f Q) (hf_nn : ∀ x, 0 ≤ f x) (hf2 : MemLp f 2 (P w)) : ∫ c : Fin
    N → W, |(N : ℝ)⁻¹ * ∑ i : Fin N, trFun P Q a w f (c i) * rnDensity P Q w (c i) - ∫ x, trFun P Q
    a w f x ∂(P w)| ∂codebookMeasure Q N ≤ Real.sqrt (a / (N : ℝ)) * Real.sqrt (∫ x, f x ^ 2 ∂(P
    w)) := by
  obtain ⟨hB2, hsq_bound⟩ := trFun_t3_sq hN P Q ha w hac hf_meas hf_nn hf2
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hB2.norm (memLp_const (1 : ℝ)
    (μ := codebookMeasure Q N)); simp only [Real.norm_eq_abs, mul_one, sq_abs, one_pow,
    integral_const, probReal_univ, smul_eq_mul] at hcs; rw [← Real.sqrt_sq (integral_nonneg fun _ ↦
    abs_nonneg _), ← Real.sqrt_mul (div_nonneg ha (Nat.cast_nonneg N))]; exact Real.sqrt_le_sqrt
    (hcs.trans hsq_bound)
private theorem is_l1_bound {N : ℕ} (hN : 1 ≤ N) (P : Kernel W W) (Q : Measure W) {t : ℝ} (ht : 0 ≤
    t) (w : W) [IsProbabilityMeasure (P w)] [IsProbabilityMeasure Q] (hac : P w ≪ Q) (hscale :
    orcCodebookScale P Q t w ≤ (N : ℝ)) {f : W → ℝ} (hf_meas : AEStronglyMeasurable f Q) (hf_nn : ∀
    x, 0 ≤ f x) (hf2 : MemLp f 2 (P w)) : ∫ c : Fin N → W, |(N : ℝ)⁻¹ * ∑ i : Fin N, f (c i) *
    rnDensity P Q w (c i) - ∫ x, f x ∂(P w)| ∂codebookMeasure Q N ≤ Real.sqrt (∫ x, f x ^ 2 ∂(P w))
    * orcErrorParam P Q t w := by
  let a := orcCutoff P Q t w; have ha : 0 ≤ a := (orcCutoff_pos P Q t w).le; let T1 : (Fin N → W) →
    ℝ := fun c ↦ |(N : ℝ)⁻¹ * ∑ i : Fin N, f (c i) * rnDensity P Q w (c i) - (N : ℝ)⁻¹ * ∑ i : Fin
    N, trFun P Q a w f (c i) * rnDensity P Q w (c i)|; let T2 : ℝ := |(∫ x, trFun P Q a w f x ∂(P
    w)) - ∫ x, f x ∂(P w)|; let T3 : (Fin N → W) → ℝ := fun c ↦ |(N : ℝ)⁻¹ * ∑ i : Fin N, trFun P Q
    a w f (c i) * rnDensity P Q w (c i) - ∫ x, trFun P Q a w f x ∂(P w)|; have hS : MeasurableSet
    {x | rnDensity P Q w x ≤ a} := measurableSet_le (measurable_rnDensity P Q w) measurable_const;
    have hf_int : Integrable f (P w) := memLp_one_iff_integrable.mp (hf2.mono_exponent one_le_two)
  have htrunc2 : MemLp (trFun P Q a w f) 2 (P w) := by
    rw [trFun_ind]; exact hf2.indicator hS.nullMeasurableSet
  have hsum1_int := intble_avg_cb (N := N) Q ((integrable_mul_rnDensity_iff P Q w hac).mpr hf_int);
    have hsum2_int := intble_avg_cb (N := N) Q ((integrable_mul_rnDensity_iff P Q w hac).mpr
    (memLp_one_iff_integrable.mp (htrunc2.mono_exponent one_le_two))); have hT1_int : Integrable T1
    (codebookMeasure Q N) := (hsum1_int.sub hsum2_int).norm; have hT3_int : Integrable T3
    (codebookMeasure Q N) := (hsum2_int.sub (integrable_const _)).norm
  have htri : ∀ c : Fin N → W, |(N : ℝ)⁻¹ * ∑ i : Fin N, f (c i) * rnDensity P Q w (c i) - ∫ x, f x
    ∂(P w)| ≤ T1 c + T2 + T3 c := fun c ↦ by
    dsimp only [T1, T2, T3]; linarith [abs_sub_le ((N : ℝ)⁻¹ * ∑ i : Fin N, f (c i) * rnDensity P Q
      w (c i)) ((N : ℝ)⁻¹ * ∑ i : Fin N, trFun P Q a w f (c i) * rnDensity P Q w (c i)) (∫ x, f x
      ∂(P w)), abs_sub_le ((N : ℝ)⁻¹ * ∑ i : Fin N, trFun P Q a w f (c i) * rnDensity P Q w (c i))
      (∫ x, trFun P Q a w f x ∂(P w)) (∫ x, f x ∂(P w))]
  have hmono := integral_mono ((hsum1_int.sub (integrable_const _)).norm) ((hT1_int.fun_add
    (integrable_const T2)).fun_add hT3_int) htri; rw [integral_add (hT1_int.fun_add
    (integrable_const T2)) hT3_int, integral_add hT1_int (integrable_const T2), integral_const,
    probReal_univ, one_smul] at hmono; have hb1 := trFun_t1 hN P Q a w hac hf_nn hf2; have hb2 :=
    trFun_t2 P Q a w hf_nn hf2; have hb3 := (trFun_t3 hN P Q ha w hac hf_meas hf_nn hf2).trans
    (mul_le_mul_of_nonneg_right (sqrt_orcCutoff_div_le_exp_neg P Q t w hscale) (Real.sqrt_nonneg
    _))
  exact (hmono.trans (add_le_add (add_le_add hb1 hb2) hb3)).trans_eq (by
    rw [orcErrorParam_eq_of_nonneg P Q ht w]; dsimp only [a]; ring)
/-- **Claim (11) for `empiricalWeightMean`** (`main.tex`, Section V, line 282). -/
theorem claim_empiricalWeightMean_l1_bound {N : ℕ} (hN : 1 ≤ N) (P : Kernel W W) (Q : Measure W) {t
    : ℝ} (ht : 0 ≤ t) (w : W) [IsProbabilityMeasure (P w)] [IsProbabilityMeasure Q] (hac : P w ≪ Q)
    (hscale : orcCodebookScale P Q t w ≤ (N : ℝ)) : ∫ c : Fin N → W, |empiricalWeightMean P Q w c -
    1| ∂codebookMeasure Q N ≤ orcErrorParam P Q t w := by
  have h := is_l1_bound hN P Q ht w hac hscale (f := fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const
    (fun _ ↦ zero_le_one) (memLp_const 1); simpa only [one_mul, empiricalWeightMean,
    integral_const, probReal_univ, smul_eq_mul, one_pow, Real.sqrt_one] using h
variable [NormedAddCommGroup W]
/-- Density-truncated distance $\|w - x\|_{-a}$ (`main.tex`, Appendix A, line 374). -/
def truncatedDist (P : Kernel W W) (Q : Measure W) (a : ℝ) (w x : W) : ℝ := if a < rnDensity P Q w
    x then 0 else ‖w - x‖
/-- Definitional unfolding of `truncatedDist`. -/
theorem truncatedDist_def (P : Kernel W W) (Q : Measure W) (a : ℝ) (w x : W) :
    truncatedDist P Q a w x = if a < rnDensity P Q w x then 0 else ‖w - x‖ := by rfl
private theorem trDist_eq_trFun (P : Kernel W W) (Q : Measure W) (a : ℝ) (w : W) : truncatedDist P
    Q a w = trFun P Q a w (fun x ↦ ‖w - x‖) := by rfl
/-- The truncated distance $\|w - x\|_{-a}$ is nonnegative. -/
theorem truncatedDist_nonneg (P : Kernel W W) (Q : Measure W) (a : ℝ) (w x : W) : 0 ≤ truncatedDist
    P Q a w x := by rw [truncatedDist]; split_ifs <;> positivity
/-- The truncated distance satisfies $\|w - x\|_{-a} \le \|w - x\|$. -/
theorem truncatedDist_le (P : Kernel W W) (Q : Measure W) (a : ℝ) (w x : W) : truncatedDist P Q a w
    x ≤ ‖w - x‖ := by rw [truncatedDist]; split_ifs; exacts [norm_nonneg _, le_rfl]
/-- Unbiasedness of `empiricalWeightedDist` under `codebookMeasure Q N` ($N \ge 1$, l. 258). -/
theorem integral_empiricalWeightedDist_codebookMeasure {N : ℕ} (hN : 1 ≤ N) (P : Kernel W W) (Q :
    Measure W) (w : W) [SigmaFinite (P w)] [IsProbabilityMeasure Q] (hac : P w ≪ Q) (hint :
    Integrable (fun x ↦ ‖w - x‖) (P w)) : ∫ c, empiricalWeightedDist P Q w c ∂codebookMeasure Q N =
    quantizationMeanDist P w := by
  rw [quantizationMeanDist, ← integral_mul_rnDensity P Q w hac]; exact int_avg_cb hN Q
    ((integrable_mul_rnDensity_iff P Q w hac).mpr hint)
/-- **Appendix A Term 1 bound** (`main.tex`, Eqs. (20) and (24)–(25), lines 376, 388–393). -/
theorem appendixA_term1_bound {N : ℕ} (hN : 1 ≤ N) (P : Kernel W W) (Q : Measure W) (a : ℝ) (w : W)
    [IsProbabilityMeasure (P w)] [IsProbabilityMeasure Q] (hac : P w ≪ Q) (h2 : MemLp (fun x ↦ ‖w -
    x‖) 2 (P w)) : ∫ c : Fin N → W, |empiricalWeightedDist P Q w c - (N : ℝ)⁻¹ * ∑ i : Fin N,
    truncatedDist P Q a w (c i) * rnDensity P Q w (c i)| ∂codebookMeasure Q N ≤ quantizationRMS P w
    * Real.sqrt ((P w).real {x | a < rnDensity P Q w x}) := by
  rw [quantizationRMS]; simp_rw [empiricalWeightedDist, trDist_eq_trFun]; exact trFun_t1 hN P Q a w
    hac (fun _ ↦ norm_nonneg _) h2
/-- **Appendix A Term 2 bound** (`main.tex`, Eqs. (21) and (26), lines 377, 398–400). -/
theorem appendixA_term2_bound (P : Kernel W W) (Q : Measure W) (a : ℝ) (w : W)
    [IsProbabilityMeasure (P w)] (h2 : MemLp (fun x ↦ ‖w - x‖) 2 (P w)) : |(∫ x, truncatedDist P Q
    a w x ∂(P w)) - quantizationMeanDist P w| ≤ quantizationRMS P w * Real.sqrt ((P w).real {x | a
    < rnDensity P Q w x}) := by
  rw [quantizationMeanDist, quantizationRMS]; simp_rw [trDist_eq_trFun]; exact trFun_t2 P Q a w
    (fun _ ↦ norm_nonneg _) h2
variable [OpensMeasurableSpace W]
private theorem aemeas_norm_sub (Q : Measure W) (w : W) : AEStronglyMeasurable (fun x : W ↦ ‖w -
    x‖) Q := by simp_rw [← dist_eq_norm]; exact (continuous_const.dist
    continuous_id).measurable.aestronglyMeasurable
/-- **Appendix A Term 3 second-moment bound** (`main.tex`, Eqs. (22)–(23) and (27)–(28)). -/
theorem appendixA_term3_sq_bound {N : ℕ} (hN : 1 ≤ N) (P : Kernel W W) (Q : Measure W) {a : ℝ} (ha
    : 0 ≤ a) (w : W) [IsProbabilityMeasure (P w)] [IsProbabilityMeasure Q] (hac : P w ≪ Q) (h2 :
    MemLp (fun x ↦ ‖w - x‖) 2 (P w)) : ∫ c : Fin N → W, ((N : ℝ)⁻¹ * ∑ i : Fin N, truncatedDist P Q
    a w (c i) * rnDensity P Q w (c i) - ∫ x, truncatedDist P Q a w x ∂(P w)) ^ 2 ∂codebookMeasure Q
    N ≤ (a / (N : ℝ)) * quantizationRMS P w ^ 2 := by
  rw [sq_quantizationRMS]; simp_rw [trDist_eq_trFun]; exact (trFun_t3_sq hN P Q ha w hac
    (aemeas_norm_sub Q w) (fun _ ↦ norm_nonneg _) h2).2
/-- **Appendix A Term 3 $L^1$ bound** (`main.tex`, Eqs. (22)–(23) and (27)–(28)). -/
theorem appendixA_term3_bound {N : ℕ} (hN : 1 ≤ N) (P : Kernel W W) (Q : Measure W) {a : ℝ} (ha : 0
    ≤ a) (w : W) [IsProbabilityMeasure (P w)] [IsProbabilityMeasure Q] (hac : P w ≪ Q) (h2 : MemLp
    (fun x ↦ ‖w - x‖) 2 (P w)) : ∫ c : Fin N → W, |(N : ℝ)⁻¹ * ∑ i : Fin N, truncatedDist P Q a w
    (c i) * rnDensity P Q w (c i) - ∫ x, truncatedDist P Q a w x ∂(P w)| ∂codebookMeasure Q N ≤
    Real.sqrt (a / (N : ℝ)) * quantizationRMS P w := by
  rw [quantizationRMS]; simp_rw [trDist_eq_trFun]; exact trFun_t3 hN P Q ha w hac (aemeas_norm_sub
    Q w) (fun _ ↦ norm_nonneg _) h2
/-- **Claim (11)** (`main.tex`, Section V, line 266, and Appendix A). -/
theorem claim_empiricalWeightedDist_l1_bound {N : ℕ} (hN : 1 ≤ N) (P : Kernel W W) (Q : Measure W)
    {t : ℝ} (ht : 0 ≤ t) (w : W) [IsProbabilityMeasure (P w)] [IsProbabilityMeasure Q] (hac : P w ≪
    Q) (hscale : orcCodebookScale P Q t w ≤ (N : ℝ)) (h2 : MemLp (fun x ↦ ‖w - x‖) 2 (P w)) : ∫ c :
    Fin N → W, |empiricalWeightedDist P Q w c - quantizationMeanDist P w| ∂codebookMeasure Q N ≤
    quantizationRMS P w * orcErrorParam P Q t w := by
  rw [quantizationMeanDist, quantizationRMS]; simp_rw [empiricalWeightedDist]; exact is_l1_bound hN
    P Q ht w hac hscale (aemeas_norm_sub Q w) (fun _ ↦ norm_nonneg _) h2
end AppendixA
/-! ### 4. Section V Part i: Concentration, Theorem 1 Part i, and Errata Counterexample -/
section Theorem1PartI
variable {Z W : Type*} [MeasurableSpace W]
private theorem markov_gt {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {g :
    α → ℝ} (hg_nn : ∀ x, 0 ≤ g x) (hg_int : Integrable g μ) {B τ : ℝ} (hB : ∫ x, g x ∂μ ≤ B) (hτ :
    0 < τ) : μ.real {x | τ < g x} ≤ B / τ := by
  rw [le_div_iff₀' hτ]; have hmono : μ.real {x | τ < g x} ≤ μ.real {x | τ ≤ g x} :=
    measureReal_mono fun _ (hx : τ < g _) ↦ hx.le; exact (mul_le_mul_of_nonneg_left hmono
    hτ.le).trans ((mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hg_nn) hg_int τ).trans hB)
private theorem prob_union_ge {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure
    μ] (G E₁ E₂ : Set α) (hsub : ∀ x, x ∉ E₁ → x ∉ E₂ → x ∈ G) : 1 - (μ.real E₁ + μ.real E₂) ≤
    μ.real G := by
  have huniv : (univ : Set α) ⊆ G ∪ (E₁ ∪ E₂) := fun x _ ↦ by
    by_cases h1 : x ∈ E₁; · exact Or.inr (Or.inl h1)
    by_cases h2 : x ∈ E₂; · exact Or.inr (Or.inr h2)
    exact Or.inl (hsub x h1 h2)
  linarith [measureReal_mono (μ := μ) huniv, measureReal_union_le (μ := μ) G (E₁ ∪ E₂),
    measureReal_union_le (μ := μ) E₁ E₂, probReal_univ (μ := μ)]
/-- **Markov tail bound for `empiricalWeightMean`** (`main.tex`, Section V, Eq. (15), line 282). -/
theorem prob_empiricalWeightMean_sub_one_gt_le {N : ℕ} (hN : 1 ≤ N) (P : Kernel W W) (Q : Measure
    W) {t ε_w : ℝ} (ht : 0 ≤ t) (hε : 0 < ε_w) (w : W) [IsProbabilityMeasure (P w)]
    [IsProbabilityMeasure Q] (hac : P w ≪ Q) (hscale : orcCodebookScale P Q t w ≤ (N : ℝ)) :
    (codebookMeasure Q N).real {c | ε_w < |empiricalWeightMean P Q w c - 1|} ≤ orcErrorParam P Q t
    w / ε_w := by
  have hρ_int : Integrable (rnDensity P Q w) Q := by
    simpa using (integrable_mul_rnDensity_iff P Q w hac (g := fun _ ↦ (1 : ℝ))).mpr
      (integrable_const 1)
  exact markov_gt (fun _ ↦ abs_nonneg _) (((intble_avg_cb Q hρ_int).sub (integrable_const 1)).norm)
    (claim_empiricalWeightMean_l1_bound hN P Q ht w hac hscale) hε
variable [NormedAddCommGroup W]
/-- **Algebraic ratio inequality for ORC/MRC distortion** (repaired `main.tex`, Eq. (16)). -/
theorem mrcExpectedDist_sub_quantizationMeanDist_le {N : ℕ} (hN : 1 ≤ N) (P : Kernel W W) (Q :
    Measure W) (w : W) (c : Fin N → W) {τ_w ε_w : ℝ} (hI : |empiricalWeightedDist P Q w c -
    quantizationMeanDist P w| ≤ τ_w) (hρ : |empiricalWeightMean P Q w c - 1| ≤ ε_w) (hε : ε_w < 1)
    : mrcExpectedDist P Q w c - quantizationMeanDist P w ≤ (τ_w + quantizationMeanDist P w * ε_w) /
    (1 - ε_w) := by
  have h1 : empiricalWeightedDist P Q w c ≤ quantizationMeanDist P w + τ_w := by
    linarith [(abs_le.mp hI).2]
  have h2 : 1 - ε_w ≤ empiricalWeightMean P Q w c := by linarith [(abs_le.mp hρ).1]
  have h3 : 0 < 1 - ε_w := by linarith
  have hdiv : mrcExpectedDist P Q w c ≤ (quantizationMeanDist P w + τ_w) / (1 - ε_w) := by
    rw [mrcExpectedDist_eq_div hN P Q w c]; exact (div_le_div_of_nonneg_right h1 (h3.le.trans
      h2)).trans (div_le_div_of_nonneg_left ((empiricalWeightedDist_nonneg P Q w c).trans h1) h3 h2)
  linarith [show (quantizationMeanDist P w + τ_w) / (1 - ε_w) - quantizationMeanDist P w =
    (τ_w + quantizationMeanDist P w * ε_w) / (1 - ε_w) by have := h3.ne'; field_simp; ring]
/-- Equivalent upper-bound form of repaired Eq. (16) (`main.tex`, Section V, line 286). -/
theorem mrcExpectedDist_le_add_div {N : ℕ} (hN : 1 ≤ N) (P : Kernel W W) (Q : Measure W) (w : W) (c
    : Fin N → W) {τ_w ε_w : ℝ} (hI : |empiricalWeightedDist P Q w c - quantizationMeanDist P w| ≤
    τ_w) (hρ : |empiricalWeightMean P Q w c - 1| ≤ ε_w) (hε : ε_w < 1) : mrcExpectedDist P Q w c ≤
    quantizationMeanDist P w + (τ_w + quantizationMeanDist P w * ε_w) / (1 - ε_w) := by
  linarith [mrcExpectedDist_sub_quantizationMeanDist_le hN P Q w c hI hρ hε]
private theorem intble_ewDist {N : ℕ} (P : Kernel W W) (Q : Measure W) (w : W)
    [IsProbabilityMeasure (P w)] [IsProbabilityMeasure Q] (hac : P w ≪ Q) (h2 : MemLp (fun x ↦ ‖w -
    x‖) 2 (P w)) : Integrable (fun c : Fin N → W ↦ empiricalWeightedDist P Q w c) (codebookMeasure
    Q N) := intble_avg_cb Q ((integrable_mul_rnDensity_iff P Q w hac).mpr
    (memLp_one_iff_integrable.mp (h2.mono_exponent one_le_two)))
variable [OpensMeasurableSpace W]
/-- **Markov tail bound for `empiricalWeightedDist`** (`main.tex`, Section V, Eq. (14)). -/
theorem prob_empiricalWeightedDist_sub_gt_le {N : ℕ} (hN : 1 ≤ N) (P : Kernel W W) (Q : Measure W)
    {t τ_w : ℝ} (ht : 0 ≤ t) (hτ : 0 < τ_w) (w : W) [IsProbabilityMeasure (P w)]
    [IsProbabilityMeasure Q] (hac : P w ≪ Q) (hscale : orcCodebookScale P Q t w ≤ (N : ℝ)) (h2 :
    MemLp (fun x ↦ ‖w - x‖) 2 (P w)) : (codebookMeasure Q N).real {c | τ_w < |empiricalWeightedDist
    P Q w c - quantizationMeanDist P w|} ≤ quantizationRMS P w * orcErrorParam P Q t w / τ_w :=
    markov_gt (fun _ ↦ abs_nonneg _) (((intble_ewDist P Q w hac h2).sub (integrable_const _)).norm)
    (claim_empiricalWeightedDist_l1_bound hN P Q ht w hac hscale h2) hτ
private theorem prob_ewDist_mul {N : ℕ} (hN : 1 ≤ N) (P : Kernel W W) (Q : Measure W) {t ε_w : ℝ}
    (ht : 0 ≤ t) (hε : 0 < ε_w) (w : W) [IsProbabilityMeasure (P w)] [IsProbabilityMeasure Q] (hac
    : P w ≪ Q) (hscale : orcCodebookScale P Q t w ≤ (N : ℝ)) (h2 : MemLp (fun x ↦ ‖w - x‖) 2 (P w))
    : (codebookMeasure Q N).real {c | quantizationRMS P w * ε_w < |empiricalWeightedDist P Q w c -
    quantizationMeanDist P w|} ≤ orcErrorParam P Q t w / ε_w := by
  rcases eq_or_lt_of_le (quantizationRMS_nonneg P w) with h0 | hpos
  · have hI_int := intble_ewDist (N := N) P Q w hac h2
    have hclaim := claim_empiricalWeightedDist_l1_bound hN P Q ht w hac hscale h2
    rw [← h0, zero_mul] at hclaim ⊢
    have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) ((hI_int.sub
      (integrable_const _)).norm)).mp (le_antisymm hclaim (integral_nonneg fun _ ↦ abs_nonneg _))
    have hnull : codebookMeasure Q N {c | 0 < |empiricalWeightedDist P Q w c -
      quantizationMeanDist P w|} = 0 := measure_mono_null (fun _ (hc : 0 < |_|) ↦ ne_of_gt hc)
      (ae_iff.mp hae); rw [measureReal_def, hnull, ENNReal.toReal_zero]; exact div_nonneg
      (orcErrorParam_pos P Q t w).le hε.le
  · exact (prob_empiricalWeightedDist_sub_gt_le hN P Q ht (mul_pos hpos hε) w hac hscale
      h2).trans_eq (mul_div_mul_left _ _ hpos.ne')
private theorem prob_goodCodebook_ge {N : ℕ} (hN : 1 ≤ N) (P : Kernel W W) (Q : Measure W) {t ε_w :
    ℝ} (ht : 0 ≤ t) (hε_pos : 0 < ε_w) (hε_lt : ε_w < 1) (w : W) [IsProbabilityMeasure (P w)]
    [IsProbabilityMeasure Q] (hac : P w ≪ Q) (hscale : orcCodebookScale P Q t w ≤ (N : ℝ)) (h2 :
    MemLp (fun x ↦ ‖w - x‖) 2 (P w)) {G : Set (Fin N → W)} (hG : ∀ c, mrcExpectedDist P Q w c ≤
    quantizationMeanDist P w + 2 * quantizationRMS P w * ε_w / (1 - ε_w) → ∑ i : Fin N, rnDensity P
    Q w (c i) ≠ 0 → c ∈ G) : 1 - 2 * orcErrorParam P Q t w / ε_w ≤ (codebookMeasure Q N).real G :=
  by
  let E₁ : Set (Fin N → W) := {c | quantizationRMS P w * ε_w < |empiricalWeightedDist P Q w c -
    quantizationMeanDist P w|}; let E₂ : Set (Fin N → W) := {c | ε_w < |empiricalWeightMean P Q w c
    - 1|}; have hsub : ∀ c : Fin N → W, c ∉ E₁ → c ∉ E₂ → c ∈ G := fun c h1 h2_not ↦ by
    simp only [E₁, E₂, mem_ofPred_eq, not_lt] at h1 h2_not
    have hρ_pos : 0 < empiricalWeightMean P Q w c := by linarith [(abs_le.mp h2_not).1]
    have hsum_ne : ∑ i : Fin N, rnDensity P Q w (c i) ≠ 0 := fun hzero ↦ by
      rw [empiricalWeightMean, hzero, mul_zero] at hρ_pos; exact lt_irrefl 0 hρ_pos
    have hrat := mrcExpectedDist_le_add_div hN P Q w c h1 h2_not hε_lt
    have hmean_le := quantizationMeanDist_le_quantizationRMS P w h2
    have hnum : quantizationRMS P w * ε_w + quantizationMeanDist P w * ε_w ≤
      2 * quantizationRMS P w * ε_w := by nlinarith
    exact hG c (by linarith [div_le_div_of_nonneg_right hnum (by linarith : 0 ≤ 1 - ε_w)]) hsum_ne
  linarith [prob_ewDist_mul hN P Q ht hε_pos w hac hscale h2,
    prob_empiricalWeightMean_sub_one_gt_le hN P Q ht hε_pos w hac hscale,
    prob_union_ge (μ := codebookMeasure Q N) G E₁ E₂ hsub,
    show 2 * orcErrorParam P Q t w / ε_w =
      orcErrorParam P Q t w / ε_w + orcErrorParam P Q t w / ε_w by ring]
/-- **High-probability ORC/MRC distortion bound** (repaired `main.tex`, Eq. (17)). -/
theorem prob_mrcExpectedDist_le {N : ℕ} (hN : 1 ≤ N) (P : Kernel W W) (Q : Measure W) {t ε_w : ℝ}
    (ht : 0 ≤ t) (hε_pos : 0 < ε_w) (hε_lt : ε_w < 1) (w : W) [IsProbabilityMeasure (P w)]
    [IsProbabilityMeasure Q] (hac : P w ≪ Q) (hscale : orcCodebookScale P Q t w ≤ (N : ℝ)) (h2 :
    MemLp (fun x ↦ ‖w - x‖) 2 (P w)) : 1 - 2 * orcErrorParam P Q t w / ε_w ≤ (codebookMeasure Q
    N).real {c | mrcExpectedDist P Q w c ≤ quantizationMeanDist P w + 2 * quantizationRMS P w * ε_w
    / (1 - ε_w)} := prob_goodCodebook_ge hN P Q ht hε_pos hε_lt w hac hscale h2 fun _ h _ ↦ h
/-- **Theorem 1 Part i (Empirical Risk Guarantee)** (`main.tex`, lines 129–136, 248–293). -/
theorem thm1_part_i_empiricalRisk {n N : ℕ} (hN : 1 ≤ N) {ℓ : Z → W → ℝ} {L : ℝ} (hL :
    IsHypothesisLipschitzLoss ℓ L) (hL_nn : 0 ≤ L) (P : Kernel W W) (Q : Measure W) {t : ℝ} (ht : 0
    ≤ t) (s : Fin n → Z) (w : W) (W_eps : W → (Fin N → W) → Fin N → W) [IsProbabilityMeasure (P w)]
    [IsProbabilityMeasure Q] (hac : P w ≪ Q) (hscale : orcCodebookScale P Q t w ≤ (N : ℝ)) (hb :
    orcErrorParam P Q t w < 1) (h2 : MemLp (fun x ↦ ‖w - x‖) 2 (P w)) : 1 - 2 * Real.sqrt
    (orcErrorParam P Q t w) ≤ (codebookMeasure Q N).real {c | mrcExpectation P Q w c (fun k ↦
    empiricalRisk ℓ s (decodeModel c k (W_eps w c k))) ≤ empiricalRisk ℓ s w + L *
    quantizationMeanDist P w + 2 * L * quantizationRMS P w * Real.sqrt (orcErrorParam P Q t w) /
    (1 - Real.sqrt (orcErrorParam P Q t w)) - L * mrcExpectation P Q w c (fun k ↦ precisionGain w c
    k (W_eps w c k))} := by
  let b_w := orcErrorParam P Q t w; let ε_w := Real.sqrt b_w; have hb_pos : 0 < b_w :=
    orcErrorParam_pos P Q t w; have hε_pos : 0 < ε_w := Real.sqrt_pos.mpr hb_pos
  have hε_lt : ε_w < 1 := by dsimp [ε_w]; rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hb_pos.le hb
  have hprob := prob_goodCodebook_ge hN P Q ht hε_pos hε_lt w hac hscale h2 (G := {c |
    mrcExpectation P Q w c (fun k ↦ empiricalRisk ℓ s (decodeModel c k (W_eps w c k))) ≤
    empiricalRisk ℓ s w + L * quantizationMeanDist P w + 2 * L * quantizationRMS P w * ε_w /
    (1 - ε_w) - L * mrcExpectation P Q w c (fun k ↦ precisionGain w c k (W_eps w c k))})
    fun c hdist hsum_ne ↦ by
      simp only [mem_ofPred_eq]; have hlip := mrcExpectation_empiricalRisk_decodeModel_le hL hL_nn
        P Q s w c W_eps hsum_ne; have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right hdist
        (mrcExpectation P Q w c (fun k ↦ precisionGain w c k (W_eps w c k)))) hL_nn
      have halg : empiricalRisk ℓ s w + L * (quantizationMeanDist P w + 2 * quantizationRMS P w *
        ε_w / (1 - ε_w) - mrcExpectation P Q w c (fun k ↦ precisionGain w c k (W_eps w c k))) =
        empiricalRisk ℓ s w + L * quantizationMeanDist P w + 2 * L * quantizationRMS P w * ε_w /
        (1 - ε_w) - L * mrcExpectation P Q w c (fun k ↦ precisionGain w c k (W_eps w c k)) := by
          ring
      linarith
  have hdiv : 2 * b_w / ε_w = 2 * ε_w := by rw [mul_div_assoc]; congr 1; exact Real.div_sqrt
  dsimp only [b_w, ε_w] at hprob hdiv ⊢; linarith
/-- **Specialization of Theorem 1 Part i when $\mathfrak{I}(w) = 0$** (`main.tex`, Eq. (5)). -/
theorem thm1_part_i_empiricalRisk_of_meanDist_eq_zero {n N : ℕ} (hN : 1 ≤ N) {ℓ : Z → W → ℝ} {L :
    ℝ} (hL : IsHypothesisLipschitzLoss ℓ L) (hL_nn : 0 ≤ L) (P : Kernel W W) (Q : Measure W) {t :
    ℝ} (ht : 0 ≤ t) (s : Fin n → Z) (w : W) (W_eps : W → (Fin N → W) → Fin N → W)
    [IsProbabilityMeasure (P w)] [IsProbabilityMeasure Q] (hac : P w ≪ Q) (hscale :
    orcCodebookScale P Q t w ≤ (N : ℝ)) (hb : orcErrorParam P Q t w < 1) (h2 : MemLp (fun x ↦ ‖w -
    x‖) 2 (P w)) (hI0 : quantizationMeanDist P w = 0) : 1 - 2 * Real.sqrt (orcErrorParam P Q t w) ≤
    (codebookMeasure Q N).real {c | mrcExpectation P Q w c (fun k ↦ empiricalRisk ℓ s (decodeModel
    c k (W_eps w c k))) ≤ empiricalRisk ℓ s w + 2 * L * quantizationRMS P w * Real.sqrt
    (orcErrorParam P Q t w) / (1 - Real.sqrt (orcErrorParam P Q t w)) - L * mrcExpectation P Q w c
    (fun k ↦ precisionGain w c k (W_eps w c k))} := by
  simpa only [hI0, mul_zero, add_zero] using thm1_part_i_empiricalRisk hN hL hL_nn P Q ht s w W_eps
    hac hscale hb h2
/-- **Counterexample to unshifted Eq. (5) / Eq. (16) when $\mathfrak{I}(w) > 0$** (`README.md`). -/
theorem errata_thm1_part_i_counterexample : let Q : Measure ℝ := Measure.dirac 0
    let P : Kernel ℝ ℝ := Kernel.const ℝ Q; let s : Fin 1 → Unit := fun _ ↦ ()
    let ℓ : Unit → ℝ → ℝ := fun _ w' ↦ clippedDistLoss (1 : ℝ) w'; let w : ℝ := 1
    let t : ℝ := 8 * Real.log 10; let N : ℕ := ⌈Real.exp t⌉₊
    IsUnitBoundedLoss ℓ ∧ IsHypothesisLipschitzLoss ℓ 1 ∧ 0 < t ∧ 1 ≤ N ∧ P w ≪ Q ∧
      orcCodebookScale P Q t w ≤ (N : ℝ) ∧ quantizationMeanDist P w = 1 ∧ quantizationRMS P w = 1 ∧
      1 - 2 * Real.sqrt (orcErrorParam P Q t w) = 4 / 5 ∧ (codebookMeasure Q N).real {c : Fin N → ℝ
      | ∀ k : Fin N, empiricalRisk ℓ s (decodeModel c k (noPrecision w c k)) = 1 ∧ empiricalRisk ℓ
      s w + (2 * 1 * quantizationRMS P w * Real.sqrt (orcErrorParam P Q t w) - 1 * precisionGain w
      c k (noPrecision w c k)) / (1 - Real.sqrt (orcErrorParam P Q t w)) = 2 / 9} = 1 := by
  dsimp only; let Q : Measure ℝ := Measure.dirac 0; let P : Kernel ℝ ℝ := Kernel.const ℝ Q
  let ℓ : Unit → ℝ → ℝ := fun _ w' ↦ clippedDistLoss (1 : ℝ) w'; let s : Fin 1 → Unit := fun _ ↦ ()
  let t : ℝ := 8 * Real.log 10; let N : ℕ := ⌈Real.exp t⌉₊; have hPW : P 1 = Q :=
    Kernel.const_apply Q 1
  have ht_pos : 0 < t := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hN_ge : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (Real.exp_pos t)).ne'
  have hKL : pointwiseKL P Q 1 = 0 := by rw [pointwiseKL, hPW, klDiv_self, ENNReal.toReal_zero]
  have hI : quantizationMeanDist P 1 = 1 := by simp [quantizationMeanDist, hPW, Q]
  have hRMS : quantizationRMS P 1 = 1 := by simp [quantizationRMS, hPW, Q]
  have hrn0 : rnDensity P Q 1 0 = 1 := by
    rw [rnDensity, hPW]; have hself := Measure.rnDeriv_self Q; simp only [Q, Filter.EventuallyEq,
      ae_dirac_eq, Filter.eventually_pure] at hself; rw [hself, ENNReal.toReal_one]
  have htail : (P 1).real {x | pointwiseKL P Q 1 + t / 2 < Real.log (rnDensity P Q 1 x)} = 0 := by
    rw [hPW, measureReal_def, Measure.dirac_apply, indicator_of_notMem, ENNReal.toReal_zero]
    simp only [mem_ofPred_eq, hrn0, hKL, Real.log_one, zero_add, not_lt]; positivity
  have hsqrt_b : Real.sqrt (orcErrorParam P Q t 1) = 1 / 10 := by
    rw [orcErrorParam, htail, Real.sqrt_zero, mul_zero, add_zero, show Real.exp (-t / 4) =
      (1 / 10 : ℝ) ^ 2 by rw [show -t / 4 = -(2 : ℕ) * Real.log 10 by dsimp [t]; ring, neg_mul,
        Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]; ring,
      Real.sqrt_sq (by norm_num)]
  refine ⟨isUnitBoundedLoss_iff.mpr fun _ ↦
      isUnitBoundedLoss_iff.mp isUnitBoundedLoss_clippedDistLoss 1,
    isHypothesisLipschitzLoss_iff.mpr fun _ ↦
      isHypothesisLipschitzLoss_iff.mp isHypothesisLipschitzLoss_clippedDistLoss 1,
    ht_pos, hN_ge,
    by rw [hPW], by rw [orcCodebookScale, hKL, zero_add]; exact Nat.le_ceil _, hI, hRMS,
    by rw [hsqrt_b]; norm_num, ?_⟩
  let c₀ : Fin N → ℝ := fun _ ↦ 0; have hc₀_meas : codebookMeasure Q N {c₀} = 1 := by
    simp [codebookMeasure_def, Measure.pi_singleton, c₀, Q]
  exact le_antisymm measureReal_le_one ((by simp [measureReal_def, hc₀_meas] :
    (1 : ℝ) = (codebookMeasure Q N).real {c₀}).trans_le (measureReal_mono fun c hc k ↦ by
      rw [mem_singleton_iff] at hc; subst hc; rw [decodeModel_noPrecision,
        precisionGain_noPrecision, hRMS, hsqrt_b]
      simp only [empiricalRisk_def, c₀, clippedDistLoss_def]; norm_num))
end Theorem1PartI
end Papers.arxiv_2406_08193
