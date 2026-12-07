module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fritz Gesztesy, Michael M. H. Pang, and Jonathan Stanfill,
"Logarithmic Refinements of a Power Weighted Hardy--Rellich-Type Inequality",
arXiv:2407.05212 (v1, 2024-07-06 preprint), https://arxiv.org/abs/2407.05212v2.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Sobolev.HalfLineRellich.LogHardy
public import PaperLib.Analysis.SpecialFunctions.IteratedLog
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Papers.arxiv_2407_05212.Defs

import Papers.arxiv_2407_05212.LaplacianParseval
import Papers.arxiv_2407_05212.LogHardy
import Papers.arxiv_2407_05212.OptimalityRadial
import Papers.arxiv_2407_05212.SphericalModes

/-!
# Logarithmic Refinement of the Power-Weighted Hardy--Rellich Inequality on Balls

This module proves the main inequality of `arXiv:2407.05212v2`: for every dimension $n \ge 2$,
weight exponent $\gamma \in \mathbb{R}$, radius $R > 0$, iterated-logarithm depth $N \in \mathbb{N}$
($N \ge 1$), scale parameter $\eta \ge e_N R$, and test function
$f \in C_0^2(B_n(0; R) \setminus \{0\})$ (in particular
$f \in C_0^\infty(B_n(0; R) \setminus \{0\})$),
$$
\int_{B_n(0;R)} |x|^\gamma |(-\Delta f)(x)|^2\,d^n x
\ge A_{n,\gamma} \int_{B_n(0;R)} |x|^{\gamma-2} |\nabla f(x)|^2\,d^n x
+ \frac{1}{4} \int_{B_n(0;R)} |x|^{\gamma-2} \left(\sum_{k=1}^N \prod_{p=1}^k
[\ln_p(\eta / |x|)]^{-2}\right) |\nabla f(x)|^2\,d^n x
+ \frac{1}{4} \int_{B_n(0;R)} |x|^{\gamma-4} \left(\sum_{k=1}^N \prod_{p=1}^k
[\ln_p(\eta / |x|)]^{-2}\right) |\nabla_{\mathbb{S}^{n-1}} f(x)|^2\,d^n x.
$$
It also proves the extension to open subsets $\Omega \subseteq B_n(0; R)$ and exhibits a concrete
strictly positive witness in the unweighted two-dimensional critical case $n = 2$, $\gamma = 0$
where $A_{2,0} = 0$.

## Main declarations

* `Papers.arxiv_2407_05212.hardyRellichConst_mul_eigen_le`: algebraic mode inequality `(2.11a)`.
* `Papers.arxiv_2407_05212.mode_logHardyRellich_inequality`: single-mode logarithmic
  Hardy--Rellich lower bound `(2.12a)`.
* `Papers.arxiv_2407_05212.logHardyRellich_inequality`,
  `Papers.arxiv_2407_05212.logHardyRellich_inequality_testFunction`: main logarithmic refinement
  `(2.7a)` / `(1.10)` of the power-weighted Hardy--Rellich inequality on $B_n(0; R)$.
* `Papers.arxiv_2407_05212.logHardyRellich_inequality_open_subset`: extension to arbitrary open
  subsets $\Omega \subseteq B_n(0; R)$.
* `Papers.arxiv_2407_05212.exists_strict_pos_logHardyRellich_two_zero`: concrete non-vacuity
  witness at $n = 2$, $\gamma = 0$, $N = 1$ with strictly positive logarithmic remainder.

## Source correspondence

* `main.tex` (`arXiv:2407.05212v2`, Section 1–2):
  * `(1.10)` & `\label{t2.3}` / `\label{2.7a}`:
    `Papers.arxiv_2407_05212.logHardyRellich_inequality`,
    `Papers.arxiv_2407_05212.logHardyRellich_inequality_testFunction`.
  * `\label{2.11a}`: `Papers.arxiv_2407_05212.hardyRellichConst_mul_eigen_le`.
  * `\label{2.12a}`: `Papers.arxiv_2407_05212.mode_logHardyRellich_inequality`.
  * Remark `\ref{r2.4}(iv)`: `Papers.arxiv_2407_05212.logHardyRellich_inequality_open_subset`.

## Formalization Notes

None.
-/

@[expose] public section

open Bundle Filter Manifold Metric Module Set Topology
open scoped ContDiff Distributions InnerProductSpace Laplacian Manifold RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2407_05212

open MeasureTheory PaperLib.MeasureTheory

section ModeInequality

/-- Algebraic mode inequality `(2.11a)` implied by $A_{n,\gamma} \le \alpha_{n,\gamma,\lambda_j}$:
for all $n \ge 2$, $\gamma \in \mathbb{R}$, and $j \in \mathbb{N}_0$,
$\lambda_j A_{n,\gamma} \le \frac{(\gamma + n - 4)^2}{4}\bigl(\frac{(n - \gamma)^2}{4} +
2\lambda_j - A_{n,\gamma}\bigr) + \lambda_j[\lambda_j + (\gamma + n - 4)(2 - \gamma)]$. -/
theorem hardyRellichConst_mul_eigen_le {n : ℕ} (hn : 2 ≤ n) (γ : ℝ) (j : ℕ) :
    sphericalHarmonicEigenvalue n j * hardyRellichConst n γ ≤
      ((n : ℝ) + γ - 4) ^ 2 / 4 *
        (((n : ℝ) - γ) ^ 2 / 4 + 2 * sphericalHarmonicEigenvalue n j - hardyRellichConst n γ) +
      sphericalHarmonicEigenvalue n j *
        (sphericalHarmonicEigenvalue n j + ((n : ℝ) + γ - 4) * (2 - γ)) := by
  set lam : ℝ := sphericalHarmonicEigenvalue n j
  set A : ℝ := hardyRellichConst n γ
  set d : ℝ := (n : ℝ)
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have hlam0 : lam = 0 := sphericalHarmonicEigenvalue_zero n
    have hA0 : A ≤ (d - γ) ^ 2 / 4 := hardyRellichConst_le_zero hn γ
    rw [hlam0]
    have hsq : 0 ≤ (d + γ - 4) ^ 2 / 4 := by positivity
    nlinarith
  · have hle : A ≤ hardyRellichModeCoeff n γ j := hardyRellichConst_le hn γ j
    rw [hardyRellichModeCoeff_of_pos n γ hj] at hle
    have hlam_pos : 0 < lam := sphericalHarmonicEigenvalue_pos hn hj
    have hden_pos : 0 < (d + γ - 4) ^ 2 / 4 + lam := by positivity
    rw [le_div_iff₀ hden_pos] at hle
    have hid :
        ((d + γ - 4) ^ 2 / 4 * ((d - γ) ^ 2 / 4 + 2 * lam - A) +
            lam * (lam + (d + γ - 4) * (2 - γ))) - lam * A =
          ((d + γ - 4) * (d - γ) / 4 + lam) ^ 2 - A * ((d + γ - 4) ^ 2 / 4 + lam) := by
      ring
    linarith

/-- Single-mode logarithmic Hardy--Rellich inequality `(2.12a)` on $(0, R)$:
for $n \ge 2$, $N \in \mathbb{N}$, $R > 0$, $\eta \ge e_N R$, $\gamma \in \mathbb{R}$,
$j \in \mathbb{N}_0$, and $F \in C_0^2((0, R); \mathbb{K})$,
$$
\int_0^R r^{\gamma+n-1} \Bigl\|-\bigl(F''(r) + \tfrac{n-1}{r}F'(r)\bigr) +
\tfrac{\lambda_j}{r^2}F(r)\Bigr\|^2\,dr
\ge A_{n,\gamma}\int_0^R \bigl(r^{\gamma+n-3}\|F'(r)\|^2 +
\lambda_j r^{\gamma+n-5}\|F(r)\|^2\bigr)\,dr
+ \frac{1}{4}\int_0^R r^{\gamma-2} Q_N(\eta, r) \bigl(\|F'(r)\|^2 r^{n-1} +
\lambda_j \|F(r)\|^2 r^{n-3}\bigr)\,dr
+ \frac{1}{4}\lambda_j \int_0^R r^{\gamma+n-5} Q_N(\eta, r) \|F(r)\|^2\,dr.
$$ -/
theorem mode_logHardyRellich_inequality {n N : ℕ} (hn : 2 ≤ n) {𝕜 : Type*} [RCLike 𝕜]
    {R η : ℝ} (hR : 0 < R) (hη : Real.iteratedExp N 0 * R ≤ η) (γ : ℝ) (j : ℕ)
    {F : ℝ → 𝕜} (hF : ContDiff ℝ 2 F) (hsupp : HasCompactSupport F)
    (ht : tsupport F ⊆ Ioo (0 : ℝ) R) :
    hardyRellichConst n γ *
        ((∫ r in Ioo (0 : ℝ) R, r ^ (γ + (n : ℝ) - 3) * ‖deriv F r‖ ^ 2) +
          sphericalHarmonicEigenvalue n j *
            (∫ r in Ioo (0 : ℝ) R, r ^ (γ + (n : ℝ) - 5) * ‖F r‖ ^ 2)) +
      (1 / 4 : ℝ) *
        (∫ r in Ioo (0 : ℝ) R, r ^ (γ - 2) * iteratedLogRecipSqSum N η r *
          (‖deriv F r‖ ^ 2 * r ^ ((n : ℝ) - 1) +
            sphericalHarmonicEigenvalue n j * ‖F r‖ ^ 2 * r ^ ((n : ℝ) - 3))) +
      (1 / 4 : ℝ) * sphericalHarmonicEigenvalue n j *
        (∫ r in Ioo (0 : ℝ) R,
          r ^ (γ + (n : ℝ) - 5) * iteratedLogRecipSqSum N η r * ‖F r‖ ^ 2) ≤
      ∫ r in Ioo (0 : ℝ) R, r ^ (γ + (n : ℝ) - 1) *
        ‖-(iteratedDeriv 2 F r + (((n : ℝ) - 1) / r) • deriv F r) +
          (sphericalHarmonicEigenvalue n j / r ^ 2) • F r‖ ^ 2 := by
  set d : ℝ := (n : ℝ)
  set lam : ℝ := sphericalHarmonicEigenvalue n j
  set A : ℝ := hardyRellichConst n γ
  set Q : ℝ → ℝ := iteratedLogRecipSqSum N η
  have hF1 : ContDiff ℝ 1 F := hF.of_le one_le_two
  have hdF1 : ContDiff ℝ 1 (deriv F) := (contDiff_succ_iff_deriv (n := 1)).mp hF |>.2.2
  have hdF_supp : HasCompactSupport (deriv F) := hsupp.deriv
  have hdF_ts : tsupport (deriv F) ⊆ Ioo (0 : ℝ) R := tsupport_deriv_subset.trans ht
  have h1 := logHardy_inequality_Ioo N (γ + d - 1) hR hη hdF1 hdF_supp hdF_ts
  simp only [← iteratedLogRecipSqSum_eq_sum_prod] at h1
  rw [← iteratedDeriv_one, ← iteratedDeriv_succ, iteratedDeriv_one] at h1
  have h2 := logHardy_inequality_Ioo N (γ + d - 3) hR hη hF1 hsupp ht
  simp only [← iteratedLogRecipSqSum_eq_sum_prod] at h2
  have hpow1_exp : (1 - (γ + d - 1)) ^ 2 / 4 = (2 - d - γ) ^ 2 / 4 := by ring
  have hpow1_w : (γ + d - 1) - 2 = γ + d - 3 := by ring
  have hpow2_exp : (1 - (γ + d - 3)) ^ 2 / 4 = (d + γ - 4) ^ 2 / 4 := by ring
  have hpow2_w : (γ + d - 3) - 2 = γ + d - 5 := by ring
  rw [hpow1_exp, hpow1_w] at h1
  rw [hpow2_exp, hpow2_w] at h2
  set I2 : ℝ := ∫ r in Ioo (0 : ℝ) R, r ^ (γ + d - 1) * ‖iteratedDeriv 2 F r‖ ^ 2
  set I1 : ℝ := ∫ r in Ioo (0 : ℝ) R, r ^ (γ + d - 3) * ‖deriv F r‖ ^ 2
  set I0 : ℝ := ∫ r in Ioo (0 : ℝ) R, r ^ (γ + d - 5) * ‖F r‖ ^ 2
  set J1 : ℝ := ∫ r in Ioo (0 : ℝ) R, r ^ (γ + d - 3) * Q r * ‖deriv F r‖ ^ 2
  set J0 : ℝ := ∫ r in Ioo (0 : ℝ) R, r ^ (γ + d - 5) * Q r * ‖F r‖ ^ 2
  have hI0_nn : 0 ≤ I0 :=
    setIntegral_nonneg measurableSet_Ioo fun r hr ↦
      mul_nonneg (Real.rpow_nonneg hr.1.le _) (sq_nonneg _)
  have hJ0_nn : 0 ≤ J0 :=
    setIntegral_nonneg measurableSet_Ioo fun r hr ↦
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hr.1.le _) (iteratedLogRecipSqSum_nonneg N η r))
        (sq_nonneg _)
  have hlam_nn : 0 ≤ lam := sphericalHarmonicEigenvalue_nonneg hn j
  have hA_le : A ≤ (d - γ) ^ 2 / 4 := hardyRellichConst_le_zero hn γ
  set B : ℝ := (d - γ) ^ 2 / 4 + 2 * lam - A
  have hB_nn : 0 ≤ B := by dsimp [B]; linarith
  have h2_scaled := mul_le_mul_of_nonneg_left h2 hB_nn
  have halg_id : (2 - d - γ) ^ 2 / 4 + (2 * lam + (d - 1) * (1 - γ)) = A + B := by
    dsimp [B]; ring
  have hlamA := hardyRellichConst_mul_eigen_le hn γ j
  have hJ0_bound : (1 / 2 : ℝ) * lam * J0 ≤ (1 / 4 : ℝ) * B * J0 := by
    have hcoeff : (1 / 2 : ℝ) * lam ≤ (1 / 4 : ℝ) * B := by dsimp [B]; linarith
    exact mul_le_mul_of_nonneg_right hcoeff hJ0_nn
  have hI0_bound : lam * A * I0 ≤
      ((d + γ - 4) ^ 2 / 4 * B + lam * (lam + (d + γ - 4) * (2 - γ))) * I0 :=
    mul_le_mul_of_nonneg_right hlamA hI0_nn
  obtain ⟨a, b, ha, _, hbR, hts⟩ := exists_pos_Ioo_subset_of_tsupport_subset_Ioo hR hsupp ht
  have hIcc : Icc a b ⊆ Ioo 0 R :=
    fun r hr ↦ ⟨lt_of_lt_of_le ha hr.1, lt_of_le_of_lt hr.2 hbR⟩
  have hc_Q : ContinuousOn Q (Icc a b) := (continuousOn_iteratedLogRecipSqSum hR hη).mono hIcc
  have hc_dF : Continuous (deriv F) := hF.continuous_deriv one_le_two
  have hc_F : Continuous F := hF.continuous
  have hF0 : ∀ r, r ∉ Ioo a b → F r = 0 ∧ deriv F r = 0 := by
    intro r hr
    have hev : F =ᶠ[𝓝 r] 0 := notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hr (hts hm)
    exact ⟨hev.eq_of_nhds, by simpa using hev.deriv_eq⟩
  have hi_t1 : IntegrableOn (fun r : ℝ ↦ r ^ (γ - 2) * Q r * (‖deriv F r‖ ^ 2 * r ^ (d - 1)))
      (Ioo 0 R) volume := by
    refine ((((continuousOn_id : ContinuousOn (fun r : ℝ ↦ r) (Ioo 0 R)).rpow_const
      fun _ hr ↦ Or.inl hr.1.ne').mono hIcc
      |>.mul hc_Q |>.mul ((hc_dF.norm.pow 2).continuousOn.mul
        (((continuousOn_id : ContinuousOn (fun r : ℝ ↦ r) (Ioo 0 R)).rpow_const
      fun _ hr ↦ Or.inl hr.1.ne').mono hIcc))
      |>.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
      |>.of_forall_sdiff_eq_zero measurableSet_Ioo fun r hr ↦ ?_)
    have hout : r ∉ Ioo a b := fun hm ↦ hr.2 ⟨hm.1, hm.2.le⟩
    simp [(hF0 r hout).2]
  have hi_t0 : IntegrableOn (fun r : ℝ ↦ r ^ (γ - 2) * Q r * (lam * ‖F r‖ ^ 2 * r ^ (d - 3)))
      (Ioo 0 R) volume := by
    refine ((((continuousOn_id : ContinuousOn (fun r : ℝ ↦ r) (Ioo 0 R)).rpow_const
      fun _ hr ↦ Or.inl hr.1.ne').mono hIcc
      |>.mul hc_Q |>.mul (continuousOn_const.mul (hc_F.norm.pow 2).continuousOn |>.mul
        (((continuousOn_id : ContinuousOn (fun r : ℝ ↦ r) (Ioo 0 R)).rpow_const
      fun _ hr ↦ Or.inl hr.1.ne').mono hIcc))
      |>.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
      |>.of_forall_sdiff_eq_zero measurableSet_Ioo fun r hr ↦ ?_)
    have hout : r ∉ Ioo a b := fun hm ↦ hr.2 ⟨hm.1, hm.2.le⟩
    simp [(hF0 r hout).1]
  have hcombine_J :
      (∫ r in Ioo (0 : ℝ) R, r ^ (γ - 2) * Q r *
        (‖deriv F r‖ ^ 2 * r ^ (d - 1) + lam * ‖F r‖ ^ 2 * r ^ (d - 3))) =
      J1 + lam * J0 := by
    have hsplit : (∫ r in Ioo (0 : ℝ) R, r ^ (γ - 2) * Q r *
          (‖deriv F r‖ ^ 2 * r ^ (d - 1) + lam * ‖F r‖ ^ 2 * r ^ (d - 3))) =
        (∫ r in Ioo (0 : ℝ) R, r ^ (γ - 2) * Q r * (‖deriv F r‖ ^ 2 * r ^ (d - 1))) +
        (∫ r in Ioo (0 : ℝ) R, r ^ (γ - 2) * Q r * (lam * ‖F r‖ ^ 2 * r ^ (d - 3))) := by
      rw [← integral_add hi_t1 hi_t0]
      refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
      ring
    have heq1 :
        (∫ r in Ioo (0 : ℝ) R, r ^ (γ - 2) * Q r * (‖deriv F r‖ ^ 2 * r ^ (d - 1))) = J1 := by
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      have hpow : r ^ (γ - 2) * r ^ (d - 1) = r ^ (γ + d - 3) := by
        rw [← Real.rpow_add hr.1]; congr 1; ring
      calc r ^ (γ - 2) * Q r * (‖deriv F r‖ ^ 2 * r ^ (d - 1))
          = (r ^ (γ - 2) * r ^ (d - 1)) * Q r * ‖deriv F r‖ ^ 2 := by ring
        _ = r ^ (γ + d - 3) * Q r * ‖deriv F r‖ ^ 2 := by rw [hpow]
    have heq0 :
        (∫ r in Ioo (0 : ℝ) R, r ^ (γ - 2) * Q r * (lam * ‖F r‖ ^ 2 * r ^ (d - 3))) =
        lam * J0 := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      have hpow : r ^ (γ - 2) * r ^ (d - 3) = r ^ (γ + d - 5) := by
        rw [← Real.rpow_add hr.1]; congr 1; ring
      calc r ^ (γ - 2) * Q r * (lam * ‖F r‖ ^ 2 * r ^ (d - 3))
          = lam * ((r ^ (γ - 2) * r ^ (d - 3)) * Q r * ‖F r‖ ^ 2) := by ring
        _ = lam * (r ^ (γ + d - 5) * Q r * ‖F r‖ ^ 2) := by rw [hpow]
    rw [hsplit, heq1, heq0]
  rw [integral_mode_second_order_eq (n := n) hR γ lam hF hsupp ht, hcombine_J]
  change A * (I1 + lam * I0) + (1 / 4 : ℝ) * (J1 + lam * J0) + (1 / 4 : ℝ) * lam * J0 ≤
    I2 + (2 * lam + (d - 1) * (1 - γ)) * I1 + lam * (lam + (γ + d - 4) * (2 - γ)) * I0
  have hrearr : (2 * lam + (d - 1) * (1 - γ)) * I1 =
      (A + B) * I1 - ((2 - d - γ) ^ 2 / 4) * I1 := by
    rw [← halg_id]; ring
  have hcomm : γ + d - 4 = d + γ - 4 := by ring
  rw [hrearr, hcomm]
  ring_nf at h1 h2_scaled hJ0_bound hI0_bound ⊢
  linarith

end ModeInequality

section MainTheorem

private lemma hasSum_sphereGrad_logRefinement {n N : ℕ} (hn : 2 ≤ n) {𝕜 : Type*} [RCLike 𝕜]
    {R η : ℝ} (hR : 0 < R) (hη : Real.iteratedExp N 0 * R ≤ η) (γ : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ 2 f)
    (hsupp : HasCompactSupport f)
    (ht : tsupport f ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ∩ ({0}ᶜ)) :
    HasSum (fun j : ℕ ↦ ∑ ℓ : Fin (sphericalHarmonicMultiplicity n j),
        (1 / 4 : ℝ) * sphericalHarmonicEigenvalue n j *
          (∫ r in Ioo (0 : ℝ) R, r ^ (γ + (n : ℝ) - 5) *
            iteratedLogRecipSqSum N η r * ‖sphericalFourierMode n f j ℓ r‖ ^ 2))
      ((1 / 4 : ℝ) * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖x‖ ^ (γ - 4) *
          (∑ k ∈ Finset.Icc 1 N, ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / ‖x‖))⁻¹ ^ 2) *
          sphereGradNormSq n f x) := by
  let E := EuclideanSpace ℝ (Fin n)
  let S := Metric.sphere (0 : E) 1
  let μ := (volume : Measure E).toSphere
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have : Nontrivial E := inferInstance
  let _ : Fact (Module.finrank ℝ E = (n - 1) + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  set g : ℝ → ℝ := fun r ↦ r ^ (γ - 2) * iteratedLogRecipSqSum N η r
  have hg : ContinuousOn g (Ioo 0 R) :=
    ((continuousOn_id : ContinuousOn (fun r : ℝ ↦ r) (Ioo 0 R)).rpow_const
      fun _ hr ↦ Or.inl hr.1.ne').mul
      (continuousOn_iteratedLogRecipSqSum hR hη)
  have hsp := (hasSum_integral_sphereGrad_mode_sq hn hR hf hsupp ht hg).mul_left (1 / 4 : ℝ)
  obtain ⟨a, b, ha, _, hbR, _, hnot_supp⟩ :=
    exists_pos_Ioo_subset_of_tsupport_subset_ball_compl_zero hR hsupp ht
  have hsg_ts : tsupport (sphereGradNormSq n f) ⊆ Metric.ball (0 : E) R ∩ ({0}ᶜ) := by
    have hsub : Function.support (sphereGradNormSq n f) ⊆
        Metric.closedBall (0 : E) b ∩ (Metric.ball (0 : E) a)ᶜ := by
      intro x hx
      by_contra hnot
      apply hx
      rw [sphereGradNormSq_def]
      split_ifs with h
      · dsimp only
        have hnorm_out : |‖x‖| ≤ a ∨ b ≤ |‖x‖| := by
          rw [abs_of_nonneg (norm_nonneg x)]
          by_cases hlt : ‖x‖ ≤ a
          · exact Or.inl hlt
          · right
            by_contra hgt
            exact hnot ⟨mem_closedBall_zero_iff.mpr (le_of_not_ge hgt),
              fun hb ↦ hlt (mem_ball_zero_iff.mp hb).le⟩
        have hf0 : ∀ q : S, f (‖x‖ • (q : E)) = 0 := fun q ↦
          image_eq_zero_of_notMem_tsupport (hnot_supp ‖x‖ hnorm_out q)
        have hre0 : (fun q : S ↦ RCLike.re (f (‖x‖ • (q : E)))) = fun _ ↦ (0 : ℝ) :=
          funext fun q ↦ by simp [hf0 q]
        have him0 : (fun q : S ↦ RCLike.im (f (‖x‖ • (q : E)))) = fun _ ↦ (0 : ℝ) :=
          funext fun q ↦ by simp [hf0 q]
        rw [hre0, him0, TauCeti.Manifold.mgradient_const, Pi.zero_apply, norm_zero,
          zero_pow two_ne_zero, add_zero]
      · rfl
    have hclosed : IsClosed (Metric.closedBall (0 : E) b ∩ (Metric.ball (0 : E) a)ᶜ) :=
      isClosed_closedBall.inter isOpen_ball.isClosed_compl
    exact (hclosed.closure_subset_iff.mpr hsub).trans fun x hx ↦ ⟨
      mem_ball_zero_iff.mpr (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hx.1) hbR),
      fun h0 ↦ hx.2 (h0 ▸ mem_ball_self ha)⟩
  have hsg_supp : HasCompactSupport (sphereGradNormSq n f) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) R) <|
      (subset_tsupport _).trans
        (hsg_ts.trans (Set.inter_subset_left.trans Metric.ball_subset_closedBall))
  set g4 : ℝ → ℝ := fun r ↦ r ^ (γ - 4) * iteratedLogRecipSqSum N η r
  have hg4 : ContinuousOn g4 (Ioo 0 R) :=
    ((continuousOn_id : ContinuousOn (fun r : ℝ ↦ r) (Ioo 0 R)).rpow_const
      fun _ hr ↦ Or.inl hr.1.ne').mul
      (continuousOn_iteratedLogRecipSqSum hR hη)
  have hf1 := hf.of_le one_le_two
  have hc_sg : Continuous (sphereGradNormSq n f) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : ‖x‖ < a
    · have hev : sphereGradNormSq n f =ᶠ[𝓝 x] 0 := by
        filter_upwards [(continuous_norm.isOpen_preimage (Iio a) isOpen_Iio).mem_nhds hx]
          with y (hy : ‖y‖ < a)
        change sphereGradNormSq n f y = 0
        rw [sphereGradNormSq_def]
        split_ifs with h
        · dsimp only
          have hor : |‖y‖| ≤ a ∨ b ≤ |‖y‖| :=
            Or.inl (by rw [abs_of_nonneg (norm_nonneg y)]; exact hy.le)
          have hf0 : ∀ q : S, f (‖y‖ • (q : E)) = 0 := fun q ↦
            image_eq_zero_of_notMem_tsupport (hnot_supp ‖y‖ hor q)
          have hre0 : (fun q : S ↦ RCLike.re (f (‖y‖ • (q : E)))) = fun _ ↦ (0 : ℝ) :=
            funext fun q ↦ by simp [hf0 q]
          have him0 : (fun q : S ↦ RCLike.im (f (‖y‖ • (q : E)))) = fun _ ↦ (0 : ℝ) :=
            funext fun q ↦ by simp [hf0 q]
          rw [hre0, him0, TauCeti.Manifold.mgradient_const, Pi.zero_apply, norm_zero,
            zero_pow two_ne_zero, add_zero]
        · rfl
      exact continuousAt_const.congr hev.symm
    · have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hx; linarith
      have hev : sphereGradNormSq n f =ᶠ[𝓝 x] fun y : E ↦
          ‖y‖ ^ (2 : ℝ) * (gradNormSq f y -
            ‖fderiv ℝ f y (‖y‖⁻¹ • y)‖ ^ 2) := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hx0] with y (hy : y ≠ 0)
        have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
        let θy : S := ⟨‖y‖⁻¹ • y, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hy)⟩
        have hy_eq : ‖y‖ • (θy : E) = y := smul_inv_smul₀ hyn.ne' y
        have hgs := gradNormSq_smul_eq hn hyn θy (hf1.differentiable one_ne_zero (‖y‖ • (θy : E)))
        rw [hy_eq] at hgs
        have hs : HasDerivAt (fun t : ℝ ↦ t • (θy : E)) (θy : E) ‖y‖ := by
          simpa using (hasDerivAt_id ‖y‖).smul_const (θy : E)
        have hd_eq : deriv (fun t : ℝ ↦ f (t • (θy : E))) ‖y‖ = fderiv ℝ f y (‖y‖⁻¹ • y) := by
          have hcomp :=
            (hf1.differentiable one_ne_zero (‖y‖ • (θy : E))).hasFDerivAt.comp_hasDerivAt ‖y‖ hs
          rw [hy_eq] at hcomp
          exact hcomp.deriv
        rw [hd_eq] at hgs
        have hr2 : ‖y‖ ^ (2 : ℝ) * ‖y‖⁻¹ ^ 2 = 1 := by
          rw [Real.rpow_two, ← mul_pow, mul_inv_cancel₀ hyn.ne', one_pow]
        have hsub_eq : ‖y‖⁻¹ ^ 2 * sphereGradNormSq n f y =
            gradNormSq f y - ‖fderiv ℝ f y (‖y‖⁻¹ • y)‖ ^ 2 := by
          linarith [hgs]
        rw [← hsub_eq, ← mul_assoc, hr2, one_mul]
      have hnorm_c : ContinuousAt (fun y : E ↦ ‖y‖ ^ (2 : ℝ)) x :=
        (continuousAt_id.norm).rpow_const (Or.inl (norm_ne_zero_iff.mpr hx0))
      have hgrad_c : ContinuousAt (gradNormSq f) x := by
        have hc_g : Continuous (gradNormSq f) := by
          change Continuous (fun y ↦
            ∑ i ∈ Finset.univ, ‖fderiv ℝ f y (stdOrthonormalBasis ℝ E i)‖ ^ 2)
          have hsum_cont : ∀ S : Finset (Fin (Module.finrank ℝ E)),
              Continuous (fun y ↦ ∑ i ∈ S, ‖fderiv ℝ f y (stdOrthonormalBasis ℝ E i)‖ ^ 2) := by
            intro S
            induction S using Finset.induction_on with
            | empty => simp_rw [Finset.sum_empty]; exact continuous_const
            | @insert i s hi ih =>
              simp_rw [Finset.sum_insert hi]
              exact (((hf1.continuous_fderiv one_ne_zero).clm_apply
                continuous_const).norm.pow 2).add ih
          exact hsum_cont Finset.univ
        exact hc_g.continuousAt
      have hrad_c : ContinuousAt (fun y : E ↦ ‖fderiv ℝ f y (‖y‖⁻¹ • y)‖ ^ 2) x := by
        have hfd : Continuous (fderiv ℝ f) := hf1.continuous_fderiv one_ne_zero
        have hinv : ContinuousAt (fun y : E ↦ ‖y‖⁻¹ • y) x :=
          ((continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hx0)).smul continuousAt_id)
        exact ((hfd.continuousAt.clm_apply hinv).norm.pow 2)
      exact (hnorm_c.mul (hgrad_c.sub hrad_c)).congr hev.symm
  have hi_ball : IntegrableOn (fun x : E ↦ g4 ‖x‖ * sphereGradNormSq n f x)
      (Metric.ball 0 R) volume :=
    integrableOn_ball_weight_mul_of_tsupport hR hg4 hc_sg hsg_supp hsg_ts
  have hpol : (1 / 4 : ℝ) * (∫ r in Ioo (0 : ℝ) R, g r *
      (∫ θ : S, r ^ (-2 : ℝ) * sphereGradNormSq n f (r • (θ : E)) ∂μ) * r ^ ((n : ℝ) - 1)) =
      (1 / 4 : ℝ) * ∫ x in Metric.ball (0 : E) R,
        ‖x‖ ^ (γ - 4) *
          (∑ k ∈ Finset.Icc 1 N, ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / ‖x‖))⁻¹ ^ 2) *
          sphereGradNormSq n f x := by
    congr 1
    have hrhs_g4 : (∫ x in Metric.ball (0 : E) R,
        ‖x‖ ^ (γ - 4) *
          (∑ k ∈ Finset.Icc 1 N, ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / ‖x‖))⁻¹ ^ 2) *
          sphereGradNormSq n f x) =
        ∫ x in Metric.ball (0 : E) R, g4 ‖x‖ * sphereGradNormSq n f x :=
      setIntegral_congr_fun measurableSet_ball fun x _ ↦ by
        dsimp only [g4]; rw [iteratedLogRecipSqSum_eq_sum_prod]
    rw [hrhs_g4, TauCeti.setIntegral_ball_zero_eq_integral_Ioo hi_ball]
    simp only [E, finrank_euclideanSpace_fin]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hr0 : 0 < r := hr.1
    rw [smul_eq_mul]
    have hpow_nat : r ^ (n - 1) = r ^ ((n : ℝ) - 1) := by
      rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [hpow_nat, mul_comm _ (r ^ ((n : ℝ) - 1)), ← mul_assoc, ← integral_const_mul,
      ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
    simp only []
    have hnorm : ‖r • (θ : E)‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr0.le, norm_eq_of_mem_sphere θ, mul_one]
    rw [hnorm]
    dsimp only [g, g4]
    have hp : r ^ (γ - 2) * r ^ (-2 : ℝ) = r ^ (γ - 4) := by
      rw [← Real.rpow_add hr0]; congr 1; ring
    calc r ^ ((n : ℝ) - 1) * (r ^ (γ - 2) * iteratedLogRecipSqSum N η r) *
          (r ^ (-2 : ℝ) * sphereGradNormSq n f (r • (θ : E)))
        = r ^ ((n : ℝ) - 1) * ((r ^ (γ - 2) * r ^ (-2 : ℝ)) * iteratedLogRecipSqSum N η r *
            sphereGradNormSq n f (r • (θ : E))) := by ring
      _ = r ^ ((n : ℝ) - 1) * (r ^ (γ - 4) * iteratedLogRecipSqSum N η r *
            sphereGradNormSq n f (r • (θ : E))) := by rw [hp]
  rw [hpol] at hsp
  refine hsp.congr_fun fun j ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hpow : ∀ r ∈ Ioo (0 : ℝ) R,
      g r * r ^ (-2 : ℝ) * ‖sphericalFourierMode n f j ℓ r‖ ^ 2 * r ^ ((n : ℝ) - 1) =
      r ^ (γ + (n : ℝ) - 5) * iteratedLogRecipSqSum N η r *
        ‖sphericalFourierMode n f j ℓ r‖ ^ 2 := by
    intro r hr
    dsimp only [g]
    have hp : r ^ (γ - 2) * r ^ (-2 : ℝ) * r ^ ((n : ℝ) - 1) = r ^ (γ + (n : ℝ) - 5) := by
      rw [← Real.rpow_add hr.1, ← Real.rpow_add hr.1]
      congr 1; ring
    calc r ^ (γ - 2) * iteratedLogRecipSqSum N η r * r ^ (-2 : ℝ) *
          ‖sphericalFourierMode n f j ℓ r‖ ^ 2 * r ^ ((n : ℝ) - 1)
        = (r ^ (γ - 2) * r ^ (-2 : ℝ) * r ^ ((n : ℝ) - 1)) *
            iteratedLogRecipSqSum N η r * ‖sphericalFourierMode n f j ℓ r‖ ^ 2 := by ring
      _ = r ^ (γ + (n : ℝ) - 5) * iteratedLogRecipSqSum N η r *
            ‖sphericalFourierMode n f j ℓ r‖ ^ 2 := by rw [hp]
  have hint_eq : (∫ r in Ioo (0 : ℝ) R,
        g r * r ^ (-2 : ℝ) * ‖sphericalFourierMode n f j ℓ r‖ ^ 2 * r ^ ((n : ℝ) - 1)) =
      ∫ r in Ioo (0 : ℝ) R, r ^ (γ + (n : ℝ) - 5) *
        iteratedLogRecipSqSum N η r * ‖sphericalFourierMode n f j ℓ r‖ ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioo hpow
  rw [hint_eq]
  ring

/-- Main logarithmic refinement of the power-weighted Hardy--Rellich inequality on $B_n(0; R)$:
for $n \ge 2$, $N \in \mathbb{N}$ (in particular $N \ge 1$), $R > 0$, $\eta \ge e_N R$,
$\gamma \in \mathbb{R}$, and $f \in C_0^2(B_n(0; R) \setminus \{0\}; \mathbb{K})$,
$$
\int_{B_n(0;R)} |x|^\gamma |(-\Delta f)(x)|^2\,d^n x
\ge A_{n,\gamma} \int_{B_n(0;R)} |x|^{\gamma-2} |\nabla f(x)|^2\,d^n x
+ \frac{1}{4}\int_{B_n(0;R)} |x|^{\gamma-2} \left(\sum_{k=1}^N \prod_{p=1}^k
[\ln_p(\eta/|x|)]^{-2}\right) |\nabla f(x)|^2\,d^n x
+ \frac{1}{4}\int_{B_n(0;R)} |x|^{\gamma-4} \left(\sum_{k=1}^N \prod_{p=1}^k
[\ln_p(\eta/|x|)]^{-2}\right) |\nabla_{\mathbb{S}^{n-1}} f(x)|^2\,d^n x.
$$ -/
theorem logHardyRellich_inequality {n N : ℕ} (hn : 2 ≤ n) {𝕜 : Type*} [RCLike 𝕜]
    {R η : ℝ} (hR : 0 < R) (hη : Real.iteratedExp N 0 * R ≤ η) (γ : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ 2 f)
    (hsupp : HasCompactSupport f)
    (ht : tsupport f ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ∩ ({0}ᶜ)) :
    hardyRellichConst n γ *
        (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
          ‖x‖ ^ (γ - 2) * gradNormSq f x) +
      (1 / 4 : ℝ) *
        (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
          ‖x‖ ^ (γ - 2) *
            (∑ k ∈ Finset.Icc 1 N, ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / ‖x‖))⁻¹ ^ 2) *
            gradNormSq f x) +
      (1 / 4 : ℝ) *
        (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
          ‖x‖ ^ (γ - 4) *
            (∑ k ∈ Finset.Icc 1 N, ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / ‖x‖))⁻¹ ^ 2) *
            sphereGradNormSq n f x) ≤
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖x‖ ^ γ * ‖-(Δ f x)‖ ^ 2 := by
  simp only [← iteratedLogRecipSqSum_eq_sum_prod]
  have hg1 : ContinuousOn (fun r : ℝ ↦ r ^ (γ - 2)) (Ioo 0 R) :=
    (continuousOn_id : ContinuousOn (fun r : ℝ ↦ r) (Ioo 0 R)).rpow_const
      fun _ hr ↦ Or.inl hr.1.ne'
  have hg2 : ContinuousOn (fun r : ℝ ↦ r ^ (γ - 2) * iteratedLogRecipSqSum N η r) (Ioo 0 R) :=
    hg1.mul (continuousOn_iteratedLogRecipSqSum hR hη)
  have hS1 := (hasSum_integral_ball_gradNormSq hn hR hf hsupp ht hg1).mul_left
    (hardyRellichConst n γ)
  have hS2 := (hasSum_integral_ball_gradNormSq hn hR hf hsupp ht hg2).mul_left (1 / 4 : ℝ)
  have hS3 := hasSum_sphereGrad_logRefinement hn hR hη γ hf hsupp ht
  simp only [← iteratedLogRecipSqSum_eq_sum_prod] at hS3
  have hLHS := hasSum_integral_ball_laplacian_sq hn hR γ hf hsupp ht
  have hRHS := (hS1.add hS2).add hS3
  refine hasSum_le (fun j ↦ ?_) hRHS hLHS
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  let Fcut := posModeCutoff (sphericalFourierMode n f j ℓ)
  have hcut_cd : ContDiff ℝ 2 Fcut :=
    contDiff_posModeCutoff_sphericalFourierMode hR hf hsupp ht j ℓ
  obtain ⟨hcut_supp, hcut_ts⟩ :=
    hasCompactSupport_and_tsupport_posModeCutoff_sphericalFourierMode hR hsupp ht j ℓ
  have hmode := mode_logHardyRellich_inequality hn hR hη γ j hcut_cd hcut_supp hcut_ts
  have heq_t1_1 : (∫ r in Ioo (0 : ℝ) R, r ^ (γ + (n : ℝ) - 3) * ‖deriv Fcut r‖ ^ 2) =
      ∫ r in Ioo (0 : ℝ) R,
        r ^ (γ + (n : ℝ) - 3) * ‖deriv (sphericalFourierMode n f j ℓ) r‖ ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
      rw [deriv_posModeCutoff_sphericalFourierMode_eq f j ℓ hr.1]
  have heq_t1_0 : (∫ r in Ioo (0 : ℝ) R, r ^ (γ + (n : ℝ) - 5) * ‖Fcut r‖ ^ 2) =
      ∫ r in Ioo (0 : ℝ) R,
        r ^ (γ + (n : ℝ) - 5) * ‖sphericalFourierMode n f j ℓ r‖ ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
      dsimp only [Fcut]; rw [posModeCutoff_of_pos _ hr.1]
  have heq_t1 : hardyRellichConst n γ *
        (∫ r in Ioo (0 : ℝ) R, r ^ (γ - 2) *
          (‖deriv (sphericalFourierMode n f j ℓ) r‖ ^ 2 * r ^ ((n : ℝ) - 1) +
            sphericalHarmonicEigenvalue n j *
              ‖sphericalFourierMode n f j ℓ r‖ ^ 2 * r ^ ((n : ℝ) - 3))) =
      hardyRellichConst n γ *
        ((∫ r in Ioo (0 : ℝ) R, r ^ (γ + (n : ℝ) - 3) * ‖deriv Fcut r‖ ^ 2) +
          sphericalHarmonicEigenvalue n j *
            (∫ r in Ioo (0 : ℝ) R, r ^ (γ + (n : ℝ) - 5) * ‖Fcut r‖ ^ 2)) := by
    rw [heq_t1_1, heq_t1_0]
    congr 1
    obtain ⟨a, b, ha, _, hbR, hts_m⟩ :=
      exists_pos_Ioo_subset_of_tsupport_subset_Ioo hR hcut_supp hcut_ts
    have hIcc : Icc a b ⊆ Ioo 0 R :=
      fun r hr ↦ ⟨lt_of_lt_of_le ha hr.1, lt_of_le_of_lt hr.2 hbR⟩
    have hF_cd := contDiff_sphericalFourierMode hf j ℓ
    have hcF := hF_cd.continuous
    have hcdF := hF_cd.continuous_deriv one_le_two
    have h0_out : ∀ r, 0 < r → r ∉ Ioo a b →
        sphericalFourierMode n f j ℓ r = 0 ∧ deriv (sphericalFourierMode n f j ℓ) r = 0 := by
      intro r hr0 hr
      have hev : Fcut =ᶠ[𝓝 r] 0 := notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hr (hts_m hm)
      have hev' : sphericalFourierMode n f j ℓ =ᶠ[𝓝 r] 0 := by
        filter_upwards [hev, isOpen_Ioi.mem_nhds hr0] with t ht0 htpos
        dsimp only [Fcut] at ht0
        rwa [posModeCutoff_of_pos _ htpos] at ht0
      exact ⟨hev'.eq_of_nhds, by simpa using hev'.deriv_eq⟩
    have hi_a : IntegrableOn (fun r : ℝ ↦
          r ^ (γ + (n : ℝ) - 3) * ‖deriv (sphericalFourierMode n f j ℓ) r‖ ^ 2)
        (Ioo 0 R) volume :=
      (((((continuousOn_id : ContinuousOn (fun r : ℝ ↦ r) (Ioo 0 R)).rpow_const
      fun _ hr ↦ Or.inl hr.1.ne').mono hIcc
        |>.mul (hcdF.norm.pow 2).continuousOn).integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self).of_forall_sdiff_eq_zero measurableSet_Ioo fun r hr ↦ by
        simp [(h0_out r hr.1.1 fun hm ↦ hr.2 ⟨hm.1, hm.2.le⟩).2]
    have hi_b : IntegrableOn (fun r : ℝ ↦
          sphericalHarmonicEigenvalue n j *
            (r ^ (γ + (n : ℝ) - 5) * ‖sphericalFourierMode n f j ℓ r‖ ^ 2))
        (Ioo 0 R) volume :=
      ((continuousOn_const.mul
        ((((continuousOn_id : ContinuousOn (fun r : ℝ ↦ r) (Ioo 0 R)).rpow_const
      fun _ hr ↦ Or.inl hr.1.ne').mono hIcc).mul
          (hcF.norm.pow 2).continuousOn)).integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self |>.of_forall_sdiff_eq_zero measurableSet_Ioo fun r hr ↦ by
        simp [(h0_out r hr.1.1 fun hm ↦ hr.2 ⟨hm.1, hm.2.le⟩).1]
    have hi_b_mul : sphericalHarmonicEigenvalue n j *
          (∫ r in Ioo (0 : ℝ) R, r ^ (γ + (n : ℝ) - 5) * ‖sphericalFourierMode n f j ℓ r‖ ^ 2) =
        ∫ r in Ioo (0 : ℝ) R, sphericalHarmonicEigenvalue n j *
          (r ^ (γ + (n : ℝ) - 5) * ‖sphericalFourierMode n f j ℓ r‖ ^ 2) :=
      (integral_const_mul _ _).symm
    rw [hi_b_mul, ← integral_add hi_a hi_b]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hp1 : r ^ (γ - 2) * r ^ ((n : ℝ) - 1) = r ^ (γ + (n : ℝ) - 3) := by
      rw [← Real.rpow_add hr.1]; congr 1; ring
    have hp2 : r ^ (γ - 2) * r ^ ((n : ℝ) - 3) = r ^ (γ + (n : ℝ) - 5) := by
      rw [← Real.rpow_add hr.1]; congr 1; ring
    calc r ^ (γ - 2) * (‖deriv (sphericalFourierMode n f j ℓ) r‖ ^ 2 * r ^ ((n : ℝ) - 1) +
            sphericalHarmonicEigenvalue n j *
              ‖sphericalFourierMode n f j ℓ r‖ ^ 2 * r ^ ((n : ℝ) - 3))
        = (r ^ (γ - 2) * r ^ ((n : ℝ) - 1)) * ‖deriv (sphericalFourierMode n f j ℓ) r‖ ^ 2 +
            sphericalHarmonicEigenvalue n j *
              ((r ^ (γ - 2) * r ^ ((n : ℝ) - 3)) * ‖sphericalFourierMode n f j ℓ r‖ ^ 2) := by
          ring
      _ = r ^ (γ + (n : ℝ) - 3) * ‖deriv (sphericalFourierMode n f j ℓ) r‖ ^ 2 +
            sphericalHarmonicEigenvalue n j *
              (r ^ (γ + (n : ℝ) - 5) * ‖sphericalFourierMode n f j ℓ r‖ ^ 2) := by
          rw [hp1, hp2]
  have heq_t2 : (1 / 4 : ℝ) * (∫ r in Ioo (0 : ℝ) R, r ^ (γ - 2) * iteratedLogRecipSqSum N η r *
        (‖deriv (sphericalFourierMode n f j ℓ) r‖ ^ 2 * r ^ ((n : ℝ) - 1) +
          sphericalHarmonicEigenvalue n j *
            ‖sphericalFourierMode n f j ℓ r‖ ^ 2 * r ^ ((n : ℝ) - 3))) =
      (1 / 4 : ℝ) * (∫ r in Ioo (0 : ℝ) R, r ^ (γ - 2) * iteratedLogRecipSqSum N η r *
        (‖deriv Fcut r‖ ^ 2 * r ^ ((n : ℝ) - 1) +
          sphericalHarmonicEigenvalue n j * ‖Fcut r‖ ^ 2 * r ^ ((n : ℝ) - 3))) := by
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    dsimp only [Fcut]
    rw [posModeCutoff_of_pos _ hr.1, deriv_posModeCutoff_sphericalFourierMode_eq f j ℓ hr.1]
  have heq_t3 : (1 / 4 : ℝ) * sphericalHarmonicEigenvalue n j *
        (∫ r in Ioo (0 : ℝ) R, r ^ (γ + (n : ℝ) - 5) *
          iteratedLogRecipSqSum N η r * ‖sphericalFourierMode n f j ℓ r‖ ^ 2) =
      (1 / 4 : ℝ) * sphericalHarmonicEigenvalue n j *
        (∫ r in Ioo (0 : ℝ) R, r ^ (γ + (n : ℝ) - 5) *
          iteratedLogRecipSqSum N η r * ‖Fcut r‖ ^ 2) := by
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    dsimp only [Fcut]
    rw [posModeCutoff_of_pos _ hr.1]
  have heq_t1_2 : (∫ r in Ioo (0 : ℝ) R, r ^ (γ + (n : ℝ) - 1) * ‖iteratedDeriv 2 Fcut r‖ ^ 2) =
      ∫ r in Ioo (0 : ℝ) R,
        r ^ (γ + (n : ℝ) - 1) * ‖iteratedDeriv 2 (sphericalFourierMode n f j ℓ) r‖ ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
      rw [iteratedDeriv_two_posModeCutoff_sphericalFourierMode_eq f j ℓ hr.1]
  rw [integral_mode_second_order_eq (n := n) hR γ (sphericalHarmonicEigenvalue n j)
    hcut_cd hcut_supp hcut_ts] at hmode
  rw [heq_t1, heq_t2, heq_t3, ← heq_t1_2, ← heq_t1_1, ← heq_t1_0]
  exact hmode

/-- Smooth test-function specialization of `logHardyRellich_inequality` for
$f \in \mathcal{D}(B_n(0; R) \setminus \{0\}; \mathbb{K})$. -/
theorem logHardyRellich_inequality_testFunction {n N : ℕ} (hn : 2 ≤ n) {𝕜 : Type*} [RCLike 𝕜]
    {R η : ℝ} (hR : 0 < R) (hη : Real.iteratedExp N 0 * R ≤ η) (γ : ℝ)
    (f : 𝓓(⟨Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R \ {0},
      isOpen_ball.sdiff isClosed_singleton⟩, 𝕜)) :
    hardyRellichConst n γ *
        (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
          ‖x‖ ^ (γ - 2) * gradNormSq f x) +
      (1 / 4 : ℝ) *
        (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
          ‖x‖ ^ (γ - 2) *
            (∑ k ∈ Finset.Icc 1 N, ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / ‖x‖))⁻¹ ^ 2) *
            gradNormSq f x) +
      (1 / 4 : ℝ) *
        (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
          ‖x‖ ^ (γ - 4) *
            (∑ k ∈ Finset.Icc 1 N, ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / ‖x‖))⁻¹ ^ 2) *
            sphereGradNormSq n f x) ≤
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖x‖ ^ γ * ‖-(Δ (f : EuclideanSpace ℝ (Fin n) → 𝕜) x)‖ ^ 2 :=
  logHardyRellich_inequality hn hR hη γ (f.contDiff.of_le (by simp))
    f.hasCompactSupport f.tsupport_subset

/-- Restriction to arbitrary open subsets $\Omega \subseteq B_n(0; R)$: if $f$ has compact support
contained in $\Omega \setminus \{0\}$, the same logarithmic Hardy--Rellich inequality holds with
unchanged constants. -/
theorem logHardyRellich_inequality_open_subset {n N : ℕ} (hn : 2 ≤ n) {𝕜 : Type*} [RCLike 𝕜]
    {R η : ℝ} (hR : 0 < R) (hη : Real.iteratedExp N 0 * R ≤ η) (γ : ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Ω ⊆ Metric.ball 0 R)
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ 2 f)
    (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ Ω ∩ ({0}ᶜ)) :
    hardyRellichConst n γ *
        (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
          ‖x‖ ^ (γ - 2) * gradNormSq f x) +
      (1 / 4 : ℝ) *
        (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
          ‖x‖ ^ (γ - 2) *
            (∑ k ∈ Finset.Icc 1 N, ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / ‖x‖))⁻¹ ^ 2) *
            gradNormSq f x) +
      (1 / 4 : ℝ) *
        (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
          ‖x‖ ^ (γ - 4) *
            (∑ k ∈ Finset.Icc 1 N, ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / ‖x‖))⁻¹ ^ 2) *
            sphereGradNormSq n f x) ≤
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖x‖ ^ γ * ‖-(Δ f x)‖ ^ 2 :=
  logHardyRellich_inequality hn hR hη γ hf hsupp
    (ht.trans (Set.inter_subset_inter_left _ hΩ))

end MainTheorem

section Witnesses

/-- Concrete non-vacuity witness in the critical unweighted two-dimensional case $n = 2$,
$\gamma = 0$, $N = 1$ (where $A_{2,0} = 0$ so the classical Hardy--Rellich term vanishes):
for every $R > 0$ and $\eta \ge e_1 R = R$, there exists a smooth function
$f \in C_0^\infty(B_2(0; R) \setminus \{0\}; \mathbb{R})$ whose logarithmic refinement term is
strictly positive and satisfies the logarithmic Hardy--Rellich inequality. -/
theorem exists_strict_pos_logHardyRellich_two_zero {R η : ℝ} (hR : 0 < R)
    (hη : Real.iteratedExp 1 0 * R ≤ η) :
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      tsupport f ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R ∩ ({0}ᶜ) ∧
      0 < (1 / 4 : ℝ) *
        (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
          ‖x‖ ^ ((0 : ℝ) - 2) *
            (∑ k ∈ Finset.Icc 1 1, ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / ‖x‖))⁻¹ ^ 2) *
            gradNormSq f x) +
        (1 / 4 : ℝ) *
        (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
          ‖x‖ ^ ((0 : ℝ) - 4) *
            (∑ k ∈ Finset.Icc 1 1, ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / ‖x‖))⁻¹ ^ 2) *
            sphereGradNormSq 2 f x) ∧
      hardyRellichConst 2 0 *
          (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
            ‖x‖ ^ ((0 : ℝ) - 2) * gradNormSq f x) +
        (1 / 4 : ℝ) *
          (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
            ‖x‖ ^ ((0 : ℝ) - 2) *
              (∑ k ∈ Finset.Icc 1 1, ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / ‖x‖))⁻¹ ^ 2) *
              gradNormSq f x) +
        (1 / 4 : ℝ) *
          (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
            ‖x‖ ^ ((0 : ℝ) - 4) *
              (∑ k ∈ Finset.Icc 1 1, ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / ‖x‖))⁻¹ ^ 2) *
              sphereGradNormSq 2 f x) ≤
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
          ‖x‖ ^ (0 : ℝ) * ‖-(Δ f x)‖ ^ 2 := by
  let ℓ0 : Fin (sphericalHarmonicMultiplicity 2 0) :=
    ⟨0, sphericalHarmonicMultiplicity_pos (by omega) 0⟩
  let f := optTestFun 2 0 R 0 ℓ0 0
  have hf_cd : ContDiff ℝ ∞ f := contDiff_optTestFun 2 0 hR 0 ℓ0 0
  obtain ⟨hf_supp, hf_ts⟩ := hasCompactSupport_and_tsupport_optTestFun 2 0 hR 0 ℓ0 0
  have hineq := logHardyRellich_inequality (N := 1) (by omega : 2 ≤ 2) hR hη 0
    (hf_cd.of_le (by simp)) hf_supp hf_ts
  refine ⟨f, hf_cd, hf_supp, hf_ts, ?_, hineq⟩
  set w : ℝ → ℝ := fun r ↦ r ^ ((0 : ℝ) - 2) * iteratedLogRecipSqSum 1 η r
  have hw_cont : ContinuousOn w (Ioo 0 R) :=
    ((continuousOn_id : ContinuousOn (fun r : ℝ ↦ r) (Ioo 0 R)).rpow_const
      fun _ hr ↦ Or.inl hr.1.ne').mul
      (continuousOn_iteratedLogRecipSqSum hR hη)
  have hparseval := hasSum_integral_ball_gradNormSq (by omega : 2 ≤ 2) hR
    (hf_cd.of_le (by simp)) hf_supp hf_ts hw_cont
  have hpos_grad : 0 < ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
      ‖x‖ ^ ((0 : ℝ) - 2) *
        (∑ k ∈ Finset.Icc 1 1, ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / ‖x‖))⁻¹ ^ 2) *
        gradNormSq f x := by
    let ψ : ℝ → ℝ := fun r ↦ w r *
      (‖deriv (sphericalFourierMode 2 f 0 ℓ0) r‖ ^ 2 * r ^ ((2 : ℝ) - 1) +
        sphericalHarmonicEigenvalue 2 0 *
          ‖sphericalFourierMode 2 f 0 ℓ0 r‖ ^ 2 * r ^ ((2 : ℝ) - 3))
    have hnn : ∀ r ∈ Ioo (0 : ℝ) R, 0 ≤ ψ r := fun r hr ↦ by
      dsimp only [ψ, w]
      have hw_nn : 0 ≤ r ^ ((0 : ℝ) - 2) * iteratedLogRecipSqSum 1 η r :=
        mul_nonneg (Real.rpow_nonneg hr.1.le _) (iteratedLogRecipSqSum_nonneg 1 η r)
      have heig_nn : 0 ≤ sphericalHarmonicEigenvalue 2 0 :=
        sphericalHarmonicEigenvalue_nonneg (by omega) 0
      exact mul_nonneg hw_nn
        (add_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hr.1.le _))
          (mul_nonneg (mul_nonneg heig_nn (sq_nonneg _)) (Real.rpow_nonneg hr.1.le _)))
    have hF_cd : ContDiff ℝ 2 (sphericalFourierMode 2 f 0 ℓ0) :=
      contDiff_sphericalFourierMode (hf_cd.of_le (by simp)) 0 ℓ0
    have hψ_cont : ContinuousOn ψ (Ioo 0 R) := by
      refine hw_cont.mul (((hF_cd.continuous_deriv one_le_two).norm.pow 2).continuousOn.mul
        ((continuousOn_id : ContinuousOn (fun r : ℝ ↦ r) (Ioo 0 R)).rpow_const
      fun _ hr ↦ Or.inl hr.1.ne') |>.add
        ((continuousOn_const.mul (hF_cd.continuous.norm.pow 2).continuousOn).mul
          ((continuousOn_id : ContinuousOn (fun r : ℝ ↦ r) (Ioo 0 R)).rpow_const
      fun _ hr ↦ Or.inl hr.1.ne')))
    let Fcut := posModeCutoff (sphericalFourierMode 2 f 0 ℓ0)
    have hcut_cd : ContDiff ℝ 2 Fcut :=
      contDiff_posModeCutoff_sphericalFourierMode hR (hf_cd.of_le (by simp)) hf_supp hf_ts 0 ℓ0
    obtain ⟨hcut_supp, hcut_ts⟩ :=
      hasCompactSupport_and_tsupport_posModeCutoff_sphericalFourierMode hR hf_supp hf_ts 0 ℓ0
    obtain ⟨a, b, ha, _, hbR, hts_cut⟩ :=
      exists_pos_Ioo_subset_of_tsupport_subset_Ioo hR hcut_supp hcut_ts
    have hi_ψ : IntegrableOn ψ (Ioo (0 : ℝ) R) volume := by
      have hIcc : Icc a b ⊆ Ioo 0 R :=
        fun r hr ↦ ⟨lt_of_lt_of_le ha hr.1, lt_of_le_of_lt hr.2 hbR⟩
      refine ((hψ_cont.mono hIcc).integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self |>.of_forall_sdiff_eq_zero measurableSet_Ioo fun r hr ↦ ?_
      have hout : r ∉ Ioo a b := fun hm ↦ hr.2 ⟨hm.1, hm.2.le⟩
      have hev_cut : Fcut =ᶠ[𝓝 r] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hout (hts_cut hm)
      have hcut_val : Fcut r = 0 := hev_cut.eq_of_nhds
      have hcut_der : deriv Fcut r = 0 := by simpa using hev_cut.deriv_eq
      have hm_der : deriv (sphericalFourierMode 2 f 0 ℓ0) r = 0 := by
        dsimp only [Fcut] at hcut_der
        rwa [deriv_posModeCutoff_sphericalFourierMode_eq f 0 ℓ0 hr.1.1] at hcut_der
      simp [ψ, hm_der]
    have hne_zero : ∃ r₀ ∈ Ioo (0 : ℝ) R, ψ r₀ ≠ 0 := by
      by_contra! hall
      have hder_zero : ∀ r ∈ Ioo (0 : ℝ) R, deriv (sphericalFourierMode 2 f 0 ℓ0) r = 0 := by
        intro r hr
        have h0 := hall r hr
        dsimp only [ψ] at h0
        have hw_pos : 0 < w r := by
          dsimp only [w]
          have hq_pos : 0 < iteratedLogRecipSqSum 1 η r := by
            rw [iteratedLogRecipSqSum_succ, iteratedLogRecipSqSum_zero, zero_add]
            exact sq_pos_of_pos (iteratedLogRecipProd_pos hR hη hr le_rfl)
          exact mul_pos (Real.rpow_pos_of_pos hr.1 _) hq_pos
        have hrp_pos : 0 < r ^ ((2 : ℝ) - 1) := Real.rpow_pos_of_pos hr.1 _
        have hsum0 : ‖deriv (sphericalFourierMode 2 f 0 ℓ0) r‖ ^ 2 * r ^ ((2 : ℝ) - 1) +
            sphericalHarmonicEigenvalue 2 0 *
              ‖sphericalFourierMode 2 f 0 ℓ0 r‖ ^ 2 * r ^ ((2 : ℝ) - 3) = 0 :=
          (mul_eq_zero.mp h0).resolve_left hw_pos.ne'
        have hterm1 : ‖deriv (sphericalFourierMode 2 f 0 ℓ0) r‖ ^ 2 * r ^ ((2 : ℝ) - 1) = 0 := by
          have hn1 : 0 ≤ ‖deriv (sphericalFourierMode 2 f 0 ℓ0) r‖ ^ 2 * r ^ ((2 : ℝ) - 1) :=
            mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hr.1.le _)
          have hn2 : 0 ≤ sphericalHarmonicEigenvalue 2 0 *
              ‖sphericalFourierMode 2 f 0 ℓ0 r‖ ^ 2 * r ^ ((2 : ℝ) - 3) :=
            mul_nonneg (mul_nonneg (sphericalHarmonicEigenvalue_nonneg (by omega) 0) (sq_nonneg _))
              (Real.rpow_nonneg hr.1.le _)
          linarith
        exact norm_eq_zero.mp
          (sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm1).resolve_right hrp_pos.ne'))
      let r₁ : ℝ := R * Real.exp (-2)
      let r₂ : ℝ := R * Real.exp (-3)
      have hr₁_mem : r₁ ∈ Ioo (0 : ℝ) R := ⟨mul_pos hR (Real.exp_pos _), by
        simpa [r₁] using mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.mpr (by norm_num)) hR⟩
      have hr₂_mem : r₂ ∈ Ioo (0 : ℝ) R := ⟨mul_pos hR (Real.exp_pos _), by
        simpa [r₂] using mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.mpr (by norm_num)) hR⟩
      have hr₂_lt_r₁ : r₂ < r₁ :=
        mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by norm_num)) hR
      have hconst : sphericalFourierMode 2 f 0 ℓ0 r₁ = sphericalFourierMode 2 f 0 ℓ0 r₂ := by
        by_contra hne_val
        have hdiff_F : Differentiable ℝ (sphericalFourierMode 2 f 0 ℓ0) :=
          (hF_cd.of_le one_le_two).differentiable one_ne_zero
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
          (sphericalFourierMode 2 f 0 ℓ0) (deriv (sphericalFourierMode 2 f 0 ℓ0)) hr₂_lt_r₁
          (fun x _ ↦ hdiff_F.continuous.continuousWithinAt)
          (fun x _ ↦ (hdiff_F x).hasDerivAt)
        have hc_mem : c ∈ Ioo (0 : ℝ) R := ⟨lt_trans hr₂_mem.1 hc.1, lt_trans hc.2 hr₁_mem.2⟩
        have hderiv_c : deriv (sphericalFourierMode 2 f 0 ℓ0) c = 0 := hder_zero c hc_mem
        rw [hslope] at hderiv_c
        exact hne_val (sub_eq_zero.mp ((div_eq_zero_iff.mp hderiv_c).resolve_right
          (sub_ne_zero.mpr hr₂_lt_r₁.ne')))
      have hv₁ : sphericalFourierMode 2 f 0 ℓ0 r₁ = r₁ := by
        have hm1 := sphericalFourierMode_optTestFun (by omega : 1 ≤ 2) 0 R 0 ℓ0 0 0 ℓ0 hr₁_mem.1
        dsimp only [f]
        rw [hm1, optRadialProfile_of_pos _ _ _ hr₁_mem.1]
        simp only [↓reduceIte]
        have harg : (Real.log r₁ + (((0 : ℕ) : ℝ) + 2 - Real.log R)) / (((0 : ℕ) : ℝ) + 1) = 0 := by
          dsimp [r₁]
          rw [Real.log_mul hR.ne' (Real.exp_pos _).ne', Real.log_exp]
          norm_num
          ring
        have hb0 : optBump 0 = 1 :=
          optBump.one_of_mem_closedBall (Metric.mem_closedBall_self optBump.rIn_pos.le)
        have hexp1 : (4 - (0 : ℝ) - ((2 : ℕ) : ℝ)) / 2 = 1 := by norm_num
        rw [harg, hb0, mul_one, hexp1, Real.rpow_one]
      have hv₂ : sphericalFourierMode 2 f 0 ℓ0 r₂ = 0 := by
        have hm2 := sphericalFourierMode_optTestFun (by omega : 1 ≤ 2) 0 R 0 ℓ0 0 0 ℓ0 hr₂_mem.1
        dsimp only [f]
        rw [hm2, optRadialProfile_of_pos _ _ _ hr₂_mem.1]
        simp only [↓reduceIte]
        have harg :
            (Real.log r₂ + (((0 : ℕ) : ℝ) + 2 - Real.log R)) / (((0 : ℕ) : ℝ) + 1) = -1 := by
          dsimp [r₂]
          rw [Real.log_mul hR.ne' (Real.exp_pos _).ne', Real.log_exp]
          norm_num
          ring
        have hnot_b : (-1 : ℝ) ∉ tsupport (optBump : ℝ → ℝ) := by
          rw [tsupport_optBump_eq, mem_Icc]; norm_num
        rw [harg, image_eq_zero_of_notMem_tsupport hnot_b, mul_zero]
      linarith [hr₁_mem.1]
    obtain ⟨r₀, hr₀_mem, hr₀_ne⟩ := hne_zero
    have hψ_pos : 0 < ∫ r in Ioo (0 : ℝ) R, ψ r := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall hnn)) hi_ψ,
        Set.inter_comm]
      have hopen : IsOpen (Ioo (0 : ℝ) R ∩ Function.support ψ) :=
        hψ_cont.isOpen_inter_preimage isOpen_Ioo isOpen_ne
      exact hopen.measure_pos volume ⟨r₀, hr₀_mem, hr₀_ne⟩
    have hsingle : HasSum (fun j : ℕ ↦ if j = 0 then ∫ r in Ioo (0 : ℝ) R, ψ r else 0)
        (∫ r in Ioo (0 : ℝ) R, ψ r) :=
      hasSum_single 0 fun j hj ↦ by simp only [hj, ↓reduceIte]
    have hle_ball : (∫ r in Ioo (0 : ℝ) R, ψ r) ≤
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, w ‖x‖ * gradNormSq f x := by
      refine hasSum_le (fun j ↦ ?_) hsingle hparseval
      by_cases hj : j = 0
      · subst hj
        simp only [↓reduceIte]
        have heq_0 : (∫ r in Ioo (0 : ℝ) R, ψ r) =
            ∫ r in Ioo (0 : ℝ) R, w r *
              (‖deriv (sphericalFourierMode 2 f 0 ℓ0) r‖ ^ 2 * r ^ (((2 : ℕ) : ℝ) - 1) +
                sphericalHarmonicEigenvalue 2 0 *
                  ‖sphericalFourierMode 2 f 0 ℓ0 r‖ ^ 2 * r ^ (((2 : ℕ) : ℝ) - 3)) := by
          refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
          dsimp only [ψ]
          norm_num
        rw [heq_0]
        refine Finset.single_le_sum
          (f := fun ℓ : Fin (sphericalHarmonicMultiplicity 2 0) ↦
            ∫ r in Ioo (0 : ℝ) R, w r *
              (‖deriv (sphericalFourierMode 2 f 0 ℓ) r‖ ^ 2 * r ^ (((2 : ℕ) : ℝ) - 1) +
                sphericalHarmonicEigenvalue 2 0 *
                  ‖sphericalFourierMode 2 f 0 ℓ r‖ ^ 2 * r ^ (((2 : ℕ) : ℝ) - 3)))
          (fun ℓ _ ↦ setIntegral_nonneg measurableSet_Ioo fun r hr ↦ ?_)
          (Finset.mem_univ ℓ0)
        dsimp only [w]
        have hw_nn : 0 ≤ r ^ ((0 : ℝ) - 2) * iteratedLogRecipSqSum 1 η r :=
          mul_nonneg (Real.rpow_nonneg hr.1.le _) (iteratedLogRecipSqSum_nonneg 1 η r)
        have heig_nn : 0 ≤ sphericalHarmonicEigenvalue 2 0 :=
          sphericalHarmonicEigenvalue_nonneg (by omega) 0
        exact mul_nonneg hw_nn
          (add_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hr.1.le _))
            (mul_nonneg (mul_nonneg heig_nn (sq_nonneg _)) (Real.rpow_nonneg hr.1.le _)))
      · simp only [hj, ↓reduceIte]
        refine Finset.sum_nonneg fun ℓ _ ↦ setIntegral_nonneg measurableSet_Ioo fun r hr ↦ ?_
        dsimp only [w]
        have hw_nn : 0 ≤ r ^ ((0 : ℝ) - 2) * iteratedLogRecipSqSum 1 η r :=
          mul_nonneg (Real.rpow_nonneg hr.1.le _) (iteratedLogRecipSqSum_nonneg 1 η r)
        have heig_nn : 0 ≤ sphericalHarmonicEigenvalue 2 j :=
          sphericalHarmonicEigenvalue_nonneg (by omega) j
        exact mul_nonneg hw_nn
          (add_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hr.1.le _))
            (mul_nonneg (mul_nonneg heig_nn (sq_nonneg _)) (Real.rpow_nonneg hr.1.le _)))
    have heq_ball : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, w ‖x‖ * gradNormSq f x) =
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
          ‖x‖ ^ ((0 : ℝ) - 2) *
            (∑ k ∈ Finset.Icc 1 1, ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / ‖x‖))⁻¹ ^ 2) *
            gradNormSq f x := by
      refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
      dsimp only [w]
      rw [iteratedLogRecipSqSum_eq_sum_prod]
    linarith [heq_ball]
  have hsg_nn : 0 ≤ (1 / 4 : ℝ) *
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
        ‖x‖ ^ ((0 : ℝ) - 4) *
          (∑ k ∈ Finset.Icc 1 1, ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / ‖x‖))⁻¹ ^ 2) *
          sphereGradNormSq 2 f x) := by
    refine mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_ball fun x _ ↦ ?_)
    have hq : 0 ≤ ∑ k ∈ Finset.Icc 1 1,
        ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / ‖x‖))⁻¹ ^ 2 := by
      rw [← iteratedLogRecipSqSum_eq_sum_prod]
      exact iteratedLogRecipSqSum_nonneg 1 η ‖x‖
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) hq)
      (sphereGradNormSq_nonneg 2 f x)
  linarith

end Witnesses

end Papers.arxiv_2407_05212
