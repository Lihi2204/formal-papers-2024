module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. L. S. Prakasa Rao, "Nonparametric
   estimation of linear multiplier for processes driven by a bifractional Brownian motion",
   arXiv:2406.07889, https://arxiv.org/abs/2406.07889. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by or affiliation with the original authors is implied. See
   Papers/arxiv-2406.07889/README.md.
-/

public import Papers.arxiv_2406_07889.Defs

import PaperLib.Probability.StochasticIntegration.BifractionalKernel.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.Real
import Papers.arxiv_2406_07889.KernelBasics
import Papers.arxiv_2406_07889.LinearSDE

/-!
# Counterexamples for Covariance Kernel Sign, Variance Discrepancy, and SDE Deviation

Formal counterexamples on canonical bifractional Brownian motion and Duhamel SDE carriers
demonstrating why the sign repair on `β_{H,K}` in the mixed second partial derivative, the
singular-only asymptotic variance `singularKernelVar H K G`, and the running-supremum repair in
the pathwise Grönwall deviation bound are mathematically necessary under all standing assumptions
(`0 < H < 1`, `0 < K ≤ 1`, `1 / 2 < H * K < 1`).

## Main declarations

* `Papers.«arxiv-2406.07889».wrongMixedPartial`,
  `Papers.«arxiv-2406.07889».wrongMixedPartial_neg`, and
  `Papers.«arxiv-2406.07889».neg_singularKernelVar_neg`: strict negativity of the off-diagonal
  covariance density and singular asymptotic variance when `β_{H,K}` carries a minus sign.
* `Papers.«arxiv-2406.07889».posStepOrderTwoKernel`,
  `Papers.«arxiv-2406.07889».support_posStepOrderTwoKernel_subset_Ioc`,
  `Papers.«arxiv-2406.07889».isOrderKernel_two_posStepOrderTwoKernel`,
  `integral_posStepOrderTwoKernel_bifbmSecondDerivKernel_lt_singularKernelVar`, and
  `integral_posStepOrderTwoKernel_bifbmSecondDerivKernel_ne_singularKernelVar`: explicit order-`2`
  step kernel supported in `(0, 1] ⊆ [-1, 1]` for which at `(H, K) = (3 / 4, 4 / 5)` the full
  two-term covariance integral against `bifbmSecondDerivKernel` is strictly less than
  `singularKernelVar (3 / 4) (4 / 5) posStepOrderTwoKernel`.
* `Papers.«arxiv-2406.07889».not_strict_lt_exp_mul_abs_eval_zero` and
  `Papers.«arxiv-2406.07889».measure_pos_exp_mul_abs_eval_lt_abs_sub`: counterexamples refuting
  the unrepaired strict instantaneous deviation inequality `|X_t - x_t| < e^{L t} ε |W_t^{H,K}|`
  at `t = 0` and with strictly positive probability at `t = 1`, `ε = 1 > 0` for
  `H = 3 / 4, K = 1` (`H * K = 3 / 4 ∈ (1 / 2, 1)`).

## Source correspondence

* `main.tex` (arXiv:2406.07889v1):
  * Section 2 (display on p. 4) & Section 4 (Theorem 4.3, p. 8): sign of `β_{H,K}` and full
    two-term covariance integral versus `σ²_{H,K}`.
  * Section 3 (Lemma 3.1(a), equation (3.3), p. 5): strict instantaneous deviation bound.

## Formalization notes

* Corresponds to Items 1 and 2 in `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2406_07889

/-! ### 1. Sign of `β_{H,K}` in the mixed partial derivative and limiting variance -/

/-- The mixed partial derivative expression written with `- β_{H,K}` on the singular Riesz term. -/
noncomputable def wrongMixedPartial (H K t s : ℝ) : ℝ :=
  bifbmKernelAlpha H K * (t ^ (2 * H) + s ^ (2 * H)) ^ (K - 2) * (t * s) ^ (2 * H - 1) -
    bifbmKernelBeta H K * |t - s| ^ (2 * H * K - 2)

/-- Definitional unfolding of `wrongMixedPartial`. -/
theorem wrongMixedPartial_def (H K : ℝ) :
    wrongMixedPartial H K = fun t s ↦
      bifbmKernelAlpha H K * (t ^ (2 * H) + s ^ (2 * H)) ^ (K - 2) * (t * s) ^ (2 * H - 1) -
        bifbmKernelBeta H K * |t - s| ^ (2 * H * K - 2) := by
  rfl

/-- Evaluation lemma for `wrongMixedPartial`. -/
@[simp, grind =]
theorem wrongMixedPartial_apply (H K t s : ℝ) :
    wrongMixedPartial H K t s =
      bifbmKernelAlpha H K * (t ^ (2 * H) + s ^ (2 * H)) ^ (K - 2) * (t * s) ^ (2 * H - 1) -
        bifbmKernelBeta H K * |t - s| ^ (2 * H * K - 2) := by
  rfl

/-- For `H = 3 / 4, K = 1, t = 1, s = 2` (`H * K = 3 / 4 ∈ (1 / 2, 1)`), the expression with
`- β_{H,K}` evaluates to `-3 / 8 < 0`, whereas the true off-diagonal covariance density is
`+3 / 8`. -/
theorem wrongMixedPartial_neg :
    wrongMixedPartial (3 / 4) 1 1 2 = -(3 / 8 : ℝ) ∧ wrongMixedPartial (3 / 4) 1 1 2 < 0 := by
  have halpha : bifbmKernelAlpha (3 / 4) 1 = 0 := by
    rw [bifbmKernelAlpha_def]
    ring
  have hbeta : bifbmKernelBeta (3 / 4) 1 = 3 / 8 := by
    rw [bifbmKernelBeta_def]
    norm_num
  have hval : wrongMixedPartial (3 / 4) 1 1 2 = -(3 / 8 : ℝ) := by
    rw [wrongMixedPartial_apply, halpha, hbeta]
    norm_num
  exact ⟨hval, by linarith⟩

/-- With `- β_{H,K}`, the singular asymptotic variance `- singularKernelVar H K G` (in particular
the full expression at `K = 1`, where `α_{H,1} = 0`) is strictly negative for every compactly
supported kernel `G` whenever `0 < H < 1`, `0 < K ≤ 1`, and `1 / 2 < H * K`. -/
theorem neg_singularKernelVar_neg {H K A B : ℝ} {G : ℝ → ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (hK0 : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K) (hG : IsCompactKernel A B G) :
    -singularKernelVar H K G < 0 :=
  neg_lt_zero.mpr (hG.singularKernelVar_pos hH0 hH1 hK0 hK1 hHK)

/-- Piecewise-constant smoothing kernel of order `2` supported in `(0, 1] ⊆ [-1, 1]`. -/
noncomputable def posStepOrderTwoKernel (u : ℝ) : ℝ :=
  (27 / 2 : ℝ) * (Ioc (0 : ℝ) (1 / 9)).indicator 1 u -
    (27 / 20 : ℝ) * (Ioc (0 : ℝ) (4 / 9)).indicator 1 u +
    (1 / 10 : ℝ) * (Ioc (0 : ℝ) 1).indicator 1 u

/-- Definitional unfolding of `posStepOrderTwoKernel`. -/
theorem posStepOrderTwoKernel_def :
    posStepOrderTwoKernel = fun u : ℝ ↦
      (27 / 2 : ℝ) * (Ioc (0 : ℝ) (1 / 9)).indicator 1 u -
        (27 / 20 : ℝ) * (Ioc (0 : ℝ) (4 / 9)).indicator 1 u +
        (1 / 10 : ℝ) * (Ioc (0 : ℝ) 1).indicator 1 u := by
  rfl

/-- Evaluation lemma for `posStepOrderTwoKernel`. -/
@[simp, grind =]
theorem posStepOrderTwoKernel_apply (u : ℝ) :
    posStepOrderTwoKernel u =
      (27 / 2 : ℝ) * (Ioc (0 : ℝ) (1 / 9)).indicator 1 u -
        (27 / 20 : ℝ) * (Ioc (0 : ℝ) (4 / 9)).indicator 1 u +
        (1 / 10 : ℝ) * (Ioc (0 : ℝ) 1).indicator 1 u := by
  rfl

/-- The support of `posStepOrderTwoKernel` is contained in `(0, 1]`. -/
theorem support_posStepOrderTwoKernel_subset_Ioc :
    Function.support posStepOrderTwoKernel ⊆ Ioc 0 1 := by
  intro u hu
  by_contra hu_not
  apply hu
  have h1 : u ∉ Ioc (0 : ℝ) (1 / 9) := fun h ↦ hu_not (Ioc_subset_Ioc_right (by norm_num) h)
  have h2 : u ∉ Ioc (0 : ℝ) (4 / 9) := fun h ↦ hu_not (Ioc_subset_Ioc_right (by norm_num) h)
  rw [posStepOrderTwoKernel_apply, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
    Set.indicator_of_notMem hu_not]
  ring

private lemma integrable_pow_mul_indicator_Ioc {t : ℝ} (ht0 : 0 ≤ t) (j : ℕ) :
    Integrable (fun u : ℝ ↦ u ^ j * (Ioc (0 : ℝ) t).indicator (1 : ℝ → ℝ) u) volume ∧
      ∫ u : ℝ, u ^ j * (Ioc (0 : ℝ) t).indicator (1 : ℝ → ℝ) u =
        t ^ (j + 1) / ((j : ℝ) + 1) := by
  have heq : (fun u : ℝ ↦ u ^ j * (Ioc (0 : ℝ) t).indicator (1 : ℝ → ℝ) u) =
      (Ioc (0 : ℝ) t).indicator (fun u : ℝ ↦ u ^ j) := by
    ext u
    by_cases hu : u ∈ Ioc (0 : ℝ) t <;> simp [hu]
  rw [heq]
  refine ⟨((continuous_pow j).continuousOn.integrableOn_Icc.mono_set
    Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc, ?_⟩
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le ht0, integral_pow,
    zero_pow (Nat.succ_ne_zero j), sub_zero]

private lemma integral_pow_mul_posStepOrderTwoKernel (j : ℕ) :
    ∫ u : ℝ, u ^ j * posStepOrderTwoKernel u =
      (27 / 2 : ℝ) * ((1 / 9 : ℝ) ^ (j + 1) / ((j : ℝ) + 1)) -
        (27 / 20 : ℝ) * ((4 / 9 : ℝ) ^ (j + 1) / ((j : ℝ) + 1)) +
        (1 / 10 : ℝ) * ((1 : ℝ) ^ (j + 1) / ((j : ℝ) + 1)) := by
  obtain ⟨hi1, hv1⟩ := integrable_pow_mul_indicator_Ioc (by norm_num : (0 : ℝ) ≤ 1 / 9) j
  obtain ⟨hi2, hv2⟩ := integrable_pow_mul_indicator_Ioc (by norm_num : (0 : ℝ) ≤ 4 / 9) j
  obtain ⟨hi3, hv3⟩ := integrable_pow_mul_indicator_Ioc zero_le_one j
  have h12 : Integrable (fun u : ℝ ↦
      (27 / 2 : ℝ) * (u ^ j * (Ioc (0 : ℝ) (1 / 9)).indicator 1 u) -
        (27 / 20 : ℝ) * (u ^ j * (Ioc (0 : ℝ) (4 / 9)).indicator 1 u)) volume :=
    (hi1.const_mul _).sub (hi2.const_mul _)
  have hfun : (fun u : ℝ ↦ u ^ j * posStepOrderTwoKernel u) = fun u : ℝ ↦
      ((27 / 2 : ℝ) * (u ^ j * (Ioc (0 : ℝ) (1 / 9)).indicator 1 u) -
        (27 / 20 : ℝ) * (u ^ j * (Ioc (0 : ℝ) (4 / 9)).indicator 1 u)) +
        (1 / 10 : ℝ) * (u ^ j * (Ioc (0 : ℝ) 1).indicator 1 u) := by
    ext u
    rw [posStepOrderTwoKernel_apply]
    ring
  rw [hfun, integral_add h12 (hi3.const_mul _), integral_sub (hi1.const_mul _) (hi2.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, hv1, hv2, hv3]

/-- `posStepOrderTwoKernel` is an order-`2` compactly supported smoothing kernel on `[-1, 1]`. -/
theorem isOrderKernel_two_posStepOrderTwoKernel :
    IsOrderKernel 2 (-1) 1 posStepOrderTwoKernel := by
  rw [isOrderKernel_iff, isCompactKernel_iff]
  have hmeas : Measurable posStepOrderTwoKernel := by
    rw [posStepOrderTwoKernel_def]
    exact ((measurable_const.mul (measurable_const.indicator measurableSet_Ioc)).sub
      (measurable_const.mul (measurable_const.indicator measurableSet_Ioc))).add
      (measurable_const.mul (measurable_const.indicator measurableSet_Ioc))
  have hbdd : ∃ M, ∀ u : ℝ, |posStepOrderTwoKernel u| ≤ M := by
    refine ⟨15, fun u ↦ ?_⟩
    have hind (r : ℝ) : |(Ioc (0 : ℝ) r).indicator (1 : ℝ → ℝ) u| ≤ 1 := by
      by_cases hu : u ∈ Ioc (0 : ℝ) r <;> simp [hu]
    rw [posStepOrderTwoKernel_apply]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add ((abs_sub _ _).trans ?_) ?_).trans (by norm_num : (27 / 2 : ℝ) * 1 +
      (27 / 20 : ℝ) * 1 + (1 / 10 : ℝ) * 1 ≤ 15)
    · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 27 / 2),
        abs_of_pos (by norm_num : (0 : ℝ) < 27 / 20)]
      gcongr <;> exact hind _
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
      exact mul_le_mul_of_nonneg_left (hind 1) (by norm_num)
  have hsupp_Icc : Function.support posStepOrderTwoKernel ⊆ Icc (-1) 1 :=
    support_posStepOrderTwoKernel_subset_Ioc.trans
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left (by norm_num)))
  have hnorm : ∫ u in (-1 : ℝ)..1, posStepOrderTwoKernel u = 1 := by
    have hsupp_0 : ∀ u, u ∉ Ioc (-1 : ℝ) 1 → posStepOrderTwoKernel u = 0 := fun u hu ↦
      Function.notMem_support.mp fun hs ↦
        hu (Ioc_subset_Ioc_left (by norm_num) (support_posStepOrderTwoKernel_subset_Ioc hs))
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_0]
    have h0 := integral_pow_mul_posStepOrderTwoKernel 0
    simp only [pow_zero, one_mul, Nat.cast_zero] at h0
    rw [h0]
    norm_num
  refine ⟨⟨by norm_num, by norm_num, hmeas, hbdd, hsupp_Icc, hnorm⟩, fun j hj ↦ ?_⟩
  have hj_cases : j = 1 ∨ j = 2 := by
    have hm := Finset.mem_Icc.mp hj
    omega
  rw [integral_pow_mul_posStepOrderTwoKernel j]
  rcases hj_cases with rfl | rfl <;> norm_num

private noncomputable def posKernelNodes : Fin 3 → ℝ := ![1 / 9, 4 / 9, 1]

private noncomputable def posKernelWeights : Fin 3 → ℝ := ![27 / 2, -27 / 20, 1 / 10]

private lemma posKernelNodes_nonneg (i : Fin 3) : 0 ≤ posKernelNodes i := by
  rcases i with ⟨_ | _ | _ | k, hk⟩ <;> [norm_num [posKernelNodes];
    norm_num [posKernelNodes]; norm_num [posKernelNodes]; omega]

private lemma posKernelNodes_le_one (i : Fin 3) : posKernelNodes i ≤ 1 := by
  rcases i with ⟨_ | _ | _ | k, hk⟩ <;> [norm_num [posKernelNodes];
    norm_num [posKernelNodes]; norm_num [posKernelNodes]; omega]

private lemma integrable_indicator_Ioc_mul_bifbmSecondDerivKernel {H K s r : ℝ}
    (hH : 0 < H) (hK : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Integrable (fun p : ℝ × ℝ ↦
      (Ioc (0 : ℝ) s).indicator 1 p.1 * (Ioc (0 : ℝ) r).indicator 1 p.2 *
        bifbmSecondDerivKernel H K p.1 p.2) volume ∧
      ∫ p : ℝ × ℝ,
          (Ioc (0 : ℝ) s).indicator 1 p.1 * (Ioc (0 : ℝ) r).indicator 1 p.2 *
            bifbmSecondDerivKernel H K p.1 p.2 =
        bifbmCov H K s.toNNReal r.toNNReal := by
  have heq : (fun p : ℝ × ℝ ↦
      (Ioc (0 : ℝ) s).indicator (1 : ℝ → ℝ) p.1 * (Ioc (0 : ℝ) r).indicator (1 : ℝ → ℝ) p.2 *
        bifbmSecondDerivKernel H K p.1 p.2) =
      ((Ioc (0 : ℝ) s) ×ˢ (Ioc (0 : ℝ) r)).indicator
        (fun p : ℝ × ℝ ↦ bifbmSecondDerivKernel H K p.1 p.2) := by
    ext p
    by_cases hp1 : p.1 ∈ Ioc (0 : ℝ) s <;> by_cases hp2 : p.2 ∈ Ioc (0 : ℝ) r <;> simp [hp1, hp2]
  have hT_fin : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  have h1_lp : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Ioc (0 : ℝ) 1)) := memLp_const 1
  have hint_unit : IntegrableOn (fun p : ℝ × ℝ ↦ bifbmSecondDerivKernel H K p.1 p.2)
      ((Ioc (0 : ℝ) 1) ×ˢ (Ioc (0 : ℝ) 1)) volume := by
    rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
    simpa only [one_mul] using
      integrable_mul_bifbmSecondDerivKernel hH hK hK1 hHK zero_le_one h1_lp h1_lp
  have hint_sr : IntegrableOn (fun p : ℝ × ℝ ↦ bifbmSecondDerivKernel H K p.1 p.2)
      ((Ioc (0 : ℝ) s) ×ˢ (Ioc (0 : ℝ) r)) volume :=
    hint_unit.mono_set (Set.prod_mono (Ioc_subset_Ioc_right hs1) (Ioc_subset_Ioc_right hr1))
  rw [heq]
  refine ⟨hint_sr.integrable_indicator (measurableSet_Ioc.prod measurableSet_Ioc), ?_⟩
  rw [integral_indicator (measurableSet_Ioc.prod measurableSet_Ioc),
    integral_Ioc_prod_bifbmSecondDerivKernel hH hK hK1 hHK hs0 hr0,
    bifbmCov_apply, Real.coe_toNNReal s hs0, Real.coe_toNNReal r hr0]

private lemma integral_posStepOrderTwoKernel_bifbmSecondDerivKernel_eq {H K : ℝ}
    (hH : 0 < H) (hK : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K) :
    ∫ p : ℝ × ℝ,
        posStepOrderTwoKernel p.1 * posStepOrderTwoKernel p.2 *
          bifbmSecondDerivKernel H K p.1 p.2 =
      ∑ i : Fin 3, ∑ j : Fin 3,
        posKernelWeights i * posKernelWeights j *
          bifbmCov H K (posKernelNodes i).toNNReal (posKernelNodes j).toNNReal := by
  have hG_sum (u : ℝ) : posStepOrderTwoKernel u =
      ∑ i : Fin 3, posKernelWeights i * (Ioc (0 : ℝ) (posKernelNodes i)).indicator 1 u := by
    rw [posStepOrderTwoKernel_apply, Fin.sum_univ_three]
    dsimp only [posKernelNodes, posKernelWeights]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hterm (i j : Fin 3) :=
    integrable_indicator_Ioc_mul_bifbmSecondDerivKernel hH hK hK1 hHK
      (posKernelNodes_nonneg i) (posKernelNodes_le_one i)
      (posKernelNodes_nonneg j) (posKernelNodes_le_one j)
  have hfun : (fun p : ℝ × ℝ ↦
      posStepOrderTwoKernel p.1 * posStepOrderTwoKernel p.2 *
        bifbmSecondDerivKernel H K p.1 p.2) =
      fun p : ℝ × ℝ ↦ ∑ i : Fin 3, ∑ j : Fin 3,
        (posKernelWeights i * posKernelWeights j) *
          ((Ioc (0 : ℝ) (posKernelNodes i)).indicator 1 p.1 *
            (Ioc (0 : ℝ) (posKernelNodes j)).indicator 1 p.2 *
            bifbmSecondDerivKernel H K p.1 p.2) := by
    ext p
    rw [hG_sum p.1, hG_sum p.2, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfun, integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ (hterm i j).1.const_mul _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ (hterm i j).1.const_mul _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, (hterm i j).2]

private lemma singularKernelVar_posStepOrderTwoKernel_eq :
    singularKernelVar (3 / 4) (4 / 5) posStepOrderTwoKernel =
      (2 : ℝ) ^ (1 / 5 : ℝ) *
        ∑ i : Fin 3, ∑ j : Fin 3,
          posKernelWeights i * posKernelWeights j *
            bifbmCov (3 / 5) 1 (posKernelNodes i).toNNReal (posKernelNodes j).toNNReal := by
  rw [singularKernelVar_def, ← integral_const_mul]
  have halpha : bifbmKernelAlpha (3 / 5) 1 = 0 := by rw [bifbmKernelAlpha_def]; ring
  have hbeta :
      bifbmKernelBeta (3 / 4) (4 / 5) = (2 : ℝ) ^ (1 / 5 : ℝ) * bifbmKernelBeta (3 / 5) 1 := by
    rw [bifbmKernelBeta_def, bifbmKernelBeta_def]
    have hpow : (2 : ℝ) ^ (-(4 / 5 : ℝ) + 1) =
        (2 : ℝ) ^ (1 / 5 : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) + 1) := by norm_num
    rw [hpow]
    ring
  have hae_ne : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ≠ p.2 := by
    simpa only [Measure.volume_eq_prod] using ae_ne_prod_volume (volume : Measure ℝ) volume
  have hcongr :
      (fun p : ℝ × ℝ ↦ bifbmKernelBeta (3 / 4) (4 / 5) *
        (posStepOrderTwoKernel p.1 * posStepOrderTwoKernel p.2 *
          |p.1 - p.2| ^ (2 * (3 / 4 : ℝ) * (4 / 5) - 2))) =ᵐ[volume]
      fun p : ℝ × ℝ ↦ (2 : ℝ) ^ (1 / 5 : ℝ) *
        (posStepOrderTwoKernel p.1 * posStepOrderTwoKernel p.2 *
          bifbmSecondDerivKernel (3 / 5) 1 p.1 p.2) := by
    filter_upwards [hae_ne] with p hne
    by_cases hp1 : 0 < p.1
    · by_cases hp2 : 0 < p.2
      · rw [bifbmSecondDerivKernel_of_pos hp1 hp2 hne, halpha, zero_mul, zero_mul, zero_add, hbeta]
        rw [show 2 * (3 / 4 : ℝ) * (4 / 5) - 2 = 2 * (3 / 5 : ℝ) * 1 - 2 by norm_num]
        ring
      · have hG2 : posStepOrderTwoKernel p.2 = 0 := Function.notMem_support.mp fun hs ↦
          hp2 (support_posStepOrderTwoKernel_subset_Ioc hs).1
        rw [hG2]
        ring
    · have hG1 : posStepOrderTwoKernel p.1 = 0 := Function.notMem_support.mp fun hs ↦
        hp1 (support_posStepOrderTwoKernel_subset_Ioc hs).1
      rw [hG1]
      ring
  rw [integral_congr_ae hcongr, integral_const_mul,
    integral_posStepOrderTwoKernel_bifbmSecondDerivKernel_eq
      (by norm_num) (by norm_num) le_rfl (by norm_num)]

private lemma rpow_three_halves_eq {q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) (h : q ^ 3 = r ^ 2) :
    q ^ (3 / 2 : ℝ) = r := by
  refine (pow_left_inj₀ (Real.rpow_nonneg hq _) hr (by norm_num : 2 ≠ 0)).mp ?_
  rw [← Real.rpow_natCast (q ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hq,
    show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast, h]

private lemma rpow_div_five_bounds (q a b : ℝ) (m : ℕ) (hq : 0 ≤ q) (hb : 0 ≤ b)
    (hlo : a ^ 5 ≤ q ^ m) (hhi : q ^ m ≤ b ^ 5) :
    a ≤ q ^ ((m : ℝ) / 5) ∧ q ^ ((m : ℝ) / 5) ≤ b := by
  have hpow : (q ^ ((m : ℝ) / 5)) ^ 5 = q ^ m := by
    rw [← Real.rpow_natCast (q ^ ((m : ℝ) / 5)) 5, ← Real.rpow_mul hq, Nat.cast_ofNat,
      div_mul_cancel₀ _ (by norm_num : (5 : ℝ) ≠ 0), Real.rpow_natCast]
  have hnn : 0 ≤ q ^ ((m : ℝ) / 5) := Real.rpow_nonneg hq _
  exact ⟨le_of_pow_le_pow_left₀ (by norm_num : 5 ≠ 0) hnn (hpow.symm ▸ hlo),
    le_of_pow_le_pow_left₀ (by norm_num : 5 ≠ 0) hb (hpow.symm ▸ hhi)⟩

/-- At `(H, K) = (3 / 4, 4 / 5)`, the full two-term covariance integral against
`posStepOrderTwoKernel` is strictly less than the singular asymptotic variance
`singularKernelVar (3 / 4) (4 / 5) posStepOrderTwoKernel`. -/
theorem integral_posStepOrderTwoKernel_bifbmSecondDerivKernel_lt_singularKernelVar :
    (∫ p : ℝ × ℝ,
        posStepOrderTwoKernel p.1 * posStepOrderTwoKernel p.2 *
          bifbmSecondDerivKernel (3 / 4) (4 / 5) p.1 p.2) <
      singularKernelVar (3 / 4) (4 / 5) posStepOrderTwoKernel := by
  let lhs : ℝ := ∫ p : ℝ × ℝ,
    posStepOrderTwoKernel p.1 * posStepOrderTwoKernel p.2 *
      bifbmSecondDerivKernel (3 / 4) (4 / 5) p.1 p.2
  let rhs : ℝ := singularKernelVar (3 / 4) (4 / 5) posStepOrderTwoKernel
  change lhs < rhs
  have hLHS : lhs = ∑ i : Fin 3, ∑ j : Fin 3,
      posKernelWeights i * posKernelWeights j *
        bifbmCov (3 / 4) (4 / 5) (posKernelNodes i).toNNReal (posKernelNodes j).toNNReal :=
    integral_posStepOrderTwoKernel_bifbmSecondDerivKernel_eq
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hRHS : rhs = (2 : ℝ) ^ (1 / 5 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
      posKernelWeights i * posKernelWeights j *
        bifbmCov (3 / 5) 1 (posKernelNodes i).toNNReal (posKernelNodes j).toNNReal :=
    singularKernelVar_posStepOrderTwoKernel_eq
  have hdiff :
      (2 : ℝ) ^ (4 / 5 : ℝ) * (lhs - rhs) =
        ∑ i : Fin 3, ∑ j : Fin 3,
          posKernelWeights i * posKernelWeights j *
            (((posKernelNodes i) ^ (3 / 2 : ℝ) + (posKernelNodes j) ^ (3 / 2 : ℝ)) ^ (4 / 5 : ℝ) -
              ((posKernelNodes i) ^ (6 / 5 : ℝ) + (posKernelNodes j) ^ (6 / 5 : ℝ))) := by
    have h2_a : (2 : ℝ) ^ (4 / 5 : ℝ) * (2 : ℝ) ^ (-(4 / 5 : ℝ)) = 1 := by
      rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
    have h2_b : (2 : ℝ) ^ (4 / 5 : ℝ) * ((2 : ℝ) ^ (1 / 5 : ℝ) * (2 : ℝ) ^ (-(1 : ℝ))) = 1 := by
      rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
      norm_num
    rw [hLHS, hRHS, mul_sub]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [bifbmCov_apply, bifbmCov_apply,
      Real.coe_toNNReal (posKernelNodes i) (posKernelNodes_nonneg i),
      Real.coe_toNNReal (posKernelNodes j) (posKernelNodes_nonneg j), Real.rpow_one,
      show (2 : ℝ) * (3 / 4 : ℝ) * (4 / 5 : ℝ) = 6 / 5 by norm_num,
      show (2 : ℝ) * (3 / 4 : ℝ) = 3 / 2 by norm_num,
      show (2 : ℝ) * (3 / 5 : ℝ) * 1 = 6 / 5 by norm_num,
      show (2 : ℝ) * (3 / 5 : ℝ) = 6 / 5 by norm_num]
    calc (2 : ℝ) ^ (4 / 5 : ℝ) * (posKernelWeights i * posKernelWeights j *
            ((2 : ℝ) ^ (-(4 / 5 : ℝ)) * (((posKernelNodes i) ^ (3 / 2 : ℝ) +
              (posKernelNodes j) ^ (3 / 2 : ℝ)) ^ (4 / 5 : ℝ) -
                |posKernelNodes j - posKernelNodes i| ^ (6 / 5 : ℝ)))) -
          (2 : ℝ) ^ (4 / 5 : ℝ) * ((2 : ℝ) ^ (1 / 5 : ℝ) * (posKernelWeights i *
            posKernelWeights j * ((2 : ℝ) ^ (-(1 : ℝ)) * ((posKernelNodes i) ^ (6 / 5 : ℝ) +
              (posKernelNodes j) ^ (6 / 5 : ℝ) -
                |posKernelNodes j - posKernelNodes i| ^ (6 / 5 : ℝ)))))
        = ((2 : ℝ) ^ (4 / 5 : ℝ) * (2 : ℝ) ^ (-(4 / 5 : ℝ))) *
            (posKernelWeights i * posKernelWeights j * (((posKernelNodes i) ^ (3 / 2 : ℝ) +
              (posKernelNodes j) ^ (3 / 2 : ℝ)) ^ (4 / 5 : ℝ) -
                |posKernelNodes j - posKernelNodes i| ^ (6 / 5 : ℝ))) -
          ((2 : ℝ) ^ (4 / 5 : ℝ) * ((2 : ℝ) ^ (1 / 5 : ℝ) * (2 : ℝ) ^ (-(1 : ℝ)))) *
            (posKernelWeights i * posKernelWeights j * ((posKernelNodes i) ^ (6 / 5 : ℝ) +
              (posKernelNodes j) ^ (6 / 5 : ℝ) -
                |posKernelNodes j - posKernelNodes i| ^ (6 / 5 : ℝ))) := by ring
      _ = posKernelWeights i * posKernelWeights j * (((posKernelNodes i) ^ (3 / 2 : ℝ) +
            (posKernelNodes j) ^ (3 / 2 : ℝ)) ^ (4 / 5 : ℝ) -
              ((posKernelNodes i) ^ (6 / 5 : ℝ) + (posKernelNodes j) ^ (6 / 5 : ℝ))) := by
          rw [h2_a, h2_b]
          ring
  have h19_32 : (1 / 9 : ℝ) ^ (3 / 2 : ℝ) = 1 / 27 :=
    rpow_three_halves_eq (by norm_num) (by norm_num) (by norm_num)
  have h49_32 : (4 / 9 : ℝ) ^ (3 / 2 : ℝ) = 8 / 27 :=
    rpow_three_halves_eq (by norm_num) (by norm_num) (by norm_num)
  have h1_32 : (1 : ℝ) ^ (3 / 2 : ℝ) = 1 := Real.one_rpow _
  have h1_65 : (1 : ℝ) ^ (6 / 5 : ℝ) = 1 := Real.one_rpow _
  have hb_2_27 := rpow_div_five_bounds (2 / 27) (12 / 100) (13 / 100) 4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb_1_3 := rpow_div_five_bounds (1 / 3) (41 / 100) (42 / 100) 4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb_28_27 := rpow_div_five_bounds (28 / 27) (102 / 100) (103 / 100) 4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb_16_27 := rpow_div_five_bounds (16 / 27) (65 / 100) (66 / 100) 4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb_35_27 := rpow_div_five_bounds (35 / 27) (123 / 100) (124 / 100) 4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb_2 := rpow_div_five_bounds 2 (174 / 100) (175 / 100) 4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb_1_9 := rpow_div_five_bounds (1 / 9) (7 / 100) (8 / 100) 6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb_4_9 := rpow_div_five_bounds (4 / 9) (37 / 100) (38 / 100) 6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at hb_2_27 hb_1_3 hb_28_27 hb_16_27 hb_35_27 hb_2 hb_1_9 hb_4_9
  have hneg : (2 : ℝ) ^ (4 / 5 : ℝ) * (lhs - rhs) < 0 := by
    rw [hdiff, Fin.sum_univ_three]
    simp_rw [Fin.sum_univ_three]
    dsimp only [posKernelNodes, posKernelWeights]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [h19_32, h49_32, h1_32, h1_65]
    norm_num
    linarith
  have hpow_pos : 0 < (2 : ℝ) ^ (4 / 5 : ℝ) := Real.rpow_pos_of_pos two_pos _
  nlinarith

/-- At `(H, K) = (3 / 4, 4 / 5)`, the full two-term covariance integral against
`posStepOrderTwoKernel` differs from `singularKernelVar (3 / 4) (4 / 5) posStepOrderTwoKernel`.
-/
theorem integral_posStepOrderTwoKernel_bifbmSecondDerivKernel_ne_singularKernelVar :
    (∫ p : ℝ × ℝ,
        posStepOrderTwoKernel p.1 * posStepOrderTwoKernel p.2 *
          bifbmSecondDerivKernel (3 / 4) (4 / 5) p.1 p.2) ≠
      singularKernelVar (3 / 4) (4 / 5) posStepOrderTwoKernel :=
  integral_posStepOrderTwoKernel_bifbmSecondDerivKernel_lt_singularKernelVar.ne

/-! ### 2. Strict instantaneous deviation bound `|X_t - x_t| < e^{L t} ε |W_t|` -/

/-- At `t = 0`, the strict inequality `|X_0 - x_0| < e^{L · 0} ε |W_0|` fails for every sample path
of the Duhamel solution `linearBifbmSDESolution`. -/
theorem not_strict_lt_exp_mul_abs_eval_zero {Ω : Type*} (x₀ ε L : ℝ) (θ : ℝ → ℝ)
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    ¬ (|linearBifbmSDESolution x₀ ε θ W 0 ω - limitingODE x₀ θ 0| <
        Real.exp (L * 0) * ε * |W (0 : ℝ).toNNReal ω|) := by
  rw [linearBifbmSDESolution_zero, limitingODE_zero, add_sub_cancel_left, mul_zero,
    Real.exp_zero, one_mul, Real.toNNReal_zero, abs_mul]
  intro hlt
  rcases le_or_gt 0 ε with hε | hε
  · rw [abs_of_nonneg hε] at hlt
    exact lt_irrefl _ hlt
  · have h1 : ε * |W 0 ω| ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hε.le (abs_nonneg _)
    have h2 : 0 ≤ |ε| * |W 0 ω| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    linarith

private noncomputable def unitWeightTheta (s : ℝ) : ℝ :=
  (2 - max 0 (min 1 s))⁻¹

private lemma unitWeightTheta_continuous_bdd :
    Continuous unitWeightTheta ∧ (∀ s : ℝ, |unitWeightTheta s| ≤ 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, unitWeightTheta s * Real.exp (∫ r in s..1, unitWeightTheta r) = 1 := by
  have hden_ge (s : ℝ) : 1 ≤ 2 - max 0 (min 1 s) := by
    have hle1 : max (0 : ℝ) (min 1 s) ≤ 1 := max_le zero_le_one (min_le_left 1 s)
    linarith
  have hcont : Continuous unitWeightTheta := by
    refine Continuous.inv₀ ?_ fun s ↦ by linarith [hden_ge s]
    exact continuous_const.sub (continuous_const.max (continuous_const.min continuous_id))
  refine ⟨hcont, fun s ↦ ?_, fun s hs ↦ ?_⟩
  · dsimp only [unitWeightTheta]
    rw [abs_inv, abs_of_pos (by linarith [hden_ge s])]
    exact inv_le_one_of_one_le₀ (hden_ge s)
  · have heq_on : EqOn unitWeightTheta (fun r : ℝ ↦ (2 - r)⁻¹) (uIcc s 1) := fun r hr ↦ by
      rw [uIcc_of_le hs.2] at hr
      have hr0 : 0 ≤ r := hs.1.trans hr.1
      simp [unitWeightTheta, min_eq_right hr.2, max_eq_right hr0]
    have hP : ∀ r ∈ uIcc s 1,
        HasDerivAt (fun u : ℝ ↦ -Real.log (2 - u)) ((2 - r)⁻¹) r := fun r hr ↦ by
      rw [uIcc_of_le hs.2] at hr
      have hpos : 0 < 2 - r := by linarith [hr.2]
      have hd : HasDerivAt (fun u : ℝ ↦ 2 - u) (-1) r :=
        ((hasDerivAt_const r (2 : ℝ)).sub (hasDerivAt_id r)).congr_deriv (by ring)
      exact ((Real.hasDerivAt_log hpos.ne').comp r hd).neg.congr_deriv (by ring)
    have hint_cont : ContinuousOn (fun r : ℝ ↦ (2 - r)⁻¹) (uIcc s 1) := by
      refine ContinuousOn.inv₀ (continuousOn_const.sub continuousOn_id) fun r hr ↦ ?_
      rw [uIcc_of_le hs.2] at hr
      linarith [hr.2]
    have hint : ∫ r in s..1, unitWeightTheta r = Real.log (2 - s) := by
      rw [intervalIntegral.integral_congr heq_on,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hP hint_cont.intervalIntegrable]
      norm_num
    have hs_eq : unitWeightTheta s = (2 - s)⁻¹ := by
      simp [unitWeightTheta, min_eq_right hs.2, max_eq_right hs.1]
    have hs_pos : 0 < 2 - s := by linarith [hs.2]
    rw [hint, hs_eq, Real.exp_log hs_pos, inv_mul_cancel₀ hs_pos.ne']

private lemma integral_bifbmCov_three_quarters_one :
    (∫ s in (0 : ℝ)..1, bifbmCov (3 / 4) 1 1 s.toNNReal) = 1 / 2 ∧
      ∫ s in (0 : ℝ)..1, bifbmCov (3 / 4) 1 (1 / 2 : ℝ≥0) s.toNNReal =
        (1 + (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ (3 / 2 : ℝ)) / 5 := by
  have hcov_eq (t : ℝ≥0) :
      EqOn (fun s : ℝ ↦ bifbmCov (3 / 4) 1 t s.toNNReal)
        (fun s : ℝ ↦ (1 / 2 : ℝ) * ((t : ℝ) ^ (3 / 2 : ℝ) + s ^ (3 / 2 : ℝ) -
          |s - (t : ℝ)| ^ (3 / 2 : ℝ))) (uIcc 0 1) := fun s hs ↦ by
    rw [uIcc_of_le zero_le_one] at hs
    dsimp only
    rw [bifbmCov_apply, Real.coe_toNNReal s hs.1]
    norm_num
  have hint_pow (a b : ℝ) (hab : 0 ≤ a) (hle : a ≤ b) :
      ∫ u in a..b, u ^ (3 / 2 : ℝ) = (2 / 5 : ℝ) * (b ^ (5 / 2 : ℝ) - a ^ (5 / 2 : ℝ)) := by
    have hP : ∀ u ∈ uIcc a b,
        HasDerivAt (fun r : ℝ ↦ (2 / 5 : ℝ) * r ^ (5 / 2 : ℝ)) (u ^ (3 / 2 : ℝ)) u :=
      fun u hu ↦ by
        rw [uIcc_of_le hle] at hu
        have _hu0 : 0 ≤ u := hab.trans hu.1
        have hd := (Real.hasDerivAt_rpow_const (p := (5 / 2 : ℝ))
          (Or.inr (by norm_num : (1 : ℝ) ≤ 5 / 2)) (x := u)).const_mul (2 / 5 : ℝ)
        exact hd.congr_deriv (by norm_num; ring)
    have hc : ContinuousOn (fun u : ℝ ↦ u ^ (3 / 2 : ℝ)) (uIcc a b) :=
      (Real.continuous_rpow_const (by norm_num)).continuousOn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP hc.intervalIntegrable]
    ring
  refine ⟨?_, ?_⟩
  · rw [intervalIntegral.integral_congr (hcov_eq 1)]
    have heq1 :
        EqOn (fun s : ℝ ↦ (1 / 2 : ℝ) * (((1 : ℝ≥0) : ℝ) ^ (3 / 2 : ℝ) + s ^ (3 / 2 : ℝ) -
            |s - ((1 : ℝ≥0) : ℝ)| ^ (3 / 2 : ℝ)))
          (fun s : ℝ ↦ (1 / 2 : ℝ) * (1 + s ^ (3 / 2 : ℝ) - (1 - s) ^ (3 / 2 : ℝ)))
          (uIcc 0 1) := fun s hs ↦ by
      rw [uIcc_of_le zero_le_one] at hs
      dsimp only
      rw [NNReal.coe_one, Real.one_rpow, abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub]
    rw [intervalIntegral.integral_congr heq1, intervalIntegral.integral_const_mul]
    have hc1 : IntervalIntegrable (fun s : ℝ ↦ 1 + s ^ (3 / 2 : ℝ)) volume 0 1 :=
      (continuous_const.add (Real.continuous_rpow_const (by norm_num))).intervalIntegrable 0 1
    have hc2 : IntervalIntegrable (fun s : ℝ ↦ (1 - s) ^ (3 / 2 : ℝ)) volume 0 1 :=
      ((continuous_const.sub continuous_id).rpow_const
        fun _ ↦ Or.inr (by norm_num)).intervalIntegrable 0 1
    have hc3 : IntervalIntegrable (fun s : ℝ ↦ s ^ (3 / 2 : ℝ)) volume 0 1 :=
      (Real.continuous_rpow_const (by norm_num)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub hc1 hc2,
      intervalIntegral.integral_add intervalIntegrable_const hc3,
      intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (3 / 2 : ℝ)) 1]
    norm_num
  · rw [intervalIntegral.integral_congr (hcov_eq (1 / 2 : ℝ≥0))]
    have hcoe_half : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    simp_rw [hcoe_half]
    have hint_full :
        IntervalIntegrable
          (fun s : ℝ ↦ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (3 / 2 : ℝ) + s ^ (3 / 2 : ℝ) -
            |s - 1 / 2| ^ (3 / 2 : ℝ))) volume 0 1 := by
      refine Continuous.intervalIntegrable (μ := volume) ?_ 0 1
      exact continuous_const.mul
        ((continuous_const.add (Real.continuous_rpow_const (by norm_num))).sub
          ((continuous_id.sub continuous_const).abs.rpow_const fun _ ↦ Or.inr (by norm_num)))
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (a := (0 : ℝ)) (b := 1 / 2) (c := 1)
      (hint_full.mono_set (by
        rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
        exact Icc_subset_Icc_right (by norm_num)))
      (hint_full.mono_set (by
        rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
        exact Icc_subset_Icc_left (by norm_num)))
    rw [← hsplit]
    have hleft :
        (∫ s in (0 : ℝ)..(1 / 2),
            (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (3 / 2 : ℝ) + s ^ (3 / 2 : ℝ) -
              |s - 1 / 2| ^ (3 / 2 : ℝ))) =
          (1 / 2 : ℝ) * ((1 / 2) * (1 / 2 : ℝ) ^ (3 / 2 : ℝ)) := by
      have hcongr :
          EqOn (fun s : ℝ ↦ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (3 / 2 : ℝ) + s ^ (3 / 2 : ℝ) -
              |s - 1 / 2| ^ (3 / 2 : ℝ)))
            (fun s : ℝ ↦ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (3 / 2 : ℝ) + s ^ (3 / 2 : ℝ) -
              (1 / 2 - s) ^ (3 / 2 : ℝ))) (uIcc 0 (1 / 2)) := fun s hs ↦ by
        rw [uIcc_of_le (by norm_num)] at hs
        dsimp only
        rw [abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub]
      have h1 : IntervalIntegrable (fun s : ℝ ↦ (1 / 2 : ℝ) ^ (3 / 2 : ℝ) + s ^ (3 / 2 : ℝ))
          volume 0 (1 / 2) :=
        (continuous_const.add
          (Real.continuous_rpow_const (by norm_num))).intervalIntegrable 0 (1 / 2)
      have h2 : IntervalIntegrable (fun s : ℝ ↦ (1 / 2 - s) ^ (3 / 2 : ℝ)) volume 0 (1 / 2) :=
        ((continuous_const.sub continuous_id).rpow_const
          fun _ ↦ Or.inr (by norm_num)).intervalIntegrable 0 (1 / 2)
      have h3 : IntervalIntegrable (fun s : ℝ ↦ s ^ (3 / 2 : ℝ)) volume 0 (1 / 2) :=
        (Real.continuous_rpow_const (by norm_num)).intervalIntegrable 0 (1 / 2)
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub h1 h2,
        intervalIntegral.integral_add intervalIntegrable_const h3,
        intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (3 / 2 : ℝ)) (1 / 2)]
      norm_num
    have hright :
        (∫ s in (1 / 2 : ℝ)..1,
            (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (3 / 2 : ℝ) + s ^ (3 / 2 : ℝ) -
              |s - 1 / 2| ^ (3 / 2 : ℝ))) =
          (1 / 2 : ℝ) * ((1 / 2) * (1 / 2 : ℝ) ^ (3 / 2 : ℝ) +
            (2 / 5 : ℝ) * (1 - (1 / 2 : ℝ) ^ (5 / 2 : ℝ)) -
            (2 / 5 : ℝ) * (1 / 2 : ℝ) ^ (5 / 2 : ℝ)) := by
      have hcongr :
          EqOn (fun s : ℝ ↦ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (3 / 2 : ℝ) + s ^ (3 / 2 : ℝ) -
              |s - 1 / 2| ^ (3 / 2 : ℝ)))
            (fun s : ℝ ↦ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (3 / 2 : ℝ) + s ^ (3 / 2 : ℝ) -
              (s - 1 / 2) ^ (3 / 2 : ℝ))) (uIcc (1 / 2) 1) := fun s hs ↦ by
        rw [uIcc_of_le (by norm_num)] at hs
        dsimp only
        rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
      have h1 : IntervalIntegrable (fun s : ℝ ↦ (1 / 2 : ℝ) ^ (3 / 2 : ℝ) + s ^ (3 / 2 : ℝ))
          volume (1 / 2) 1 :=
        (continuous_const.add
          (Real.continuous_rpow_const (by norm_num))).intervalIntegrable (1 / 2) 1
      have h2 : IntervalIntegrable (fun s : ℝ ↦ (s - 1 / 2) ^ (3 / 2 : ℝ)) volume (1 / 2) 1 :=
        ((continuous_id.sub continuous_const).rpow_const
          fun _ ↦ Or.inr (by norm_num)).intervalIntegrable (1 / 2) 1
      have h3 : IntervalIntegrable (fun s : ℝ ↦ s ^ (3 / 2 : ℝ)) volume (1 / 2) 1 :=
        (Real.continuous_rpow_const (by norm_num)).intervalIntegrable (1 / 2) 1
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub h1 h2,
        intervalIntegral.integral_add intervalIntegrable_const h3,
        intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ (3 / 2 : ℝ)) (1 / 2),
        hint_pow (1 / 2) 1 (by norm_num) (by norm_num),
        show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
        show (1 / 2 : ℝ) - 1 / 2 = 0 by norm_num,
        hint_pow 0 (1 / 2) le_rfl (by norm_num)]
      norm_num
    have hpow52 : (1 / 2 : ℝ) ^ (5 / 2 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (3 / 2 : ℝ) := by
      rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one]
    rw [hleft, hright, hpow52]
    ring

private lemma gaussianReal_Ioo_pos {v : ℝ≥0} (hv : v ≠ 0) {a b : ℝ} (hab : a < b) :
    0 < gaussianReal 0 v (Ioo a b) := by
  rw [gaussianReal_apply 0 hv, lintegral_pos_iff_support (measurable_gaussianPDF 0 v)]
  have hsupp : Function.support (gaussianPDF 0 v) = univ := by
    ext x
    simp [gaussianPDF_def, gaussianPDFReal_pos 0 v x hv]
  rw [hsupp, Measure.restrict_apply_univ, Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)

private lemma gaussianReal_Ioi_pos {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ) :
    0 < gaussianReal 0 v (Ioi a) :=
  lt_of_lt_of_le (gaussianReal_Ioo_pos hv (lt_add_one a))
    (measure_mono Ioo_subset_Ioi_self)

/-- For `H = 3 / 4, K = 1` (`H * K = 3 / 4 ∈ (1 / 2, 1)`), `x₀ = 0, ε = 1, L = 1, T = 1`, there
exists a continuous `1`-bounded multiplier `θ : ℝ → ℝ` (`|θ| ≤ 1`) such that the event
`{ω | e^1 * |W_1(ω)| < |X_1(ω) - x_1|}` has strictly positive probability under the canonical
bifractional Brownian motion law, refuting the unrepaired instantaneous deviation bound
`|X_t - x_t| < e^{L t} ε |W_t|` under all standing assumptions. -/
theorem measure_pos_exp_mul_abs_eval_lt_abs_sub :
    ∃ (P : Measure (ℝ≥0 → ℝ)) (_ : IsProbabilityMeasure P)
      (W : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ) (θ : ℝ → ℝ),
      Continuous θ ∧ (∀ s : ℝ, |θ s| ≤ 1) ∧
      IsBifractionalBrownianMotion (3 / 4) 1 W P ∧
      IsLinearBifbmSDESolution 0 1 1 θ W P (linearBifbmSDESolution 0 1 θ W) ∧
      0 < P {ω | Real.exp (1 * 1) * 1 * |W (1 : ℝ).toNNReal ω| <
        |linearBifbmSDESolution 0 1 θ W 1 ω - limitingODE 0 θ 1|} := by
  obtain ⟨hθ_cont, hθ_bdd, hθ_unit⟩ := unitWeightTheta_continuous_bdd
  obtain ⟨P, hP, W, hW, hW_cont, _⟩ := exists_continuous_isBifractionalBrownianMotion
    (H := 3 / 4) (K := 1) (by norm_num) (by norm_num) (by norm_num) le_rfl
  have hX_sol : IsLinearBifbmSDESolution 0 1 1 unitWeightTheta W P
      (linearBifbmSDESolution 0 1 unitWeightTheta W) :=
    isLinearBifbmSDESolution_linearBifbmSDESolution zero_le_one hθ_cont.aestronglyMeasurable
      (fun s _ ↦ hθ_bdd s) hW
  refine ⟨P, hP, W, unitWeightTheta, hθ_cont, hθ_bdd, hW, hX_sol, ?_⟩
  let Ω := ℝ≥0 → ℝ
  let Y : Ω → ℝ := fun ω ↦ ∫ s in (0 : ℝ)..1, W s.toNNReal ω
  let Z : Ω → ℝ := Y - fun ω ↦ (1 / 2 : ℝ) * W 1 ω
  let S : ℕ → Ω → ℝ := fun n ω ↦
    ∑ k ∈ Finset.range (2 ^ n),
      (∫ _ in dyadicNode 1 n k..dyadicNode 1 n (k + 1), (1 : ℝ)) *
        W (dyadicNode 1 n k).toNNReal ω
  let M_sup : Ω → ℝ := fun ω ↦ sSup ((fun t : ℝ≥0 ↦ |W t ω|) '' Icc 0 1)
  have hS_meas (n : ℕ) : AEStronglyMeasurable (S n) P :=
    Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
      ((hW.aemeasurable _).aestronglyMeasurable.const_mul _)
  have hS_tend (ω : Ω) : Tendsto (fun n ↦ S n ω) atTop (𝓝 (Y ω)) := by
    have ht := tendsto_dyadicRiemannSum zero_le_one (intervalIntegrable_const (c := (1 : ℝ)))
      (fun _ _ ↦ by norm_num : ∀ s ∈ Icc (0 : ℝ) 1, |(1 : ℝ)| ≤ 1)
      ((hW_cont ω).comp continuous_real_toNNReal).continuousOn
    simpa only [Function.comp_apply, one_mul] using ht
  have hW1_le_M (ω : Ω) : |W 1 ω| ≤ M_sup ω := by
    have hbdd_W : BddAbove ((fun t : ℝ≥0 ↦ |W t ω|) '' Icc 0 1) :=
      (isCompact_Icc.image_of_continuousOn (hW_cont ω).abs.continuousOn).bddAbove
    exact le_csSup hbdd_W ⟨1, right_mem_Icc.mpr zero_le_one, rfl⟩
  have hS_abs (n : ℕ) (ω : Ω) : |S n ω| ≤ M_sup ω := by
    have hbdd_W : BddAbove ((fun t : ℝ≥0 ↦ |W t ω|) '' Icc 0 1) :=
      (isCompact_Icc.image_of_continuousOn (hW_cont ω).abs.continuousOn).bddAbove
    calc |S n ω|
        ≤ ∑ k ∈ Finset.range (2 ^ n),
            |(∫ _ in dyadicNode 1 n k..dyadicNode 1 n (k + 1), (1 : ℝ)) *
              W (dyadicNode 1 n k).toNNReal ω| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (2 ^ n),
            (∫ _ in dyadicNode 1 n k..dyadicNode 1 n (k + 1), (1 : ℝ)) * M_sup ω := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk' : k < 2 ^ n := Finset.mem_range.mp hk
          have hle := dyadicNode_mono zero_le_one n k.le_succ
          have hk_mem := dyadicNode_mem_Icc zero_le_one n hk'.le
          have hW_le : |W (dyadicNode 1 n k).toNNReal ω| ≤ M_sup ω :=
            le_csSup hbdd_W ⟨(dyadicNode 1 n k).toNNReal,
              ⟨bot_le, Real.toNNReal_le_iff_le_coe.mpr hk_mem.2⟩, rfl⟩
          have hint_nn : 0 ≤ ∫ _ in dyadicNode 1 n k..dyadicNode 1 n (k + 1), (1 : ℝ) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
            exact sub_nonneg.mpr hle
          rw [abs_mul, abs_of_nonneg hint_nn]
          exact mul_le_mul_of_nonneg_left hW_le hint_nn
      _ = (∑ k ∈ Finset.range (2 ^ n),
            ∫ _ in dyadicNode 1 n k..dyadicNode 1 n (k + 1), (1 : ℝ)) * M_sup ω :=
          (Finset.sum_mul _ _ _).symm
      _ = M_sup ω := by
          have hsum := intervalIntegral.sum_integral_adjacent_intervals (n := 2 ^ n) fun k _ ↦
            intervalIntegrable_const (μ := volume) (a := dyadicNode 1 n k)
              (b := dyadicNode 1 n (k + 1)) (c := (1 : ℝ))
          rw [dyadicNode_zero, dyadicNode_two_pow, intervalIntegral.integral_const,
            smul_eq_mul] at hsum
          rw [hsum]
          ring
  have hM_memLp : MemLp M_sup 2 P :=
    (memLp_two_iff_integrable_sq (hW.aestronglyMeasurable_sSup_abs_Icc 1)).mpr
      (hW.integrable_sSup_abs_Icc_sq (by norm_num) (by norm_num) le_rfl (by norm_num) 1)
  have hY_meas : AEMeasurable Y P :=
    aemeasurable_of_tendsto_metrizable_ae atTop (fun n ↦ (hS_meas n).aemeasurable)
      (.of_forall hS_tend)
  have hY_abs (ω : Ω) : |Y ω| ≤ M_sup ω :=
    le_of_tendsto (continuous_abs.tendsto (Y ω) |>.comp (hS_tend ω))
      (.of_forall fun n ↦ hS_abs n ω)
  have hWY_gauss : HasGaussianLaw (fun ω ↦ (W 1 ω, Y ω)) P := by
    let Sn : ℕ → Ω → ℝ × ℝ := fun n ω ↦ (W 1 ω, S n ω)
    have hSn_gauss (n : ℕ) : HasGaussianLaw (Sn n) P := by
      let J : Finset ℝ≥0 :=
        insert 1 ((Finset.range (2 ^ n)).image fun k ↦ (dyadicNode 1 n k).toNNReal)
      have h1_mem : (1 : ℝ≥0) ∈ J := Finset.mem_insert_self 1 _
      have hk_mem (k : {k // k ∈ Finset.range (2 ^ n)}) :
          (dyadicNode 1 n k.1).toNNReal ∈ J :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ k.2)
      let L_J : (J → ℝ) →L[ℝ] ℝ × ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J ↦ ℝ) ⟨1, h1_mem⟩).prod
          (∑ k ∈ (Finset.range (2 ^ n)).attach,
            (∫ _ in dyadicNode 1 n k.1..dyadicNode 1 n (k.1 + 1), (1 : ℝ)) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J ↦ ℝ)
                ⟨(dyadicNode 1 n k.1).toNNReal, hk_mem k⟩)
      refine ((hW.isGaussianProcess.hasGaussianLaw J).map_fun L_J).congr (.of_forall fun ω ↦ ?_)
      dsimp only [Sn, S, L_J]
      ext
      · simp
      · simp only [ContinuousLinearMap.prod_apply, sum_apply, smul_apply,
          ContinuousLinearMap.proj_apply, Finset.restrict_def, smul_eq_mul]
        exact Finset.sum_attach (Finset.range (2 ^ n)) fun k ↦
          (∫ _ in dyadicNode 1 n k..dyadicNode 1 n (k + 1), (1 : ℝ)) *
            W (dyadicNode 1 n k).toNNReal ω
    have hWY_meas : AEMeasurable (fun ω ↦ (W 1 ω, Y ω)) P :=
      (hW.aemeasurable 1).prodMk hY_meas
    rw [hasGaussianLaw_iff_charFunDual_map_eq hWY_meas]
    intro L
    have hpt (ω : Ω) : Tendsto (fun n ↦ L (Sn n ω)) atTop (𝓝 (L (W 1 ω, Y ω))) :=
      L.continuous.tendsto (W 1 ω, Y ω) |>.comp (tendsto_const_nhds.prodMk_nhds (hS_tend ω))
    have hSn_norm (n : ℕ) (ω : Ω) : ‖Sn n ω‖ ≤ M_sup ω := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_le (hW1_le_M ω) (hS_abs n ω)
    have hWY_norm (ω : Ω) : ‖(W 1 ω, Y ω)‖ ≤ M_sup ω := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_le (hW1_le_M ω) (hY_abs ω)
    have hL_Sn_meas (n : ℕ) : AEStronglyMeasurable (fun ω ↦ L (Sn n ω)) P :=
      (L.measurable.comp_aemeasurable (hSn_gauss n).aemeasurable).aestronglyMeasurable
    have hL_WY_meas : AEStronglyMeasurable (fun ω ↦ L (W 1 ω, Y ω)) P :=
      (L.measurable.comp_aemeasurable hWY_meas).aestronglyMeasurable
    have hL_Sn_abs (n : ℕ) (ω : Ω) : ‖L (Sn n ω)‖ ≤ ‖L‖ * M_sup ω :=
      (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hSn_norm n ω) (norm_nonneg L))
    have hL_WY_memLp : MemLp (fun ω ↦ L (W 1 ω, Y ω)) 2 P := by
      refine (memLp_two_iff_integrable_sq hL_WY_meas).mpr ?_
      refine ((hM_memLp.integrable_sq).const_mul (‖L‖ ^ 2)).mono'
        (hL_WY_meas.pow 2) (.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow]
      have hle : |L (W 1 ω, Y ω)| ≤ ‖L‖ * M_sup ω := by
        rw [← Real.norm_eq_abs]
        exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hWY_norm ω) (norm_nonneg L))
      exact sq_le_sq.mpr (by rwa [abs_of_nonneg (mul_nonneg (norm_nonneg L)
        ((abs_nonneg _).trans (hW1_le_M ω)))])
    have hchar_tend :
        Tendsto (fun n ↦ charFunDual (P.map (Sn n)) L) atTop
          (𝓝 (charFunDual (P.map (fun ω ↦ (W 1 ω, Y ω))) L)) := by
      have hc_Sn (n : ℕ) :
          charFunDual (P.map (Sn n)) L =
            ∫ ω, Complex.exp ((L (Sn n ω) : ℂ) * Complex.I) ∂P := by
        rw [charFunDual_apply, integral_map (hSn_gauss n).aemeasurable (by fun_prop)]
      have hc_WY :
          charFunDual (P.map (fun ω ↦ (W 1 ω, Y ω))) L =
            ∫ ω, Complex.exp ((L (W 1 ω, Y ω) : ℂ) * Complex.I) ∂P := by
        rw [charFunDual_apply, integral_map hWY_meas (by fun_prop)]
      simp_rw [hc_Sn, hc_WY]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (Complex.continuous_exp.comp
          (Complex.continuous_ofReal.mul continuous_const)).aestronglyMeasurable.comp_aemeasurable
            (L.measurable.comp_aemeasurable (hSn_gauss n).aemeasurable))
        (integrable_const 1)
        (fun _ ↦ .of_forall fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I])
        (.of_forall fun ω ↦
          (Complex.continuous_exp.comp
            (Complex.continuous_ofReal.mul continuous_const)).continuousAt.tendsto.comp (hpt ω))
    have hmean_tend :
        Tendsto (fun n ↦ ∫ ω, (L ∘ Sn n) ω ∂P) atTop
          (𝓝 (∫ ω, (L ∘ fun ω ↦ (W 1 ω, Y ω)) ω ∂P)) :=
      tendsto_integral_of_dominated_convergence (fun ω ↦ ‖L‖ * M_sup ω) hL_Sn_meas
        ((hM_memLp.integrable one_le_two).const_mul ‖L‖)
        (fun n ↦ .of_forall (hL_Sn_abs n)) (.of_forall hpt)
    have hsq_tend :
        Tendsto (fun n ↦ ∫ ω, (L (Sn n ω)) ^ 2 ∂P) atTop
          (𝓝 (∫ ω, (L (W 1 ω, Y ω)) ^ 2 ∂P)) :=
      tendsto_integral_of_dominated_convergence (fun ω ↦ ‖L‖ ^ 2 * M_sup ω ^ 2)
        (fun n ↦ (hL_Sn_meas n).pow 2) ((hM_memLp.integrable_sq).const_mul (‖L‖ ^ 2))
        (fun n ↦ .of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow]
          have hle := hL_Sn_abs n ω
          rw [Real.norm_eq_abs] at hle
          exact sq_le_sq.mpr (by rwa [abs_of_nonneg (mul_nonneg (norm_nonneg L)
            ((abs_nonneg _).trans (hW1_le_M ω)))]))
        (.of_forall fun ω ↦ (hpt ω).pow 2)
    have hvar_tend :
        Tendsto (fun n ↦ Var[L ∘ Sn n; P]) atTop (𝓝 Var[L ∘ fun ω ↦ (W 1 ω, Y ω); P]) := by
      have hv_n (n : ℕ) : Var[L ∘ Sn n; P] =
          (∫ ω, (L (Sn n ω)) ^ 2 ∂P) - (∫ ω, (L ∘ Sn n) ω ∂P) ^ 2 := by
        simpa [Function.comp_def] using
          variance_eq_sub ((hSn_gauss n).memLp_two.continuousLinearMap_comp L)
      have hv_lim : Var[L ∘ fun ω ↦ (W 1 ω, Y ω); P] =
          (∫ ω, (L (W 1 ω, Y ω)) ^ 2 ∂P) - (∫ ω, (L ∘ fun ω ↦ (W 1 ω, Y ω)) ω ∂P) ^ 2 := by
        simpa [Function.comp_def] using variance_eq_sub hL_WY_memLp
      simp_rw [hv_n, hv_lim]
      exact hsq_tend.sub (hmean_tend.pow 2)
    have hc1 :
        Tendsto (fun n ↦ ((∫ ω, (L ∘ Sn n) ω ∂P : ℝ) : ℂ)) atTop
          (𝓝 ((∫ ω, (L ∘ fun ω ↦ (W 1 ω, Y ω)) ω ∂P : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp hmean_tend
    have hc2 :
        Tendsto (fun n ↦ (Var[L ∘ Sn n; P] : ℂ)) atTop
          (𝓝 (Var[L ∘ fun ω ↦ (W 1 ω, Y ω); P] : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp hvar_tend
    have hrhs_tend :
        Tendsto
          (fun n ↦
            Complex.exp (((∫ ω, (L ∘ Sn n) ω ∂P : ℝ) : ℂ) * Complex.I -
              (Var[L ∘ Sn n; P] : ℂ) / 2))
          atTop
          (𝓝 (Complex.exp (((∫ ω, (L ∘ fun ω ↦ (W 1 ω, Y ω)) ω ∂P : ℝ) : ℂ) * Complex.I -
            (Var[L ∘ fun ω ↦ (W 1 ω, Y ω); P] : ℂ) / 2))) :=
      (Complex.continuous_exp.tendsto _).comp ((hc1.mul_const Complex.I).sub (hc2.div_const 2))
    exact tendsto_nhds_unique hchar_tend
      (hrhs_tend.congr fun n ↦ ((hSn_gauss n).charFunDual_map_eq L).symm)
  let L_orth : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ) -
        (1 / 2 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ))
  have hWZ_gauss : HasGaussianLaw (fun ω ↦ (W 1 ω, Z ω)) P := by
    refine (hWY_gauss.map_fun L_orth).congr (.of_forall fun ω ↦ ?_)
    dsimp only [L_orth, Z, Pi.sub_apply]
    ext <;> simp
  have hW1_law : HasLaw (W 1) (gaussianReal 0 1) P := by
    simpa using hW.hasLaw_eval (by norm_num) one_ne_zero 1
  have hY_gauss : HasGaussianLaw Y P := hWY_gauss.snd
  have hZ_gauss : HasGaussianLaw Z P := hWZ_gauss.snd
  have hY_mean : ∫ ω, Y ω ∂P = 0 := by
    have ht := tendsto_integral_of_dominated_convergence M_sup hS_meas
      (hM_memLp.integrable one_le_two)
      (fun n ↦ .of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hS_abs n ω)
      (.of_forall hS_tend)
    have hSn0 (n : ℕ) : ∫ ω, S n ω ∂P = 0 := by
      dsimp only [S]
      rw [integral_finsetSum _ fun k _ ↦ (hW.integrable_eval _).const_mul _]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [integral_const_mul, hW.integral_eval, mul_zero]
    exact tendsto_nhds_unique (ht.congr fun n ↦ hSn0 n) tendsto_const_nhds
  have hZ_mean : ∫ ω, Z ω ∂P = 0 := by
    dsimp only [Z, Pi.sub_apply]
    rw [integral_sub hY_gauss.integrable ((hW.integrable_eval 1).const_mul _), hY_mean,
      integral_const_mul, hW.integral_eval, mul_zero, sub_zero]
  have hcov_W_Y (t : ℝ≥0) :
      cov[W t, Y; P] = ∫ s in (0 : ℝ)..1, bifbmCov (3 / 4) 1 t s.toNNReal := by
    have hWt_L2 : MemLp (W t) 2 P := hW.memLp_two_eval t
    have hdom : Integrable (fun ω ↦ |W t ω| * M_sup ω) P :=
      hWt_L2.abs.integrable_mul hM_memLp
    have htend := tendsto_integral_of_dominated_convergence
      (fun ω ↦ |W t ω| * M_sup ω)
      (fun n ↦ (hW.aemeasurable t).aestronglyMeasurable.mul (hS_meas n)) hdom
      (fun n ↦ .of_forall fun ω ↦ by
        rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hS_abs n ω) (abs_nonneg _))
      (.of_forall fun ω ↦ tendsto_const_nhds.mul (hS_tend ω))
    have hSn_cov (n : ℕ) :
        ∫ ω, (W t * S n) ω ∂P =
          ∑ k ∈ Finset.range (2 ^ n),
            (∫ _ in dyadicNode 1 n k..dyadicNode 1 n (k + 1), (1 : ℝ)) *
              bifbmCov (3 / 4) 1 t (dyadicNode 1 n k).toNNReal := by
      have hcongr : (W t * S n) = fun ω ↦
          ∑ k ∈ Finset.range (2 ^ n),
            (∫ _ in dyadicNode 1 n k..dyadicNode 1 n (k + 1), (1 : ℝ)) *
              (W t ω * W (dyadicNode 1 n k).toNNReal ω) :=
        funext fun ω ↦ by
          dsimp only [Pi.mul_apply, S]
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      have hterm_int (k : ℕ) :
          Integrable (fun ω ↦
            (∫ _ in dyadicNode 1 n k..dyadicNode 1 n (k + 1), (1 : ℝ)) *
              (W t ω * W (dyadicNode 1 n k).toNNReal ω)) P := by
        have hprod := hWt_L2.integrable_mul (hW.memLp_two_eval (dyadicNode 1 n k).toNNReal)
        simpa only [Pi.mul_apply] using hprod.const_mul _
      rw [hcongr, integral_finsetSum _ fun k _ ↦ hterm_int k]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_const_mul]
      have hcov_k := covariance_eq_sub hWt_L2 (hW.memLp_two_eval (dyadicNode 1 n k).toNNReal)
      rw [hW.covariance_eval t (dyadicNode 1 n k).toNNReal, hW.integral_eval, hW.integral_eval,
        mul_zero, sub_zero] at hcov_k
      exact congrArg _ hcov_k.symm
    have hcov_cont : Continuous (fun s : ℝ ↦ bifbmCov (3 / 4) 1 t s.toNNReal) := by
      have hc : Continuous (fun u : ℝ≥0 ↦ bifbmCov (3 / 4) 1 t u) := by
        simp only [bifbmCov_def]
        exact continuous_const.mul
          (((continuous_const.add
            (NNReal.continuous_coe.rpow_const fun _ ↦ Or.inr (by norm_num))).rpow_const
              fun _ ↦ Or.inr (by norm_num)).sub
            ((NNReal.continuous_coe.sub continuous_const).abs.rpow_const
              fun _ ↦ Or.inr (by norm_num)))
      exact hc.comp continuous_real_toNNReal
    have hriem := tendsto_dyadicRiemannSum zero_le_one (intervalIntegrable_const (c := (1 : ℝ)))
      (fun _ _ ↦ by norm_num : ∀ s ∈ Icc (0 : ℝ) 1, |(1 : ℝ)| ≤ 1) hcov_cont.continuousOn
    simp only [one_mul] at hriem
    have hcov_eq : cov[W t, Y; P] = ∫ ω, W t ω * Y ω ∂P := by
      rw [covariance_eq_sub hWt_L2 hY_gauss.memLp_two, hW.integral_eval, zero_mul, sub_zero]
      rfl
    rw [hcov_eq]
    exact tendsto_nhds_unique (htend.congr fun n ↦ hSn_cov n) hriem
  obtain ⟨hint1, hinthalf⟩ := integral_bifbmCov_three_quarters_one
  have hWZ_cov : cov[W 1, Z; P] = 0 := by
    have hcov_sub :
        cov[W 1, Z; P] = cov[W 1, Y; P] - (1 / 2 : ℝ) * cov[W 1, W 1; P] := by
      dsimp only [Z]
      rw [covariance_sub_right (hW.memLp_two_eval 1) hY_gauss.memLp_two
            ((hW.memLp_two_eval 1).const_mul _),
          covariance_const_mul_right]
    rw [hcov_sub, hcov_W_Y 1, hint1, covariance_self (hW.aemeasurable 1),
      hW.variance_eval (by norm_num) one_ne_zero 1]
    norm_num
  have hWZ_indep : IndepFun (W 1) Z P := hWZ_gauss.indepFun_of_covariance_eq_zero hWZ_cov
  have hZ_var_pos : 0 < Var[Z; P] := by
    refine lt_of_le_of_ne (variance_nonneg Z P) fun hvar0 ↦ ?_
    have hZ_sq0 : ∫ ω, (Z ω) ^ 2 ∂P = 0 := by
      have hv := variance_eq_sub hZ_gauss.memLp_two
      rw [← hvar0, hZ_mean, zero_pow two_ne_zero, sub_zero] at hv
      simpa only [Pi.pow_apply] using hv.symm
    have hZ_ae0 : Z =ᵐ[P] 0 := by
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
        hZ_gauss.memLp_two.integrable_sq).mp hZ_sq0
      filter_upwards [hae0] with ω hω
      exact sq_eq_zero_iff.mp hω
    have hcov_half : cov[W (1 / 2 : ℝ≥0), Z; P] = 0 := by
      rw [covariance_eq_sub (hW.memLp_two_eval _) hZ_gauss.memLp_two, hW.integral_eval,
        hZ_mean, zero_mul, sub_zero]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hZ_ae0] with ω hω
      simp [hω]
    have hcov_half' :
        cov[W (1 / 2 : ℝ≥0), Z; P] =
          (1 + (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ (3 / 2 : ℝ)) / 5 - 1 / 4 := by
      have hcov_sub :
          cov[W (1 / 2 : ℝ≥0), Z; P] =
            cov[W (1 / 2 : ℝ≥0), Y; P] -
              (1 / 2 : ℝ) * cov[W (1 / 2 : ℝ≥0), W 1; P] := by
        dsimp only [Z]
        rw [covariance_sub_right (hW.memLp_two_eval _) hY_gauss.memLp_two
              ((hW.memLp_two_eval 1).const_mul _),
            covariance_const_mul_right]
      have hcov_half_one : cov[W (1 / 2 : ℝ≥0), W 1; P] = 1 / 2 := by
        rw [hW.covariance_eval, bifbmCov_apply]
        norm_num
      rw [hcov_sub, hcov_W_Y (1 / 2 : ℝ≥0), hinthalf, hcov_half_one]
      norm_num
    rw [hcov_half] at hcov_half'
    have hpow_sq : ((1 / 2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 1 / 8 := by
      rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]
      norm_num
    have heq_rpow : (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ (3 / 2 : ℝ) = 1 / 4 := by linarith [hcov_half']
    have hsq_bad : ((3 / 2 : ℝ) * (1 / 2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (1 / 4 : ℝ) ^ 2 :=
      congrArg (· ^ 2) heq_rpow
    rw [mul_pow, hpow_sq] at hsq_bad
    norm_num at hsq_bad
  let vZ : ℝ≥0 := Var[Z; P].toNNReal
  have hvZ_ne : vZ ≠ 0 := by
    dsimp only [vZ]
    exact (Real.toNNReal_pos.mpr hZ_var_pos).ne'
  have hZ_law : HasLaw Z (gaussianReal 0 vZ) P :=
    ⟨hZ_gauss.aemeasurable, by rw [hZ_gauss.map_eq_gaussianReal, hZ_mean]⟩
  let E₁ : Set Ω := (W 1) ⁻¹' Ioo 0 1
  let E₂ : Set Ω := Z ⁻¹' Ioi (Real.exp 1)
  have hsub : E₁ ∩ E₂ ⊆
      {ω | Real.exp (1 * 1) * 1 * |W (1 : ℝ).toNNReal ω| <
        |linearBifbmSDESolution 0 1 unitWeightTheta W 1 ω - limitingODE 0 unitWeightTheta 1|} := by
    rintro ω ⟨hω₁, hω₂⟩
    simp only [E₁, E₂, mem_preimage, mem_Ioo, mem_Ioi] at hω₁ hω₂
    have hsol :
        linearBifbmSDESolution 0 1 unitWeightTheta W 1 ω - limitingODE 0 unitWeightTheta 1 =
          (3 / 2 : ℝ) * W 1 ω + Z ω := by
      rw [linearBifbmSDESolution_apply, limitingODE_apply]
      have h1 : (1 : ℝ).toNNReal = 1 := Real.toNNReal_one
      have hint_eq :
          (∫ s in (0 : ℝ)..1,
              unitWeightTheta s * Real.exp (∫ r in s..1, unitWeightTheta r) * W s.toNNReal ω) =
            Y ω := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le zero_le_one] at hs
        rw [hθ_unit s hs, one_mul]
      rw [h1, hint_eq]
      dsimp only [Z, Pi.sub_apply]
      simp only [zero_mul, one_mul, zero_add]
      ring
    change Real.exp (1 * 1) * 1 * |W (1 : ℝ).toNNReal ω| <
      |linearBifbmSDESolution 0 1 unitWeightTheta W 1 ω - limitingODE 0 unitWeightTheta 1|
    rw [Real.toNNReal_one, hsol, abs_of_pos hω₁.1]
    have hpos_rhs : 0 < (3 / 2 : ℝ) * W 1 ω + Z ω := by
      have : 0 < Real.exp 1 := Real.exp_pos 1
      linarith [hω₁.1, hω₂]
    rw [abs_of_pos hpos_rhs]
    calc Real.exp (1 * 1) * 1 * W 1 ω
        = Real.exp 1 * W 1 ω := by rw [mul_one, mul_one]
      _ < Real.exp 1 * 1 := mul_lt_mul_of_pos_left hω₁.2 (Real.exp_pos 1)
      _ = Real.exp 1 := mul_one _
      _ < (3 / 2 : ℝ) * W 1 ω + Z ω := by linarith [hω₁.1, hω₂]
  have hinter :
      P (E₁ ∩ E₂) = gaussianReal 0 1 (Ioo 0 1) * gaussianReal 0 vZ (Ioi (Real.exp 1)) := by
    rw [hWZ_indep.measure_inter_preimage_eq_mul (Ioo 0 1) (Ioi (Real.exp 1))
      measurableSet_Ioo measurableSet_Ioi,
      ← Measure.map_apply_of_aemeasurable hW1_law.aemeasurable measurableSet_Ioo,
      ← Measure.map_apply_of_aemeasurable hZ_law.aemeasurable measurableSet_Ioi,
      hW1_law.map_eq, hZ_law.map_eq]
  have hpos_prod : 0 < P (E₁ ∩ E₂) := by
    rw [hinter]
    exact ENNReal.mul_pos (gaussianReal_Ioo_pos one_ne_zero zero_lt_one).ne'
      (gaussianReal_Ioi_pos hvZ_ne (Real.exp 1)).ne'
  exact lt_of_lt_of_le hpos_prod (measure_mono hsub)

end Papers.arxiv_2406_07889
