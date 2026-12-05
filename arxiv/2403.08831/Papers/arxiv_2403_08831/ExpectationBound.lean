module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ishaq Aden-Ali, Mikael Møller Høgsgaard,
Kasper Green Larsen, Nikita Zhivotovskiy, "Majority-of-Three: The Simplest Optimal Learner?",
arXiv:2403.08831 (v1), https://arxiv.org/abs/2403.08831v1. Original paper copyright (c) 2024
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2403_08831.ConditionalERM
public import Papers.arxiv_2403_08831.MajorityDefs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Optimal In-Expectation Generalization Error Bound for Majority-of-Three

Proof that Majority-of-Three Empirical Risk Minimization achieves the optimal $O(d / n)$
expected generalization error in realizable binary PAC learning over arbitrary measurable
instance spaces under standard Lean axioms:

1. **Dyadic error-region mass bound**: for any $\mathcal{F} \subseteq \{0, 1\}^{\mathcal{X}}$ of
   VC dimension at most $d$, probability measure $P$, target $f^\star \in \mathcal{F}$, ERM
   learner $\widehat{f}$, sample size $n \ge 1$, and dyadic index $i \in \mathbb{N}$, the region
   $R_i = \{x \in \mathcal{X} \mid p_x(n, f^\star, P) \in (2^{-i}, 2^{-i+1}]\}$ satisfies
   $P(R_i) \le 1000\,d\,i\,2^i / n$, proved by contrasting the Fubini conditional expectation
   lower bound $\mathbb{E}_{S \sim P^n}[\mathrm{err}_{P_{R_i}}(\widehat{f}_S)] =
   \mathbb{E}_{P_{R_i}}[p_X] > 2^{-i}$ against the conditional ERM expectation upper bound
   $20\,d\,\mathrm{truncLog}(e P(R_i) n / d) / (P(R_i) n)$ and monotonicity of
   $x \mapsto \mathrm{truncLog}(e x) / x$ on $(0, \infty)$.
2. **Expected pairwise joint mistake bound**: decomposing
   $\mathbb{E}_{S_1, S_2 \sim P^n}[\Pr_{X \sim P}[\widehat{f}_{S_1}(X) \ne f^\star(X) \wedge
   \widehat{f}_{S_2}(X) \ne f^\star(X)]] = \int p_x^2\,dP$ across $(R_i)_{i \ge 1}$ and summing
   $\sum_{i=1}^\infty i\,2^{-i} = 2$ yields the bound $8000\,d / n$.
3. **Optimal in-expectation Majority-of-Three risk bound**: combining the pointwise majority-vote
   union bound $\mathrm{err}_P(\mathrm{Maj}(\widehat{f}_{S_1}, \widehat{f}_{S_2},
   \widehat{f}_{S_3})) \le \sum_{1 \le i < j \le 3} \mathrm{jointPacError}_P(\widehat{f}_{S_i},
   \widehat{f}_{S_j})$ with marginal projections of $P^n \times (P^n \times P^n)$ establishes
   $\mathbb{E}_{S_1, S_2, S_3 \sim P^n}[\mathrm{err}_P(\mathrm{Maj}(\widehat{f}_{S_1},
   \widehat{f}_{S_2}, \widehat{f}_{S_3}))] \le 24000\,d / n$.

## Main declarations

- `Papers.arxiv_2403_08831.measureReal_dyadicErrorRegion_le`,
  `Papers.arxiv_2403_08831.measureReal_dyadicErrorRegion_le_of_hasVCDimFun`.
- `Papers.arxiv_2403_08831.integral_jointPacError_le`,
  `Papers.arxiv_2403_08831.integral_jointPacError_le_of_hasVCDimFun`,
  `Papers.arxiv_2403_08831.exists_const_integral_jointPacError_le`.
- `Papers.arxiv_2403_08831.integral_pacError_majOfThree_le`,
  `Papers.arxiv_2403_08831.integral_pacError_majOfThree_le_of_hasVCDimFun`,
  `Papers.arxiv_2403_08831.exists_const_integral_pacError_majOfThree_le`.

## Source correspondence

- `\label{expectationupperboundsection}` (`expectationbound.tex:70-91`),
  `\label{eq:simple}`: `measureReal_dyadicErrorRegion_le`,
  `measureReal_dyadicErrorRegion_le_of_hasVCDimFun`.
- `\label{lem:joint_mistake}` (`expectationbound.tex:22-30, 57-92`): `integral_jointPacError_le`,
  `integral_jointPacError_le_of_hasVCDimFun`, `exists_const_integral_jointPacError_le`.
- `\label{expextationboundsection:theorem}` (`intro.tex:49-56`, `expectationbound.tex:19, 32-43`):
  `integral_pacError_majOfThree_le`, `integral_pacError_majOfThree_le_of_hasVCDimFun`,
  `exists_const_integral_pacError_majOfThree_le`.
-/

public section
noncomputable section

namespace Papers.arxiv_2403_08831

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Universal Constant Calibration and Dyadic Error-Region Mass Bound -/

section DyadicRegionMassBound

/-- Numerical calibration $\mathrm{truncLog}(1000 e) \le 12$, using $1000 e < 3000 < 2^{12}$. -/
private lemma truncLog_exp_mul_thousand_le : truncLog (Real.exp 1 * 1000) ≤ 12 := by
  have hexp_pos : 0 < Real.exp 1 * 1000 := mul_pos (Real.exp_pos 1) (by norm_num)
  have hexp_le : Real.exp 1 * 1000 ≤ (2 : ℝ) ^ (12 : ℝ) := by
    have h3 : Real.exp 1 < 3 := Real.exp_one_lt_three
    norm_num; linarith
  calc truncLog (Real.exp 1 * 1000)
      ≤ truncLog ((2 : ℝ) ^ (12 : ℝ)) := truncLog_mono hexp_pos hexp_le
    _ = Real.logb 2 ((2 : ℝ) ^ (12 : ℝ)) :=
        truncLog_eq_logb_of_four_le (by norm_num : (4 : ℝ) ≤ (2 : ℝ) ^ (12 : ℝ))
    _ = 12 := Real.logb_rpow (by norm_num) (by norm_num)

/-- Contradiction bound $20 (\mathrm{truncLog}(1000 e) + 2) / 1000 < 1$ for $c = 1000$. -/
private lemma twenty_mul_truncLog_exp_mul_thousand_add_two_div_lt_one :
    20 * (truncLog (Real.exp 1 * 1000) + 2) / 1000 < 1 := by
  linarith [truncLog_exp_mul_thousand_le]

variable {X : Type*} [MeasurableSpace X]

/-- When `HasVCDimFunLe ℱ 0`, any ERM learner outputs $f^\star$ identically on every sample, so
the pointwise mistake probability $p_x(n, f^\star, P)$ vanishes everywhere. -/
private lemma pointwiseErrorProb_eq_zero_of_vcDim_zero {ℱ : Set (X → Bool)}
    (hvc : HasVCDimFunLe ℱ 0) (P : Measure X) {f_star : X → Bool} (hf : f_star ∈ ℱ)
    {f_hat : Learner X} (herm : IsERM ℱ f_hat) (n : ℕ) (x : X) :
    pointwiseErrorProb P f_hat f_star n x = 0 := by
  rw [pointwiseErrorProb_def]
  have hempty : {S : Fin n → X | learnedFun f_hat f_star S x ≠ f_star x} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun S hS ↦ hS ?_
    rw [hvc.eq_of_zero (herm.learned_mem hf S) hf]
  rw [hempty, measureReal_empty]

/-- Fubini lower bound on a non-null dyadic error region $R_i$: since $p_x > 2^{-i}$ on $R_i$ and
$P_{R_i}$ is supported on $R_i$, $\mathbb{E}_{S \sim P^n}[\mathrm{err}_{P_{R_i}}(\widehat{f}_S)] =
\mathbb{E}_{X \sim P_{R_i}}[p_X] > 2^{-i}$. -/
private lemma two_zpow_neg_lt_integral_pacError_cond_dyadic {ℱ : Set (X → Bool)}
    (P : Measure X) [IsProbabilityMeasure P] {f_star : X → Bool} (hf : f_star ∈ ℱ)
    {f_hat : Learner X} (herm : IsERM ℱ f_hat) (n i : ℕ)
    (hPR : P.real (dyadicErrorRegion P f_hat f_star n i) ≠ 0) :
    (2 : ℝ) ^ (-(i : ℤ)) <
      ∫ S, pacError (cond P (dyadicErrorRegion P f_hat f_star n i))
        f_star (learnedFun f_hat f_star S) ∂(iidSampleMeasure P n) := by
  set R : Set X := dyadicErrorRegion P f_hat f_star n i
  have hR : MeasurableSet R := herm.measurableSet_dyadicErrorRegion P hf n i
  let Q : Measure X := cond P R
  have : IsProbabilityMeasure Q := isProbabilityMeasure_cond_of_real_ne_zero P hPR
  rw [herm.integral_pacError_eq_integral_pointwiseErrorProb P Q hf n]
  have hQ_compl : Q Rᶜ = 0 := by
    dsimp [Q]; rw [cond_apply hR, Set.inter_compl_self, measure_empty, mul_zero]
  have hae_R : ∀ᵐ x ∂Q, x ∈ R := by rw [ae_iff]; simpa only [Set.compl_def] using hQ_compl
  have hp_int : Integrable (pointwiseErrorProb P f_hat f_star n) Q :=
    Integrable.of_mem_Icc 0 1 (herm.measurable_pointwiseErrorProb P hf n).aemeasurable
      (Filter.Eventually.of_forall fun x ↦
        ⟨pointwiseErrorProb_nonneg P f_hat f_star n x,
          pointwiseErrorProb_le_one P f_hat f_star n x⟩)
  let c : ℝ := (2 : ℝ) ^ (-(i : ℤ))
  have hsub_int : Integrable (fun x : X ↦ pointwiseErrorProb P f_hat f_star n x - c) Q :=
    hp_int.sub (integrable_const c)
  have hsub_nn : 0 ≤ᵐ[Q] fun x : X ↦ pointwiseErrorProb P f_hat f_star n x - c := by
    filter_upwards [hae_R] with x hx
    exact sub_nonneg.mpr (lt_pointwiseErrorProb_of_mem_dyadicErrorRegion hx).le
  have hQR_one : Q R = 1 := by
    have hprob := measure_add_measure_compl (μ := Q) hR
    rwa [hQ_compl, add_zero, measure_univ] at hprob
  have hsupp_pos :
      0 < Q (Function.support fun x : X ↦ pointwiseErrorProb P f_hat f_star n x - c) := by
    have hsub_R : R ⊆ Function.support
        (fun x : X ↦ pointwiseErrorProb P f_hat f_star n x - c) := fun x hx ↦
      Function.mem_support.mpr (sub_ne_zero.mpr
        (lt_pointwiseErrorProb_of_mem_dyadicErrorRegion hx).ne')
    exact lt_of_lt_of_le (by rw [hQR_one]; exact zero_lt_one) (measure_mono hsub_R)
  have hint_pos : 0 < ∫ x, (pointwiseErrorProb P f_hat f_star n x - c) ∂Q :=
    (integral_pos_iff_support_of_nonneg_ae hsub_nn hsub_int).mpr hsupp_pos
  rw [integral_sub hp_int (integrable_const c), integral_const, probReal_univ,
    one_smul] at hint_pos
  exact sub_pos.mp hint_pos

/-- **Dyadic Error-Region Mass Bound**: for any Boolean function class
$\mathcal{F} \subseteq (\mathcal{X} \to \mathrm{Bool})$ with `HasVCDimFunLe ℱ d`, probability
measure $P$, target $f^\star \in \mathcal{F}$, ERM algorithm $\widehat{f}$, sample size $n \ge 1$,
and index $i \in \mathbb{N}$,
$$P(R_i(n, f^\star, P)) \le 1000\,\frac{d\,i\,2^i}{n}.$$ -/
theorem measureReal_dyadicErrorRegion_le {ℱ : Set (X → Bool)} {d : ℕ}
    (hvc : HasVCDimFunLe ℱ d) (P : Measure X) [IsProbabilityMeasure P]
    {f_star : X → Bool} (hf : f_star ∈ ℱ) {f_hat : Learner X} (herm : IsERM ℱ f_hat)
    {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    P.real (dyadicErrorRegion P f_hat f_star n i) ≤
      1000 * (d : ℝ) * (i : ℝ) * (2 : ℝ) ^ i / (n : ℝ) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · simp
  · rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · have hempty : dyadicErrorRegion P f_hat f_star n i = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
        have hlt := lt_pointwiseErrorProb_of_mem_dyadicErrorRegion hx
        rw [pointwiseErrorProb_eq_zero_of_vcDim_zero hvc P hf herm n x] at hlt
        exact not_lt_of_ge (by positivity) hlt
      simp [hempty]
    · by_contra! hgt
      set R : Set X := dyadicErrorRegion P f_hat f_star n i
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hd_pos' : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
      have hi_pos' : (0 : ℝ) < i := Nat.cast_pos.mpr hi_pos
      have hi_one : (1 : ℝ) ≤ i := Nat.one_le_cast.mpr hi_pos
      have hPR_pos : 0 < P.real R :=
        (by positivity : 0 < 1000 * (d : ℝ) * (i : ℝ) * (2 : ℝ) ^ i / (n : ℝ)).trans hgt
      have hPR : P.real R ≠ 0 := hPR_pos.ne'
      have hR : MeasurableSet R := herm.measurableSet_dyadicErrorRegion P hf n i
      have hlow := two_zpow_neg_lt_integral_pacError_cond_dyadic P hf herm n i hPR
      have hup := expected_pacError_cond_le hvc P hf hR hPR herm hn
      have hratio_gt : 1000 * (i : ℝ) * (2 : ℝ) ^ i < P.real R * (n : ℝ) / (d : ℝ) := by
        rw [lt_div_iff₀ hd_pos']; linarith [(div_lt_iff₀ hn_pos).mp hgt]
      have hrew : (d : ℝ) * truncLog (Real.exp 1 * P.real R * (n : ℝ) / (d : ℝ)) /
          (P.real R * (n : ℝ)) =
          truncLog (Real.exp 1 * (P.real R * (n : ℝ) / (d : ℝ))) /
            (P.real R * (n : ℝ) / (d : ℝ)) := by
        rw [show Real.exp 1 * P.real R * (n : ℝ) / (d : ℝ) =
          Real.exp 1 * (P.real R * (n : ℝ) / (d : ℝ)) by ring]
        field_simp [hd_pos'.ne', hPR_pos.ne', hn_pos.ne']
      have hant₁ := truncLog_exp_mul_div_le_of_le
        (by positivity : 0 < 1000 * (i : ℝ) * (2 : ℝ) ^ i) hratio_gt.le
      have hcomb : (2 : ℝ) ^ (-(i : ℤ)) <
          20 * (truncLog (Real.exp 1 * (1000 * (i : ℝ) * (2 : ℝ) ^ i)) /
            (1000 * (i : ℝ) * (2 : ℝ) ^ i)) := by
        refine hlow.trans_le (hup.trans ?_)
        rw [hrew]; exact mul_le_mul_of_nonneg_left hant₁ (by norm_num)
      have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
      have hmul : 1 < 20 * (truncLog ((2 : ℝ) ^ i * (Real.exp 1 * (1000 * (i : ℝ)))) /
          (1000 * (i : ℝ))) := by
        have h1 := mul_lt_mul_of_pos_left hcomb h2pow_pos
        have hlhs : (2 : ℝ) ^ i * (2 : ℝ) ^ (-(i : ℤ)) = 1 := by
          rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ h2pow_pos.ne']
        have hrhs : (2 : ℝ) ^ i *
            (20 * (truncLog (Real.exp 1 * (1000 * (i : ℝ) * (2 : ℝ) ^ i)) /
              (1000 * (i : ℝ) * (2 : ℝ) ^ i))) =
            20 * (truncLog ((2 : ℝ) ^ i * (Real.exp 1 * (1000 * (i : ℝ)))) /
              (1000 * (i : ℝ))) := by
          rw [show Real.exp 1 * (1000 * (i : ℝ) * (2 : ℝ) ^ i) =
            (2 : ℝ) ^ i * (Real.exp 1 * (1000 * (i : ℝ))) by ring]
          field_simp [h2pow_pos.ne', hi_pos'.ne']
        rwa [hlhs, hrhs] at h1
      have hsplit_log :
          truncLog ((2 : ℝ) ^ i * (Real.exp 1 * (1000 * (i : ℝ)))) / (1000 * (i : ℝ)) ≤
            1 / 1000 + truncLog (Real.exp 1 * (1000 * (i : ℝ))) / (1000 * (i : ℝ)) := by
        have hpow_log := truncLog_two_pow_mul_le i
          (by positivity : 0 < Real.exp 1 * (1000 * (i : ℝ)))
        calc truncLog ((2 : ℝ) ^ i * (Real.exp 1 * (1000 * (i : ℝ)))) / (1000 * (i : ℝ))
            ≤ ((i : ℝ) + truncLog (Real.exp 1 * (1000 * (i : ℝ)))) / (1000 * (i : ℝ)) :=
              div_le_div_of_nonneg_right hpow_log (by positivity)
          _ = 1 / 1000 + truncLog (Real.exp 1 * (1000 * (i : ℝ))) / (1000 * (i : ℝ)) := by
              rw [add_div]; congr 1; field_simp [hi_pos'.ne']
      have hant₂ :
          truncLog (Real.exp 1 * (1000 * (i : ℝ))) / (1000 * (i : ℝ)) ≤
            truncLog (Real.exp 1 * 1000) / 1000 :=
        truncLog_exp_mul_div_le_of_le (by norm_num) (by nlinarith)
      linarith [twenty_mul_truncLog_exp_mul_thousand_add_two_div_lt_one]

/-- Dyadic error-region mass bound for a class of exact VC dimension $d$ (`HasVCDimFun ℱ d`). -/
theorem measureReal_dyadicErrorRegion_le_of_hasVCDimFun {ℱ : Set (X → Bool)} {d : ℕ}
    (hvc : HasVCDimFun ℱ d) (P : Measure X) [IsProbabilityMeasure P]
    {f_star : X → Bool} (hf : f_star ∈ ℱ) {f_hat : Learner X} (herm : IsERM ℱ f_hat)
    {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    P.real (dyadicErrorRegion P f_hat f_star n i) ≤
      1000 * (d : ℝ) * (i : ℝ) * (2 : ℝ) ^ i / (n : ℝ) :=
  measureReal_dyadicErrorRegion_le hvc.hasVCDimFunLe P hf herm hn i

end DyadicRegionMassBound

/-! ### 2. Expected Pairwise Joint Mistake Bound for Independent ERMs -/

section JointMistakeBound

/-- Arithmetic-geometric series evaluation $\sum_{k=0}^\infty (k + 1) (1/2)^{k + 1} = 2$. -/
private lemma hasSum_succ_mul_half_pow :
    HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) 2 := by
  let u : ℕ → ℝ := fun m ↦ (m : ℝ) * (1 / 2 : ℝ) ^ m
  have hu : HasSum u ((1 / 2 : ℝ) / (1 - 1 / 2) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
  have hu2 : HasSum u 2 := by convert hu using 1; norm_num
  have hshift : HasSum (fun k : ℕ ↦ u (k + 1)) (2 - ∑ i ∈ Finset.range 1, u i) :=
    (hasSum_nat_add_iff 1).mpr (by simpa [u] using hu2)
  simpa [u] using hshift

variable {X : Type*} [MeasurableSpace X]

/-- **Expected Pairwise Joint Mistake Bound for ERM Learners**: for any Boolean function class
$\mathcal{F} \subseteq (\mathcal{X} \to \mathrm{Bool})$ with `HasVCDimFunLe ℱ d`, probability
measure $P$, target $f^\star \in \mathcal{F}$, ERM algorithm $\widehat{f}$, and sample size
$n \ge 1$,
$$\mathbb{E}_{(S_1, S_2) \sim P^n \times P^n}\!\left[
  \Pr_{X \sim P}[\widehat{f}_{S_1}(X) \ne f^\star(X) \wedge
    \widehat{f}_{S_2}(X) \ne f^\star(X)]\right] \le 8000\,\frac{d}{n}.$$ -/
theorem integral_jointPacError_le {ℱ : Set (X → Bool)} {d : ℕ}
    (hvc : HasVCDimFunLe ℱ d) (P : Measure X) [IsProbabilityMeasure P]
    {f_star : X → Bool} (hf : f_star ∈ ℱ) {f_hat : Learner X} (herm : IsERM ℱ f_hat)
    {n : ℕ} (hn : 1 ≤ n) :
    ∫ p, jointPacError P f_star (learnedFun f_hat f_star p.1) (learnedFun f_hat f_star p.2)
        ∂((iidSampleMeasure P n).prod (iidSampleMeasure P n)) ≤
      8000 * (d : ℝ) / (n : ℝ) := by
  rw [herm.integral_jointPacError_eq_integral_pointwiseErrorProb_sq P P hf n,
    herm.integral_pointwiseErrorProb_sq_eq_tsum_dyadicErrorRegion P hf n]
  have hp_sq_int : Integrable (fun x : X ↦ (pointwiseErrorProb P f_hat f_star n x) ^ 2) P :=
    Integrable.of_bound
      ((herm.measurable_pointwiseErrorProb P hf n).pow_const 2).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [pointwiseErrorProb_nonneg P f_hat f_star n x,
          pointwiseErrorProb_le_one P f_hat f_star n x])
  let b : ℕ → ℝ := fun k ↦
    (4000 * (d : ℝ) / (n : ℝ)) * (((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 1))
  have hb_hasSum : HasSum b (8000 * (d : ℝ) / (n : ℝ)) := by
    convert hasSum_succ_mul_half_pow.mul_left (4000 * (d : ℝ) / (n : ℝ)) using 1; ring
  have hterm_nn : ∀ k : ℕ, 0 ≤ ∫ x in dyadicErrorRegion P f_hat f_star n (k + 1),
      (pointwiseErrorProb P f_hat f_star n x) ^ 2 ∂P := fun k ↦
    setIntegral_nonneg (herm.measurableSet_dyadicErrorRegion P hf n (k + 1))
      fun _ _ ↦ sq_nonneg _
  have hterm_le : ∀ k : ℕ,
      ∫ x in dyadicErrorRegion P f_hat f_star n (k + 1),
        (pointwiseErrorProb P f_hat f_star n x) ^ 2 ∂P ≤ b k := fun k ↦ by
    set Rk := dyadicErrorRegion P f_hat f_star n (k + 1)
    have hR_meas : MeasurableSet Rk := herm.measurableSet_dyadicErrorRegion P hf n (k + 1)
    have hpt : ∀ x ∈ Rk,
        (pointwiseErrorProb P f_hat f_star n x) ^ 2 ≤ ((1 / 2 : ℝ) ^ k) ^ 2 := fun x hx ↦ by
      have hp_le := pointwiseErrorProb_le_of_mem_dyadicErrorRegion hx
      have hpow_eq : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ) + 1) = (1 / 2 : ℝ) ^ k := by
        rw [show (-((k + 1 : ℕ) : ℤ) + 1) = -(k : ℤ) by omega,
          zpow_neg, zpow_natCast, one_div, inv_pow]
      rw [hpow_eq] at hp_le
      exact pow_le_pow_left₀ (pointwiseErrorProb_nonneg P f_hat f_star n x) hp_le 2
    have hset_le : ∫ x in Rk, (pointwiseErrorProb P f_hat f_star n x) ^ 2 ∂P ≤
        P.real Rk * ((1 / 2 : ℝ) ^ k) ^ 2 :=
      (setIntegral_mono_on hp_sq_int.integrableOn (integrable_const _).integrableOn
        hR_meas hpt).trans_eq (by rw [setIntegral_const, smul_eq_mul])
    have hmass := measureReal_dyadicErrorRegion_le hvc P hf herm hn (k + 1)
    have halg : (1000 * (d : ℝ) * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1) / (n : ℝ)) *
        ((1 / 2 : ℝ) ^ k) ^ 2 = b k := by
      dsimp [b]
      have h2half : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
      calc (1000 * (d : ℝ) * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1) / (n : ℝ)) *
              ((1 / 2 : ℝ) ^ k) ^ 2
          = (4000 * (d : ℝ) / (n : ℝ)) * (((k + 1 : ℕ) : ℝ) *
              (((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) * ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ)))) := by
            rw [pow_succ (2 : ℝ) k]; ring
        _ = (4000 * (d : ℝ) / (n : ℝ)) * (((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) := by
            rw [h2half, one_mul, ← pow_succ (1 / 2 : ℝ) k]
    exact hset_le.trans ((mul_le_mul_of_nonneg_right hmass (sq_nonneg _)).trans_eq halg)
  have hsum_lhs : Summable (fun k : ℕ ↦
      ∫ x in dyadicErrorRegion P f_hat f_star n (k + 1),
        (pointwiseErrorProb P f_hat f_star n x) ^ 2 ∂P) :=
    Summable.of_nonneg_of_le hterm_nn hterm_le hb_hasSum.summable
  exact (hsum_lhs.tsum_le_tsum hterm_le hb_hasSum.summable).trans_eq hb_hasSum.tsum_eq

/-- Expected pairwise joint mistake bound for a class of exact VC dimension $d$
(`HasVCDimFun ℱ d`). -/
theorem integral_jointPacError_le_of_hasVCDimFun {ℱ : Set (X → Bool)} {d : ℕ}
    (hvc : HasVCDimFun ℱ d) (P : Measure X) [IsProbabilityMeasure P]
    {f_star : X → Bool} (hf : f_star ∈ ℱ) {f_hat : Learner X} (herm : IsERM ℱ f_hat)
    {n : ℕ} (hn : 1 ≤ n) :
    ∫ p, jointPacError P f_star (learnedFun f_hat f_star p.1) (learnedFun f_hat f_star p.2)
        ∂((iidSampleMeasure P n).prod (iidSampleMeasure P n)) ≤
      8000 * (d : ℝ) / (n : ℝ) :=
  integral_jointPacError_le hvc.hasVCDimFunLe P hf herm hn

end JointMistakeBound

/-- Universal-constant formulation of the expected pairwise joint mistake bound across all
measurable instance spaces $\mathcal{X}$. -/
theorem exists_const_integral_jointPacError_le.{u} :
    ∃ c : ℝ, 0 < c ∧
      ∀ (X : Type u) [MeasurableSpace X] (ℱ : Set (X → Bool)) (d : ℕ), HasVCDimFunLe ℱ d →
        ∀ (P : Measure X) [IsProbabilityMeasure P] (f_star : X → Bool), f_star ∈ ℱ →
          ∀ (f_hat : Learner X), IsERM ℱ f_hat → ∀ (n : ℕ), 1 ≤ n →
            ∫ p, jointPacError P f_star
                (learnedFun f_hat f_star p.1) (learnedFun f_hat f_star p.2)
                ∂((iidSampleMeasure P n).prod (iidSampleMeasure P n)) ≤
              c * (d : ℝ) / (n : ℝ) :=
  ⟨8000, by norm_num, fun _ _ _ _ hvc P _ _ hf _ herm _ hn ↦
    integral_jointPacError_le hvc P hf herm hn⟩

/-! ### 3. Optimal In-Expectation Generalization Bound for Majority-of-Three -/

section MajorityOfThreeExpectation

private lemma integral_comp_measurePreserving {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {proj : α → β}
    (hmp : MeasurePreserving proj μ ν) {g : β → ℝ} (hg : Integrable g ν) :
    ∫ x, g (proj x) ∂μ = ∫ y, g y ∂ν := by
  have hmeas : AEStronglyMeasurable g (Measure.map proj μ) := by
    rw [hmp.map_eq]; exact hg.aestronglyMeasurable
  rw [← integral_map hmp.measurable.aemeasurable hmeas, hmp.map_eq]

variable {X : Type*} [MeasurableSpace X]

/-- **Optimal In-Expectation PAC Error Bound for Majority-of-Three**: for any Boolean function
class $\mathcal{F} \subseteq (\mathcal{X} \to \mathrm{Bool})$ with `HasVCDimFunLe ℱ d`,
probability measure $P$, target $f^\star \in \mathcal{F}$, ERM algorithm $\widehat{f}$, and
per-voter sample size $n \ge 1$,
$$\mathbb{E}_{(S_1, S_2, S_3) \sim P^n \times (P^n \times P^n)}\!\left[
  \mathrm{err}_P(\mathrm{Maj}(\widehat{f}_{S_1}, \widehat{f}_{S_2}, \widehat{f}_{S_3}))\right]
  \le 24000\,\frac{d}{n}.$$ -/
theorem integral_pacError_majOfThree_le {ℱ : Set (X → Bool)} {d : ℕ}
    (hvc : HasVCDimFunLe ℱ d) (P : Measure X) [IsProbabilityMeasure P]
    {f_star : X → Bool} (hf : f_star ∈ ℱ) {f_hat : Learner X} (herm : IsERM ℱ f_hat)
    {n : ℕ} (hn : 1 ≤ n) :
    ∫ S, pacError P f_star (majOfThree f_hat f_star S.1 S.2.1 S.2.2)
        ∂((iidSampleMeasure P n).prod ((iidSampleMeasure P n).prod (iidSampleMeasure P n))) ≤
      24000 * (d : ℝ) / (n : ℝ) := by
  let Ω₃ := (Fin n → X) × (Fin n → X) × (Fin n → X)
  let Ω₂ := (Fin n → X) × (Fin n → X)
  let μ := iidSampleMeasure P n
  let ν : Measure Ω₃ := μ.prod (μ.prod μ)
  let g : Ω₂ → ℝ := fun p ↦
    jointPacError P f_star (learnedFun f_hat f_star p.1) (learnedFun f_hat f_star p.2)
  have hg : Integrable g (μ.prod μ) := herm.integrable_jointPacError P P hf n n
  have hmp₁₂ : MeasurePreserving (Prod.map id Prod.fst : Ω₃ → Ω₂) ν (μ.prod μ) :=
    (MeasurePreserving.id μ).prod measurePreserving_fst
  have hmp₁₃ : MeasurePreserving (Prod.map id Prod.snd : Ω₃ → Ω₂) ν (μ.prod μ) :=
    (MeasurePreserving.id μ).prod measurePreserving_snd
  have hmp₂₃ : MeasurePreserving (Prod.snd : Ω₃ → Ω₂) ν (μ.prod μ) := measurePreserving_snd
  have hint₁₂ : Integrable (fun S : Ω₃ ↦ g (Prod.map id Prod.fst S)) ν :=
    hmp₁₂.integrable_comp_of_integrable hg
  have hint₁₃ : Integrable (fun S : Ω₃ ↦ g (Prod.map id Prod.snd S)) ν :=
    hmp₁₃.integrable_comp_of_integrable hg
  have hint₂₃ : Integrable (fun S : Ω₃ ↦ g (Prod.snd S)) ν :=
    hmp₂₃.integrable_comp_of_integrable hg
  have hmono : ∫ S, pacError P f_star (majOfThree f_hat f_star S.1 S.2.1 S.2.2) ∂ν ≤
      ∫ S, ((g (Prod.map id Prod.fst S) + g (Prod.map id Prod.snd S)) + g (Prod.snd S)) ∂ν :=
    integral_mono (herm.integrable_pacError_majOfThree P P hf n) ((hint₁₂.add hint₁₃).add hint₂₃)
      fun S ↦ pacError_majOfThree_le P f_hat f_star S.1 S.2.1 S.2.2
  have h12 : Integrable
      (fun S : Ω₃ ↦ g (Prod.map id Prod.fst S) + g (Prod.map id Prod.snd S)) ν :=
    hint₁₂.add hint₁₃
  rw [integral_add h12 hint₂₃, integral_add hint₁₂ hint₁₃,
    integral_comp_measurePreserving hmp₁₂ hg, integral_comp_measurePreserving hmp₁₃ hg,
    integral_comp_measurePreserving hmp₂₃ hg] at hmono
  dsimp [Ω₃, Ω₂, μ, ν, g] at hmono
  have hjoint := integral_jointPacError_le hvc P hf herm hn
  calc ∫ S, pacError P f_star (majOfThree f_hat f_star S.1 S.2.1 S.2.2)
          ∂((iidSampleMeasure P n).prod ((iidSampleMeasure P n).prod (iidSampleMeasure P n)))
      ≤ 3 * (8000 * (d : ℝ) / (n : ℝ)) := by linarith
    _ = 24000 * (d : ℝ) / (n : ℝ) := by ring

/-- Optimal in-expectation PAC error bound for Majority-of-Three on a class of exact VC dimension
$d$ (`HasVCDimFun ℱ d`). -/
theorem integral_pacError_majOfThree_le_of_hasVCDimFun {ℱ : Set (X → Bool)} {d : ℕ}
    (hvc : HasVCDimFun ℱ d) (P : Measure X) [IsProbabilityMeasure P]
    {f_star : X → Bool} (hf : f_star ∈ ℱ) {f_hat : Learner X} (herm : IsERM ℱ f_hat)
    {n : ℕ} (hn : 1 ≤ n) :
    ∫ S, pacError P f_star (majOfThree f_hat f_star S.1 S.2.1 S.2.2)
        ∂((iidSampleMeasure P n).prod ((iidSampleMeasure P n).prod (iidSampleMeasure P n))) ≤
      24000 * (d : ℝ) / (n : ℝ) :=
  integral_pacError_majOfThree_le hvc.hasVCDimFunLe P hf herm hn

end MajorityOfThreeExpectation

/-- Universal-$O(d / n)$ formulation of the Majority-of-Three expected PAC error bound across all
measurable instance spaces $\mathcal{X}$. -/
theorem exists_const_integral_pacError_majOfThree_le.{u} :
    ∃ C : ℝ, 0 < C ∧
      ∀ (X : Type u) [MeasurableSpace X] (ℱ : Set (X → Bool)) (d : ℕ), HasVCDimFunLe ℱ d →
        ∀ (P : Measure X) [IsProbabilityMeasure P] (f_star : X → Bool), f_star ∈ ℱ →
          ∀ (f_hat : Learner X), IsERM ℱ f_hat → ∀ (n : ℕ), 1 ≤ n →
            ∫ S, pacError P f_star (majOfThree f_hat f_star S.1 S.2.1 S.2.2)
                ∂((iidSampleMeasure P n).prod
                  ((iidSampleMeasure P n).prod (iidSampleMeasure P n))) ≤
              C * (d : ℝ) / (n : ℝ) :=
  ⟨24000, by norm_num, fun _ _ _ _ hvc P _ _ hf _ herm _ hn ↦
    integral_pacError_majOfThree_le hvc P hf herm hn⟩

end Papers.arxiv_2403_08831
