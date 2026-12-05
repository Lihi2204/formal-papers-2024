module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amarjit Kundu, Shovan Chowdhury, Bidhan
   Modok, "Stochastic Comparisons of Random Extremes from non-identical Random Variables",
   arXiv:2402.09174, https://arxiv.org/abs/2402.09174. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09174.OrderStatPrelim
public import Papers.arxiv_2402_09174.LikelihoodRatioOrder
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Section 3.2 (Part 1): Hazard Rate and Reversed Hazard Rate Comparisons of Random Extremes

Formalizes the hazard rate, reversed hazard rate, and usual stochastic ordering comparison theorems
and illustrative examples of Section 3.2 (lines 278–375) of Amarjit Kundu, Shovan Chowdhury, and
Bidhan Modok, *"Stochastic Comparisons of Random Extremes from Non-Identical Random Variables"*
(`arXiv:2402.09174`):

- **Equations (3.2) and (3.3) (`\label{eq2}`, lines 294–300)**:
  Distribution functions $F_{N:N}(x) = \sum_{n=1}^\infty F_{n:n}(x) p(n)$ (`randomMaxCdf`) and
  survival functions $\bar F_{1:N}(x) = \sum_{n=1}^\infty \bar F_{1:n}(x) p(n)$
  (`randomMinSurvival`) of extreme order statistics with random sample size $N$, together with
  their product-form expansions (`randomMaxCdf_eq_tsum_prod`, `randomMinSurvival_eq_tsum_prod`).
- **Theorem 3.1 (`\label{th1}`, lines 309–322)**: Preservation of hazard rate dominance
  $X_{1:n} \le_{hr} Y_{1:n} \implies X_{1:N} \le_{hr} Y_{1:N}$ for sample minima when
  $\bar F_{1:n}(x) / \bar G_{1:n}(x)$ is increasing in $n \in \mathcal{N}^+$, proved both at the
  general survival-function level (`theorem3_1_randomMin_hazardRateLe_on_set`,
  `theorem3_1_randomMin_hazardRateLe_on`, `theorem3_1_randomMin_hazardRateLe`) and at the canonical
  measure level (`theorem3_1_randomMin_hazardRateLe_measure`) using Theorem 2.1
  (`isRR2KernelOn_survivalFun_minOrderStatMeasure`).
- **Example 1 (`\label{eq4}`, lines 325–345)**: Heterogeneous location-family
  minimum order statistics $X_i \sim \bar F(x - \lambda_i)$ and $Y_i \sim \bar F(x - \mu_i)$ with
  $\lambda_i \ge \mu_i$ and decreasing failure rate $r(x)$, proving equations (3.4)–(3.5),
  $r_{1:n}(x) \ge s_{1:n}(x)$, $X_{1:n} \le_{hr} Y_{1:n}$, monotonicity of
  $\bar F_{1:n}(x) / \bar G_{1:n}(x)$ in $n$, monotonicity of
  $\bar G_{1:n_1}(x) / \bar G_{1:n_2}(x)$ in $x$ for $n_1 \le n_2$, and
  $X_{1:N} \le_{hr} Y_{1:N}$ (`example1_randomMin_hazardRateLe`).
- **Example 5 (`\label{figure1}`, lines 347–353)**: Analytical verification of the shifted Weibull
  DFI example $\bar F(x) = e^{-2 x^{0.5}}$ with $r(x) = 1 / \sqrt{x}$, shifts
  $(\lambda_1, \dots, \lambda_5) = (0.1, 0.2, 0.3, 0.4, 0.5)$ and
  $(\mu_1, \dots, \mu_5) = (0.05, 0.15, 0.25, 0.35, 0.45)$, and $p(3) = 1/5$, $p(4) = 2/5$,
  $p(5) = 2/5$ (`example5_randomMin_hazardRateLe`, `example5_randomMin_ratio_antitoneOn`).
- **Remark 3.1 (lines 354–356)**: Preservation of usual stochastic ordering ($\le_{st}$ and
  $\ge_{st}$) between $X_{1:n}, Y_{1:n}$ and $X_{1:N}, Y_{1:N}$ (as well as $X_{n:n}, Y_{n:n}$ and
  $X_{N:N}, Y_{N:N}$) under no ratio-monotonicity restriction.
- **Theorem 3.2 (`\label{th2}`, lines 358–361)**: Preservation of reverse hazard rate dominance
  $X_{1:n} \ge_{hr} Y_{1:n} \implies X_{1:N} \ge_{hr} Y_{1:N}$ when
  $\bar F_{1:n}(x) / \bar G_{1:n}(x)$ is decreasing in $n \in \mathcal{N}^+$.
- **Theorem 3.3 (`\label{th3}`, lines 363–366)**: Preservation of reversed hazard rate dominance
  $X_{n:n} \le_{rh} Y_{n:n} \implies X_{N:N} \le_{rh} Y_{N:N}$ for sample maxima when
  $\overline{r}_{Y_{n:n}}(x)$ is increasing in $n$ and $F_{n:n}(x) / G_{n:n}(x)$ is decreasing in
  $n \in \mathcal{N}^+$.
- **Theorem 3.4 (`\label{th4}`, lines 368–371) and Remark 3.2 (lines 372–374)**: Preservation of
  $X_{n:n} \ge_{rh} Y_{n:n} \implies X_{N:N} \ge_{rh} Y_{N:N}$ when $\overline{r}_{Y_{n:n}}(x)$ is
  increasing in $n$ and $F_{n:n}(x) / G_{n:n}(x)$ is increasing in $n \in \mathcal{N}^+$, together
  with the equivalence between $n \mapsto \overline{r}_{Y_{n:n}}(x)$ increasing,
  $Y_{n_1:n_1} \le_{rh} Y_{n_2:n_2}$, and $(n, x) \mapsto G_{n:n}(x)$ being $TP_2$, and its
  connection to Theorems 2.1 and 2.2.
-/

public section

namespace Papers.arxiv_2402_09174

open MeasureTheory ProbabilityTheory Set Filter Real

/-! ## Equations (3.2) and (3.3): Random-Extreme Mixtures -/

/-- The cumulative distribution function $F_{N:N}(x) = \sum_{n=1}^\infty F_{n:n}(x) p(n)$ of the
maximum order statistic $X_{N:N} = \max\{X_1, \dots, X_N\}$ with random sample size $N \sim p(n)$
(equation `\label{eq2}`, `manuscript_revised__1_.tex`, lines 295–297). -/
noncomputable def randomMaxCdf (μ : ℕ → Measure ℝ) (p : ℕ → ℝ) (x : ℝ) : ℝ :=
  randomMixtureFun (fun n t ↦ cdf (maxOrderStatMeasure μ n) t) p x

theorem randomMaxCdf_def (μ : ℕ → Measure ℝ) (p : ℕ → ℝ) (x : ℝ) :
    randomMaxCdf μ p x =
      randomMixtureFun (fun n t ↦ cdf (maxOrderStatMeasure μ n) t) p x := by rfl

@[simp]
theorem randomMaxCdf_apply (μ : ℕ → Measure ℝ) (p : ℕ → ℝ) (x : ℝ) :
    randomMaxCdf μ p x =
      randomMixtureFun (fun n t ↦ cdf (maxOrderStatMeasure μ n) t) p x := by rfl

/-- The survival function $\bar F_{1:N}(x) = \sum_{n=1}^\infty \bar F_{1:n}(x) p(n)$ of the
minimum order statistic $X_{1:N} = \min\{X_1, \dots, X_N\}$ with random sample size $N \sim p(n)$
(equation `\label{eq3}`, `manuscript_revised__1_.tex`, lines 298–300). -/
noncomputable def randomMinSurvival (μ : ℕ → Measure ℝ) (p : ℕ → ℝ) (x : ℝ) : ℝ :=
  randomMixtureFun (fun n t ↦ survivalFun (minOrderStatMeasure μ n) t) p x

theorem randomMinSurvival_def (μ : ℕ → Measure ℝ) (p : ℕ → ℝ) (x : ℝ) :
    randomMinSurvival μ p x =
      randomMixtureFun (fun n t ↦ survivalFun (minOrderStatMeasure μ n) t) p x := by rfl

@[simp]
theorem randomMinSurvival_apply (μ : ℕ → Measure ℝ) (p : ℕ → ℝ) (x : ℝ) :
    randomMinSurvival μ p x =
      randomMixtureFun (fun n t ↦ survivalFun (minOrderStatMeasure μ n) t) p x := by rfl

/-- Product-form series expansion of $F_{N:N}(x) = \sum_{n=1}^\infty (\prod_{i=1}^n F_i(x)) p(n)$
for independent non-identical random variables (equation `\label{eq2}`, lines 294–297). -/
theorem randomMaxCdf_eq_tsum_prod (μ : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (p : ℕ → ℝ) (x : ℝ) :
    randomMaxCdf μ p x =
      ∑' n : ℕ, if 1 ≤ n then (∏ i : Fin n, cdf (μ i) x) * p n else 0 := by
  rw [randomMaxCdf_apply, randomMixtureFun_apply]
  congr 1
  ext n
  split_ifs with hn
  · rw [cdf_maxOrderStatMeasure μ hn x]
  · rfl

/-- Product-form series expansion of
$\bar F_{1:N}(x) = \sum_{n=1}^\infty (\prod_{i=1}^n \bar F_i(x)) p(n)$ for independent
non-identical random variables (equation `\label{eq3}`, lines 294–300). -/
theorem randomMinSurvival_eq_tsum_prod (μ : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (p : ℕ → ℝ) (x : ℝ) :
    randomMinSurvival μ p x =
      ∑' n : ℕ, if 1 ≤ n then (∏ i : Fin n, survivalFun (μ i) x) * p n else 0 := by
  rw [randomMinSurvival_apply, randomMixtureFun_apply]
  congr 1
  ext n
  split_ifs with hn
  · rw [survivalFun_minOrderStatMeasure μ hn x]
  · rfl

/-- For any probability measure sequence $\mu$ and summable nonnegative weights $p(n)$ on
$\mathcal{N}^+$, the sample-minimum survival mixture series
$\sum_{n=1}^\infty \bar F_{1:n}(x) p(n)$ is summable at every $x \in \mathbb{R}$. -/
theorem summable_survivalFun_minOrderStatMeasure_mul (μ : ℕ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] {p : ℕ → ℝ}
    (hp_nonneg : ∀ n ∈ posNatSet, 0 ≤ p n)
    (hp_sum : Summable (fun n : ℕ ↦ if 1 ≤ n then p n else 0)) (x : ℝ) :
    Summable (fun n : ℕ ↦
      if 1 ≤ n then survivalFun (minOrderStatMeasure μ n) x * p n else 0) := by
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hp_sum
  · split_ifs with hn
    · exact mul_nonneg (survivalFun_nonneg _ x) (hp_nonneg n (mem_posNatSet.mpr hn))
    · exact le_rfl
  · split_ifs with hn
    · have : IsProbabilityMeasure (minOrderStatMeasure μ n) :=
        isProbabilityMeasure_minOrderStatMeasure μ hn
      calc survivalFun (minOrderStatMeasure μ n) x * p n
          ≤ 1 * p n :=
            mul_le_mul_of_nonneg_right (survivalFun_le_one _ x)
              (hp_nonneg n (mem_posNatSet.mpr hn))
        _ = p n := one_mul (p n)
    · exact le_rfl

/-- For any measure sequence $\mu$ and summable nonnegative weights $p(n)$ on
$\mathcal{N}^+$, the sample-maximum CDF mixture series $\sum_{n=1}^\infty F_{n:n}(x) p(n)$ is
summable at every $x \in \mathbb{R}$. -/
theorem summable_cdf_maxOrderStatMeasure_mul (μ : ℕ → Measure ℝ) {p : ℕ → ℝ}
    (hp_nonneg : ∀ n ∈ posNatSet, 0 ≤ p n)
    (hp_sum : Summable (fun n : ℕ ↦ if 1 ≤ n then p n else 0)) (x : ℝ) :
    Summable (fun n : ℕ ↦
      if 1 ≤ n then cdf (maxOrderStatMeasure μ n) x * p n else 0) := by
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hp_sum
  · split_ifs with hn
    · exact mul_nonneg (cdf_nonneg _ x) (hp_nonneg n (mem_posNatSet.mpr hn))
    · exact le_rfl
  · split_ifs with hn
    · calc cdf (maxOrderStatMeasure μ n) x * p n
          ≤ 1 * p n :=
            mul_le_mul_of_nonneg_right (cdf_le_one _ x)
              (hp_nonneg n (mem_posNatSet.mpr hn))
        _ = p n := one_mul (p n)
    · exact le_rfl

/-! ## Theorem 3.1: Hazard Rate Ordering for Random Minima -/

/-- Equivalence between `IsRR2KernelOn barG₁ M I` and the pairwise hazard rate ordering
$\bar G_{1:n_1} \ge_{hr} \bar G_{1:n_2}$ (`SurvivalHazardRateLeOn (barG₁ n₂) (barG₁ n₁) I`) for
$n_1 \le n_2$ in $M$ (`manuscript_revised__1_.tex`, line 321). -/
theorem isRR2KernelOn_iff_survivalHazardRateLeOn {barG₁ : ℕ → ℝ → ℝ} {M : Set ℕ} {I : Set ℝ} :
    IsRR2KernelOn barG₁ M I ↔
      ∀ ⦃n₁ : ℕ⦄, n₁ ∈ M → ∀ ⦃n₂ : ℕ⦄, n₂ ∈ M → n₁ ≤ n₂ →
        SurvivalHazardRateLeOn (barG₁ n₂) (barG₁ n₁) I := by
  simp only [isRR2KernelOn_iff, survivalHazardRateLeOn_iff]
  constructor
  · intro h n₁ hn₁ n₂ hn₂ hn s hs t ht hst
    have hrr := h hn₁ hn₂ hn hs ht hst
    linarith
  · intro h n₁ hn₁ n₂ hn₂ hn s hs t ht hst
    have hhr := h hn₁ hn₂ hn hs ht hst
    linarith

/-- **Theorem 3.1 on a support subset $M \subseteq \mathcal{N}^+$ and domain $I \subseteq
\mathbb{R}$ (`\label{th1}`, `manuscript_revised__1_.tex`, lines 309–322)**:
Let $\bar F_{1:n}$ and $\bar G_{1:n}$ be survival functions on $I$ with $\bar F_{1:n} \ge 0$ and
$\bar G_{1:n} > 0$ for $n \in M$, and let $N$ have probability mass function $p(n) \ge 0$ supported
on $M \subseteq \mathcal{N}^+$ with $\exists n \in M, p(n) > 0$. If:
1. $n \mapsto \bar F_{1:n}(x) / \bar G_{1:n}(x)$ is increasing (`MonotoneOn`) on $M$ for each
   $x \in I$;
2. $(n, x) \mapsto \bar G_{1:n}(x)$ is $RR_2$ on $M \times I$ (equivalently,
   $Y_{1:n_1} \ge_{hr} Y_{1:n_2}$ for $n_1 \le n_2$ in $M$);
3. $X_{1:n} \le_{hr} Y_{1:n}$ on $I$ (`SurvivalHazardRateLeOn (barF₁ n) (barG₁ n) I`) for all
   $n \in M$;
then $X_{1:N} \le_{hr} Y_{1:N}$ on $I$
(`SurvivalHazardRateLeOn (randomMixtureFun barF₁ p) (randomMixtureFun barG₁ p) I`). -/
theorem theorem3_1_randomMin_hazardRateLe_on_set {barF₁ barG₁ : ℕ → ℝ → ℝ} {p : ℕ → ℝ}
    {M : Set ℕ} {I : Set ℝ} (hM : M ⊆ posNatSet)
    (hF₁_nonneg : ∀ n ∈ M, ∀ x ∈ I, 0 ≤ barF₁ n x)
    (hG₁_pos : ∀ n ∈ M, ∀ x ∈ I, 0 < barG₁ n x)
    (hp_nonneg : ∀ n ∈ M, 0 ≤ p n)
    (hp_supp : ∀ n ∈ posNatSet, n ∉ M → p n = 0)
    (hp_pos : ∃ n ∈ M, 0 < p n)
    (hsum_F : ∀ x ∈ I, Summable (fun n : ℕ ↦ if 1 ≤ n then barF₁ n x * p n else 0))
    (hsum_G : ∀ x ∈ I, Summable (fun n : ℕ ↦ if 1 ≤ n then barG₁ n x * p n else 0))
    (h_ratio_inc_n : ∀ x ∈ I, MonotoneOn (fun n ↦ barF₁ n x / barG₁ n x) M)
    (hG₁_rr2 : IsRR2KernelOn barG₁ M I)
    (h_hr : ∀ n ∈ M, SurvivalHazardRateLeOn (barF₁ n) (barG₁ n) I) :
    SurvivalHazardRateLeOn (randomMixtureFun barF₁ p) (randomMixtureFun barG₁ p) I := by
  have hG_mix_pos : ∀ x ∈ I, 0 < randomMixtureFun barG₁ p x := by
    intro x hx
    rcases hp_pos with ⟨n₀, hn₀M, hpn₀⟩
    rw [randomMixtureFun_apply]
    have hn₀_le : 1 ≤ n₀ := mem_posNatSet.mp (hM hn₀M)
    have hterm_pos : 0 < (if 1 ≤ n₀ then barG₁ n₀ x * p n₀ else 0) := by
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn₀_le h)]
      exact mul_pos (hG₁_pos n₀ hn₀M x hx) hpn₀
    have hterm_le : (if 1 ≤ n₀ then barG₁ n₀ x * p n₀ else 0) ≤
        ∑' n : ℕ, if 1 ≤ n then barG₁ n x * p n else 0 := by
      refine (hsum_G x hx).le_tsum n₀ fun n _ ↦ ?_
      split_ifs with hn
      · by_cases hnM : n ∈ M
        · exact mul_nonneg (le_of_lt (hG₁_pos n hnM x hx)) (hp_nonneg n hnM)
        · simp [hp_supp n (mem_posNatSet.mpr hn) hnM]
      · exact le_rfl
    exact lt_of_lt_of_le hterm_pos hterm_le
  have hF_mix_nonneg : ∀ x ∈ I, 0 ≤ randomMixtureFun barF₁ p x := by
    intro x hx
    rw [randomMixtureFun_apply]
    refine tsum_nonneg fun n ↦ ?_
    split_ifs with hn
    · by_cases hnM : n ∈ M
      · exact mul_nonneg (hF₁_nonneg n hnM x hx) (hp_nonneg n hnM)
      · simp [hp_supp n (mem_posNatSet.mpr hn) hnM]
    · exact le_rfl
  rw [survivalHazardRateLeOn_iff_antitoneOn_div hG_mix_pos,
    ← forall_changesSignPosToNegOn_sub_mul_iff_antitoneOn_div hF_mix_nonneg hG_mix_pos]
  intro c _hc
  have h_aux_anti : ∀ n ∈ M, AntitoneOn (fun x ↦ barF₁ n x / barG₁ n x - c) I := by
    intro n hn
    have h_div_anti : AntitoneOn (fun x ↦ barF₁ n x / barG₁ n x) I :=
      (survivalHazardRateLeOn_iff_antitoneOn_div (hG₁_pos n hn)).mp (h_hr n hn)
    intro x₁ hx₁ x₂ hx₂ hx
    linarith [h_div_anti hx₁ hx₂ hx]
  have h_aux_sign : ∀ x ∈ I, ChangesSignNegToPosOn (fun n ↦ barF₁ n x / barG₁ n x - c) M :=
    fun x hx ↦ changesSignNegToPosOn_sub_of_monotoneOn (h_ratio_inc_n x hx) c
  have h_term_eq : ∀ x ∈ I, ∀ n : ℕ,
      (if 1 ≤ n then barF₁ n x * p n else 0) - c * (if 1 ≤ n then barG₁ n x * p n else 0) =
        if 1 ≤ n then (barF₁ n x / barG₁ n x - c) * (barG₁ n x * p n) else 0 := by
    intro x hx n
    split_ifs with hn
    · by_cases hnM : n ∈ M
      · have hgn_ne : barG₁ n x ≠ 0 := ne_of_gt (hG₁_pos n hnM x hx)
        calc barF₁ n x * p n - c * (barG₁ n x * p n)
            = (barF₁ n x / barG₁ n x * barG₁ n x - c * barG₁ n x) * p n := by
              rw [div_mul_cancel₀ _ hgn_ne]
              ring
          _ = (barF₁ n x / barG₁ n x - c) * (barG₁ n x * p n) := by ring
      · simp [hp_supp n (mem_posNatSet.mpr hn) hnM]
    · ring
  have h_sum_aux : ∀ x ∈ I,
      Summable (fun n : ℕ ↦
        if 1 ≤ n then (barF₁ n x / barG₁ n x - c) * (barG₁ n x * p n) else 0) :=
    fun x hx ↦ ((hsum_F x hx).sub ((hsum_G x hx).mul_left c)).congr (h_term_eq x hx)
  have h_tsum_aux : ∀ x ∈ I,
      randomMixtureFun barF₁ p x - c * randomMixtureFun barG₁ p x =
        ∑' n : ℕ, if 1 ≤ n then (barF₁ n x / barG₁ n x - c) * (barG₁ n x * p n) else 0 := by
    intro x hx
    rw [randomMixtureFun_apply, randomMixtureFun_apply, ← (hsum_G x hx).tsum_mul_left c,
      ← (hsum_F x hx).tsum_sub ((hsum_G x hx).mul_left c)]
    exact tsum_congr (h_term_eq x hx)
  have h_prop1 := proposition3_1_weighted_on_set hG₁_pos hG₁_rr2 hp_nonneg hp_supp
    h_aux_sign h_aux_anti h_sum_aux
  rw [changesSignPosToNegOn_iff] at h_prop1 ⊢
  intro x₁ hx₁ x₂ hx₂ hx
  rw [h_tsum_aux x₁ hx₁, h_tsum_aux x₂ hx₂]
  exact h_prop1 hx₁ hx₂ hx

/-- **Theorem 3.1 on a general domain $I \subseteq \mathbb{R}$ (`\label{th1}`,
`manuscript_revised__1_.tex`, lines 309–322)**. -/
theorem theorem3_1_randomMin_hazardRateLe_on {barF₁ barG₁ : ℕ → ℝ → ℝ} {p : ℕ → ℝ} {I : Set ℝ}
    (hF₁_nonneg : ∀ n ∈ posNatSet, ∀ x ∈ I, 0 ≤ barF₁ n x)
    (hG₁_pos : ∀ n ∈ posNatSet, ∀ x ∈ I, 0 < barG₁ n x)
    (hp_nonneg : ∀ n ∈ posNatSet, 0 ≤ p n)
    (hp_pos : ∃ n ∈ posNatSet, 0 < p n)
    (hsum_F : ∀ x ∈ I, Summable (fun n : ℕ ↦ if 1 ≤ n then barF₁ n x * p n else 0))
    (hsum_G : ∀ x ∈ I, Summable (fun n : ℕ ↦ if 1 ≤ n then barG₁ n x * p n else 0))
    (h_ratio_inc_n : ∀ x ∈ I, MonotoneOn (fun n ↦ barF₁ n x / barG₁ n x) posNatSet)
    (hG₁_rr2 : IsRR2KernelOn barG₁ posNatSet I)
    (h_hr : ∀ n ∈ posNatSet, SurvivalHazardRateLeOn (barF₁ n) (barG₁ n) I) :
    SurvivalHazardRateLeOn (randomMixtureFun barF₁ p) (randomMixtureFun barG₁ p) I :=
  theorem3_1_randomMin_hazardRateLe_on_set Subset.rfl hF₁_nonneg hG₁_pos hp_nonneg
    (fun _ hn hnot ↦ absurd hn hnot) hp_pos hsum_F hsum_G h_ratio_inc_n hG₁_rr2 h_hr

/-- **Theorem 3.1 on $[0, \infty)$ (`\label{th1}`, `manuscript_revised__1_.tex`,
lines 309–311)**. -/
theorem theorem3_1_randomMin_hazardRateLe {barF₁ barG₁ : ℕ → ℝ → ℝ} {p : ℕ → ℝ}
    (hF₁_nonneg : ∀ n ∈ posNatSet, ∀ x ∈ Set.Ici 0, 0 ≤ barF₁ n x)
    (hG₁_pos : ∀ n ∈ posNatSet, ∀ x ∈ Set.Ici 0, 0 < barG₁ n x)
    (hp_nonneg : ∀ n ∈ posNatSet, 0 ≤ p n)
    (hp_pos : ∃ n ∈ posNatSet, 0 < p n)
    (hsum_F : ∀ x ∈ Set.Ici 0, Summable (fun n : ℕ ↦ if 1 ≤ n then barF₁ n x * p n else 0))
    (hsum_G : ∀ x ∈ Set.Ici 0, Summable (fun n : ℕ ↦ if 1 ≤ n then barG₁ n x * p n else 0))
    (h_ratio_inc_n : ∀ x ∈ Set.Ici 0, MonotoneOn (fun n ↦ barF₁ n x / barG₁ n x) posNatSet)
    (hG₁_rr2 : IsRR2KernelOn barG₁ posNatSet (Set.Ici 0))
    (h_hr : ∀ n ∈ posNatSet, SurvivalHazardRateLeOn (barF₁ n) (barG₁ n) (Set.Ici 0)) :
    SurvivalHazardRateLeOn (randomMixtureFun barF₁ p) (randomMixtureFun barG₁ p) (Set.Ici 0) :=
  theorem3_1_randomMin_hazardRateLe_on hF₁_nonneg hG₁_pos hp_nonneg hp_pos hsum_F hsum_G
    h_ratio_inc_n hG₁_rr2 h_hr

/-- **Canonical measure-level Theorem 3.1 (`\label{th1}`, `manuscript_revised__1_.tex`,
lines 309–322)**:
For independent non-identical random variables with marginal laws $\mu_i$ and $\nu_i$, Theorem 2.1
(`isRR2KernelOn_survivalFun_minOrderStatMeasure_univ ν`) automatically supplies the $RR_2$
property of $(n, x) \mapsto \bar G_{1:n}(x)$ with no external $RR_2$ hypothesis. Thus if
$n \mapsto \bar F_{1:n}(x) / \bar G_{1:n}(x)$ is increasing (`MonotoneOn`) on $\mathcal{N}^+$ for
each $x \in I \subseteq [0, \infty)$ and $X_{1:n} \le_{hr} Y_{1:n}$
(`HazardRateLe (minOrderStatMeasure μ n) (minOrderStatMeasure ν n)`) holds for all
$n \in \mathcal{N}^+$, then $X_{1:N} \le_{hr} Y_{1:N}$ on $I$
(`SurvivalHazardRateLeOn (randomMinSurvival μ p) (randomMinSurvival ν p) I`). -/
theorem theorem3_1_randomMin_hazardRateLe_measure (μ ν : ℕ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    {p : ℕ → ℝ} {I : Set ℝ} (hI : I ⊆ Set.Ici 0)
    (hν_pos : ∀ n ∈ posNatSet, ∀ x ∈ I, 0 < survivalFun (minOrderStatMeasure ν n) x)
    (hp_nonneg : ∀ n ∈ posNatSet, 0 ≤ p n)
    (hp_pos : ∃ n ∈ posNatSet, 0 < p n)
    (hp_sum : Summable (fun n : ℕ ↦ if 1 ≤ n then p n else 0))
    (h_ratio_inc_n : ∀ x ∈ I,
      MonotoneOn
        (fun n ↦ survivalFun (minOrderStatMeasure μ n) x /
          survivalFun (minOrderStatMeasure ν n) x)
        posNatSet)
    (h_hr : ∀ n ∈ posNatSet, HazardRateLe (minOrderStatMeasure μ n) (minOrderStatMeasure ν n)) :
    SurvivalHazardRateLeOn (randomMinSurvival μ p) (randomMinSurvival ν p) I := by
  refine theorem3_1_randomMin_hazardRateLe_on
    (fun n _ x _ ↦ survivalFun_nonneg _ x)
    hν_pos hp_nonneg hp_pos
    (fun x _ ↦ summable_survivalFun_minOrderStatMeasure_mul μ hp_nonneg hp_sum x)
    (fun x _ ↦ summable_survivalFun_minOrderStatMeasure_mul ν hp_nonneg hp_sum x)
    h_ratio_inc_n
    (isRR2KernelOn_iff.mpr fun n₁ hn₁ n₂ hn₂ hle s _ t _ hst ↦
      isRR2KernelOn_iff.mp (isRR2KernelOn_survivalFun_minOrderStatMeasure_univ ν)
        hn₁ hn₂ hle trivial trivial hst)
    (fun n hn ↦ survivalHazardRateLeOn_iff.mpr fun s hs t _ hst ↦
      (hazardRateLe_iff.mp (h_hr n hn)) (hI hs) hst)

/-! ## Example 1 (`\label{eq4}`, lines 325–345): Heterogeneous Location Family -/

/-- The sample-minimum survival function
$\bar F_{1:n}(x) = \prod_{i=1}^n \bar F(x - \lambda_i)$ for independent location-shifted random
variables $X_i \sim \bar F(x - \lambda_i)$ (equation `\label{eq4}`,
`manuscript_revised__1_.tex`, lines 327–329). -/
noncomputable def locMinSurvival (barF : ℝ → ℝ) (shift : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∏ i ∈ Finset.Icc 1 n, barF (x - shift i)

theorem locMinSurvival_def (barF : ℝ → ℝ) (shift : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    locMinSurvival barF shift n x = ∏ i ∈ Finset.Icc 1 n, barF (x - shift i) := by rfl

@[simp]
theorem locMinSurvival_apply (barF : ℝ → ℝ) (shift : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    locMinSurvival barF shift n x = ∏ i ∈ Finset.Icc 1 n, barF (x - shift i) := by rfl

/-- The sample-minimum hazard (failure) rate function
$r_{1:n}(x) = \sum_{i=1}^n r(x - \lambda_i)$ for independent location-shifted random variables
$X_i \sim \bar F(x - \lambda_i)$ with baseline failure rate $r$ (equation `\label{eq5}`,
`manuscript_revised__1_.tex`, lines 331–333). -/
noncomputable def locMinHazard (r : ℝ → ℝ) (shift : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 n, r (x - shift i)

theorem locMinHazard_def (r : ℝ → ℝ) (shift : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    locMinHazard r shift n x = ∑ i ∈ Finset.Icc 1 n, r (x - shift i) := by rfl

@[simp]
theorem locMinHazard_apply (r : ℝ → ℝ) (shift : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    locMinHazard r shift n x = ∑ i ∈ Finset.Icc 1 n, r (x - shift i) := by rfl

theorem locMinSurvival_zero (barF : ℝ → ℝ) (shift : ℕ → ℝ) (x : ℝ) :
    locMinSurvival barF shift 0 x = 1 := by
  rw [locMinSurvival_apply, Finset.Icc_eq_empty (by omega), Finset.prod_empty]

theorem locMinHazard_zero (r : ℝ → ℝ) (shift : ℕ → ℝ) (x : ℝ) :
    locMinHazard r shift 0 x = 0 := by
  rw [locMinHazard_apply, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

theorem locMinSurvival_succ (barF : ℝ → ℝ) (shift : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    locMinSurvival barF shift (n + 1) x =
      locMinSurvival barF shift n x * barF (x - shift (n + 1)) := by
  rw [locMinSurvival_apply, locMinSurvival_apply,
    ← Finset.insert_Icc_right_eq_Icc_add_one (Nat.le_add_left 1 n),
    Finset.prod_insert (by simp), mul_comm]

theorem locMinHazard_succ (r : ℝ → ℝ) (shift : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    locMinHazard r shift (n + 1) x =
      locMinHazard r shift n x + r (x - shift (n + 1)) := by
  rw [locMinHazard_apply, locMinHazard_apply,
    ← Finset.insert_Icc_right_eq_Icc_add_one (Nat.le_add_left 1 n),
    Finset.sum_insert (by simp), add_comm]

/-- Strict positivity of `locMinSurvival barF shift n x` when each shifted baseline survival value
$\bar F(x - \lambda_i)$ is strictly positive. -/
theorem locMinSurvival_pos {barF : ℝ → ℝ} {shift : ℕ → ℝ} {n : ℕ} {x : ℝ}
    (hpos : ∀ i ∈ Finset.Icc 1 n, 0 < barF (x - shift i)) :
    0 < locMinSurvival barF shift n x := by
  rw [locMinSurvival_apply]
  exact Finset.prod_pos hpos

/-- **Example 1, Equations (3.4)–(3.5) Derivative Link (`\label{eq4}`,
`manuscript_revised__1_.tex`, lines 327–333)**:
If the baseline survival function $\bar F$ has derivative $\bar F'(u) = -r(u) \bar F(u)$ at each
shifted point $u = x - \lambda_i$ ($i = 1, \dots, n$), then the sample-minimum survival function
$\bar F_{1:n}(x) = \prod_{i=1}^n \bar F(x - \lambda_i)$ has derivative
$\bar F'_{1:n}(x) = -r_{1:n}(x) \bar F_{1:n}(x)$, so its hazard rate is
$r_{1:n}(x) = \sum_{i=1}^n r(x - \lambda_i)$. -/
theorem hasDerivAt_locMinSurvival {barF r : ℝ → ℝ} {shift : ℕ → ℝ} (n : ℕ) {x : ℝ}
    (hderiv : ∀ i ∈ Finset.Icc 1 n,
      HasDerivAt barF (-r (x - shift i) * barF (x - shift i)) (x - shift i)) :
    HasDerivAt (locMinSurvival barF shift n)
      (-locMinHazard r shift n x * locMinSurvival barF shift n x) x := by
  induction n with
  | zero =>
    have h_eq : locMinSurvival barF shift 0 = fun _ ↦ (1 : ℝ) := by
      ext t
      exact locMinSurvival_zero barF shift t
    rw [locMinHazard_zero, locMinSurvival_zero, h_eq, neg_zero, zero_mul]
    exact hasDerivAt_const x (1 : ℝ)
  | succ n ih =>
    have ih' := ih fun i hi ↦ hderiv i
      (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
        le_trans (Finset.mem_Icc.mp hi).2 (Nat.le_succ n)⟩)
    have hlast_mem : n + 1 ∈ Finset.Icc 1 (n + 1) :=
      Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 n, le_rfl⟩
    have hlast_d : HasDerivAt (fun t ↦ barF (t - shift (n + 1)))
        (-r (x - shift (n + 1)) * barF (x - shift (n + 1))) x := by
      have h1 := (hderiv (n + 1) hlast_mem).comp x
        ((hasDerivAt_id x).sub_const (shift (n + 1)))
      rw [mul_one] at h1
      exact h1
    have h_prod : HasDerivAt
        (fun t ↦ locMinSurvival barF shift n t * barF (t - shift (n + 1)))
        (-locMinHazard r shift n x * locMinSurvival barF shift n x *
            barF (x - shift (n + 1)) +
          locMinSurvival barF shift n x *
            (-r (x - shift (n + 1)) * barF (x - shift (n + 1)))) x :=
      ih'.mul hlast_d
    have h_fun : (fun t ↦ locMinSurvival barF shift n t * barF (t - shift (n + 1))) =
        locMinSurvival barF shift (n + 1) := by
      ext t
      exact (locMinSurvival_succ barF shift n t).symm
    rw [h_fun] at h_prod
    convert h_prod using 1
    rw [locMinHazard_succ, locMinSurvival_succ]
    ring

/-- **Example 1, Failure Rate Comparison (`\label{eq5}`, `manuscript_revised__1_.tex`,
lines 335–336)**:
If the baseline failure rate $r$ is decreasing (`AntitoneOn`) on $S$ and $\mu_i \le \lambda_i$ for
$i \in \{1, \dots, n\}$, then $r(x - \lambda_i) \ge r(x - \mu_i)$ for each $i$, and hence
$r_{1:n}(x) = \sum_{i=1}^n r(x - \lambda_i) \ge \sum_{i=1}^n r(x - \mu_i) = s_{1:n}(x)$. -/
theorem locMinHazard_le_of_antitoneOn {r : ℝ → ℝ} {lam mu : ℕ → ℝ} {S : Set ℝ}
    (hr_anti : AntitoneOn r S) {n : ℕ} {x : ℝ}
    (h_shift : ∀ i ∈ Finset.Icc 1 n, mu i ≤ lam i)
    (h_mem : ∀ i ∈ Finset.Icc 1 n, x - lam i ∈ S ∧ x - mu i ∈ S) :
    locMinHazard r mu n x ≤ locMinHazard r lam n x := by
  rw [locMinHazard_apply, locMinHazard_apply]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hle : x - lam i ≤ x - mu i := by linarith [h_shift i hi]
  exact hr_anti (h_mem i hi).1 (h_mem i hi).2 hle

/-- **Example 1, Sample-Minimum Hazard Rate Dominance $X_{1:n} \le_{hr} Y_{1:n}$
(`manuscript_revised__1_.tex`, lines 335–337)**:
Under the conditions of Example 1 (baseline survival $\bar F > 0$ with derivative
$-r(u) \bar F(u)$, decreasing failure rate $r$, and $\mu_i \le \lambda_i$), the failure rate
inequality $r_{1:n}(x) \ge s_{1:n}(x)$ implies $X_{1:n} \le_{hr} Y_{1:n}$ on any convex domain
$I \subseteq \mathbb{R}$. -/
theorem survivalHazardRateLeOn_locMinSurvival {barF r : ℝ → ℝ} {lam mu : ℕ → ℝ}
    {S I : Set ℝ} (hI_conv : Convex ℝ I)
    (hbarF_pos : ∀ u ∈ S, 0 < barF u)
    (hbarF_deriv : ∀ u ∈ S, HasDerivAt barF (-r u * barF u) u)
    (hr_anti : AntitoneOn r S) {n : ℕ}
    (h_shift : ∀ i ∈ Finset.Icc 1 n, mu i ≤ lam i)
    (h_mem : ∀ x ∈ I, ∀ i ∈ Finset.Icc 1 n, x - lam i ∈ S ∧ x - mu i ∈ S) :
    SurvivalHazardRateLeOn (locMinSurvival barF lam n) (locMinSurvival barF mu n) I := by
  have hG_pos : ∀ x ∈ I, 0 < locMinSurvival barF mu n x :=
    fun x hx ↦ locMinSurvival_pos fun i hi ↦ hbarF_pos _ (h_mem x hx i hi).2
  rw [survivalHazardRateLeOn_iff_antitoneOn_div hG_pos]
  have h_ratio_deriv : ∀ x ∈ I,
      HasDerivAt (fun t ↦ locMinSurvival barF lam n t / locMinSurvival barF mu n t)
        ((-(locMinHazard r lam n x - locMinHazard r mu n x) *
            locMinSurvival barF lam n x * locMinSurvival barF mu n x) /
          (locMinSurvival barF mu n x) ^ 2) x := by
    intro x hx
    have hF_d : HasDerivAt (locMinSurvival barF lam n)
        (-locMinHazard r lam n x * locMinSurvival barF lam n x) x :=
      hasDerivAt_locMinSurvival n fun i hi ↦ hbarF_deriv _ (h_mem x hx i hi).1
    have hG_d : HasDerivAt (locMinSurvival barF mu n)
        (-locMinHazard r mu n x * locMinSurvival barF mu n x) x :=
      hasDerivAt_locMinSurvival n fun i hi ↦ hbarF_deriv _ (h_mem x hx i hi).2
    have hdiv := hF_d.div hG_d (ne_of_gt (hG_pos x hx))
    convert hdiv using 1
    ring
  refine antitoneOn_of_deriv_nonpos hI_conv
    (fun x hx ↦ (h_ratio_deriv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (h_ratio_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    fun x hx ↦ ?_
  have hxI : x ∈ I := interior_subset hx
  rw [(h_ratio_deriv x hxI).deriv]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
  have hF_pos : 0 < locMinSurvival barF lam n x :=
    locMinSurvival_pos fun i hi ↦ hbarF_pos _ (h_mem x hxI i hi).1
  have h_haz_le : locMinHazard r mu n x ≤ locMinHazard r lam n x :=
    locMinHazard_le_of_antitoneOn hr_anti h_shift (h_mem x hxI)
  have h_prod_pos : 0 < locMinSurvival barF lam n x * locMinSurvival barF mu n x :=
    mul_pos hF_pos (hG_pos x hxI)
  nlinarith

/-- **Example 1, Ratio Product Identity (`manuscript_revised__1_.tex`, line 339)**:
$\frac{\bar F_{1:n}(x)}{\bar G_{1:n}(x)} =
\prod_{i=1}^n \frac{\bar F(x - \lambda_i)}{\bar F(x - \mu_i)}$. -/
theorem locMinSurvival_div_eq_prod (barF : ℝ → ℝ) (lam mu : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    locMinSurvival barF lam n x / locMinSurvival barF mu n x =
      ∏ i ∈ Finset.Icc 1 n, (barF (x - lam i) / barF (x - mu i)) := by
  rw [locMinSurvival_apply, locMinSurvival_apply, Finset.prod_div_distrib]

private theorem locMinSurvival_div_le_of_le {barF : ℝ → ℝ} {lam mu : ℕ → ℝ} {S : Set ℝ}
    (hbarF_pos : ∀ u ∈ S, 0 < barF u) (hbarF_anti : AntitoneOn barF S)
    {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) {x : ℝ}
    (h_shift : ∀ i ∈ Finset.Icc 1 n₂, mu i ≤ lam i)
    (h_mem : ∀ i ∈ Finset.Icc 1 n₂, x - lam i ∈ S ∧ x - mu i ∈ S) :
    locMinSurvival barF lam n₁ x / locMinSurvival barF mu n₁ x ≤
      locMinSurvival barF lam n₂ x / locMinSurvival barF mu n₂ x := by
  induction n₂, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ m hnm ih =>
    have hm_sub : ∀ i ∈ Finset.Icc 1 m, i ∈ Finset.Icc 1 (m + 1) := fun i hi ↦
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
        le_trans (Finset.mem_Icc.mp hi).2 (Nat.le_succ m)⟩
    have ih' := ih (fun i hi ↦ h_shift i (hm_sub i hi)) (fun i hi ↦ h_mem i (hm_sub i hi))
    have h_step_ratio :
        locMinSurvival barF lam (m + 1) x / locMinSurvival barF mu (m + 1) x =
          (locMinSurvival barF lam m x / locMinSurvival barF mu m x) *
            (barF (x - lam (m + 1)) / barF (x - mu (m + 1))) := by
      rw [locMinSurvival_succ, locMinSurvival_succ, mul_div_mul_comm]
    rw [h_step_ratio]
    have hm1_mem : m + 1 ∈ Finset.Icc 1 (m + 1) :=
      Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 m, le_rfl⟩
    have hm_ratio_nonneg :
        0 ≤ locMinSurvival barF lam m x / locMinSurvival barF mu m x :=
      div_nonneg
        (le_of_lt (locMinSurvival_pos fun i hi ↦ hbarF_pos _ (h_mem i (hm_sub i hi)).1))
        (le_of_lt (locMinSurvival_pos fun i hi ↦ hbarF_pos _ (h_mem i (hm_sub i hi)).2))
    have h_factor_ge_one : 1 ≤ barF (x - lam (m + 1)) / barF (x - mu (m + 1)) := by
      rw [one_le_div (hbarF_pos _ (h_mem (m + 1) hm1_mem).2)]
      exact hbarF_anti (h_mem (m + 1) hm1_mem).1 (h_mem (m + 1) hm1_mem).2
        (by linarith [h_shift (m + 1) hm1_mem])
    exact le_trans ih' (le_mul_of_one_le_right hm_ratio_nonneg h_factor_ge_one)

/-- **Example 1, Monotonicity of $\bar F_{1:n}(x) / \bar G_{1:n}(x)$ in $n$
(`manuscript_revised__1_.tex`, lines 338–340)**:
If $\bar F$ is decreasing (`AntitoneOn`) and positive on $S$, and $\mu_i \le \lambda_i$ for
$i \in \{1, \dots, N_{\max}\}$, then $\bar F(x - \lambda_i) \ge \bar F(x - \mu_i)$, so
$n \mapsto \bar F_{1:n}(x) / \bar G_{1:n}(x)$ is increasing (`MonotoneOn`) in $n$. -/
theorem monotoneOn_locMinSurvival_div_nat {barF : ℝ → ℝ} {lam mu : ℕ → ℝ} {S : Set ℝ}
    {M : Set ℕ} (hbarF_pos : ∀ u ∈ S, 0 < barF u) (hbarF_anti : AntitoneOn barF S) {x : ℝ}
    (h_shift : ∀ n ∈ M, ∀ i ∈ Finset.Icc 1 n, mu i ≤ lam i)
    (h_mem : ∀ n ∈ M, ∀ i ∈ Finset.Icc 1 n, x - lam i ∈ S ∧ x - mu i ∈ S) :
    MonotoneOn (fun n ↦ locMinSurvival barF lam n x / locMinSurvival barF mu n x) M :=
  fun _ _ n₂ hn₂ hle ↦
    locMinSurvival_div_le_of_le hbarF_pos hbarF_anti hle (h_shift n₂ hn₂) (h_mem n₂ hn₂)

private theorem locMinSurvival_mul_prod_Icc_of_le (barF : ℝ → ℝ) (shift : ℕ → ℝ)
    {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) (x : ℝ) :
    locMinSurvival barF shift n₁ x *
        (∏ i ∈ Finset.Icc (n₁ + 1) n₂, barF (x - shift i)) =
      locMinSurvival barF shift n₂ x := by
  induction n₂, hle using Nat.le_induction with
  | base =>
    rw [Finset.Icc_eq_empty (by omega), Finset.prod_empty, mul_one]
  | succ m hnm ih =>
    rw [locMinSurvival_succ, ← ih,
      ← Finset.insert_Icc_right_eq_Icc_add_one (Nat.succ_le_succ hnm),
      Finset.prod_insert (by simp)]
    ring

/-- **Example 1, Cross-Sample-Size Ratio Identity (`manuscript_revised__1_.tex`,
lines 341–344)**:
For $n_1 \le n_2$,
$\frac{\bar G_{1:n_1}(x)}{\bar G_{1:n_2}(x)} =
\frac{1}{\prod_{i=n_1+1}^{n_2} \bar F(x - \mu_i)}$. -/
theorem locMinSurvival_div_of_le {barF : ℝ → ℝ} {mu : ℕ → ℝ} {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂)
    {x : ℝ} (hpos : ∀ i ∈ Finset.Icc 1 n₂, 0 < barF (x - mu i)) :
    locMinSurvival barF mu n₁ x / locMinSurvival barF mu n₂ x =
      1 / ∏ i ∈ Finset.Icc (n₁ + 1) n₂, barF (x - mu i) := by
  rw [← locMinSurvival_mul_prod_Icc_of_le barF mu hle x]
  have h1_ne : locMinSurvival barF mu n₁ x ≠ 0 :=
    ne_of_gt (locMinSurvival_pos fun i hi ↦ hpos i
      (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, le_trans (Finset.mem_Icc.mp hi).2 hle⟩))
  rw [div_mul_eq_div_div, div_self h1_ne]

private theorem prod_le_prod_of_nonneg {α : Type*} (s : Finset α)
    {f g : α → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_mem : a ∈ insert a s := Finset.mem_insert_self a s
    have hs_mem : ∀ i ∈ s, i ∈ insert a s := fun i hi ↦ Finset.mem_insert_of_mem hi
    exact mul_le_mul (hfg a ha_mem)
      (ih (fun i hi ↦ hf i (hs_mem i hi)) (fun i hi ↦ hfg i (hs_mem i hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (hs_mem i hi))
      (le_trans (hf a ha_mem) (hfg a ha_mem))

/-- **Example 1, Monotonicity of $\bar G_{1:n_1}(x) / \bar G_{1:n_2}(x)$ in $x$ for $n_1 \le n_2$
(`manuscript_revised__1_.tex`, lines 341–345)**:
If $\bar F$ is decreasing (`AntitoneOn`) and positive on $S$, then for $n_1 \le n_2$,
$x \mapsto \bar G_{1:n_1}(x) / \bar G_{1:n_2}(x) =
1 / \prod_{i=n_1+1}^{n_2} \bar F(x - \mu_i)$ is increasing (`MonotoneOn`) in $x \in I$. -/
theorem monotoneOn_locMinSurvival_div_of_le {barF : ℝ → ℝ} {mu : ℕ → ℝ} {S I : Set ℝ}
    (hbarF_pos : ∀ u ∈ S, 0 < barF u) (hbarF_anti : AntitoneOn barF S)
    {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂)
    (h_mem : ∀ x ∈ I, ∀ i ∈ Finset.Icc 1 n₂, x - mu i ∈ S) :
    MonotoneOn (fun x ↦ locMinSurvival barF mu n₁ x / locMinSurvival barF mu n₂ x) I := by
  intro x₁ hx₁ x₂ hx₂ hx
  dsimp only
  rw [locMinSurvival_div_of_le hle (fun i hi ↦ hbarF_pos _ (h_mem x₁ hx₁ i hi)),
    locMinSurvival_div_of_le hle (fun i hi ↦ hbarF_pos _ (h_mem x₂ hx₂ i hi))]
  have h_sub_mem : ∀ i ∈ Finset.Icc (n₁ + 1) n₂, i ∈ Finset.Icc 1 n₂ := fun i hi ↦ by
    have hi' := Finset.mem_Icc.mp hi
    exact Finset.mem_Icc.mpr ⟨by omega, hi'.2⟩
  have h_prod_pos1 : 0 < ∏ i ∈ Finset.Icc (n₁ + 1) n₂, barF (x₁ - mu i) :=
    Finset.prod_pos fun i hi ↦ hbarF_pos _ (h_mem x₁ hx₁ i (h_sub_mem i hi))
  have h_prod_pos2 : 0 < ∏ i ∈ Finset.Icc (n₁ + 1) n₂, barF (x₂ - mu i) :=
    Finset.prod_pos fun i hi ↦ hbarF_pos _ (h_mem x₂ hx₂ i (h_sub_mem i hi))
  rw [one_div_le_one_div h_prod_pos1 h_prod_pos2]
  exact prod_le_prod_of_nonneg (Finset.Icc (n₁ + 1) n₂)
    (fun i hi ↦ le_of_lt (hbarF_pos _ (h_mem x₂ hx₂ i (h_sub_mem i hi))))
    (fun i hi ↦ hbarF_anti (h_mem x₁ hx₁ i (h_sub_mem i hi))
      (h_mem x₂ hx₂ i (h_sub_mem i hi)) (by linarith))

/-- **Example 1, $RR_2$ Kernel Property of $\bar G_{1:n}(x)$
(`manuscript_revised__1_.tex`, lines 341–345)**:
$(n, x) \mapsto \bar G_{1:n}(x) = \prod_{i=1}^n \bar F(x - \mu_i)$ is $RR_2$ on $M \times I$. -/
theorem isRR2KernelOn_locMinSurvival {barF : ℝ → ℝ} {mu : ℕ → ℝ} {S I : Set ℝ} {M : Set ℕ}
    (hbarF_pos : ∀ u ∈ S, 0 < barF u) (hbarF_anti : AntitoneOn barF S)
    (h_mem : ∀ n ∈ M, ∀ x ∈ I, ∀ i ∈ Finset.Icc 1 n, x - mu i ∈ S) :
    IsRR2KernelOn (locMinSurvival barF mu) M I := by
  have hG_pos : ∀ n ∈ M, ∀ x ∈ I, 0 < locMinSurvival barF mu n x :=
    fun n hn x hx ↦ locMinSurvival_pos fun i hi ↦ hbarF_pos _ (h_mem n hn x hx i hi)
  rw [isRR2KernelOn_iff_monotoneOn_first_div hG_pos]
  intro n₁ _ n₂ hn₂ hle
  exact monotoneOn_locMinSurvival_div_of_le hbarF_pos hbarF_anti hle (h_mem n₂ hn₂)

/-- **Example 1, Main Conclusion (`manuscript_revised__1_.tex`, lines 325–345)**:
By Theorem 3.1, for heterogeneous location-family minimum order statistics
$X_{1:n} \sim \prod_{i=1}^n \bar F(x - \lambda_i)$ and
$Y_{1:n} \sim \prod_{i=1}^n \bar F(x - \mu_i)$ with decreasing failure rate $r$ and
$\mu_i \le \lambda_i$, the random-sample-size minima satisfy $X_{1:N} \le_{hr} Y_{1:N}$ on $I$. -/
theorem example1_randomMin_hazardRateLe {barF r : ℝ → ℝ} {lam mu : ℕ → ℝ} {p : ℕ → ℝ}
    {M : Set ℕ} {S I : Set ℝ} (hM : M ⊆ posNatSet) (hI_conv : Convex ℝ I)
    (hbarF_pos : ∀ u ∈ S, 0 < barF u)
    (hbarF_deriv : ∀ u ∈ S, HasDerivAt barF (-r u * barF u) u)
    (hbarF_anti : AntitoneOn barF S)
    (hr_anti : AntitoneOn r S)
    (h_shift : ∀ n ∈ M, ∀ i ∈ Finset.Icc 1 n, mu i ≤ lam i)
    (h_mem : ∀ n ∈ M, ∀ x ∈ I, ∀ i ∈ Finset.Icc 1 n, x - lam i ∈ S ∧ x - mu i ∈ S)
    (hp_nonneg : ∀ n ∈ M, 0 ≤ p n)
    (hp_supp : ∀ n ∈ posNatSet, n ∉ M → p n = 0)
    (hp_pos : ∃ n ∈ M, 0 < p n)
    (hsum_F : ∀ x ∈ I,
      Summable (fun n : ℕ ↦ if 1 ≤ n then locMinSurvival barF lam n x * p n else 0))
    (hsum_G : ∀ x ∈ I,
      Summable (fun n : ℕ ↦ if 1 ≤ n then locMinSurvival barF mu n x * p n else 0)) :
    SurvivalHazardRateLeOn
      (randomMixtureFun (locMinSurvival barF lam) p)
      (randomMixtureFun (locMinSurvival barF mu) p) I := by
  refine theorem3_1_randomMin_hazardRateLe_on_set hM
    (fun n hn x hx ↦ le_of_lt
      (locMinSurvival_pos fun i hi ↦ hbarF_pos _ (h_mem n hn x hx i hi).1))
    (fun n hn x hx ↦
      locMinSurvival_pos fun i hi ↦ hbarF_pos _ (h_mem n hn x hx i hi).2)
    hp_nonneg hp_supp hp_pos hsum_F hsum_G
    (fun x hx ↦ monotoneOn_locMinSurvival_div_nat hbarF_pos hbarF_anti h_shift
      (fun n hn i hi ↦ h_mem n hn x hx i hi))
    (isRR2KernelOn_locMinSurvival hbarF_pos hbarF_anti
      (fun n hn x hx i hi ↦ (h_mem n hn x hx i hi).2))
    (fun n hn ↦ survivalHazardRateLeOn_locMinSurvival hI_conv hbarF_pos hbarF_deriv hr_anti
      (h_shift n hn) (h_mem n hn))

/-! ## Example 5 (`\label{figure1}`, lines 347–353): Shifted Weibull Minimum Comparison -/

/-- The baseline Weibull survival function $\bar F(x) = e^{-2 x^{0.5}}$ of Example 5
(`manuscript_revised__1_.tex`, line 347). -/
noncomputable def example5Survival (u : ℝ) : ℝ :=
  Real.exp (-2 * u ^ (0.5 : ℝ))

theorem example5Survival_def (u : ℝ) :
    example5Survival u = Real.exp (-2 * u ^ (0.5 : ℝ)) := by rfl

@[simp]
theorem example5Survival_apply (u : ℝ) :
    example5Survival u = Real.exp (-2 * u ^ (0.5 : ℝ)) := by rfl

/-- The baseline Weibull failure rate function $r(x) = \frac{1}{\sqrt{x}}$ of Example 5
(`manuscript_revised__1_.tex`, line 347). -/
noncomputable def example5Hazard (u : ℝ) : ℝ :=
  1 / Real.sqrt u

theorem example5Hazard_def (u : ℝ) :
    example5Hazard u = 1 / Real.sqrt u := by rfl

@[simp]
theorem example5Hazard_apply (u : ℝ) :
    example5Hazard u = 1 / Real.sqrt u := by rfl

/-- The location shift parameters $\lambda_i = 0.1 i$ of Example 5, matching
$(\lambda_1, \dots, \lambda_5) = (0.1, 0.2, 0.3, 0.4, 0.5)$ (`manuscript_revised__1_.tex`,
line 347). -/
noncomputable def example5Lambda (i : ℕ) : ℝ :=
  0.1 * (i : ℝ)

theorem example5Lambda_def (i : ℕ) :
    example5Lambda i = 0.1 * (i : ℝ) := by rfl

@[simp]
theorem example5Lambda_apply (i : ℕ) :
    example5Lambda i = 0.1 * (i : ℝ) := by rfl

/-- The location shift parameters $\mu_i = 0.1 i - 0.05$ of Example 5, matching
$(\mu_1, \dots, \mu_5) = (0.05, 0.15, 0.25, 0.35, 0.45)$ (`manuscript_revised__1_.tex`,
line 347). -/
noncomputable def example5Mu (i : ℕ) : ℝ :=
  0.1 * (i : ℝ) - 0.05

theorem example5Mu_def (i : ℕ) :
    example5Mu i = 0.1 * (i : ℝ) - 0.05 := by rfl

@[simp]
theorem example5Mu_apply (i : ℕ) :
    example5Mu i = 0.1 * (i : ℝ) - 0.05 := by rfl

/-- The sample-minimum survival function
$\bar F_{1:n}(x) = \prod_{i=1}^n \bar F(x - \lambda_i)$ of Example 5
(`manuscript_revised__1_.tex`, line 347). -/
noncomputable def example5SurvivalF (n : ℕ) (x : ℝ) : ℝ :=
  locMinSurvival example5Survival example5Lambda n x

theorem example5SurvivalF_def (n : ℕ) (x : ℝ) :
    example5SurvivalF n x = locMinSurvival example5Survival example5Lambda n x := by rfl

@[simp]
theorem example5SurvivalF_apply (n : ℕ) (x : ℝ) :
    example5SurvivalF n x = locMinSurvival example5Survival example5Lambda n x := by rfl

/-- The sample-minimum survival function
$\bar G_{1:n}(x) = \prod_{i=1}^n \bar F(x - \mu_i)$ of Example 5
(`manuscript_revised__1_.tex`, line 347). -/
noncomputable def example5SurvivalG (n : ℕ) (x : ℝ) : ℝ :=
  locMinSurvival example5Survival example5Mu n x

theorem example5SurvivalG_def (n : ℕ) (x : ℝ) :
    example5SurvivalG n x = locMinSurvival example5Survival example5Mu n x := by rfl

@[simp]
theorem example5SurvivalG_apply (n : ℕ) (x : ℝ) :
    example5SurvivalG n x = locMinSurvival example5Survival example5Mu n x := by rfl

/-- The random-sample-size probability mass function $p(3) = 1/5$, $p(4) = 2/5$, $p(5) = 2/5$ of
Example 5 (`manuscript_revised__1_.tex`, line 347). -/
noncomputable def example5PMF (n : ℕ) : ℝ :=
  if n = 3 then 1 / 5 else if n = 4 then 2 / 5 else if n = 5 then 2 / 5 else 0

theorem example5PMF_def (n : ℕ) :
    example5PMF n =
      if n = 3 then 1 / 5 else if n = 4 then 2 / 5 else if n = 5 then 2 / 5 else 0 := by rfl

@[simp]
theorem example5PMF_apply (n : ℕ) :
    example5PMF n =
      if n = 3 then 1 / 5 else if n = 4 then 2 / 5 else if n = 5 then 2 / 5 else 0 := by rfl

/-- On $(0, \infty)$, the derivative of $\bar F(u) = e^{-2 u^{0.5}}$ is
$-r(u) \bar F(u) = -\frac{1}{\sqrt{u}} e^{-2 u^{0.5}}$ (`manuscript_revised__1_.tex`,
line 347). -/
theorem hasDerivAt_example5Survival {u : ℝ} (hu : 0 < u) :
    HasDerivAt example5Survival (-example5Hazard u * example5Survival u) u := by
  unfold example5Survival
  rw [example5Hazard_apply]
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (0.5 : ℝ)) ((0.5 : ℝ) * u ^ ((0.5 : ℝ) - 1)) u :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hu))
  have h2 : HasDerivAt (fun t : ℝ ↦ (-2 : ℝ) * t ^ (0.5 : ℝ))
      ((-2 : ℝ) * ((0.5 : ℝ) * u ^ ((0.5 : ℝ) - 1))) u := h1.const_mul (-2)
  have h3 := h2.exp
  convert h3 using 1
  have hexp : (0.5 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
  rw [hexp, Real.rpow_neg (le_of_lt hu), ← Real.sqrt_eq_rpow]
  ring

/-- The Weibull survival function $\bar F(u) = e^{-2 u^{0.5}}$ is decreasing (`AntitoneOn`) on
$(0, \infty)$. -/
theorem antitoneOn_example5Survival : AntitoneOn example5Survival (Set.Ioi 0) := by
  intro u₁ hu₁ u₂ _ hu
  simp only [example5Survival_apply]
  have hrpow : u₁ ^ (0.5 : ℝ) ≤ u₂ ^ (0.5 : ℝ) :=
    Real.rpow_le_rpow (le_of_lt hu₁) hu (by norm_num)
  exact Real.exp_le_exp.mpr (by linarith)

/-- The Weibull failure rate function $r(u) = \frac{1}{\sqrt{u}}$ is decreasing (`AntitoneOn`) on
$(0, \infty)$ (`manuscript_revised__1_.tex`, line 347). -/
theorem antitoneOn_example5Hazard : AntitoneOn example5Hazard (Set.Ioi 0) := by
  intro u₁ hu₁ u₂ hu₂ hu
  simp only [example5Hazard_apply]
  rw [one_div_le_one_div (Real.sqrt_pos.mpr hu₂) (Real.sqrt_pos.mpr hu₁)]
  exact Real.sqrt_le_sqrt hu

/-- Explicit finite-sum evaluation of `randomMixtureFun H example5PMF x` matching the numerator
and denominator of the displayed equation in Example 5 (`manuscript_revised__1_.tex`, line 348):
$\sum_{n=1}^\infty H_n(x) p(n) = H_3(x) p(3) + H_4(x) p(4) + H_5(x) p(5)$. -/
theorem randomMixtureFun_example5PMF (H : ℕ → ℝ → ℝ) (x : ℝ) :
    randomMixtureFun H example5PMF x =
      H 3 x * (1 / 5) + H 4 x * (2 / 5) + H 5 x * (2 / 5) := by
  rw [randomMixtureFun_apply]
  have h_supp : ∀ n ∉ ({3, 4, 5} : Finset ℕ),
      (if 1 ≤ n then H n x * example5PMF n else 0) = 0 := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [example5PMF_apply, hn.1, hn.2.1, hn.2.2]
  rw [tsum_eq_sum h_supp]
  simp [example5PMF_apply]
  ring

private theorem summable_example5PMF (H : ℕ → ℝ → ℝ) (x : ℝ) :
    Summable (fun n : ℕ ↦ if 1 ≤ n then H n x * example5PMF n else 0) := by
  refine summable_of_ne_finset_zero (s := ({3, 4, 5} : Finset ℕ)) fun n hn ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  simp [example5PMF_apply, hn.1, hn.2.1, hn.2.2]

private theorem example5_shift_mem {n : ℕ} (hn : n ∈ Set.Icc 1 5) {x : ℝ}
    (hx : x ∈ Set.Ioi (0.5 : ℝ)) {i : ℕ} (hi : i ∈ Finset.Icc 1 n) :
    x - example5Lambda i ∈ Set.Ioi 0 ∧ x - example5Mu i ∈ Set.Ioi 0 := by
  simp only [Set.mem_Ioi, example5Lambda_apply, example5Mu_apply] at hx ⊢
  have hi5 : i ≤ 5 := le_trans (Finset.mem_Icc.mp hi).2 hn.2
  have hi_r : (i : ℝ) ≤ 5 := by exact_mod_cast hi5
  exact ⟨by linarith, by linarith⟩

/-- **Example 5, Main Hazard Rate Ordering Conclusion (`\label{figure1}`,
`manuscript_revised__1_.tex`, lines 347–353)**:
By Example 1 and Theorem 3.1, the random-sample-size minimum in Example 5 satisfies
$X_{1:N} \le_{hr} Y_{1:N}$ on $(0.5, \infty)$. -/
theorem example5_randomMin_hazardRateLe :
    SurvivalHazardRateLeOn
      (randomMixtureFun example5SurvivalF example5PMF)
      (randomMixtureFun example5SurvivalG example5PMF)
      (Set.Ioi (0.5 : ℝ)) := by
  change SurvivalHazardRateLeOn
    (randomMixtureFun (locMinSurvival example5Survival example5Lambda) example5PMF)
    (randomMixtureFun (locMinSurvival example5Survival example5Mu) example5PMF)
    (Set.Ioi (0.5 : ℝ))
  refine example1_randomMin_hazardRateLe (M := Set.Icc 1 5) (S := Set.Ioi 0)
    (fun n hn ↦ mem_posNatSet.mpr hn.1)
    (convex_Ioi (0.5 : ℝ))
    (fun u _ ↦ Real.exp_pos _)
    (fun u hu ↦ hasDerivAt_example5Survival hu)
    antitoneOn_example5Survival
    antitoneOn_example5Hazard
    (fun _ _ i _ ↦ by
      rw [example5Mu_apply, example5Lambda_apply]
      linarith)
    (fun _ hn _ hx _ hi ↦ example5_shift_mem hn hx hi)
    (fun n _ ↦ by unfold example5PMF; split_ifs <;> norm_num)
    (fun n _ hnM ↦ by
      unfold example5PMF
      split_ifs with h3 h4 h5
      · exfalso; exact hnM ⟨by omega, by omega⟩
      · exfalso; exact hnM ⟨by omega, by omega⟩
      · exfalso; exact hnM ⟨by omega, by omega⟩
      · rfl)
    ⟨3, ⟨by omega, by omega⟩, by simp [example5PMF_apply]⟩
    (fun x _ ↦ summable_example5PMF _ x)
    (fun x _ ↦ summable_example5PMF _ x)

/-- **Example 5, Decreasing Survival Ratio (`\label{figure1}`, `manuscript_revised__1_.tex`,
lines 348–353)**:
The survival ratio
$\frac{\bar F_{1:N}(x)}{\bar G_{1:N}(x)} =
\frac{\bar F_{1:3}(x) p(3) + \bar F_{1:4}(x) p(4) + \bar F_{1:5}(x) p(5)}
{\bar G_{1:3}(x) p(3) + \bar G_{1:4}(x) p(4) + \bar G_{1:5}(x) p(5)}$
is decreasing (`AntitoneOn`) on $(0.5, \infty)$ (depicted in Figure 3 under $x = -\ln y$). -/
theorem example5_randomMin_ratio_antitoneOn :
    AntitoneOn
      (fun x ↦ randomMixtureFun example5SurvivalF example5PMF x /
        randomMixtureFun example5SurvivalG example5PMF x)
      (Set.Ioi (0.5 : ℝ)) := by
  have hG_pos : ∀ x ∈ Set.Ioi (0.5 : ℝ),
      0 < randomMixtureFun example5SurvivalG example5PMF x := by
    intro x _
    rw [randomMixtureFun_example5PMF]
    have h3 : 0 < example5SurvivalG 3 x :=
      locMinSurvival_pos fun _ _ ↦ Real.exp_pos _
    have h4 : 0 < example5SurvivalG 4 x :=
      locMinSurvival_pos fun _ _ ↦ Real.exp_pos _
    have h5 : 0 < example5SurvivalG 5 x :=
      locMinSurvival_pos fun _ _ ↦ Real.exp_pos _
    positivity
  exact (survivalHazardRateLeOn_iff_antitoneOn_div hG_pos).mp example5_randomMin_hazardRateLe

/-! ## Remark 3.1 (lines 354–356): Usual Stochastic Ordering Under No Restriction -/

/-- Pointwise comparison of `randomMixtureFun` under nonnegative weights $p(n) \ge 0$ on
$\mathcal{N}^+$. -/
theorem randomMixtureFun_le_of_le {H₁ H₂ : ℕ → ℝ → ℝ} {p : ℕ → ℝ} {x : ℝ}
    (hle : ∀ n ∈ posNatSet, H₁ n x ≤ H₂ n x)
    (hp_nonneg : ∀ n ∈ posNatSet, 0 ≤ p n)
    (hsum₁ : Summable (fun n : ℕ ↦ if 1 ≤ n then H₁ n x * p n else 0))
    (hsum₂ : Summable (fun n : ℕ ↦ if 1 ≤ n then H₂ n x * p n else 0)) :
    randomMixtureFun H₁ p x ≤ randomMixtureFun H₂ p x := by
  rw [randomMixtureFun_apply, randomMixtureFun_apply]
  refine hsum₁.tsum_le_tsum (fun n ↦ ?_) hsum₂
  split_ifs with hn
  · have hn_mem : n ∈ posNatSet := mem_posNatSet.mpr hn
    exact mul_le_mul_of_nonneg_right (hle n hn_mem) (hp_nonneg n hn_mem)
  · exact le_rfl

/-- **Remark 3.1 for Theorem 3.1 (`manuscript_revised__1_.tex`, lines 354–356)**:
Under no ratio-monotonicity restriction, if $X_{1:n} \le_{st} Y_{1:n}$
(`StochOrderLe (minOrderStatMeasure μ n) (minOrderStatMeasure ν n)`) for all $n \in \mathcal{N}^+$,
then $X_{1:N} \le_{st} Y_{1:N}$ (`randomMinSurvival μ p x ≤ randomMinSurvival ν p x` for all
$x \in \mathbb{R}$). -/
theorem remark3_1_randomMin_stochOrderLe (μ ν : ℕ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    {p : ℕ → ℝ} (hp_nonneg : ∀ n ∈ posNatSet, 0 ≤ p n)
    (hp_sum : Summable (fun n : ℕ ↦ if 1 ≤ n then p n else 0))
    (hst : ∀ n ∈ posNatSet, StochOrderLe (minOrderStatMeasure μ n) (minOrderStatMeasure ν n))
    (x : ℝ) :
    randomMinSurvival μ p x ≤ randomMinSurvival ν p x :=
  randomMixtureFun_le_of_le
    (fun n hn ↦ (stochOrderLe_iff.mp (hst n hn)) x)
    hp_nonneg
    (summable_survivalFun_minOrderStatMeasure_mul μ hp_nonneg hp_sum x)
    (summable_survivalFun_minOrderStatMeasure_mul ν hp_nonneg hp_sum x)

/-- **Remark 3.1 for Theorem 3.2 (`manuscript_revised__1_.tex`, lines 354–356)**:
Under no ratio-monotonicity restriction, if $X_{1:n} \ge_{st} Y_{1:n}$
(`StochOrderLe (minOrderStatMeasure ν n) (minOrderStatMeasure μ n)`) for all $n \in \mathcal{N}^+$,
then $X_{1:N} \ge_{st} Y_{1:N}$ (`randomMinSurvival ν p x ≤ randomMinSurvival μ p x` for all
$x \in \mathbb{R}$). -/
theorem remark3_1_randomMin_stochOrderGe (μ ν : ℕ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    {p : ℕ → ℝ} (hp_nonneg : ∀ n ∈ posNatSet, 0 ≤ p n)
    (hp_sum : Summable (fun n : ℕ ↦ if 1 ≤ n then p n else 0))
    (hst : ∀ n ∈ posNatSet, StochOrderLe (minOrderStatMeasure ν n) (minOrderStatMeasure μ n))
    (x : ℝ) :
    randomMinSurvival ν p x ≤ randomMinSurvival μ p x :=
  remark3_1_randomMin_stochOrderLe ν μ hp_nonneg hp_sum hst x

/-- **Remark 3.1 for Theorem 3.3 (`manuscript_revised__1_.tex`, lines 354–356)**:
Under no additional sufficient conditions, if $X_{n:n} \le_{st} Y_{n:n}$
(`StochOrderLe (maxOrderStatMeasure μ n) (maxOrderStatMeasure ν n)`, i.e.
$G_{n:n}(x) \le F_{n:n}(x)$) for all $n \in \mathcal{N}^+$, then $X_{N:N} \le_{st} Y_{N:N}$
(`randomMaxCdf ν p x ≤ randomMaxCdf μ p x` for all $x \in \mathbb{R}$). -/
theorem remark3_1_randomMax_stochOrderLe (μ ν : ℕ → Measure ℝ)
    {p : ℕ → ℝ} (hp_nonneg : ∀ n ∈ posNatSet, 0 ≤ p n)
    (hp_sum : Summable (fun n : ℕ ↦ if 1 ≤ n then p n else 0))
    (hst : ∀ n ∈ posNatSet, StochOrderLe (maxOrderStatMeasure μ n) (maxOrderStatMeasure ν n))
    (x : ℝ) :
    randomMaxCdf ν p x ≤ randomMaxCdf μ p x :=
  randomMixtureFun_le_of_le
    (fun n hn ↦ (stochOrderLe_iff_cdf_le.mp (hst n hn)) x)
    hp_nonneg
    (summable_cdf_maxOrderStatMeasure_mul ν hp_nonneg hp_sum x)
    (summable_cdf_maxOrderStatMeasure_mul μ hp_nonneg hp_sum x)

/-- **Remark 3.1 for Theorem 3.4 (`manuscript_revised__1_.tex`, lines 354–356)**:
Under no additional sufficient conditions, if $X_{n:n} \ge_{st} Y_{n:n}$
(`StochOrderLe (maxOrderStatMeasure ν n) (maxOrderStatMeasure μ n)`, i.e.
$F_{n:n}(x) \le G_{n:n}(x)$) for all $n \in \mathcal{N}^+$, then $X_{N:N} \ge_{st} Y_{N:N}$
(`randomMaxCdf μ p x ≤ randomMaxCdf ν p x` for all $x \in \mathbb{R}$). -/
theorem remark3_1_randomMax_stochOrderGe (μ ν : ℕ → Measure ℝ)
    {p : ℕ → ℝ} (hp_nonneg : ∀ n ∈ posNatSet, 0 ≤ p n)
    (hp_sum : Summable (fun n : ℕ ↦ if 1 ≤ n then p n else 0))
    (hst : ∀ n ∈ posNatSet, StochOrderLe (maxOrderStatMeasure ν n) (maxOrderStatMeasure μ n))
    (x : ℝ) :
    randomMaxCdf μ p x ≤ randomMaxCdf ν p x :=
  remark3_1_randomMax_stochOrderLe ν μ hp_nonneg hp_sum hst x

/-! ## Theorem 3.2: Reverse Hazard Rate Ordering for Random Minima -/

/-- **Theorem 3.2 on a general domain $I \subseteq \mathbb{R}$ (`\label{th2}`,
`manuscript_revised__1_.tex`, lines 358–361)**:
Let $\bar F_{1:n} \ge 0$ and $\bar G_{1:n} > 0$ be sample-minimum survival functions on $I$, and
let $N$ have probability mass function $p(n) \ge 0$ supported on $\mathcal{N}^+$ with
$\exists n \in \mathcal{N}^+, p(n) > 0$. If:
1. $n \mapsto \bar F_{1:n}(x) / \bar G_{1:n}(x)$ is decreasing (`AntitoneOn`) on $\mathcal{N}^+$
   for each $x \in I$;
2. $(n, x) \mapsto \bar G_{1:n}(x)$ is $RR_2$ on $\mathcal{N}^+ \times I$ (by Theorem 2.1);
3. $X_{1:n} \ge_{hr} Y_{1:n}$ on $I$ (`SurvivalHazardRateLeOn (barG₁ n) (barF₁ n) I`) for all
   $n \in \mathcal{N}^+$;
then $X_{1:N} \ge_{hr} Y_{1:N}$ on $I$
(`SurvivalHazardRateLeOn (randomMixtureFun barG₁ p) (randomMixtureFun barF₁ p) I`). -/
theorem theorem3_2_randomMin_hazardRateGe_on {barF₁ barG₁ : ℕ → ℝ → ℝ} {p : ℕ → ℝ} {I : Set ℝ}
    (hF₁_nonneg : ∀ n ∈ posNatSet, ∀ x ∈ I, 0 ≤ barF₁ n x)
    (hG₁_pos : ∀ n ∈ posNatSet, ∀ x ∈ I, 0 < barG₁ n x)
    (hp_nonneg : ∀ n ∈ posNatSet, 0 ≤ p n)
    (hp_pos : ∃ n ∈ posNatSet, 0 < p n)
    (hsum_F : ∀ x ∈ I, Summable (fun n : ℕ ↦ if 1 ≤ n then barF₁ n x * p n else 0))
    (hsum_G : ∀ x ∈ I, Summable (fun n : ℕ ↦ if 1 ≤ n then barG₁ n x * p n else 0))
    (h_ratio_dec_n : ∀ x ∈ I, AntitoneOn (fun n ↦ barF₁ n x / barG₁ n x) posNatSet)
    (hG₁_rr2 : IsRR2KernelOn barG₁ posNatSet I)
    (h_hr : ∀ n ∈ posNatSet, SurvivalHazardRateLeOn (barG₁ n) (barF₁ n) I) :
    SurvivalHazardRateLeOn (randomMixtureFun barG₁ p) (randomMixtureFun barF₁ p) I := by
  have hG_mix_pos : ∀ x ∈ I, 0 < randomMixtureFun barG₁ p x := fun x hx ↦
    randomMixtureFun_pos (fun n hn ↦ hG₁_pos n hn x hx) hp_nonneg hp_pos (hsum_G x hx)
  have hF_mix_nonneg : ∀ x ∈ I, 0 ≤ randomMixtureFun barF₁ p x := fun x hx ↦
    randomMixtureFun_nonneg (fun n hn ↦ hF₁_nonneg n hn x hx) hp_nonneg
  rw [survivalHazardRateLeOn_iff_monotoneOn_div hG_mix_pos,
    ← forall_changesSignNegToPosOn_sub_mul_iff_monotoneOn_div hF_mix_nonneg hG_mix_pos]
  intro c _hc
  have h_aux_mono : ∀ n ∈ posNatSet, MonotoneOn (fun x ↦ barF₁ n x / barG₁ n x - c) I := by
    intro n hn
    have h_div_mono : MonotoneOn (fun x ↦ barF₁ n x / barG₁ n x) I :=
      (survivalHazardRateLeOn_iff_monotoneOn_div (hG₁_pos n hn)).mp (h_hr n hn)
    intro x₁ hx₁ x₂ hx₂ hx
    linarith [h_div_mono hx₁ hx₂ hx]
  have h_aux_sign : ∀ x ∈ I, ChangesSignPosToNegOn (fun n ↦ barF₁ n x / barG₁ n x - c) posNatSet :=
    fun x hx ↦ changesSignPosToNegOn_sub_of_antitoneOn (h_ratio_dec_n x hx) c
  have h_prop2 := proposition3_2_weighted_on hG₁_pos hG₁_rr2 hp_nonneg h_aux_sign h_aux_mono
    (fun x hx ↦ summable_aux_ratio_sub_mul c (fun n hn ↦ hG₁_pos n hn x hx)
      (hsum_G x hx) (hsum_F x hx))
  rw [changesSignNegToPosOn_iff] at h_prop2 ⊢
  intro x₁ hx₁ x₂ hx₂ hx
  rw [randomMixtureFun_sub_mul_eq_tsum c (fun n hn ↦ hG₁_pos n hn x₁ hx₁)
      (hsum_G x₁ hx₁) (hsum_F x₁ hx₁),
    randomMixtureFun_sub_mul_eq_tsum c (fun n hn ↦ hG₁_pos n hn x₂ hx₂)
      (hsum_G x₂ hx₂) (hsum_F x₂ hx₂)]
  exact h_prop2 hx₁ hx₂ hx

/-- **Theorem 3.2 on $[0, \infty)$ (`\label{th2}`, `manuscript_revised__1_.tex`,
lines 358–361)**. -/
theorem theorem3_2_randomMin_hazardRateGe {barF₁ barG₁ : ℕ → ℝ → ℝ} {p : ℕ → ℝ}
    (hF₁_nonneg : ∀ n ∈ posNatSet, ∀ x ∈ Set.Ici 0, 0 ≤ barF₁ n x)
    (hG₁_pos : ∀ n ∈ posNatSet, ∀ x ∈ Set.Ici 0, 0 < barG₁ n x)
    (hp_nonneg : ∀ n ∈ posNatSet, 0 ≤ p n)
    (hp_pos : ∃ n ∈ posNatSet, 0 < p n)
    (hsum_F : ∀ x ∈ Set.Ici 0, Summable (fun n : ℕ ↦ if 1 ≤ n then barF₁ n x * p n else 0))
    (hsum_G : ∀ x ∈ Set.Ici 0, Summable (fun n : ℕ ↦ if 1 ≤ n then barG₁ n x * p n else 0))
    (h_ratio_dec_n : ∀ x ∈ Set.Ici 0, AntitoneOn (fun n ↦ barF₁ n x / barG₁ n x) posNatSet)
    (hG₁_rr2 : IsRR2KernelOn barG₁ posNatSet (Set.Ici 0))
    (h_hr : ∀ n ∈ posNatSet, SurvivalHazardRateLeOn (barG₁ n) (barF₁ n) (Set.Ici 0)) :
    SurvivalHazardRateLeOn (randomMixtureFun barG₁ p) (randomMixtureFun barF₁ p) (Set.Ici 0) :=
  theorem3_2_randomMin_hazardRateGe_on hF₁_nonneg hG₁_pos hp_nonneg hp_pos hsum_F hsum_G
    h_ratio_dec_n hG₁_rr2 h_hr

/-- **Canonical measure-level Theorem 3.2 (`\label{th2}`, `manuscript_revised__1_.tex`,
lines 358–361)**:
For independent non-identical random variables with marginal laws $\mu_i$ and $\nu_i$, using
Theorem 2.1 (`isRR2KernelOn_survivalFun_minOrderStatMeasure_univ ν`), if
$n \mapsto \bar F_{1:n}(x) / \bar G_{1:n}(x)$ is decreasing (`AntitoneOn`) on $\mathcal{N}^+$ for
each $x \in I \subseteq [0, \infty)$ and $X_{1:n} \ge_{hr} Y_{1:n}$
(`HazardRateLe (minOrderStatMeasure ν n) (minOrderStatMeasure μ n)`) holds for all
$n \in \mathcal{N}^+$, then $X_{1:N} \ge_{hr} Y_{1:N}$ on $I$
(`SurvivalHazardRateLeOn (randomMinSurvival ν p) (randomMinSurvival μ p) I`). -/
theorem theorem3_2_randomMin_hazardRateGe_measure (μ ν : ℕ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    {p : ℕ → ℝ} {I : Set ℝ} (hI : I ⊆ Set.Ici 0)
    (hν_pos : ∀ n ∈ posNatSet, ∀ x ∈ I, 0 < survivalFun (minOrderStatMeasure ν n) x)
    (hp_nonneg : ∀ n ∈ posNatSet, 0 ≤ p n)
    (hp_pos : ∃ n ∈ posNatSet, 0 < p n)
    (hp_sum : Summable (fun n : ℕ ↦ if 1 ≤ n then p n else 0))
    (h_ratio_dec_n : ∀ x ∈ I,
      AntitoneOn
        (fun n ↦ survivalFun (minOrderStatMeasure μ n) x /
          survivalFun (minOrderStatMeasure ν n) x)
        posNatSet)
    (h_hr : ∀ n ∈ posNatSet, HazardRateLe (minOrderStatMeasure ν n) (minOrderStatMeasure μ n)) :
    SurvivalHazardRateLeOn (randomMinSurvival ν p) (randomMinSurvival μ p) I := by
  refine theorem3_2_randomMin_hazardRateGe_on
    (fun n _ x _ ↦ survivalFun_nonneg _ x)
    hν_pos hp_nonneg hp_pos
    (fun x _ ↦ summable_survivalFun_minOrderStatMeasure_mul μ hp_nonneg hp_sum x)
    (fun x _ ↦ summable_survivalFun_minOrderStatMeasure_mul ν hp_nonneg hp_sum x)
    h_ratio_dec_n
    (isRR2KernelOn_iff.mpr fun n₁ hn₁ n₂ hn₂ hle s _ t _ hst ↦
      isRR2KernelOn_iff.mp (isRR2KernelOn_survivalFun_minOrderStatMeasure_univ ν)
        hn₁ hn₂ hle trivial trivial hst)
    (fun n hn ↦ survivalHazardRateLeOn_iff.mpr fun s hs t _ hst ↦
      (hazardRateLe_iff.mp (h_hr n hn)) (hI hs) hst)

/-! ## Theorem 3.3: Reversed Hazard Rate Ordering for Random Maxima -/

/-- **Theorem 3.3 on a general domain $I \subseteq \mathbb{R}$ (`\label{th3}`,
`manuscript_revised__1_.tex`, lines 363–366)**:
Let $F_{n:n} \ge 0$ and $G_{n:n} > 0$ be sample-maximum cumulative distribution functions on $I$,
and let $N$ have probability mass function $p(n) \ge 0$ supported on $\mathcal{N}^+$ with
$\exists n \in \mathcal{N}^+, p(n) > 0$. If:
1. $Y_{n_1:n_1} \le_{rh} Y_{n_2:n_2}$ on $I$ (`CdfRevHazardRateLeOn (Gₙ n₁) (Gₙ n₂) I`) for all
   $n_1 \le n_2$ in $\mathcal{N}^+$ (i.e. $\overline{r}_{Y_{n:n}}(x)$ is increasing in $n$, so
   $G_{n_1:n_1}(x) / G_{n_2:n_2}(x)$ is decreasing in $x$);
2. $n \mapsto F_{n:n}(x) / G_{n:n}(x)$ is decreasing (`AntitoneOn`) on $\mathcal{N}^+$ for each
   $x \in I$;
3. $X_{n:n} \le_{rh} Y_{n:n}$ on $I$ (`CdfRevHazardRateLeOn (Fₙ n) (Gₙ n) I`) for all
   $n \in \mathcal{N}^+$;
then $X_{N:N} \le_{rh} Y_{N:N}$ on $I$
(`CdfRevHazardRateLeOn (randomMixtureFun Fₙ p) (randomMixtureFun Gₙ p) I`). -/
theorem theorem3_3_randomMax_revHazardRateLe_on {Fₙ Gₙ : ℕ → ℝ → ℝ} {p : ℕ → ℝ} {I : Set ℝ}
    (hFₙ_nonneg : ∀ n ∈ posNatSet, ∀ x ∈ I, 0 ≤ Fₙ n x)
    (hGₙ_pos : ∀ n ∈ posNatSet, ∀ x ∈ I, 0 < Gₙ n x)
    (hp_nonneg : ∀ n ∈ posNatSet, 0 ≤ p n)
    (hp_pos : ∃ n ∈ posNatSet, 0 < p n)
    (hsum_F : ∀ x ∈ I, Summable (fun n : ℕ ↦ if 1 ≤ n then Fₙ n x * p n else 0))
    (hsum_G : ∀ x ∈ I, Summable (fun n : ℕ ↦ if 1 ≤ n then Gₙ n x * p n else 0))
    (h_self_rh : ∀ ⦃n₁ : ℕ⦄, n₁ ∈ posNatSet → ∀ ⦃n₂ : ℕ⦄, n₂ ∈ posNatSet → n₁ ≤ n₂ →
      CdfRevHazardRateLeOn (Gₙ n₁) (Gₙ n₂) I)
    (h_ratio_dec_n : ∀ x ∈ I, AntitoneOn (fun n ↦ Fₙ n x / Gₙ n x) posNatSet)
    (h_rh : ∀ n ∈ posNatSet, CdfRevHazardRateLeOn (Fₙ n) (Gₙ n) I) :
    CdfRevHazardRateLeOn (randomMixtureFun Fₙ p) (randomMixtureFun Gₙ p) I := by
  have hG_mix_pos : ∀ x ∈ I, 0 < randomMixtureFun Gₙ p x := fun x hx ↦
    randomMixtureFun_pos (fun n hn ↦ hGₙ_pos n hn x hx) hp_nonneg hp_pos (hsum_G x hx)
  have hF_mix_nonneg : ∀ x ∈ I, 0 ≤ randomMixtureFun Fₙ p x := fun x hx ↦
    randomMixtureFun_nonneg (fun n hn ↦ hFₙ_nonneg n hn x hx) hp_nonneg
  rw [cdfRevHazardRateLeOn_iff_antitoneOn_div hG_mix_pos,
    ← forall_changesSignPosToNegOn_sub_mul_iff_antitoneOn_div hF_mix_nonneg hG_mix_pos]
  intro c _hc
  have hGₙ_tp2 : IsTP2KernelOn Gₙ posNatSet I := by
    rw [isTP2KernelOn_iff_antitoneOn_first_div hGₙ_pos]
    intro n₁ hn₁ n₂ hn₂ hn
    exact (cdfRevHazardRateLeOn_iff_antitoneOn_div (hGₙ_pos n₂ hn₂)).mp (h_self_rh hn₁ hn₂ hn)
  have h_aux_anti : ∀ n ∈ posNatSet, AntitoneOn (fun x ↦ Fₙ n x / Gₙ n x - c) I := by
    intro n hn
    have h_div_anti : AntitoneOn (fun x ↦ Fₙ n x / Gₙ n x) I :=
      (cdfRevHazardRateLeOn_iff_antitoneOn_div (hGₙ_pos n hn)).mp (h_rh n hn)
    intro x₁ hx₁ x₂ hx₂ hx
    linarith [h_div_anti hx₁ hx₂ hx]
  have h_aux_sign : ∀ x ∈ I, ChangesSignPosToNegOn (fun n ↦ Fₙ n x / Gₙ n x - c) posNatSet :=
    fun x hx ↦ changesSignPosToNegOn_sub_of_antitoneOn (h_ratio_dec_n x hx) c
  have h_prop3 := proposition3_3_weighted_on hGₙ_pos hGₙ_tp2 hp_nonneg h_aux_sign h_aux_anti
    (fun x hx ↦ summable_aux_ratio_sub_mul c (fun n hn ↦ hGₙ_pos n hn x hx)
      (hsum_G x hx) (hsum_F x hx))
  rw [changesSignPosToNegOn_iff] at h_prop3 ⊢
  intro x₁ hx₁ x₂ hx₂ hx
  rw [randomMixtureFun_sub_mul_eq_tsum c (fun n hn ↦ hGₙ_pos n hn x₁ hx₁)
      (hsum_G x₁ hx₁) (hsum_F x₁ hx₁),
    randomMixtureFun_sub_mul_eq_tsum c (fun n hn ↦ hGₙ_pos n hn x₂ hx₂)
      (hsum_G x₂ hx₂) (hsum_F x₂ hx₂)]
  exact h_prop3 hx₁ hx₂ hx

/-- **Theorem 3.3 on $[0, \infty)$ (`\label{th3}`, `manuscript_revised__1_.tex`,
lines 363–366)**. -/
theorem theorem3_3_randomMax_revHazardRateLe {Fₙ Gₙ : ℕ → ℝ → ℝ} {p : ℕ → ℝ}
    (hFₙ_nonneg : ∀ n ∈ posNatSet, ∀ x ∈ Set.Ici 0, 0 ≤ Fₙ n x)
    (hGₙ_pos : ∀ n ∈ posNatSet, ∀ x ∈ Set.Ici 0, 0 < Gₙ n x)
    (hp_nonneg : ∀ n ∈ posNatSet, 0 ≤ p n)
    (hp_pos : ∃ n ∈ posNatSet, 0 < p n)
    (hsum_F : ∀ x ∈ Set.Ici 0, Summable (fun n : ℕ ↦ if 1 ≤ n then Fₙ n x * p n else 0))
    (hsum_G : ∀ x ∈ Set.Ici 0, Summable (fun n : ℕ ↦ if 1 ≤ n then Gₙ n x * p n else 0))
    (h_self_rh : ∀ ⦃n₁ : ℕ⦄, n₁ ∈ posNatSet → ∀ ⦃n₂ : ℕ⦄, n₂ ∈ posNatSet → n₁ ≤ n₂ →
      CdfRevHazardRateLeOn (Gₙ n₁) (Gₙ n₂) (Set.Ici 0))
    (h_ratio_dec_n : ∀ x ∈ Set.Ici 0, AntitoneOn (fun n ↦ Fₙ n x / Gₙ n x) posNatSet)
    (h_rh : ∀ n ∈ posNatSet, CdfRevHazardRateLeOn (Fₙ n) (Gₙ n) (Set.Ici 0)) :
    CdfRevHazardRateLeOn (randomMixtureFun Fₙ p) (randomMixtureFun Gₙ p) (Set.Ici 0) :=
  theorem3_3_randomMax_revHazardRateLe_on hFₙ_nonneg hGₙ_pos hp_nonneg hp_pos hsum_F hsum_G
    h_self_rh h_ratio_dec_n h_rh

/-- **Canonical measure-level Theorem 3.3 (`\label{th3}`, `manuscript_revised__1_.tex`,
lines 363–366)**:
For independent non-identical random variables with marginal laws $\mu_i$ and $\nu_i$, Theorem 2.2
(`maxOrderStatMeasure_revHazardRateLe_of_le ν`) supplies $Y_{n_1:n_1} \le_{rh} Y_{n_2:n_2}$ for
$1 \le n_1 \le n_2$. If $n \mapsto F_{n:n}(x) / G_{n:n}(x)$ is decreasing (`AntitoneOn`) on
$\mathcal{N}^+$ for each $x \in I$ and $X_{n:n} \le_{rh} Y_{n:n}$
(`RevHazardRateLe (maxOrderStatMeasure μ n) (maxOrderStatMeasure ν n)`) holds for all
$n \in \mathcal{N}^+$, then $X_{N:N} \le_{rh} Y_{N:N}$ on $I$
(`CdfRevHazardRateLeOn (randomMaxCdf μ p) (randomMaxCdf ν p) I`). -/
theorem theorem3_3_randomMax_revHazardRateLe_measure (μ ν : ℕ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)]
    {p : ℕ → ℝ} {I : Set ℝ}
    (hν_pos : ∀ n ∈ posNatSet, ∀ x ∈ I, 0 < cdf (maxOrderStatMeasure ν n) x)
    (hp_nonneg : ∀ n ∈ posNatSet, 0 ≤ p n)
    (hp_pos : ∃ n ∈ posNatSet, 0 < p n)
    (hp_sum : Summable (fun n : ℕ ↦ if 1 ≤ n then p n else 0))
    (h_ratio_dec_n : ∀ x ∈ I,
      AntitoneOn
        (fun n ↦ cdf (maxOrderStatMeasure μ n) x / cdf (maxOrderStatMeasure ν n) x)
        posNatSet)
    (h_rh : ∀ n ∈ posNatSet, RevHazardRateLe (maxOrderStatMeasure μ n) (maxOrderStatMeasure ν n)) :
    CdfRevHazardRateLeOn (randomMaxCdf μ p) (randomMaxCdf ν p) I := by
  refine theorem3_3_randomMax_revHazardRateLe_on
    (fun n _ x _ ↦ cdf_nonneg _ x)
    hν_pos hp_nonneg hp_pos
    (fun x _ ↦ summable_cdf_maxOrderStatMeasure_mul μ hp_nonneg hp_sum x)
    (fun x _ ↦ summable_cdf_maxOrderStatMeasure_mul ν hp_nonneg hp_sum x)
    (fun n₁ hn₁ n₂ _ hle ↦ cdfRevHazardRateLeOn_iff.mpr fun s _ t _ hst ↦
      (revHazardRateLe_iff.mp
        (maxOrderStatMeasure_revHazardRateLe_of_le ν (mem_posNatSet.mp hn₁) hle)) hst)
    h_ratio_dec_n
    (fun n hn ↦ cdfRevHazardRateLeOn_iff.mpr fun s _ t _ hst ↦
      (revHazardRateLe_iff.mp (h_rh n hn)) hst)

/-! ## Theorem 3.4 and Remark 3.2 (lines 368–374) -/

/-- **Theorem 3.4 on a general domain $I \subseteq \mathbb{R}$ (`\label{th4}`,
`manuscript_revised__1_.tex`, lines 368–371)**:
Let $F_{n:n} \ge 0$ and $G_{n:n} > 0$ be sample-maximum cumulative distribution functions on $I$,
and let $N$ have probability mass function $p(n) \ge 0$ supported on $\mathcal{N}^+$ with
$\exists n \in \mathcal{N}^+, p(n) > 0$. If:
1. $Y_{n_1:n_1} \le_{rh} Y_{n_2:n_2}$ on $I$ (`CdfRevHazardRateLeOn (Gₙ n₁) (Gₙ n₂) I`) for all
   $n_1 \le n_2$ in $\mathcal{N}^+$ (i.e. $\overline{r}_{Y_{n:n}}(x)$ is increasing in $n$);
2. $n \mapsto F_{n:n}(x) / G_{n:n}(x)$ is increasing (`MonotoneOn`) on $\mathcal{N}^+$ for each
   $x \in I$;
3. $X_{n:n} \ge_{rh} Y_{n:n}$ on $I$ (`CdfRevHazardRateLeOn (Gₙ n) (Fₙ n) I`) for all
   $n \in \mathcal{N}^+$;
then $X_{N:N} \ge_{rh} Y_{N:N}$ on $I$
(`CdfRevHazardRateLeOn (randomMixtureFun Gₙ p) (randomMixtureFun Fₙ p) I`). -/
theorem theorem3_4_randomMax_revHazardRateGe_on {Fₙ Gₙ : ℕ → ℝ → ℝ} {p : ℕ → ℝ} {I : Set ℝ}
    (hFₙ_nonneg : ∀ n ∈ posNatSet, ∀ x ∈ I, 0 ≤ Fₙ n x)
    (hGₙ_pos : ∀ n ∈ posNatSet, ∀ x ∈ I, 0 < Gₙ n x)
    (hp_nonneg : ∀ n ∈ posNatSet, 0 ≤ p n)
    (hp_pos : ∃ n ∈ posNatSet, 0 < p n)
    (hsum_F : ∀ x ∈ I, Summable (fun n : ℕ ↦ if 1 ≤ n then Fₙ n x * p n else 0))
    (hsum_G : ∀ x ∈ I, Summable (fun n : ℕ ↦ if 1 ≤ n then Gₙ n x * p n else 0))
    (h_self_rh : ∀ ⦃n₁ : ℕ⦄, n₁ ∈ posNatSet → ∀ ⦃n₂ : ℕ⦄, n₂ ∈ posNatSet → n₁ ≤ n₂ →
      CdfRevHazardRateLeOn (Gₙ n₁) (Gₙ n₂) I)
    (h_ratio_inc_n : ∀ x ∈ I, MonotoneOn (fun n ↦ Fₙ n x / Gₙ n x) posNatSet)
    (h_rh : ∀ n ∈ posNatSet, CdfRevHazardRateLeOn (Gₙ n) (Fₙ n) I) :
    CdfRevHazardRateLeOn (randomMixtureFun Gₙ p) (randomMixtureFun Fₙ p) I := by
  have hG_mix_pos : ∀ x ∈ I, 0 < randomMixtureFun Gₙ p x := fun x hx ↦
    randomMixtureFun_pos (fun n hn ↦ hGₙ_pos n hn x hx) hp_nonneg hp_pos (hsum_G x hx)
  have hF_mix_nonneg : ∀ x ∈ I, 0 ≤ randomMixtureFun Fₙ p x := fun x hx ↦
    randomMixtureFun_nonneg (fun n hn ↦ hFₙ_nonneg n hn x hx) hp_nonneg
  rw [cdfRevHazardRateLeOn_iff_monotoneOn_div hG_mix_pos,
    ← forall_changesSignNegToPosOn_sub_mul_iff_monotoneOn_div hF_mix_nonneg hG_mix_pos]
  intro c _hc
  have hGₙ_tp2 : IsTP2KernelOn Gₙ posNatSet I := by
    rw [isTP2KernelOn_iff_antitoneOn_first_div hGₙ_pos]
    intro n₁ hn₁ n₂ hn₂ hn
    exact (cdfRevHazardRateLeOn_iff_antitoneOn_div (hGₙ_pos n₂ hn₂)).mp (h_self_rh hn₁ hn₂ hn)
  have h_aux_mono : ∀ n ∈ posNatSet, MonotoneOn (fun x ↦ Fₙ n x / Gₙ n x - c) I := by
    intro n hn
    have h_div_mono : MonotoneOn (fun x ↦ Fₙ n x / Gₙ n x) I :=
      (cdfRevHazardRateLeOn_iff_monotoneOn_div (hGₙ_pos n hn)).mp (h_rh n hn)
    intro x₁ hx₁ x₂ hx₂ hx
    linarith [h_div_mono hx₁ hx₂ hx]
  have h_aux_sign : ∀ x ∈ I, ChangesSignNegToPosOn (fun n ↦ Fₙ n x / Gₙ n x - c) posNatSet :=
    fun x hx ↦ changesSignNegToPosOn_sub_of_monotoneOn (h_ratio_inc_n x hx) c
  have h_prop4 := proposition3_4_weighted_on hGₙ_pos hGₙ_tp2 hp_nonneg h_aux_sign h_aux_mono
    (fun x hx ↦ summable_aux_ratio_sub_mul c (fun n hn ↦ hGₙ_pos n hn x hx)
      (hsum_G x hx) (hsum_F x hx))
  rw [changesSignNegToPosOn_iff] at h_prop4 ⊢
  intro x₁ hx₁ x₂ hx₂ hx
  rw [randomMixtureFun_sub_mul_eq_tsum c (fun n hn ↦ hGₙ_pos n hn x₁ hx₁)
      (hsum_G x₁ hx₁) (hsum_F x₁ hx₁),
    randomMixtureFun_sub_mul_eq_tsum c (fun n hn ↦ hGₙ_pos n hn x₂ hx₂)
      (hsum_G x₂ hx₂) (hsum_F x₂ hx₂)]
  exact h_prop4 hx₁ hx₂ hx

/-- **Theorem 3.4 on $[0, \infty)$ (`\label{th4}`, `manuscript_revised__1_.tex`,
lines 368–371)**. -/
theorem theorem3_4_randomMax_revHazardRateGe {Fₙ Gₙ : ℕ → ℝ → ℝ} {p : ℕ → ℝ}
    (hFₙ_nonneg : ∀ n ∈ posNatSet, ∀ x ∈ Set.Ici 0, 0 ≤ Fₙ n x)
    (hGₙ_pos : ∀ n ∈ posNatSet, ∀ x ∈ Set.Ici 0, 0 < Gₙ n x)
    (hp_nonneg : ∀ n ∈ posNatSet, 0 ≤ p n)
    (hp_pos : ∃ n ∈ posNatSet, 0 < p n)
    (hsum_F : ∀ x ∈ Set.Ici 0, Summable (fun n : ℕ ↦ if 1 ≤ n then Fₙ n x * p n else 0))
    (hsum_G : ∀ x ∈ Set.Ici 0, Summable (fun n : ℕ ↦ if 1 ≤ n then Gₙ n x * p n else 0))
    (h_self_rh : ∀ ⦃n₁ : ℕ⦄, n₁ ∈ posNatSet → ∀ ⦃n₂ : ℕ⦄, n₂ ∈ posNatSet → n₁ ≤ n₂ →
      CdfRevHazardRateLeOn (Gₙ n₁) (Gₙ n₂) (Set.Ici 0))
    (h_ratio_inc_n : ∀ x ∈ Set.Ici 0, MonotoneOn (fun n ↦ Fₙ n x / Gₙ n x) posNatSet)
    (h_rh : ∀ n ∈ posNatSet, CdfRevHazardRateLeOn (Gₙ n) (Fₙ n) (Set.Ici 0)) :
    CdfRevHazardRateLeOn (randomMixtureFun Gₙ p) (randomMixtureFun Fₙ p) (Set.Ici 0) :=
  theorem3_4_randomMax_revHazardRateGe_on hFₙ_nonneg hGₙ_pos hp_nonneg hp_pos hsum_F hsum_G
    h_self_rh h_ratio_inc_n h_rh

/-- **Canonical measure-level Theorem 3.4 (`\label{th4}`, `manuscript_revised__1_.tex`,
lines 368–371)**:
For independent non-identical random variables with marginal laws $\mu_i$ and $\nu_i$, using
Theorem 2.2 (`maxOrderStatMeasure_revHazardRateLe_of_le ν`), if
$n \mapsto F_{n:n}(x) / G_{n:n}(x)$ is increasing (`MonotoneOn`) on $\mathcal{N}^+$ for each
$x \in I$ and $X_{n:n} \ge_{rh} Y_{n:n}$
(`RevHazardRateLe (maxOrderStatMeasure ν n) (maxOrderStatMeasure μ n)`) holds for all
$n \in \mathcal{N}^+$, then $X_{N:N} \ge_{rh} Y_{N:N}$ on $I$
(`CdfRevHazardRateLeOn (randomMaxCdf ν p) (randomMaxCdf μ p) I`). -/
theorem theorem3_4_randomMax_revHazardRateGe_measure (μ ν : ℕ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)]
    {p : ℕ → ℝ} {I : Set ℝ}
    (hν_pos : ∀ n ∈ posNatSet, ∀ x ∈ I, 0 < cdf (maxOrderStatMeasure ν n) x)
    (hp_nonneg : ∀ n ∈ posNatSet, 0 ≤ p n)
    (hp_pos : ∃ n ∈ posNatSet, 0 < p n)
    (hp_sum : Summable (fun n : ℕ ↦ if 1 ≤ n then p n else 0))
    (h_ratio_inc_n : ∀ x ∈ I,
      MonotoneOn
        (fun n ↦ cdf (maxOrderStatMeasure μ n) x / cdf (maxOrderStatMeasure ν n) x)
        posNatSet)
    (h_rh : ∀ n ∈ posNatSet, RevHazardRateLe (maxOrderStatMeasure ν n) (maxOrderStatMeasure μ n)) :
    CdfRevHazardRateLeOn (randomMaxCdf ν p) (randomMaxCdf μ p) I := by
  refine theorem3_4_randomMax_revHazardRateGe_on
    (fun n _ x _ ↦ cdf_nonneg _ x)
    hν_pos hp_nonneg hp_pos
    (fun x _ ↦ summable_cdf_maxOrderStatMeasure_mul μ hp_nonneg hp_sum x)
    (fun x _ ↦ summable_cdf_maxOrderStatMeasure_mul ν hp_nonneg hp_sum x)
    (fun n₁ hn₁ n₂ _ hle ↦ cdfRevHazardRateLeOn_iff.mpr fun s _ t _ hst ↦
      (revHazardRateLe_iff.mp
        (maxOrderStatMeasure_revHazardRateLe_of_le ν (mem_posNatSet.mp hn₁) hle)) hst)
    h_ratio_inc_n
    (fun n hn ↦ cdfRevHazardRateLeOn_iff.mpr fun s _ t _ hst ↦
      (revHazardRateLe_iff.mp (h_rh n hn)) hst)

/-- **Remark 3.2, Part 1 (`manuscript_revised__1_.tex`, lines 366, 372–374)**:
For a strictly positive family of cumulative distribution functions $G_{n:n}(x) > 0$ on
$M \times I$, the condition $Y_{n_1:n_1} \le_{rh} Y_{n_2:n_2}$ for $n_1 \le n_2$
(`CdfRevHazardRateLeOn (Gₙ n₁) (Gₙ n₂) I`) is equivalent to $x \mapsto G_{n_1:n_1}(x) /
G_{n_2:n_2}(x)$ being decreasing (`AntitoneOn`) on $I$ for $n_1 \le n_2$, which in turn is
equivalent to $(n, x) \mapsto G_{n:n}(x)$ being $TP_2$ on $M \times I$. -/
theorem remark3_2_isTP2KernelOn_iff_cdfRevHazardRateLeOn {Gₙ : ℕ → ℝ → ℝ} {M : Set ℕ} {I : Set ℝ}
    (hGₙ_pos : ∀ n ∈ M, ∀ x ∈ I, 0 < Gₙ n x) :
    (IsTP2KernelOn Gₙ M I ↔
      ∀ ⦃n₁ : ℕ⦄, n₁ ∈ M → ∀ ⦃n₂ : ℕ⦄, n₂ ∈ M → n₁ ≤ n₂ →
        CdfRevHazardRateLeOn (Gₙ n₁) (Gₙ n₂) I) ∧
    ((∀ ⦃n₁ : ℕ⦄, n₁ ∈ M → ∀ ⦃n₂ : ℕ⦄, n₂ ∈ M → n₁ ≤ n₂ →
        CdfRevHazardRateLeOn (Gₙ n₁) (Gₙ n₂) I) ↔
      ∀ ⦃n₁ : ℕ⦄, n₁ ∈ M → ∀ ⦃n₂ : ℕ⦄, n₂ ∈ M → n₁ ≤ n₂ →
        AntitoneOn (fun x ↦ Gₙ n₁ x / Gₙ n₂ x) I) := by
  have h2 :
      (∀ ⦃n₁ : ℕ⦄, n₁ ∈ M → ∀ ⦃n₂ : ℕ⦄, n₂ ∈ M → n₁ ≤ n₂ →
        CdfRevHazardRateLeOn (Gₙ n₁) (Gₙ n₂) I) ↔
      ∀ ⦃n₁ : ℕ⦄, n₁ ∈ M → ∀ ⦃n₂ : ℕ⦄, n₂ ∈ M → n₁ ≤ n₂ →
        AntitoneOn (fun x ↦ Gₙ n₁ x / Gₙ n₂ x) I := by
    constructor
    · intro h n₁ hn₁ n₂ hn₂ hn
      exact (cdfRevHazardRateLeOn_iff_antitoneOn_div (hGₙ_pos n₂ hn₂)).mp (h hn₁ hn₂ hn)
    · intro h n₁ hn₁ n₂ hn₂ hn
      exact (cdfRevHazardRateLeOn_iff_antitoneOn_div (hGₙ_pos n₂ hn₂)).mpr (h hn₁ hn₂ hn)
  exact ⟨(isTP2KernelOn_iff_antitoneOn_first_div hGₙ_pos).trans h2.symm, h2⟩

/-- **Remark 3.2, Part 2 (`manuscript_revised__1_.tex`, lines 372–374)**:
Connection between Theorems 3.1–3.4 and Theorems 2.1–2.2 (Shaked & Shanthikumar, 2007,
Theorems 1.B.28 and 1.B.57): for any sequence of independent non-identical random variables
$Y_1, Y_2, \dots$ with laws $\nu_i$, Theorem 2.1 guarantees $Y_{1:n_1} \ge_{hr} Y_{1:n_2}$ (so
$\bar G_{1:n}$ is $RR_2$ on $\mathcal{N}^+ \times [0, \infty)$) and Theorem 2.2 guarantees
$Y_{n_1:n_1} \le_{rh} Y_{n_2:n_2}$ (so $G_{n:n}$ is $TP_2$ on
$\mathcal{N}^+ \times [0, \infty)$) for all $1 \le n_1 \le n_2$. -/
theorem remark3_2_min_hazardRate_and_max_revHazardRate (ν : ℕ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] :
    ((∀ ⦃n₁ n₂ : ℕ⦄, 1 ≤ n₁ → n₁ ≤ n₂ →
        HazardRateLe (minOrderStatMeasure ν n₂) (minOrderStatMeasure ν n₁)) ∧
      IsRR2KernelOn (fun n x ↦ survivalFun (minOrderStatMeasure ν n) x)
        posNatSet (Set.Ici 0)) ∧
    ((∀ ⦃n₁ n₂ : ℕ⦄, 1 ≤ n₁ → n₁ ≤ n₂ →
        RevHazardRateLe (maxOrderStatMeasure ν n₁) (maxOrderStatMeasure ν n₂)) ∧
      IsTP2KernelOn (fun n x ↦ cdf (maxOrderStatMeasure ν n) x)
        posNatSet (Set.Ici 0)) :=
  ⟨⟨fun _ _ hn₁ hle ↦ minOrderStatMeasure_hazardRateLe_of_le ν hn₁ hle,
    isRR2KernelOn_survivalFun_minOrderStatMeasure ν⟩,
   ⟨fun _ _ hn₁ hle ↦ maxOrderStatMeasure_revHazardRateLe_of_le ν hn₁ hle,
    isTP2KernelOn_cdf_maxOrderStatMeasure ν⟩⟩

end Papers.arxiv_2402_09174
