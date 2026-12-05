module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zakaria Derbazi, "On a connection between
   total positivity and Bernoulli stopping problems", arXiv:2411.07103,
   https://arxiv.org/abs/2411.07103. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07103.LastSuccessProb
public import Papers.arxiv_2411_07103.UnimodalStopping

import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure

/-!
# Optimal Threshold Stopping Rules for Last-Success Bernoulli Problems

This module formalizes the optimal threshold stopping theorems in Section 4 (`\label{sec5}`,
lines 580–636) of Zakaria Derbazi, *"On a connection between total positivity and Bernoulli
stopping problems"* (`arXiv:2411.07103`), building on `Papers.arxiv_2411_07103.LastSuccessProb`
and `Papers.arxiv_2411_07103.UnimodalStopping`.

## Main declarations

- `Papers.arxiv_2411_07103.cor_threshold_of_unimodal`: optimality of $\tau_{k^*}$ whenever
  $f_k \le g_k$ for $1 \le k < k^*$ and $g_k \le f_k$ for $k \ge k^*$.
- `Papers.arxiv_2411_07103.thm_existence_any_l_to_m` and
  `thm_unimodality_lastm_infinite`: sharp optimal threshold rules and optimal values for
  stopping on between $\ell$ and $m$ final successes and on the last $m$ successes under
  $p_k \in [0, 1)$ and $\sum p_k < \infty$.
- `Papers.arxiv_2411_07103.counterexample_thm_unimodality_lastm_infinite` and
  `Papers.arxiv_2411_07103.counterexample_thm_existence_any_l_to_m`: infinite-horizon Bernoulli
  counterexamples ($p_k \in (0, 1)$, $\sum p_k < \infty$) refuting the literal printed thresholds
  and optimal values in Theorems 4.3 and 4.4.
- `Papers.arxiv_2411_07103.lastSuccess_witness_geometric`: non-vacuous benchmark witness on
  `Ω := ℕ → Bool` with $p_k = 2^{-k}$, verifying $j^* = 2$, $k^* = 1$, and strictly positive
  optimal probability.

## Source correspondence

- `myopic_20251225.tex:580-586`: `thm_unimodality_lastm_infinite` and
  `counterexample_thm_unimodality_lastm_infinite`.
- `myopic_20251225.tex:608-614`:
  `thm_existence_any_l_to_m` and `counterexample_thm_existence_any_l_to_m`.

## Formalization notes

1. **Off-by-one threshold index in Theorem 4.3 (`\label{thm:unimodality.lastm.infinite}`,
   `myopic_20251225.tex:580-586`)**: the statement defines
   $k^* := \min \{j : e_m(j) \le e_{m-1}(j)\}$ and claims $\tau_{k^*}$ is optimal with optimal
   value $s_m(k^*)$. Because the stopping reward at epoch $k$ is $f_k = s_{m-1}(k + 1)$ and the
   continuation payoff is $g_k = s_m(k + 1)$, the myopic inequality $g_k \le f_k$ is
   $e_m(k + 1) \le e_{m-1}(k + 1)$, so the true optimal threshold is $k^* = \max(1, j^* - 1)$ where
   $j^* = \min \{j \ge 1 : e_m(j) \le e_{m-1}(j)\}$, with optimal probability $s_m(k^*)$.
   `counterexample_thm_unimodality_lastm_infinite` refutes both the printed rule and printed value
   on $p_k = 2^{-k}$, $m = 1$ ($j^* = 2$, $s_1(2) < s_1(1)$), and `thm_unimodality_lastm_infinite`
   proves the sharp repaired theorem.
2. **Subscript shift and threshold offset in Theorem 4.4 (`\label{thm:existence.any_l_to_m}`,
   `myopic_20251225.tex:608-614, 628`)**: Eq. `(threshold.mth)` (`:611`) prints
   $\ell^* := \min \{j : e_{m-1}(j) \le e_\ell(j)\}$ (and `:628` writes
   $e_{m-1}(j) \ge e_\ell(j)$) with claimed optimal value $u_m(\ell^*; \ell)$. Telescoping
   $u_{m-1}(j; \ell - 1) - u_m(j; \ell) = s_0(j)(e_{\ell - 1}(j) - e_m(j))$ requires comparing
   $e_m(j)$ against $e_{\ell - 1}(j)$ and shifting by $-1$ to $k^* = \max(1, j^* - 1)$. For
   $\ell = 1, m = 2$, both printed inequalities collapse tautologically to $e_1(j) \le e_1(j)$
   ($\ell^* = 1$); `counterexample_thm_existence_any_l_to_m` exhibits $p_k \in (0, 1)$ with
   $\sum p_k < \infty$ where $u_2(1; 1) < u_2(2; 1)$, and `thm_existence_any_l_to_m` proves the
   sharp repaired theorem (see also `Papers/arxiv_2411_07103/README.md`, `## Formalization Notes`).
-/

namespace Papers.arxiv_2411_07103

public section

open Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

/-! ### Section 4: Optimal threshold rules and last-success optimality theorems -/

section LastSuccessOptimality

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

private lemma measurable_of_isStoppingTime'' {ℱ : Filtration ℕ m0} {τ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime ℱ τ) : Measurable τ := by
  have htop_meas : MeasurableSet {ω : Ω | τ ω = ⊤} := by
    have heq : {ω : Ω | τ ω = ⊤} = (⋃ n : ℕ, {ω : Ω | τ ω ≤ (n : WithTop ℕ)})ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      cases τ ω with
      | top => simp
      | coe n =>
        simp only [WithTop.coe_ne_top, false_iff, not_forall, not_not]
        exact ⟨n, le_rfl⟩
    rw [heq]
    exact (MeasurableSet.iUnion fun n ↦ ℱ.le n _ (hτ n)).compl
  refine measurable_to_countable' fun x ↦ ?_
  cases x with
  | top => exact htop_meas
  | coe n =>
    change MeasurableSet (τ ⁻¹' {((n : ℕ) : WithTop ℕ)})
    cases n with
    | zero =>
      have heq : τ ⁻¹' {((0 : ℕ) : WithTop ℕ)} = {ω : Ω | τ ω ≤ ((0 : ℕ) : WithTop ℕ)} := by
        ext ω
        simp [nonpos_iff_eq_zero]
      rw [heq]
      exact ℱ.le 0 _ (hτ 0)
    | succ k =>
      have heq : τ ⁻¹' {(Nat.cast (k + 1) : WithTop ℕ)} =
          {ω : Ω | τ ω ≤ (Nat.cast (k + 1) : WithTop ℕ)} \
            {ω : Ω | τ ω ≤ (Nat.cast k : WithTop ℕ)} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
        cases τ ω with
        | top => exact iff_of_false (WithTop.top_ne_natCast (k + 1)) (by simp)
        | coe m =>
          change (Nat.cast m : WithTop ℕ) = (Nat.cast (k + 1) : WithTop ℕ) ↔
            (Nat.cast m : WithTop ℕ) ≤ (Nat.cast (k + 1) : WithTop ℕ) ∧
            ¬ (Nat.cast m : WithTop ℕ) ≤ (Nat.cast k : WithTop ℕ)
          simp only [Nat.cast_inj, Nat.cast_le]
          omega
      rw [heq]
      exact (ℱ.le (k + 1) _ (hτ (k + 1))).diff (ℱ.le k _ (hτ k))

/-- **Optimality of threshold stopping rules**: if `1 ≤ kStar`, `f k ≤ continuationPayoff p f k`
for `1 ≤ k < kStar`, and `continuationPayoff p f k ≤ f k` for `k ≥ kStar`, then
`thresholdRule X kStar` is infinite-horizon admissible and maximizes expected stopped reward over
all admissible stopping rules `τ`, with expected value `continuationPayoff p f (kStar - 1)`. -/
theorem cor_threshold_of_unimodal {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p f : ℕ → ℝ} {X : ℕ → Ω → ℝ}
    (hX : IsBernoulliTrials μ p X) (hf_nn : ∀ k ≥ 1, 0 ≤ f k)
    {M : ℝ} (hf : ∀ k ≥ 1, |f k| ≤ M)
    {kStar : ℕ} (hkStar : 1 ≤ kStar)
    (hle_before : ∀ k : ℕ, 1 ≤ k → k < kStar → f k ≤ continuationPayoff p f k)
    (hge_after : ∀ k : ℕ, kStar ≤ k → continuationPayoff p f k ≤ f k) :
    let ℱ := bernoulliFiltration X (fun _ hk ↦ hX.measurable hk)
    let Y := bernoulliReward X f 0
    let τStar := thresholdRule X kStar
    IsInfiniteAdmissibleStoppingTime ℱ τStar ∧
      ∫ ω, stoppedBernoulliReward Y τStar ω ∂μ = continuationPayoff p f (kStar - 1) ∧
      ∀ τ : Ω → WithTop ℕ, IsInfiniteAdmissibleStoppingTime ℱ τ →
        ∫ ω, stoppedBernoulliReward Y τ ω ∂μ ≤ ∫ ω, stoppedBernoulliReward Y τStar ω ∂μ := by
  intro ℱ Y τStar
  have hp : ∀ k ≥ 1, 0 ≤ p k ∧ p k ≤ 1 := fun k hk ↦ hX.prob_mem_Icc hk
  have hM : 0 ≤ M := (abs_nonneg _).trans (hf 1 le_rfl)
  have hτStar_adm : IsInfiniteAdmissibleStoppingTime ℱ τStar :=
    isInfiniteAdmissibleStoppingTime_thresholdRule (fun _ hk ↦ hX.measurable hk) kStar
  have hτStar_val :
      ∫ ω, stoppedBernoulliReward Y τStar ω ∂μ = continuationPayoff p f (kStar - 1) := by
    have h1 : kStar - 1 + 1 = kStar := Nat.sub_add_cancel hkStar
    simpa [Y, τStar, h1] using
      integral_stoppedBernoulliReward_thresholdRule hX ⟨M, hf⟩ (kStar - 1)
  let W : ℕ → ℝ := fun n ↦
    if n < kStar - 1 then continuationPayoff p f (kStar - 1) else continuationPayoff p f n
  have hW_nn : ∀ n : ℕ, 0 ≤ W n := fun n ↦ by
    dsimp [W]
    split_ifs <;> exact continuationPayoff_nonneg hp hf_nn _
  have hg_up : ∀ r : ℕ, 1 ≤ r → r < kStar →
      continuationPayoff p f (r - 1) ≤ continuationPayoff p f r := by
    intro r hr1 hrk
    have hpred := continuationPayoff_pred_eq hp ⟨M, hf⟩ hr1
    have hpr := hp r hr1
    have hfr := hle_before r hr1 hrk
    nlinarith
  have hf_le_W : ∀ r : ℕ, 1 ≤ r → r < kStar → f r ≤ W r := by
    intro r hr1 hrk
    refine (hle_before r hr1 hrk).trans ?_
    dsimp [W]
    split_ifs with hlt
    · have hind : ∀ d : ℕ, r + d ≤ kStar - 1 →
          continuationPayoff p f r ≤ continuationPayoff p f (r + d) := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ m ih =>
          intro hm
          have hstep := hg_up (r + m + 1) (by omega) (by omega)
          have hidx : r + m + 1 - 1 = r + m := by omega
          rw [hidx] at hstep
          exact (ih (by omega)).trans hstep
      have h1 := hind ((kStar - 1) - r) (by omega)
      have hidx : r + (kStar - 1 - r) = kStar - 1 := by omega
      rwa [hidx] at h1
    · exact le_rfl
  have hW_step : ∀ n : ℕ,
      p (n + 1) * max (f (n + 1)) (W (n + 1)) + (1 - p (n + 1)) * W (n + 1) ≤ W n := by
    intro n
    have hp1 := hp (n + 1) (by omega)
    by_cases hcase : n + 1 < kStar
    · have hWn : W n = continuationPayoff p f (kStar - 1) := by
        dsimp [W]; exact ite_eq_left_iff.mpr (by omega)
      have hWn1 : W (n + 1) = continuationPayoff p f (kStar - 1) := by
        dsimp [W]
        split_ifs with hlt
        · rfl
        · congr 1; omega
      have hmax : max (f (n + 1)) (W (n + 1)) ≤ W (n + 1) :=
        max_le (hf_le_W (n + 1) (by omega) hcase) le_rfl
      rw [hWn, ← hWn1]
      nlinarith
    · have hWn : W n = continuationPayoff p f n := by
        dsimp [W]; exact ite_eq_right_iff.mpr (by omega)
      have hWn1 : W (n + 1) = continuationPayoff p f (n + 1) := by
        dsimp [W]; exact ite_eq_right_iff.mpr (by omega)
      have hmax : max (f (n + 1)) (W (n + 1)) = f (n + 1) := by
        rw [hWn1]
        exact max_eq_left (hge_after (n + 1) (by omega))
      have hpred := continuationPayoff_pred_eq hp ⟨M, hf⟩ (show 1 ≤ n + 1 by omega)
      rw [Nat.add_sub_cancel] at hpred
      rw [hmax, hWn1, hWn, hpred]
  have hW0 : W 0 = continuationPayoff p f (kStar - 1) := by
    dsimp [W]
    split_ifs with hlt
    · rfl
    · have : kStar = 1 := by omega
      subst this
      rfl
  refine ⟨hτStar_adm, hτStar_val, fun τ hτ ↦ ?_⟩
  have hτ_adm := isInfiniteAdmissibleStoppingTime_iff.mp hτ
  have hτ_meas : Measurable τ := measurable_of_isStoppingTime'' hτ_adm.1
  let τN : ℕ → Ω → WithTop ℕ := fun N ω ↦ min (τ ω) ((N + 1 : ℕ) : WithTop ℕ)
  have hY_meas : Measurable (fun q : WithTop ℕ × Ω ↦ Y q.1 q.2) := by
    refine measurable_from_prod_countable_right fun n ↦ ?_
    cases n with
    | top =>
      simp only [Y, bernoulliReward_top]
      exact measurable_const
    | coe m =>
      change Measurable fun y ↦ Y ((m : ℕ) : WithTop ℕ) y
      simp only [Y, bernoulliReward_coe]
      split_ifs
      · exact measurable_const
      · exact (hX.measurable (by omega)).mul_const _
  have hstop_meas : ∀ σ : Ω → WithTop ℕ, Measurable σ →
      Measurable (stoppedBernoulliReward Y σ) := by
    intro σ hσm
    have heq_fn : stoppedBernoulliReward Y σ =
        (fun q : WithTop ℕ × Ω ↦ Y q.1 q.2) ∘ (fun ω ↦ (σ ω, ω)) := by
      ext ω
      exact stoppedBernoulliReward_apply Y σ ω
    rw [heq_fn]
    exact hY_meas.comp (hσm.prodMk measurable_id)
  have hstop_nonneg : ∀ (σ : Ω → WithTop ℕ) (ω : Ω),
      0 ≤ stoppedBernoulliReward Y σ ω := by
    intro σ ω
    rw [stoppedBernoulliReward_apply]
    cases σ ω with
    | top =>
      dsimp only [Y]; rw [bernoulliReward_def]
    | coe m =>
      cases m with
      | zero =>
        dsimp only [Y]; rw [bernoulliReward_def]
      | succ r =>
        dsimp only [Y]; rw [bernoulliReward_def]; dsimp only
        exact mul_nonneg (hX.nonneg (by omega) ω) (hf_nn (r + 1) (by omega))
  have hstop_bound : ∀ (σ : Ω → WithTop ℕ) (ω : Ω),
      ‖stoppedBernoulliReward Y σ ω‖ ≤ M := by
    intro σ ω
    rw [Real.norm_eq_abs, stoppedBernoulliReward_apply]
    cases σ ω with
    | top =>
      dsimp only [Y]; rw [bernoulliReward_def]; dsimp only
      rw [abs_zero]
      exact hM
    | coe m =>
      cases m with
      | zero =>
        dsimp only [Y]; rw [bernoulliReward_def]; dsimp only
        rw [abs_zero]
        exact hM
      | succ r =>
        dsimp only [Y]; rw [bernoulliReward_def]; dsimp only
        rw [abs_mul]
        calc
          |X (r + 1) ω| * |f (r + 1)| ≤ 1 * M :=
            mul_le_mul (hX.abs_le_one (by omega) ω) (hf (r + 1) (by omega))
              (abs_nonneg _) zero_le_one
          _ = M := one_mul M
  let Fmin : ℕ → Ω → ℝ := fun N ω ↦
    min (stoppedBernoulliReward Y τ ω) (stoppedBernoulliReward Y (τN N) ω)
  have hFmin_meas : ∀ N : ℕ, Measurable (Fmin N) := fun N ↦
    (hstop_meas τ hτ_meas).min (hstop_meas (τN N) (hτ_meas.min measurable_const))
  have hFmin_bound : ∀ (N : ℕ) (ω : Ω), ‖Fmin N ω‖ ≤ M := by
    intro N ω
    have hnn : 0 ≤ Fmin N ω := le_min (hstop_nonneg τ ω) (hstop_nonneg (τN N) ω)
    have hle : Fmin N ω ≤ M :=
      (min_le_right _ _).trans ((le_abs_self _).trans (hstop_bound (τN N) ω))
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hle
  have htend_int : Tendsto (fun N : ℕ ↦ ∫ ω, Fmin N ω ∂μ)
      atTop (𝓝 (∫ ω, stoppedBernoulliReward Y τ ω ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun N ↦ (hFmin_meas N).aestronglyMeasurable)
      (integrable_const M)
      (fun N ↦ ae_of_all μ fun ω ↦ hFmin_bound N ω)
      (ae_of_all μ fun ω ↦ ?_)
    cases h : τ ω with
    | top =>
      have hterm_top : (fun N : ℕ ↦ Fmin N ω) = fun _ : ℕ ↦ 0 := by
        ext N
        dsimp [Fmin]
        rw [stoppedBernoulliReward_apply, h]
        dsimp only [Y]; rw [bernoulliReward_def]; dsimp only
        exact min_eq_left (hstop_nonneg (τN N) ω)
      rw [stoppedBernoulliReward_apply, h]
      dsimp only [Y]; rw [bernoulliReward_def]; dsimp only
      rw [hterm_top]
      exact tendsto_const_nhds
    | coe m =>
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop m] with N hNm
      have hmin : τN N ω = ((m : ℕ) : WithTop ℕ) := by
        dsimp [τN]
        rw [h]
        exact min_eq_left (WithTop.coe_le_coe.mpr (Nat.le_succ_of_le hNm))
      dsimp [Fmin]
      rw [stoppedBernoulliReward_apply, stoppedBernoulliReward_apply, hmin, h]
      exact (min_self _).symm
  have hstep_le : ∀ N : ℕ,
      ∫ ω, Fmin N ω ∂μ ≤ continuationPayoff p f (kStar - 1) := by
    intro N
    let H := N + 1
    have hH : 1 ≤ H := by omega
    let Z : ℕ → Ω → ℝ := fun k ω ↦ bernoulliReward X f 0 (k : WithTop ℕ) ω
    have hZ_meas : ∀ k ≤ H, StronglyMeasurable[ℱ k] (Z k) :=
      fun k _ ↦ stronglyAdapted_bernoulliReward (fun _ hk ↦ hX.measurable hk) f 0 k
    have hZ_int : ∀ k ≤ H, Integrable (Z k) μ :=
      fun k _ ↦ integrable_bernoulliReward_nat hX f 0 k
    have hce_X : ∀ n : ℕ, μ[X (n + 1) | ℱ n] =ᵐ[μ] fun _ ↦ p (n + 1) := by
      intro n
      have hmeas : StronglyMeasurable[MeasurableSpace.comap (X (n + 1)) inferInstance]
          (X (n + 1)) := (Measurable.of_comap_le le_rfl).stronglyMeasurable
      have hind := indep_comap_bernoulliFiltration hX n
      have hce := condExp_indep_eq (hX.measurable (by omega)).comap_le (ℱ.le n) hmeas hind
      filter_upwards [hce] with ω hω
      rw [hω, hX.integral_eq (by omega)]
    have hsnell_ae : ∀ d m, m ≤ H → H - m = d →
        snellEnvelope Z ℱ μ H m ≤ᵐ[μ] fun ω ↦ max (Z m ω) (W m) := by
      intro d
      induction d with
      | zero =>
        intro m _ hsub
        have hm : m = H := by omega
        subst hm
        refine ae_of_all μ fun ω ↦ ?_
        rw [snellEnvelope_self]
        exact le_max_left _ _
      | succ d ih =>
        intro m hm hsub
        have hlt : m < H := by omega
        have hih := ih (m + 1) hlt (by omega)
        let c := max (f (m + 1)) (W (m + 1)) - W (m + 1)
        have hdecomp : (fun ω ↦ max (Z (m + 1) ω) (W (m + 1))) =
            fun ω ↦ W (m + 1) + c * X (m + 1) ω := by
          ext ω
          dsimp only [Z, c]
          rw [bernoulliReward_def]
          dsimp only
          rcases hX.zero_or_one (show 1 ≤ m + 1 by omega) ω with h0 | h1
          · rw [h0, zero_mul, mul_zero, add_zero, max_eq_right (hW_nn (m + 1))]
          · rw [h1, one_mul, mul_one, add_sub_cancel]
        have hint1 : Integrable (fun _ : Ω ↦ W (m + 1)) μ := integrable_const _
        have hint2 : Integrable (X (m + 1)) μ := by
          refine Integrable.mono' (integrable_const (1 : ℝ))
            (hX.measurable (by omega)).aestronglyMeasurable (ae_of_all μ fun ω ↦ ?_)
          rw [Real.norm_eq_abs]
          exact hX.abs_le_one (by omega) ω
        have hmax_int : Integrable (fun ω ↦ max (Z (m + 1) ω) (W (m + 1))) μ := by
          rw [hdecomp]
          exact hint1.add (hint2.const_mul c)
        have hcond1 : μ[snellEnvelope Z ℱ μ H (m + 1) | ℱ m] ≤ᵐ[μ]
            μ[fun ω ↦ max (Z (m + 1) ω) (W (m + 1)) | ℱ m] :=
          condExp_mono (integrable_snellEnvelope hZ_int hlt) hmax_int hih
        have hcond2 : μ[fun ω ↦ max (Z (m + 1) ω) (W (m + 1)) | ℱ m] =ᵐ[μ]
            fun _ ↦ W (m + 1) + c * p (m + 1) := by
          have hpi : (fun ω ↦ W (m + 1) + c * X (m + 1) ω) =
              (fun _ : Ω ↦ W (m + 1)) + c • X (m + 1) := by
            ext ω; simp [smul_eq_mul]
          rw [hdecomp, hpi]
          have hadd := condExp_add hint1 (hint2.smul c) (ℱ m)
          have hsmul := @condExp_smul Ω ℝ ℝ _ m0 μ _ _ _ _ c (X (m + 1)) (ℱ m)
          have hconst : μ[fun _ : Ω ↦ W (m + 1) | ℱ m] =ᵐ[μ] fun _ ↦ W (m + 1) :=
            EventuallyEq.of_eq (condExp_const (ℱ.le m) (W (m + 1)))
          filter_upwards [hadd, hsmul, hconst, hce_X m] with ω ha hs hc hx
          rw [ha, Pi.add_apply, hc, hs, Pi.smul_apply, smul_eq_mul, hx]
        filter_upwards [hcond1, hcond2] with ω h1 h2
        rw [snellEnvelope_of_lt Z ℱ μ hlt ω]
        refine max_le_max le_rfl (h1.trans ?_)
        rw [h2]
        dsimp [c]
        have hstep := hW_step m
        linarith
    have hsnell_1 := hsnell_ae (H - 1) 1 hH rfl
    let c := max (f 1) (W 1) - W 1
    have hdecomp : (fun ω ↦ max (Z 1 ω) (W 1)) = fun ω ↦ W 1 + c * X 1 ω := by
      ext ω
      dsimp only [Z, c]
      rw [bernoulliReward_def]
      dsimp only
      rcases hX.zero_or_one le_rfl ω with h0 | h1
      · rw [h0, zero_mul, mul_zero, add_zero, max_eq_right (hW_nn 1)]
      · rw [h1, one_mul, mul_one, add_sub_cancel]
    have hint2 : Integrable (X 1) μ :=
      Integrable.mono' (integrable_const (1 : ℝ))
        (hX.measurable le_rfl).aestronglyMeasurable
        (ae_of_all μ fun ω ↦ by rw [Real.norm_eq_abs]; exact hX.abs_le_one le_rfl ω)
    have hint_max : Integrable (fun ω ↦ max (Z 1 ω) (W 1)) μ := by
      rw [hdecomp]
      exact (integrable_const _).add (hint2.const_mul c)
    have hint_snell1 : ∫ ω, snellEnvelope Z ℱ μ H 1 ω ∂μ ≤ W 0 := by
      calc
        ∫ ω, snellEnvelope Z ℱ μ H 1 ω ∂μ
          ≤ ∫ ω, max (Z 1 ω) (W 1) ∂μ :=
            integral_mono_ae (integrable_snellEnvelope hZ_int hH) hint_max hsnell_1
        _ = ∫ ω, (W 1 + c * X 1 ω) ∂μ := by rw [hdecomp]
        _ = W 1 + c * ∫ ω, X 1 ω ∂μ := by
            rw [integral_add (integrable_const _) (hint2.const_mul c),
              integral_const, probReal_univ, one_smul, integral_const_mul]
        _ = p 1 * max (f 1) (W 1) + (1 - p 1) * W 1 := by
            rw [hX.integral_eq le_rfl]; dsimp [c]; ring
        _ ≤ W 0 := hW_step 0
    have hτN_adm : IsAdmissibleStoppingTime ℱ 1 H (τN N) :=
      ⟨hτ_adm.1.min_const H,
        fun ω ↦ le_min (hτ_adm.2 ω) (WithTop.coe_le_coe.mpr hH),
        fun _ ↦ min_le_right _ _⟩
    have heq_s : stoppedBernoulliReward Y (τN N) = stoppedValue Z (τN N) := by
      ext ω
      exact stoppedBernoulliReward_eq_stoppedValue Y
        (ne_top_of_le_ne_top WithTop.coe_ne_top (hτN_adm.2.2 ω))
    have hFmin_int : Integrable (Fmin N) μ :=
      Integrable.mono' (integrable_const M) (hFmin_meas N).aestronglyMeasurable
        (ae_of_all μ fun ω ↦ hFmin_bound N ω)
    have hτN_int : Integrable (stoppedBernoulliReward Y (τN N)) μ :=
      Integrable.mono' (integrable_const M)
        (hstop_meas (τN N) (hτ_meas.min measurable_const)).aestronglyMeasurable
        (ae_of_all μ fun ω ↦ hstop_bound (τN N) ω)
    have hle_int : ∫ ω, Fmin N ω ∂μ ≤ ∫ ω, stoppedBernoulliReward Y (τN N) ω ∂μ :=
      integral_mono hFmin_int hτN_int fun ω ↦ min_le_right _ _
    refine hle_int.trans ?_
    rw [heq_s, ← hW0]
    exact (integral_stoppedValue_le_snellEnvelope hH hτN_adm hZ_meas hZ_int).trans hint_snell1
  rw [hτStar_val]
  exact le_of_tendsto' htend_int hstep_le

/-- **Optimal stopping on between $\ell$ and $m$ final successes**: for $1 \le \ell \le m$, let
$j^* = \min \{j \ge 1 : e_m(j) \le e_{\ell - 1}(j)\}$ and $k^* = \max(1, j^* - 1)$. Then the
threshold stopping rule $\tau_{k^*} = \inf \{k \ge k^* : X_k = 1\}$ is infinite-horizon admissible
and maximizes $\mathbb{P}[\ell \le \sum_{j \ge \tau} X_j \le m]$ over all admissible stopping
rules $\tau$, with optimal probability $u_m(k^*; \ell)$. -/
theorem thm_existence_any_l_to_m {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℕ → ℝ} {X : ℕ → Ω → ℝ}
    (hX : IsBernoulliTrials μ p X) (hp : ∀ j ≥ 1, 0 ≤ p j ∧ p j < 1)
    (hsum : Summable (fun j : ℕ ↦ p (j + 1))) {l m : ℕ} (hl : 1 ≤ l) (hlm : l ≤ m) :
    let ℱ := bernoulliFiltration X (fun _ hk ↦ hX.measurable hk)
    let jStar := sInf {j : ℕ | 1 ≤ j ∧ infOddsEsymm p m j ≤ infOddsEsymm p (l - 1) j}
    let kStar := max 1 (jStar - 1)
    let τStar := thresholdRule X kStar
    1 ≤ jStar ∧
      1 ≤ kStar ∧
      IsInfiniteAdmissibleStoppingTime ℱ τStar ∧
      μ.real (lastSuccessRangeEvent X τStar l m) = infRangeSuccessProb p m kStar l ∧
      ∀ τ : Ω → WithTop ℕ, IsInfiniteAdmissibleStoppingTime ℱ τ →
        μ.real (lastSuccessRangeEvent X τ l m) ≤ μ.real (lastSuccessRangeEvent X τStar l m) := by
  intro ℱ jStar kStar τStar
  let S := {j : ℕ | 1 ≤ j ∧ infOddsEsymm p m j ≤ infOddsEsymm p (l - 1) j}
  have hS_ne : S.Nonempty := exists_infOddsEsymm_le hp hsum hl hlm
  have hjStar_mem : jStar ∈ S := Nat.sInf_mem hS_ne
  have hjStar1 : 1 ≤ jStar := hjStar_mem.1
  have hkStar1 : 1 ≤ kStar := le_max_left 1 (jStar - 1)
  have hge_imp : ∀ j ≥ jStar, infOddsEsymm p m j ≤ infOddsEsymm p (l - 1) j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact hjStar_mem.2
    | succ r hr ih => exact infOddsEsymm_le_imp_succ hp hsum hl hlm (hjStar1.trans hr) ih
  have hlt_imp : ∀ j : ℕ, 1 ≤ j → j < jStar →
      infOddsEsymm p (l - 1) j < infOddsEsymm p m j := by
    intro j hj1 hjj
    by_contra hle
    push Not at hle
    exact not_lt_of_ge (Nat.sInf_le (⟨hj1, hle⟩ : j ∈ S)) hjj
  let f : ℕ → ℝ := fun k ↦ infRangeSuccessProb p (m - 1) (k + 1) (l - 1)
  have hf_nn : ∀ k ≥ 1, 0 ≤ f k := fun k _ ↦
    infRangeSuccessProb_nonneg hp hsum (m - 1) (by omega) (l - 1)
  have hf_bdd : ∀ k ≥ 1, |f k| ≤ (m : ℝ) := by
    intro k _
    dsimp [f]
    rw [abs_of_nonneg (infRangeSuccessProb_nonneg hp hsum (m - 1) (by omega) (l - 1)),
      infRangeSuccessProb_def]
    calc
      ∑ j ∈ Finset.Icc (l - 1) (m - 1), infSuccessProb p j (k + 1)
        ≤ ∑ _ ∈ Finset.Icc (l - 1) (m - 1), (1 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ infSuccessProb_le_one hp hsum j (by omega)
      _ = ((Finset.Icc (l - 1) (m - 1)).card : ℝ) := by simp
      _ ≤ (m : ℝ) := by
        exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc (l - 1) (m - 1)).card ≤ m)
  have hdiff_eq : ∀ k ≥ 1, continuationPayoff p f k - f k =
      (1 - p (k + 1)) * tailZeroProb p (k + 2) *
        (infOddsEsymm p m (k + 1) - infOddsEsymm p (l - 1) (k + 1)) := by
    intro k _
    rw [continuationPayoff_infRangeSuccessProb hp hsum hl hlm k]
    have hsub := infRangeSuccessProb_pred_sub_eq (p := p) hl hlm (k + 1)
    have htail := tailZeroProb_eq_one_sub_mul hp hsum (show 1 ≤ k + 1 by omega)
    dsimp [f]
    rw [htail] at hsub
    linarith
  have hle_before : ∀ k : ℕ, 1 ≤ k → k < kStar → f k ≤ continuationPayoff p f k := by
    intro k hk1 hkk
    have hk_lt_j : k + 1 < jStar := by dsimp [kStar] at hkk; omega
    have hdiff := hdiff_eq k hk1
    have hpos_coeff : 0 < (1 - p (k + 1)) * tailZeroProb p (k + 2) :=
      mul_pos (sub_pos.mpr (hp (k + 1) (by omega)).2) (tailZeroProb_pos hp hsum (by omega))
    have hpos_e : 0 < infOddsEsymm p m (k + 1) - infOddsEsymm p (l - 1) (k + 1) :=
      sub_pos.mpr (hlt_imp (k + 1) (by omega) hk_lt_j)
    linarith [mul_pos hpos_coeff hpos_e]
  have hge_after : ∀ k : ℕ, kStar ≤ k → continuationPayoff p f k ≤ f k := by
    intro k hkk
    have hj_le_k : jStar ≤ k + 1 := by dsimp [kStar] at hkk; omega
    have hdiff := hdiff_eq k (hkStar1.trans hkk)
    have hpos_coeff : 0 ≤ (1 - p (k + 1)) * tailZeroProb p (k + 2) :=
      mul_nonneg (sub_nonneg.mpr (hp (k + 1) (by omega)).2.le)
        (tailZeroProb_pos hp hsum (by omega)).le
    have hneg_e : infOddsEsymm p m (k + 1) - infOddsEsymm p (l - 1) (k + 1) ≤ 0 :=
      sub_nonpos.mpr (hge_imp (k + 1) hj_le_k)
    linarith [mul_nonpos_of_nonneg_of_nonpos hpos_coeff hneg_e]
  obtain ⟨hτStar_adm, hτStar_cont, hτStar_max⟩ :=
    cor_threshold_of_unimodal hX hf_nn hf_bdd hkStar1 hle_before hge_after
  have hlink_star :=
    integral_bernoulliReward_eq_prob_lastSuccessRangeEvent hX hp hsum hl hlm hτStar_adm
  have hcont_val : continuationPayoff p f (kStar - 1) = infRangeSuccessProb p m kStar l := by
    have h1 := continuationPayoff_infRangeSuccessProb hp hsum hl hlm (kStar - 1)
    have hidx : kStar - 1 + 1 = kStar := by omega
    rwa [hidx] at h1
  refine ⟨hjStar1, hkStar1, hτStar_adm, ?_, fun τ hτ ↦ ?_⟩
  · linarith
  · have hlink_τ := integral_bernoulliReward_eq_prob_lastSuccessRangeEvent hX hp hsum hl hlm hτ
    linarith [hτStar_max τ hτ]

/-- **Optimal stopping on the last $m$ successes**:
for $m \ge 1$, let $j^* = \min \{j \ge 1 : e_m(j) \le e_{m - 1}(j)\}$ and $k^* = \max(1, j^* - 1)$.
Then $\tau_{k^*} = \inf \{k \ge k^* : X_k = 1\}$ is infinite-horizon admissible and maximizes
$\mathbb{P}[\sum_{j \ge \tau} X_j = m]$ over all admissible stopping rules $\tau$, with optimal
probability $s_m(k^*)$. -/
theorem thm_unimodality_lastm_infinite {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℕ → ℝ} {X : ℕ → Ω → ℝ}
    (hX : IsBernoulliTrials μ p X) (hp : ∀ j ≥ 1, 0 ≤ p j ∧ p j < 1)
    (hsum : Summable (fun j : ℕ ↦ p (j + 1))) {m : ℕ} (hm : 1 ≤ m) :
    let ℱ := bernoulliFiltration X (fun _ hk ↦ hX.measurable hk)
    let jStar := sInf {j : ℕ | 1 ≤ j ∧ infOddsEsymm p m j ≤ infOddsEsymm p (m - 1) j}
    let kStar := max 1 (jStar - 1)
    let τStar := thresholdRule X kStar
    1 ≤ jStar ∧
      1 ≤ kStar ∧
      IsInfiniteAdmissibleStoppingTime ℱ τStar ∧
      μ.real (lastSuccessRangeEvent X τStar m m) = infSuccessProb p m kStar ∧
      ∀ τ : Ω → WithTop ℕ, IsInfiniteAdmissibleStoppingTime ℱ τ →
        μ.real (lastSuccessRangeEvent X τ m m) ≤ μ.real (lastSuccessRangeEvent X τStar m m) := by
  intro ℱ jStar kStar τStar
  obtain ⟨hj, hk, hadm, hval, hmax⟩ := thm_existence_any_l_to_m hX hp hsum hm le_rfl
  rw [infRangeSuccessProb_def, Finset.Icc_self, Finset.sum_singleton] at hval
  exact ⟨hj, hk, hadm, hval, hmax⟩

end LastSuccessOptimality

/-! ### Section 5: Infinite product Bernoulli witnesses and errata counterexamples -/

section GeometricWitness

private lemma prob_lastSuccessRangeEvent_thresholdRule {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℕ → ℝ} {X : ℕ → Ω → ℝ}
    (hX : IsBernoulliTrials μ p X) (hp : ∀ j ≥ 1, 0 ≤ p j ∧ p j < 1)
    (hsum : Summable (fun j : ℕ ↦ p (j + 1))) {l m k : ℕ}
    (hl : 1 ≤ l) (hlm : l ≤ m) (hk : 1 ≤ k) :
    μ.real (lastSuccessRangeEvent X (thresholdRule X k) l m) =
      infRangeSuccessProb p m k l := by
  let ℱ := bernoulliFiltration X (fun _ hr ↦ hX.measurable hr)
  have hadm : IsInfiniteAdmissibleStoppingTime ℱ (thresholdRule X k) :=
    isInfiniteAdmissibleStoppingTime_thresholdRule (fun _ hr ↦ hX.measurable hr) k
  let f : ℕ → ℝ := fun j ↦ infRangeSuccessProb p (m - 1) (j + 1) (l - 1)
  have hf_bdd : ∃ M : ℝ, ∀ j ≥ 1, |f j| ≤ M := ⟨(m : ℝ), fun j _ ↦ by
    dsimp [f]
    rw [abs_of_nonneg (infRangeSuccessProb_nonneg hp hsum (m - 1) (by omega) (l - 1)),
      infRangeSuccessProb_def]
    calc
      ∑ i ∈ Finset.Icc (l - 1) (m - 1), infSuccessProb p i (j + 1)
        ≤ ∑ _ ∈ Finset.Icc (l - 1) (m - 1), (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ infSuccessProb_le_one hp hsum i (by omega)
      _ = ((Finset.Icc (l - 1) (m - 1)).card : ℝ) := by simp
      _ ≤ (m : ℝ) := by
        exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc (l - 1) (m - 1)).card ≤ m)⟩
  have hlink := integral_bernoulliReward_eq_prob_lastSuccessRangeEvent hX hp hsum hl hlm hadm
  have hthr := integral_stoppedBernoulliReward_thresholdRule hX hf_bdd (k - 1)
  have hcont := continuationPayoff_infRangeSuccessProb hp hsum hl hlm (k - 1)
  rw [Nat.sub_add_cancel hk] at hthr hcont
  linarith

private noncomputable def infiniteBernoulliMeasure (p : ℕ → ℝ)
    (hp : ∀ k ≥ 1, 0 ≤ p k ∧ p k ≤ 1) : Measure (ℕ → Bool) :=
  Measure.infinitePi fun n : ℕ ↦
    ProbabilityTheory.bernoulliMeasure true false ⟨p (n + 1), hp (n + 1) (by omega)⟩

private def geomTrial (k : ℕ) (ω : ℕ → Bool) : ℝ :=
  if k = 0 then 0 else if ω (k - 1) then 1 else 0

private lemma isBernoulliTrials_infinite {p : ℕ → ℝ} (hp : ∀ k ≥ 1, 0 ≤ p k ∧ p k ≤ 1) :
    let : IsProbabilityMeasure (infiniteBernoulliMeasure p hp) := by
      dsimp [infiniteBernoulliMeasure]; infer_instance
    IsBernoulliTrials (infiniteBernoulliMeasure p hp) p geomTrial := by
  let : IsProbabilityMeasure (infiniteBernoulliMeasure p hp) := by
    dsimp [infiniteBernoulliMeasure]; infer_instance
  let μs : ℕ → Measure Bool := fun n ↦
    ProbabilityTheory.bernoulliMeasure true false ⟨p (n + 1), hp (n + 1) (by omega)⟩
  have _ : ∀ n : ℕ, IsProbabilityMeasure (μs n) := fun n ↦ by dsimp [μs]; infer_instance
  have hind : iIndepFun (fun n (ω : ℕ → Bool) ↦ if ω n then (1 : ℝ) else 0)
      (infiniteBernoulliMeasure p hp) := by
    dsimp [infiniteBernoulliMeasure]
    exact iIndepFun_infinitePi fun _ : ℕ ↦
      measurable_of_finite (fun b : Bool ↦ if b then (1 : ℝ) else 0)
  rw [isBernoulliTrials_iff]
  refine ⟨fun k hk ↦ ?_, fun k hk ω ↦ ?_, ?_, fun k hk ↦ ?_, fun k hk ↦ hp k hk⟩
  · have hfn : geomTrial k = fun ω : ℕ → Bool ↦ if ω (k - 1) then (1 : ℝ) else 0 := by
      ext ω; unfold geomTrial; exact ite_eq_right_iff.mpr (by omega)
    rw [hfn]
    exact (measurable_of_finite (fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
      (measurable_pi_apply (k - 1))
  · unfold geomTrial; rw [ite_eq_right_iff.mpr (by omega)]; cases ω (k - 1) <;> simp
  · convert hind using 2 with n ω; unfold geomTrial; simp
  · have hset : {ω : ℕ → Bool | geomTrial k ω = 1} =
        (Function.eval (k - 1)) ⁻¹' ({true} : Set Bool) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, geomTrial]
      rw [ite_eq_right_iff.mpr (by omega)]
      cases h : ω (k - 1) <;> simp [h]
    rw [hset]
    have hmap : (infiniteBernoulliMeasure p hp).map (Function.eval (k - 1)) = μs (k - 1) :=
      Measure.infinitePi_map_eval (μ := μs) (k - 1)
    have hreal :
        (infiniteBernoulliMeasure p hp).real ((Function.eval (k - 1)) ⁻¹' ({true} : Set Bool)) =
          ((infiniteBernoulliMeasure p hp).map (Function.eval (k - 1))).real
            ({true} : Set Bool) := by
      rw [measureReal_def, measureReal_def,
        Measure.map_apply (measurable_pi_apply (k - 1)) (measurableSet_singleton true)]
    rw [hreal, hmap]
    dsimp [μs]
    rw [bernoulliMeasure_real_apply_of_mem_of_notMem _
      (measurableSet_singleton true) rfl (by decide)]
    change p (k - 1 + 1) = p k
    congr 1; omega

private noncomputable def geomProb (k : ℕ) : ℝ :=
  if k = 0 then 0 else ((1 / 2 : ℝ)) ^ k

private lemma geomProb_pos_lt_one {k : ℕ} (hk : 1 ≤ k) :
    0 < geomProb k ∧ geomProb k < 1 := by
  unfold geomProb
  rw [ite_eq_right_iff.mpr (by omega)]
  exact ⟨pow_pos (by norm_num) k, pow_lt_one₀ (by norm_num) (by norm_num) (by omega)⟩

private lemma summable_geomProb_succ : Summable (fun j : ℕ ↦ geomProb (j + 1)) := by
  have heq : (fun j : ℕ ↦ geomProb (j + 1)) = fun j : ℕ ↦ (1 / 2 : ℝ) * ((1 / 2 : ℝ)) ^ j := by
    ext j; unfold geomProb; rw [ite_eq_right_iff.mpr (by omega), pow_succ']
  rw [heq]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 2 : ℝ)

private lemma infOddsEsymm_geomProb_one_two_le : infOddsEsymm geomProb 1 2 ≤ 5 / 6 := by
  have hp0 : ∀ j ≥ 1, 0 ≤ geomProb j ∧ geomProb j < 1 := fun j hj ↦
    ⟨(geomProb_pos_lt_one hj).1.le, (geomProb_pos_lt_one hj).2⟩
  have hr_le : ∀ j ≥ 1, oddsRatio geomProb j ≤ ((1 / 2 : ℝ)) ^ (j - 1) := by
    intro j hj
    rw [oddsRatio_def]; unfold geomProb; rw [ite_eq_right_iff.mpr (by omega)]
    have hpow : ((1 / 2 : ℝ)) ^ j = ((1 / 2 : ℝ)) ^ (j - 1) * (1 / 2 : ℝ) := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
    have hlt_one : ((1 / 2 : ℝ)) ^ j < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    rw [div_le_iff₀ (sub_pos.mpr hlt_one), hpow]
    have hle_half : ((1 / 2 : ℝ)) ^ j ≤ 1 / 2 :=
      pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (j - 1)]
  refine le_of_tendsto_of_tendsto' (tendsto_finOddsEsymm hp0 summable_geomProb_succ 1 (by omega))
    tendsto_const_nhds fun n ↦ ?_
  rw [finOddsEsymm_def, Finset.powersetCard_one, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Finset.prod_singleton]
  by_cases hn2 : n < 2
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; norm_num
  · by_cases hn3 : n = 2
    · subst hn3; rw [Finset.Icc_self, Finset.sum_singleton, oddsRatio_def]
      unfold geomProb; norm_num
    · have hins : Finset.Icc 2 n = insert 2 (Finset.Icc 3 n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hins, Finset.sum_insert (by simp)]
      have hr2 : oddsRatio geomProb 2 = 1 / 3 := by rw [oddsRatio_def]; unfold geomProb; norm_num
      have himg : Finset.Icc 3 n = (Finset.range (n - 2)).image (fun i ↦ i + 3) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨x - 3, by omega, by omega⟩, fun ⟨i, _, h⟩ ↦ by omega⟩
      rw [hr2, himg, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
      have htail : ∑ i ∈ Finset.range (n - 2), oddsRatio geomProb (i + 3) ≤ 1 / 2 := by
        calc
          ∑ i ∈ Finset.range (n - 2), oddsRatio geomProb (i + 3)
            ≤ ∑ i ∈ Finset.range (n - 2), ((1 / 2 : ℝ)) ^ (i + 2) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              simpa [show i + 3 - 1 = i + 2 by omega] using hr_le (i + 3) (by omega)
          _ = (1 / 4 : ℝ) * ∑ i ∈ Finset.range (n - 2), ((1 / 2 : ℝ)) ^ i := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
          _ ≤ (1 / 4 : ℝ) * 2 := by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              have hgeom := (summable_geometric_of_lt_one (r := (1 / 2 : ℝ))
                (by norm_num) (by norm_num)).sum_le_tsum
                (Finset.range (n - 2)) (fun i _ ↦ pow_nonneg (by norm_num) i)
              rw [tsum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)] at hgeom
              linarith
          _ = 1 / 2 := by norm_num
      linarith

private lemma one_lt_infOddsEsymm_geomProb_one_one : 1 < infOddsEsymm geomProb 1 1 := by
  have hp0 : ∀ j ≥ 1, 0 ≤ geomProb j ∧ geomProb j < 1 := fun j hj ↦
    ⟨(geomProb_pos_lt_one hj).1.le, (geomProb_pos_lt_one hj).2⟩
  have hfin2 : finOddsEsymm geomProb 1 1 2 = 4 / 3 := by
    rw [finOddsEsymm_def, Finset.powersetCard_one, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, Finset.prod_singleton]
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide), oddsRatio_def, oddsRatio_def]
    unfold geomProb; norm_num
  have hle := le_ciSup (tendsto_finOddsEsymm hp0 summable_geomProb_succ 1 le_rfl).bddAbove_range 2
  rw [← infOddsEsymm_def, hfin2] at hle
  linarith

private lemma sInf_geomProb_eq_two :
    sInf {j : ℕ | 1 ≤ j ∧ infOddsEsymm geomProb 1 j ≤ infOddsEsymm geomProb 0 j} = 2 := by
  have he1_le_one : infOddsEsymm geomProb 1 2 ≤ 1 :=
    infOddsEsymm_geomProb_one_two_le.trans (by norm_num)
  apply le_antisymm
  · refine Nat.sInf_le ⟨by omega, ?_⟩
    rw [infOddsEsymm_zero]; exact he1_le_one
  · by_contra! hlt
    have hm := Nat.sInf_mem (⟨2, ⟨by omega, by rw [infOddsEsymm_zero]; exact he1_le_one⟩⟩ :
      {j : ℕ | 1 ≤ j ∧ infOddsEsymm geomProb 1 j ≤ infOddsEsymm geomProb 0 j}.Nonempty)
    have hj1 : sInf {j : ℕ | 1 ≤ j ∧ infOddsEsymm geomProb 1 j ≤ infOddsEsymm geomProb 0 j} = 1 :=
      by have := hm.1; omega
    have h1_le := hm.2
    rw [hj1, infOddsEsymm_zero] at h1_le
    linarith [one_lt_infOddsEsymm_geomProb_one_one]

/-- **Non-vacuous geometric Bernoulli benchmark witness**: on the infinite product Bernoulli
space `Ω := ℕ → Bool` with $p_k = 2^{-k}$ ($k \ge 1$) and target $m = 1$ final success,
$j^* = \min\{j \ge 1 : e_1(j) \le 1\} = 2$, $k^* = \max(1, j^* - 1) = 1$, and the optimal
last-success probability $s_1(1)$ is strictly positive. -/
theorem lastSuccess_witness_geometric :
    ∃ (μ : Measure (ℕ → Bool)) (_ : IsProbabilityMeasure μ)
      (p : ℕ → ℝ) (X : ℕ → (ℕ → Bool) → ℝ),
      IsBernoulliTrials μ p X ∧
      (∀ k ≥ 1, p k = ((1 / 2 : ℝ)) ^ k) ∧
      let jStar := sInf {j : ℕ | 1 ≤ j ∧ infOddsEsymm p 1 j ≤ infOddsEsymm p 0 j}
      let kStar := max 1 (jStar - 1)
      jStar = 2 ∧
        kStar = 1 ∧
        0 < μ.real (lastSuccessRangeEvent X (thresholdRule X kStar) 1 1) := by
  have hp_icc : ∀ k ≥ 1, 0 ≤ geomProb k ∧ geomProb k ≤ 1 := fun k hk ↦
    ⟨(geomProb_pos_lt_one hk).1.le, (geomProb_pos_lt_one hk).2.le⟩
  have hp0 : ∀ j ≥ 1, 0 ≤ geomProb j ∧ geomProb j < 1 := fun j hj ↦
    ⟨(geomProb_pos_lt_one hj).1.le, (geomProb_pos_lt_one hj).2⟩
  let instP : IsProbabilityMeasure (infiniteBernoulliMeasure geomProb hp_icc) := by
    dsimp [infiniteBernoulliMeasure]; infer_instance
  refine ⟨infiniteBernoulliMeasure geomProb hp_icc, instP, geomProb, geomTrial,
    isBernoulliTrials_infinite hp_icc, fun k hk ↦ ?_, ?_⟩
  · unfold geomProb; exact ite_eq_right_iff.mpr (by omega)
  intro jStar kStar
  have hjStar_eq : jStar = 2 := sInf_geomProb_eq_two
  have hkStar_eq : kStar = 1 := by dsimp [kStar]; rw [hjStar_eq]; norm_num
  refine ⟨hjStar_eq, hkStar_eq, ?_⟩
  obtain ⟨_, _, _, hval, _⟩ :=
    thm_unimodality_lastm_infinite (μ := infiniteBernoulliMeasure geomProb hp_icc)
      (isBernoulliTrials_infinite hp_icc) hp0 summable_geomProb_succ le_rfl
  rw [hval]
  change 0 < infSuccessProb geomProb 1 kStar
  rw [hkStar_eq, infSuccessProb_def]
  exact mul_pos (tailZeroProb_pos hp0 summable_geomProb_succ le_rfl)
    (zero_lt_one.trans one_lt_infOddsEsymm_geomProb_one_one)

/-- **Counterexample to the literal printed threshold and value in Theorem 4.3
(`\label{thm:unimodality.lastm.infinite}`, `myopic_20251225.tex:580-586`)**: on the infinite
product Bernoulli model with $p_k = 2^{-k} \in (0, 1)$ ($k \ge 1$), $\sum_{k \ge 1} p_k < \infty$,
and $m = 1$, the printed threshold $k_{\mathrm{lit}}^* := \min \{j \ge 1 : e_1(j) \le e_0(j)\}$
equals $2$, whereas the admissible rule $\tau_1 = \mathtt{thresholdRule}\;X\;1$ strictly beats both
$\mathbb{P}[\sum_{j \ge \tau_{k_{\mathrm{lit}}^*}} X_j = 1]$ and the printed optimal value
$s_1(k_{\mathrm{lit}}^*)$. -/
theorem counterexample_thm_unimodality_lastm_infinite :
    ∃ (μ : Measure (ℕ → Bool)) (_ : IsProbabilityMeasure μ)
      (p : ℕ → ℝ) (X : ℕ → (ℕ → Bool) → ℝ) (hX : IsBernoulliTrials μ p X),
      (∀ j ≥ 1, 0 < p j ∧ p j < 1) ∧
      Summable (fun j : ℕ ↦ p (j + 1)) ∧
      let ℱ := bernoulliFiltration X (fun _ hk ↦ hX.measurable hk)
      let kStar_lit := sInf {j : ℕ | 1 ≤ j ∧ infOddsEsymm p 1 j ≤ infOddsEsymm p 0 j}
      kStar_lit = 2 ∧
        IsInfiniteAdmissibleStoppingTime ℱ (thresholdRule X 1) ∧
        μ.real (lastSuccessRangeEvent X (thresholdRule X kStar_lit) 1 1) =
          infSuccessProb p 1 kStar_lit ∧
        infSuccessProb p 1 kStar_lit <
          μ.real (lastSuccessRangeEvent X (thresholdRule X 1) 1 1) := by
  have hp_icc : ∀ k ≥ 1, 0 ≤ geomProb k ∧ geomProb k ≤ 1 := fun k hk ↦
    ⟨(geomProb_pos_lt_one hk).1.le, (geomProb_pos_lt_one hk).2.le⟩
  have hp0 : ∀ j ≥ 1, 0 ≤ geomProb j ∧ geomProb j < 1 := fun j hj ↦
    ⟨(geomProb_pos_lt_one hj).1.le, (geomProb_pos_lt_one hj).2⟩
  let μ := infiniteBernoulliMeasure geomProb hp_icc
  let instP : IsProbabilityMeasure μ := by dsimp [μ, infiniteBernoulliMeasure]; infer_instance
  have hX : IsBernoulliTrials μ geomProb geomTrial := isBernoulliTrials_infinite hp_icc
  refine ⟨μ, instP, geomProb, geomTrial, hX, fun j hj ↦ geomProb_pos_lt_one hj,
    summable_geomProb_succ, ?_⟩
  intro ℱ kStar_lit
  have hk_eq : kStar_lit = 2 := sInf_geomProb_eq_two
  have hadm1 : IsInfiniteAdmissibleStoppingTime ℱ (thresholdRule geomTrial 1) :=
    isInfiniteAdmissibleStoppingTime_thresholdRule (fun _ hr ↦ hX.measurable hr) 1
  have hprob2 := prob_lastSuccessRangeEvent_thresholdRule hX hp0 summable_geomProb_succ
    le_rfl le_rfl (show 1 ≤ kStar_lit by omega)
  have hprob1 := prob_lastSuccessRangeEvent_thresholdRule hX hp0 summable_geomProb_succ
    le_rfl le_rfl (show 1 ≤ 1 from le_rfl)
  rw [infRangeSuccessProb_def, Finset.Icc_self, Finset.sum_singleton] at hprob2 hprob1
  have hstep := infSuccessProb_step hp0 summable_geomProb_succ le_rfl le_rfl
  have hs0_pos : 0 < tailZeroProb geomProb 2 :=
    tailZeroProb_pos hp0 summable_geomProb_succ (by omega)
  have hp1_val : geomProb 1 = 1 / 2 := by unfold geomProb; norm_num
  have hdiff_neg : infSuccessProb geomProb 1 2 - infSuccessProb geomProb 0 2 < 0 := by
    rw [infSuccessProb_def, infSuccessProb_zero]
    nlinarith [infOddsEsymm_geomProb_one_two_le, hs0_pos]
  have hs2_lt_s1 : infSuccessProb geomProb 1 2 < infSuccessProb geomProb 1 1 := by
    nlinarith [hstep, hp1_val, mul_neg_of_pos_of_neg (by norm_num : (0 : ℝ) < 1 / 2) hdiff_neg]
  refine ⟨hk_eq, hadm1, hprob2, ?_⟩
  rw [hk_eq, hprob1]
  exact hs2_lt_s1

private noncomputable def cex42Prob (k : ℕ) : ℝ :=
  if k = 0 then 0 else if k ≤ 3 then 2 / 3 else ((1 / 2 : ℝ)) ^ k

private lemma cex42Prob_pos_lt_one {k : ℕ} (hk : 1 ≤ k) :
    0 < cex42Prob k ∧ cex42Prob k < 1 := by
  unfold cex42Prob
  rw [ite_eq_right_iff.mpr (by omega)]
  split_ifs with h3
  · norm_num
  · exact ⟨pow_pos (by norm_num) k, pow_lt_one₀ (by norm_num) (by norm_num) (by omega)⟩

private lemma summable_cex42Prob_succ : Summable (fun j : ℕ ↦ cex42Prob (j + 1)) := by
  refine (summable_nat_add_iff 3).mp ?_
  have heq : (fun n : ℕ ↦ cex42Prob (n + 3 + 1)) =
      fun n : ℕ ↦ (1 / 16 : ℝ) * ((1 / 2 : ℝ)) ^ n := by
    ext n; unfold cex42Prob
    rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]; ring
  rw [heq]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 16 : ℝ)

/-- **Counterexample to the literal printed thresholds and value in Theorem 4.4
(`\label{thm:existence.any_l_to_m}`, `myopic_20251225.tex:608-614, 628`)**: for $\ell = 1, m = 2$
and strictly positive infinite-horizon probabilities $p_1 = p_2 = p_3 = 2 / 3$,
$p_k = 2^{-k}$ ($k \ge 4$) satisfying $\sum_{k \ge 1} p_k < \infty$, both the statement's literal
threshold $\ell_{\mathrm{stmt}}^* := \min \{j \ge 1 : e_{m-1}(j) \le e_\ell(j)\}$ (`:611`) and the
proof's flipped threshold $\ell_{\mathrm{prf}}^* := \min \{j \ge 1 : e_\ell(j) \le e_{m-1}(j)\}$
(`:628`) equal $1$, whereas the admissible rule $\tau_2 = \mathtt{thresholdRule}\;X\;2$ strictly
beats $\mathbb{P}[1 \le \sum_{j \ge \tau_1} X_j \le 2] = u_2(1; 1)$. -/
theorem counterexample_thm_existence_any_l_to_m :
    ∃ (μ : Measure (ℕ → Bool)) (_ : IsProbabilityMeasure μ)
      (p : ℕ → ℝ) (X : ℕ → (ℕ → Bool) → ℝ) (hX : IsBernoulliTrials μ p X),
      (∀ j ≥ 1, 0 < p j ∧ p j < 1) ∧
      Summable (fun j : ℕ ↦ p (j + 1)) ∧
      let ℱ := bernoulliFiltration X (fun _ hk ↦ hX.measurable hk)
      let lStar_stmt := sInf {j : ℕ | 1 ≤ j ∧ infOddsEsymm p (2 - 1) j ≤ infOddsEsymm p 1 j}
      let lStar_prf := sInf {j : ℕ | 1 ≤ j ∧ infOddsEsymm p 1 j ≤ infOddsEsymm p (2 - 1) j}
      lStar_stmt = 1 ∧
        lStar_prf = 1 ∧
        IsInfiniteAdmissibleStoppingTime ℱ (thresholdRule X 2) ∧
        μ.real (lastSuccessRangeEvent X (thresholdRule X lStar_stmt) 1 2) =
          infRangeSuccessProb p 2 lStar_stmt 1 ∧
        infRangeSuccessProb p 2 lStar_stmt 1 <
          μ.real (lastSuccessRangeEvent X (thresholdRule X 2) 1 2) := by
  have hp_icc : ∀ k ≥ 1, 0 ≤ cex42Prob k ∧ cex42Prob k ≤ 1 := fun k hk ↦
    ⟨(cex42Prob_pos_lt_one hk).1.le, (cex42Prob_pos_lt_one hk).2.le⟩
  have hp0 : ∀ j ≥ 1, 0 ≤ cex42Prob j ∧ cex42Prob j < 1 := fun j hj ↦
    ⟨(cex42Prob_pos_lt_one hj).1.le, (cex42Prob_pos_lt_one hj).2⟩
  let μ := infiniteBernoulliMeasure cex42Prob hp_icc
  let instP : IsProbabilityMeasure μ := by dsimp [μ, infiniteBernoulliMeasure]; infer_instance
  have hX : IsBernoulliTrials μ cex42Prob geomTrial := isBernoulliTrials_infinite hp_icc
  refine ⟨μ, instP, cex42Prob, geomTrial, hX, fun j hj ↦ cex42Prob_pos_lt_one hj,
    summable_cex42Prob_succ, ?_⟩
  intro ℱ lStar_stmt lStar_prf
  have hl_stmt : lStar_stmt = 1 := by
    dsimp [lStar_stmt]
    exact le_antisymm (Nat.sInf_le ⟨le_rfl, le_rfl⟩)
      (Nat.sInf_mem (⟨1, le_rfl, le_rfl⟩ :
        {j : ℕ | 1 ≤ j ∧ infOddsEsymm cex42Prob (2 - 1) j ≤ infOddsEsymm cex42Prob 1 j}.Nonempty)).1
  have hl_prf : lStar_prf = 1 := by
    dsimp [lStar_prf]
    exact le_antisymm (Nat.sInf_le ⟨le_rfl, le_rfl⟩)
      (Nat.sInf_mem (⟨1, le_rfl, le_rfl⟩ :
        {j : ℕ | 1 ≤ j ∧ infOddsEsymm cex42Prob 1 j ≤ infOddsEsymm cex42Prob (2 - 1) j}.Nonempty)).1
  have hadm2 : IsInfiniteAdmissibleStoppingTime ℱ (thresholdRule geomTrial 2) :=
    isInfiniteAdmissibleStoppingTime_thresholdRule (fun _ hr ↦ hX.measurable hr) 2
  have hprob1 := prob_lastSuccessRangeEvent_thresholdRule hX hp0 summable_cex42Prob_succ
    le_rfl (by omega : 1 ≤ 2) (show 1 ≤ lStar_stmt by omega)
  have hprob2 := prob_lastSuccessRangeEvent_thresholdRule hX hp0 summable_cex42Prob_succ
    le_rfl (by omega : 1 ≤ 2) (by omega : 1 ≤ 2)
  have hfin3 : finOddsEsymm cex42Prob 2 2 3 = 4 := by
    rw [finOddsEsymm_def]
    have hps : (Finset.Icc 2 3).powersetCard 2 = {{2, 3}} := by decide
    rw [hps, Finset.sum_singleton, Finset.prod_pair (by decide), oddsRatio_def, oddsRatio_def]
    unfold cex42Prob; norm_num
  have h4_le : (4 : ℝ) ≤ infOddsEsymm cex42Prob 2 2 := by
    have hle := le_ciSup
      (tendsto_finOddsEsymm hp0 summable_cex42Prob_succ 2 (show 1 ≤ 2 by omega)).bddAbove_range 3
    rwa [← infOddsEsymm_def, hfin3] at hle
  have hstep := infRangeSuccessProb_step hp0 summable_cex42Prob_succ
    le_rfl (by omega : 1 ≤ 2) le_rfl
  have hp1_pos : 0 < cex42Prob 1 := (cex42Prob_pos_lt_one le_rfl).1
  have hs0_pos : 0 < tailZeroProb cex42Prob 2 :=
    tailZeroProb_pos hp0 summable_cex42Prob_succ (by omega)
  have he_diff_pos : 0 < infOddsEsymm cex42Prob 2 2 - infOddsEsymm cex42Prob 0 2 := by
    rw [infOddsEsymm_zero]; linarith
  have hu_lt : infRangeSuccessProb cex42Prob 2 1 1 < infRangeSuccessProb cex42Prob 2 2 1 := by
    linarith [hstep, mul_pos (mul_pos hp1_pos hs0_pos) he_diff_pos]
  refine ⟨hl_stmt, hl_prf, hadm2, hprob1, ?_⟩
  rw [hl_stmt, hprob2]
  exact hu_lt

end GeometricWitness

end

end Papers.arxiv_2411_07103
