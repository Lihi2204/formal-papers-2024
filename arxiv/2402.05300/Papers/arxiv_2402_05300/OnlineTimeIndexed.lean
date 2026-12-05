module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mevan Wijewardena, Michael. J Neely,
   "Multi-Player Resource-Sharing Games with Fair Reward Allocation", arXiv:2402.05300 (v4),
   https://arxiv.org/abs/2402.05300. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05300.OnlineRegret

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Direct Time-Indexed UCB Regret Analysis and Stochastic Witness

Optional-skipping exponential supermartingale concentration and fixed-horizon time-indexed
UCB regret analysis accompanying Section II (`main.tex:145-413`) of Mevan Wijewardena and
Michael J. Neely, *Multi-Player Resource-Sharing Games with Fair Reward Allocation*
(`arXiv:2402.05300v4`), together with a non-constant stochastic reward noise witness ($T = 2$).
See `OnlineAnytime` and `OnlineAnytimeRates` for the anytime Theorem 1(a)–(b) proofs built on
`integral_exp_pull_sub_sq_le_one`.

## Main declarations

- `Papers.arxiv_2402_05300.integral_exp_pull_sub_sq_le_one`: optional-skipping exponential
  supermartingale MGF bound for time-indexed $1$-sub-Gaussian rewards.
- `Papers.arxiv_2402_05300.measureReal_timeSubgaussian_pullAvg_ge_sqrt_le`,
  `Papers.arxiv_2402_05300.measureReal_timeSubgaussian_pullAvg_le_neg_sqrt_le`,
  `Papers.arxiv_2402_05300.measureReal_goodEvent_timeIndexed_compl_le`: time-indexed UCB
  concentration bounds and union bound $P(A^c) \le 2 T n \delta$.
- `Papers.arxiv_2402_05300.worstCaseRegret_le_of_ucbTrajectory_of_timeIndep`,
  `Papers.arxiv_2402_05300.worstCaseRegret_ucb_le_of_timeIndep`,
  `Papers.arxiv_2402_05300.maximinUtility_sub_integral_ergodicAvg_ucb_le_of_timeIndep`:
  fixed-horizon UCB regret and ergodic-average suboptimality bounds on time-indexed rewards.
- `Papers.arxiv_2402_05300.threeResource_twoPlayer_online_ucb_stochastic_witness`:
  concrete $T = 2, n = 3, m = 2, r = 1$ online UCB witness with non-constant Rademacher
  reward noise across time slots and non-trivial UCB strategy updates.

## Source correspondence

- Section II (`main.tex:145-413`): optional-skipping supermartingale foundation
  (`integral_exp_pull_sub_sq_le_one`) and fixed-horizon time-indexed UCB regret analysis;
  full anytime Theorem 1(a)–(b) is proved in `OnlineAnytime` and `OnlineAnytimeRates`.

## Source notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2402_05300

/-! ### Optional-Skipping Supermartingale Concentration for Time-Indexed Rewards -/

/-- Exponential supermartingale process for optional-skipping sub-Gaussian concentration. -/
noncomputable def pullMartingaleExp {Ω : Type*} (α : ℕ → Ω → ℕ) (W : ℕ → Ω → ℝ)
    (E lam : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  Real.exp (lam * (∑ τ ∈ Finset.range t, (α τ ω : ℝ) * (W τ ω - E)) -
    (lam ^ 2 / 2) * (∑ τ ∈ Finset.range t, (α τ ω : ℝ)))

/-- Unfolding equation for `pullMartingaleExp`. -/
theorem pullMartingaleExp_def {Ω : Type*} (α : ℕ → Ω → ℕ) (W : ℕ → Ω → ℝ)
    (E lam : ℝ) (t : ℕ) (ω : Ω) :
    pullMartingaleExp α W E lam t ω =
      Real.exp (lam * (∑ τ ∈ Finset.range t, (α τ ω : ℝ) * (W τ ω - E)) -
        (lam ^ 2 / 2) * (∑ τ ∈ Finset.range t, (α τ ω : ℝ))) := by rfl

private theorem pullMartingaleExp_zero {Ω : Type*} (α : ℕ → Ω → ℕ) (W : ℕ → Ω → ℝ)
    (E lam : ℝ) (ω : Ω) : pullMartingaleExp α W E lam 0 ω = 1 := by
  simp [pullMartingaleExp]

private theorem pullMartingaleExp_succ {Ω : Type*} (α : ℕ → Ω → ℕ) (W : ℕ → Ω → ℝ)
    (E lam : ℝ) (t : ℕ) {ω : Ω} (hα : α t ω ≤ 1) :
    pullMartingaleExp α W E lam (t + 1) ω =
      (1 - (α t ω : ℝ)) * pullMartingaleExp α W E lam t ω +
        ((α t ω : ℝ) * Real.exp (-(lam ^ 2 / 2)) * pullMartingaleExp α W E lam t ω) *
          Real.exp (lam * (W t ω - E)) := by
  have hcases : α t ω = 0 ∨ α t ω = 1 := by omega
  rcases hcases with h0 | h1
  · simp [pullMartingaleExp, Finset.sum_range_succ, h0]
  · simp only [pullMartingaleExp, Finset.sum_range_succ, h1, Nat.cast_one, sub_self, zero_mul,
      zero_add, one_mul]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring

private theorem measurable_pullMartingaleExp {Ω : Type*} [MeasurableSpace Ω]
    {α : ℕ → Ω → ℕ} {W : ℕ → Ω → ℝ} {T : ℕ}
    (hα_meas : ∀ t < T, Measurable (fun ω ↦ α t ω))
    (hW_meas : ∀ t < T, Measurable (fun ω ↦ W t ω))
    (E lam : ℝ) {t : ℕ} (ht : t ≤ T) :
    Measurable (pullMartingaleExp α W E lam t) := by
  unfold pullMartingaleExp
  refine Real.measurable_exp.comp ((measurable_const.mul ?_).sub (measurable_const.mul ?_))
  · refine Finset.measurable_sum (Finset.range t) fun τ hτ ↦ ?_
    have hτT : τ < T := lt_of_lt_of_le (Finset.mem_range.mp hτ) ht
    exact ((measurable_from_nat (f := fun v : ℕ ↦ (v : ℝ))).comp (hα_meas τ hτT)).mul
      ((hW_meas τ hτT).sub_const E)
  · refine Finset.measurable_sum (Finset.range t) fun τ hτ ↦ ?_
    have hτT : τ < T := lt_of_lt_of_le (Finset.mem_range.mp hτ) ht
    exact (measurable_from_nat (f := fun v : ℕ ↦ (v : ℝ))).comp (hα_meas τ hτT)

/-- **Optional-skipping supermartingale MGF bound**: for adapted binary action indicators
$\alpha_t \in \{0, 1\}$ and time-indexed $1$-sub-Gaussian reward noises $W_t - E$ independent of
the past history $(\alpha_0, \dots, \alpha_t, W_0, \dots, W_{t-1})$,
$\mathbb{E}\left[\exp\left(\lambda \sum_{\tau=0}^{t-1} \alpha_\tau (W_\tau - E) -
\frac{\lambda^2}{2} \sum_{\tau=0}^{t-1} \alpha_\tau\right)\right] \le 1$ for all $t \le T$
and $\lambda \in \mathbb{R}$. -/
theorem integral_exp_pull_sub_sq_le_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n T : ℕ} {W : ℕ → Ω → Fin n → ℝ} {α : ℕ → Ω → Fin n → ℕ}
    {E : Fin n → ℝ} (k : Fin n)
    (hα_le : ∀ t < T, ∀ ω, α t ω k ≤ 1)
    (hα_meas : ∀ t < T, ∀ j, Measurable (fun ω ↦ α t ω j))
    (hW_meas : ∀ t < T, ∀ j, Measurable (fun ω ↦ W t ω j))
    (hW_indep : ∀ t < T,
      IndepFun (fun ω ↦ (fun τ : Fin (t + 1) ↦ α τ ω, fun τ : Fin t ↦ W τ ω))
        (fun ω ↦ W t ω) μ)
    (hW_subG : ∀ t < T, HasSubgaussianMGF (fun ω ↦ W t ω k - E k) 1 μ)
    (lam : ℝ) {t : ℕ} (ht : t ≤ T) :
    Integrable (pullMartingaleExp (fun τ ω ↦ α τ ω k) (fun τ ω ↦ W τ ω k) (E k) lam t) μ ∧
    (∫ ω, pullMartingaleExp (fun τ ω ↦ α τ ω k) (fun τ ω ↦ W τ ω k) (E k) lam t ω ∂μ) ≤ 1 := by
  induction t with
  | zero =>
    have h0 : pullMartingaleExp (fun τ ω ↦ α τ ω k) (fun τ ω ↦ W τ ω k) (E k) lam 0 =
        fun _ ↦ (1 : ℝ) := by
      ext ω; exact pullMartingaleExp_zero _ _ _ _ _
    rw [h0]
    exact ⟨integrable_const (1 : ℝ), by simp⟩
  | succ t ih =>
    have htT : t < T := Nat.lt_of_succ_le ht
    obtain ⟨ih_int, ih_le⟩ := ih htT.le
    have hM_meas : Measurable (pullMartingaleExp (fun τ ω ↦ α τ ω k)
        (fun τ ω ↦ W τ ω k) (E k) lam t) :=
      measurable_pullMartingaleExp (fun τ hτ ↦ hα_meas τ hτ k) (fun τ hτ ↦ hW_meas τ hτ k)
        (E k) lam htT.le
    have hM_nn : ∀ ω, 0 ≤ pullMartingaleExp (fun τ ω ↦ α τ ω k)
        (fun τ ω ↦ W τ ω k) (E k) lam t ω := fun ω ↦ Real.exp_pos _ |>.le
    let T₁ : Ω → ℝ := fun ω ↦ (1 - (α t ω k : ℝ)) *
      pullMartingaleExp (fun τ ω ↦ α τ ω k) (fun τ ω ↦ W τ ω k) (E k) lam t ω
    have hT₁_meas : Measurable T₁ :=
      (measurable_const.sub ((measurable_from_nat (f := fun v : ℕ ↦ (v : ℝ))).comp
        (hα_meas t htT k))).mul hM_meas
    have hT₁_int : Integrable T₁ μ := ih_int.mono' hT₁_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        have h0 : (0 : ℝ) ≤ (α t ω k : ℝ) := Nat.cast_nonneg _
        have h1 : (α t ω k : ℝ) ≤ 1 := by exact_mod_cast hα_le t htT ω
        have hnn : 0 ≤ T₁ ω := mul_nonneg (by linarith) (hM_nn ω)
        rw [Real.norm_of_nonneg hnn]
        exact mul_le_of_le_one_left (hM_nn ω) (by linarith))
    let φ : (Fin (t + 1) → Fin n → ℕ) × (Fin t → Fin n → ℝ) → ℝ := fun h ↦
      (h.1 ⟨t, Nat.lt_succ_self t⟩ k : ℝ) * Real.exp (-(lam ^ 2 / 2)) *
        Real.exp (lam * (∑ τ : Fin t, (h.1 ⟨τ.1, Nat.lt_succ_of_lt τ.isLt⟩ k : ℝ) *
          (h.2 τ k - E k)) - (lam ^ 2 / 2) *
          (∑ τ : Fin t, (h.1 ⟨τ.1, Nat.lt_succ_of_lt τ.isLt⟩ k : ℝ)))
    have hφ_meas : Measurable φ := by fun_prop
    let ψ : (Fin n → ℝ) → ℝ := fun w ↦ Real.exp (lam * (w k - E k))
    have hψ_meas : Measurable ψ := by fun_prop
    let A : Ω → ℝ := fun ω ↦ (α t ω k : ℝ) * Real.exp (-(lam ^ 2 / 2)) *
      pullMartingaleExp (fun τ ω ↦ α τ ω k) (fun τ ω ↦ W τ ω k) (E k) lam t ω
    let B : Ω → ℝ := fun ω ↦ Real.exp (lam * (W t ω k - E k))
    have hA_eq : A = fun ω ↦ φ (fun τ ↦ α τ ω, fun τ ↦ W τ ω) := by
      ext ω; dsimp only [A, φ, pullMartingaleExp]
      rw [Fin.sum_univ_eq_sum_range (fun τ ↦ (α τ ω k : ℝ) * (W τ ω k - E k)) t,
        Fin.sum_univ_eq_sum_range (fun τ ↦ (α τ ω k : ℝ)) t]
    have hB_eq : B = fun ω ↦ ψ (W t ω) := rfl
    have hA_meas : Measurable A := by
      rw [hA_eq]
      refine hφ_meas.comp (Measurable.prodMk
        (measurable_pi_iff.mpr fun τ ↦
          measurable_pi_iff.mpr fun j ↦ hα_meas τ.1 (lt_of_lt_of_le τ.isLt ht) j)
        (measurable_pi_iff.mpr fun τ ↦
          measurable_pi_iff.mpr fun j ↦ hW_meas τ.1 (lt_trans τ.isLt htT) j))
    have hA_int : Integrable A μ := (ih_int.const_mul (Real.exp (-(lam ^ 2 / 2)))).mono'
      hA_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
        have h0 : (0 : ℝ) ≤ (α t ω k : ℝ) := Nat.cast_nonneg _
        have h1 : (α t ω k : ℝ) ≤ 1 := by exact_mod_cast hα_le t htT ω
        have hexp : 0 ≤ Real.exp (-(lam ^ 2 / 2)) := (Real.exp_pos _).le
        have hnn : 0 ≤ A ω := mul_nonneg (mul_nonneg h0 hexp) (hM_nn ω)
        rw [Real.norm_of_nonneg hnn]
        dsimp only [A]
        rw [mul_assoc]
        exact mul_le_of_le_one_left (mul_nonneg hexp (hM_nn ω)) h1)
    have hB_int : Integrable B μ := (hW_subG t htT).integrable_exp_mul lam
    have hAB_indep : IndepFun A B μ := by
      rw [hA_eq, hB_eq]; exact ProbabilityTheory.IndepFun.comp (hW_indep t htT) hφ_meas hψ_meas
    have hAB_int : Integrable (fun ω ↦ A ω * B ω) μ :=
      ProbabilityTheory.IndepFun.integrable_mul hAB_indep hA_int hB_int
    have hM_eq : pullMartingaleExp (fun τ ω ↦ α τ ω k) (fun τ ω ↦ W τ ω k) (E k) lam (t + 1) =
        fun ω ↦ T₁ ω + A ω * B ω := by
      ext ω; exact pullMartingaleExp_succ (fun τ ω' ↦ α τ ω' k) (fun τ ω' ↦ W τ ω' k)
        (E k) lam t (hα_le t htT ω)
    refine ⟨hM_eq ▸ hT₁_int.add hAB_int, ?_⟩
    rw [hM_eq, integral_add hT₁_int hAB_int,
      ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hAB_indep
        hA_int.aestronglyMeasurable hB_int.aestronglyMeasurable]
    have hB_mgf : (∫ ω, B ω ∂μ) ≤ Real.exp (lam ^ 2 / 2) := by
      simpa [B, mgf] using (hW_subG t htT).mgf_le lam
    have hA_nn : 0 ≤ ∫ ω, A ω ∂μ := integral_nonneg fun ω ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) (hM_nn ω)
    have hmul_le : (∫ ω, A ω ∂μ) * (∫ ω, B ω ∂μ) ≤
        ∫ ω, (α t ω k : ℝ) *
          pullMartingaleExp (fun τ ω ↦ α τ ω k) (fun τ ω ↦ W τ ω k) (E k) lam t ω ∂μ := by
      have h1 : (∫ ω, A ω ∂μ) * (∫ ω, B ω ∂μ) ≤ (∫ ω, A ω ∂μ) * Real.exp (lam ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hB_mgf hA_nn
      have h2 : (∫ ω, A ω ∂μ) * Real.exp (lam ^ 2 / 2) = ∫ ω, (α t ω k : ℝ) *
          pullMartingaleExp (fun τ ω ↦ α τ ω k) (fun τ ω ↦ W τ ω k) (E k) lam t ω ∂μ := by
        rw [← integral_mul_const]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        dsimp only [A]
        rw [mul_assoc,
          mul_comm (pullMartingaleExp (fun τ ω ↦ α τ ω k) (fun τ ω ↦ W τ ω k) (E k) lam t ω),
          ← mul_assoc, mul_assoc (α t ω k : ℝ),
          ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      exact h1.trans_eq h2
    have hAM_int : Integrable (fun ω ↦ (α t ω k : ℝ) *
        pullMartingaleExp (fun τ ω ↦ α τ ω k) (fun τ ω ↦ W τ ω k) (E k) lam t ω) μ := by
      have heq : (fun ω ↦ (α t ω k : ℝ) *
          pullMartingaleExp (fun τ ω ↦ α τ ω k) (fun τ ω ↦ W τ ω k) (E k) lam t ω) =
          fun ω ↦ Real.exp (lam ^ 2 / 2) * A ω := by
        ext ω; dsimp only [A]
        rw [mul_comm (Real.exp (lam ^ 2 / 2)), mul_assoc (α t ω k : ℝ),
          mul_comm (Real.exp (-(lam ^ 2 / 2))), mul_assoc,
          mul_assoc (pullMartingaleExp (fun τ ω ↦ α τ ω k) (fun τ ω ↦ W τ ω k) (E k) lam t ω),
          ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      rw [heq]; exact hA_int.const_mul (Real.exp (lam ^ 2 / 2))
    have hsum_eq : (∫ ω, T₁ ω ∂μ) + (∫ ω, (α t ω k : ℝ) *
        pullMartingaleExp (fun τ ω ↦ α τ ω k) (fun τ ω ↦ W τ ω k) (E k) lam t ω ∂μ) =
        ∫ ω, pullMartingaleExp (fun τ ω ↦ α τ ω k) (fun τ ω ↦ W τ ω k) (E k) lam t ω ∂μ := by
      rw [← integral_add hT₁_int hAM_int]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only [T₁]; ring
    linarith

private theorem measureReal_timeSubgaussian_pullCount_eq_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n T : ℕ} {W : ℕ → Ω → Fin n → ℝ}
    {α : ℕ → Ω → Fin n → ℕ} {E : Fin n → ℝ} (k : Fin n)
    (hα_le : ∀ t < T, ∀ ω, α t ω k ≤ 1)
    (hα_meas : ∀ t < T, ∀ j, Measurable (fun ω ↦ α t ω j))
    (hW_meas : ∀ t < T, ∀ j, Measurable (fun ω ↦ W t ω j))
    (hW_indep : ∀ t < T,
      IndepFun (fun ω ↦ (fun τ : Fin (t + 1) ↦ α τ ω, fun τ : Fin t ↦ W τ ω))
        (fun ω ↦ W t ω) μ)
    (hW_subG : ∀ t < T, HasSubgaussianMGF (fun ω ↦ W t ω k - E k) 1 μ)
    {t g : ℕ} (ht : t ≤ T) (hg : 0 < g) {δg : ℝ} (hδg : δg ∈ Set.Ioo (0 : ℝ) 1) :
    μ.real {ω | pullCount (fun τ ↦ α τ ω) t k = g ∧
      √(2 * Real.log (1 / δg) / (g : ℝ)) ≤
        (1 / (g : ℝ)) * ∑ τ ∈ Finset.range t, (α τ ω k : ℝ) * (W τ ω k - E k)} ≤ δg := by
  have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg
  let lam : ℝ := √(2 * Real.log (1 / δg) / (g : ℝ))
  have hlam_nn : 0 ≤ lam := Real.sqrt_nonneg _
  have hlog_pos : 0 < Real.log (1 / δg) := Real.log_pos (one_lt_div hδg.1 |>.mpr hδg.2)
  let M := pullMartingaleExp (fun τ ω ↦ α τ ω k) (fun τ ω ↦ W τ ω k) (E k) lam t
  obtain ⟨hM_int, hM_le⟩ :=
    integral_exp_pull_sub_sq_le_one k hα_le hα_meas hW_meas hW_indep hW_subG lam ht
  have hsub : {ω | pullCount (fun τ ↦ α τ ω) t k = g ∧
      lam ≤ (1 / (g : ℝ)) * ∑ τ ∈ Finset.range t, (α τ ω k : ℝ) * (W τ ω k - E k)} ⊆
      {ω | 1 / δg ≤ M ω} := by
    intro ω ⟨hg_eq, havg⟩
    simp only [Set.mem_ofPred_eq, M, pullMartingaleExp]
    have hsum_α : (∑ τ ∈ Finset.range t, (α τ ω k : ℝ)) = (g : ℝ) := by
      have hpc : pullCount (fun τ ↦ α τ ω) t k = g := hg_eq
      rw [pullCount_def] at hpc
      exact_mod_cast hpc
    have hsum_w : (g : ℝ) * lam ≤ ∑ τ ∈ Finset.range t, (α τ ω k : ℝ) * (W τ ω k - E k) := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hg_pos, mul_comm] at havg
      exact havg
    have hexp_ge : Real.log (1 / δg) ≤
        lam * (∑ τ ∈ Finset.range t, (α τ ω k : ℝ) * (W τ ω k - E k)) -
          (lam ^ 2 / 2) * (∑ τ ∈ Finset.range t, (α τ ω k : ℝ)) := by
      rw [hsum_α]
      have h1 : (g : ℝ) * lam ^ 2 ≤
          lam * (∑ τ ∈ Finset.range t, (α τ ω k : ℝ) * (W τ ω k - E k)) := by
        nlinarith [mul_le_mul_of_nonneg_left hsum_w hlam_nn]
      have hsq : lam ^ 2 = 2 * Real.log (1 / δg) / (g : ℝ) :=
        Real.sq_sqrt (by positivity)
      have h2 : (g : ℝ) * lam ^ 2 - (lam ^ 2 / 2) * (g : ℝ) = Real.log (1 / δg) := by
        rw [hsq]; have := hg_pos.ne'; field_simp; ring
      linarith
    rw [← Real.exp_log (one_div_pos.mpr hδg.1)]
    exact Real.exp_le_exp.mpr hexp_ge
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω ↦ (Real.exp_pos _).le) hM_int (1 / δg)
  have h1 : (1 / δg) * μ.real {ω | 1 / δg ≤ M ω} ≤ 1 := hmarkov.trans hM_le
  have h2 : μ.real {ω | 1 / δg ≤ M ω} ≤ δg := by
    calc μ.real {ω | 1 / δg ≤ M ω}
        = δg * ((1 / δg) * μ.real {ω | 1 / δg ≤ M ω}) := by
          have := hδg.1.ne'; field_simp
      _ ≤ δg * 1 := mul_le_mul_of_nonneg_left h1 hδg.1.le
      _ = δg := mul_one δg
  exact (measureReal_mono hsub (measure_ne_top μ _)).trans h2

/-- **Time-indexed upper tail concentration bound**: for adapted binary actions
$\alpha_\tau(\omega, k) \in \{0, 1\}$ and time-indexed $1$-sub-Gaussian rewards $W_\tau(\omega, k)$
with mean $E_k$, on the event $\{0 < n_k[t]\}$ the empirical mean $\bar{E}_k[t]$ exceeds
$E_k + \sqrt{\frac{2 \log(T(T+1)/\delta)}{\max(1, n_k[t])}}$ with probability at most $\delta$. -/
theorem measureReal_timeSubgaussian_pullAvg_ge_sqrt_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n T : ℕ} {W : ℕ → Ω → Fin n → ℝ}
    {α : ℕ → Ω → Fin n → ℕ} {E : Fin n → ℝ} (k : Fin n)
    (hα_le : ∀ t < T, ∀ ω, α t ω k ≤ 1)
    (hα_meas : ∀ t < T, ∀ j, Measurable (fun ω ↦ α t ω j))
    (hW_meas : ∀ t < T, ∀ j, Measurable (fun ω ↦ W t ω j))
    (hW_indep : ∀ t < T,
      IndepFun (fun ω ↦ (fun τ : Fin (t + 1) ↦ α τ ω, fun τ : Fin t ↦ W τ ω))
        (fun ω ↦ W t ω) μ)
    (hW_subG : ∀ t < T, HasSubgaussianMGF (fun ω ↦ W t ω k - E k) 1 μ)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {t : ℕ} (ht : t ≤ T) :
    μ.real {ω | 0 < pullCount (fun τ ↦ α τ ω) t k ∧
      ucbBonus T δ (pullCount (fun τ ↦ α τ ω) t k) ≤
        empiricalMean (fun τ ↦ α τ ω) (fun τ ↦ W τ ω) t k - E k} ≤ δ := by
  let δg : ℕ → ℝ := fun g ↦ δ / ((g : ℝ) * ((g : ℝ) + 1))
  let Eset : ℕ → Set Ω := fun g ↦ {ω | pullCount (fun τ ↦ α τ ω) t k = g ∧
    √(2 * Real.log (1 / δg g) / (g : ℝ)) ≤
      (1 / (g : ℝ)) * ∑ τ ∈ Finset.range t, (α τ ω k : ℝ) * (W τ ω k - E k)}
  have hsub : {ω | 0 < pullCount (fun τ ↦ α τ ω) t k ∧
      ucbBonus T δ (pullCount (fun τ ↦ α τ ω) t k) ≤
        empiricalMean (fun τ ↦ α τ ω) (fun τ ↦ W τ ω) t k - E k} ⊆
      ⋃ g ∈ Finset.Icc 1 T, Eset g := by
    intro ω ⟨hpos, hbon⟩
    simp only [Set.mem_iUnion, Finset.mem_Icc, Set.mem_ofPred_eq, Eset]
    let g := pullCount (fun τ ↦ α τ ω) t k
    have hg_le : g ≤ T := calc
      g = ∑ τ ∈ Finset.range t, α τ ω k := rfl
      _ ≤ ∑ _τ ∈ Finset.range t, 1 :=
          Finset.sum_le_sum fun τ hτ ↦ hα_le τ (lt_of_lt_of_le (Finset.mem_range.mp hτ) ht) ω
      _ = t := by simp
      _ ≤ T := ht
    refine ⟨g, ⟨hpos, hg_le⟩, rfl, ?_⟩
    have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hpos
    have hmax_eq : max 1 g = g := Nat.max_eq_right hpos
    have hmean_eq : empiricalMean (fun τ ↦ α τ ω) (fun τ ↦ W τ ω) t k - E k =
        (1 / (g : ℝ)) * ∑ τ ∈ Finset.range t, (α τ ω k : ℝ) * (W τ ω k - E k) := by
      rw [empiricalMean_def, hmax_eq]
      have hsum_α : ∑ τ ∈ Finset.range t, (α τ ω k : ℝ) * E k = (g : ℝ) * E k := by
        rw [← Finset.sum_mul]
        have hpc : pullCount (fun τ ↦ α τ ω) t k = g := rfl
        rw [pullCount_def] at hpc
        have hcast : (∑ τ ∈ Finset.range t, (α τ ω k : ℝ)) = (g : ℝ) := by exact_mod_cast hpc
        rw [hcast]
      have hsub_sum : ∑ τ ∈ Finset.range t, (α τ ω k : ℝ) * (W τ ω k - E k) =
          (∑ τ ∈ Finset.range t, (α τ ω k : ℝ) * W τ ω k) - (g : ℝ) * E k := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, hsum_α]
      rw [hsub_sum, mul_sub, one_div, inv_mul_cancel_left₀ hg_pos.ne']
    have hδg_pos : 0 < δg g := div_pos hδ.1 (by positivity)
    have hbon_le : √(2 * Real.log (1 / δg g) / (g : ℝ)) ≤ ucbBonus T δ g := by
      rw [ucbBonus_def, hmax_eq]
      refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.log_le_log ?_ ?_) zero_le_two) hg_pos.le)
      · exact one_div_pos.mpr hδg_pos
      · dsimp only [δg]; rw [one_div_div]
        have hgT : (g : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr hg_le
        exact div_le_div_of_nonneg_right (by nlinarith) hδ.1.le
    linarith
  have hδg_mem : ∀ g ∈ Finset.Icc 1 T, δg g ∈ Set.Ioo (0 : ℝ) 1 := fun g hg ↦ by
    obtain ⟨hg1, _⟩ := Finset.mem_Icc.mp hg
    have hg_real : (1 : ℝ) ≤ (g : ℝ) := Nat.one_le_cast.mpr hg1
    have hden_gt : (1 : ℝ) < (g : ℝ) * ((g : ℝ) + 1) := by nlinarith
    refine ⟨div_pos hδ.1 (by positivity), ?_⟩
    dsimp only [δg]; rw [div_lt_one (by linarith)]; exact hδ.2.trans hden_gt
  have hsum_δg : ∑ g ∈ Finset.Icc 1 T, δg g ≤ δ := by
    have hbij : ∑ g ∈ Finset.Icc 1 T, δg g =
        δ * ∑ m ∈ Finset.range T, (1 / (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun g _ ↦ g - 1) ?_ ?_ ?_ ?_
      · intro g hg; rw [Finset.mem_Icc] at hg; rw [Finset.mem_range]; omega
      · intro g₁ hg₁ g₂ hg₂ h; rw [Finset.mem_Icc] at hg₁ hg₂; omega
      · intro m hm; rw [Finset.mem_range] at hm
        exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
      · intro g hg; rw [Finset.mem_Icc] at hg
        have h2 : (g - 1 + 1 : ℕ) = g := Nat.sub_add_cancel hg.1
        dsimp only [δg]; rw [h2]; ring
    have htel : ∑ m ∈ Finset.range T,
        (1 / (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1))) = 1 - 1 / ((T : ℝ) + 1) := by
      clear hsub hδg_mem hbij hα_le hα_meas hW_meas hW_indep hW_subG ht
      induction T with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        have h1 : ((N : ℝ) + 1) ≠ 0 := by positivity
        have h2 : (((N + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
        push_cast; field_simp; ring
    rw [hbij, htel]
    have hinv_nn : 0 ≤ 1 / ((T : ℝ) + 1) := by positivity
    nlinarith [hδ.1]
  calc μ.real {ω | 0 < pullCount (fun τ ↦ α τ ω) t k ∧
        ucbBonus T δ (pullCount (fun τ ↦ α τ ω) t k) ≤
          empiricalMean (fun τ ↦ α τ ω) (fun τ ↦ W τ ω) t k - E k}
      ≤ μ.real (⋃ g ∈ Finset.Icc 1 T, Eset g) :=
        measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ g ∈ Finset.Icc 1 T, μ.real (Eset g) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ g ∈ Finset.Icc 1 T, δg g := Finset.sum_le_sum fun g hg ↦
        measureReal_timeSubgaussian_pullCount_eq_ge_le k hα_le hα_meas hW_meas hW_indep hW_subG
          ht (Finset.mem_Icc.mp hg).1 (hδg_mem g hg)
    _ ≤ δ := hsum_δg

/-- **Time-indexed lower tail concentration bound**: under the hypotheses of
`measureReal_timeSubgaussian_pullAvg_ge_sqrt_le`, on $\{0 < n_k[t]\}$ we have
$P\left(0 < n_k[t] \wedge \bar{E}_k[t] - E_k \le
-\sqrt{\frac{2 \log(T(T+1)/\delta)}{\max(1, n_k[t])}}\right) \le \delta$. -/
theorem measureReal_timeSubgaussian_pullAvg_le_neg_sqrt_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n T : ℕ} {W : ℕ → Ω → Fin n → ℝ}
    {α : ℕ → Ω → Fin n → ℕ} {E : Fin n → ℝ} (k : Fin n)
    (hα_le : ∀ t < T, ∀ ω, α t ω k ≤ 1)
    (hα_meas : ∀ t < T, ∀ j, Measurable (fun ω ↦ α t ω j))
    (hW_meas : ∀ t < T, ∀ j, Measurable (fun ω ↦ W t ω j))
    (hW_indep : ∀ t < T,
      IndepFun (fun ω ↦ (fun τ : Fin (t + 1) ↦ α τ ω, fun τ : Fin t ↦ W τ ω))
        (fun ω ↦ W t ω) μ)
    (hW_subG : ∀ t < T, HasSubgaussianMGF (fun ω ↦ W t ω k - E k) 1 μ)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {t : ℕ} (ht : t ≤ T) :
    μ.real {ω | 0 < pullCount (fun τ ↦ α τ ω) t k ∧
      empiricalMean (fun τ ↦ α τ ω) (fun τ ↦ W τ ω) t k - E k ≤
        -ucbBonus T δ (pullCount (fun τ ↦ α τ ω) t k)} ≤ δ := by
  let W' : ℕ → Ω → Fin n → ℝ := fun τ ω j ↦ -W τ ω j
  let E' : Fin n → ℝ := fun j ↦ -E j
  have hW'_meas : ∀ t < T, ∀ j, Measurable (fun ω ↦ W' t ω j) :=
    fun t ht' j ↦ (hW_meas t ht' j).neg
  have hW'_indep : ∀ t < T,
      IndepFun (fun ω ↦ (fun τ : Fin (t + 1) ↦ α τ ω, fun τ : Fin t ↦ W' τ ω))
        (fun ω ↦ W' t ω) μ := fun t ht' ↦ by
    have hm1 : Measurable (fun h : (Fin (t + 1) → Fin n → ℕ) × (Fin t → Fin n → ℝ) ↦
        (h.1, fun τ j ↦ -h.2 τ j)) := by fun_prop
    have hm2 : Measurable (fun w : Fin n → ℝ ↦ fun j ↦ -w j) := by fun_prop
    exact (hW_indep t ht').comp hm1 hm2
  have hW'_subG : ∀ t < T, HasSubgaussianMGF (fun ω ↦ W' t ω k - E' k) 1 μ := fun t ht' ↦ by
    have heq : (fun ω ↦ W' t ω k - E' k) = fun ω ↦ -(W t ω k - E k) := by
      ext ω; simp only [W', E']; ring
    rw [heq]; exact (hW_subG t ht').neg
  have hset : {ω | 0 < pullCount (fun τ ↦ α τ ω) t k ∧
      empiricalMean (fun τ ↦ α τ ω) (fun τ ↦ W τ ω) t k - E k ≤
        -ucbBonus T δ (pullCount (fun τ ↦ α τ ω) t k)} =
      {ω | 0 < pullCount (fun τ ↦ α τ ω) t k ∧
        ucbBonus T δ (pullCount (fun τ ↦ α τ ω) t k) ≤
          empiricalMean (fun τ ↦ α τ ω) (fun τ ↦ W' τ ω) t k - E' k} := by
    ext ω; simp only [Set.mem_ofPred_eq, empiricalMean_def, W', E', mul_neg, Finset.sum_neg_distrib]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  rw [hset]
  exact measureReal_timeSubgaussian_pullAvg_ge_sqrt_le k hα_le hα_meas hW'_meas hW'_indep hW'_subG
    hδ ht

/-- **Time-indexed good-event union bound**: for adapted binary
actions $\alpha_t \in \mathcal{J}_1$ and time-indexed $1$-sub-Gaussian rewards $W_t$, the
complement of the good event $A$ has probability at most $2 T n \delta$. -/
theorem measureReal_goodEvent_timeIndexed_compl_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n r T : ℕ} (hT : 0 < T)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {E : Fin n → ℝ}
    (hE_nonneg : ∀ k, 0 ≤ E k)
    (hE_le : ∀ k, E k ≤ √(2 * Real.log ((T : ℝ) * ((T : ℝ) + 1) / δ)))
    {W : ℕ → Ω → Fin n → ℝ} {α : ℕ → Ω → Fin n → ℕ}
    (hα_mem : ∀ t < T, ∀ ω, α t ω ∈ actionSet n 1 r)
    (hα_meas : ∀ t < T, ∀ j, Measurable (fun ω ↦ α t ω j))
    (hW_meas : ∀ t < T, ∀ j, Measurable (fun ω ↦ W t ω j))
    (hW_indep : ∀ t < T,
      IndepFun (fun ω ↦ (fun τ : Fin (t + 1) ↦ α τ ω, fun τ : Fin t ↦ W τ ω))
        (fun ω ↦ W t ω) μ)
    (hW_subG : ∀ t < T, ∀ k, HasSubgaussianMGF (fun ω ↦ W t ω k - E k) 1 μ) :
    let Etilde : ℕ → Fin n → Ω → ℝ := fun t k ω ↦
      ucbEstimateVec (fun τ ↦ α τ ω) (fun τ ↦ W τ ω) T δ t k
    let N : ℕ → Fin n → Ω → ℕ := fun t k ω ↦ pullCount (fun τ ↦ α τ ω) t k
    μ.real (goodEvent T δ E Etilde N)ᶜ ≤ 2 * (T : ℝ) * (n : ℝ) * δ := by
  intro Etilde N
  have hlow : ∀ t < T, ∀ k : Fin n, μ.real {ω | Etilde t k ω < E k} ≤ δ := fun t ht k ↦ by
    have hsub : {ω | Etilde t k ω < E k} ⊆
        {ω | 0 < N t k ω ∧
          empiricalMean (fun τ ↦ α τ ω) (fun τ ↦ W τ ω) t k - E k ≤
            -ucbBonus T δ (N t k ω)} := by
      intro ω hω; simp only [Set.mem_ofPred_eq, Etilde, ucbEstimateVec_apply, ucbEstimate_def,
        N] at hω ⊢
      rcases Nat.eq_zero_or_pos (pullCount (fun τ ↦ α τ ω) t k) with h0 | hpos
      · rw [h0, empiricalMean_def, pullCount_def] at hω
        have hz : ∑ τ ∈ Finset.range t, (α τ ω k : ℝ) * W τ ω k = 0 := by
          have hpull : (∑ τ ∈ Finset.range t, (α τ ω k : ℝ)) = 0 := by exact_mod_cast h0
          have hnn : ∀ τ ∈ Finset.range t, (0 : ℝ) ≤ (α τ ω k : ℝ) := fun _ _ ↦ Nat.cast_nonneg _
          have hall : ∀ τ ∈ Finset.range t, (α τ ω k : ℝ) = 0 := fun τ hτ ↦
            (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hpull τ hτ
          exact Finset.sum_eq_zero fun τ hτ ↦ by rw [hall τ hτ, zero_mul]
        rw [hz, mul_zero, zero_add] at hω
        have hB0 : ucbBonus T δ 0 = √(2 * Real.log ((T : ℝ) * ((T : ℝ) + 1) / δ)) :=
          ucbBonus_zero T δ
        linarith [hE_le k]
      · exact ⟨hpos, by linarith⟩
    exact (measureReal_mono hsub (measure_ne_top μ _)).trans
      (measureReal_timeSubgaussian_pullAvg_le_neg_sqrt_le k
        (fun τ hτ ω ↦ (hα_mem τ hτ ω).1 k) hα_meas hW_meas hW_indep (fun τ hτ ↦ hW_subG τ hτ k)
        hδ ht.le)
  have hupp : ∀ t < T, ∀ k : Fin n,
      μ.real {ω | E k < Etilde t k ω - 2 * ucbBonus T δ (N t k ω)} ≤ δ := fun t ht k ↦ by
    have hsub : {ω | E k < Etilde t k ω - 2 * ucbBonus T δ (N t k ω)} ⊆
        {ω | 0 < N t k ω ∧
          ucbBonus T δ (N t k ω) ≤
            empiricalMean (fun τ ↦ α τ ω) (fun τ ↦ W τ ω) t k - E k} := by
      intro ω hω; simp only [Set.mem_ofPred_eq, Etilde, ucbEstimateVec_apply, ucbEstimate_def,
        N] at hω ⊢
      rcases Nat.eq_zero_or_pos (pullCount (fun τ ↦ α τ ω) t k) with h0 | hpos
      · rw [h0, empiricalMean_def, pullCount_def] at hω
        have hz : ∑ τ ∈ Finset.range t, (α τ ω k : ℝ) * W τ ω k = 0 := by
          have hpull : (∑ τ ∈ Finset.range t, (α τ ω k : ℝ)) = 0 := by exact_mod_cast h0
          have hnn : ∀ τ ∈ Finset.range t, (0 : ℝ) ≤ (α τ ω k : ℝ) := fun _ _ ↦ Nat.cast_nonneg _
          have hall : ∀ τ ∈ Finset.range t, (α τ ω k : ℝ) = 0 := fun τ hτ ↦
            (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hpull τ hτ
          exact Finset.sum_eq_zero fun τ hτ ↦ by rw [hall τ hτ, zero_mul]
        rw [hz, mul_zero, zero_add] at hω
        linarith [hE_nonneg k, ucbBonus_pos hT hδ 0]
      · exact ⟨hpos, by linarith⟩
    exact (measureReal_mono hsub (measure_ne_top μ _)).trans
      (measureReal_timeSubgaussian_pullAvg_ge_sqrt_le k
        (fun τ hτ ω ↦ (hα_mem τ hτ ω).1 k) hα_meas hW_meas hW_indep (fun τ hτ ↦ hW_subG τ hτ k)
        hδ ht.le)
  have hsub : (goodEvent T δ E Etilde N)ᶜ ⊆
      ⋃ t ∈ Finset.range T, ⋃ k : Fin n,
        ({ω | Etilde t k ω < E k} ∪ {ω | E k < Etilde t k ω - 2 * ucbBonus T δ (N t k ω)}) := by
    intro ω hω
    simp only [Set.mem_compl_iff, mem_goodEvent_iff, not_forall, not_and_or, not_le] at hω
    rcases hω with ⟨t, ht, k, htk⟩
    simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_union, Set.mem_ofPred_eq]
    exact ⟨t, ht, k, htk⟩
  calc μ.real (goodEvent T δ E Etilde N)ᶜ
      ≤ μ.real (⋃ t ∈ Finset.range T, ⋃ k : Fin n,
          ({ω | Etilde t k ω < E k} ∪
            {ω | E k < Etilde t k ω - 2 * ucbBonus T δ (N t k ω)})) :=
        measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ t ∈ Finset.range T, μ.real (⋃ k : Fin n,
          ({ω | Etilde t k ω < E k} ∪
            {ω | E k < Etilde t k ω - 2 * ucbBonus T δ (N t k ω)})) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ t ∈ Finset.range T, ∑ k : Fin n,
          (μ.real {ω | Etilde t k ω < E k} +
            μ.real {ω | E k < Etilde t k ω - 2 * ucbBonus T δ (N t k ω)}) := by
        refine Finset.sum_le_sum fun t _ ↦ (measureReal_iUnion_fintype_le _).trans ?_
        exact Finset.sum_le_sum fun k _ ↦ measureReal_union_le _ _
    _ ≤ ∑ _t ∈ Finset.range T, ∑ _k : Fin n, (δ + δ) := by
        refine Finset.sum_le_sum fun t ht ↦ Finset.sum_le_sum fun k _ ↦ ?_
        have ht_lt := Finset.mem_range.mp ht
        exact add_le_add (hlow t ht_lt k) (hupp t ht_lt k)
    _ = 2 * (T : ℝ) * (n : ℝ) * δ := by
        simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring

/-! ### Direct Time-Indexed Fixed-Horizon UCB Regret and Ergodic-Average Corollary -/

private theorem int_nn_le_time {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) (B : ℝ)
    (hnn : ∀ ω, 0 ≤ f ω) (hle : ∀ ω, f ω ≤ B) : Integrable f μ :=
  Integrable.of_bound hf B <| Filter.Eventually.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn ω)]; exact hle ω

private theorem int_worstCase_time {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m r : ℕ} (E : Fin n → ℝ) {p : Ω → EuclideanSpace ℝ (Fin n)}
    (hp : ∀ k, AEStronglyMeasurable (fun ω ↦ p ω k) μ) (hmem : ∀ ω, p ω ∈ hypersimplex n (r : ℝ)) :
    Integrable (fun ω ↦ worstCaseUtility m r E (p ω)) μ := by
  have hp_ae : AEStronglyMeasurable p μ := by
    rw [show p = fun ω ↦ ∑ k : Fin n, p ω k • EuclideanSpace.single k (1 : ℝ) by
      ext ω k; simp [WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply]]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦ (hp k).smul_const _
  obtain ⟨B, hB⟩ := (isCompact_hypersimplex n (r : ℝ)).exists_bound_of_continuousOn
    (continuous_worstCaseUtility n m r E).continuousOn
  exact Integrable.of_bound ((continuous_worstCaseUtility n m r E).comp_aestronglyMeasurable
    hp_ae) B (Filter.Eventually.of_forall fun ω ↦ hB _ (hmem ω))

/-- **Direct Time-Indexed General-$(\beta, \delta)$ Worst-Case Regret Bound**: proves the regret
fixed-horizon UCB regret bound directly on the time-indexed reward process $W[t]$ and action
$\alpha[t]$ without assuming any pull-indexed reward table coupling. -/
theorem worstCaseRegret_le_of_ucbTrajectory_of_timeIndep {n m r T : ℕ} {Ω : Type*}
    [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {mH : ℕ → MeasurableSpace Ω} (hm : 2 ≤ m) (hr_pos : 0 < r) (hr_le : r ≤ n) (hT : 0 < T)
    (hmH : ∀ t < T, mH t ≤ m0) {β δ C : ℝ} (hβ : 0 < β) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {E : Fin n → ℝ} (hE : ∀ k, E k ∈ Set.Icc 0 C)
    (hC_log : C ≤ √(2 * Real.log ((T : ℝ) * ((T : ℝ) + 1) / δ)))
    {W : ℕ → Ω → Fin n → ℝ} {p : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {x α : ℕ → Ω → Fin n → ℕ}
    (hα_meas : ∀ t < T, ∀ k, Measurable (fun ω ↦ α t ω k))
    (hα_hist : ∀ t < T, ∀ τ < t, ∀ k, Measurable[mH t] (fun ω ↦ α τ ω k))
    (hW_meas : ∀ t < T, ∀ k, Measurable (fun ω ↦ W t ω k))
    (hW_indep : ∀ t < T,
      IndepFun (fun ω ↦ (fun τ : Fin (t + 1) ↦ α τ ω, fun τ : Fin t ↦ W τ ω))
        (fun ω ↦ W t ω) μ)
    (hW_subG : ∀ t < T, ∀ k, HasSubgaussianMGF (fun ω ↦ W t ω k - E k) 1 μ)
    (hp_cond : ∀ t < T, ∀ k, μ[fun ω ↦ (α t ω k : ℝ) | mH t] =ᵐ[μ] fun ω ↦ p t ω k)
    (hTraj : IsUCBTrajectory m r T β
      (fun t ω ↦ ucbEstimateVec (fun τ ↦ α τ ω) (fun τ ↦ W τ ω) T δ t) p x α) :
    let D : ℝ := C + 2 * √(2 * Real.log ((T : ℝ) * ((T : ℝ) + 1) / δ))
    worstCaseRegret μ m r T E p ≤
      (n : ℝ) / (2 * β) + ((n : ℝ) * β / 2) * (T : ℝ) * D ^ 2 +
        4 * (n : ℝ) * √(2 * (r : ℝ) * (T : ℝ) * Real.log ((T : ℝ) * ((T : ℝ) + 1) / δ)) +
        2 * (r : ℝ) * (n : ℝ) * δ * C * (T : ℝ) ^ 2 := by
  intro D; have hn := lt_of_lt_of_le hr_pos hr_le
  let N : ℕ → Fin n → Ω → ℕ := fun t k ω ↦ pullCount (fun τ ↦ α τ ω) t k
  let Etilde : ℕ → Fin n → Ω → ℝ := fun t k ω ↦
    ucbEstimateVec (fun τ ↦ α τ ω) (fun τ ↦ W τ ω) T δ t k
  let A : Set Ω := goodEvent T δ E Etilde N
  let G : Ω → ℝ := fun ω ↦ 2 * β * ∑ t ∈ Finset.range T,
    (maximinUtility m r E - worstCaseUtility m r E (p t ω))
  have hN_meas : ∀ t < T, ∀ k, Measurable (N t k) := fun t ht k ↦ Finset.measurable_sum
    (Finset.range t) fun τ hτ ↦ hα_meas τ (lt_of_lt_of_le (Finset.mem_range.mp hτ) ht.le) k
  have hp_ae : ∀ t < T, ∀ k, AEStronglyMeasurable (fun ω ↦ p t ω k) μ := fun t ht k ↦
    ((stronglyMeasurable_condExp (m := mH t) (μ := μ)).mono (hmH t ht)).aestronglyMeasurable.congr
      (hp_cond t ht k)
  have hw_int : ∀ t < T, Integrable (fun ω ↦ worstCaseUtility m r E (p t ω)) μ := fun t ht ↦
    int_worstCase_time E (hp_ae t ht) (hTraj.mem_hypersimplex hn hr_le ht.le)
  have hG_int : Integrable G μ := (integrable_finsetSum (Finset.range T) fun t ht ↦
    (integrable_const _).sub (hw_int t (Finset.mem_range.mp ht))).const_mul (2 * β)
  have hpB_int : ∀ t < T, ∀ k, Integrable (fun ω ↦ p t ω k * ucbBonus T δ (N t k ω)) μ :=
    fun t ht k ↦ int_nn_le_time ((hp_ae t ht k).mul ((measurable_from_nat
        (f := ucbBonus T δ)).comp (hN_meas t ht k)).aestronglyMeasurable) (ucbBonus T δ 0)
      (fun ω ↦ mul_nonneg ((hTraj.mem_hypersimplex hn hr_le ht.le ω).1 k).1
        (ucbBonus_nonneg T δ _)) fun ω ↦ by
      have hp_b := (hTraj.mem_hypersimplex hn hr_le ht.le ω).1 k
      nlinarith [ucbBonus_nonneg T δ (N t k ω), ucbBonus_le_ucbBonus_zero T δ (N t k ω),
        hp_b.1, hp_b.2]
  have hsum_int : Integrable (fun ω ↦ ∑ t ∈ Finset.range T,
      ∑ k : Fin n, p t ω k * ucbBonus T δ (N t k ω)) μ := integrable_finsetSum (Finset.range T)
    fun t ht ↦ integrable_finsetSum Finset.univ fun k _ ↦ hpB_int t (Finset.mem_range.mp ht) k
  have hA_null : NullMeasurableSet A μ := by
    have hEtilde_meas : ∀ t < T, ∀ k, Measurable (Etilde t k) := fun t ht k ↦ by
      simp only [Etilde, ucbEstimateVec_apply, ucbEstimate_def, empiricalMean_def]
      have h1 : Measurable (fun ω ↦ (1 / ((max 1 (pullCount (fun τ ↦ α τ ω) t k) : ℕ) : ℝ)) *
          ∑ τ ∈ Finset.range t, (α τ ω k : ℝ) * W τ ω k) :=
        ((measurable_const.div ((measurable_from_nat (f := fun v : ℕ ↦ (v : ℝ))).comp
          ((measurable_from_nat (f := fun v : ℕ ↦ max 1 v)).comp (hN_meas t ht k)))).mul
          (Finset.measurable_sum (Finset.range t) fun τ hτ ↦
            have hτT := lt_of_lt_of_le (Finset.mem_range.mp hτ) ht.le
            ((measurable_from_nat (f := fun v : ℕ ↦ (v : ℝ))).comp (hα_meas τ hτT k)).mul
              (hW_meas τ hτT k)))
      exact h1.add ((measurable_from_nat (f := ucbBonus T δ)).comp (hN_meas t ht k))
    rw [show A = ⋂ t : ℕ, ⋂ k : Fin n, if t < T then ({ω | E k ≤ Etilde t k ω} ∩
        {ω | Etilde t k ω - 2 * ucbBonus T δ (N t k ω) ≤ E k}) else Set.univ by
      ext ω; simp only [A, mem_goodEvent_iff, Set.mem_iInter]
      exact ⟨fun h t k ↦ by split_ifs with ht; exacts [h t ht k, trivial],
        fun h t ht k ↦ by simpa [ht] using h t k⟩]
    refine NullMeasurableSet.iInter fun t ↦ NullMeasurableSet.iInter fun k ↦ ?_
    split_ifs with ht
    · exact ((hEtilde_meas t ht k measurableSet_Ici).nullMeasurableSet).inter
        (((hEtilde_meas t ht k).sub ((measurable_from_nat
          (f := fun m₀ ↦ 2 * ucbBonus T δ m₀)).comp (hN_meas t ht k))
          measurableSet_Iic).nullMeasurableSet)
    · exact nullMeasurableSet_univ
  have hint_ab : ∀ t < T, ∀ k : Fin n,
      Integrable (fun ω ↦ (α t ω k : ℝ) * ucbBonus T δ (N t k ω)) μ := fun t ht k ↦
    int_nn_le_time (((measurable_from_nat (f := fun v : ℕ ↦ (v : ℝ))).comp
      (hα_meas t ht k)).mul ((measurable_from_nat (f := ucbBonus T δ)).comp
      (hN_meas t ht k))).aestronglyMeasurable (ucbBonus T δ 0)
      (fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (ucbBonus_nonneg T δ _)) fun ω ↦ by
      have hle1 : (α t ω k : ℝ) ≤ 1 := by exact_mod_cast (hTraj.2.2.2.1 t ht ω).1 k
      have hnn : (0 : ℝ) ≤ (α t ω k : ℝ) := Nat.cast_nonneg _
      nlinarith [ucbBonus_nonneg T δ (N t k ω), ucbBonus_le_ucbBonus_zero T δ (N t k ω)]
  have hgood : (∫ ω in A, G ω ∂μ) ≤ (n : ℝ) + (n : ℝ) * β ^ 2 * (T : ℝ) * D ^ 2 + 4 * β *
      ∑ t ∈ Finset.range T, ∫ ω, (∑ k : Fin n, (α t ω k : ℝ) * ucbBonus T δ (N t k ω)) ∂μ := by
    refine ((setIntegral_mono_on₀ hG_int.integrableOn
      ((integrable_const _).add (hsum_int.const_mul (4 * β))).integrableOn hA_null fun ω hω ↦
      two_mul_sum_maximinUtility_sub_worstCaseUtility_le_on_goodEvent hm hr_pos hr_le
        hβ.le hE le_rfl hTraj hω).trans
      (setIntegral_le_integral ((integrable_const _).add (hsum_int.const_mul (4 * β)))
        (Filter.Eventually.of_forall fun ω ↦ by
        have hnn : 0 ≤ ∑ t ∈ Finset.range T, ∑ k : Fin n, p t ω k * ucbBonus T δ (N t k ω) :=
          Finset.sum_nonneg fun t ht ↦ Finset.sum_nonneg fun k _ ↦
            mul_nonneg ((hTraj.mem_hypersimplex hn hr_le (Finset.mem_range.mp ht).le ω).1 k).1
              (ucbBonus_nonneg T δ _)
        change 0 ≤ ((n : ℝ) + (n : ℝ) * β ^ 2 * (T : ℝ) * D ^ 2) +
          4 * β * ∑ t ∈ Finset.range T, ∑ k : Fin n, p t ω k * ucbBonus T δ (N t k ω)
        linarith [Nat.cast_nonneg (α := ℝ) n, show 0 ≤ (n : ℝ) * β ^ 2 * (T : ℝ) * D ^ 2 by
          positivity, mul_nonneg (show 0 ≤ 4 * β by positivity) hnn]))).trans_eq ?_
    change (∫ ω, ((n : ℝ) + (n : ℝ) * β ^ 2 * (T : ℝ) * D ^ 2) +
        4 * β * ∑ t ∈ Finset.range T, ∑ k : Fin n, p t ω k * ucbBonus T δ (N t k ω) ∂μ) = _
    rw [integral_add (integrable_const _) (hsum_int.const_mul (4 * β)), integral_const,
      probReal_univ, one_smul, integral_const_mul, integral_finsetSum (Finset.range T) fun t ht ↦
      integrable_finsetSum Finset.univ fun k _ ↦ hpB_int t (Finset.mem_range.mp ht) k]
    congr 2; refine Finset.sum_congr rfl fun t ht ↦ ?_; have ht_lt := Finset.mem_range.mp ht
    rw [integral_finsetSum Finset.univ fun k _ ↦ hpB_int t ht_lt k,
      integral_finsetSum Finset.univ fun k _ ↦ hint_ab t ht_lt k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hb_mH : Measurable[mH t] (fun ω ↦ ucbBonus T δ (N t k ω)) :=
      (measurable_from_nat (f := ucbBonus T δ)).comp (Finset.measurable_sum (m := mH t)
        (Finset.range t) fun τ hτ ↦ hα_hist t ht_lt τ (Finset.mem_range.mp hτ) k)
    have hf_int : Integrable (fun ω ↦ (α t ω k : ℝ)) μ := int_nn_le_time
      ((measurable_from_nat (f := fun v : ℕ ↦ (v : ℝ))).comp
        (hα_meas t ht_lt k)).aestronglyMeasurable 1 (fun _ ↦ Nat.cast_nonneg _)
      fun ω ↦ by exact_mod_cast (hTraj.2.2.2.1 t ht_lt ω).1 k
    have hpull := condExp_mul_of_stronglyMeasurable_right hb_mH.stronglyMeasurable
      (hint_ab t ht_lt k) hf_int
    exact (integral_congr_ae (by
      filter_upwards [hp_cond t ht_lt k, hpull] with ω hp_ω hpull_ω
      simp only [Pi.mul_apply] at hpull_ω; exact (hpull_ω.trans (by rw [hp_ω])).symm)).trans
      (integral_condExp (hmH t ht_lt))
  have hG_int_eq : (∫ ω, G ω ∂μ) = 2 * β * worstCaseRegret μ m r T E p := by
    dsimp only [G]; rw [integral_const_mul, integral_finsetSum (Finset.range T)
      (f := fun t ω ↦ maximinUtility m r E - worstCaseUtility m r E (p t ω))
      (fun t ht ↦ (integrable_const _).sub (hw_int t (Finset.mem_range.mp ht))),
      worstCaseRegret_def]; congr 1; refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [integral_sub (integrable_const _) (hw_int t (Finset.mem_range.mp ht)), integral_const,
      probReal_univ, one_smul]
  have hbad : (∫ ω in Aᶜ, G ω ∂μ) ≤ 4 * β * (r : ℝ) * (n : ℝ) * δ * C * (T : ℝ) ^ 2 := by
    have hC_nn := (hE ⟨0, hn⟩).1.trans (hE ⟨0, hn⟩).2
    have hG_le : ∀ ω, G ω ≤ 2 * β * (r : ℝ) * C * (T : ℝ) := fun ω ↦ by
      dsimp only [G]
      calc 2 * β * ∑ t ∈ Finset.range T,
            (maximinUtility m r E - worstCaseUtility m r E (p t ω))
          ≤ 2 * β * ∑ _t ∈ Finset.range T, (r : ℝ) * C :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht ↦ by
              linarith [worstCaseUtility_nonneg_of_mem_hypersimplex (m := m) (fun k ↦ (hE k).1)
                (hTraj.mem_hypersimplex hn hr_le (Finset.mem_range.mp ht).le ω),
                maximinUtility_le_mul hn hr_le (m := m) hE]) (by positivity)
        _ = 2 * β * (r : ℝ) * C * (T : ℝ) := by simp; ring
    have hcompl := measureReal_goodEvent_timeIndexed_compl_le hT hδ (fun k ↦ (hE k).1)
      (fun k ↦ (hE k).2.trans hC_log) hTraj.2.2.2.1 hα_meas hW_meas hW_indep hW_subG
    calc (∫ ω in Aᶜ, G ω ∂μ) ≤ ∫ _ω in Aᶜ, (2 * β * (r : ℝ) * C * (T : ℝ)) ∂μ :=
          setIntegral_mono hG_int.integrableOn (integrable_const _).integrableOn hG_le
      _ = μ.real Aᶜ * (2 * β * (r : ℝ) * C * (T : ℝ)) := by simp [smul_eq_mul]
      _ ≤ (2 * (T : ℝ) * (n : ℝ) * δ) * (2 * β * (r : ℝ) * C * (T : ℝ)) :=
          mul_le_mul_of_nonneg_right hcompl (by positivity)
      _ = 4 * β * (r : ℝ) * (n : ℝ) * δ * C * (T : ℝ) ^ 2 := by ring
  let Bnd : ℝ := 2 * (n : ℝ) * √(2 * (r : ℝ) * (T : ℝ) * Real.log ((T : ℝ) * ((T : ℝ) + 1) / δ))
  have hbonus_bound : (∑ t ∈ Finset.range T,
      ∫ ω, (∑ k : Fin n, (α t ω k : ℝ) * ucbBonus T δ (N t k ω)) ∂μ) ≤ Bnd := by
    have hαB_sum_int : ∀ t < T,
        Integrable (fun ω ↦ ∑ k : Fin n, (α t ω k : ℝ) * ucbBonus T δ (N t k ω)) μ := fun t ht ↦
      integrable_finsetSum Finset.univ fun k _ ↦ hint_ab t ht k
    rw [← integral_finsetSum (Finset.range T) fun t ht ↦ hαB_sum_int t (Finset.mem_range.mp ht)]
    refine (integral_mono (integrable_finsetSum _ fun t ht ↦
      hαB_sum_int t (Finset.mem_range.mp ht)) (integrable_const Bnd) fun ω ↦ ?_).trans_eq
      (by simp)
    rw [Finset.sum_comm]; let L : ℝ := 2 * Real.log ((T : ℝ) * ((T : ℝ) + 1) / δ)
    have hL_nn : 0 ≤ L := mul_nonneg zero_le_two (Real.log_pos (by
      have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
      rw [one_lt_div hδ.1]
      linarith [hδ.2, show (2 : ℝ) ≤ (T : ℝ) * ((T : ℝ) + 1) by nlinarith])).le
    calc ∑ k : Fin n, ∑ t ∈ Finset.range T, (α t ω k : ℝ) * ucbBonus T δ (N t k ω)
        ≤ ∑ k : Fin n, 2 * √L * √(N T k ω : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ sum_mul_ucbBonus_le δ fun t ht ↦ (hTraj.2.2.2.1 t ht ω).1 k
      _ = 2 * √L * ∑ k : Fin n, √(N T k ω : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * √L * ((n : ℝ) * √((r : ℝ) * (T : ℝ))) :=
          mul_le_mul_of_nonneg_left (sum_sqrt_nat_le_mul_sqrt (hTraj.sum_pullCount_eq ω))
            (by positivity)
      _ = Bnd := by dsimp only [Bnd, L]; rw [mul_assoc (2 : ℝ), mul_comm √_, mul_assoc (n : ℝ),
          ← Real.sqrt_mul (by positivity)]; ring_nf
  have h2β : 2 * β * worstCaseRegret μ m r T E p ≤ (n : ℝ) + (n : ℝ) * β ^ 2 * (T : ℝ) * D ^ 2 +
      4 * β * Bnd + 4 * β * (r : ℝ) * (n : ℝ) * δ * C * (T : ℝ) ^ 2 := by
    linarith [integral_add_compl₀ hA_null hG_int, hG_int_eq, hgood, hbad,
      mul_le_mul_of_nonneg_left hbonus_bound (show 0 ≤ 4 * β by positivity)]
  rw [← le_div_iff₀' (show 0 < 2 * β by positivity)] at h2β
  refine h2β.trans_eq ?_; dsimp only [Bnd]; have := hβ.ne'; field_simp; ring

/-- **Fixed-Horizon Companion of Theorem 1 (`\label{lemma:UCBr1_regret_bound}`, direct
time-indexed formulation)**: running the fixed-horizon constant-$(\beta(T), \delta(T))$ UCB
algorithm with
$\delta = \frac{1}{2 n r C T^2}$ and $\beta = \sqrt{\frac{1}{T D^2}}$ directly on time-indexed
$1$-sub-Gaussian rewards $\vec{W}[t]$ yields
$R[T] \le n D \sqrt{T} + 4 n \sqrt{2 r T \log(2 n r C T^3 (T + 1))} + 1$. -/
theorem worstCaseRegret_ucb_le_of_timeIndep {n m r T : ℕ} {Ω : Type*}
    [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {mH : ℕ → MeasurableSpace Ω} (hm : 2 ≤ m) (hr_pos : 0 < r) (hr_le : r ≤ n) (hT : 0 < T)
    {C : ℝ} (hC : 0 < C) (hmH : ∀ t < T, mH t ≤ m0) {E : Fin n → ℝ}
    (hE : ∀ k, E k ∈ Set.Icc 0 C)
    (hT_delta : 1 / (2 * (n : ℝ) * (r : ℝ) * C * (T : ℝ) ^ 2) < 1)
    (hT_log : C ≤ √(2 * Real.log (2 * (n : ℝ) * (r : ℝ) * C * (T : ℝ) ^ 3 * ((T : ℝ) + 1))))
    {W : ℕ → Ω → Fin n → ℝ} {p : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {x α : ℕ → Ω → Fin n → ℕ}
    (hα_meas : ∀ t < T, ∀ k, Measurable (fun ω ↦ α t ω k))
    (hα_hist : ∀ t < T, ∀ τ < t, ∀ k, Measurable[mH t] (fun ω ↦ α τ ω k))
    (hW_meas : ∀ t < T, ∀ k, Measurable (fun ω ↦ W t ω k))
    (hW_indep : ∀ t < T,
      IndepFun (fun ω ↦ (fun τ : Fin (t + 1) ↦ α τ ω, fun τ : Fin t ↦ W τ ω))
        (fun ω ↦ W t ω) μ)
    (hW_subG : ∀ t < T, ∀ k, HasSubgaussianMGF (fun ω ↦ W t ω k - E k) 1 μ)
    (hp_cond : ∀ t < T, ∀ k, μ[fun ω ↦ (α t ω k : ℝ) | mH t] =ᵐ[μ] fun ω ↦ p t ω k)
    (hTraj : IsUCBTrajectory m r T (ucbStepSizeBeta n r T C)
      (fun t ω ↦ ucbEstimateVec (fun τ ↦ α τ ω) (fun τ ↦ W τ ω) T (ucbConfidenceDelta n r T C) t)
      p x α) :
    worstCaseRegret μ m r T E p ≤ (n : ℝ) * ucbGradBoundD n r T C * √(T : ℝ) +
      4 * (n : ℝ) * √(2 * (r : ℝ) * (T : ℝ) *
        Real.log (2 * (n : ℝ) * (r : ℝ) * C * (T : ℝ) ^ 3 * ((T : ℝ) + 1))) + 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hr_pos hr_le)
  have hr_real : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
  have hT_real : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hδ_mem : ucbConfidenceDelta n r T C ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by rw [ucbConfidenceDelta_def]; positivity, by rwa [ucbConfidenceDelta_def]⟩
  have hquot : (T : ℝ) * ((T : ℝ) + 1) / ucbConfidenceDelta n r T C =
      2 * (n : ℝ) * (r : ℝ) * C * (T : ℝ) ^ 3 * ((T : ℝ) + 1) := by
    rw [ucbConfidenceDelta_def]; have := hn_pos.ne'; have := hr_real.ne'
    have := hC.ne'; have := hT_real.ne'; field_simp
  have hsqrt_nn : 0 ≤ √(2 * Real.log (2 * (n : ℝ) * (r : ℝ) * C * (T : ℝ) ^ 3 * ((T : ℝ) + 1))) :=
    Real.sqrt_nonneg _
  have hD_pos : 0 < ucbGradBoundD n r T C := by rw [ucbGradBoundD_def]; linarith [hC, hsqrt_nn]
  have hβ_eq : ucbStepSizeBeta n r T C = 1 / (√(T : ℝ) * ucbGradBoundD n r T C) := by
    rw [ucbStepSizeBeta_def, Real.sqrt_div zero_le_one, Real.sqrt_one,
      Real.sqrt_mul hT_real.le, Real.sqrt_sq hD_pos.le]
  have hgen := worstCaseRegret_le_of_ucbTrajectory_of_timeIndep hm hr_pos hr_le hT hmH
    (by rw [hβ_eq]; positivity) hδ_mem hE (by rwa [hquot]) hα_meas hα_hist hW_meas hW_indep
    hW_subG hp_cond hTraj
  dsimp only at hgen
  rw [show C + 2 * √(2 * Real.log ((T : ℝ) * ((T : ℝ) + 1) / ucbConfidenceDelta n r T C)) =
    ucbGradBoundD n r T C by rw [hquot, ucbGradBoundD_def], hquot] at hgen
  refine hgen.trans_eq ?_
  have h12 : (n : ℝ) / (2 * ucbStepSizeBeta n r T C) + (n : ℝ) * ucbStepSizeBeta n r T C / 2 *
      (T : ℝ) * (ucbGradBoundD n r T C) ^ 2 = (n : ℝ) * ucbGradBoundD n r T C * √(T : ℝ) := by
    rw [hβ_eq]; have := (Real.sqrt_pos.mpr hT_real).ne'; have := hD_pos.ne'
    field_simp; rw [Real.sq_sqrt hT_real.le]; ring
  have h4 : 2 * (r : ℝ) * (n : ℝ) * ucbConfidenceDelta n r T C * C * (T : ℝ) ^ 2 = 1 := by
    rw [ucbConfidenceDelta_def]; have := hn_pos.ne'; have := hr_real.ne'
    have := hC.ne'; have := hT_real.ne'; field_simp
  linarith

/-- **Time-indexed Fixed-Horizon Ergodic-Average Suboptimality Corollary**: under the
time-indexed hypotheses of `worstCaseRegret_ucb_le_of_timeIndep`,
$f^{\mathrm{maximin}} - \mathbb{E}\left[f^{\mathrm{worst}}\left(\frac{1}{T}
\sum_{t=0}^{T-1} \vec{p}[t]\right)\right] \le \frac{R_{\mathrm{bound}}(T)}{T}$. -/
theorem maximinUtility_sub_integral_ergodicAvg_ucb_le_of_timeIndep {n m r T : ℕ} {Ω : Type*}
    [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {mH : ℕ → MeasurableSpace Ω} (hm : 2 ≤ m) (hr_pos : 0 < r) (hr_le : r ≤ n) (hT : 0 < T)
    {C : ℝ} (hC : 0 < C) (hmH : ∀ t < T, mH t ≤ m0) {E : Fin n → ℝ}
    (hE : ∀ k, E k ∈ Set.Icc 0 C)
    (hT_delta : 1 / (2 * (n : ℝ) * (r : ℝ) * C * (T : ℝ) ^ 2) < 1)
    (hT_log : C ≤ √(2 * Real.log (2 * (n : ℝ) * (r : ℝ) * C * (T : ℝ) ^ 3 * ((T : ℝ) + 1))))
    {W : ℕ → Ω → Fin n → ℝ} {p : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {x α : ℕ → Ω → Fin n → ℕ}
    (hα_meas : ∀ t < T, ∀ k, Measurable (fun ω ↦ α t ω k))
    (hα_hist : ∀ t < T, ∀ τ < t, ∀ k, Measurable[mH t] (fun ω ↦ α τ ω k))
    (hW_meas : ∀ t < T, ∀ k, Measurable (fun ω ↦ W t ω k))
    (hW_indep : ∀ t < T,
      IndepFun (fun ω ↦ (fun τ : Fin (t + 1) ↦ α τ ω, fun τ : Fin t ↦ W τ ω))
        (fun ω ↦ W t ω) μ)
    (hW_subG : ∀ t < T, ∀ k, HasSubgaussianMGF (fun ω ↦ W t ω k - E k) 1 μ)
    (hp_cond : ∀ t < T, ∀ k, μ[fun ω ↦ (α t ω k : ℝ) | mH t] =ᵐ[μ] fun ω ↦ p t ω k)
    (hTraj : IsUCBTrajectory m r T (ucbStepSizeBeta n r T C)
      (fun t ω ↦ ucbEstimateVec (fun τ ↦ α τ ω) (fun τ ↦ W τ ω) T (ucbConfidenceDelta n r T C) t)
      p x α) :
    maximinUtility m r E -
        (∫ ω, worstCaseUtility m r E ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, p t ω) ∂μ) ≤
      ((n : ℝ) * ucbGradBoundD n r T C * √(T : ℝ) + 4 * (n : ℝ) * √(2 * (r : ℝ) * (T : ℝ) *
        Real.log (2 * (n : ℝ) * (r : ℝ) * C * (T : ℝ) ^ 3 * ((T : ℝ) + 1))) + 1) / (T : ℝ) :=
  (maximinUtility_sub_integral_ergodicAvg_le hT E (fun t ht k ↦
    ((stronglyMeasurable_condExp (m := mH t) (μ := μ)).mono (hmH t ht)).aestronglyMeasurable.congr
      (hp_cond t ht k)) (fun _t ht ω ↦ hTraj.mem_hypersimplex (lt_of_lt_of_le hr_pos hr_le)
      hr_le ht.le ω)).trans
    (div_le_div_of_nonneg_right (worstCaseRegret_ucb_le_of_timeIndep hm hr_pos hr_le hT hC hmH
      hE hT_delta hT_log hα_meas hα_hist hW_meas hW_indep hW_subG hp_cond hTraj)
      (Nat.cast_nonneg T))

/-- **End-to-End Realized Online Utility Regret Bound (Section II fixed-horizon companion)**:
against any
adapted opponent action sequence $\alpha^{\mathrm{opp}}[t] \in (\mathcal{J}_1)^{m-1}$
conditionally independent of $\alpha[t]$ given $\mathcal{H}[t]$, the cumulative realized utility
of player $A_1$ under the fixed-horizon UCB algorithm satisfies
$T f^{\mathrm{maximin}} - \sum_{t=0}^{T-1} \mathbb{E}[u_1(\vec{W}[t], \alpha[t], \vec{X}[t])] \le
n D \sqrt{T} + 4 n \sqrt{2 r T \log(2 n r C T^3 (T + 1))} + 1$. -/
theorem maximinUtility_mul_sub_sum_integral_onlineUtility_ucb_le {n m r T : ℕ} {Ω : Type*}
    [m0 : MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {mH : ℕ → MeasurableSpace Ω} (hm : 2 ≤ m) (hr_pos : 0 < r) (hr_le : r ≤ n) (hT : 0 < T)
    {C : ℝ} (hC : 0 < C) (hmH : ∀ t < T, mH t ≤ m0) {E : Fin n → ℝ}
    (hE : ∀ k, E k ∈ Set.Icc 0 C)
    (hT_delta : 1 / (2 * (n : ℝ) * (r : ℝ) * C * (T : ℝ) ^ 2) < 1)
    (hT_log : C ≤ √(2 * Real.log (2 * (n : ℝ) * (r : ℝ) * C * (T : ℝ) ^ 3 * ((T : ℝ) + 1))))
    {W : ℕ → Ω → Fin n → ℝ} {p : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {x α : ℕ → Ω → Fin n → ℕ}
    {αOpp : ℕ → Ω → Fin (m - 1) → Fin n → ℕ}
    (hOpp : ∀ t < T, ∀ ω i, αOpp t ω i ∈ actionSet n 1 r)
    (hW_int : ∀ t < T, ∀ k, Integrable (fun ω ↦ W t ω k) μ)
    (hE_mean : ∀ t < T, ∀ k, (∫ ω, W t ω k ∂μ) = E k)
    (hW_opp_indep : ∀ t < T, ∀ k,
      IndepFun (fun ω ↦ W t ω k) (fun ω ↦ (if α t ω k = 1 then (1 : ℝ) else 0) /
        (1 + ((∑ i : Fin (m - 1), αOpp t ω i) k : ℝ))) μ)
    (hα_meas : ∀ t < T, ∀ k, Measurable (fun ω ↦ α t ω k))
    (hα_hist : ∀ t < T, ∀ τ < t, ∀ k, Measurable[mH t] (fun ω ↦ α τ ω k))
    (hX_meas : ∀ t < T, ∀ k, Measurable (fun ω ↦ (∑ i : Fin (m - 1), αOpp t ω i) k))
    (h_condIndep : ∀ t (ht : t < T), ∀ k, CondIndepFun (mH t) (hmH t ht) (fun ω ↦ α t ω k)
      (fun ω ↦ (∑ i : Fin (m - 1), αOpp t ω i) k) μ)
    (hW_meas : ∀ t < T, ∀ k, Measurable (fun ω ↦ W t ω k))
    (hW_indep : ∀ t < T,
      IndepFun (fun ω ↦ (fun τ : Fin (t + 1) ↦ α τ ω, fun τ : Fin t ↦ W τ ω))
        (fun ω ↦ W t ω) μ)
    (hW_subG : ∀ t < T, ∀ k, HasSubgaussianMGF (fun ω ↦ W t ω k - E k) 1 μ)
    (hp_cond : ∀ t < T, ∀ k, μ[fun ω ↦ (α t ω k : ℝ) | mH t] =ᵐ[μ] fun ω ↦ p t ω k)
    (hTraj : IsUCBTrajectory m r T (ucbStepSizeBeta n r T C)
      (fun t ω ↦ ucbEstimateVec (fun τ ↦ α τ ω) (fun τ ↦ W τ ω) T (ucbConfidenceDelta n r T C) t)
      p x α) :
    (T : ℝ) * maximinUtility m r E -
        (∑ t ∈ Finset.range T,
          ∫ ω, realizedUtility (W t ω) (α t ω) (∑ i : Fin (m - 1), αOpp t ω i) ∂μ) ≤
      (n : ℝ) * ucbGradBoundD n r T C * √(T : ℝ) +
        4 * (n : ℝ) * √(2 * (r : ℝ) * (T : ℝ) *
          Real.log (2 * (n : ℝ) * (r : ℝ) * C * (T : ℝ) ^ 3 * ((T : ℝ) + 1))) + 1 := by
  have hn := lt_of_lt_of_le hr_pos hr_le
  have hp_meas : ∀ t < T, ∀ k, AEStronglyMeasurable[mH t] (fun ω ↦ p t ω k) μ := fun t ht k ↦
    stronglyMeasurable_condExp.aestronglyMeasurable.congr (hp_cond t ht k)
  have hp_cond' : ∀ t < T, ∀ k,
      μ[fun ω ↦ if α t ω k = 1 then (1 : ℝ) else 0 | mH t] =ᵐ[μ] fun ω ↦ p t ω k := by
    intro t ht k
    have heq : (fun ω ↦ if α t ω k = 1 then (1 : ℝ) else 0) = fun ω ↦ (α t ω k : ℝ) := by
      ext ω
      have hle : α t ω k ≤ 1 := (hTraj.2.2.2.1 t ht ω).1 k
      rcases (by omega : α t ω k = 0 ∨ α t ω k = 1) with h | h <;> simp [h]
    rw [heq]; exact hp_cond t ht k
  have hutil := sum_integral_worstCaseUtility_le_onlineUtility hm hmH hOpp hW_int hE_mean
    hW_opp_indep hα_meas hX_meas h_condIndep hp_meas
    (fun t ht ω ↦ hTraj.mem_hypersimplex hn hr_le ht.le ω) hp_cond'
  have hreg := worstCaseRegret_ucb_le_of_timeIndep hm hr_pos hr_le hT hC hmH hE hT_delta hT_log
    hα_meas hα_hist hW_meas hW_indep hW_subG hp_cond hTraj
  rw [worstCaseRegret_eq_mul_sub_sum] at hreg
  linarith

/-! ### Non-Constant Stochastic Reward Noise Online UCB Witness ($T = 2$) -/

private noncomputable def witnessMeasure
    (g1 : Fin 3 × Bool → EuclideanSpace ℝ (Fin 3)) :
    Measure ((Fin 3 × Bool) × (Fin 3 × Bool)) :=
  Finset.univ.sum fun ω : (Fin 3 × Bool) × (Fin 3 × Bool) ↦
    ENNReal.ofReal ((1 / 12 : ℝ) * g1 ω.1 ω.2.1) • Measure.dirac ω

private def witnessReward (E0 : Fin 3 → ℝ) (t : ℕ)
    (ω : (Fin 3 × Bool) × (Fin 3 × Bool)) (k : Fin 3) : ℝ :=
  E0 k + (if t = 0 then (if ω.1.2 then 1 else -1) else (if ω.2.2 then 1 else -1))

private def witnessAction (alpha0 : Fin 3 → Fin 3 → ℕ) (t : ℕ)
    (ω : (Fin 3 × Bool) × (Fin 3 × Bool)) : Fin 3 → ℕ :=
  if t = 0 then alpha0 ω.1.1 else alpha0 ω.2.1

private noncomputable def witnessStrategy (E0 : Fin 3 → ℝ) (alpha0 : Fin 3 → Fin 3 → ℕ)
    (g1 : Fin 3 × Bool → EuclideanSpace ℝ (Fin 3)) (t : ℕ)
    (ω : (Fin 3 × Bool) × (Fin 3 × Bool)) : EuclideanSpace ℝ (Fin 3) :=
  if t = 0 then uniformStrategy 3 1
  else if t = 1 then g1 ω.1
  else
    let E1 := ucbEstimateVec (fun τ ↦ witnessAction alpha0 τ ω)
      (fun τ ↦ witnessReward E0 τ ω) 2 (ucbConfidenceDelta 3 1 2 2) 1
    ucbStep 1 (ucbStepSizeBeta 3 1 2 2) E1 (g1 ω.1) (minOracleAction 2 1 E1 (g1 ω.1))

@[instance_reducible] private def witnessHistory (t : ℕ) :
    MeasurableSpace ((Fin 3 × Bool) × (Fin 3 × Bool)) :=
  if t = 0 then ⊥ else MeasurableSpace.comap Prod.fst inferInstance

private theorem witness_measure_finset_sum_apply {α : Type*} [MeasurableSpace α] {ι : Type*}
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (s.sum μ) A = s.sum fun i ↦ μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => simp [Finset.sum_insert ha, add_apply, ih]

private theorem witness_integral_finset_sum_measure {α : Type*} [MeasurableSpace α] {ι : Type*}
    (s : Finset ι) (μ : ι → Measure α) {f : α → ℝ} (hf : ∀ i ∈ s, Integrable f (μ i)) :
    (∫ x, f x ∂(s.sum μ)) = s.sum fun i ↦ ∫ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hat : Integrable f (μ a) := hf a (Finset.mem_insert_self a t)
    have hts : ∀ i ∈ t, Integrable f (μ i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : Integrable f (t.sum μ) :=
      Finset.sum_induction μ (fun ν ↦ Integrable f ν)
        (fun _ _ h1 h2 ↦ h1.add_measure h2) (by simp) hts
    rw [Finset.sum_insert ha, Finset.sum_insert ha, integral_add_measure hat hsum_int, ih hts]

private theorem hasSubgaussianMGF_rademacher {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf_meas : Measurable f)
    (hf_val : ∀ ω, f ω = 1 ∨ f ω = -1) (hf_int : (∫ ω, f ω ∂μ) = 0) :
    HasSubgaussianMGF f 1 μ := by
  have h1 : HasSubgaussianMGF f ((‖(1 : ℝ) - (-1 : ℝ)‖₊ / 2) ^ 2) μ :=
    hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hf_meas.aemeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rcases hf_val ω with h | h <;> rw [h] <;> constructor <;> norm_num) hf_int
  have hpar : (‖(1 : ℝ) - (-1 : ℝ)‖₊ / 2) ^ 2 = (1 : ℝ≥0) := by
    ext; simp; norm_num
  rwa [hpar] at h1

private theorem witness_prob_and_integral
    (g1 : Fin 3 × Bool → EuclideanSpace ℝ (Fin 3))
    (hg1_mem : ∀ z, g1 z ∈ hypersimplex 3 1) :
    (∀ P : (Fin 3 × Bool) × (Fin 3 × Bool) → Prop, [DecidablePred P] →
      witnessMeasure g1 {ω | P ω} = ENNReal.ofReal (∑ ω : (Fin 3 × Bool) × (Fin 3 × Bool),
        if P ω then (1 / 12 : ℝ) * g1 ω.1 ω.2.1 else 0)) ∧
    IsProbabilityMeasure (witnessMeasure g1) ∧
    (∀ f : (Fin 3 × Bool) × (Fin 3 × Bool) → ℝ,
      (∫ ω, f ω ∂(witnessMeasure g1)) =
        ∑ ω : (Fin 3 × Bool) × (Fin 3 × Bool), ((1 / 12 : ℝ) * g1 ω.1 ω.2.1) * f ω) := by
  have hnn : ∀ ω : (Fin 3 × Bool) × (Fin 3 × Bool), 0 ≤ (1 / 12 : ℝ) * g1 ω.1 ω.2.1 :=
    fun ω ↦ mul_nonneg (by norm_num) ((hg1_mem ω.1).1 ω.2.1).1
  have hμ_apply : ∀ (P : (Fin 3 × Bool) × (Fin 3 × Bool) → Prop) [DecidablePred P],
      witnessMeasure g1 {ω | P ω} = ENNReal.ofReal (∑ ω : (Fin 3 × Bool) × (Fin 3 × Bool),
        if P ω then (1 / 12 : ℝ) * g1 ω.1 ω.2.1 else 0) := fun P _ ↦ by
    unfold witnessMeasure
    rw [witness_measure_finset_sum_apply]
    have hsum_nn : ∀ ω ∈ (Finset.univ : Finset ((Fin 3 × Bool) × (Fin 3 × Bool))),
        0 ≤ (if P ω then (1 / 12 : ℝ) * g1 ω.1 ω.2.1 else 0) := fun ω _ ↦ by
      split_ifs; exacts [hnn ω, le_rfl]
    rw [ENNReal.ofReal_sum_of_nonneg hsum_nn]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete, smul_eq_mul]
    by_cases hp : P ω <;> simp [hp]
  have hprob₀ : IsProbabilityMeasure (witnessMeasure g1) := ⟨by
    have huniv : (Set.univ : Set ((Fin 3 × Bool) × (Fin 3 × Bool))) = {ω | True} := rfl
    rw [huniv, hμ_apply (fun _ ↦ True)]
    simp only [↓reduceIte]
    have hsum : (∑ ω : (Fin 3 × Bool) × (Fin 3 × Bool), (1 / 12 : ℝ) * g1 ω.1 ω.2.1) = 1 := by
      rw [Fintype.sum_prod_type]
      have hz : ∀ z : Fin 3 × Bool,
          (∑ x : Fin 3 × Bool, (1 / 12 : ℝ) * g1 z x.1) = 1 / 6 := fun z ↦ by
        rw [Fintype.sum_prod_type]
        simp only [Fintype.sum_bool]
        have h1 : (∑ j : Fin 3, ((1 / 12 : ℝ) * g1 z j + (1 / 12 : ℝ) * g1 z j)) =
            (1 / 6 : ℝ) * ∑ j : Fin 3, g1 z j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [h1, (hg1_mem z).2, mul_one]
      simp_rw [hz]; simp
    rw [hsum, ENNReal.ofReal_one]⟩
  refine ⟨hμ_apply, hprob₀, fun f ↦ ?_⟩
  have hfin : ∀ ω : (Fin 3 × Bool) × (Fin 3 × Bool),
      IsFiniteMeasure (ENNReal.ofReal ((1 / 12 : ℝ) * g1 ω.1 ω.2.1) • Measure.dirac ω) :=
    fun ω ↦ ⟨by simp [Measure.dirac_apply' _ MeasurableSet.univ, ENNReal.mul_lt_top]⟩
  unfold witnessMeasure
  rw [witness_integral_finset_sum_measure _ _ (fun _ _ ↦ Integrable.of_finite)]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal (hnn ω)]

private theorem witness_condExp
    (E0 : Fin 3 → ℝ)
    (alpha0 : Fin 3 → Fin 3 → ℕ)
    (halpha0 : ∀ i, alpha0 i ∈ actionSet 3 1 1 ∧
      (∀ k, (alpha0 i k : ℝ) = if i = k then 1 else 0) ∧
      (∑ j : Fin 3, (alpha0 j i : ℝ)) = 1)
    (g1 : Fin 3 × Bool → EuclideanSpace ℝ (Fin 3))
    (hg1_mem : ∀ z, g1 z ∈ hypersimplex 3 1) :
    ∀ t < 2, ∀ k : Fin 3,
      (witnessMeasure g1)[fun ω ↦ (witnessAction alpha0 t ω k : ℝ) | witnessHistory t] =ᵐ[
        witnessMeasure g1] fun ω ↦ witnessStrategy E0 alpha0 g1 t ω k := by
  classical
  intro t ht k
  obtain ⟨_, hprob₀, hμ_int⟩ := witness_prob_and_integral g1 hg1_mem
  obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
  · simp only [witnessHistory, ↓reduceIte, condExp_bot, witnessStrategy, witnessAction]
    refine Filter.Eventually.of_forall fun _ ↦ ?_
    rw [hμ_int]
    have hinner : ∀ z : Fin 3 × Bool,
        (∑ x : Fin 3 × Bool, ((1 / 12 : ℝ) * g1 z x.1) * (alpha0 z.1 k : ℝ)) =
        (1 / 6 : ℝ) * (alpha0 z.1 k : ℝ) := fun z ↦ by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool]
      have h1 : (∑ j : Fin 3, (((1 / 12 : ℝ) * g1 z j) * (alpha0 z.1 k : ℝ) +
          ((1 / 12 : ℝ) * g1 z j) * (alpha0 z.1 k : ℝ))) =
          ((1 / 6 : ℝ) * (alpha0 z.1 k : ℝ)) * ∑ j : Fin 3, g1 z j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1, (hg1_mem z).2, mul_one]
    rw [Fintype.sum_prod_type]
    simp_rw [hinner]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    have hsum_b : (∑ i : Fin 3, ((1 / 6 : ℝ) * (alpha0 i k : ℝ) +
        (1 / 6 : ℝ) * (alpha0 i k : ℝ))) = 1 / 3 := by
      have h1 : (∑ i : Fin 3, ((1 / 6 : ℝ) * (alpha0 i k : ℝ) +
          (1 / 6 : ℝ) * (alpha0 i k : ℝ))) = (1 / 3 : ℝ) * ∑ i : Fin 3, (alpha0 i k : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h1, (halpha0 k).2.2, mul_one]
    rw [hsum_b]
    simp [uniformStrategy_apply]
  · simp only [witnessHistory, one_ne_zero, ↓reduceIte]
    have hp1_sm : StronglyMeasurable[MeasurableSpace.comap Prod.fst inferInstance]
        (fun ω : (Fin 3 × Bool) × (Fin 3 × Bool) ↦ witnessStrategy E0 alpha0 g1 1 ω k) := by
      have heq : (fun ω : (Fin 3 × Bool) × (Fin 3 × Bool) ↦
          witnessStrategy E0 alpha0 g1 1 ω k) =
          (fun z : Fin 3 × Bool ↦ g1 z k) ∘ Prod.fst := by
        ext ω; simp [witnessStrategy]
      rw [heq]
      exact (measurable_of_finite (fun z : Fin 3 × Bool ↦ g1 z k)).stronglyMeasurable
        |>.comp_measurable (Measurable.of_comap_le le_rfl)
    refine (ae_eq_condExp_of_forall_setIntegral_eq measurable_fst.comap_le Integrable.of_finite
      (fun _ _ _ ↦ Integrable.of_finite.integrableOn) ?_ hp1_sm.aestronglyMeasurable).symm
    rintro _ ⟨s, _, rfl⟩ _
    rw [← integral_indicator (measurable_fst MeasurableSet.of_discrete),
      ← integral_indicator (measurable_fst MeasurableSet.of_discrete),
      hμ_int, hμ_int]
    refine Fintype.sum_prod_type _ |>.trans (Eq.trans ?_ (Fintype.sum_prod_type _).symm)
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp_rw [Set.indicator_apply, Set.mem_preimage]
    by_cases hz : z ∈ s
    · simp only [hz, ↓reduceIte, witnessAction, witnessStrategy, one_ne_zero,
        Fintype.sum_prod_type, Fintype.sum_bool]
      have hL : (∑ j : Fin 3, (((1 / 12 : ℝ) * g1 z j) * (alpha0 j k : ℝ) +
          ((1 / 12 : ℝ) * g1 z j) * (alpha0 j k : ℝ))) =
          (1 / 6 : ℝ) * ∑ j : Fin 3, g1 z j * (alpha0 j k : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hR : (∑ j : Fin 3, (((1 / 12 : ℝ) * g1 z j) * g1 z k +
          ((1 / 12 : ℝ) * g1 z j) * g1 z k)) =
          ((1 / 6 : ℝ) * g1 z k) * ∑ j : Fin 3, g1 z j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hL, hR, (hg1_mem z).2, mul_one]
      have hsum_j : (∑ j : Fin 3, g1 z j * (alpha0 j k : ℝ)) = g1 z k := by
        have hterm : ∀ j : Fin 3, g1 z j * (alpha0 j k : ℝ) =
            if j = k then g1 z j else 0 := fun j ↦ by
          rw [(halpha0 j).2.1 k]; split_ifs <;> simp
        simp_rw [hterm]
        simp
      rw [hsum_j]
    · simp [hz]

private theorem witness_indep_and_subG (E0 : Fin 3 → ℝ)
    (alpha0 : Fin 3 → Fin 3 → ℕ)
    (g1 : Fin 3 × Bool → EuclideanSpace ℝ (Fin 3))
    (hg1_mem : ∀ z, g1 z ∈ hypersimplex 3 1) :
    (∀ t < 2, IndepFun (fun ω : (Fin 3 × Bool) × (Fin 3 × Bool) ↦
        (fun τ : Fin (t + 1) ↦ witnessAction alpha0 τ ω,
         fun τ : Fin t ↦ witnessReward E0 τ ω))
        (fun ω : (Fin 3 × Bool) × (Fin 3 × Bool) ↦ witnessReward E0 t ω)
        (witnessMeasure g1)) ∧
    (∀ t < 2, ∀ k : Fin 3,
      HasSubgaussianMGF (fun ω : (Fin 3 × Bool) × (Fin 3 × Bool) ↦
        witnessReward E0 t ω k - E0 k) 1 (witnessMeasure g1)) := by
  classical
  obtain ⟨hμ_apply, hprob₀, hμ_int⟩ := witness_prob_and_integral g1 hg1_mem
  have hnn_sum : ∀ P : (Fin 3 × Bool) × (Fin 3 × Bool) → Prop, [DecidablePred P] →
      0 ≤ ∑ ω : (Fin 3 × Bool) × (Fin 3 × Bool),
        if P ω then (1 / 12 : ℝ) * g1 ω.1 ω.2.1 else 0 := fun P _ ↦
    Finset.sum_nonneg fun ω _ ↦ by
      split_ifs; exacts [mul_nonneg (by norm_num) ((hg1_mem ω.1).1 ω.2.1).1, le_rfl]
  refine ⟨fun t ht ↦ ?_, fun t ht k ↦ ?_⟩
  · obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
    · have hind : IndepFun (fun ω : (Fin 3 × Bool) × (Fin 3 × Bool) ↦ ω.1.1)
          (fun ω : (Fin 3 × Bool) × (Fin 3 × Bool) ↦ ω.1.2) (witnessMeasure g1) := by
        rw [indepFun_iff_measure_inter_preimage_eq_mul]
        intro A B _ _
        change witnessMeasure g1 {ω | ω.1.1 ∈ A ∧ ω.1.2 ∈ B} =
          witnessMeasure g1 {ω | ω.1.1 ∈ A} * witnessMeasure g1 {ω | ω.1.2 ∈ B}
        rw [hμ_apply, hμ_apply, hμ_apply, ← ENNReal.ofReal_mul (hnn_sum _)]
        congr 1
        have hsum_z : ∀ (P : Fin 3 × Bool → Prop) [DecidablePred P],
            (∑ ω : (Fin 3 × Bool) × (Fin 3 × Bool),
              if P ω.1 then (1 / 12 : ℝ) * g1 ω.1 ω.2.1 else 0) =
            (∑ i : Fin 3, ∑ b : Bool, if P (i, b) then (1 / 6 : ℝ) else 0) := fun P _ ↦ by
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Fintype.sum_prod_type]
          simp only [Fintype.sum_bool]
          by_cases hp : P (i, b)
          · simp only [hp, ↓reduceIte]
            have h1 : (∑ j : Fin 3, ((1 / 12 : ℝ) * g1 (i, b) j +
                (1 / 12 : ℝ) * g1 (i, b) j)) =
                (1 / 6 : ℝ) * ∑ j : Fin 3, g1 (i, b) j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
            rw [h1, (hg1_mem (i, b)).2, mul_one]
          · simp [hp]
        rw [hsum_z (fun z ↦ z.1 ∈ A ∧ z.2 ∈ B), hsum_z (fun z ↦ z.1 ∈ A),
          hsum_z (fun z ↦ z.2 ∈ B)]
        simp only [Fin.sum_univ_three, Fintype.sum_bool]
        by_cases ha0 : (0 : Fin 3) ∈ A <;> by_cases ha1 : (1 : Fin 3) ∈ A <;>
          by_cases ha2 : (2 : Fin 3) ∈ A <;> by_cases hbT : true ∈ B <;>
          by_cases hbF : false ∈ B <;> simp [ha0, ha1, ha2, hbT, hbF] <;> ring
      have hm1 : Measurable (fun i : Fin 3 ↦
          ((fun _ : Fin 1 ↦ alpha0 i),
           (fun τ : Fin 0 ↦ Fin.elim0 τ : Fin 0 → Fin 3 → ℝ))) := measurable_of_finite _
      have hm2 : Measurable (fun b : Bool ↦ fun k : Fin 3 ↦ E0 k + (if b then 1 else -1)) :=
        measurable_of_finite _
      have heq1 : (fun ω : (Fin 3 × Bool) × (Fin 3 × Bool) ↦
          (fun τ : Fin 1 ↦ witnessAction alpha0 τ ω,
           fun τ : Fin 0 ↦ witnessReward E0 τ ω)) =
          (fun i : Fin 3 ↦ ((fun _ : Fin 1 ↦ alpha0 i),
            (fun τ : Fin 0 ↦ Fin.elim0 τ : Fin 0 → Fin 3 → ℝ))) ∘ (fun ω ↦ ω.1.1) := by
        ext ω τ k
        · fin_cases τ; rfl
        · fin_cases τ
      have heq2 : (fun ω : (Fin 3 × Bool) × (Fin 3 × Bool) ↦ witnessReward E0 0 ω) =
          (fun b : Bool ↦ fun k : Fin 3 ↦ E0 k + (if b then 1 else -1)) ∘
            (fun ω ↦ ω.1.2) := by
        ext ω k; simp [witnessReward]
      rw [heq1, heq2]; exact hind.comp hm1 hm2
    · have hind : IndepFun (fun ω : (Fin 3 × Bool) × (Fin 3 × Bool) ↦ (ω.1, ω.2.1))
          (fun ω : (Fin 3 × Bool) × (Fin 3 × Bool) ↦ ω.2.2) (witnessMeasure g1) := by
        rw [indepFun_iff_measure_inter_preimage_eq_mul]
        intro S T _ _
        change witnessMeasure g1 {ω | (ω.1, ω.2.1) ∈ S ∧ ω.2.2 ∈ T} =
          witnessMeasure g1 {ω | (ω.1, ω.2.1) ∈ S} * witnessMeasure g1 {ω | ω.2.2 ∈ T}
        rw [hμ_apply, hμ_apply, hμ_apply, ← ENNReal.ofReal_mul (hnn_sum _)]
        congr 1
        have hsum_zj : ∀ (P : (Fin 3 × Bool) × Fin 3 → Prop) [DecidablePred P],
            (∑ ω : (Fin 3 × Bool) × (Fin 3 × Bool),
              if P (ω.1, ω.2.1) then (1 / 12 : ℝ) * g1 ω.1 ω.2.1 else 0) =
            (∑ z : Fin 3 × Bool, ∑ j : Fin 3,
              if P (z, j) then (1 / 6 : ℝ) * g1 z j else 0) := fun P _ ↦ by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Fintype.sum_bool]
          by_cases hp : P (z, j)
          · simp only [hp, ↓reduceIte]; ring
          · simp [hp]
        have hsum_all : (∑ z : Fin 3 × Bool, ∑ j : Fin 3, (1 / 6 : ℝ) * g1 z j) = 1 := by
          have hz : ∀ z : Fin 3 × Bool, (∑ j : Fin 3, (1 / 6 : ℝ) * g1 z j) = 1 / 6 :=
            fun z ↦ by rw [← Finset.mul_sum, (hg1_mem z).2, mul_one]
          simp_rw [hz]; simp
        have hS1 : (∑ ω : (Fin 3 × Bool) × (Fin 3 × Bool),
            if (ω.1, ω.2.1) ∈ S ∧ ω.2.2 ∈ T then (1 / 12 : ℝ) * g1 ω.1 ω.2.1 else 0) =
            (∑ z : Fin 3 × Bool, ∑ j : Fin 3,
              if (z, j) ∈ S then (1 / 6 : ℝ) * g1 z j else 0) *
              ((if true ∈ T then (1 / 2 : ℝ) else 0) +
               (if false ∈ T then (1 / 2 : ℝ) else 0)) := by
          rw [Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Fintype.sum_bool]
          by_cases hs : (z, j) ∈ S <;> by_cases hT : true ∈ T <;> by_cases hF : false ∈ T <;>
            simp [hs, hT, hF] <;> ring
        have hT2 : (∑ ω : (Fin 3 × Bool) × (Fin 3 × Bool),
            if ω.2.2 ∈ T then (1 / 12 : ℝ) * g1 ω.1 ω.2.1 else 0) =
            (if true ∈ T then (1 / 2 : ℝ) else 0) + (if false ∈ T then (1 / 2 : ℝ) else 0) := by
          have heq : (∑ ω : (Fin 3 × Bool) × (Fin 3 × Bool),
              if ω.2.2 ∈ T then (1 / 12 : ℝ) * g1 ω.1 ω.2.1 else 0) =
              (∑ z : Fin 3 × Bool, ∑ j : Fin 3,
                ((if true ∈ T then (1 / 12 : ℝ) * g1 z j else 0) +
                 (if false ∈ T then (1 / 12 : ℝ) * g1 z j else 0))) := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp
          rw [heq]
          have hterm : ∀ z : Fin 3 × Bool, ∀ j : Fin 3,
              ((if true ∈ T then (1 / 12 : ℝ) * g1 z j else 0) +
               (if false ∈ T then (1 / 12 : ℝ) * g1 z j else 0)) =
              ((1 / 6 : ℝ) * g1 z j) *
                ((if true ∈ T then (1 / 2 : ℝ) else 0) +
                 (if false ∈ T then (1 / 2 : ℝ) else 0)) := fun z j ↦ by
            by_cases hT : true ∈ T <;> by_cases hF : false ∈ T <;> simp [hT, hF] <;> ring
          simp_rw [hterm, ← Finset.sum_mul]
          rw [hsum_all, one_mul]
        rw [hS1, hsum_zj (fun q ↦ q ∈ S), hT2]
      have hm1 : Measurable (fun q : (Fin 3 × Bool) × Fin 3 ↦
          ((fun τ : Fin 2 ↦ if τ.1 = 0 then alpha0 q.1.1 else alpha0 q.2),
           (fun τ : Fin 1 ↦ fun k : Fin 3 ↦ E0 k + (if q.1.2 then 1 else -1)))) :=
        measurable_of_finite _
      have hm2 : Measurable (fun b : Bool ↦ fun k : Fin 3 ↦ E0 k + (if b then 1 else -1)) :=
        measurable_of_finite _
      have heq1 : (fun ω : (Fin 3 × Bool) × (Fin 3 × Bool) ↦
          (fun τ : Fin 2 ↦ witnessAction alpha0 τ ω,
           fun τ : Fin 1 ↦ witnessReward E0 τ ω)) =
          (fun q : (Fin 3 × Bool) × Fin 3 ↦
            ((fun τ : Fin 2 ↦ if τ.1 = 0 then alpha0 q.1.1 else alpha0 q.2),
             (fun τ : Fin 1 ↦ fun k : Fin 3 ↦ E0 k + (if q.1.2 then 1 else -1)))) ∘
            (fun ω ↦ (ω.1, ω.2.1)) := by
        ext ω τ k
        · fin_cases τ <;> simp [witnessAction]
        · fin_cases τ; simp [witnessReward]
      have heq2 : (fun ω : (Fin 3 × Bool) × (Fin 3 × Bool) ↦ witnessReward E0 1 ω) =
          (fun b : Bool ↦ fun k : Fin 3 ↦ E0 k + (if b then 1 else -1)) ∘
            (fun ω ↦ ω.2.2) := by
        ext ω k; simp [witnessReward]
      rw [heq1, heq2]; exact hind.comp hm1 hm2
  · obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
    · refine hasSubgaussianMGF_rademacher (measurable_of_finite _)
        (fun ω ↦ by
          simp only [witnessReward, ↓reduceIte, add_sub_cancel_left]; split_ifs <;> simp) ?_
      rw [hμ_int, Fintype.sum_prod_type]
      have hsub1 : ∀ z : Fin 3 × Bool,
          (∑ x : Fin 3 × Bool,
            ((1 / 12 : ℝ) * g1 z x.1) * (witnessReward E0 0 (z, x) k - E0 k)) =
          (if z.2 then (1 / 6 : ℝ) else -(1 / 6 : ℝ)) := fun z ↦ by
        rw [Fintype.sum_prod_type]
        simp only [witnessReward, ↓reduceIte, add_sub_cancel_left, Fintype.sum_bool]
        have h1 : (∑ j : Fin 3, (((1 / 12 : ℝ) * g1 z j) * (if z.2 then (1 : ℝ) else -1) +
            ((1 / 12 : ℝ) * g1 z j) * (if z.2 then (1 : ℝ) else -1))) =
            (if z.2 then (1 / 6 : ℝ) else -(1 / 6 : ℝ)) * ∑ j : Fin 3, g1 z j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          cases z.2 <;> simp <;> ring
        rw [h1, (hg1_mem z).2, mul_one]
      simp_rw [hsub1]
      rw [Fintype.sum_prod_type]
      simp
    · refine hasSubgaussianMGF_rademacher (measurable_of_finite _)
        (fun ω ↦ by
          simp only [witnessReward, one_ne_zero, ↓reduceIte,
            add_sub_cancel_left]; split_ifs <;> simp) ?_
      rw [hμ_int, Fintype.sum_prod_type]
      have hsub2 : ∀ z : Fin 3 × Bool,
          (∑ x : Fin 3 × Bool,
            ((1 / 12 : ℝ) * g1 z x.1) * (witnessReward E0 1 (z, x) k - E0 k)) = 0 := fun z ↦ by
        rw [Fintype.sum_prod_type]
        simp only [witnessReward, one_ne_zero, ↓reduceIte, add_sub_cancel_left, Fintype.sum_bool]
        refine Finset.sum_eq_zero fun j _ ↦ by simp
      simp_rw [hsub2]
      simp

private theorem witness_regret_from_components
    (E0 : Fin 3 → ℝ) (hE0 : ∀ k, 0 ≤ E0 k ∧ E0 k ≤ 2)
    (alpha0 : Fin 3 → Fin 3 → ℕ)
    (halpha0 : ∀ i, alpha0 i ∈ actionSet 3 1 1 ∧
      (∀ k, (alpha0 i k : ℝ) = if i = k then 1 else 0) ∧
      (∑ j : Fin 3, (alpha0 j i : ℝ)) = 1)
    (g1 : Fin 3 × Bool → EuclideanSpace ℝ (Fin 3))
    (hg1_mem : ∀ z, g1 z ∈ hypersimplex 3 1)
    (hstep_eq : ∀ z : Fin 3 × Bool,
      let Et := ucbEstimateVec (fun _ ↦ alpha0 z.1)
        (fun τ k ↦ E0 k + (if τ = 0 then (if z.2 then 1 else -1) else 0)) 2
        (ucbConfidenceDelta 3 1 2 2) 0
      g1 z = ucbStep 1 (ucbStepSizeBeta 3 1 2 2) Et (uniformStrategy 3 1)
        (minOracleAction 2 1 Et (uniformStrategy 3 1))) :
    let Etilde : ℕ → (Fin 3 × Bool) × (Fin 3 × Bool) → Fin 3 → ℝ := fun t ω ↦
      ucbEstimateVec (fun τ ↦ witnessAction alpha0 τ ω)
        (fun τ ↦ witnessReward E0 τ ω) 2 (ucbConfidenceDelta 3 1 2 2) t
    let x : ℕ → (Fin 3 × Bool) × (Fin 3 × Bool) → Fin 3 → ℕ := fun t ω ↦
      minOracleAction 2 1 (Etilde t ω) (witnessStrategy E0 alpha0 g1 t ω)
    IsProbabilityMeasure (witnessMeasure g1) ∧
    IsUCBTrajectory 2 1 2 (ucbStepSizeBeta 3 1 2 2) Etilde (witnessStrategy E0 alpha0 g1) x
      (witnessAction alpha0) ∧
    worstCaseRegret (witnessMeasure g1) 2 1 2 E0 (witnessStrategy E0 alpha0 g1) ≤
      3 * ucbGradBoundD 3 1 2 2 * √2 + 4 * 3 * √(2 * 1 * 2 * Real.log 288) + 1 := by
  intro Etilde x
  obtain ⟨_, hprob₀, _⟩ := witness_prob_and_integral g1 hg1_mem
  have hTraj : IsUCBTrajectory 2 1 2 (ucbStepSizeBeta 3 1 2 2) Etilde
      (witnessStrategy E0 alpha0 g1) x (witnessAction alpha0) := by
    refine ⟨fun _ ↦ by simp [witnessStrategy],
      fun _ _ _ ↦ minOracleAction_mem_actionSet (by decide) (by decide) _ _,
      fun t _ ω y hy ↦ ?_, fun t _ ω ↦ ?_, fun t ht ω ↦ ?_⟩
    · rw [ucbUtility_def, ucbUtility_def]; dsimp only [x]
      rw [expectedUtility_minOracleAction (by decide) (by decide)]
      exact worstCaseUtility_le_expectedUtility _ _ hy
    · by_cases ht0 : t = 0
      · simp only [witnessAction, ht0, ↓reduceIte]; exact (halpha0 ω.1.1).1
      · simp only [witnessAction, ht0, ↓reduceIte]; exact (halpha0 ω.2.1).1
    · rcases t with _ | _ | t
      · have hEtilde0 : Etilde 0 ω = ucbEstimateVec (fun _ ↦ alpha0 ω.1.1)
            (fun τ k ↦ E0 k + (if τ = 0 then (if ω.1.2 then 1 else -1) else 0)) 2
            (ucbConfidenceDelta 3 1 2 2) 0 := by
          ext k
          simp only [Etilde, ucbEstimateVec_apply, ucbEstimate_def, empiricalMean_def,
            pullCount_def, Finset.range_zero, Finset.sum_empty]
        have hp0 : witnessStrategy E0 alpha0 g1 0 ω = uniformStrategy 3 1 := by
          simp only [witnessStrategy, ↓reduceIte]
        have hp1 : witnessStrategy E0 alpha0 g1 (0 + 1) ω = g1 ω.1 := by
          simp [witnessStrategy]
        have hx0 : x 0 ω = minOracleAction 2 1 (Etilde 0 ω) (uniformStrategy 3 1) := by
          dsimp only [x]; rw [hp0]
        rw [hp1, hp0, hx0, hEtilde0]
        simpa [Nat.cast_one] using hstep_eq ω.1
      · have hp1 : witnessStrategy E0 alpha0 g1 1 ω = g1 ω.1 := by
          simp only [witnessStrategy, one_ne_zero, ↓reduceIte]
        have hp2 : witnessStrategy E0 alpha0 g1 (1 + 1) ω =
            ucbStep 1 (ucbStepSizeBeta 3 1 2 2) (Etilde 1 ω) (g1 ω.1)
              (minOracleAction 2 1 (Etilde 1 ω) (g1 ω.1)) := by
          simp only [witnessStrategy, show (1 + 1 : ℕ) ≠ 0 by decide,
            show (1 + 1 : ℕ) ≠ 1 by decide, ↓reduceIte, Etilde]
        have hx1 : x 1 ω = minOracleAction 2 1 (Etilde 1 ω) (g1 ω.1) := by
          dsimp only [x]; rw [hp1]
        rw [hp2, hp1, hx1, Nat.cast_one]
      · exact absurd (Nat.succ_lt_succ_iff.mp (Nat.succ_lt_succ_iff.mp ht)) (Nat.not_lt_zero _)
  have hmH_le : ∀ t < 2,
      witnessHistory t ≤ (inferInstance : MeasurableSpace ((Fin 3 × Bool) × (Fin 3 × Bool))) :=
    fun t _ ↦ by
      dsimp only [witnessHistory]; split_ifs
      · exact bot_le
      · exact measurable_fst.comap_le
  have hα_hist : ∀ t < 2, ∀ τ < t, ∀ k : Fin 3,
      Measurable[witnessHistory t]
        (fun ω : (Fin 3 × Bool) × (Fin 3 × Bool) ↦ witnessAction alpha0 τ ω k) := by
    intro t ht τ hτ k
    obtain rfl : t = 1 := by omega
    obtain rfl : τ = 0 := by omega
    simp only [witnessAction, ↓reduceIte]
    exact (measurable_of_finite (fun z : Fin 3 × Bool ↦ alpha0 z.1 k)).comp
      (Measurable.of_comap_le le_rfl)
  have hlog288 : (2 : ℝ) ≤ √(2 * Real.log (2 * ((3 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) * 2 *
      ((2 : ℕ) : ℝ) ^ 3 * (((2 : ℕ) : ℝ) + 1))) := by
    rw [show 2 * ((3 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) * 2 * ((2 : ℕ) : ℝ) ^ 3 *
      (((2 : ℕ) : ℝ) + 1) = 288 by norm_num, Real.le_sqrt (by norm_num) (mul_nonneg zero_le_two
      (Real.log_pos (by norm_num : (1 : ℝ) < 288)).le)]
    have hlog2 : (2 : ℝ) < Real.log 288 := by
      rw [← Real.log_exp 2]
      refine Real.log_lt_log (Real.exp_pos 2) ?_
      rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      have hexp1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have hexp0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
      nlinarith
    linarith
  obtain ⟨hW_indep, hW_subG⟩ := witness_indep_and_subG E0 alpha0 g1 hg1_mem
  have hp_cond := witness_condExp E0 alpha0 halpha0 g1 hg1_mem
  have hreg := worstCaseRegret_ucb_le_of_timeIndep (n := 3) (m := 2) (r := 1) (T := 2)
    (Ω := (Fin 3 × Bool) × (Fin 3 × Bool)) (μ := witnessMeasure g1) (mH := witnessHistory)
    (hm := by decide) (hr_pos := by decide) (hr_le := by decide) (hT := by decide)
    (C := 2) (hC := by norm_num) (hmH := hmH_le) (E := E0) (hE := hE0)
    (hT_delta := by norm_num) (hT_log := hlog288)
    (hα_meas := fun _ _ _ ↦ measurable_of_finite _) (hα_hist := hα_hist)
    (hW_meas := fun _ _ _ ↦ measurable_of_finite _) (hW_indep := hW_indep)
    (hW_subG := hW_subG) (hp_cond := hp_cond) (hTraj := hTraj)
  refine ⟨hprob₀, hTraj, hreg.trans_eq ?_⟩
  have h288 : (2 : ℝ) * ((3 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) * 2 * ((2 : ℕ) : ℝ) ^ 3 *
      (((2 : ℕ) : ℝ) + 1) = 288 := by norm_num
  rw [h288]
  norm_num

/-- Concrete $T = 2, n = 3, m = 2, r = 1$ stochastic online UCB witness with **non-constant
independent Rademacher $\pm 1$ reward noise** across slots $t = 0, 1$ and non-trivial UCB
trajectory updates, directly instantiating `worstCaseRegret_ucb_le_of_timeIndep` without any
pull-indexed noise table. -/
theorem threeResource_twoPlayer_online_ucb_stochastic_witness :
    let E0 : Fin 3 → ℝ := ![2, 4 / 3, 2 / 3]
    let alpha0 : Fin 3 → Fin 3 → ℕ := fun i k ↦ if k = i then 1 else 0
    let g1 : Fin 3 × Bool → EuclideanSpace ℝ (Fin 3) := fun z ↦
      let Et := ucbEstimateVec (fun _ ↦ alpha0 z.1)
        (fun τ k ↦ E0 k + (if τ = 0 then (if z.2 then 1 else -1) else 0)) 2
        (ucbConfidenceDelta 3 1 2 2) 0
      ucbStep 1 (ucbStepSizeBeta 3 1 2 2) Et (uniformStrategy 3 1)
        (minOracleAction 2 1 Et (uniformStrategy 3 1))
    let μ₀ : Measure ((Fin 3 × Bool) × (Fin 3 × Bool)) :=
      Finset.univ.sum fun ω : (Fin 3 × Bool) × (Fin 3 × Bool) ↦
        ENNReal.ofReal ((1 / 12 : ℝ) * g1 ω.1 ω.2.1) • Measure.dirac ω
    let W : ℕ → (Fin 3 × Bool) × (Fin 3 × Bool) → Fin 3 → ℝ := fun t ω k ↦
      E0 k + (if t = 0 then (if ω.1.2 then 1 else -1) else (if ω.2.2 then 1 else -1))
    let α : ℕ → (Fin 3 × Bool) × (Fin 3 × Bool) → Fin 3 → ℕ := fun t ω ↦
      if t = 0 then alpha0 ω.1.1 else alpha0 ω.2.1
    let Etilde : ℕ → (Fin 3 × Bool) × (Fin 3 × Bool) → Fin 3 → ℝ := fun t ω ↦
      ucbEstimateVec (fun τ ↦ α τ ω) (fun τ ↦ W τ ω) 2 (ucbConfidenceDelta 3 1 2 2) t
    let p : ℕ → (Fin 3 × Bool) × (Fin 3 × Bool) → EuclideanSpace ℝ (Fin 3) := fun t ω ↦
      if t = 0 then uniformStrategy 3 1
      else if t = 1 then g1 ω.1
      else
        let E1 := ucbEstimateVec (fun τ ↦ α τ ω) (fun τ ↦ W τ ω) 2
          (ucbConfidenceDelta 3 1 2 2) 1
        ucbStep 1 (ucbStepSizeBeta 3 1 2 2) E1 (g1 ω.1) (minOracleAction 2 1 E1 (g1 ω.1))
    let x : ℕ → (Fin 3 × Bool) × (Fin 3 × Bool) → Fin 3 → ℕ := fun t ω ↦
      minOracleAction 2 1 (Etilde t ω) (p t ω)
    IsProbabilityMeasure μ₀ ∧
    IsUCBTrajectory 2 1 2 (ucbStepSizeBeta 3 1 2 2) Etilde p x α ∧
    worstCaseRegret μ₀ 2 1 2 E0 p ≤
      3 * ucbGradBoundD 3 1 2 2 * √2 + 4 * 3 * √(2 * 1 * 2 * Real.log 288) + 1 := by
  intro E0 alpha0 g1
  have hE0 : ∀ k, 0 ≤ E0 k ∧ E0 k ≤ 2 := fun k ↦ by fin_cases k <;> simp [E0] <;> norm_num
  have halpha0 : ∀ i, alpha0 i ∈ actionSet 3 1 1 ∧
      (∀ k, (alpha0 i k : ℝ) = if i = k then 1 else 0) ∧
      (∑ j : Fin 3, (alpha0 j i : ℝ)) = 1 := fun i ↦ by
    refine ⟨⟨fun k ↦ by dsimp only [alpha0]; split_ifs <;> omega, ?_⟩,
      fun k ↦ by dsimp only [alpha0]; by_cases hik : i = k <;> simp [hik, eq_comm], ?_⟩
    · fin_cases i <;> decide
    · fin_cases i <;> simp [alpha0]
  have hg1_mem : ∀ z, g1 z ∈ hypersimplex 3 1 := fun z ↦ by
    have hstep := ucbStep_mem_hypersimplex (n := 3) (r := 1) (by decide) (by decide)
      (ucbStepSizeBeta 3 1 2 2)
      (ucbEstimateVec (fun _ ↦ alpha0 z.1)
        (fun τ k ↦ E0 k + (if τ = 0 then (if z.2 then 1 else -1) else 0)) 2
        (ucbConfidenceDelta 3 1 2 2) 0)
      (uniformStrategy 3 1)
      (minOracleAction 2 1
        (ucbEstimateVec (fun _ ↦ alpha0 z.1)
          (fun τ k ↦ E0 k + (if τ = 0 then (if z.2 then 1 else -1) else 0)) 2
          (ucbConfidenceDelta 3 1 2 2) 0)
        (uniformStrategy 3 1))
    simpa [g1] using hstep
  exact witness_regret_from_components E0 hE0 alpha0 halpha0 g1 hg1_mem (fun _ ↦ rfl)

end Papers.arxiv_2402_05300
end

