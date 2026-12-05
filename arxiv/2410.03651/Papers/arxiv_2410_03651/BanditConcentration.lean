module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Changxiao Cai and Jiacheng Zhang, "Minimax-optimal trust-aware multi-armed bandits",
arXiv:2410.03651 (v1), https://arxiv.org/abs/2410.03651. Original paper copyright (c) 2024
Changxiao Cai and Jiacheng Zhang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2410_03651.BanditFiltration

import PaperLib.Probability.Martingale.Concentration

/-!
# Trajectory Martingale and Hoeffding–Ville Concentration Bounds

This module specializes Freedman's inequality (`ConcentrationLemmas.lean`) and Ville's maximal
inequality (`PaperLib.Probability.Martingale.Concentration`) to the canonical trajectory law
`banditTrajMeasure E pol H` and history filtration `trajFiltration K H` of Changxiao Cai and
Jiacheng Zhang, *"Minimax-optimal trust-aware multi-armed bandits"* (`arXiv:2410.03651v1`):

1. **General `trajFiltration` bounded-increment martingales**:
   `Papers.arxiv_2410_03651.trajSum` and its martingale / quadratic variation lemmas build
   martingales directly from `StronglyMeasurable[trajFiltration K H (s + 1)]` zero-conditional-mean
   increments.
2. **Compliance martingales (`proof-lb.tex`, `proof-ub.tex`)**:
   - `Papers.arxiv_2410_03651.prob_weighted_compliance_sub_trust_gt_and_sum_le`: general
     predictably weighted $(\chi_h - t_h)$ Freedman concentration (covering both signs, Stage 1
     block indicators, and full-horizon unweighted sums).
   - `Papers.arxiv_2410_03651.prob_sum_complianceBit_sub_trust_gt_and_sum_trust_le`: unweighted
     $\sum_{j=1}^i (\chi_j - t_j)$ upper tail intersected with $\{\sum_{j=1}^i t_j \le v\}$
     (`proof-lb.tex:371, 382`).
   - `Papers.arxiv_2410_03651.prob_stage2_compliance_lower_tail` (`proof-ub.tex:299–302`):
     Stage 2 lower tail of $\sum_{h=H_0+1}^n \chi_h \mathds{1}\{a^{\mathsf{pm}}_h = k\}$ relative to
     $\sum_{h=H_0+1}^n t_h \mathds{1}\{a^{\mathsf{pm}}_h = k\}$.
3. **Noncompliance own-policy and recommendation-probability martingales (`proof-lb.tex`)**:
   - `Papers.arxiv_2410_03651.prob_sum_ownPolicy_one_sub_trust_sub_noncompliance_gt`: lower tail
     for $\sum_{j=1}^n \mathds{1}\{a^{\mathsf{own}}_j = k\}(1 - \chi_j)$ (`proof-lb.tex:372, 387`).
   - `Papers.arxiv_2410_03651.prob_sum_indicator_trajPm_sub_condProb_gt`: upper tail for
     $\sum_{j=1}^n (\mathds{1}\{a^{\mathsf{pm}}_j = k\} - \mathbb{P}(a^{\mathsf{pm}}_j = k \mid
     \mathcal{F}_{j-1}))$ (`proof-lb.tex:191–192`).
4. **Ville–Hoeffding simultaneous reward concentration (`proof-lb.tex:410`, `proof-ub.tex:337`)**:
   - `Papers.arxiv_2410_03651.rewardDevSum` and `Papers.arxiv_2410_03651.pullCountIco`.
   - `Papers.arxiv_2410_03651.prob_exists_rewardDevSum_gt_le`,
     `Papers.arxiv_2410_03651.prob_exists_neg_rewardDevSum_gt_le`,
     `Papers.arxiv_2410_03651.prob_exists_abs_rewardDevSum_gt_le`: anytime-valid / simultaneous
     empirical reward concentration over all steps $n \in [s_0, H]$ and arms $a \in [K]$.

## Main declarations

* `Papers.arxiv_2410_03651.prob_weighted_compliance_sub_trust_gt_and_sum_le_exp`,
  `Papers.arxiv_2410_03651.prob_det_weighted_compliance_sum_gt_and_sum_le_exp`,
  `Papers.arxiv_2410_03651.prob_weighted_compliance_sub_trust_gt_and_sum_le`,
  `Papers.arxiv_2410_03651.prob_det_weighted_compliance_sum_gt_and_sum_le`,
  `Papers.arxiv_2410_03651.prob_sum_complianceBit_sub_trust_gt_and_sum_trust_le`,
  `Papers.arxiv_2410_03651.prob_stage2_compliance_lower_tail`:
  Freedman concentration inequalities for compliance sequences.
* `Papers.arxiv_2410_03651.trajCondProbPm`,
  `Papers.arxiv_2410_03651.prob_sum_ownPolicy_one_sub_trust_sub_noncompliance_gt`,
  `Papers.arxiv_2410_03651.prob_sum_indicator_trajPm_sub_condProb_gt`: Freedman concentration
  inequalities for own-policy noncompliance and policy-maker recommendation indicators.
* `Papers.arxiv_2410_03651.rewardDevSum`, `Papers.arxiv_2410_03651.pullCountIco`,
  `Papers.arxiv_2410_03651.prob_exists_rewardDevSum_gt_le`,
  `Papers.arxiv_2410_03651.prob_exists_neg_rewardDevSum_gt_le`,
  `Papers.arxiv_2410_03651.prob_exists_abs_rewardDevSum_gt_le`: simultaneous Hoeffding–Ville
  reward deviation bounds.

## Source correspondence

* Recommendation indicator Freedman bound Eq. (22) (`\label{equ1}`, `proof-lb.tex:182–193`):
  `Papers.arxiv_2410_03651.prob_sum_indicator_trajPm_sub_condProb_gt`.
* Compliance and own-policy Freedman bounds Eqs. (32)–(33) (`\label{equ4}`,
  `proof-lb.tex:370–389`):
  `Papers.arxiv_2410_03651.prob_sum_complianceBit_sub_trust_gt_and_sum_trust_le`,
  `Papers.arxiv_2410_03651.prob_sum_ownPolicy_one_sub_trust_sub_noncompliance_gt`.
* Stage 1 and Stage 2 compliance concentration (`proof-ub.tex:53, 68, 120, 184, 299–302`):
  `Papers.arxiv_2410_03651.prob_det_weighted_compliance_sum_gt_and_sum_le_exp`,
  `Papers.arxiv_2410_03651.prob_det_weighted_compliance_sum_gt_and_sum_le`,
  `Papers.arxiv_2410_03651.prob_stage2_compliance_lower_tail`.
* Simultaneous reward deviation event Eq. (36) (`\label{eq:event-tarc}`, `proof-ub.tex:337, 382`)
  and Theorem 1 reward concentration (`proof-lb.tex:410`):
  `Papers.arxiv_2410_03651.prob_exists_rewardDevSum_gt_le`,
  `Papers.arxiv_2410_03651.prob_exists_abs_rewardDevSum_gt_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2410_03651

/-! ### General martingale construction on `trajFiltration K H` -/

section TrajectoryMartingale

variable {K : ℕ}

private def trajTrunc (H : ℕ) (d : ℕ → BanditHist K H → ℝ) (s : ℕ) (ω : BanditHist K H) :
    ℝ :=
  if s < H then d s ω else 0

private def trajSum (H : ℕ) (d : ℕ → BanditHist K H → ℝ) (n : ℕ) (ω : BanditHist K H) : ℝ :=
  ∑ s ∈ Finset.range n, trajTrunc H d s ω

private lemma trajSum_zero (H : ℕ) (d : ℕ → BanditHist K H → ℝ) :
    trajSum H d 0 = 0 := by
  ext ω
  simp [trajSum]

private lemma trajSum_eq_sum_range_of_le {H : ℕ} (d : ℕ → BanditHist K H → ℝ) {n : ℕ}
    (hn : n ≤ H) (ω : BanditHist K H) :
    trajSum H d n ω = ∑ s ∈ Finset.range n, d s ω := by
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsH : s < H := lt_of_lt_of_le (Finset.mem_range.mp hs) hn
  simp [trajTrunc, hsH]

private lemma trajSum_sub_prev (H : ℕ) (d : ℕ → BanditHist K H → ℝ) (k : ℕ)
    (ω : BanditHist K H) :
    trajSum H d (k + 1) ω - trajSum H d k ω = trajTrunc H d k ω := by
  simp [trajSum, Finset.sum_range_succ]

variable [NeZero K]

private lemma trajMartingale_of_condExp_zero (E : TrustAwareBanditEnv K)
    (pol : AdmissiblePolicy K) (H : ℕ) (d : ℕ → BanditHist K H → ℝ)
    (hd_meas : ∀ s < H, StronglyMeasurable[trajFiltration K H (s + 1)] (d s))
    {R : ℝ} (hR0 : 0 ≤ R)
    (hd_bdd : ∀ s < H, ∀ᵐ ω ∂(banditTrajMeasure E pol H), |d s ω| ≤ R)
    (hd_zero : ∀ s < H,
      (banditTrajMeasure E pol H)[d s | trajFiltration K H s] =ᵐ[banditTrajMeasure E pol H] 0) :
    MeasureTheory.Martingale (trajSum H d) (trajFiltration K H) (banditTrajMeasure E pol H) ∧
      ∀ k, ∀ᵐ ω ∂(banditTrajMeasure E pol H),
        |trajSum H d (k + 1) ω - trajSum H d k ω| ≤ R := by
  let μ := banditTrajMeasure E pol H
  let ℱ := trajFiltration K H
  have htrunc_meas : ∀ s : ℕ, StronglyMeasurable[ℱ (s + 1)] (trajTrunc H d s) := fun s ↦ by
    by_cases hs : s < H
    · have heq : trajTrunc H d s = d s := by funext ω; simp [trajTrunc, hs]
      rw [heq]
      exact hd_meas s hs
    · have heq : trajTrunc H d s = 0 := by funext ω; simp [trajTrunc, hs]
      rw [heq]
      exact stronglyMeasurable_zero
  have htrunc_bdd : ∀ s : ℕ, ∀ᵐ ω ∂μ, |trajTrunc H d s ω| ≤ R := fun s ↦ by
    by_cases hs : s < H
    · filter_upwards [hd_bdd s hs] with ω hω
      simpa [trajTrunc, hs] using hω
    · filter_upwards with ω
      simpa [trajTrunc, hs] using hR0
  have htrunc_int : ∀ s : ℕ, Integrable (trajTrunc H d s) μ := fun s ↦ by
    refine Integrable.of_bound
      ((htrunc_meas s).mono (ℱ.le (s + 1))).aestronglyMeasurable R ?_
    filter_upwards [htrunc_bdd s] with ω hω
    simpa only [Real.norm_eq_abs] using hω
  have hadp : StronglyAdapted ℱ (trajSum H d) := fun n ↦ by
    have heq : trajSum H d n = ∑ s ∈ Finset.range n, trajTrunc H d s := by
      ext ω; simp [trajSum]
    rw [heq]
    refine Finset.stronglyMeasurable_sum _ fun s hs ↦ ?_
    exact (htrunc_meas s).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hs)))
  have hint : ∀ n : ℕ, Integrable (trajSum H d n) μ := fun n ↦ by
    have heq : trajSum H d n = ∑ s ∈ Finset.range n, trajTrunc H d s := by
      ext ω; simp [trajSum]
    rw [heq]
    exact integrable_finsetSum' _ fun s _ ↦ htrunc_int s
  have hmg : MeasureTheory.Martingale (trajSum H d) ℱ μ := by
    refine martingale_nat hadp hint fun k ↦ ?_
    have hsucc : trajSum H d (k + 1) = trajSum H d k + trajTrunc H d k := by
      ext ω; simp [trajSum, Finset.sum_range_succ]
    rw [hsucc]
    have hadd := condExp_add (hint k) (htrunc_int k) (ℱ k)
    have hMk : μ[trajSum H d k | ℱ k] = trajSum H d k :=
      condExp_of_stronglyMeasurable (ℱ.le k) (hadp k) (hint k)
    have hdk : μ[trajTrunc H d k | ℱ k] =ᵐ[μ] 0 := by
      by_cases hk : k < H
      · have heq : trajTrunc H d k = d k := by funext ω; simp [trajTrunc, hk]
        rw [heq]
        exact hd_zero k hk
      · have heq : trajTrunc H d k = 0 := by funext ω; simp [trajTrunc, hk]
        rw [heq, condExp_zero]
    filter_upwards [hadd, hdk] with ω hω h0
    rw [hω, Pi.add_apply, hMk, h0, Pi.zero_apply, add_zero]
  refine ⟨hmg, fun k ↦ ?_⟩
  filter_upwards [htrunc_bdd k] with ω hω
  simpa only [trajSum_sub_prev] using hω

private lemma ae_predictableQuadVariation_trajSum_le (E : TrustAwareBanditEnv K)
    (pol : AdmissiblePolicy K) {H : ℕ} (d : ℕ → BanditHist K H → ℝ)
    (v : ℕ → BanditHist K H → ℝ)
    (hv_le : ∀ s < H,
      (banditTrajMeasure E pol H)[fun ω ↦ (d s ω) ^ 2 | trajFiltration K H s]
        ≤ᵐ[banditTrajMeasure E pol H] v s)
    {n : ℕ} (hn : n ≤ H) :
    ∀ᵐ ω ∂(banditTrajMeasure E pol H),
      predictableQuadVariation (trajSum H d) (trajFiltration K H)
        (banditTrajMeasure E pol H) n ω ≤ ∑ s ∈ Finset.range n, v s ω := by
  let μ := banditTrajMeasure E pol H
  let ℱ := trajFiltration K H
  have hstep : ∀ s ∈ Finset.range n,
      μ[fun ω' ↦ ‖trajSum H d (s + 1) ω' - trajSum H d s ω'‖ ^ 2 | ℱ s] ≤ᵐ[μ] v s := by
    intro s hs
    have hsH : s < H := lt_of_lt_of_le (Finset.mem_range.mp hs) hn
    have heq : (fun ω' ↦ ‖trajSum H d (s + 1) ω' - trajSum H d s ω'‖ ^ 2) =
        fun ω' ↦ (d s ω') ^ 2 := by
      funext ω'
      rw [trajSum_sub_prev, Real.norm_eq_abs, sq_abs]
      simp [trajTrunc, hsH]
    rw [heq]
    exact hv_le s hsH
  have hall : ∀ᵐ ω ∂μ, ∀ s ∈ Finset.range n,
      μ[fun ω' ↦ ‖trajSum H d (s + 1) ω' - trajSum H d s ω'‖ ^ 2 | ℱ s] ω ≤ v s ω :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr hstep
  filter_upwards [hall] with ω hω
  rw [predictableQuadVariation_def]
  exact Finset.sum_le_sum hω

end TrajectoryMartingale

/-! ### Freedman concentration for compliance, own-policy, and recommendation indicators -/

section ComplianceAndActionConcentration

variable {K : ℕ} [NeZero K]

private lemma complianceBit_sub_trajTrust_abs_le_one (E : TrustAwareBanditEnv K) (H h : ℕ)
    (ω : BanditHist K H) :
    |complianceBit (trajChi H h ω) - trajTrust E H h ω| ≤ 1 := by
  have hchi := complianceBit_mem_Icc (trajChi H h ω)
  have ht : trajTrust E H h ω ∈ Set.Icc (0 : ℝ) 1 := by
    rw [trajTrust_def]
    exact trustLevel_mem_Icc E.trustSet (fun j ↦ trajPm H j ω) h
  exact abs_le.mpr ⟨by linarith [hchi.1, ht.2], by linarith [hchi.2, ht.1]⟩

/-- **Exponential Freedman tail bound for weighted compliance sums (`proof-ub.tex:53, 68, 120,
184`)**: for any predictable process `w` bounded by `|w s ω| ≤ 1` (`w s` is
$\mathcal{F}_s$-measurable), horizon `n ≤ H`, threshold `τ ≥ 0`, and variance bound `v > 0`,
$$\mathbb{P}\Big(\exists i \in [1, n],\;
\sum_{s=0}^{i-1} w_s(\chi_{s+1} - t_{s+1}) > \tau
\;\wedge\; \sum_{s=0}^{n-1} w_s^2\, t_{s+1}(1 - t_{s+1}) \le v\Big) \le
\exp\Big(-\frac{\tau^2}{2(v + \tau / 3)}\Big).$$ -/
theorem prob_weighted_compliance_sub_trust_gt_and_sum_le_exp (E : TrustAwareBanditEnv K)
    (pol : AdmissiblePolicy K) {H : ℕ} (w : ℕ → BanditHist K H → ℝ)
    (hw_meas : ∀ s < H, StronglyMeasurable[trajFiltration K H s] (w s))
    (hw_bdd : ∀ s < H, ∀ ω, |w s ω| ≤ 1)
    {n : ℕ} (hn : n ≤ H) {τ v : ℝ} (hτ : 0 ≤ τ) (hv : 0 < v) :
    (banditTrajMeasure E pol H).real {ω |
        (∃ i ∈ Finset.Icc 1 n,
          τ < ∑ s ∈ Finset.range i,
            w s ω * (complianceBit (trajChi H (s + 1) ω) - trajTrust E H (s + 1) ω)) ∧
        ∑ s ∈ Finset.range n,
          (w s ω) ^ 2 * (trajTrust E H (s + 1) ω * (1 - trajTrust E H (s + 1) ω)) ≤ v} ≤
      Real.exp (-τ ^ 2 / (2 * (v + τ / 3))) := by
  let μ := banditTrajMeasure E pol H
  let ℱ := trajFiltration K H
  let d : ℕ → BanditHist K H → ℝ := fun s ω ↦
    w s ω * (complianceBit (trajChi H (s + 1) ω) - trajTrust E H (s + 1) ω)
  have hd_meas : ∀ s < H, StronglyMeasurable[ℱ (s + 1)] (d s) := fun s hs ↦ by
    have hw1 : StronglyMeasurable[ℱ (s + 1)] (w s) :=
      (hw_meas s hs).mono (ℱ.mono (Nat.le_succ s))
    have hchi : StronglyMeasurable[ℱ (s + 1)] (fun ω ↦ complianceBit (trajChi H (s + 1) ω)) :=
      ((measurable_of_finite complianceBit).comp
        (measurable_trajFiltration_trajChi (le_refl (s + 1)))).stronglyMeasurable
    have ht : StronglyMeasurable[ℱ (s + 1)] (trajTrust E H (s + 1)) :=
      stronglyMeasurable_trajFiltration_trajTrust E (Nat.le_succ (s + 1))
    exact hw1.mul (hchi.sub ht)
  have hd_bdd : ∀ s < H, ∀ᵐ ω ∂μ, |d s ω| ≤ 1 := fun s hs ↦ ae_of_all _ fun ω ↦ by
    dsimp only [d]
    rw [abs_mul]
    exact (mul_le_mul (hw_bdd s hs ω) (complianceBit_sub_trajTrust_abs_le_one E H (s + 1) ω)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hchi_bdd : ∀ s < H, Integrable
      (fun ω ↦ complianceBit (trajChi H (s + 1) ω) - trajTrust E H (s + 1) ω) μ := fun s _ ↦ by
    have hm : Measurable
        (fun ω : BanditHist K H ↦ complianceBit (trajChi H (s + 1) ω) - trajTrust E H (s + 1) ω) :=
      ((measurable_of_finite complianceBit).comp (measurable_trajChi H (s + 1))).sub
        (measurable_trajTrust E H (s + 1))
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact complianceBit_sub_trajTrust_abs_le_one E H (s + 1) ω
  have hd_int : ∀ s < H, Integrable (d s) μ := fun s hs ↦ by
    refine Integrable.of_bound ((hd_meas s hs).mono (ℱ.le (s + 1))).aestronglyMeasurable 1 ?_
    filter_upwards [hd_bdd s hs] with ω hω
    simpa only [Real.norm_eq_abs] using hω
  have hd_zero : ∀ s < H, μ[d s | ℱ s] =ᵐ[μ] 0 := fun s hs ↦ by
    have hdmul : w s * (fun ω ↦ complianceBit (trajChi H (s + 1) ω) - trajTrust E H (s + 1) ω) =
        d s := rfl
    have hpull := condExp_mul_of_stronglyMeasurable_left (hw_meas s hs) (hdmul ▸ hd_int s hs)
      (hchi_bdd s hs)
    have h0 := condExp_chi_sub_trust_ae_eq E pol hs
    filter_upwards [hpull, h0] with ω hp h0ω
    change μ[w s * (fun ω ↦ complianceBit (trajChi H (s + 1) ω) - trajTrust E H (s + 1) ω) |
      ℱ s] ω = 0
    rw [hp, Pi.mul_apply, h0ω, Pi.zero_apply, mul_zero]
  obtain ⟨hmg, hinc⟩ := trajMartingale_of_condExp_zero E pol H d hd_meas zero_le_one hd_bdd hd_zero
  have hv_le : ∀ s < H, μ[fun ω ↦ (d s ω) ^ 2 | ℱ s] ≤ᵐ[μ] fun ω ↦
      (w s ω) ^ 2 * (trajTrust E H (s + 1) ω * (1 - trajTrust E H (s + 1) ω)) := fun s hs ↦ by
    have hfun : (fun ω ↦ (d s ω) ^ 2) =
        (fun ω ↦ (w s ω) ^ 2) *
          fun ω ↦ (complianceBit (trajChi H (s + 1) ω) - trajTrust E H (s + 1) ω) ^ 2 := by
      ext ω; dsimp only [d, Pi.mul_apply]; ring
    have hw2_meas : StronglyMeasurable[ℱ s] (fun ω ↦ (w s ω) ^ 2) := (hw_meas s hs).pow 2
    have hsq_int : Integrable
        (fun ω ↦ (complianceBit (trajChi H (s + 1) ω) - trajTrust E H (s + 1) ω) ^ 2) μ := by
      have hm : Measurable (fun ω : BanditHist K H ↦
          (complianceBit (trajChi H (s + 1) ω) - trajTrust E H (s + 1) ω) ^ 2) :=
        (((measurable_of_finite complianceBit).comp (measurable_trajChi H (s + 1))).sub
          (measurable_trajTrust E H (s + 1))).pow_const 2
      refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 := complianceBit_sub_trajTrust_abs_le_one E H (s + 1) ω
      nlinarith [abs_le.mp h1]
    have hd2_int : Integrable (fun ω ↦ (d s ω) ^ 2) μ := by
      refine Integrable.of_bound (((hd_meas s hs).pow 2).mono (ℱ.le (s + 1))).aestronglyMeasurable
        1 ?_
      filter_upwards [hd_bdd s hs] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [abs_le.mp hω]
    have hpull := condExp_mul_of_stronglyMeasurable_left hw2_meas (hfun ▸ hd2_int) hsq_int
    have hvar := condExp_sq_chi_sub_trust_ae_eq E pol hs
    filter_upwards [hpull, hvar] with ω hp hvω
    rw [hfun, hp, Pi.mul_apply, hvω]
  have hqv := ae_predictableQuadVariation_trajSum_le E pol d
    (fun s ω ↦ (w s ω) ^ 2 * (trajTrust E H (s + 1) ω * (1 - trajTrust E H (s + 1) ω)))
    hv_le hn
  have hfr := Martingale.freedman_max_gt_and_quadVar_le_exp hmg
    (ae_of_all _ fun _ ↦ by simp [trajSum_zero]) zero_le_one hinc n hτ hv
  have hae_sub :
      ({ω | (∃ i ∈ Finset.Icc 1 n,
          τ < ∑ s ∈ Finset.range i,
            w s ω * (complianceBit (trajChi H (s + 1) ω) - trajTrust E H (s + 1) ω)) ∧
          ∑ s ∈ Finset.range n,
            (w s ω) ^ 2 * (trajTrust E H (s + 1) ω * (1 - trajTrust E H (s + 1) ω)) ≤ v} :
        Set (BanditHist K H)) ≤ᵐ[μ]
        {ω | (∃ i ∈ Finset.Icc 1 n, τ < trajSum H d i ω) ∧
          predictableQuadVariation (trajSum H d) ℱ μ n ω ≤ v} := by
    filter_upwards [hqv] with ω hqvω ⟨⟨i, hi, hlt⟩, hvω⟩
    have hiH : i ≤ H := (Finset.mem_Icc.mp hi).2.trans hn
    refine ⟨⟨i, hi, ?_⟩, hqvω.trans hvω⟩
    rwa [trajSum_eq_sum_range_of_le d hiH]
  exact (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hae_sub)).trans
    (hfr.trans_eq (by rw [one_mul]))

/-- Deterministic bounded-weight exponential Freedman compliance bound at horizon `n ≤ H`
(`proof-ub.tex:53, 68, 120, 184`). -/
theorem prob_det_weighted_compliance_sum_gt_and_sum_le_exp (E : TrustAwareBanditEnv K)
    (pol : AdmissiblePolicy K) {H : ℕ} (c : ℕ → ℝ) (hc : ∀ s < H, |c s| ≤ 1)
    {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ H) {τ v : ℝ} (hτ : 0 ≤ τ) (hv : 0 < v) :
    (banditTrajMeasure E pol H).real {ω |
        τ < ∑ s ∈ Finset.range n,
          c s * (complianceBit (trajChi H (s + 1) ω) - trajTrust E H (s + 1) ω) ∧
        ∑ s ∈ Finset.range n,
          (c s) ^ 2 * (trajTrust E H (s + 1) ω * (1 - trajTrust E H (s + 1) ω)) ≤ v} ≤
      Real.exp (-τ ^ 2 / (2 * (v + τ / 3))) := by
  let μ := banditTrajMeasure E pol H
  have hsub :
      {ω | τ < ∑ s ∈ Finset.range n,
          c s * (complianceBit (trajChi H (s + 1) ω) - trajTrust E H (s + 1) ω) ∧
        ∑ s ∈ Finset.range n,
          (c s) ^ 2 * (trajTrust E H (s + 1) ω * (1 - trajTrust E H (s + 1) ω)) ≤ v} ⊆
      {ω | (∃ i ∈ Finset.Icc 1 n,
          τ < ∑ s ∈ Finset.range i,
            c s * (complianceBit (trajChi H (s + 1) ω) - trajTrust E H (s + 1) ω)) ∧
        ∑ s ∈ Finset.range n,
          (c s) ^ 2 * (trajTrust E H (s + 1) ω * (1 - trajTrust E H (s + 1) ω)) ≤ v} := by
    rintro ω ⟨hlt, hvω⟩
    exact ⟨⟨n, Finset.mem_Icc.mpr ⟨hn1, le_rfl⟩, hlt⟩, hvω⟩
  exact (measureReal_mono hsub (measure_ne_top μ _)).trans
    (prob_weighted_compliance_sub_trust_gt_and_sum_le_exp E pol (fun s _ ↦ c s)
      (fun _ _ ↦ stronglyMeasurable_const) (fun s hs _ ↦ hc s hs) hn hτ hv)

/-- **Weighted compliance Freedman concentration (`proof-lb.tex`, `proof-ub.tex`)**: for any
predictable process `w` bounded by `|w s ω| ≤ 1` (`w s` is $\mathcal{F}_s$-measurable), horizon
`n ≤ H`, variance threshold `v > 0`, and quantile `δ ∈ (0, 1)`,
$$\mathbb{P}\Big(\exists i \in [1, n],\;
\sum_{s=0}^{i-1} w_s(\chi_{s+1} - t_{s+1}) > \max\{3\log(1/\delta), \sqrt{3 v \log(1/\delta)}\}
\;\wedge\; \sum_{s=0}^{n-1} w_s^2\, t_{s+1}(1 - t_{s+1}) \le v\Big) \le \delta.$$ -/
theorem prob_weighted_compliance_sub_trust_gt_and_sum_le (E : TrustAwareBanditEnv K)
    (pol : AdmissiblePolicy K) {H : ℕ} (w : ℕ → BanditHist K H → ℝ)
    (hw_meas : ∀ s < H, StronglyMeasurable[trajFiltration K H s] (w s))
    (hw_bdd : ∀ s < H, ∀ ω, |w s ω| ≤ 1)
    {n : ℕ} (hn : n ≤ H) {v δ : ℝ} (hv : 0 < v) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    (banditTrajMeasure E pol H).real {ω |
        (∃ i ∈ Finset.Icc 1 n,
          max (3 * Real.log (1 / δ)) (√(3 * v * Real.log (1 / δ))) <
            ∑ s ∈ Finset.range i,
              w s ω * (complianceBit (trajChi H (s + 1) ω) - trajTrust E H (s + 1) ω)) ∧
        ∑ s ∈ Finset.range n,
          (w s ω) ^ 2 * (trajTrust E H (s + 1) ω * (1 - trajTrust E H (s + 1) ω)) ≤ v} ≤ δ := by
  have hτ : 0 ≤ max (3 * Real.log (1 / δ)) (√(3 * v * Real.log (1 / δ))) :=
    (Real.sqrt_nonneg _).trans (le_max_right _ _)
  have hexp := prob_weighted_compliance_sub_trust_gt_and_sum_le_exp E pol w hw_meas hw_bdd hn hτ hv
  have hle :
      max (3 * (1 : ℝ) * Real.log (1 / δ)) (√(3 * v * Real.log (1 / δ))) ≤
        max (3 * Real.log (1 / δ)) (√(3 * v * Real.log (1 / δ))) := by
    rw [mul_one]
  exact hexp.trans (by
    simpa only [one_mul] using freedman_exp_le_delta zero_le_one hv hδ.1 hδ.2 hle)

/-- Deterministic bounded-weight compliance concentration at a single horizon `n ≤ H`
(`proof-ub.tex:53, 68, 120, 184`). -/
theorem prob_det_weighted_compliance_sum_gt_and_sum_le (E : TrustAwareBanditEnv K)
    (pol : AdmissiblePolicy K) {H : ℕ} (c : ℕ → ℝ) (hc : ∀ s < H, |c s| ≤ 1)
    {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ H) {v δ : ℝ} (hv : 0 < v)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    (banditTrajMeasure E pol H).real {ω |
        max (3 * Real.log (1 / δ)) (√(3 * v * Real.log (1 / δ))) <
          ∑ s ∈ Finset.range n,
            c s * (complianceBit (trajChi H (s + 1) ω) - trajTrust E H (s + 1) ω) ∧
        ∑ s ∈ Finset.range n,
          (c s) ^ 2 * (trajTrust E H (s + 1) ω * (1 - trajTrust E H (s + 1) ω)) ≤ v} ≤ δ := by
  let μ := banditTrajMeasure E pol H
  have hsub :
      {ω | max (3 * Real.log (1 / δ)) (√(3 * v * Real.log (1 / δ))) <
          ∑ s ∈ Finset.range n,
            c s * (complianceBit (trajChi H (s + 1) ω) - trajTrust E H (s + 1) ω) ∧
        ∑ s ∈ Finset.range n,
          (c s) ^ 2 * (trajTrust E H (s + 1) ω * (1 - trajTrust E H (s + 1) ω)) ≤ v} ⊆
      {ω | (∃ i ∈ Finset.Icc 1 n,
          max (3 * Real.log (1 / δ)) (√(3 * v * Real.log (1 / δ))) <
            ∑ s ∈ Finset.range i,
              c s * (complianceBit (trajChi H (s + 1) ω) - trajTrust E H (s + 1) ω)) ∧
        ∑ s ∈ Finset.range n,
          (c s) ^ 2 * (trajTrust E H (s + 1) ω * (1 - trajTrust E H (s + 1) ω)) ≤ v} := by
    rintro ω ⟨hlt, hvω⟩
    exact ⟨⟨n, Finset.mem_Icc.mpr ⟨hn1, le_rfl⟩, hlt⟩, hvω⟩
  exact (measureReal_mono hsub (measure_ne_top μ _)).trans
    (prob_weighted_compliance_sub_trust_gt_and_sum_le E pol (fun s _ ↦ c s)
      (fun _ _ ↦ stronglyMeasurable_const) (fun s hs _ ↦ hc s hs) hn hv hδ)

/-- **Unweighted compliance upper tail for $\mathcal{K}_i \cap \mathcal{H}_i^{\mathsf{c}}$**
(`proof-lb.tex:371, 381–384`): for $1 \le n \le H$, $v > 0$, and $\delta \in (0, 1)$,
$$\mathbb{P}\Big(\sum_{h=1}^n \chi_h > \sum_{h=1}^n t_h +
\max\{3\log(1/\delta), \sqrt{3 v \log(1/\delta)}\} \;\wedge\;
\sum_{h=1}^n t_h \le v\Big) \le \delta.$$ -/
theorem prob_sum_complianceBit_sub_trust_gt_and_sum_trust_le (E : TrustAwareBanditEnv K)
    (pol : AdmissiblePolicy K) {H n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ H) {v δ : ℝ}
    (hv : 0 < v) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    (banditTrajMeasure E pol H).real {ω |
        (∑ h ∈ Finset.Icc 1 n, trajTrust E H h ω) +
          max (3 * Real.log (1 / δ)) (√(3 * v * Real.log (1 / δ))) <
            ∑ h ∈ Finset.Icc 1 n, complianceBit (trajChi H h ω) ∧
        ∑ h ∈ Finset.Icc 1 n, trajTrust E H h ω ≤ v} ≤ δ := by
  let μ := banditTrajMeasure E pol H
  have hsub :
      {ω | (∑ h ∈ Finset.Icc 1 n, trajTrust E H h ω) +
          max (3 * Real.log (1 / δ)) (√(3 * v * Real.log (1 / δ))) <
            ∑ h ∈ Finset.Icc 1 n, complianceBit (trajChi H h ω) ∧
        ∑ h ∈ Finset.Icc 1 n, trajTrust E H h ω ≤ v} ⊆
      {ω | max (3 * Real.log (1 / δ)) (√(3 * v * Real.log (1 / δ))) <
          ∑ s ∈ Finset.range n,
            (1 : ℝ) * (complianceBit (trajChi H (s + 1) ω) - trajTrust E H (s + 1) ω) ∧
        ∑ s ∈ Finset.range n,
          (1 : ℝ) ^ 2 * (trajTrust E H (s + 1) ω * (1 - trajTrust E H (s + 1) ω)) ≤ v} := by
    rintro ω ⟨hlt, hvω⟩
    let g1 : ℕ → ℝ := fun h ↦ complianceBit (trajChi H h ω)
    let g2 : ℕ → ℝ := fun h ↦ trajTrust E H h ω
    have hshift_chi : ∑ s ∈ Finset.range n, g1 (s + 1) = ∑ h ∈ Finset.Icc 1 n, g1 h := by
      rw [Finset.range_eq_Ico, Finset.sum_Ico_add' g1 0 n 1, zero_add]
      rfl
    have hshift_t : ∑ s ∈ Finset.range n, g2 (s + 1) = ∑ h ∈ Finset.Icc 1 n, g2 h := by
      rw [Finset.range_eq_Ico, Finset.sum_Ico_add' g2 0 n 1, zero_add]
      rfl
    refine ⟨?_, ?_⟩
    · simp only [one_mul, Finset.sum_sub_distrib]
      change max (3 * Real.log (1 / δ)) (√(3 * v * Real.log (1 / δ))) <
        (∑ s ∈ Finset.range n, g1 (s + 1)) - ∑ s ∈ Finset.range n, g2 (s + 1)
      rw [hshift_chi, hshift_t]
      linarith
    · calc ∑ s ∈ Finset.range n,
            (1 : ℝ) ^ 2 * (trajTrust E H (s + 1) ω * (1 - trajTrust E H (s + 1) ω))
          ≤ ∑ s ∈ Finset.range n, g2 (s + 1) := by
            refine Finset.sum_le_sum fun s _ ↦ ?_
            have ht : trajTrust E H (s + 1) ω ∈ Set.Icc (0 : ℝ) 1 := by
              rw [trajTrust_def]
              exact trustLevel_mem_Icc E.trustSet (fun j ↦ trajPm H j ω) (s + 1)
            rw [one_pow, one_mul]
            exact mul_le_of_le_one_right ht.1 (by linarith [ht.1])
        _ = ∑ h ∈ Finset.Icc 1 n, trajTrust E H h ω := hshift_t
        _ ≤ v := hvω
  exact (measureReal_mono hsub (measure_ne_top μ _)).trans
    (prob_det_weighted_compliance_sum_gt_and_sum_le E pol (fun _ ↦ 1) (fun _ _ ↦ by norm_num)
      hn1 hn hv hδ)

/-- **Stage 2 compliance lower tail (`proof-ub.tex:299–303`)**: for `H₀ ≤ n ≤ H`, arm `k`,
variance bound `v > 0`, and quantile `δ ∈ (0, 1)`,
$$\mathbb{P}\Big(\sum_{h=H_0+1}^n (t_h - \chi_h)\mathds{1}\{a^{\mathsf{pm}}_h = k\} >
\max\{3\log(1/\delta), \sqrt{3 v \log(1/\delta)}\} \;\wedge\;
\sum_{h=H_0+1}^n (1 - t_h) \le v\Big) \le \delta.$$ -/
theorem prob_stage2_compliance_lower_tail
    (E : TrustAwareBanditEnv K) (pol : AdmissiblePolicy K) {H₀ n H : ℕ} (hnH : n ≤ H)
    (k : Fin K) {v δ : ℝ} (hv : 0 < v) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    (banditTrajMeasure E pol H).real {ω |
        max (3 * Real.log (1 / δ)) (√(3 * v * Real.log (1 / δ))) <
          ∑ h ∈ Finset.Icc (H₀ + 1) n,
            (trajTrust E H h ω - complianceBit (trajChi H h ω)) *
              (if trajPm H h ω = k then (1 : ℝ) else 0) ∧
        ∑ h ∈ Finset.Icc (H₀ + 1) n, (1 - trajTrust E H h ω) ≤ v} ≤ δ := by
  by_cases hH₀n : H₀ < n
  · let μ := banditTrajMeasure E pol H
    let ℱ := trajFiltration K H
    let d : ℕ → BanditHist K H → ℝ := fun s ω ↦
      if H₀ ≤ s then
        (trajTrust E H (s + 1) ω - complianceBit (trajChi H (s + 1) ω)) *
          (if trajPm H (s + 1) ω = k then (1 : ℝ) else 0)
      else 0
    have hd_meas : ∀ s < H, StronglyMeasurable[ℱ (s + 1)] (d s) := fun s _ ↦ by
      by_cases hs : H₀ ≤ s
      · have heq : d s = fun ω ↦
            (trajTrust E H (s + 1) ω - complianceBit (trajChi H (s + 1) ω)) *
              (if trajPm H (s + 1) ω = k then (1 : ℝ) else 0) := by
          funext ω; simp [d, hs]
        rw [heq]
        have hm_pm : StronglyMeasurable[ℱ (s + 1)]
            (fun ω ↦ if trajPm H (s + 1) ω = k then (1 : ℝ) else 0) :=
          ((measurable_of_finite (fun a : Fin K ↦ if a = k then (1 : ℝ) else 0)).comp
            (measurable_trajFiltration_trajPm (le_refl (s + 1)))).stronglyMeasurable
        have hm_chi : StronglyMeasurable[ℱ (s + 1)] (fun ω ↦ complianceBit (trajChi H (s + 1) ω)) :=
          ((measurable_of_finite complianceBit).comp
            (measurable_trajFiltration_trajChi (le_refl (s + 1)))).stronglyMeasurable
        have hm_t : StronglyMeasurable[ℱ (s + 1)] (trajTrust E H (s + 1)) :=
          stronglyMeasurable_trajFiltration_trajTrust E (Nat.le_succ (s + 1))
        exact (hm_t.sub hm_chi).mul hm_pm
      · have heq : d s = 0 := by funext ω; simp [d, hs]
        rw [heq]
        exact stronglyMeasurable_zero
    have hd_bdd : ∀ s < H, ∀ᵐ ω ∂μ, |d s ω| ≤ 1 := fun s _ ↦ ae_of_all _ fun ω ↦ by
      dsimp only [d]
      split_ifs
      · rw [mul_one, abs_sub_comm]
        exact complianceBit_sub_trajTrust_abs_le_one E H (s + 1) ω
      · norm_num
      · norm_num
    have hd_zero : ∀ s < H, μ[d s | ℱ s] =ᵐ[μ] 0 := fun s hs ↦ by
      by_cases hH₀ : H₀ ≤ s
      · let g : BanditHist K H → ℝ := fun ω ↦
          (complianceBit (trajChi H (s + 1) ω) - trajTrust E H (s + 1) ω) *
            (if trajPm H (s + 1) ω = k then (1 : ℝ) else 0)
        have heq : d s = -g := by
          funext ω
          simp only [d, hH₀, ↓reduceIte, g, Pi.neg_apply]
          ring
        have hneg := condExp_neg g (μ := μ) (m := ℱ s)
        filter_upwards [hneg, condExp_chi_sub_trust_mul_indicator_trajPm_ae_eq E pol hs k]
          with ω hnegω hω
        rw [heq]
        change μ[-g | ℱ s] ω = 0
        have hω' : μ[g | ℱ s] ω = 0 := hω
        rw [hnegω, Pi.neg_apply, hω', neg_zero]
      · have heq : d s = 0 := by funext ω; simp [d, hH₀]
        rw [heq, condExp_zero]
    obtain ⟨hmg, hinc⟩ :=
      trajMartingale_of_condExp_zero E pol H d hd_meas zero_le_one hd_bdd hd_zero
    have hv_le : ∀ s < H, μ[fun ω ↦ (d s ω) ^ 2 | ℱ s] ≤ᵐ[μ] fun ω ↦
        if H₀ ≤ s then 1 - trajTrust E H (s + 1) ω else 0 := fun s hs ↦ by
      by_cases hH₀ : H₀ ≤ s
      · have heq : (fun ω ↦ (d s ω) ^ 2) = fun ω ↦
            ((complianceBit (trajChi H (s + 1) ω) - trajTrust E H (s + 1) ω) *
              (if trajPm H (s + 1) ω = k then (1 : ℝ) else 0)) ^ 2 := by
          funext ω
          simp only [d, hH₀, ↓reduceIte]
          ring
        rw [heq]
        filter_upwards [condExp_sq_chi_sub_trust_mul_indicator_trajPm_ae_eq E pol hs k]
          with ω hω
        simp only [hH₀, ↓reduceIte]
        have hω' : μ[fun ω ↦
            ((complianceBit (trajChi H (s + 1) ω) - trajTrust E H (s + 1) ω) *
              (if trajPm H (s + 1) ω = k then (1 : ℝ) else 0)) ^ 2 | ℱ s] ω =
            (pol.choose s (obsPrefix (prefixProj H s hs.le ω)) k).toReal *
              (trajTrust E H (s + 1) ω * (1 - trajTrust E H (s + 1) ω)) := hω
        rw [hω']
        have hp_le : (pol.choose s (obsPrefix (prefixProj H s hs.le ω)) k).toReal ≤ 1 :=
          ENNReal.toReal_le_of_le_ofReal zero_le_one (by
            simpa only [ENNReal.ofReal_one] using (pol.choose s _).coe_le_one k)
        have ht : trajTrust E H (s + 1) ω ∈ Set.Icc (0 : ℝ) 1 := by
          rw [trajTrust_def]
          exact trustLevel_mem_Icc E.trustSet (fun j ↦ trajPm H j ω) (s + 1)
        calc (pol.choose s (obsPrefix (prefixProj H s hs.le ω)) k).toReal *
              (trajTrust E H (s + 1) ω * (1 - trajTrust E H (s + 1) ω))
            ≤ 1 * (1 * (1 - trajTrust E H (s + 1) ω)) := by
              refine mul_le_mul hp_le (mul_le_mul_of_nonneg_right ht.2 (by linarith [ht.2]))
                (mul_nonneg ht.1 (by linarith [ht.2])) zero_le_one
          _ = 1 - trajTrust E H (s + 1) ω := by ring
      · have heq : (fun ω ↦ (d s ω) ^ 2) = 0 := by funext ω; simp [d, hH₀]
        rw [heq, condExp_zero]
        filter_upwards with ω
        simp [hH₀]
    have hqv := ae_predictableQuadVariation_trajSum_le E pol d
      (fun s ω ↦ if H₀ ≤ s then 1 - trajTrust E H (s + 1) ω else 0) hv_le hnH
    have hfr := Martingale.freedman_max_gt_quantile_and_quadVar_le_delta hmg
      (ae_of_all _ fun _ ↦ by simp [trajSum_zero]) zero_le_one hinc n hv hδ
    have hae_sub :
        ({ω | max (3 * Real.log (1 / δ)) (√(3 * v * Real.log (1 / δ))) <
            ∑ h ∈ Finset.Icc (H₀ + 1) n,
              (trajTrust E H h ω - complianceBit (trajChi H h ω)) *
                (if trajPm H h ω = k then (1 : ℝ) else 0) ∧
          ∑ h ∈ Finset.Icc (H₀ + 1) n, (1 - trajTrust E H h ω) ≤ v} : Set (BanditHist K H)) ≤ᵐ[μ]
          {ω | (∃ i ∈ Finset.Icc 1 n,
              max (3 * (1 : ℝ) * Real.log (1 / δ)) (√(3 * v * Real.log (1 / δ))) <
                trajSum H d i ω) ∧
            predictableQuadVariation (trajSum H d) ℱ μ n ω ≤ v} := by
      filter_upwards [hqv] with ω hqvω ⟨hlt, hvω⟩
      have hsplit_sum :
          ∑ s ∈ Finset.range n, d s ω =
            ∑ h ∈ Finset.Icc (H₀ + 1) n,
              (trajTrust E H h ω - complianceBit (trajChi H h ω)) *
                (if trajPm H h ω = k then (1 : ℝ) else 0) := by
        rw [← Finset.sum_filter (p := fun s ↦ H₀ ≤ s)]
        refine Finset.sum_bij (fun s _ ↦ s + 1) ?_ ?_ ?_ ?_
        · intro s hs
          simp only [Finset.mem_filter, Finset.mem_range] at hs
          exact Finset.mem_Icc.mpr ⟨by omega, hs.1⟩
        · intro s₁ _ s₂ _ h
          omega
        · intro h hh
          have hh' := Finset.mem_Icc.mp hh
          refine ⟨h - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, ?_⟩
          omega
        · intro _ _
          rfl
      have hsplit_v :
          ∑ s ∈ Finset.range n, (if H₀ ≤ s then 1 - trajTrust E H (s + 1) ω else 0) =
            ∑ h ∈ Finset.Icc (H₀ + 1) n, (1 - trajTrust E H h ω) := by
        rw [← Finset.sum_filter (p := fun s ↦ H₀ ≤ s)]
        refine Finset.sum_bij (fun s _ ↦ s + 1) ?_ ?_ ?_ ?_
        · intro s hs
          simp only [Finset.mem_filter, Finset.mem_range] at hs
          exact Finset.mem_Icc.mpr ⟨by omega, hs.1⟩
        · intro s₁ _ s₂ _ h
          omega
        · intro h hh
          have hh' := Finset.mem_Icc.mp hh
          refine ⟨h - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, ?_⟩
          omega
        · intro _ _
          rfl
      refine ⟨⟨n, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩, ?_⟩
      · rw [trajSum_eq_sum_range_of_le d hnH, hsplit_sum, mul_one]
        exact hlt
      · exact hqvω.trans (hsplit_v.symm ▸ hvω)
    exact (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hae_sub)).trans hfr
  · have hempty_Icc : Finset.Icc (H₀ + 1) n = ∅ := Finset.Icc_eq_empty (by omega)
    have hset_empty :
        {ω : BanditHist K H |
          max (3 * Real.log (1 / δ)) (√(3 * v * Real.log (1 / δ))) <
            ∑ h ∈ Finset.Icc (H₀ + 1) n,
              (trajTrust E H h ω - complianceBit (trajChi H h ω)) *
                (if trajPm H h ω = k then (1 : ℝ) else 0) ∧
          ∑ h ∈ Finset.Icc (H₀ + 1) n, (1 - trajTrust E H h ω) ≤ v} = ∅ := by
      ext ω
      simp only [hempty_Icc, Finset.sum_empty, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hlt _
      have hnonneg : 0 ≤ max (3 * Real.log (1 / δ)) (√(3 * v * Real.log (1 / δ))) :=
        (Real.sqrt_nonneg _).trans (le_max_right _ _)
      linarith
    rw [hset_empty, measureReal_empty]
    exact hδ.1.le

/-- **Noncompliance own-arm lower tail (`proof-lb.tex:372, 386–388`, event $\mathcal{L}_i$)**:
for $1 \le n \le H$, arm $k$, and $\delta \in (0, 1)$,
$$\mathbb{P}\Big(\sum_{h=1}^n \pi^{\mathsf{own}}_h(k)(1 - t_h) -
\sum_{h=1}^n \mathds{1}\{a^{\mathsf{own}}_h = k\}(1 - \chi_h) >
\max\{3\log(1/\delta), \sqrt{3 n \log(1/\delta)}\}\Big) \le \delta.$$ -/
theorem prob_sum_ownPolicy_one_sub_trust_sub_noncompliance_gt (E : TrustAwareBanditEnv K)
    (pol : AdmissiblePolicy K) {H n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ H) (k : Fin K)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    (banditTrajMeasure E pol H).real {ω |
        max (3 * Real.log (1 / δ)) (√(3 * (n : ℝ) * Real.log (1 / δ))) <
          ∑ h ∈ Finset.Icc 1 n,
            ((E.ownPolicy h k).toReal * (1 - trajTrust E H h ω) -
              (if trajOwn H h ω = k then (1 : ℝ) else 0) *
                (1 - complianceBit (trajChi H h ω)))} ≤ δ := by
  let μ := banditTrajMeasure E pol H
  let ℱ := trajFiltration K H
  let d : ℕ → BanditHist K H → ℝ := fun s ω ↦
    (E.ownPolicy (s + 1) k).toReal * (1 - trajTrust E H (s + 1) ω) -
      (if trajOwn H (s + 1) ω = k then (1 : ℝ) else 0) *
        (1 - complianceBit (trajChi H (s + 1) ω))
  have hd_meas : ∀ s < H, StronglyMeasurable[ℱ (s + 1)] (d s) := fun s _ ↦ by
    have hm1 : StronglyMeasurable[ℱ (s + 1)]
        (fun ω ↦ (E.ownPolicy (s + 1) k).toReal * (1 - trajTrust E H (s + 1) ω)) :=
      (stronglyMeasurable_const.sub
        (stronglyMeasurable_trajFiltration_trajTrust E (Nat.le_succ (s + 1)))).const_mul _
    have hm2 : StronglyMeasurable[ℱ (s + 1)]
        (fun ω ↦ (if trajOwn H (s + 1) ω = k then (1 : ℝ) else 0) *
          (1 - complianceBit (trajChi H (s + 1) ω))) :=
      ((measurable_of_finite (fun a : Fin K ↦ if a = k then (1 : ℝ) else 0)).comp
        (measurable_trajFiltration_trajOwn (le_refl (s + 1)))).stronglyMeasurable.mul
        (stronglyMeasurable_const.sub
          ((measurable_of_finite complianceBit).comp
            (measurable_trajFiltration_trajChi (le_refl (s + 1)))).stronglyMeasurable)
    exact hm1.sub hm2
  have hd_bdd : ∀ s < H, ∀ᵐ ω ∂μ, |d s ω| ≤ 1 := fun s _ ↦ ae_of_all _ fun ω ↦ by
    have ht : trajTrust E H (s + 1) ω ∈ Set.Icc (0 : ℝ) 1 := by
      rw [trajTrust_def]
      exact trustLevel_mem_Icc E.trustSet (fun j ↦ trajPm H j ω) (s + 1)
    have hchi := complianceBit_mem_Icc (trajChi H (s + 1) ω)
    have hp_nn : 0 ≤ (E.ownPolicy (s + 1) k).toReal := ENNReal.toReal_nonneg
    have hp_le : (E.ownPolicy (s + 1) k).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa only [ENNReal.ofReal_one] using (E.ownPolicy (s + 1)).coe_le_one k)
    have ha_mem :
        (E.ownPolicy (s + 1) k).toReal * (1 - trajTrust E H (s + 1) ω) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hp_nn (by linarith [ht.2]),
        (mul_le_mul hp_le (by linarith [ht.1]) (by linarith [ht.2]) zero_le_one).trans_eq
          (one_mul 1)⟩
    have hb_mem :
        (if trajOwn H (s + 1) ω = k then (1 : ℝ) else 0) *
          (1 - complianceBit (trajChi H (s + 1) ω)) ∈ Set.Icc (0 : ℝ) 1 := by
      split_ifs <;> constructor <;> linarith [hchi.1, hchi.2]
    exact abs_le.mpr ⟨by linarith [ha_mem.1, hb_mem.2], by linarith [ha_mem.2, hb_mem.1]⟩
  have hd_zero : ∀ s < H, μ[d s | ℱ s] =ᵐ[μ] 0 := fun s hs ↦ by
    have h1_meas : StronglyMeasurable[ℱ s]
        (fun ω ↦ (E.ownPolicy (s + 1) k).toReal * (1 - trajTrust E H (s + 1) ω)) :=
      (stronglyMeasurable_const.sub
        (stronglyMeasurable_trajFiltration_trajTrust E (le_refl (s + 1)))).const_mul _
    have h1_int : Integrable
        (fun ω ↦ (E.ownPolicy (s + 1) k).toReal * (1 - trajTrust E H (s + 1) ω)) μ := by
      refine Integrable.of_bound (h1_meas.mono (ℱ.le s)).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ ?_)
      have ht : trajTrust E H (s + 1) ω ∈ Set.Icc (0 : ℝ) 1 := by
        rw [trajTrust_def]
        exact trustLevel_mem_Icc E.trustSet (fun j ↦ trajPm H j ω) (s + 1)
      have hp_nn : 0 ≤ (E.ownPolicy (s + 1) k).toReal := ENNReal.toReal_nonneg
      have hp_le : (E.ownPolicy (s + 1) k).toReal ≤ 1 :=
        ENNReal.toReal_le_of_le_ofReal zero_le_one
          (by simpa only [ENNReal.ofReal_one] using (E.ownPolicy (s + 1)).coe_le_one k)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp_nn (by linarith [ht.2]))]
      exact (mul_le_mul hp_le (by linarith [ht.1]) (by linarith [ht.2]) zero_le_one).trans_eq
        (one_mul 1)
    have h2_int : Integrable (fun ω ↦ (if trajOwn H (s + 1) ω = k then (1 : ℝ) else 0) *
        (1 - complianceBit (trajChi H (s + 1) ω))) μ := by
      have hm : Measurable (fun ω : BanditHist K H ↦
          (if trajOwn H (s + 1) ω = k then (1 : ℝ) else 0) *
            (1 - complianceBit (trajChi H (s + 1) ω))) :=
        ((measurable_of_finite (fun a : Fin K ↦ if a = k then (1 : ℝ) else 0)).comp
          (measurable_trajOwn H (s + 1))).mul
          (measurable_const.sub ((measurable_of_finite complianceBit).comp
            (measurable_trajChi H (s + 1))))
      refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
      have hchi := complianceBit_mem_Icc (trajChi H (s + 1) ω)
      rw [Real.norm_eq_abs, abs_of_nonneg (by split_ifs <;> linarith [hchi.1, hchi.2])]
      split_ifs <;> linarith [hchi.1, hchi.2]
    have hsub := condExp_sub h1_int h2_int (ℱ s)
    have hce1 := condExp_of_stronglyMeasurable (ℱ.le s) h1_meas h1_int
    have hce2 := condExp_indicator_trajOwn_noncompliance_ae_eq E pol hs k
    filter_upwards [hsub, hce2] with ω hsubω h2ω
    change μ[(fun ω ↦ (E.ownPolicy (s + 1) k).toReal * (1 - trajTrust E H (s + 1) ω)) -
      fun ω ↦ (if trajOwn H (s + 1) ω = k then (1 : ℝ) else 0) *
        (1 - complianceBit (trajChi H (s + 1) ω)) | ℱ s] ω = 0
    rw [hsubω, Pi.sub_apply, hce1, h2ω, sub_self]
  obtain ⟨hmg, hinc⟩ := trajMartingale_of_condExp_zero E pol H d hd_meas zero_le_one hd_bdd hd_zero
  have hv_le : ∀ s < H, μ[fun ω ↦ (d s ω) ^ 2 | ℱ s] ≤ᵐ[μ] fun _ ↦ (1 : ℝ) := fun s hs ↦ by
    have hae1 : (fun ω ↦ (d s ω) ^ 2) ≤ᵐ[μ] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hd_bdd s hs] with ω hω
      nlinarith [abs_le.mp hω]
    have hd2_int : Integrable (fun ω ↦ (d s ω) ^ 2) μ := by
      refine Integrable.of_bound (((hd_meas s hs).pow 2).mono (ℱ.le (s + 1))).aestronglyMeasurable
        1 ?_
      filter_upwards [hd_bdd s hs] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [abs_le.mp hω]
    have hmono := condExp_mono hd2_int (integrable_const (1 : ℝ)) hae1 (m := ℱ s)
    rwa [condExp_const (ℱ.le s) (1 : ℝ)] at hmono
  have hqv := ae_predictableQuadVariation_trajSum_le E pol d (fun _ _ ↦ (1 : ℝ)) hv_le hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hfr := Martingale.freedman_max_gt_quantile_and_quadVar_le_delta hmg
    (ae_of_all _ fun _ ↦ by simp [trajSum_zero]) zero_le_one hinc n hn_pos hδ
  have hae_sub :
      ({ω | max (3 * Real.log (1 / δ)) (√(3 * (n : ℝ) * Real.log (1 / δ))) <
          ∑ h ∈ Finset.Icc 1 n,
            ((E.ownPolicy h k).toReal * (1 - trajTrust E H h ω) -
              (if trajOwn H h ω = k then (1 : ℝ) else 0) *
                (1 - complianceBit (trajChi H h ω)))} : Set (BanditHist K H)) ≤ᵐ[μ]
        {ω | (∃ i ∈ Finset.Icc 1 n,
            max (3 * (1 : ℝ) * Real.log (1 / δ)) (√(3 * (n : ℝ) * Real.log (1 / δ))) <
              trajSum H d i ω) ∧
          predictableQuadVariation (trajSum H d) ℱ μ n ω ≤ (n : ℝ)} := by
    filter_upwards [hqv] with ω hqvω hlt
    let g : ℕ → ℝ := fun h ↦
      (E.ownPolicy h k).toReal * (1 - trajTrust E H h ω) -
        (if trajOwn H h ω = k then (1 : ℝ) else 0) *
          (1 - complianceBit (trajChi H h ω))
    have hshift : ∑ s ∈ Finset.range n, d s ω = ∑ h ∈ Finset.Icc 1 n, g h := by
      change ∑ s ∈ Finset.range n, g (s + 1) = ∑ h ∈ Finset.Icc 1 n, g h
      rw [Finset.range_eq_Ico, Finset.sum_Ico_add' g 0 n 1, zero_add]
      rfl
    refine ⟨⟨n, Finset.mem_Icc.mpr ⟨hn1, le_rfl⟩, ?_⟩, ?_⟩
    · rwa [trajSum_eq_sum_range_of_le d hn, hshift, mul_one]
    · simpa using hqvω
  exact (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hae_sub)).trans hfr

omit [NeZero K] in
/-- Conditional recommendation probability $\mathbb{P}(a^{\mathsf{pm}}_{s+1} = k \mid
\mathcal{F}_s)(\omega)$ of arm `k` at 0-indexed step `s` (`h = s + 1`, `proof-lb.tex:173`). -/
def trajCondProbPm (pol : AdmissiblePolicy K) (H s : ℕ) (k : Fin K)
    (ω : BanditHist K H) : ℝ :=
  if hs : s ≤ H then (pol.choose s (obsPrefix (prefixProj H s hs ω)) k).toReal else 0

omit [NeZero K] in
/-- Definitional unfolding of `trajCondProbPm` when `s ≤ H`. -/
theorem trajCondProbPm_of_le (pol : AdmissiblePolicy K) {H s : ℕ} (hs : s ≤ H) (k : Fin K)
    (ω : BanditHist K H) :
    trajCondProbPm pol H s k ω =
      (pol.choose s (obsPrefix (prefixProj H s hs ω)) k).toReal := by
  simp [trajCondProbPm, hs]

/-- **Recommendation indicator Freedman concentration (Eq. (22),
`proof-lb.tex:182–193`)**: for $1 \le n \le H$, arm $k$, and $\delta \in (0, 1)$,
$$\mathbb{P}\Big(\sum_{s=0}^{n-1} \big(\mathds{1}\{a^{\mathsf{pm}}_{s+1} = k\} -
\mathbb{P}(a^{\mathsf{pm}}_{s+1} = k \mid \mathcal{F}_s)\big) >
\max\big\{3\log(1/\delta), \sqrt{(3 n / 4)\log(1/\delta)}\big\}\Big) \le \delta.$$ -/
theorem prob_sum_indicator_trajPm_sub_condProb_gt (E : TrustAwareBanditEnv K)
    (pol : AdmissiblePolicy K) {H n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ H) (k : Fin K)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    (banditTrajMeasure E pol H).real {ω |
        max (3 * Real.log (1 / δ)) (√(3 * ((n : ℝ) / 4) * Real.log (1 / δ))) <
          ∑ s ∈ Finset.range n,
            ((if trajPm H (s + 1) ω = k then (1 : ℝ) else 0) -
              trajCondProbPm pol H s k ω)} ≤ δ := by
  let μ := banditTrajMeasure E pol H
  let ℱ := trajFiltration K H
  let condProb : ℕ → BanditHist K H → ℝ := fun s ω ↦ trajCondProbPm pol H s k ω
  let d : ℕ → BanditHist K H → ℝ := fun s ω ↦
    (if trajPm H (s + 1) ω = k then (1 : ℝ) else 0) - condProb s ω
  have hcond_meas : ∀ s < H, StronglyMeasurable[ℱ s] (condProb s) := fun s hs ↦ by
    have heq : condProb s = fun ω ↦
        (pol.choose s (obsPrefix (prefixProj H s hs.le ω)) k).toReal :=
      funext fun ω ↦ trajCondProbPm_of_le pol hs.le k ω
    rw [heq]
    have htoReal : Measurable (fun obs : Fin s → ObsStep K ↦ (pol.choose s obs k).toReal) :=
      ENNReal.measurable_toReal.comp (pol.measurable_choose s k)
    exact (htoReal.comp (measurable_trajFiltration_obsPrefix le_rfl hs.le)).stronglyMeasurable
  have hcond_Icc : ∀ s < H, ∀ ω, condProb s ω ∈ Set.Icc (0 : ℝ) 1 := fun s hs ω ↦ by
    rw [show condProb s ω = (pol.choose s (obsPrefix (prefixProj H s hs.le ω)) k).toReal from
      trajCondProbPm_of_le pol hs.le k ω]
    exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa only [ENNReal.ofReal_one] using (pol.choose s _).coe_le_one k)⟩
  have hd_meas : ∀ s < H, StronglyMeasurable[ℱ (s + 1)] (d s) := fun s hs ↦ by
    have hm1 : StronglyMeasurable[ℱ (s + 1)]
        (fun ω ↦ if trajPm H (s + 1) ω = k then (1 : ℝ) else 0) :=
      ((measurable_of_finite (fun a : Fin K ↦ if a = k then (1 : ℝ) else 0)).comp
        (measurable_trajFiltration_trajPm (le_refl (s + 1)))).stronglyMeasurable
    exact hm1.sub ((hcond_meas s hs).mono (ℱ.mono (Nat.le_succ s)))
  have hd_bdd : ∀ s < H, ∀ᵐ ω ∂μ, |d s ω| ≤ 1 := fun s hs ↦ ae_of_all _ fun ω ↦ by
    have hc := hcond_Icc s hs ω
    dsimp only [d]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith [hc.1, hc.2]
  have hd_zero : ∀ s < H, μ[d s | ℱ s] =ᵐ[μ] 0 := fun s hs ↦ by
    have h1_int : Integrable (fun ω ↦ if trajPm H (s + 1) ω = k then (1 : ℝ) else 0) μ := by
      have hm : Measurable (fun ω : BanditHist K H ↦
          if trajPm H (s + 1) ω = k then (1 : ℝ) else 0) :=
        (measurable_of_finite (fun a : Fin K ↦ if a = k then (1 : ℝ) else 0)).comp
          (measurable_trajPm H (s + 1))
      refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
      split_ifs <;> norm_num
    have h2_int : Integrable (condProb s) μ := by
      refine Integrable.of_bound ((hcond_meas s hs).mono (ℱ.le s)).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ ?_)
      have hc := hcond_Icc s hs ω
      rw [Real.norm_eq_abs, abs_of_nonneg hc.1]
      exact hc.2
    have hsub := condExp_sub h1_int h2_int (ℱ s)
    have hce2 := condExp_of_stronglyMeasurable (ℱ.le s) (hcond_meas s hs) h2_int
    have hce1 := condExp_indicator_trajPm_ae_eq E pol hs k
    filter_upwards [hsub, hce1] with ω hsubω h1ω
    change μ[(fun ω ↦ if trajPm H (s + 1) ω = k then (1 : ℝ) else 0) - condProb s | ℱ s] ω = 0
    rw [hsubω, Pi.sub_apply, h1ω, hce2]
    simp [condProb, trajCondProbPm, hs.le]
  obtain ⟨hmg, hinc⟩ := trajMartingale_of_condExp_zero E pol H d hd_meas zero_le_one hd_bdd hd_zero
  have hv_le : ∀ s < H, μ[fun ω ↦ (d s ω) ^ 2 | ℱ s] ≤ᵐ[μ] fun _ ↦ (1 / 4 : ℝ) := fun s hs ↦ by
    let p : BanditHist K H → ℝ := condProb s
    have hdecomp : (fun ω ↦ (d s ω) ^ 2) =
        (fun ω ↦ (1 - 2 * p ω) * (if trajPm H (s + 1) ω = k then (1 : ℝ) else 0)) +
          fun ω ↦ (p ω) ^ 2 := by
      ext ω
      simp only [d, p, Pi.add_apply]
      split_ifs <;> ring
    have hp_meas : StronglyMeasurable[ℱ s] (fun ω ↦ 1 - 2 * p ω) :=
      stronglyMeasurable_const.sub ((hcond_meas s hs).const_mul 2)
    have hI_meas : Measurable (fun ω : BanditHist K H ↦
        if trajPm H (s + 1) ω = k then (1 : ℝ) else 0) :=
      (measurable_of_finite (fun a : Fin K ↦ if a = k then (1 : ℝ) else 0)).comp
        (measurable_trajPm H (s + 1))
    have hI_int : Integrable (fun ω ↦ if trajPm H (s + 1) ω = k then (1 : ℝ) else 0) μ := by
      refine Integrable.of_bound hI_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
      split_ifs <;> norm_num
    have hpI_int : Integrable
        (fun ω ↦ (1 - 2 * p ω) * (if trajPm H (s + 1) ω = k then (1 : ℝ) else 0)) μ := by
      refine Integrable.of_bound
        ((hp_meas.mono (ℱ.le s)).mul hI_meas.stronglyMeasurable).aestronglyMeasurable
        1 (ae_of_all _ fun ω ↦ ?_)
      have hc := hcond_Icc s hs ω
      rw [Real.norm_eq_abs]
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith [hc.1, hc.2]
    have hp2_meas : StronglyMeasurable[ℱ s] (fun ω ↦ (p ω) ^ 2) := (hcond_meas s hs).pow 2
    have hp2_int : Integrable (fun ω ↦ (p ω) ^ 2) μ := by
      refine Integrable.of_bound (hp2_meas.mono (ℱ.le s)).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ ?_)
      have hc := hcond_Icc s hs ω
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [hc.1, hc.2]
    have hadd := condExp_add hpI_int hp2_int (ℱ s)
    have hpull := condExp_mul_of_stronglyMeasurable_left hp_meas hpI_int hI_int
    have hce_p2 := condExp_of_stronglyMeasurable (ℱ.le s) hp2_meas hp2_int
    have hce_I := condExp_indicator_trajPm_ae_eq E pol hs k
    filter_upwards [hadd, hpull, hce_I] with ω haddω hpullω hIω
    rw [hdecomp, haddω, Pi.add_apply, hce_p2]
    change μ[(fun ω ↦ 1 - 2 * p ω) * (fun ω ↦ if trajPm H (s + 1) ω = k then (1 : ℝ) else 0) |
        ℱ s] ω + (p ω) ^ 2 ≤ 1 / 4 at *
    rw [hpullω, Pi.mul_apply, hIω]
    have hp_eq : p ω = (pol.choose s (obsPrefix (prefixProj H s hs.le ω)) k).toReal :=
      trajCondProbPm_of_le pol hs.le k ω
    rw [← hp_eq]
    nlinarith [sq_nonneg (p ω - 1 / 2)]
  have hqv := ae_predictableQuadVariation_trajSum_le E pol d (fun _ _ ↦ (1 / 4 : ℝ)) hv_le hn
  have hv_pos : (0 : ℝ) < (n : ℝ) / 4 := div_pos (Nat.cast_pos.mpr hn1) (by norm_num)
  have hfr := Martingale.freedman_max_gt_quantile_and_quadVar_le_delta hmg
    (ae_of_all _ fun _ ↦ by simp [trajSum_zero]) zero_le_one hinc n hv_pos hδ
  have hae_sub :
      ({ω | max (3 * Real.log (1 / δ)) (√(3 * ((n : ℝ) / 4) * Real.log (1 / δ))) <
          ∑ s ∈ Finset.range n,
            ((if trajPm H (s + 1) ω = k then (1 : ℝ) else 0) -
              trajCondProbPm pol H s k ω)} :
        Set (BanditHist K H)) ≤ᵐ[μ]
        {ω | (∃ i ∈ Finset.Icc 1 n,
            max (3 * (1 : ℝ) * Real.log (1 / δ)) (√(3 * ((n : ℝ) / 4) * Real.log (1 / δ))) <
              trajSum H d i ω) ∧
          predictableQuadVariation (trajSum H d) ℱ μ n ω ≤ (n : ℝ) / 4} := by
    filter_upwards [hqv] with ω hqvω hlt
    refine ⟨⟨n, Finset.mem_Icc.mpr ⟨hn1, le_rfl⟩, ?_⟩, ?_⟩
    · rwa [trajSum_eq_sum_range_of_le d hn, mul_one]
    · have hsum_q : (∑ _s ∈ Finset.range n, (1 / 4 : ℝ)) = (n : ℝ) / 4 := by
        simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      exact hqvω.trans_eq hsum_q
  exact (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hae_sub)).trans hfr

end ComplianceAndActionConcentration

/-! ### Ville–Hoeffding simultaneous empirical reward concentration -/

section RewardConcentration

variable {K : ℕ} [NeZero K]

/-- Cumulative empirical reward deviation $\sum_{j=s_0}^{n-1} (R_{j+1} - r(a))
\mathds{1}\{a^{\mathsf{ac}}_{j+1} = a\}$ over executed pulls of arm `a` in `[s₀ + 1, n]`. -/
def rewardDevSum (E : TrustAwareBanditEnv K) (H s₀ n : ℕ) (a : Fin K)
    (ω : BanditHist K H) : ℝ :=
  ∑ j ∈ Finset.Ico s₀ n,
    if trajAc H (j + 1) ω = a then trajReward H (j + 1) ω - E.rewardMean a else 0

/-- Definitional unfolding of `rewardDevSum`. -/
theorem rewardDevSum_def (E : TrustAwareBanditEnv K) (H s₀ n : ℕ) (a : Fin K)
    (ω : BanditHist K H) :
    rewardDevSum E H s₀ n a ω =
      ∑ j ∈ Finset.Ico s₀ n,
        if trajAc H (j + 1) ω = a then trajReward H (j + 1) ω - E.rewardMean a else 0 := by rfl

/-- Number of executed pulls $\sum_{j=s_0}^{n-1} \mathds{1}\{a^{\mathsf{ac}}_{j+1} = a\}$ of arm
`a` over steps `[s₀ + 1, n]`. -/
def pullCountIco (H s₀ n : ℕ) (a : Fin K) (ω : BanditHist K H) : ℕ :=
  ∑ j ∈ Finset.Ico s₀ n, if trajAc H (j + 1) ω = a then 1 else 0

/-- Definitional unfolding of `pullCountIco`. -/
theorem pullCountIco_def (H s₀ n : ℕ) (a : Fin K) (ω : BanditHist K H) :
    pullCountIco H s₀ n a ω =
      ∑ j ∈ Finset.Ico s₀ n, if trajAc H (j + 1) ω = a then 1 else 0 := by rfl

theorem pullCountIco_le_sub (H s₀ n : ℕ) (a : Fin K) (ω : BanditHist K H) :
    pullCountIco H s₀ n a ω ≤ n - s₀ := by
  calc pullCountIco H s₀ n a ω
      ≤ ∑ _j ∈ Finset.Ico s₀ n, 1 := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
    _ = n - s₀ := by simp [Nat.card_Ico]

private lemma rewardDevSum_eq_zero_of_pullCountIco_zero (E : TrustAwareBanditEnv K)
    (H s₀ n : ℕ) (a : Fin K) (ω : BanditHist K H) (h0 : pullCountIco H s₀ n a ω = 0) :
    rewardDevSum E H s₀ n a ω = 0 := by
  rw [pullCountIco_def, Finset.sum_eq_zero_iff] at h0
  rw [rewardDevSum_def]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hj0 := h0 j hj
  by_cases ha : trajAc H (j + 1) ω = a
  · simp [ha] at hj0
  · simp [ha]

private def rewExpProcess (E : TrustAwareBanditEnv K) (H s₀ : ℕ) (a : Fin K) (lam : ℝ) :
    ℕ → BanditHist K H → ℝ
  | 0, _ => 1
  | n + 1, ω => rewExpProcess E H s₀ a lam n ω *
      Real.exp (if (s₀ ≤ n ∧ n < H) ∧ trajAc H (n + 1) ω = a then
        lam * (trajReward H (n + 1) ω - E.rewardMean a) - lam ^ 2 / 8 else 0)

private lemma rewExpProcess_eq_exp_sum (E : TrustAwareBanditEnv K) (H s₀ : ℕ) (a : Fin K)
    (lam : ℝ) (n : ℕ) (ω : BanditHist K H) :
    rewExpProcess E H s₀ a lam n ω = Real.exp (∑ j ∈ Finset.range n,
      if (s₀ ≤ j ∧ j < H) ∧ trajAc H (j + 1) ω = a then
        lam * (trajReward H (j + 1) ω - E.rewardMean a) - lam ^ 2 / 8 else 0) := by
  induction n with
  | zero => simp [rewExpProcess]
  | succ k ih =>
    rw [rewExpProcess, ih, Finset.sum_range_succ, Real.exp_add]

private lemma supermartingale_rewExpProcess (E : TrustAwareBanditEnv K) (pol : AdmissiblePolicy K)
    (H s₀ : ℕ) (a : Fin K) (lam : ℝ) :
    Supermartingale (rewExpProcess E H s₀ a lam) (trajFiltration K H)
      (banditTrajMeasure E pol H) := by
  let μ := banditTrajMeasure E pol H
  let ℱ := trajFiltration K H
  let stepExp : ℕ → BanditHist K H → ℝ := fun n ω ↦
    Real.exp (if (s₀ ≤ n ∧ n < H) ∧ trajAc H (n + 1) ω = a then
      lam * (trajReward H (n + 1) ω - E.rewardMean a) - lam ^ 2 / 8 else 0)
  have hstep_meas : ∀ n : ℕ, StronglyMeasurable[ℱ (n + 1)] (stepExp n) := fun n ↦ by
    by_cases hcond : s₀ ≤ n ∧ n < H
    · have heq : stepExp n = fun ω ↦ Real.exp (if trajAc H (n + 1) ω = a then
          lam * (trajReward H (n + 1) ω - E.rewardMean a) - lam ^ 2 / 8 else 0) := by
        funext ω; simp [stepExp, hcond]
      rw [heq]
      have hm : Measurable[ℱ (n + 1)] (fun ω ↦ if trajAc H (n + 1) ω = a then
          lam * (trajReward H (n + 1) ω - E.rewardMean a) - lam ^ 2 / 8 else 0) :=
        Measurable.ite
          (measurableSet_eq_fun (measurable_trajFiltration_trajAc (le_refl (n + 1)))
            measurable_const)
          ((((measurable_trajFiltration_trajReward (le_refl (n + 1))).sub_const _).const_mul
            lam).sub_const _)
          measurable_const
      exact hm.exp.stronglyMeasurable
    · have heq : stepExp n = fun _ ↦ 1 := by funext ω; simp [stepExp, hcond]
      rw [heq]
      exact stronglyMeasurable_const
  have hadp : StronglyAdapted ℱ (rewExpProcess E H s₀ a lam) := fun n ↦ by
    induction n with
    | zero =>
      change StronglyMeasurable[ℱ 0] (fun _ ↦ (1 : ℝ))
      exact stronglyMeasurable_const
    | succ k ih =>
      have hsucc : rewExpProcess E H s₀ a lam (k + 1) =
          rewExpProcess E H s₀ a lam k * stepExp k := rfl
      rw [hsucc]
      exact (ih.mono (ℱ.mono (Nat.le_succ k))).mul (hstep_meas k)
  have hstep_bdd : ∀ n : ℕ, ∀ᵐ ω ∂μ, stepExp n ω ≤ Real.exp (|lam| + lam ^ 2 / 8) := fun n ↦ by
    by_cases hcond : s₀ ≤ n ∧ n < H
    · filter_upwards [ae_trajReward_mem_Icc E pol H (n + 1)] with ω hω
      dsimp only [stepExp]
      refine Real.exp_le_exp.mpr ?_
      split_ifs
      · have hm := E.rewardMean_mem_Icc a
        have habs : |trajReward H (n + 1) ω - E.rewardMean a| ≤ 1 :=
          abs_le.mpr ⟨by linarith [hω.1, hm.2], by linarith [hω.2, hm.1]⟩
        have hlam : lam * (trajReward H (n + 1) ω - E.rewardMean a) ≤ |lam| :=
          (le_abs_self _).trans (by
            rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg lam) habs)
        linarith [sq_nonneg lam]
      · positivity
    · filter_upwards with ω
      have h0 : stepExp n ω = 1 := by simp [stepExp, hcond]
      rw [h0]
      exact Real.one_le_exp (by positivity)
  have hstep_int : ∀ n : ℕ, Integrable (stepExp n) μ := fun n ↦ by
    refine Integrable.of_bound ((hstep_meas n).mono (ℱ.le (n + 1))).aestronglyMeasurable
      (Real.exp (|lam| + lam ^ 2 / 8)) ?_
    filter_upwards [hstep_bdd n] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hω
  have hint : ∀ n : ℕ, Integrable (rewExpProcess E H s₀ a lam n) μ := fun n ↦ by
    have hbdd_n : ∀ᵐ ω ∂μ, rewExpProcess E H s₀ a lam n ω ≤
        Real.exp ((n : ℝ) * (|lam| + lam ^ 2 / 8)) := by
      induction n with
      | zero => filter_upwards with ω; simp [rewExpProcess]
      | succ k ih =>
        filter_upwards [ih, hstep_bdd k] with ω hk hst
        calc rewExpProcess E H s₀ a lam (k + 1) ω
            = rewExpProcess E H s₀ a lam k ω * stepExp k ω := rfl
          _ ≤ Real.exp ((k : ℝ) * (|lam| + lam ^ 2 / 8)) * Real.exp (|lam| + lam ^ 2 / 8) :=
              mul_le_mul hk hst (Real.exp_pos _).le (Real.exp_pos _).le
          _ = Real.exp (((k + 1 : ℕ) : ℝ) * (|lam| + lam ^ 2 / 8)) := by
              rw [← Real.exp_add]; congr 1; push_cast; ring
    refine Integrable.of_bound ((hadp n).mono (ℱ.le n)).aestronglyMeasurable
      (Real.exp ((n : ℝ) * (|lam| + lam ^ 2 / 8))) ?_
    filter_upwards [hbdd_n] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (by rw [rewExpProcess_eq_exp_sum]; exact Real.exp_pos _)]
    exact hω
  refine supermartingale_nat hadp hint fun k ↦ ?_
  have hsucc : rewExpProcess E H s₀ a lam (k + 1) = rewExpProcess E H s₀ a lam k * stepExp k := rfl
  have hpull := condExp_mul_of_stronglyMeasurable_left (hadp k) (hsucc ▸ hint (k + 1)) (hstep_int k)
  have hce_step : μ[stepExp k | ℱ k] ≤ᵐ[μ] fun _ ↦ 1 := by
    by_cases hcond : s₀ ≤ k ∧ k < H
    · have heq : stepExp k = fun ω ↦ Real.exp (if trajAc H (k + 1) ω = a then
          lam * (trajReward H (k + 1) ω - E.rewardMean a) - lam ^ 2 / 8 else 0) := by
        funext ω; simp [stepExp, hcond]
      rw [heq]
      exact condExp_stepRewExp_ae_le_one E pol hcond.2 a lam
    · have heq : stepExp k = fun _ ↦ (1 : ℝ) := by funext ω; simp [stepExp, hcond]
      rw [heq, condExp_const (ℱ.le k) (1 : ℝ)]
  filter_upwards [hpull, hce_step] with ω hp hle
  rw [hsucc, hp, Pi.mul_apply]
  have hnn : 0 ≤ rewExpProcess E H s₀ a lam k ω := by
    rw [rewExpProcess_eq_exp_sum]; exact (Real.exp_pos _).le
  exact (mul_le_mul_of_nonneg_left hle hnn).trans_eq (mul_one _)

private lemma prob_exists_pullCountIco_eq_and_rewardDevSum_gt_le (E : TrustAwareBanditEnv K)
    (pol : AdmissiblePolicy K) {H s₀ m : ℕ} (hm : 1 ≤ m) (a : Fin K)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    (banditTrajMeasure E pol H).real {ω | ∃ n ∈ Finset.Icc s₀ H,
        pullCountIco H s₀ n a ω = m ∧
        √((m : ℝ) * Real.log (1 / p) / 2) < sgn * rewardDevSum E H s₀ n a ω} ≤ p := by
  let μ := banditTrajMeasure E pol H
  let lam : ℝ := sgn * √(8 * Real.log (1 / p) / (m : ℝ))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hL_pos : 0 < Real.log (1 / p) := Real.log_pos (one_lt_one_div hp0 hp1)
  have hZ := supermartingale_rewExpProcess E pol H s₀ a lam
  have hZ0 : ∀ n, 0 ≤ᵐ[μ] rewExpProcess E H s₀ a lam n := fun n ↦ ae_of_all _ fun ω ↦ by
    rw [rewExpProcess_eq_exp_sum]; exact (Real.exp_pos _).le
  have hinit : ∫ ω, rewExpProcess E H s₀ a lam 0 ω ∂μ ≤ 1 := by
    simp [rewExpProcess]
  have hville := hZ.measureReal_exists_ge_le_inv hZ0 hinit (one_div_pos.mpr hp0)
  have hsub :
      {ω | ∃ n ∈ Finset.Icc s₀ H,
          pullCountIco H s₀ n a ω = m ∧
          √((m : ℝ) * Real.log (1 / p) / 2) < sgn * rewardDevSum E H s₀ n a ω} ⊆
        {ω | ∃ n : ℕ, 1 / p ≤ rewExpProcess E H s₀ a lam n ω} := by
    rintro ω ⟨n, hn, hm_eq, hgt⟩
    have hn_mem := Finset.mem_Icc.mp hn
    refine ⟨n, ?_⟩
    rw [rewExpProcess_eq_exp_sum]
    have hsum_eq :
        (∑ j ∈ Finset.range n,
          if (s₀ ≤ j ∧ j < H) ∧ trajAc H (j + 1) ω = a then
            lam * (trajReward H (j + 1) ω - E.rewardMean a) - lam ^ 2 / 8 else 0) =
          lam * rewardDevSum E H s₀ n a ω - lam ^ 2 / 8 * (m : ℝ) := by
      have hm_real : (pullCountIco H s₀ n a ω : ℝ) = (m : ℝ) := by exact_mod_cast hm_eq
      rw [← hm_real, pullCountIco_def, Nat.cast_sum, rewardDevSum_def, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hfilter :
          (∑ j ∈ Finset.range n,
            if (s₀ ≤ j ∧ j < H) ∧ trajAc H (j + 1) ω = a then
              lam * (trajReward H (j + 1) ω - E.rewardMean a) - lam ^ 2 / 8 else 0) =
            ∑ j ∈ Finset.Ico s₀ n,
              if trajAc H (j + 1) ω = a then
                lam * (trajReward H (j + 1) ω - E.rewardMean a) - lam ^ 2 / 8 else 0 := by
        have hcongr_ite :
            (∑ j ∈ Finset.range n,
              if (s₀ ≤ j ∧ j < H) ∧ trajAc H (j + 1) ω = a then
                lam * (trajReward H (j + 1) ω - E.rewardMean a) - lam ^ 2 / 8 else 0) =
              ∑ j ∈ Finset.range n,
                if s₀ ≤ j then
                  if trajAc H (j + 1) ω = a then
                    lam * (trajReward H (j + 1) ω - E.rewardMean a) - lam ^ 2 / 8 else 0
                else 0 := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjH : j < H := lt_of_lt_of_le (Finset.mem_range.mp hj) hn_mem.2
          by_cases hsj : s₀ ≤ j <;> simp [hsj, hjH]
        rw [hcongr_ite, ← Finset.sum_filter (p := fun j ↦ s₀ ≤ j)]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        omega
      rw [hfilter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp [Nat.cast_one]
    rw [hsum_eq]
    have hsgn_sq : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have hlam2 : lam ^ 2 / 8 * (m : ℝ) = Real.log (1 / p) := by
      dsimp only [lam]
      rw [mul_pow, hsgn_sq, one_mul, Real.sq_sqrt (by positivity)]
      field_simp [hm_pos.ne']
    have hlam_mul : 2 * Real.log (1 / p) ≤ lam * rewardDevSum E H s₀ n a ω := by
      have hrew : lam * rewardDevSum E H s₀ n a ω =
          √(8 * Real.log (1 / p) / (m : ℝ)) * (sgn * rewardDevSum E H s₀ n a ω) := by
        dsimp only [lam]; ring
      rw [hrew]
      have hmul := mul_le_mul_of_nonneg_left hgt.le
        (Real.sqrt_nonneg (8 * Real.log (1 / p) / (m : ℝ)))
      have hsqrt_id :
          √(8 * Real.log (1 / p) / (m : ℝ)) * √((m : ℝ) * Real.log (1 / p) / 2) =
            2 * Real.log (1 / p) := by
        rw [← Real.sqrt_mul (by positivity)]
        have hcalc : (8 * Real.log (1 / p) / (m : ℝ)) * ((m : ℝ) * Real.log (1 / p) / 2) =
            (2 * Real.log (1 / p)) ^ 2 := by
          field_simp [hm_pos.ne']
          ring
        rw [hcalc, Real.sqrt_sq (by positivity)]
      linarith
    have hexp_ge :
        Real.log (1 / p) ≤ lam * rewardDevSum E H s₀ n a ω - lam ^ 2 / 8 * (m : ℝ) := by
      linarith
    calc 1 / p = Real.exp (Real.log (1 / p)) := (Real.exp_log (one_div_pos.mpr hp0)).symm
      _ ≤ Real.exp (lam * rewardDevSum E H s₀ n a ω - lam ^ 2 / 8 * (m : ℝ)) :=
          Real.exp_le_exp.mpr hexp_ge
  exact (measureReal_mono hsub (measure_ne_top μ _)).trans (hville.trans_eq (by simp))

/-- **One-sided simultaneous Hoeffding–Ville reward concentration (upper tail)**
(`proof-lb.tex:410`): for `s₀ H : ℕ`, arm `a`, and `p ∈ (0, 1)`,
$$\mathbb{P}\Big(\exists n \in [s_0, H],\;
\sum_{j=s_0+1}^n (R_j - r(a))\mathds{1}\{a^{\mathsf{ac}}_j = a\} >
\sqrt{\tfrac{1}{2} N^{\mathsf{ac}}_{s_0+1..n}(a) \log(1/p)}\Big) \le H \cdot p.$$ -/
theorem prob_exists_rewardDevSum_gt_le (E : TrustAwareBanditEnv K) (pol : AdmissiblePolicy K)
    {H s₀ : ℕ} (a : Fin K) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (banditTrajMeasure E pol H).real {ω | ∃ n ∈ Finset.Icc s₀ H,
        √((pullCountIco H s₀ n a ω : ℝ) * Real.log (1 / p) / 2) <
          rewardDevSum E H s₀ n a ω} ≤ (H : ℝ) * p := by
  let μ := banditTrajMeasure E pol H
  have hsub :
      {ω | ∃ n ∈ Finset.Icc s₀ H,
          √((pullCountIco H s₀ n a ω : ℝ) * Real.log (1 / p) / 2) <
            rewardDevSum E H s₀ n a ω} ⊆
        ⋃ m ∈ Finset.Icc 1 H, {ω | ∃ n ∈ Finset.Icc s₀ H,
          pullCountIco H s₀ n a ω = m ∧
          √((m : ℝ) * Real.log (1 / p) / 2) < 1 * rewardDevSum E H s₀ n a ω} := by
    rintro ω ⟨n, hn, hgt⟩
    refine Set.mem_iUnion₂.mpr ⟨pullCountIco H s₀ n a ω, Finset.mem_Icc.mpr ⟨?_, ?_⟩,
      ⟨n, hn, rfl, by simpa using hgt⟩⟩
    · by_contra h0
      have h0' : pullCountIco H s₀ n a ω = 0 := by omega
      rw [h0', rewardDevSum_eq_zero_of_pullCountIco_zero E H s₀ n a ω h0'] at hgt
      simp at hgt
    · exact (pullCountIco_le_sub H s₀ n a ω).trans (by have := (Finset.mem_Icc.mp hn).2; omega)
  calc μ.real {ω | ∃ n ∈ Finset.Icc s₀ H,
          √((pullCountIco H s₀ n a ω : ℝ) * Real.log (1 / p) / 2) <
            rewardDevSum E H s₀ n a ω}
      ≤ μ.real (⋃ m ∈ Finset.Icc 1 H, {ω | ∃ n ∈ Finset.Icc s₀ H,
          pullCountIco H s₀ n a ω = m ∧
          √((m : ℝ) * Real.log (1 / p) / 2) < 1 * rewardDevSum E H s₀ n a ω}) :=
        measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ m ∈ Finset.Icc 1 H, μ.real {ω | ∃ n ∈ Finset.Icc s₀ H,
          pullCountIco H s₀ n a ω = m ∧
          √((m : ℝ) * Real.log (1 / p) / 2) < 1 * rewardDevSum E H s₀ n a ω} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _m ∈ Finset.Icc 1 H, p := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        exact prob_exists_pullCountIco_eq_and_rewardDevSum_gt_le E pol
          (Finset.mem_Icc.mp hm).1 a hp0 hp1 1 (Or.inl rfl)
    _ = (H : ℝ) * p := by simp [Nat.card_Icc]

/-- **One-sided simultaneous Hoeffding–Ville reward concentration (lower tail)**:
for `s₀ H : ℕ`, arm `a`, and `p ∈ (0, 1)`,
$$\mathbb{P}\Big(\exists n \in [s_0, H],\;
-\sum_{j=s_0+1}^n (R_j - r(a))\mathds{1}\{a^{\mathsf{ac}}_j = a\} >
\sqrt{\tfrac{1}{2} N^{\mathsf{ac}}_{s_0+1..n}(a) \log(1/p)}\Big) \le H \cdot p.$$ -/
theorem prob_exists_neg_rewardDevSum_gt_le (E : TrustAwareBanditEnv K) (pol : AdmissiblePolicy K)
    {H s₀ : ℕ} (a : Fin K) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (banditTrajMeasure E pol H).real {ω | ∃ n ∈ Finset.Icc s₀ H,
        √((pullCountIco H s₀ n a ω : ℝ) * Real.log (1 / p) / 2) <
          -rewardDevSum E H s₀ n a ω} ≤ (H : ℝ) * p := by
  let μ := banditTrajMeasure E pol H
  have hsub :
      {ω | ∃ n ∈ Finset.Icc s₀ H,
          √((pullCountIco H s₀ n a ω : ℝ) * Real.log (1 / p) / 2) <
            -rewardDevSum E H s₀ n a ω} ⊆
        ⋃ m ∈ Finset.Icc 1 H, {ω | ∃ n ∈ Finset.Icc s₀ H,
          pullCountIco H s₀ n a ω = m ∧
          √((m : ℝ) * Real.log (1 / p) / 2) < (-1) * rewardDevSum E H s₀ n a ω} := by
    rintro ω ⟨n, hn, hgt⟩
    refine Set.mem_iUnion₂.mpr ⟨pullCountIco H s₀ n a ω, Finset.mem_Icc.mpr ⟨?_, ?_⟩,
      ⟨n, hn, rfl, by simpa using hgt⟩⟩
    · by_contra h0
      have h0' : pullCountIco H s₀ n a ω = 0 := by omega
      rw [h0', rewardDevSum_eq_zero_of_pullCountIco_zero E H s₀ n a ω h0'] at hgt
      simp at hgt
    · exact (pullCountIco_le_sub H s₀ n a ω).trans (by have := (Finset.mem_Icc.mp hn).2; omega)
  calc μ.real {ω | ∃ n ∈ Finset.Icc s₀ H,
          √((pullCountIco H s₀ n a ω : ℝ) * Real.log (1 / p) / 2) <
            -rewardDevSum E H s₀ n a ω}
      ≤ μ.real (⋃ m ∈ Finset.Icc 1 H, {ω | ∃ n ∈ Finset.Icc s₀ H,
          pullCountIco H s₀ n a ω = m ∧
          √((m : ℝ) * Real.log (1 / p) / 2) < (-1) * rewardDevSum E H s₀ n a ω}) :=
        measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ m ∈ Finset.Icc 1 H, μ.real {ω | ∃ n ∈ Finset.Icc s₀ H,
          pullCountIco H s₀ n a ω = m ∧
          √((m : ℝ) * Real.log (1 / p) / 2) < (-1) * rewardDevSum E H s₀ n a ω} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _m ∈ Finset.Icc 1 H, p := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        exact prob_exists_pullCountIco_eq_and_rewardDevSum_gt_le E pol
          (Finset.mem_Icc.mp hm).1 a hp0 hp1 (-1) (Or.inr rfl)
    _ = (H : ℝ) * p := by simp [Nat.card_Icc]

/-- **Two-sided simultaneous Hoeffding–Ville reward concentration over all arms (Eq. (36),
`proof-ub.tex:337, 382`)**: for `s₀ H : ℕ` and `p ∈ (0, 1)`,
$$\mathbb{P}\Big(\exists a \in [K],\; \exists n \in [s_0, H],\;
\big|\mathrm{rewardDevSum}(E, H, s_0, n, a)\big| >
\sqrt{\tfrac{1}{2} N^{\mathsf{ac}}_{s_0+1..n}(a) \log(1/p)}\Big) \le 2 K H p.$$ -/
theorem prob_exists_abs_rewardDevSum_gt_le (E : TrustAwareBanditEnv K) (pol : AdmissiblePolicy K)
    {H s₀ : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (banditTrajMeasure E pol H).real {ω | ∃ a : Fin K, ∃ n ∈ Finset.Icc s₀ H,
        √((pullCountIco H s₀ n a ω : ℝ) * Real.log (1 / p) / 2) <
          |rewardDevSum E H s₀ n a ω|} ≤ 2 * (K : ℝ) * (H : ℝ) * p := by
  let μ := banditTrajMeasure E pol H
  let E_arm : Fin K → Set (BanditHist K H) := fun a ↦
    {ω | ∃ n ∈ Finset.Icc s₀ H,
        √((pullCountIco H s₀ n a ω : ℝ) * Real.log (1 / p) / 2) < rewardDevSum E H s₀ n a ω} ∪
    {ω | ∃ n ∈ Finset.Icc s₀ H,
        √((pullCountIco H s₀ n a ω : ℝ) * Real.log (1 / p) / 2) < -rewardDevSum E H s₀ n a ω}
  have hsub :
      {ω | ∃ a : Fin K, ∃ n ∈ Finset.Icc s₀ H,
          √((pullCountIco H s₀ n a ω : ℝ) * Real.log (1 / p) / 2) <
            |rewardDevSum E H s₀ n a ω|} ⊆ ⋃ a : Fin K, E_arm a := by
    rintro ω ⟨a, n, hn, hgt⟩
    refine Set.mem_iUnion.mpr ⟨a, ?_⟩
    rcases lt_abs.mp hgt with hpos | hneg
    · exact Or.inl ⟨n, hn, hpos⟩
    · exact Or.inr ⟨n, hn, hneg⟩
  calc μ.real {ω | ∃ a : Fin K, ∃ n ∈ Finset.Icc s₀ H,
          √((pullCountIco H s₀ n a ω : ℝ) * Real.log (1 / p) / 2) <
            |rewardDevSum E H s₀ n a ω|}
      ≤ μ.real (⋃ a : Fin K, E_arm a) := measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ a : Fin K, μ.real (E_arm a) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _a : Fin K, (2 * ((H : ℝ) * p)) := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        calc μ.real (E_arm a)
            ≤ μ.real {ω | ∃ n ∈ Finset.Icc s₀ H,
                √((pullCountIco H s₀ n a ω : ℝ) * Real.log (1 / p) / 2) <
                  rewardDevSum E H s₀ n a ω} +
              μ.real {ω | ∃ n ∈ Finset.Icc s₀ H,
                √((pullCountIco H s₀ n a ω : ℝ) * Real.log (1 / p) / 2) <
                  -rewardDevSum E H s₀ n a ω} := measureReal_union_le _ _
          _ ≤ (H : ℝ) * p + (H : ℝ) * p := add_le_add
              (prob_exists_rewardDevSum_gt_le E pol a hp0 hp1)
              (prob_exists_neg_rewardDevSum_gt_le E pol a hp0 hp1)
          _ = 2 * ((H : ℝ) * p) := by ring
    _ = 2 * (K : ℝ) * (H : ℝ) * p := by
        simp [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]; ring

/-- Specialization of `prob_exists_abs_rewardDevSum_gt_le` to `p = H ^ (-2)` (`2 ≤ H`), matching
Eqs. (36)–(37) (`\label{eq:event-tarc}`, `proof-ub.tex:337, 382`). -/
theorem prob_exists_abs_rewardDevSum_gt_log_le (E : TrustAwareBanditEnv K)
    (pol : AdmissiblePolicy K) {H s₀ : ℕ} (hH : 2 ≤ H) :
    (banditTrajMeasure E pol H).real {ω | ∃ a : Fin K, ∃ n ∈ Finset.Icc s₀ H,
        √((pullCountIco H s₀ n a ω : ℝ) * Real.log (H : ℝ)) <
          |rewardDevSum E H s₀ n a ω|} ≤ 2 * (K : ℝ) / (H : ℝ) := by
  have hH_gt1 : (1 : ℝ) < H := by exact_mod_cast (by omega : 1 < H)
  have hp0 : (0 : ℝ) < 1 / (H : ℝ) ^ 2 := by positivity
  have hp1 : 1 / (H : ℝ) ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith
  have hlog : Real.log (1 / (1 / (H : ℝ) ^ 2)) / 2 = Real.log (H : ℝ) := by
    rw [one_div_one_div, Real.log_pow]
    ring
  have hmain := prob_exists_abs_rewardDevSum_gt_le E pol (H := H) (s₀ := s₀) hp0 hp1
  simp_rw [mul_div_assoc, hlog] at hmain
  refine hmain.trans_eq ?_
  have hH_ne : (H : ℝ) ≠ 0 := by linarith
  field_simp [hH_ne]

/-- Specialization of `prob_exists_rewardDevSum_gt_le` to `p = H ^ (-4)` (`2 ≤ H`) for
controlling the empirical reward upper deviation of arm `a` in Theorem 1 (`proof-lb.tex:410`). -/
theorem prob_exists_rewardDevSum_gt_two_mul_log_le (E : TrustAwareBanditEnv K)
    (pol : AdmissiblePolicy K) {H : ℕ} (hH : 2 ≤ H) (a : Fin K) :
    (banditTrajMeasure E pol H).real {ω | ∃ n ∈ Finset.Icc 0 H,
        √(2 * (pullCountIco H 0 n a ω : ℝ) * Real.log (H : ℝ)) <
          rewardDevSum E H 0 n a ω} ≤ 1 / (H : ℝ) ^ 3 := by
  have hH_gt1 : (1 : ℝ) < H := by exact_mod_cast (by omega : 1 < H)
  have hp0 : (0 : ℝ) < 1 / (H : ℝ) ^ 4 := by positivity
  have hp1 : 1 / (H : ℝ) ^ 4 < 1 := by
    rw [div_lt_one (by positivity)]
    have hH2 : (1 : ℝ) < (H : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hlog : Real.log (1 / (1 / (H : ℝ) ^ 4)) / 2 = 2 * Real.log (H : ℝ) := by
    rw [one_div_one_div, Real.log_pow]
    ring
  have hmain := prob_exists_rewardDevSum_gt_le E pol (H := H) (s₀ := 0) a hp0 hp1
  simp_rw [mul_div_assoc, hlog, ← mul_assoc, mul_comm _ (2 : ℝ)] at hmain
  refine hmain.trans_eq ?_
  have hH_ne : (H : ℝ) ≠ 0 := by linarith
  field_simp [hH_ne]

end RewardConcentration

end Papers.arxiv_2410_03651

end
