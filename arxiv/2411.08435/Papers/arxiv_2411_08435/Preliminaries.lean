module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Grand-Clément, Nian Si, Shengbo
   Wang, "Dynamic Programming-Compatible Uncertainty Sets in Robust Markov Decision Processes",
   arXiv:2411.08435v1, https://arxiv.org/abs/2411.08435v1, DOI:
   https://doi.org/10.1287/moor.2024.0760. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.RobustMDP.Compatibility
public import PaperLib.Probability.Decision.RobustMDP.History

/-!
# Preliminaries on Robust MDPs, Rectangular Extensions, Optimistic Evaluation, and Value Ordering

Formalization of Section 2 (`\label{sec:preliminaries}`) and Appendix B
(`\label{app:proof value functions}`) of Julien Grand-Clément, Nian Si, and Shengbo Wang,
*Dynamic Programming–Compatible Uncertainty Sets in Robust Markov Decision Processes*
(`arXiv:2411.08435v1`, `moor_arxiv.tex`), proved under standard Lean
axioms over `PaperLib.Probability.Decision.RobustMDP.{Basic,Bellman,Compatibility,History}`.

## Main declarations

- Expected returns & optimistic evaluation: `Papers.arxiv_2411_08435.rmdpExpectedReturn`,
  `Papers.arxiv_2411_08435.rmdpHistExpectedReturn`,
  `Papers.arxiv_2411_08435.rmdpNominalValue_neg`,
  `Papers.arxiv_2411_08435.rmdpExpectedReturn_neg`,
  `Papers.arxiv_2411_08435.rmdpHistValue_neg`,
  `Papers.arxiv_2411_08435.rmdpHistExpectedReturn_neg`,
  `Papers.arxiv_2411_08435.optimistic_policy_evaluation_eq_neg_sInf`,
  `Papers.arxiv_2411_08435.optimistic_hist_mdp_eq_sup_neg_sInf`,
  `Papers.arxiv_2411_08435.exists_isMinOn_rmdpExpectedReturn`,
  `Papers.arxiv_2411_08435.exists_isMaxOn_rmdpExpectedReturn`.
- Contraction iteration & value ordering:
  `Papers.arxiv_2411_08435.tendsto_iterate_rmdpSBellmanOp`,
  `Papers.arxiv_2411_08435.tendsto_iterate_rmdpSABellmanOp`,
  `Papers.arxiv_2411_08435.iterate_rmdpSBellmanOp_rmdpNominalValue_le`,
  `Papers.arxiv_2411_08435.iterate_rmdpSABellmanOp_rmdpSValue_le`,
  `Papers.arxiv_2411_08435.ordering_value_functions`,
  `Papers.arxiv_2411_08435.ordering_expected_returns`,
  `Papers.arxiv_2411_08435.expected_return_sandwich`.
- Rectangular extensions & evaluation: `Papers.arxiv_2411_08435.rectangular_extension_chain`,
  `Papers.arxiv_2411_08435.exists_rRectangularSet_of_isSARectangular`,
  `Papers.arxiv_2411_08435.isRRectangular_of_isSARectangular`,
  `Papers.arxiv_2411_08435.sum_mul_rmdpSValue_eq_sInf_rmdpExpectedReturn_sRectExt`,
  `Papers.arxiv_2411_08435.sum_mul_rmdpSAValue_eq_sInf_rmdpExpectedReturn_saRectExt`,
  `Papers.arxiv_2411_08435.exists_rmdpExpectedReturn_eq_rmdpSValue_sRectExt_of_isCompact`,
  `Papers.arxiv_2411_08435.exists_rmdpExpectedReturn_eq_rmdpSAValue_saRectExt_of_isCompact`,
  `Papers.arxiv_2411_08435.sInf_rmdpExpectedReturn_saRectExt_le_sRectExt`,
  `Papers.arxiv_2411_08435.sInf_rmdpExpectedReturn_sRectExt_le`.
- DP-compatibility characterizations, corner cases, downward implication, & optimistic corollary:
  `Papers.arxiv_2411_08435.isStronglySDPCompatible_iff_rmdpExpectedReturn`,
  `Papers.arxiv_2411_08435.isStronglySADPCompatible_iff_rmdpExpectedReturn`,
  `Papers.arxiv_2411_08435.isStronglySDPCompatible_iff_sInf_eq_sRectExt`,
  `Papers.arxiv_2411_08435.isStronglySADPCompatible_iff_sInf_eq_saRectExt`,
  `Papers.arxiv_2411_08435.isStronglySDPCompatible_iff_exists_isMinOn`,
  `Papers.arxiv_2411_08435.isStronglySADPCompatible_iff_exists_isMinOn`,
  `Papers.arxiv_2411_08435.isStronglySDPCompatible_of_isSRectangular`,
  `Papers.arxiv_2411_08435.isStronglySADPCompatible_of_isSARectangular`,
  `Papers.arxiv_2411_08435.sInf_rmdpExpectedReturn_zero_reward`,
  `Papers.arxiv_2411_08435.sInf_rmdpExpectedReturn_discount_zero_of_isStateActionReward`,
  `Papers.arxiv_2411_08435.eq_of_forall_isProbDist_sum_mul_eq`,
  `Papers.arxiv_2411_08435.isStronglySDPCompatible_of_isStronglySADPCompatible`,
  `Papers.arxiv_2411_08435.exists_isMinOn_rmdpSValue_of_isStronglySADPCompatible`,
  `Papers.arxiv_2411_08435.sSup_rmdpExpectedReturn_of_isStronglySDPCompatible`,
  `Papers.arxiv_2411_08435.sSup_rmdpExpectedReturn_of_isStronglySADPCompatible`.

## Source correspondence

Corresponds to `moor_arxiv.tex` Section 2
(`\label{sec:preliminaries}`) and Appendix B (`\label{app:proof value functions}`):
- `\eqref{eq:robust mdp}`, `\eqref{eq:value function}`, `\eqref{eq:operator T pi P}`,
  `\eqref{eq:policy evaluation}`: `ProbabilityTheory.rmdpHistValue`,
  `ProbabilityTheory.rmdpNominalBellmanOp`, `ProbabilityTheory.rmdpNominalValue`,
  `Papers.arxiv_2411_08435.rmdpExpectedReturn`,
  `Papers.arxiv_2411_08435.rmdpHistExpectedReturn`,
  `Papers.arxiv_2411_08435.exists_isMinOn_rmdpExpectedReturn`.
- `\eqref{eq:marginal sa}`, `\eqref{eq:r-rectangular uncertainty}`, `\eqref{eq:marginal s}`,
  `\eqref{eq:operator hat T pi}`, `\eqref{eq:operator T pi}`, `\eqref{eq:s-rectangular extension}`:
  `ProbabilityTheory.saMarginal`, `ProbabilityTheory.sMarginal`, `ProbabilityTheory.saRectExt`,
  `ProbabilityTheory.sRectExt`, `ProbabilityTheory.IsSARectangular`,
  `ProbabilityTheory.IsSRectangular`, `ProbabilityTheory.IsRRectangular`,
  `Papers.arxiv_2411_08435.rectangular_extension_chain`,
  `Papers.arxiv_2411_08435.exists_rRectangularSet_of_isSARectangular`,
  `Papers.arxiv_2411_08435.isRRectangular_of_isSARectangular`.
- `\label{lem:u pi solves PE on s-rec extension}`:
  `ProbabilityTheory.sum_mul_rmdpSValue_eq_sInf_sRectExt`,
  `ProbabilityTheory.sum_mul_rmdpSAValue_eq_sInf_saRectExt`,
  `Papers.arxiv_2411_08435.sum_mul_rmdpSValue_eq_sInf_rmdpExpectedReturn_sRectExt`,
  `Papers.arxiv_2411_08435.sum_mul_rmdpSAValue_eq_sInf_rmdpExpectedReturn_saRectExt`,
  `Papers.arxiv_2411_08435.exists_rmdpExpectedReturn_eq_rmdpSValue_sRectExt_of_isCompact`,
  `Papers.arxiv_2411_08435.exists_rmdpExpectedReturn_eq_rmdpSAValue_saRectExt_of_isCompact`.
- `\label{def:compatibility}`, `\eqref{eq:adv dpp intro srec}`, `\eqref{eq:adv dpp intro sarec}`,
  `\eqref{eq:bellman s rec}`: `ProbabilityTheory.IsStronglySDPCompatible`,
  `ProbabilityTheory.IsStronglySADPCompatible`,
  `Papers.arxiv_2411_08435.isStronglySDPCompatible_iff_rmdpExpectedReturn`,
  `Papers.arxiv_2411_08435.isStronglySADPCompatible_iff_rmdpExpectedReturn`,
  `Papers.arxiv_2411_08435.isStronglySDPCompatible_iff_sInf_eq_sRectExt`,
  `Papers.arxiv_2411_08435.isStronglySADPCompatible_iff_sInf_eq_saRectExt`,
  `Papers.arxiv_2411_08435.isStronglySDPCompatible_iff_exists_isMinOn`,
  `Papers.arxiv_2411_08435.isStronglySADPCompatible_iff_exists_isMinOn`,
  `Papers.arxiv_2411_08435.isStronglySDPCompatible_of_isSRectangular`,
  `Papers.arxiv_2411_08435.isStronglySADPCompatible_of_isSARectangular`,
  `Papers.arxiv_2411_08435.sInf_rmdpExpectedReturn_zero_reward`,
  `Papers.arxiv_2411_08435.sInf_rmdpExpectedReturn_discount_zero_of_isStateActionReward`.
- `\label{prop:sa tractable are s tractable}`:
  `Papers.arxiv_2411_08435.eq_of_forall_isProbDist_sum_mul_eq`,
  `Papers.arxiv_2411_08435.isStronglySDPCompatible_of_isStronglySADPCompatible`,
  `Papers.arxiv_2411_08435.exists_isMinOn_rmdpSValue_of_isStronglySADPCompatible`.
- `\eqref{eq:optimistic MDP}`, `\eqref{eq:policy evaluation - optimistic}`:
  `Papers.arxiv_2411_08435.rmdpExpectedReturn_neg`,
  `Papers.arxiv_2411_08435.optimistic_policy_evaluation_eq_neg_sInf`,
  `Papers.arxiv_2411_08435.optimistic_hist_mdp_eq_sup_neg_sInf`,
  `Papers.arxiv_2411_08435.sSup_rmdpExpectedReturn_of_isStronglySDPCompatible`,
  `Papers.arxiv_2411_08435.sSup_rmdpExpectedReturn_of_isStronglySADPCompatible`.
- `\eqref{eq:ordering u's}`, `\label{app:proof value functions}`, `\label{lem:ordering u's}`:
  `Papers.arxiv_2411_08435.tendsto_iterate_rmdpSBellmanOp`,
  `Papers.arxiv_2411_08435.tendsto_iterate_rmdpSABellmanOp`,
  `Papers.arxiv_2411_08435.iterate_rmdpSBellmanOp_rmdpNominalValue_le`,
  `Papers.arxiv_2411_08435.iterate_rmdpSABellmanOp_rmdpSValue_le`,
  `Papers.arxiv_2411_08435.ordering_value_functions`,
  `Papers.arxiv_2411_08435.ordering_expected_returns`,
  `Papers.arxiv_2411_08435.expected_return_sandwich`.
-/

public section

namespace Papers.arxiv_2411_08435

open scoped BigOperators Topology
open Finset Filter ProbabilityTheory

/-! ### 1. Expected Discounted Return and Optimistic Policy Evaluation -/

section ExpectedReturnAndOptimistic
variable {S A : Type*} [Fintype S] [Fintype A]

/-- Expected cumulative discounted return `R(π, P) := ∑ s, μ s * v^{π, P}(s)` of a stationary
policy `π` and transition kernel `P` under initial state weights `μ`. -/
noncomputable def rmdpExpectedReturn (r : S → A → S → ℝ) (γ : ℝ) (μ : S → ℝ)
    (π : S → A → ℝ) (P : S → A → S → ℝ) : ℝ := ∑ s, μ s * rmdpNominalValue r γ π P s
/-- Unapplied formula for `rmdpExpectedReturn`. -/
lemma rmdpExpectedReturn_def (r : S → A → S → ℝ) (γ : ℝ) (μ : S → ℝ) :
    rmdpExpectedReturn r γ μ = fun π P ↦ ∑ s, μ s * rmdpNominalValue r γ π P s := by rfl
/-- Evaluation formula for `rmdpExpectedReturn`. -/
@[simp, grind =] lemma rmdpExpectedReturn_apply (r : S → A → S → ℝ) (γ : ℝ) (μ : S → ℝ)
    (π : S → A → ℝ) (P : S → A → S → ℝ) :
    rmdpExpectedReturn r γ μ π P = ∑ s, μ s * rmdpNominalValue r γ π P s := by rfl

/-- Expected cumulative discounted return `∑ s, μ s * v^{π, P}(s)` of a history-dependent policy
`π` against a time-homogeneous transition kernel `P` under initial state weights `μ`. -/
noncomputable def rmdpHistExpectedReturn (r : S → A → S → ℝ) (γ : ℝ) (μ : S → ℝ)
    (π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ) (P : S → A → S → ℝ) : ℝ :=
  ∑ s, μ s * rmdpHistValue r γ π (stationaryHistAdversary P) s
/-- Unapplied formula for `rmdpHistExpectedReturn`. -/
lemma rmdpHistExpectedReturn_def (r : S → A → S → ℝ) (γ : ℝ) (μ : S → ℝ) :
    rmdpHistExpectedReturn r γ μ =
      fun π P ↦ ∑ s, μ s * rmdpHistValue r γ π (stationaryHistAdversary P) s := by rfl
/-- Evaluation formula for `rmdpHistExpectedReturn`. -/
@[simp, grind =] lemma rmdpHistExpectedReturn_apply (r : S → A → S → ℝ) (γ : ℝ) (μ : S → ℝ)
    (π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ) (P : S → A → S → ℝ) :
    rmdpHistExpectedReturn r γ μ π P =
      ∑ s, μ s * rmdpHistValue r γ π (stationaryHistAdversary P) s := by rfl

/-- Evaluating `rmdpHistExpectedReturn` on `stationaryHistPolicy π` recovers
`rmdpExpectedReturn`. -/
theorem rmdpHistExpectedReturn_stationaryHistPolicy (r : S → A → S → ℝ) (γ : ℝ)
    (μ : S → ℝ) (π : S → A → ℝ) (P : S → A → S → ℝ) :
    rmdpHistExpectedReturn r γ μ (stationaryHistPolicy π) P = rmdpExpectedReturn r γ μ π P := by
  simp [rmdpHistValue_stationary]

private lemma rmdpNominalBellmanOp_neg (r : S → A → S → ℝ) (γ : ℝ) (π : S → A → ℝ)
    (P : S → A → S → ℝ) (v : S → ℝ) :
    rmdpNominalBellmanOp (-r) γ π P (-v) = -rmdpNominalBellmanOp r γ π P v := by
  ext s; simp only [rmdpNominalBellmanOp_apply, Pi.neg_apply, ← Finset.sum_neg_distrib]
  refine sum_congr rfl fun a _ ↦ ?_; rw [← mul_neg, ← Finset.sum_neg_distrib]
  exact congr_arg (π s a * ·) (sum_congr rfl fun s' _ ↦ by ring)

/-- Flipping the sign of the reward tensor negates the nominal stationary value function. -/
@[simp] theorem rmdpNominalValue_neg (r : S → A → S → ℝ) (γ : ℝ) (π : S → A → ℝ)
    (P : S → A → S → ℝ) : rmdpNominalValue (-r) γ π P = -rmdpNominalValue r γ π P := by
  by_cases h : IsStationaryPolicy π ∧ IsMDPTransitionKernel P ∧ 0 ≤ γ ∧ γ < 1
  · obtain ⟨hπ, hP, hγ₀, hγ₁⟩ := h
    refine (eq_rmdpNominalValue_of_fixedPt (-r) hπ hP hγ₀ hγ₁ ?_).symm
    rw [rmdpNominalBellmanOp_neg, rmdpNominalBellmanOp_rmdpNominalValue r hπ hP hγ₀ hγ₁]
  · rw [rmdpNominalValue_of_not (-r) γ π P h, rmdpNominalValue_of_not r γ π P h, neg_zero]

/-- Flipping the sign of the reward tensor negates the expected discounted return. -/
theorem rmdpExpectedReturn_neg (r : S → A → S → ℝ) (γ : ℝ) (μ : S → ℝ)
    (π : S → A → ℝ) (P : S → A → S → ℝ) :
    rmdpExpectedReturn (-r) γ μ π P = -rmdpExpectedReturn r γ μ π P := by
  simp [rmdpExpectedReturn_apply, ← Finset.sum_neg_distrib]

/-- Flipping the sign of the reward tensor negates the history-dependent value function. -/
@[simp] theorem rmdpHistValue_neg (r : S → A → S → ℝ) (γ : ℝ)
    (π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ)
    (P : ∀ t : ℕ, (Fin t → S × A) → S → A → S → ℝ) :
    rmdpHistValue (-r) γ π P = -rmdpHistValue r γ π P := by
  by_cases h : IsHistPolicy π ∧ (∀ t hbar, IsMDPTransitionKernel (P t hbar)) ∧ 0 ≤ γ ∧ γ < 1
  · obtain ⟨hπ, hP, hγ₀, hγ₁⟩ := h; ext s
    rw [Pi.neg_apply, rmdpHistValue_eq_tsum (-r) hγ₀ hγ₁ hπ hP s,
      rmdpHistValue_eq_tsum r hγ₀ hγ₁ hπ hP s, ← tsum_neg]
    exact tsum_congr fun _ ↦ by
      simp only [rmdpStageExp_apply, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  · rw [rmdpHistValue_of_not (-r) γ π P h, rmdpHistValue_of_not r γ π P h, neg_zero]

/-- Flipping the sign of the reward tensor negates the history-dependent expected return. -/
theorem rmdpHistExpectedReturn_neg (r : S → A → S → ℝ) (γ : ℝ) (μ : S → ℝ)
    (π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ) (P : S → A → S → ℝ) :
    rmdpHistExpectedReturn (-r) γ μ π P = -rmdpHistExpectedReturn r γ μ π P := by
  simp [rmdpHistExpectedReturn_apply, ← Finset.sum_neg_distrib]

private lemma sSup_image_eq_neg_sInf_image_neg {α : Type*} (f : α → ℝ) (K : Set α) :
    sSup (f '' K) = -sInf ((fun x ↦ -f x) '' K) := by
  by_cases hne : K.Nonempty
  · by_cases hbdd : BddAbove (f '' K)
    · have hbdd' : BddBelow ((fun x ↦ -f x) '' K) := by
        obtain ⟨M, hM⟩ := hbdd
        exact ⟨-M, fun y ⟨x, hx, hy⟩ ↦ hy ▸ neg_le_neg (hM ⟨x, hx, rfl⟩)⟩
      refine le_antisymm ?_ ?_
      · refine csSup_le (hne.image f) fun y ⟨x, hx, hy⟩ ↦ ?_
        rw [← hy, le_neg]
        exact csInf_le hbdd' ⟨x, hx, rfl⟩
      · rw [neg_le]
        refine le_csInf (hne.image _) fun y ⟨x, hx, hy⟩ ↦ ?_
        rw [← hy, neg_le_neg_iff]
        exact le_csSup hbdd ⟨x, hx, rfl⟩
    · have hbdd' : ¬ BddBelow ((fun x ↦ -f x) '' K) := by
        rintro ⟨m, hm⟩
        exact hbdd ⟨-m, fun y ⟨x, hx, hy⟩ ↦ hy ▸ le_neg.mp (hm ⟨x, hx, rfl⟩)⟩
      rw [Real.sSup_of_not_bddAbove hbdd, Real.sInf_of_not_bddBelow hbdd', neg_zero]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Set.image_empty,
      Real.sSup_empty, Real.sInf_empty, neg_zero]

/-- Optimistic policy evaluation reduces to classical worst-case policy evaluation at `-r`. -/
theorem optimistic_policy_evaluation_eq_neg_sInf (Ps : Set (S → A → S → ℝ)) (r : S → A → S → ℝ)
    (γ : ℝ) (μ : S → ℝ) (π : S → A → ℝ) :
    sSup ((fun P ↦ rmdpExpectedReturn r γ μ π P) '' Ps) =
      -sInf ((fun P ↦ rmdpExpectedReturn (-r) γ μ π P) '' Ps) := by
  simp_rw [rmdpExpectedReturn_neg]; exact sSup_image_eq_neg_sInf_image_neg _ Ps

/-- Optimistic history-dependent robust MDP evaluation rewrites inner kernel maximization as
negated worst-case policy evaluation at `-r`. -/
theorem optimistic_hist_mdp_eq_sup_neg_sInf (Ps : Set (S → A → S → ℝ)) (r : S → A → S → ℝ)
    (γ : ℝ) (μ : S → ℝ) :
    sSup ((fun π ↦ sSup ((fun P ↦ rmdpHistExpectedReturn r γ μ π P) '' Ps)) '' histPolicySet S A) =
      sSup ((fun π ↦ -sInf ((fun P ↦ rmdpHistExpectedReturn (-r) γ μ π P) '' Ps)) ''
        histPolicySet S A) :=
  congr_arg sSup <| Set.image_congr fun π _ ↦ by
    simp_rw [rmdpHistExpectedReturn_neg]; exact sSup_image_eq_neg_sInf_image_neg _ Ps

/-- On a nonempty compact MDP kernel set, worst-case policy evaluation attains its minimum. -/
theorem exists_isMinOn_rmdpExpectedReturn {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hc : IsCompact Ps) (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {π : S → A → ℝ} (hπ : IsStationaryPolicy π) (μ : S → ℝ) :
    ∃ P ∈ Ps, IsMinOn (rmdpExpectedReturn r γ μ π) Ps P ∧
      rmdpExpectedReturn r γ μ π P = sInf ((fun Q ↦ rmdpExpectedReturn r γ μ π Q) '' Ps) := by
  have hcont : ContinuousOn (rmdpExpectedReturn r γ μ π) Ps := by
    simpa only [rmdpExpectedReturn_def] using
      (continuousOn_sum_mul_rmdpNominalValue r hπ hγ₀ hγ₁ μ).mono (isMDPKernelSet_iff_subset.mp hPs)
  obtain ⟨P, hP, hmin⟩ := hc.exists_isMinOn hPs_ne hcont
  have hbdd : BddBelow ((fun Q ↦ rmdpExpectedReturn r γ μ π Q) '' Ps) := by
    simpa only [rmdpExpectedReturn_apply] using
      bddBelow_image_sum_mul_rmdpNominalValue hPs r hπ hγ₀ hγ₁ μ
  exact ⟨P, hP, hmin, le_antisymm (le_csInf (hPs_ne.image _) fun _ ⟨Q, hQ, h⟩ ↦ h ▸ hmin hQ)
    (csInf_le hbdd ⟨P, hP, rfl⟩)⟩

/-- On a nonempty compact MDP kernel set, optimistic policy evaluation attains its maximum. -/
theorem exists_isMaxOn_rmdpExpectedReturn {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hc : IsCompact Ps) (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {π : S → A → ℝ} (hπ : IsStationaryPolicy π) (μ : S → ℝ) :
    ∃ P ∈ Ps, IsMaxOn (rmdpExpectedReturn r γ μ π) Ps P ∧
      rmdpExpectedReturn r γ μ π P = sSup ((fun Q ↦ rmdpExpectedReturn r γ μ π Q) '' Ps) := by
  have hcont : ContinuousOn (rmdpExpectedReturn r γ μ π) Ps := by
    simpa only [rmdpExpectedReturn_def] using
      (continuousOn_sum_mul_rmdpNominalValue r hπ hγ₀ hγ₁ μ).mono (isMDPKernelSet_iff_subset.mp hPs)
  obtain ⟨P, hP, hmax⟩ := hc.exists_isMaxOn hPs_ne hcont
  have hbdd : BddAbove ((fun Q ↦ rmdpExpectedReturn r γ μ π Q) '' Ps) := by
    simpa only [rmdpExpectedReturn_apply] using
      bddAbove_image_sum_mul_rmdpNominalValue hPs r hπ hγ₀ hγ₁ μ
  exact ⟨P, hP, hmax, le_antisymm (le_csSup hbdd ⟨P, hP, rfl⟩)
    (csSup_le (hPs_ne.image _) fun _ ⟨Q, hQ, h⟩ ↦ h ▸ hmax hQ)⟩
end ExpectedReturnAndOptimistic

/-! ### 2. Contraction Iteration and Ordering of Value Functions -/

section ValueFunctionOrdering
variable {S A : Type*} [Fintype S] [Fintype A]

/-- Fixed-point iteration of `rmdpSBellmanOp` converges from any `v₀` to `rmdpSValue`. -/
theorem tendsto_iterate_rmdpSBellmanOp {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) (v₀ : S → ℝ) :
    Tendsto (fun k : ℕ ↦ (rmdpSBellmanOp Ps r γ π)^[k] v₀) atTop (𝓝 (rmdpSValue Ps r γ π)) := by
  let cf := contractingWith_rmdpSBellmanOp hPs_ne hPs r hγ₀ hγ₁ hπ
  exact (eq_rmdpSValue_of_fixedPt hPs_ne hPs r hγ₀ hγ₁ hπ cf.fixedPoint_isFixedPt) ▸
    cf.tendsto_iterate_fixedPoint v₀

/-- Fixed-point iteration of `rmdpSABellmanOp` converges from any `v₀` to `rmdpSAValue`. -/
theorem tendsto_iterate_rmdpSABellmanOp {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) (v₀ : S → ℝ) :
    Tendsto (fun k : ℕ ↦ (rmdpSABellmanOp Ps r γ π)^[k] v₀) atTop (𝓝 (rmdpSAValue Ps r γ π)) := by
  let cf := contractingWith_rmdpSABellmanOp hPs_ne hPs r hγ₀ hγ₁ hπ
  exact (eq_rmdpSAValue_of_fixedPt hPs_ne hPs r hγ₀ hγ₁ hπ cf.fixedPoint_isFixedPt) ▸
    cf.tendsto_iterate_fixedPoint v₀

/-- Iterating `rmdpSBellmanOp` from `rmdpNominalValue r γ π P` (`P ∈ Ps`) stays `≤ v^{π, P}`. -/
theorem iterate_rmdpSBellmanOp_rmdpNominalValue_le {Ps : Set (S → A → S → ℝ)}
    (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) {P : S → A → S → ℝ} (hP : P ∈ Ps) (k : ℕ) :
    (rmdpSBellmanOp Ps r γ π)^[k] (rmdpNominalValue r γ π P) ≤ rmdpNominalValue r γ π P := by
  have hstep : rmdpSBellmanOp Ps r γ π (rmdpNominalValue r γ π P) ≤ rmdpNominalValue r γ π P :=
    (rmdpSBellmanOp_le_nominal hPs r γ π _ hP).trans_eq
      (rmdpNominalBellmanOp_rmdpNominalValue r hπ (isMDPKernelSet_iff.mp hPs P hP) hγ₀ hγ₁)
  induction k with
  | zero => exact le_rfl
  | succ m ihm =>
      exact Function.iterate_succ_apply' _ m _ ▸
        (rmdpSBellmanOp_mono ⟨P, hP⟩ hPs r hγ₀ hπ ihm).trans hstep

/-- Iterating `rmdpSABellmanOp` from `rmdpSValue Ps r γ π` stays `≤ rmdpSValue Ps r γ π`. -/
theorem iterate_rmdpSABellmanOp_rmdpSValue_le {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) (k : ℕ) :
    (rmdpSABellmanOp Ps r γ π)^[k] (rmdpSValue Ps r γ π) ≤ rmdpSValue Ps r γ π := by
  have hstep := rmdpSABellmanOp_rmdpSValue_le_rmdpSValue hPs_ne hPs r hγ₀ hγ₁ hπ
  induction k with
  | zero => exact le_rfl
  | succ m ihm =>
      exact Function.iterate_succ_apply' _ m _ ▸
        (rmdpSABellmanOp_mono hPs_ne hPs r hγ₀ hπ ihm).trans hstep

/-- For every stationary policy `π` and transition kernel `P ∈ Ps`, `û^π ≤ u^π ≤ v^{π, P}`. -/
theorem ordering_value_functions {Ps : Set (S → A → S → ℝ)} (hPs : IsMDPKernelSet Ps)
    (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) {P : S → A → S → ℝ} (hP : P ∈ Ps) :
    rmdpSAValue Ps r γ π ≤ rmdpSValue Ps r γ π ∧
      rmdpSValue Ps r γ π ≤ rmdpNominalValue r γ π P :=
  ⟨rmdpSAValue_le_rmdpSValue ⟨P, hP⟩ hPs r hγ₀ hγ₁ hπ,
    rmdpSValue_le_rmdpNominalValue ⟨P, hP⟩ hPs r hγ₀ hγ₁ hπ hP⟩

/-- Under nonnegative initial state weights `μ`, `∑ s, μ s * û^π(s) ≤ ∑ s, μ s * u^π(s) ≤ R(π, P)`
for every stationary policy `π` and transition kernel `P ∈ Ps`. -/
theorem ordering_expected_returns {Ps : Set (S → A → S → ℝ)} (hPs : IsMDPKernelSet Ps)
    (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {μ : S → ℝ} (hμ : ∀ s, 0 ≤ μ s)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) {P : S → A → S → ℝ} (hP : P ∈ Ps) :
    ∑ s, μ s * rmdpSAValue Ps r γ π s ≤ ∑ s, μ s * rmdpSValue Ps r γ π s ∧
      ∑ s, μ s * rmdpSValue Ps r γ π s ≤ rmdpExpectedReturn r γ μ π P := by
  obtain ⟨h1, h2⟩ := ordering_value_functions hPs r hγ₀ hγ₁ hπ hP
  exact ⟨sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (h1 s) (hμ s),
    by rw [rmdpExpectedReturn_apply]; exact sum_le_sum fun s _ ↦
      mul_le_mul_of_nonneg_left (h2 s) (hμ s)⟩

/-- Under nonnegative initial weights `μ`, `∑ s, μ s * û^π(s) ≤ ∑ s, μ s * u^π(s)` and
`∑ s, μ s * u^π(s) ≤ inf_{P ∈ Ps} R(π, P)`. -/
theorem expected_return_sandwich {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {μ : S → ℝ} (hμ : ∀ s, 0 ≤ μ s) {π : S → A → ℝ} (hπ : IsStationaryPolicy π) :
    ∑ s, μ s * rmdpSAValue Ps r γ π s ≤ ∑ s, μ s * rmdpSValue Ps r γ π s ∧
      ∑ s, μ s * rmdpSValue Ps r γ π s ≤
        sInf ((fun P ↦ rmdpExpectedReturn r γ μ π P) '' Ps) :=
  ⟨sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
      (rmdpSAValue_le_rmdpSValue hPs_ne hPs r hγ₀ hγ₁ hπ s) (hμ s),
    le_csInf (hPs_ne.image _) fun _ ⟨_, hP, h⟩ ↦ h ▸
      (ordering_expected_returns hPs r hγ₀ hγ₁ hμ hπ hP).2⟩
end ValueFunctionOrdering

/-! ### 3. Rectangular Extensions, `r`-Rectangular Reformulation, and Policy Evaluation -/

section RectangularExtensions
variable {S A : Type*}

/-- Inclusion chain `Ps ⊆ sRectExt Ps ⊆ saRectExt Ps`, idempotence of both rectangular extension
operators, and fixed-point characterizations of `IsSRectangular` and `IsSARectangular`. -/
theorem rectangular_extension_chain (Ps : Set (S → A → S → ℝ)) :
    (Ps ⊆ sRectExt Ps ∧ sRectExt Ps ⊆ saRectExt Ps) ∧
      (sRectExt (sRectExt Ps) = sRectExt Ps ∧ saRectExt (saRectExt Ps) = saRectExt Ps) ∧
      (IsSRectangular Ps ↔ Ps = sRectExt Ps) ∧ (IsSARectangular Ps ↔ Ps = saRectExt Ps) :=
  ⟨⟨subset_sRectExt Ps, sRectExt_subset_saRectExt Ps⟩,
    ⟨sRectExt_sRectExt Ps, saRectExt_saRectExt Ps⟩, isSRectangular_iff, isSARectangular_iff⟩

/-- Every `(s, a)`-rectangular MDP kernel set on finite state and action spaces can be written as
an `rRectangularSet` with `r = card S * card A` factors. -/
theorem exists_rRectangularSet_of_isSARectangular [Fintype S] [Fintype A]
    {Ps : Set (S → A → S → ℝ)} (hPs : IsMDPKernelSet Ps) (hSA : IsSARectangular Ps) :
    ∃ (u : S → A → Fin (Fintype.card S * Fintype.card A) → ℝ)
      (W : Fin (Fintype.card S * Fintype.card A) → Set (S → ℝ)),
      (∀ s a, IsProbDist (u s a)) ∧ (∀ i, W i ⊆ probDistSet S) ∧
      Ps = rRectangularSet (Fintype.card S * Fintype.card A) u W := by
  classical
  let e := (Fintype.equivFin (S × A)).trans (finCongr (Fintype.card_prod S A))
  let u : S → A → Fin (Fintype.card S * Fintype.card A) → ℝ :=
    fun s a i ↦ if i = e (s, a) then 1 else 0
  let W : Fin (Fintype.card S * Fintype.card A) → Set (S → ℝ) :=
    fun i ↦ saMarginal Ps (e.symm i).1 (e.symm i).2
  have hu : ∀ s a, IsProbDist (u s a) := fun s a ↦
    isProbDist_iff.mpr ⟨fun i ↦ by dsimp [u]; split_ifs <;> norm_num, by simp [u]⟩
  refine ⟨u, W, hu, fun i ↦ hPs.saMarginal_subset _ _, ?_⟩
  rw [isSARectangular_iff.mp hSA]; ext P
  simp only [mem_saRectExt_iff, mem_rRectangularSet_iff, Set.mem_univ_pi]
  refine ⟨fun hP ↦ ⟨fun i ↦ P (e.symm i).1 (e.symm i).2, fun i ↦ hP _ _, fun s a s' ↦ by simp [u]⟩,
    fun ⟨w, hw, hP⟩ s a ↦ ?_⟩
  have hPsa : P s a = w (e (s, a)) := by ext s'; rw [hP s a s']; simp [u]
  simpa [W, hPsa] using hw (e (s, a))

/-- Every `(s, a)`-rectangular MDP kernel set on nonempty finite state and action spaces is
`r`-rectangular. -/
theorem isRRectangular_of_isSARectangular [Fintype S] [Finite A] [Nonempty S] [Nonempty A]
    {Ps : Set (S → A → S → ℝ)} (hPs : IsMDPKernelSet Ps) (hSA : IsSARectangular Ps) :
    IsRRectangular Ps := by
  let _ := Fintype.ofFinite A
  obtain ⟨u, W, hu, hW, hEq⟩ := exists_rRectangularSet_of_isSARectangular hPs hSA
  exact isRRectangular_iff.mpr ⟨Fintype.card S * Fintype.card A,
    Nat.mul_pos Fintype.card_pos Fintype.card_pos, u, W, hu, hW, hEq⟩

/-- `u^π` evaluates worst-case expected return over `sRectExt Ps`. -/
theorem sum_mul_rmdpSValue_eq_sInf_rmdpExpectedReturn_sRectExt [Fintype S] [Fintype A]
    {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps)
    (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) {μ : S → ℝ} (hμ : IsProbDist μ) :
    ∑ s, μ s * rmdpSValue Ps r γ π s =
      sInf ((fun P ↦ rmdpExpectedReturn r γ μ π P) '' sRectExt Ps) := by
  simpa only [rmdpExpectedReturn_apply] using
    sum_mul_rmdpSValue_eq_sInf_sRectExt hPs_ne hPs r hγ₀ hγ₁ hπ hμ

/-- `û^π` evaluates worst-case expected return over `saRectExt Ps`. -/
theorem sum_mul_rmdpSAValue_eq_sInf_rmdpExpectedReturn_saRectExt [Fintype S] [Fintype A]
    {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps)
    (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) {μ : S → ℝ} (hμ : IsProbDist μ) :
    ∑ s, μ s * rmdpSAValue Ps r γ π s =
      sInf ((fun P ↦ rmdpExpectedReturn r γ μ π P) '' saRectExt Ps) := by
  simpa only [rmdpExpectedReturn_apply] using
    sum_mul_rmdpSAValue_eq_sInf_saRectExt hPs_ne hPs r hγ₀ hγ₁ hπ hμ

/-- Compact attainment in `sRectExt Ps` for `rmdpSValue` and `rmdpExpectedReturn`. -/
theorem exists_rmdpExpectedReturn_eq_rmdpSValue_sRectExt_of_isCompact [Fintype S] [Fintype A]
    {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty) (hc : IsCompact Ps)
    (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) :
    ∃ P ∈ sRectExt Ps, rmdpNominalValue r γ π P = rmdpSValue Ps r γ π ∧
      ∀ μ : S → ℝ, IsProbDist μ → rmdpExpectedReturn r γ μ π P =
        sInf ((fun Q ↦ rmdpExpectedReturn r γ μ π Q) '' sRectExt Ps) := by
  obtain ⟨P, hP, hval⟩ := exists_eq_rmdpSValue_sRectExt_of_isCompact hPs_ne hc hPs r hγ₀ hγ₁ hπ
  exact ⟨P, hP, hval, fun μ hμ ↦ by rw [rmdpExpectedReturn_apply, hval,
    sum_mul_rmdpSValue_eq_sInf_rmdpExpectedReturn_sRectExt hPs_ne hPs r hγ₀ hγ₁ hπ hμ]⟩

/-- Compact attainment in `saRectExt Ps` for `rmdpSAValue` and `rmdpExpectedReturn`. -/
theorem exists_rmdpExpectedReturn_eq_rmdpSAValue_saRectExt_of_isCompact [Fintype S] [Fintype A]
    {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty) (hc : IsCompact Ps)
    (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) :
    ∃ P ∈ saRectExt Ps, rmdpNominalValue r γ π P = rmdpSAValue Ps r γ π ∧
      ∀ μ : S → ℝ, IsProbDist μ → rmdpExpectedReturn r γ μ π P =
        sInf ((fun Q ↦ rmdpExpectedReturn r γ μ π Q) '' saRectExt Ps) := by
  obtain ⟨P, hP, hval⟩ := exists_eq_rmdpSAValue_saRectExt_of_isCompact hPs_ne hc hPs r hγ₀ hγ₁ hπ
  exact ⟨P, hP, hval, fun μ hμ ↦ by rw [rmdpExpectedReturn_apply, hval,
    sum_mul_rmdpSAValue_eq_sInf_rmdpExpectedReturn_saRectExt hPs_ne hPs r hγ₀ hγ₁ hπ hμ]⟩

/-- Worst-case expected return over `saRectExt Ps` is at most that over `sRectExt Ps`. -/
theorem sInf_rmdpExpectedReturn_saRectExt_le_sRectExt [Fintype S] [Fintype A]
    {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps)
    (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) (μ : S → ℝ) :
    sInf ((fun P ↦ rmdpExpectedReturn r γ μ π P) '' saRectExt Ps) ≤
      sInf ((fun P ↦ rmdpExpectedReturn r γ μ π P) '' sRectExt Ps) := by
  have hbdd : BddBelow ((fun P ↦ rmdpExpectedReturn r γ μ π P) '' saRectExt Ps) := by
    simpa only [rmdpExpectedReturn_apply] using
      bddBelow_image_sum_mul_rmdpNominalValue hPs.saRectExt r hπ hγ₀ hγ₁ μ
  exact csInf_le_csInf hbdd ((nonempty_sRectExt hPs_ne).image _)
    (Set.image_mono (sRectExt_subset_saRectExt Ps))

/-- Worst-case expected return over `sRectExt Ps` is at most that over `Ps`. -/
theorem sInf_rmdpExpectedReturn_sRectExt_le [Fintype S] [Fintype A]
    {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps)
    (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) (μ : S → ℝ) :
    sInf ((fun P ↦ rmdpExpectedReturn r γ μ π P) '' sRectExt Ps) ≤
      sInf ((fun P ↦ rmdpExpectedReturn r γ μ π P) '' Ps) := by
  have hbdd : BddBelow ((fun P ↦ rmdpExpectedReturn r γ μ π P) '' sRectExt Ps) := by
    simpa only [rmdpExpectedReturn_apply] using
      bddBelow_image_sum_mul_rmdpNominalValue hPs.sRectExt r hπ hγ₀ hγ₁ μ
  exact csInf_le_csInf hbdd (hPs_ne.image _) (Set.image_mono (subset_sRectExt Ps))
end RectangularExtensions

/-! ### 4. DP-Compatible Uncertainty Sets and Downward Compatibility -/

section DPCompatibility
variable {S A : Type*} [Fintype S] [Fintype A]

private lemma sInf_image_eq_of_forall_mem {α : Type*} {K : Set α} (hne : K.Nonempty)
    {f : α → ℝ} {c : ℝ} (h : ∀ x ∈ K, f x = c) : sInf (f '' K) = c := by
  rw [Set.EqOn.image_eq (f₂ := fun _ ↦ c) h, hne.image_const, csInf_singleton]

/-- Characterization of `IsStronglySDPCompatible` in terms of `rmdpExpectedReturn`. -/
theorem isStronglySDPCompatible_iff_rmdpExpectedReturn {Ps : Set (S → A → S → ℝ)} :
    IsStronglySDPCompatible Ps ↔
      ∀ (π : S → A → ℝ) (r : S → A → S → ℝ) (γ : ℝ) (μ : S → ℝ),
        IsStationaryPolicy π → 0 ≤ γ → γ < 1 → IsProbDist μ →
          sInf ((fun P ↦ rmdpExpectedReturn r γ μ π P) '' Ps) =
            ∑ s, μ s * rmdpSValue Ps r γ π s := by
  simp only [isStronglySDPCompatible_iff, rmdpExpectedReturn_apply]

/-- Characterization of `IsStronglySADPCompatible` in terms of `rmdpExpectedReturn`. -/
theorem isStronglySADPCompatible_iff_rmdpExpectedReturn {Ps : Set (S → A → S → ℝ)} :
    IsStronglySADPCompatible Ps ↔
      ∀ (π : S → A → ℝ) (r : S → A → S → ℝ) (γ : ℝ) (μ : S → ℝ),
        IsStationaryPolicy π → 0 ≤ γ → γ < 1 → IsProbDist μ →
          sInf ((fun P ↦ rmdpExpectedReturn r γ μ π P) '' Ps) =
            ∑ s, μ s * rmdpSAValue Ps r γ π s := by
  simp only [isStronglySADPCompatible_iff, rmdpExpectedReturn_apply]

/-- A nonempty MDP kernel set `Ps` is `s`-DP-compatible iff policy evaluation over `Ps` coincides
with policy evaluation over `sRectExt Ps`. -/
theorem isStronglySDPCompatible_iff_sInf_eq_sRectExt {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps) :
    IsStronglySDPCompatible Ps ↔
      ∀ (π : S → A → ℝ) (r : S → A → S → ℝ) (γ : ℝ) (μ : S → ℝ),
        IsStationaryPolicy π → 0 ≤ γ → γ < 1 → IsProbDist μ →
          sInf ((fun P ↦ rmdpExpectedReturn r γ μ π P) '' Ps) =
            sInf ((fun P ↦ rmdpExpectedReturn r γ μ π P) '' sRectExt Ps) := by
  rw [isStronglySDPCompatible_iff_rmdpExpectedReturn]
  exact forall₄_congr fun π r γ μ ↦ imp_congr_right fun hπ ↦ imp_congr_right fun hγ₀ ↦
    imp_congr_right fun hγ₁ ↦ imp_congr_right fun hμ ↦ by
      rw [sum_mul_rmdpSValue_eq_sInf_rmdpExpectedReturn_sRectExt hPs_ne hPs r hγ₀ hγ₁ hπ hμ]

/-- A nonempty MDP kernel set `Ps` is `(s, a)`-DP-compatible iff policy evaluation over `Ps`
coincides with policy evaluation over `saRectExt Ps`. -/
theorem isStronglySADPCompatible_iff_sInf_eq_saRectExt {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps) :
    IsStronglySADPCompatible Ps ↔
      ∀ (π : S → A → ℝ) (r : S → A → S → ℝ) (γ : ℝ) (μ : S → ℝ),
        IsStationaryPolicy π → 0 ≤ γ → γ < 1 → IsProbDist μ →
          sInf ((fun P ↦ rmdpExpectedReturn r γ μ π P) '' Ps) =
            sInf ((fun P ↦ rmdpExpectedReturn r γ μ π P) '' saRectExt Ps) := by
  rw [isStronglySADPCompatible_iff_rmdpExpectedReturn]
  exact forall₄_congr fun π r γ μ ↦ imp_congr_right fun hπ ↦ imp_congr_right fun hγ₀ ↦
    imp_congr_right fun hγ₁ ↦ imp_congr_right fun hμ ↦ by
      rw [sum_mul_rmdpSAValue_eq_sInf_rmdpExpectedReturn_saRectExt hPs_ne hPs r hγ₀ hγ₁ hπ hμ]

/-- On a nonempty compact MDP kernel set, `s`-DP-compatibility holds iff the attained minimum of
`rmdpExpectedReturn r γ μ π` over `Ps` equals `∑ s, μ s * rmdpSValue Ps r γ π s`. -/
theorem isStronglySDPCompatible_iff_exists_isMinOn {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hc : IsCompact Ps) (hPs : IsMDPKernelSet Ps) :
    IsStronglySDPCompatible Ps ↔
      ∀ (π : S → A → ℝ) (r : S → A → S → ℝ) (γ : ℝ) (μ : S → ℝ),
        IsStationaryPolicy π → 0 ≤ γ → γ < 1 → IsProbDist μ →
          ∃ P ∈ Ps, IsMinOn (rmdpExpectedReturn r γ μ π) Ps P ∧
            rmdpExpectedReturn r γ μ π P = ∑ s, μ s * rmdpSValue Ps r γ π s := by
  rw [isStronglySDPCompatible_iff_rmdpExpectedReturn]
  refine forall₄_congr fun π r γ μ ↦ imp_congr_right fun hπ ↦ imp_congr_right fun hγ₀ ↦
    imp_congr_right fun hγ₁ ↦ imp_congr_right fun _ ↦ ?_
  obtain ⟨P, hP, hmin, hsInf⟩ := exists_isMinOn_rmdpExpectedReturn hPs_ne hc hPs r hγ₀ hγ₁ hπ μ
  exact ⟨fun hEq ↦ ⟨P, hP, hmin, hsInf.trans hEq⟩, fun ⟨Q, hQ, hQmin, hQeq⟩ ↦
    hsInf.symm.trans ((le_antisymm (hQmin hP) (hmin hQ)).symm.trans hQeq)⟩

/-- On a nonempty compact MDP kernel set, `(s, a)`-DP-compatibility holds iff the attained minimum
of `rmdpExpectedReturn r γ μ π` over `Ps` equals `∑ s, μ s * rmdpSAValue Ps r γ π s`. -/
theorem isStronglySADPCompatible_iff_exists_isMinOn {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hc : IsCompact Ps) (hPs : IsMDPKernelSet Ps) :
    IsStronglySADPCompatible Ps ↔
      ∀ (π : S → A → ℝ) (r : S → A → S → ℝ) (γ : ℝ) (μ : S → ℝ),
        IsStationaryPolicy π → 0 ≤ γ → γ < 1 → IsProbDist μ →
          ∃ P ∈ Ps, IsMinOn (rmdpExpectedReturn r γ μ π) Ps P ∧
            rmdpExpectedReturn r γ μ π P = ∑ s, μ s * rmdpSAValue Ps r γ π s := by
  rw [isStronglySADPCompatible_iff_rmdpExpectedReturn]
  refine forall₄_congr fun π r γ μ ↦ imp_congr_right fun hπ ↦ imp_congr_right fun hγ₀ ↦
    imp_congr_right fun hγ₁ ↦ imp_congr_right fun _ ↦ ?_
  obtain ⟨P, hP, hmin, hsInf⟩ := exists_isMinOn_rmdpExpectedReturn hPs_ne hc hPs r hγ₀ hγ₁ hπ μ
  exact ⟨fun hEq ↦ ⟨P, hP, hmin, hsInf.trans hEq⟩, fun ⟨Q, hQ, hQmin, hQeq⟩ ↦
    hsInf.symm.trans ((le_antisymm (hQmin hP) (hmin hQ)).symm.trans hQeq)⟩

/-- Every nonempty `s`-rectangular MDP kernel set is `s`-DP-compatible. -/
theorem isStronglySDPCompatible_of_isSRectangular {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps) (hrec : IsSRectangular Ps) :
    IsStronglySDPCompatible Ps :=
  (isStronglySDPCompatible_iff_sInf_eq_sRectExt hPs_ne hPs).mpr fun _ _ _ _ _ _ _ _ ↦ by
    rw [← isSRectangular_iff.mp hrec]

/-- Every nonempty `(s, a)`-rectangular MDP kernel set is `(s, a)`-DP-compatible. -/
theorem isStronglySADPCompatible_of_isSARectangular {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps) (hrec : IsSARectangular Ps) :
    IsStronglySADPCompatible Ps :=
  (isStronglySADPCompatible_iff_sInf_eq_saRectExt hPs_ne hPs).mpr fun _ _ _ _ _ _ _ _ ↦ by
    rw [← isSARectangular_iff.mp hrec]

/-- At zero reward `r = 0`, worst-case policy evaluation trivially equals both `s`- and `(s, a)`-
dynamic programming values (`0`) on every nonempty MDP kernel set. -/
theorem sInf_rmdpExpectedReturn_zero_reward {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hPs : IsMDPKernelSet Ps) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) (μ : S → ℝ) :
    sInf ((fun P ↦ rmdpExpectedReturn 0 γ μ π P) '' Ps) =
        ∑ s, μ s * rmdpSValue Ps 0 γ π s ∧
      sInf ((fun P ↦ rmdpExpectedReturn 0 γ μ π P) '' Ps) =
        ∑ s, μ s * rmdpSAValue Ps 0 γ π s := by
  have hnom : ∀ P ∈ Ps, rmdpNominalValue 0 γ π P = 0 := fun P hP ↦
    (eq_rmdpNominalValue_of_fixedPt 0 hπ (isMDPKernelSet_iff.mp hPs P hP) hγ₀ hγ₁
      (by ext s; simp [rmdpNominalBellmanOp_apply])).symm
  have hs : rmdpSValue Ps 0 γ π = 0 :=
    (eq_rmdpSValue_of_fixedPt hPs_ne hPs 0 hγ₀ hγ₁ hπ (by
      ext s; rw [rmdpSBellmanOp_apply]
      exact sInf_image_eq_of_forall_mem hPs_ne fun _ _ ↦ by simp [rmdpNominalBellmanOp_apply])).symm
  have hsa : rmdpSAValue Ps 0 γ π = 0 :=
    (eq_rmdpSAValue_of_fixedPt hPs_ne hPs 0 hγ₀ hγ₁ hπ (by
      ext s; rw [rmdpSABellmanOp_apply]
      refine Finset.sum_eq_zero fun a _ ↦ mul_eq_zero_of_right _ ?_
      exact sInf_image_eq_of_forall_mem hPs_ne fun _ _ ↦ by simp)).symm
  have hret : sInf ((fun P ↦ rmdpExpectedReturn 0 γ μ π P) '' Ps) = 0 :=
    sInf_image_eq_of_forall_mem hPs_ne fun P hP ↦ by simp [rmdpExpectedReturn_apply, hnom P hP]
  rw [hret, hs, hsa]; simp

/-- At zero discount `γ = 0` under `IsStateActionReward r`, policy evaluation is independent of
`P ∈ Ps` and coincides with both `rmdpSValue` and `rmdpSAValue`. -/
theorem sInf_rmdpExpectedReturn_discount_zero_of_isStateActionReward {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps) {r : S → A → S → ℝ}
    (hr : IsStateActionReward r) {π : S → A → ℝ} (hπ : IsStationaryPolicy π) (μ : S → ℝ) :
    sInf ((fun P ↦ rmdpExpectedReturn r 0 μ π P) '' Ps) =
        ∑ s, μ s * rmdpSValue Ps r 0 π s ∧
      sInf ((fun P ↦ rmdpExpectedReturn r 0 μ π P) '' Ps) =
        ∑ s, μ s * rmdpSAValue Ps r 0 π s := by
  obtain ⟨r₀, rfl⟩ := isStateActionReward_iff_exists.mp hr
  let w : S → ℝ := fun s ↦ ∑ a, π s a * r₀ s a
  have hnom : ∀ P ∈ Ps, rmdpNominalValue (stateActionReward r₀) 0 π P = w := fun P hP ↦
    (eq_rmdpNominalValue_of_fixedPt (stateActionReward r₀) hπ (isMDPKernelSet_iff.mp hPs P hP)
      le_rfl zero_lt_one (by
        ext s; rw [rmdpNominalBellmanOp_stateActionReward (isMDPKernelSet_iff.mp hPs P hP)]
        simp [w])).symm
  have hs : rmdpSValue Ps (stateActionReward r₀) 0 π = w :=
    (eq_rmdpSValue_of_fixedPt hPs_ne hPs (stateActionReward r₀) le_rfl zero_lt_one hπ (by
      ext s; rw [rmdpSBellmanOp_stateActionReward hPs_ne hPs r₀ le_rfl]; simp [w])).symm
  have hsa : rmdpSAValue Ps (stateActionReward r₀) 0 π = w :=
    (eq_rmdpSAValue_of_fixedPt hPs_ne hPs (stateActionReward r₀) le_rfl zero_lt_one hπ (by
      ext s; rw [rmdpSABellmanOp_apply]
      refine sum_congr rfl fun a _ ↦ congr_arg (π s a * ·) ?_
      exact sInf_image_eq_of_forall_mem hPs_ne fun P hP ↦ by
        simpa using sum_stateActionReward_add_mul
          (isMDPTransitionKernel_iff_forall_isProbDist.mp (isMDPKernelSet_iff.mp hPs P hP) s a)
          r₀ 0 w s a)).symm
  have hret : sInf ((fun P ↦ rmdpExpectedReturn (stateActionReward r₀) 0 μ π P) '' Ps) =
      ∑ s, μ s * w s :=
    sInf_image_eq_of_forall_mem hPs_ne fun P hP ↦ by simp [rmdpExpectedReturn_apply, hnom P hP]
  rw [hret, hs, hsa]; exact ⟨rfl, rfl⟩

/-- Two state-value vectors agree entrywise iff they have equal expectations under every
`μ ∈ Δ(S)`. -/
theorem eq_of_forall_isProbDist_sum_mul_eq {u v : S → ℝ} :
    (∀ μ : S → ℝ, IsProbDist μ → ∑ s, μ s * u s = ∑ s, μ s * v s) ↔ u = v := by
  classical
  refine ⟨fun h ↦ funext fun s ↦ ?_, fun h _ _ ↦ by rw [h]⟩
  let μ : S → ℝ := fun s' ↦ if s' = s then 1 else 0
  have hμ : IsProbDist μ := isProbDist_iff.mpr
    ⟨fun s' ↦ by dsimp [μ]; split_ifs <;> norm_num, by simp [μ]⟩
  simpa [μ] using h μ hμ

/-- Every `(s, a)`-DP-compatible uncertainty set is `s`-DP-compatible, and its `s`-rectangular and
`(s, a)`-rectangular Bellman value functions coincide identically for every stationary policy,
reward tensor, and discount factor `γ ∈ [0, 1)`. -/
theorem isStronglySDPCompatible_of_isStronglySADPCompatible {Ps : Set (S → A → S → ℝ)}
    (hCompat : IsStronglySADPCompatible Ps) :
    IsStronglySDPCompatible Ps ∧
      ∀ (π : S → A → ℝ) (r : S → A → S → ℝ) (γ : ℝ),
        IsStationaryPolicy π → 0 ≤ γ → γ < 1 → rmdpSValue Ps r γ π = rmdpSAValue Ps r γ π := by
  have heq : ∀ (π : S → A → ℝ) (r : S → A → S → ℝ) (γ : ℝ),
      IsStationaryPolicy π → 0 ≤ γ → γ < 1 → rmdpSValue Ps r γ π = rmdpSAValue Ps r γ π := by
    intro π r γ hπ hγ₀ hγ₁
    by_cases hvalid : Ps.Nonempty ∧ IsMDPKernelSet Ps
    · obtain ⟨hPs_ne, hPs⟩ := hvalid
      refine eq_of_forall_isProbDist_sum_mul_eq.mp fun μ hμ ↦ ?_
      obtain ⟨hle1, hle2⟩ := expected_return_sandwich hPs_ne hPs r hγ₀ hγ₁ hμ.nonneg hπ
      have hSA := isStronglySADPCompatible_iff_rmdpExpectedReturn.mp hCompat π r γ μ hπ hγ₀ hγ₁ hμ
      exact le_antisymm (hle2.trans_eq hSA) hle1
    · have hnot : ¬ (Ps.Nonempty ∧ IsMDPKernelSet Ps ∧ IsStationaryPolicy π ∧ 0 ≤ γ ∧ γ < 1) :=
        fun h ↦ hvalid ⟨h.1, h.2.1⟩
      rw [rmdpSValue_of_not Ps r γ π hnot, rmdpSAValue_of_not Ps r γ π hnot]
  refine ⟨isStronglySDPCompatible_iff_rmdpExpectedReturn.mpr fun π r γ μ hπ hγ₀ hγ₁ hμ ↦ ?_, heq⟩
  rw [heq π r γ hπ hγ₀ hγ₁]
  exact isStronglySADPCompatible_iff_rmdpExpectedReturn.mp hCompat π r γ μ hπ hγ₀ hγ₁ hμ

/-- On a nonempty compact `(s, a)`-DP-compatible MDP kernel set, `s`-DP-compatibility holds with
attained minimum in `Ps` and `rmdpSValue Ps r γ π = rmdpSAValue Ps r γ π`. -/
theorem exists_isMinOn_rmdpSValue_of_isStronglySADPCompatible {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hc : IsCompact Ps) (hPs : IsMDPKernelSet Ps)
    (hCompat : IsStronglySADPCompatible Ps) :
    IsStronglySDPCompatible Ps ∧
      (∀ (π : S → A → ℝ) (r : S → A → S → ℝ) (γ : ℝ),
        IsStationaryPolicy π → 0 ≤ γ → γ < 1 → rmdpSValue Ps r γ π = rmdpSAValue Ps r γ π) ∧
      ∀ (π : S → A → ℝ) (r : S → A → S → ℝ) (γ : ℝ) (μ : S → ℝ),
        IsStationaryPolicy π → 0 ≤ γ → γ < 1 → IsProbDist μ →
          ∃ P ∈ Ps, IsMinOn (rmdpExpectedReturn r γ μ π) Ps P ∧
            rmdpExpectedReturn r γ μ π P = ∑ s, μ s * rmdpSValue Ps r γ π s := by
  obtain ⟨hS, heq⟩ := isStronglySDPCompatible_of_isStronglySADPCompatible hCompat
  exact ⟨hS, heq, (isStronglySDPCompatible_iff_exists_isMinOn hPs_ne hc hPs).mp hS⟩

/-- Under `IsStronglySDPCompatible Ps`, optimistic policy evaluation reduces to the negated
`s`-rectangular Bellman value at negated rewards `-r`. -/
theorem sSup_rmdpExpectedReturn_of_isStronglySDPCompatible {Ps : Set (S → A → S → ℝ)}
    (hCompat : IsStronglySDPCompatible Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {μ : S → ℝ} (hμ : IsProbDist μ) {π : S → A → ℝ} (hπ : IsStationaryPolicy π) :
    sSup ((fun P ↦ rmdpExpectedReturn r γ μ π P) '' Ps) =
      -∑ s, μ s * rmdpSValue Ps (-r) γ π s := by
  rw [optimistic_policy_evaluation_eq_neg_sInf,
    isStronglySDPCompatible_iff_rmdpExpectedReturn.mp hCompat π (-r) γ μ hπ hγ₀ hγ₁ hμ]

/-- Under `IsStronglySADPCompatible Ps`, optimistic policy evaluation reduces to the negated
`(s, a)`-rectangular Bellman value at negated rewards `-r`. -/
theorem sSup_rmdpExpectedReturn_of_isStronglySADPCompatible {Ps : Set (S → A → S → ℝ)}
    (hCompat : IsStronglySADPCompatible Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {μ : S → ℝ} (hμ : IsProbDist μ) {π : S → A → ℝ} (hπ : IsStationaryPolicy π) :
    sSup ((fun P ↦ rmdpExpectedReturn r γ μ π P) '' Ps) =
      -∑ s, μ s * rmdpSAValue Ps (-r) γ π s := by
  rw [optimistic_policy_evaluation_eq_neg_sInf,
    isStronglySADPCompatible_iff_rmdpExpectedReturn.mp hCompat π (-r) γ μ hπ hγ₀ hγ₁ hμ]
end DPCompatibility

end Papers.arxiv_2411_08435
