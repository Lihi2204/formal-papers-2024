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

public import Papers.arxiv_2411_07103.Unimodality
public import Papers.arxiv_2411_07103.BernoulliStopping

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Unimodal Continuation Payoffs and Quasi-Unimodal Stopping Rewards

This module formalizes Sections 3.4 and 3.5 of Zakaria Derbazi, *"On a connection between total
positivity and Bernoulli stopping problems"* (`arXiv:2411.07103`), establishing threshold
strategies for unimodal continuation payoffs, optimality of the myopic rule under quasi-unimodal
stopping rewards, unimodality of $n$-step continuation payoffs $P^n f$, unimodality of finite sums
of $n$-step continuation payoffs for nonincreasing rewards, and concrete infinite-horizon
counterexamples to the boundary index and pre-mode plateau discrepancies in Corollary
`cor.threshold` and Theorem `thm.unimodal.myopic`.

## Main declarations

- `Papers.arxiv_2411_07103.thresholdRule`,
  `Papers.arxiv_2411_07103.integral_stoppedBernoulliReward_thresholdRule`: threshold stopping
  rule $\tau_{k_*} = \inf \{ k \ge k_* \mid X_k = 1 \}$ and exact expected payoff identity
  $\mathbb{E}[Y_{\tau_{m+1}}] = g_m$.
- `Papers.arxiv_2411_07103.IsUnimodalSeqFromZero`,
  `Papers.arxiv_2411_07103.IsStrictAscentUnimodalFromZero`: unimodality from index $0$ and
  strict pre-mode ascent unimodality on $\mathbb{N}$.
- `Papers.arxiv_2411_07103.thm_unimodal_myopic`,
  `Papers.arxiv_2411_07103.thm_unimodal_myopic_optimal`:
  monotonicity and optimality of the myopic strategy when the continuation payoff sequence is
  unimodal with strict pre-mode ascent.
- `Papers.arxiv_2411_07103.cor_threshold`,
  `Papers.arxiv_2411_07103.cor_threshold_optimal`: coincidence of the
  myopic rule with the threshold rule at $k_* = k_- + 1$ and equality of its expected payoff with
  the mode value $g_{k_-}$.
- `Papers.arxiv_2411_07103.rewardExtTop`,
  `Papers.arxiv_2411_07103.embeddedSeqApply_one_eq_continuationPayoff`: extension of $f$ to
  `WithTop ℕ` and identification $P^1 f = g$.
- `thm_unimodality_stopping_reward`: unimodality of $g = Pf$, monotonicity of the
  stopping problem, and infinite-horizon optimality of the myopic rule for nonnegative bounded
  quasi-unimodal rewards when $\sum_k p_k < \infty$.
- `cor_quasi_unimodality_nstopping`: unimodality of $P^n f$ for all $n \ge 1$.
- `Papers.arxiv_2411_07103.lem_quasi_unimodality_sum_nstopping`: antitonicity and unimodality of
  $\sum_{m \in I} P^m f$ when $f$ is nonincreasing on $\mathbb{N}_{\ge 1}$.
- `Papers.arxiv_2411_07103.counterexample_cor_threshold`,
  `Papers.arxiv_2411_07103.counterexample_thm_unimodal_myopic`: concrete witnesses on
  infinite-horizon Bernoulli product spaces with strictly positive summable success probabilities
  exhibiting the $k_- + 1$ threshold shift and pre-mode plateau failure.

## Source correspondence

- `myopic_20251225.tex:417-434`:
  `IsUnimodalSeqFromZero`, `IsStrictAscentUnimodalFromZero`, `thm_unimodal_myopic`,
  `thm_unimodal_myopic_optimal`.
- `myopic_20251225.tex:439-450`:
  `thresholdRule`, `integral_stoppedBernoulliReward_thresholdRule`, `cor_threshold`,
  `cor_threshold_optimal`.
- `myopic_20251225.tex:465-477`: `rewardExtTop`,
  `embeddedSeqApply_one_eq_continuationPayoff`, `thm_unimodality_stopping_reward`.
- `myopic_20251225.tex:479-484`: `cor_quasi_unimodality_nstopping`.
- `myopic_20251225.tex:487-492`: `lem_quasi_unimodality_sum_nstopping`.

## Formalization notes

- In Corollary `cor.threshold` (`myopic_20251225.tex:439-450`), the paper states that the optimal
  threshold equals the mode index $k_-$ of $g$. Because $g_{j-1} - g_j = p_j (f_j - g_j)$
  (`continuationPayoff_le_pred_iff`), stopping occurs at $j \ge 1$ iff $g_{j-1} \ge g_j$, which
  begins at $k_* = k_- + 1$ rather than $k_-$ (`counterexample_cor_threshold`).
- In Theorem `thm.unimodal.myopic` (`myopic_20251225.tex:417-434`), weak unimodality of $g$
  allows a pre-mode plateau $g_{k-1} = g_k < g_{k_-}$ ($1 \le k < k_-$), causing $f_k = g_k$ and
  premature myopic stopping before the mode (`counterexample_thm_unimodal_myopic`).
-/

namespace Papers.arxiv_2411_07103

public section

open Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

/-! ### Section 1: Threshold stopping rules and exact expected payoff -/

section Threshold

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- Threshold stopping rule `τ_{k_*}(ω) = inf { k ≥ k_* | 1 ≤ k ∧ X_k(ω) = 1 }` in
`WithTop ℕ` (`⊤` when no success occurs at or after index `k_*`). -/
noncomputable def thresholdRule (X : ℕ → Ω → ℝ) (kStar : ℕ) (ω : Ω) : WithTop ℕ :=
  ⨅ (k : ℕ) (_ : kStar ≤ k ∧ 1 ≤ k ∧ X k ω = 1), ((k : ℕ) : WithTop ℕ)

/-- Definitional unfolding of `thresholdRule`. -/
theorem thresholdRule_def (X : ℕ → Ω → ℝ) (kStar : ℕ) (ω : Ω) :
    thresholdRule X kStar ω =
      ⨅ (k : ℕ) (_ : kStar ≤ k ∧ 1 ≤ k ∧ X k ω = 1), ((k : ℕ) : WithTop ℕ) := by
  unfold thresholdRule; rfl

/-- `thresholdRule` always satisfies `1 ≤ thresholdRule X kStar ω`. -/
theorem one_le_thresholdRule (X : ℕ → Ω → ℝ) (kStar : ℕ) (ω : Ω) :
    (1 : WithTop ℕ) ≤ thresholdRule X kStar ω := by
  rw [thresholdRule_def]
  exact le_iInf₂ fun _ hk ↦ WithTop.coe_le_coe.mpr hk.2.1

/-- Sublevel characterization of `thresholdRule` at any finite date `n : ℕ`. -/
theorem thresholdRule_le_coe_iff (X : ℕ → Ω → ℝ) (kStar : ℕ) (ω : Ω) (n : ℕ) :
    thresholdRule X kStar ω ≤ (n : WithTop ℕ) ↔
      ∃ k ∈ Finset.Icc (max kStar 1) n, X k ω = 1 := by
  constructor
  · intro hle
    by_contra! hno
    have hge : ((n + 1 : ℕ) : WithTop ℕ) ≤ thresholdRule X kStar ω := by
      rw [thresholdRule_def]
      refine le_iInf₂ fun k hk ↦ ?_
      have hgt : n + 1 ≤ k := by
        by_contra! hkn
        exact hno k (Finset.mem_Icc.mpr ⟨max_le hk.1 hk.2.1, Nat.lt_succ_iff.mp hkn⟩) hk.2.2
      exact WithTop.coe_le_coe.mpr hgt
    exact not_lt_of_ge (hle.trans' hge) (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n))
  · rintro ⟨k, hk, hXk⟩
    rw [Finset.mem_Icc, max_le_iff] at hk
    rw [thresholdRule_def]
    exact (iInf₂_le
      (f := fun j (_ : kStar ≤ j ∧ 1 ≤ j ∧ X j ω = 1) ↦ ((j : ℕ) : WithTop ℕ))
      k ⟨hk.1.1, hk.1.2, hXk⟩).trans (WithTop.coe_le_coe.mpr hk.2)

/-- `thresholdRule X kStar` is an `ℱ`-stopping time with respect to `bernoulliFiltration X hX`. -/
theorem isStoppingTime_thresholdRule {X : ℕ → Ω → ℝ} (hX : ∀ k ≥ 1, Measurable (X k))
    (kStar : ℕ) :
    IsStoppingTime (bernoulliFiltration X hX) (thresholdRule X kStar) := by
  intro n
  let : MeasurableSpace Ω := bernoulliFiltration X hX n
  change MeasurableSet {ω : Ω | thresholdRule X kStar ω ≤ (n : WithTop ℕ)}
  have heq : {ω : Ω | thresholdRule X kStar ω ≤ (n : WithTop ℕ)} =
      ⋃ k ∈ Finset.Icc (max kStar 1) n, {ω : Ω | X k ω = 1} := by
    ext ω; simp only [Set.mem_ofPred_eq, thresholdRule_le_coe_iff, Set.mem_iUnion, exists_prop]
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun k hk ↦ ?_
  rw [Finset.mem_Icc, max_le_iff] at hk
  exact measurable_bernoulliFiltration hX hk.1.2 hk.2 (measurableSet_singleton 1)

/-- `thresholdRule X kStar` is an infinite-horizon admissible stopping time. -/
theorem isInfiniteAdmissibleStoppingTime_thresholdRule {X : ℕ → Ω → ℝ}
    (hX : ∀ k ≥ 1, Measurable (X k)) (kStar : ℕ) :
    IsInfiniteAdmissibleStoppingTime (bernoulliFiltration X hX) (thresholdRule X kStar) :=
  isInfiniteAdmissibleStoppingTime_iff.mpr
    ⟨isStoppingTime_thresholdRule hX kStar, one_le_thresholdRule X kStar⟩

private def firstSuccessEvent (X : ℕ → Ω → ℝ) (m j : ℕ) : Set Ω :=
  {ω | (∀ r < j, X (m + 1 + r) ω = 0) ∧ X (m + 1 + j) ω = 1}

private lemma measurableSet_firstSuccessEvent {X : ℕ → Ω → ℝ}
    (hX : ∀ k ≥ 1, Measurable (X k)) (m j : ℕ) :
    MeasurableSet (firstSuccessEvent X m j) := by
  have heq : firstSuccessEvent X m j =
      (⋂ r ∈ Finset.range j, {ω | X (m + 1 + r) ω = 0}) ∩ {ω | X (m + 1 + j) ω = 1} := by
    ext ω; simp [firstSuccessEvent]
  rw [heq]
  exact (Finset.measurableSet_biInter _ fun r _ ↦
    (hX (m + 1 + r) (by omega)) (measurableSet_singleton 0)).inter
    ((hX (m + 1 + j) (by omega)) (measurableSet_singleton 1))

private lemma pairwiseDisjoint_firstSuccessEvent (X : ℕ → Ω → ℝ) (m : ℕ) :
    Pairwise fun i j ↦ Disjoint (firstSuccessEvent X m i) (firstSuccessEvent X m j) := by
  intro i j hij; rw [Set.disjoint_left]; intro ω hi hj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have := hj.1 i hlt; linarith [hi.2]
  · have := hi.1 j hgt; linarith [hj.2]

private lemma thresholdRule_eq_coe_iff_firstSuccessEvent {X : ℕ → Ω → ℝ}
    (hX01 : ∀ k ≥ 1, ∀ ω, X k ω = 0 ∨ X k ω = 1) (m j : ℕ) (ω : Ω) :
    thresholdRule X (m + 1) ω = ((m + 1 + j : ℕ) : WithTop ℕ) ↔
      ω ∈ firstSuccessEvent X m j := by
  constructor
  · intro heq
    obtain ⟨k, hk, hXk⟩ := (thresholdRule_le_coe_iff X (m + 1) ω (m + 1 + j)).mp heq.le
    rw [Finset.mem_Icc] at hk
    have hk_ge : m + 1 ≤ k := (le_max_left _ _).trans hk.1
    have hkeq : k = m + 1 + j := by
      by_contra hne
      have hle_k := (thresholdRule_le_coe_iff X (m + 1) ω k).mpr
        ⟨k, Finset.mem_Icc.mpr ⟨max_le hk_ge (by omega), le_rfl⟩, hXk⟩
      rw [heq] at hle_k; have := Nat.cast_le.mp hle_k; omega
    subst hkeq; refine ⟨fun r hr ↦ ?_, hXk⟩
    rcases hX01 (m + 1 + r) (by omega) ω with h0 | h1
    · exact h0
    · have hle_r := (thresholdRule_le_coe_iff X (m + 1) ω (m + 1 + r)).mpr
        ⟨m + 1 + r, Finset.mem_Icc.mpr ⟨max_le (by omega) (by omega), le_rfl⟩, h1⟩
      rw [heq] at hle_r; have := Nat.cast_le.mp hle_r; omega
  · rintro ⟨hzeros, h1⟩; apply le_antisymm
    · exact (thresholdRule_le_coe_iff X (m + 1) ω (m + 1 + j)).mpr
        ⟨m + 1 + j, Finset.mem_Icc.mpr ⟨max_le (by omega) (by omega), le_rfl⟩, h1⟩
    · rw [thresholdRule_def]; refine le_iInf₂ fun k hk ↦ Nat.cast_le.mpr ?_
      by_contra hlt; push Not at hlt
      have hidx : m + 1 + (k - (m + 1)) = k := by omega
      have h0 := hzeros (k - (m + 1)) (by omega); rw [hidx, hk.2.2] at h0; norm_num at h0

private lemma thresholdRule_eq_top_of_not_mem_iUnion {X : ℕ → Ω → ℝ}
    (hX01 : ∀ k ≥ 1, ∀ ω, X k ω = 0 ∨ X k ω = 1) (m : ℕ) {ω : Ω}
    (hnot : ω ∉ ⋃ j : ℕ, firstSuccessEvent X m j) :
    thresholdRule X (m + 1) ω = ⊤ := by
  cases h : thresholdRule X (m + 1) ω with
  | top => rfl
  | coe n =>
    exfalso; obtain ⟨k, hk, _⟩ := (thresholdRule_le_coe_iff X (m + 1) ω n).mp h.le
    rw [Finset.mem_Icc] at hk
    have hn_ge : m + 1 ≤ n := ((le_max_left _ _).trans hk.1).trans hk.2
    have heq : thresholdRule X (m + 1) ω = ((m + 1 + (n - (m + 1)) : ℕ) : WithTop ℕ) := by
      rw [h]; exact congr_arg Nat.cast (by omega)
    exact hnot (Set.mem_iUnion.mpr ⟨n - (m + 1),
      (thresholdRule_eq_coe_iff_firstSuccessEvent hX01 m (n - (m + 1)) ω).mp heq⟩)

private lemma prob_trial_eq_zero {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℕ → ℝ} {X : ℕ → Ω → ℝ} (hX : IsBernoulliTrials μ p X) {k : ℕ} (hk : 1 ≤ k) :
    μ.real {ω | X k ω = 0} = 1 - p k := by
  have hm1 : MeasurableSet {ω | X k ω = 1} := (hX.measurable hk) (measurableSet_singleton 1)
  have hdisj : Disjoint {ω | X k ω = 0} {ω | X k ω = 1} := by
    rw [Set.disjoint_left]; intro ω h0 h1; dsimp at h0 h1; linarith
  have hunion : {ω | X k ω = 0} ∪ {ω | X k ω = 1} = Set.univ := by
    ext ω; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact hX.zero_or_one hk ω
  have hsum := measureReal_union (μ := μ) hdisj hm1
  rw [hunion, probReal_univ, hX.prob_eq_one hk] at hsum; linarith

private lemma prob_firstSuccessEvent {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℕ → ℝ} {X : ℕ → Ω → ℝ} (hX : IsBernoulliTrials μ p X) (m j : ℕ) :
    μ.real (firstSuccessEvent X m j) =
      embeddedTransition p (m : WithTop ℕ) ((m + 1 + j : ℕ) : WithTop ℕ) := by
  let S : Finset ℕ := Finset.Icc m (m + j)
  let s : ℕ → Set Ω := fun r ↦ if r = m + j then {ω | X (r + 1) ω = 1} else {ω | X (r + 1) ω = 0}
  have hinter : firstSuccessEvent X m j = ⋂ r ∈ S, s r := by
    ext ω; simp only [firstSuccessEvent, S, s, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_Icc]
    refine ⟨?_, fun hall ↦ ⟨fun r hr ↦ ?_, ?_⟩⟩
    · rintro ⟨h0, h1⟩ r ⟨hmr, hrj⟩; split_ifs with heq
      · subst heq; have hidx : m + j + 1 = m + 1 + j := by omega
        dsimp; rw [hidx]; exact h1
      · have hidx : m + 1 + (r - m) = r + 1 := by omega
        have := h0 (r - m) (by omega); dsimp; rw [hidx] at this; exact this
    · have h := hall (m + r) ⟨by omega, by omega⟩; rw [ite_eq_right (by omega)] at h
      change X (m + r + 1) ω = 0 at h; have hidx : m + r + 1 = m + 1 + r := by omega
      rw [hidx] at h; exact h
    · have h := hall (m + j) ⟨by omega, le_rfl⟩; rw [ite_eq_left rfl] at h
      change X (m + j + 1) ω = 1 at h; have hidx : m + j + 1 = m + 1 + j := by omega
      rw [hidx] at h; exact h
  let ms : MeasurableSpace ℝ := inferInstance
  have hmeas : ∀ r, r ∈ S → MeasurableSet[ms.comap (X (r + 1))] (s r) := by
    intro r _; dsimp [s]; split_ifs
    · exact ⟨{1}, measurableSet_singleton 1, rfl⟩
    · exact ⟨{0}, measurableSet_singleton 0, rfl⟩
  have hreal : μ.real (firstSuccessEvent X m j) = ∏ r ∈ S, μ.real (s r) := by
    rw [hinter, Measure.real, hX.iIndepFun.meas_biInter hmeas, ENNReal.toReal_prod]; rfl
  have hS_eq : S = insert (m + j) (Finset.Ico m (m + j)) := by
    ext r; simp only [S, Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hreal, hS_eq, Finset.prod_insert (by simp : m + j ∉ Finset.Ico m (m + j))]
  have hhead : μ.real (s (m + j)) = p (m + 1 + j) := by
    simp only [s, ↓reduceIte]; have hidx : m + j + 1 = m + 1 + j := by omega
    rw [hidx, hX.prob_eq_one (by omega)]
  have htail : ∏ r ∈ Finset.Ico m (m + j), μ.real (s r) =
      ∏ k ∈ Finset.Ioo m (m + 1 + j), (1 - p k) := by
    have himg : Finset.Ioo m (m + 1 + j) = (Finset.Ico m (m + j)).image (fun r ↦ r + 1) := by
      ext k; simp only [Finset.mem_Ioo, Finset.mem_image, Finset.mem_Ico]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩,
        fun ⟨r, _, hrx⟩ ↦ by omega⟩
    rw [himg, Finset.prod_image (fun _ _ _ _ h ↦ by omega)]
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_Ico] at hr; simp only [s, ite_eq_right (by omega : r ≠ m + j)]
    exact prob_trial_eq_zero hX (by omega)
  rw [hhead, htail, embeddedTransition_coe_coe, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]

private lemma measurable_of_isStoppingTime_one_le {ℱ : Filtration ℕ m0} {τ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime ℱ τ) (h1 : ∀ ω, (1 : WithTop ℕ) ≤ τ ω) : Measurable τ := by
  refine measurable_to_countable' fun x ↦ ?_
  cases x with
  | top =>
    have heq : τ ⁻¹' {⊤} = (⋃ n : ℕ, {ω | τ ω ≤ (n : WithTop ℕ)})ᶜ := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff,
        Set.mem_iUnion, Set.mem_ofPred_eq, not_exists]
      cases τ ω with
      | top => simp
      | coe n =>
        simp only [WithTop.coe_ne_top, false_iff, not_forall, not_not]
        exact ⟨n, le_rfl⟩
    exact heq ▸ (MeasurableSet.iUnion fun n ↦ ℱ.le n _ (hτ n)).compl
  | coe n =>
    cases n with
    | zero =>
      have heq : τ ⁻¹' {((0 : ℕ) : WithTop ℕ)} = ∅ := by
        ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false]
        intro h; have hle := h1 ω; rw [h] at hle
        exact not_lt_of_ge (WithTop.coe_le_coe.mp hle) Nat.one_pos
      exact heq ▸ MeasurableSet.empty
    | succ r =>
      have heq : τ ⁻¹' {((r + 1 : ℕ) : WithTop ℕ)} =
          {ω | τ ω ≤ ((r + 1 : ℕ) : WithTop ℕ)} \ {ω | τ ω ≤ (r : WithTop ℕ)} := by
        ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff,
          Set.mem_ofPred_eq]
        cases τ ω with
        | top =>
          exact iff_of_false (WithTop.top_ne_natCast (r + 1)) (fun h ↦ absurd h.1 (by simp))
        | coe k =>
          change (k : WithTop ℕ) = ((r + 1 : ℕ) : WithTop ℕ) ↔
            (k : WithTop ℕ) ≤ ((r + 1 : ℕ) : WithTop ℕ) ∧ ¬ (k : WithTop ℕ) ≤ (r : WithTop ℕ)
          simp only [Nat.cast_inj, Nat.cast_le]; omega
      exact heq ▸ (ℱ.le (r + 1) _ (hτ (r + 1))).diff (ℱ.le r _ (hτ r))

/-- **Exact Expected Payoff of a Threshold Rule**: for any `m : ℕ` and bounded reward sequence
`f`, the expected stopped payoff of `thresholdRule X (m + 1)` under `μ` equals
`continuationPayoff p f m`. -/
theorem integral_stoppedBernoulliReward_thresholdRule {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p f : ℕ → ℝ} {X : ℕ → Ω → ℝ} (hX : IsBernoulliTrials μ p X)
    (hf_bdd : ∃ M : ℝ, ∀ k ≥ 1, |f k| ≤ M) (m : ℕ) :
    ∫ ω, stoppedBernoulliReward (bernoulliReward X f 0) (thresholdRule X (m + 1)) ω ∂μ =
      continuationPayoff p f m := by
  obtain ⟨M, hf⟩ := hf_bdd
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hf 1 le_rfl)
  have hX01 : ∀ (k : ℕ) (hk : 1 ≤ k) (ω : Ω), X k ω = 0 ∨ X k ω = 1 :=
    fun k hk ω ↦ hX.zero_or_one hk ω
  let F : ℕ → Ω → ℝ := fun N ω ↦
    ∑ j ∈ Finset.range N, (firstSuccessEvent X m j).indicator (fun _ ↦ f (m + 1 + j)) ω
  have hF_meas : ∀ N, AEStronglyMeasurable (F N) μ := fun N ↦
    Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
      (aestronglyMeasurable_const (b := f (m + 1 + j))).indicator
        (measurableSet_firstSuccessEvent (fun _ hk ↦ hX.measurable hk) m j)
  have hf_meas :
      AEStronglyMeasurable (stoppedBernoulliReward (bernoulliReward X f 0)
        (thresholdRule X (m + 1))) μ := by
    have hY_meas : Measurable (fun q : WithTop ℕ × Ω ↦ bernoulliReward X f 0 q.1 q.2) := by
      refine measurable_from_prod_countable_right fun n ↦ ?_
      cases n with
      | top => simp only [bernoulliReward_top]; exact measurable_const
      | coe k =>
        cases k with
        | zero =>
          change Measurable (fun y ↦ bernoulliReward X f 0 ((0 : ℕ) : WithTop ℕ) y)
          simp_rw [bernoulliReward_coe]; simp
        | succ r =>
          change Measurable (fun y ↦ bernoulliReward X f 0 ((r + 1 : ℕ) : WithTop ℕ) y)
          simp_rw [bernoulliReward_coe_of_pos _ _ _ (Nat.succ_pos r)]
          exact (hX.measurable (Nat.succ_pos r)).mul_const _
    have hτ_meas := measurable_of_isStoppingTime_one_le
      (isStoppingTime_thresholdRule (fun _ hk ↦ hX.measurable hk) (m + 1))
      (one_le_thresholdRule X (m + 1))
    have heq_fn : stoppedBernoulliReward (bernoulliReward X f 0) (thresholdRule X (m + 1)) =
        (fun q : WithTop ℕ × Ω ↦ bernoulliReward X f 0 q.1 q.2) ∘
          (fun ω ↦ (thresholdRule X (m + 1) ω, ω)) := by
      ext ω; exact stoppedBernoulliReward_apply _ _ ω
    rw [heq_fn]; exact (hY_meas.comp (hτ_meas.prodMk measurable_id)).aestronglyMeasurable
  have hF_single : ∀ {N j₀ : ℕ} {ω : Ω}, j₀ ∈ Finset.range N → ω ∈ firstSuccessEvent X m j₀ →
      F N ω = f (m + 1 + j₀) := by
    intro N j₀ ω hj₀ hωj₀; dsimp [F]; rw [Finset.sum_eq_single j₀]
    · exact Set.indicator_of_mem hωj₀ _
    · intro j _ hne; exact Set.indicator_of_notMem
        (Set.disjoint_left.mp (pairwiseDisjoint_firstSuccessEvent X m (Ne.symm hne)) hωj₀) _
    · intro hnot; exact absurd hj₀ hnot
  have hF_bound : ∀ N, ∀ᵐ ω ∂μ, ‖F N ω‖ ≤ M := fun N ↦ ae_of_all μ fun ω ↦ by
    rw [Real.norm_eq_abs]
    by_cases hex : ∃ j ∈ Finset.range N, ω ∈ firstSuccessEvent X m j
    · obtain ⟨j₀, hj₀, hωj₀⟩ := hex; rw [hF_single hj₀ hωj₀]; exact hf (m + 1 + j₀) (by omega)
    · push Not at hex; dsimp [F]
      rw [Finset.sum_eq_zero fun j hj ↦ Set.indicator_of_notMem (hex j hj) _, abs_zero]; exact hM
  have hF_tendsto : ∀ᵐ ω ∂μ, Tendsto (fun N ↦ F N ω) Filter.atTop
      (𝓝 (stoppedBernoulliReward (bernoulliReward X f 0) (thresholdRule X (m + 1)) ω)) :=
    ae_of_all μ fun ω ↦ by
      by_cases hex : ∃ j : ℕ, ω ∈ firstSuccessEvent X m j
      · obtain ⟨j₀, hωj₀⟩ := hex
        rw [stoppedBernoulliReward_apply,
          (thresholdRule_eq_coe_iff_firstSuccessEvent hX01 m j₀ ω).mpr hωj₀,
          bernoulliReward_coe_of_pos X f 0 (by omega) ω, hωj₀.2, one_mul]
        exact tendsto_atTop_of_eventually_const (i₀ := j₀ + 1) fun N hN ↦
          hF_single (Finset.mem_range.mpr (by omega)) hωj₀
      · have hnot : ω ∉ ⋃ j : ℕ, firstSuccessEvent X m j := by simpa [Set.mem_iUnion] using hex
        rw [stoppedBernoulliReward_apply, thresholdRule_eq_top_of_not_mem_iUnion hX01 m hnot,
          bernoulliReward_top]
        have hzero : ∀ N, F N ω = 0 := fun N ↦
          Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem (fun hmem ↦ hex ⟨j, hmem⟩) _
        simp_rw [hzero]; exact tendsto_const_nhds
  have htend_int : Tendsto (fun N ↦ ∫ ω, F N ω ∂μ) Filter.atTop
      (𝓝 (∫ ω, stoppedBernoulliReward (bernoulliReward X f 0)
        (thresholdRule X (m + 1)) ω ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ M) hF_meas (integrable_const M)
      hF_bound hF_tendsto
  have hint_F : ∀ N, ∫ ω, F N ω ∂μ =
      ∑ j ∈ Finset.range N,
        embeddedTransition p (m : WithTop ℕ) ((m + 1 + j : ℕ) : WithTop ℕ) * f (m + 1 + j) := by
    intro N; dsimp [F]
    rw [integral_finsetSum _ fun j _ ↦ (integrable_const _).indicator
      (measurableSet_firstSuccessEvent (fun _ hk ↦ hX.measurable hk) m j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_indicator_const _ (measurableSet_firstSuccessEvent
      (fun _ hk ↦ hX.measurable hk) m j), smul_eq_mul, prob_firstSuccessEvent hX m j]
  have hsum_cp := (summable_continuationPayoff (fun k hk ↦ hX.prob_mem_Icc hk) hf m).hasSum
  have htend_cp : Tendsto (fun N ↦ ∫ ω, F N ω ∂μ) Filter.atTop (𝓝 (continuationPayoff p f m)) := by
    simp_rw [hint_F]; rw [continuationPayoff_def]; exact hsum_cp.tendsto_sum_nat
  exact tendsto_nhds_unique htend_int htend_cp

end Threshold

/-! ### Section 2: Unimodal continuation payoffs (`thm.unimodal.myopic`, `cor.threshold`) -/

section UnimodalContinuation

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- A sequence `g : ℕ → ℝ` is **unimodal from index `0`** (`g 0, g 1, g 2, ...`) if the shifted
sequence `k ↦ g (k - 1)` on `k ≥ 1` is unimodal (`IsUnimodalSeq`). -/
def IsUnimodalSeqFromZero (g : ℕ → ℝ) : Prop :=
  IsUnimodalSeq (fun k ↦ g (k - 1))

/-- Definitional unfolding of `IsUnimodalSeqFromZero`. -/
theorem isUnimodalSeqFromZero_def (g : ℕ → ℝ) :
    IsUnimodalSeqFromZero g ↔ IsUnimodalSeq (fun k ↦ g (k - 1)) :=
  Iff.rfl

/-- Mode-interval characterization of `IsUnimodalSeqFromZero` on `ℕ`. -/
theorem isUnimodalSeqFromZero_iff_exists_mode (g : ℕ → ℝ) :
    IsUnimodalSeqFromZero g ↔
      ∃ m₁ m₂ : ℕ, m₁ ≤ m₂ ∧
        (∀ i j, i ≤ j → j ≤ m₁ → g i ≤ g j) ∧
        (∀ i j, m₁ ≤ i → i ≤ j → j ≤ m₂ → g i = g j) ∧
        (∀ i j, m₂ ≤ i → i ≤ j → g j ≤ g i) := by
  rw [isUnimodalSeqFromZero_def, isUnimodalSeq_def]
  exact ⟨fun ⟨k₁, k₂, _, hk₁₂, hinc, hconst, hdec⟩ ↦ ⟨k₁ - 1, k₂ - 1, by omega,
      fun i j hij hjm₁ ↦ by simpa using hinc (i + 1) (j + 1) (by omega) (by omega) (by omega),
      fun i j hm₁i hij hjm₂ ↦ by
        simpa using hconst (i + 1) (j + 1) (by omega) (by omega) (by omega),
      fun i j hm₂i hij ↦ by simpa using hdec (i + 1) (j + 1) (by omega) (by omega)⟩,
    fun ⟨m₁, m₂, hm₁₂, hinc, hconst, hdec⟩ ↦ ⟨m₁ + 1, m₂ + 1, by omega, by omega,
      fun i j hi1 hij hjm₁ ↦ hinc (i - 1) (j - 1) (by omega) (by omega),
      fun i j hm₁i hij hjm₂ ↦ hconst (i - 1) (j - 1) (by omega) (by omega) (by omega),
      fun i j hm₂i hij ↦ hdec (i - 1) (j - 1) (by omega) (by omega)⟩⟩

/-- Every antitone sequence `g : ℕ → ℝ` is unimodal on `ℕ_{\ge 1}`. -/
theorem antitone_isUnimodalSeq {g : ℕ → ℝ} (hg : Antitone g) : IsUnimodalSeq g := by
  rw [isUnimodalSeq_def]
  exact ⟨1, 1, le_rfl, le_rfl,
    fun _ _ h1 hij h2 ↦ (le_antisymm hij (h2.trans h1)) ▸ le_rfl,
    fun _ _ h1 hij h2 ↦ congr_arg g (le_antisymm hij (h2.trans h1)),
    fun _ _ _ hij ↦ hg hij⟩

/-- A sequence `g : ℕ → ℝ` is **unimodal from `0` with strict pre-mode ascent** if there exist
mode bounds `m₁ ≤ m₂` such that `g` is strictly increasing on `[0, m₁]`, constant on `[m₁, m₂]`,
and nonincreasing on `[m₂, ∞)`. This rules out flat pre-mode plateaus `g_{k-1} = g_k < g_{m₁}`
(`1 ≤ k ≤ m₁`) that can trigger premature myopic stopping. -/
def IsStrictAscentUnimodalFromZero (g : ℕ → ℝ) : Prop :=
  ∃ m₁ m₂ : ℕ, m₁ ≤ m₂ ∧
    (∀ i j, i < j → j ≤ m₁ → g i < g j) ∧
    (∀ i j, m₁ ≤ i → i ≤ j → j ≤ m₂ → g i = g j) ∧
    (∀ i j, m₂ ≤ i → i ≤ j → g j ≤ g i)

/-- Definitional unfolding of `IsStrictAscentUnimodalFromZero`. -/
theorem isStrictAscentUnimodalFromZero_def (g : ℕ → ℝ) :
    IsStrictAscentUnimodalFromZero g ↔
      ∃ m₁ m₂ : ℕ, m₁ ≤ m₂ ∧
        (∀ i j, i < j → j ≤ m₁ → g i < g j) ∧
        (∀ i j, m₁ ≤ i → i ≤ j → j ≤ m₂ → g i = g j) ∧
        (∀ i j, m₂ ≤ i → i ≤ j → g j ≤ g i) :=
  Iff.rfl

/-- Strict pre-mode ascent unimodality implies `IsUnimodalSeqFromZero`. -/
theorem IsStrictAscentUnimodalFromZero.isUnimodalSeqFromZero {g : ℕ → ℝ}
    (hg : IsStrictAscentUnimodalFromZero g) : IsUnimodalSeqFromZero g := by
  obtain ⟨m₁, m₂, hm₁₂, hinc, hconst, hdec⟩ := hg
  refine (isUnimodalSeqFromZero_iff_exists_mode g).mpr
    ⟨m₁, m₂, hm₁₂, fun i j hij hjm₁ ↦ ?_, hconst, hdec⟩
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (hinc i j hlt hjm₁).le

/-- When `g` has strict pre-mode ascent unimodality with earliest mode `m₁`, `g j ≤ g (j - 1)` holds
for `j ≥ 1` if and only if `m₁ + 1 ≤ j`. -/
theorem IsStrictAscentUnimodalFromZero.le_pred_iff {g : ℕ → ℝ} {m₁ m₂ : ℕ}
    (hinc : ∀ i j, i < j → j ≤ m₁ → g i < g j)
    (hconst : ∀ i j, m₁ ≤ i → i ≤ j → j ≤ m₂ → g i = g j)
    (hdec : ∀ i j, m₂ ≤ i → i ≤ j → g j ≤ g i)
    {j : ℕ} (hj : 1 ≤ j) :
    g j ≤ g (j - 1) ↔ m₁ + 1 ≤ j := by
  refine ⟨fun hle ↦ ?_, fun hge ↦ ?_⟩
  · by_contra hlt; push Not at hlt; have := hinc (j - 1) j (by omega) (by omega); linarith
  · rcases le_or_gt j m₂ with hjm₂ | hm₂j
    · exact (hconst (j - 1) j (by omega) (by omega) hjm₂).ge
    · exact hdec (j - 1) j (by omega) (by omega)

/-- **Theorem**: if `0 < p_k` for all `k ≥ 1`, `f` is bounded, and
`g = continuationPayoff p f` is unimodal from `0` with strict pre-mode ascent, then the Bernoulli
stopping problem is monotone (`IsMonotoneBernoulliProblem f g`). -/
theorem thm_unimodal_myopic {p f : ℕ → ℝ}
    (hp : ∀ k ≥ 1, 0 ≤ p k ∧ p k ≤ 1) (hp_pos : ∀ k ≥ 1, 0 < p k)
    (hf_bdd : ∃ M : ℝ, ∀ k ≥ 1, |f k| ≤ M)
    (hg_uni : IsStrictAscentUnimodalFromZero (continuationPayoff p f)) :
    IsMonotoneBernoulliProblem f (continuationPayoff p f) := by
  obtain ⟨m₁, m₂, _, hinc, hconst, hdec⟩ := hg_uni
  refine isMonotoneBernoulliProblem_iff.mpr fun k hk hgk ↦ ?_
  have hk_ge : m₁ + 1 ≤ k := (IsStrictAscentUnimodalFromZero.le_pred_iff hinc hconst hdec hk).mp
    ((continuationPayoff_le_pred_iff hp hf_bdd hk (hp_pos k hk)).mpr hgk)
  have hsucc_le : continuationPayoff p f (k + 1) ≤ continuationPayoff p f k :=
    (IsStrictAscentUnimodalFromZero.le_pred_iff hinc hconst hdec (by omega)).mpr (by omega)
  exact (continuationPayoff_le_pred_iff hp hf_bdd (by omega) (hp_pos (k + 1) (by omega))).mp
    (by simpa using hsucc_le)

/-- **Infinite-Horizon Optimality under Unimodal Continuation Payoffs**: when `0 < p_k` for all
`k ≥ 1`, `f ≥ 0` is bounded with
`f_∞ = 0`, `∑ p_k < ∞` or `∑ f_k < ∞`, and `g = continuationPayoff p f` satisfies strict pre-mode
ascent unimodality, the myopic stopping rule `myopicRule X f g` is admissible and optimal. -/
theorem thm_unimodal_myopic_optimal {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p f : ℕ → ℝ} {X : ℕ → Ω → ℝ}
    (hX : IsBernoulliTrials μ p X) (hp_pos : ∀ k ≥ 1, 0 < p k)
    (hf_nn : ∀ k ≥ 1, 0 ≤ f k) (hf_bdd : ∃ M : ℝ, ∀ k ≥ 1, |f k| ≤ M)
    (hsum : Summable (fun k : ℕ ↦ p (k + 1)) ∨ Summable (fun k : ℕ ↦ f (k + 1)))
    (hg_uni : IsStrictAscentUnimodalFromZero (continuationPayoff p f)) :
    let ℱ := bernoulliFiltration X (fun _ hk ↦ hX.measurable hk)
    let Y := bernoulliReward X f 0
    let τ := myopicRule X f (continuationPayoff p f)
    IsInfiniteAdmissibleStoppingTime ℱ τ ∧
      ∫ ω, stoppedBernoulliReward Y τ ω ∂μ = optimalStoppingValue Y ℱ μ :=
  cor_monotone hX hf_nn hf_bdd hsum
    (thm_unimodal_myopic (fun _ hk ↦ hX.prob_mem_Icc hk) hp_pos hf_bdd hg_uni)

/-- **Corollary**: if `0 < p_k` for all `k ≥ 1`, `f` is bounded, and
`g = continuationPayoff p f` has strict pre-mode ascent unimodality with earliest mode `m₁ ≥ 0`,
then:
1. the myopic rule coincides pointwise with the threshold rule `thresholdRule X (m₁ + 1)`;
2. its expected payoff under `μ` equals the mode value `g m₁`. -/
theorem cor_threshold {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p f : ℕ → ℝ} {X : ℕ → Ω → ℝ}
    (hX : IsBernoulliTrials μ p X) (hp_pos : ∀ k ≥ 1, 0 < p k)
    (hf_bdd : ∃ M : ℝ, ∀ k ≥ 1, |f k| ≤ M)
    {m₁ m₂ : ℕ}
    (hinc : ∀ i j, i < j → j ≤ m₁ → continuationPayoff p f i < continuationPayoff p f j)
    (hconst : ∀ i j, m₁ ≤ i → i ≤ j → j ≤ m₂ →
      continuationPayoff p f i = continuationPayoff p f j)
    (hdec : ∀ i j, m₂ ≤ i → i ≤ j → continuationPayoff p f j ≤ continuationPayoff p f i) :
    (∀ ω : Ω, myopicRule X f (continuationPayoff p f) ω = thresholdRule X (m₁ + 1) ω) ∧
      ∫ ω, stoppedBernoulliReward (bernoulliReward X f 0)
        (myopicRule X f (continuationPayoff p f)) ω ∂μ = continuationPayoff p f m₁ := by
  have hp : ∀ (k : ℕ) (hk : 1 ≤ k), 0 ≤ p k ∧ p k ≤ 1 := fun k hk ↦ hX.prob_mem_Icc hk
  have hmyopic_eq : ∀ ω : Ω,
      myopicRule X f (continuationPayoff p f) ω = thresholdRule X (m₁ + 1) ω := by
    intro ω; rw [myopicRule_def, thresholdRule_def]
    refine iInf_congr fun j ↦ iInf_congr_Prop ?_ fun _ ↦ rfl
    exact ⟨fun ⟨hj1, hXj, hgj⟩ ↦
      ⟨(IsStrictAscentUnimodalFromZero.le_pred_iff hinc hconst hdec hj1).mp
        ((continuationPayoff_le_pred_iff hp hf_bdd hj1 (hp_pos j hj1)).mpr hgj), hj1, hXj⟩,
      fun ⟨hge, hj1, hXj⟩ ↦ ⟨hj1, hXj, (continuationPayoff_le_pred_iff hp hf_bdd hj1
        (hp_pos j hj1)).mp ((IsStrictAscentUnimodalFromZero.le_pred_iff hinc hconst hdec
          hj1).mpr hge)⟩⟩
  refine ⟨hmyopic_eq, ?_⟩
  have hfun : stoppedBernoulliReward (bernoulliReward X f 0)
      (myopicRule X f (continuationPayoff p f)) =
      stoppedBernoulliReward (bernoulliReward X f 0) (thresholdRule X (m₁ + 1)) := by
    ext ω; simp only [stoppedBernoulliReward_apply, hmyopic_eq ω]
  rw [hfun]; exact integral_stoppedBernoulliReward_thresholdRule hX hf_bdd m₁

/-- **Optimal Threshold Strategy (`\label{cor.threshold}` + `\label{cor.monotone}`)**: under the
hypotheses of `cor_threshold` together with `f ≥ 0` and `∑ p_k < ∞` or `∑ f_k < ∞`,
`thresholdRule X (m₁ + 1)` achieves the infinite-horizon optimal value
`V^* = continuationPayoff p f m₁`. -/
theorem cor_threshold_optimal {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p f : ℕ → ℝ} {X : ℕ → Ω → ℝ}
    (hX : IsBernoulliTrials μ p X) (hp_pos : ∀ k ≥ 1, 0 < p k)
    (hf_nn : ∀ k ≥ 1, 0 ≤ f k) (hf_bdd : ∃ M : ℝ, ∀ k ≥ 1, |f k| ≤ M)
    (hsum : Summable (fun k : ℕ ↦ p (k + 1)) ∨ Summable (fun k : ℕ ↦ f (k + 1)))
    {m₁ m₂ : ℕ}
    (hinc : ∀ i j, i < j → j ≤ m₁ → continuationPayoff p f i < continuationPayoff p f j)
    (hconst : ∀ i j, m₁ ≤ i → i ≤ j → j ≤ m₂ →
      continuationPayoff p f i = continuationPayoff p f j)
    (hdec : ∀ i j, m₂ ≤ i → i ≤ j → continuationPayoff p f j ≤ continuationPayoff p f i) :
    let ℱ := bernoulliFiltration X (fun _ hk ↦ hX.measurable hk)
    let Y := bernoulliReward X f 0
    optimalStoppingValue Y ℱ μ = continuationPayoff p f m₁ ∧
      ∫ ω, stoppedBernoulliReward Y (thresholdRule X (m₁ + 1)) ω ∂μ =
        continuationPayoff p f m₁ := by
  intro ℱ Y
  have hm₁₂ : m₁ ≤ m₂ := by
    by_contra h
    exact not_lt.mpr (hdec m₂ m₁ le_rfl (by omega)) (hinc m₂ m₁ (by omega) le_rfl)
  have hmono : IsMonotoneBernoulliProblem f (continuationPayoff p f) :=
    thm_unimodal_myopic (fun k hk ↦ hX.prob_mem_Icc hk) hp_pos hf_bdd
      ⟨m₁, m₂, hm₁₂, hinc, hconst, hdec⟩
  obtain ⟨_, hopt⟩ := cor_monotone hX hf_nn hf_bdd hsum hmono
  obtain ⟨_, hval⟩ := cor_threshold hX hp_pos hf_bdd hinc hconst hdec
  exact ⟨by rw [← hopt, hval], integral_stoppedBernoulliReward_thresholdRule hX hf_bdd m₁⟩

end UnimodalContinuation

/-! ### Section 3: Quasi-unimodal stopping rewards -/

section QuasiUnimodalReward

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- Extension of a reward sequence `f : ℕ → ℝ` (indexed by `k ≥ 1`) to the extended state space
`WithTop ℕ`, taking value `0` at the initial state `0` and at the absorbing state `⊤`
(`f_∞ = 0`), and `f k` at each trial epoch `k ≥ 1`. -/
def rewardExtTop (f : ℕ → ℝ) : WithTop ℕ → ℝ
  | some 0 => 0
  | some (k + 1) => f (k + 1)
  | none => 0

/-- Definitional unfolding of `rewardExtTop`. -/
theorem rewardExtTop_def (f : ℕ → ℝ) (x : WithTop ℕ) :
    rewardExtTop f x =
      match (x : Option ℕ) with
      | some 0 => 0
      | some (k + 1) => f (k + 1)
      | none => 0 := by
  unfold rewardExtTop
  cases x with
  | top => rfl
  | coe k => cases k <;> rfl

/-- Evaluation of `rewardExtTop` at state `0`. -/
theorem rewardExtTop_zero (f : ℕ → ℝ) :
    rewardExtTop f ((0 : ℕ) : WithTop ℕ) = 0 := by
  unfold rewardExtTop; rfl

/-- Evaluation of `rewardExtTop` at positive state `k + 1`. -/
theorem rewardExtTop_coe_succ (f : ℕ → ℝ) (k : ℕ) :
    rewardExtTop f ((k + 1 : ℕ) : WithTop ℕ) = f (k + 1) := by
  unfold rewardExtTop; rfl

/-- Evaluation of `rewardExtTop` at absorbing state `⊤`. -/
@[simp]
theorem rewardExtTop_top (f : ℕ → ℝ) :
    rewardExtTop f ⊤ = 0 := by
  unfold rewardExtTop; rfl

/-- Evaluation of `rewardExtTop` at any finite state `(k : WithTop ℕ)`. -/
theorem rewardExtTop_coe (f : ℕ → ℝ) (k : ℕ) :
    rewardExtTop f (k : WithTop ℕ) = if k = 0 then 0 else f k := by
  cases k with
  | zero => exact rewardExtTop_zero f
  | succ m => exact rewardExtTop_coe_succ f m

/-- One-step transition kernel `embeddedTransitionPow p 1` equals `embeddedTransition p`. -/
theorem embeddedTransitionPow_one (p : ℕ → ℝ) (i j : WithTop ℕ) :
    embeddedTransitionPow p 1 i j = embeddedTransition p i j := by
  rw [embeddedTransitionPow_succ]
  simp only [embeddedTransitionPow_zero, mul_ite, mul_one, mul_zero]
  exact tsum_ite_eq j (embeddedTransition p i)

/-- Identification of the one-step Markov operator `(P^1 f)(k)` with `continuationPayoff p f k`
for every state `k : ℕ`. -/
theorem embeddedSeqApply_one_eq_continuationPayoff {p f : ℕ → ℝ}
    (hp : ∀ k ≥ 1, 0 ≤ p k ∧ p k ≤ 1) (hf_bdd : ∃ M : ℝ, ∀ k ≥ 1, |f k| ≤ M) (k : ℕ) :
    embeddedSeqApply p 1 (rewardExtTop f) (k : WithTop ℕ) = continuationPayoff p f k := by
  rw [embeddedSeqApply_def]
  simp_rw [embeddedTransitionPow_one]
  let g : WithTop ℕ → ℝ := fun j ↦ embeddedTransition p (k : WithTop ℕ) j * rewardExtTop f j
  have hnat_sum : Summable (fun j : ℕ ↦ g (j : WithTop ℕ)) := by
    have h1 := summable_continuationPayoff hp hf_bdd.choose_spec k
    have hshift : (fun m : ℕ ↦ g ((m + (k + 1) : ℕ) : WithTop ℕ)) = fun m : ℕ ↦
        embeddedTransition p (k : WithTop ℕ) ((k + 1 + m : ℕ) : WithTop ℕ) * f (k + 1 + m) := by
      ext m
      have hidx : m + (k + 1) = (k + m) + 1 := by omega
      have hidx2 : k + 1 + m = (k + m) + 1 := by omega
      dsimp [g]; rw [hidx, hidx2, rewardExtTop_coe_succ]
    rw [← summable_nat_add_iff (k + 1), hshift]
    exact h1
  have hhas : HasSum g (∑' j : ℕ, g (j : WithTop ℕ)) := by
    let h : WithTop ℕ → ℝ := fun x ↦ if x = ⊤ then 0 else g x
    have hsupp : ∀ x : WithTop ℕ, x ∉ Set.range ((↑) : ℕ → WithTop ℕ) → h x = 0 := by
      intro x hx; cases x with | top => simp [h] | coe n => exact absurd ⟨n, rfl⟩ hx
    have hh : HasSum h (∑' j : ℕ, g (j : WithTop ℕ)) :=
      (WithTop.coe_injective.hasSum_iff hsupp).mp
        ((by ext (n : ℕ); simp [h] : h ∘ ((↑) : ℕ → WithTop ℕ) = fun n : ℕ ↦ g (n : WithTop ℕ)) ▸
          hnat_sum.hasSum)
    refine hh.congr_fun fun x ↦ ?_
    cases x with | top => simp [h, g] | coe n => simp [h]
  rw [hhas.tsum_eq, continuationPayoff_eq_tsum_nat hp hf_bdd k]
  refine tsum_congr fun j ↦ ?_
  dsimp [g]; rw [rewardExtTop_coe]

private lemma abs_rewardExtTop_le {f : ℕ → ℝ} {M : ℝ} (hf : ∀ k ≥ 1, |f k| ≤ M) (j : WithTop ℕ) :
    |rewardExtTop f j| ≤ M := by
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hf 1 le_rfl)
  cases j with
  | top => rw [rewardExtTop_top, abs_zero]; exact hM
  | coe m =>
    cases m with
    | zero =>
      change |rewardExtTop f ((0 : ℕ) : WithTop ℕ)| ≤ M
      rw [rewardExtTop_zero, abs_zero]; exact hM
    | succ q =>
      change |rewardExtTop f ((q + 1 : ℕ) : WithTop ℕ)| ≤ M
      rw [rewardExtTop_coe_succ]; exact hf (q + 1) (by omega)

private lemma abs_embeddedSeqApply_rewardExtTop_le {p f : ℕ → ℝ}
    (hp : ∀ k ≥ 1, 0 ≤ p k ∧ p k ≤ 1) (n : ℕ) {M : ℝ} (hf : ∀ k ≥ 1, |f k| ≤ M) (r : ℕ) :
    |embeddedSeqApply p n (rewardExtTop f) (r : WithTop ℕ)| ≤ M := by
  have hrew := abs_rewardExtTop_le hf
  have hterm : ∀ j : WithTop ℕ,
      ‖embeddedTransitionPow p n (r : WithTop ℕ) j * rewardExtTop f j‖ ≤
        embeddedTransitionPow p n (r : WithTop ℕ) j * M := fun j ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (embeddedTransitionPow_nonneg hp n _ _)]
    exact mul_le_mul_of_nonneg_left (hrew j) (embeddedTransitionPow_nonneg hp n _ _)
  have hdom := (hasSum_embeddedTransitionPow hp n (r : WithTop ℕ)).summable.mul_right M
  have hsumm := Summable.of_norm_bounded hdom hterm
  rw [embeddedSeqApply_def]
  calc
    |∑' j : WithTop ℕ, embeddedTransitionPow p n (r : WithTop ℕ) j * rewardExtTop f j| ≤
        ∑' j : WithTop ℕ, |embeddedTransitionPow p n (r : WithTop ℕ) j * rewardExtTop f j| :=
      norm_tsum_le_tsum_norm hsumm.norm
    _ ≤ ∑' j : WithTop ℕ, embeddedTransitionPow p n (r : WithTop ℕ) j * M :=
      Summable.tsum_le_tsum hterm hsumm.norm hdom
    _ = M := by rw [tsum_mul_right, embeddedTransitionPow_stochastic hp n (r : WithTop ℕ), one_mul]

private lemma embeddedSeqApply_rewardExtTop_nonneg {p f : ℕ → ℝ}
    (hp : ∀ k ≥ 1, 0 ≤ p k ∧ p k ≤ 1) (n : ℕ) (hf_nn : ∀ k ≥ 1, 0 ≤ f k) (r : ℕ) :
    0 ≤ embeddedSeqApply p n (rewardExtTop f) (r : WithTop ℕ) := by
  rw [embeddedSeqApply_def]
  refine tsum_nonneg fun j ↦ mul_nonneg (embeddedTransitionPow_nonneg hp n _ _) ?_
  cases j with
  | top => rw [rewardExtTop_top]
  | coe q =>
    cases q with
    | zero => change 0 ≤ rewardExtTop f ((0 : ℕ) : WithTop ℕ); rw [rewardExtTop_zero]
    | succ c =>
      change 0 ≤ rewardExtTop f ((c + 1 : ℕ) : WithTop ℕ)
      rw [rewardExtTop_coe_succ]; exact hf_nn (c + 1) (by omega)

private lemma embeddedSeqApply_succ_eq_continuationPayoff {p f : ℕ → ℝ}
    (hp : ∀ k ≥ 1, 0 ≤ p k ∧ p k ≤ 1) (n : ℕ)
    (hf_bdd : ∃ M : ℝ, ∀ k ≥ 1, |f k| ≤ M) (k : ℕ) :
    embeddedSeqApply p (n + 1) (rewardExtTop f) (k : WithTop ℕ) =
      continuationPayoff p (fun r ↦ embeddedSeqApply p n (rewardExtTop f) (r : WithTop ℕ)) k := by
  obtain ⟨M, hf⟩ := hf_bdd
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hf 1 le_rfl)
  have hrew := abs_rewardExtTop_le hf
  have hpow_top : ∀ m : ℕ, embeddedTransitionPow p n ⊤ (m : WithTop ℕ) = 0 := by
    intro m; induction n with
    | zero => simp
    | succ d ih =>
      rw [embeddedTransitionPow_succ]
      have hz : (fun q : WithTop ℕ ↦
          embeddedTransition p ⊤ q * embeddedTransitionPow p d q (m : WithTop ℕ)) = 0 := by
        ext q; cases q with | top => exact mul_eq_zero_of_right _ ih | coe c => simp
      rw [hz]; exact tsum_zero
  let fn : ℕ → ℝ := fun r ↦ embeddedSeqApply p n (rewardExtTop f) (r : WithTop ℕ)
  have hfn_bdd : ∃ M', ∀ r ≥ 1, |fn r| ≤ M' :=
    ⟨M, fun r _ ↦ abs_embeddedSeqApply_rewardExtTop_le hp n hf r⟩
  have heq_ext : ∀ r : WithTop ℕ,
      embeddedTransition p (k : WithTop ℕ) r * embeddedSeqApply p n (rewardExtTop f) r =
      embeddedTransition p (k : WithTop ℕ) r * rewardExtTop fn r := by
    intro r; cases r with
    | top =>
      have htop_zero : embeddedSeqApply p n (rewardExtTop f) ⊤ = 0 := by
        rw [embeddedSeqApply_def]
        have hz : (fun q : WithTop ℕ ↦ embeddedTransitionPow p n ⊤ q * rewardExtTop f q) = 0 := by
          ext q; cases q with | top => simp | coe m => exact mul_eq_zero_of_left (hpow_top m) _
        rw [hz]; exact tsum_zero
      rw [htop_zero, rewardExtTop_top]
    | coe m =>
      cases m with
      | zero =>
        have hP0 : embeddedTransition p (k : WithTop ℕ) ((0 : ℕ) : WithTop ℕ) = 0 := by
          rw [← Nat.cast_zero, embeddedTransition_coe_coe, ite_eq_right (by omega)]
        change embeddedTransition p (k : WithTop ℕ) ((0 : ℕ) : WithTop ℕ) * _ = _
        simp only [Nat.cast_zero] at hP0; simp [hP0]
      | succ q =>
        change _ * embeddedSeqApply p n (rewardExtTop f) ((q + 1 : ℕ) : WithTop ℕ) =
          _ * rewardExtTop fn ((q + 1 : ℕ) : WithTop ℕ)
        rw [rewardExtTop_coe_succ]
  let Φ : WithTop ℕ → WithTop ℕ → ℝ := fun r j ↦
    embeddedTransition p (k : WithTop ℕ) r * embeddedTransitionPow p n r j * rewardExtTop f j
  have hΦ_summ : Summable (Function.uncurry Φ) := by
    let Ψ : WithTop ℕ × WithTop ℕ → ℝ := fun q ↦
      M * (embeddedTransition p (k : WithTop ℕ) q.1 * embeddedTransitionPow p n q.1 q.2)
    have hΨ_nn : 0 ≤ Ψ := fun q ↦ mul_nonneg hM
      (mul_nonneg (embeddedTransition_nonneg hp _ _) (embeddedTransitionPow_nonneg hp n _ _))
    have hΨ_row : ∀ r : WithTop ℕ, Summable fun j : WithTop ℕ ↦ Ψ (r, j) := fun r ↦ by
      dsimp [Ψ]; exact ((hasSum_embeddedTransitionPow hp n r).summable.mul_left _).mul_left M
    have hΨ_col : Summable fun r : WithTop ℕ ↦ ∑' j : WithTop ℕ, Ψ (r, j) := by
      have hrow_eq : (fun r : WithTop ℕ ↦ ∑' j : WithTop ℕ, Ψ (r, j)) =
          fun r ↦ M * embeddedTransition p (k : WithTop ℕ) r := by
        ext r; dsimp [Ψ]
        rw [tsum_mul_left, tsum_mul_left, embeddedTransitionPow_stochastic hp n r, mul_one]
      rw [hrow_eq]; exact (hasSum_embeddedTransition hp (k : WithTop ℕ)).summable.mul_left M
    refine Summable.of_norm_bounded
      ((summable_prod_of_nonneg hΨ_nn).mpr ⟨hΨ_row, hΨ_col⟩) fun q ↦ ?_
    dsimp [Function.uncurry, Φ, Ψ]
    have hnn := mul_nonneg (embeddedTransition_nonneg hp (k : WithTop ℕ) q.1)
      (embeddedTransitionPow_nonneg hp n q.1 q.2)
    rw [abs_mul, abs_of_nonneg hnn, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hrew q.2) hnn
  rw [← embeddedSeqApply_one_eq_continuationPayoff hp hfn_bdd k,
    embeddedSeqApply_def, embeddedSeqApply_def]
  simp_rw [embeddedTransitionPow_one]
  calc
    ∑' j : WithTop ℕ, embeddedTransitionPow p (n + 1) (k : WithTop ℕ) j * rewardExtTop f j =
      ∑' j : WithTop ℕ, ∑' r : WithTop ℕ, Φ r j :=
        tsum_congr fun j ↦ by rw [embeddedTransitionPow_succ, ← tsum_mul_right]
    _ = ∑' r : WithTop ℕ, ∑' j : WithTop ℕ, Φ r j := hΦ_summ.tsum_comm
    _ = ∑' r : WithTop ℕ, embeddedTransition p (k : WithTop ℕ) r * rewardExtTop fn r := by
        refine tsum_congr fun r ↦ ?_
        rw [← heq_ext r, embeddedSeqApply_def, ← tsum_mul_left]
        exact tsum_congr fun j ↦ by dsimp [Φ]; ring

private lemma tendsto_continuationPayoff_zero {p f : ℕ → ℝ}
    (hp : ∀ k ≥ 1, 0 ≤ p k ∧ p k ≤ 1) (hp_sum : Summable (fun k : ℕ ↦ p (k + 1)))
    (hf_bdd : ∃ M : ℝ, ∀ k ≥ 1, |f k| ≤ M) :
    Tendsto (fun k : ℕ ↦ continuationPayoff p f k) Filter.atTop (𝓝 0) := by
  obtain ⟨M, hf⟩ := hf_bdd
  have hprod_le : ∀ s : Finset ℕ, (∀ r ∈ s, 1 ≤ r) → ∏ r ∈ s, (1 - p r) ≤ 1 := by
    intro s; induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro hs; rw [Finset.prod_insert ha]
      have ha1 := hp a (hs a (Finset.mem_insert_self a s))
      have hs_nn : 0 ≤ ∏ r ∈ s, (1 - p r) :=
        Finset.prod_nonneg fun r hr ↦ by linarith [(hp r (hs r (Finset.mem_insert_of_mem hr))).2]
      have hs_le := ih fun r hr ↦ hs r (Finset.mem_insert_of_mem hr)
      nlinarith
  have hp_shift_eq : ∀ k : ℕ,
      (fun j : ℕ ↦ p (k + 1 + j)) = fun j : ℕ ↦ p ((j + k) + 1) := fun k ↦ by
    ext j; congr 1; omega
  have hbound : ∀ k : ℕ, |continuationPayoff p f k| ≤ M * ∑' j : ℕ, p (k + 1 + j) := by
    intro k
    have hsum_tail : Summable (fun j : ℕ ↦ p (k + 1 + j)) := by
      rw [hp_shift_eq k]; exact (summable_nat_add_iff k).mpr hp_sum
    have hterm_le : ∀ j : ℕ,
        |embeddedTransition p (k : WithTop ℕ) ((k + 1 + j : ℕ) : WithTop ℕ) * f (k + 1 + j)| ≤
          M * p (k + 1 + j) := fun j ↦ by
      rw [abs_mul, abs_of_nonneg (embeddedTransition_nonneg hp _ _), embeddedTransition_coe_coe,
        ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
      have hpj_nn : 0 ≤ p (k + 1 + j) := (hp (k + 1 + j) (by omega)).1
      calc
        p (k + 1 + j) * (∏ r ∈ Finset.Ioo k (k + 1 + j), (1 - p r)) * |f (k + 1 + j)| ≤
            p (k + 1 + j) * 1 * M :=
          mul_le_mul (mul_le_mul_of_nonneg_left
            (hprod_le _ fun r hr ↦ by rw [Finset.mem_Ioo] at hr; omega) hpj_nn)
            (hf (k + 1 + j) (by omega)) (abs_nonneg _) (mul_nonneg hpj_nn zero_le_one)
        _ = M * p (k + 1 + j) := by ring
    rw [continuationPayoff_def]
    calc
      |∑' j : ℕ, embeddedTransition p (k : WithTop ℕ) ((k + 1 + j : ℕ) : WithTop ℕ) *
          f (k + 1 + j)| ≤
          ∑' j : ℕ, |embeddedTransition p (k : WithTop ℕ) ((k + 1 + j : ℕ) : WithTop ℕ) *
            f (k + 1 + j)| := norm_tsum_le_tsum_norm (summable_continuationPayoff hp hf k).norm
      _ ≤ ∑' j : ℕ, M * p (k + 1 + j) :=
          Summable.tsum_le_tsum hterm_le (summable_continuationPayoff hp hf k).norm
            (hsum_tail.mul_left M)
      _ = M * ∑' j : ℕ, p (k + 1 + j) := tsum_mul_left
  have htend_tail : Tendsto (fun k : ℕ ↦ ∑' j : ℕ, p (k + 1 + j)) Filter.atTop (𝓝 0) := by
    have hsplit : ∀ k : ℕ,
        ∑' j : ℕ, p (k + 1 + j) = (∑' r : ℕ, p (r + 1)) - ∑ r ∈ Finset.range k, p (r + 1) := by
      intro k; rw [hp_shift_eq k, ← hp_sum.sum_add_tsum_nat_add k]; ring
    simp_rw [hsplit]
    simpa [sub_self] using (tendsto_const_nhds (x := ∑' r : ℕ, p (r + 1))).sub
      hp_sum.hasSum.tendsto_sum_nat
  refine squeeze_zero_norm (fun k ↦ ?_) (by simpa using htend_tail.const_mul M)
  rw [Real.norm_eq_abs]; exact hbound k

/-- Zero-truncation after index `N` preserves `IsQuasiUnimodalSeq` for nonnegative sequences. -/
theorem isQuasiUnimodalSeq_truncatedReward {f : ℕ → ℝ} (hf_nn : ∀ k ≥ 1, 0 ≤ f k)
    (hf_quasi : IsQuasiUnimodalSeq f) (N : ℕ) :
    IsQuasiUnimodalSeq (truncatedReward f N) := by
  rw [isQuasiUnimodalSeq_iff_min_le] at hf_quasi ⊢
  intro i j k hi1 hij hjk
  by_cases hkN : k ≤ N
  · rw [truncatedReward_of_le f (show i ≤ N by omega),
      truncatedReward_of_le f (show j ≤ N by omega), truncatedReward_of_le f hkN]
    exact hf_quasi i j k hi1 hij hjk
  · rw [truncatedReward_of_gt f (Nat.lt_of_not_le hkN)]
    have hj_nn : 0 ≤ truncatedReward f N j := by
      by_cases hjN : j ≤ N
      · rw [truncatedReward_of_le f hjN]; exact hf_nn j (by omega)
      · rw [truncatedReward_of_gt f (Nat.lt_of_not_le hjN)]
    exact (min_le_right _ _).trans hj_nn

private lemma continuationPayoff_le_of_tail_le {p f : ℕ → ℝ}
    (hp : ∀ k ≥ 1, 0 ≤ p k ∧ p k ≤ 1) (hf_bdd : ∃ M : ℝ, ∀ k ≥ 1, |f k| ≤ M)
    {k : ℕ} (hfk1_nn : 0 ≤ f (k + 1)) (htail : ∀ j : ℕ, f (k + 1 + j) ≤ f (k + 1)) :
    continuationPayoff p f k ≤ f (k + 1) := by
  obtain ⟨M, hf⟩ := hf_bdd
  have hsum_nat := hasSum_embeddedTransition_nat hp k
  have hsum_shift :
      Summable (fun j : ℕ ↦ embeddedTransition p (k : WithTop ℕ) ((k + 1 + j : ℕ) : WithTop ℕ)) :=
    hsum_nat.summable.comp_injective fun _ _ h ↦ by omega
  rw [continuationPayoff_def]
  calc
    ∑' j : ℕ, embeddedTransition p (k : WithTop ℕ) ((k + 1 + j : ℕ) : WithTop ℕ) *
        f (k + 1 + j) ≤
        ∑' j : ℕ, embeddedTransition p (k : WithTop ℕ) ((k + 1 + j : ℕ) : WithTop ℕ) *
          f (k + 1) :=
      Summable.tsum_le_tsum
        (fun j ↦ mul_le_mul_of_nonneg_left (htail j) (embeddedTransition_nonneg hp _ _))
        (summable_continuationPayoff hp hf k) (hsum_shift.mul_right (f (k + 1)))
    _ = (∑' j : ℕ, embeddedTransition p (k : WithTop ℕ) ((k + 1 + j : ℕ) : WithTop ℕ)) *
          f (k + 1) := tsum_mul_right
    _ ≤ (∑' b : ℕ, embeddedTransition p (k : WithTop ℕ) (b : WithTop ℕ)) * f (k + 1) := by
      refine mul_le_mul_of_nonneg_right ?_ hfk1_nn
      have hsplit := hsum_nat.summable.sum_add_tsum_nat_add (k + 1)
      have hhead_nn : 0 ≤ ∑ b ∈ Finset.range (k + 1),
          embeddedTransition p (k : WithTop ℕ) (b : WithTop ℕ) :=
        Finset.sum_nonneg fun b _ ↦ embeddedTransition_nonneg hp _ _
      have htail_eq :
          (∑' j : ℕ, embeddedTransition p (k : WithTop ℕ) ((j + (k + 1) : ℕ) : WithTop ℕ)) =
            ∑' j : ℕ, embeddedTransition p (k : WithTop ℕ) ((k + 1 + j : ℕ) : WithTop ℕ) := by
        congr 1; ext j; congr 1; exact Nat.cast_inj.mpr (by omega)
      linarith
    _ = (1 - embeddedTransition p (k : WithTop ℕ) ⊤) * f (k + 1) := by rw [hsum_nat.tsum_eq]
    _ ≤ f (k + 1) := by
      nlinarith [embeddedTransition_nonneg hp (k : WithTop ℕ) ⊤, hfk1_nn]

/-- Monotonicity of the Bernoulli stopping problem for nonnegative bounded quasi-unimodal
rewards when `0 < p_k < 1` for all `k ≥ 1`. -/
theorem isMonotoneBernoulliProblem_of_quasiUnimodal {p f : ℕ → ℝ}
    (hp_open : ∀ k ≥ 1, 0 < p k ∧ p k < 1) (hf_nn : ∀ k ≥ 1, 0 ≤ f k)
    (hf_bdd : ∃ M : ℝ, ∀ k ≥ 1, |f k| ≤ M) (hf_quasi : IsQuasiUnimodalSeq f) :
    IsMonotoneBernoulliProblem f (continuationPayoff p f) := by
  have hp : ∀ k ≥ 1, 0 ≤ p k ∧ p k ≤ 1 := fun k hk ↦ ⟨(hp_open k hk).1.le, (hp_open k hk).2.le⟩
  refine isMonotoneBernoulliProblem_iff.mpr fun k hk hgk ↦ ?_
  by_contra hlt; push Not at hlt
  have hrec := continuationPayoff_pred_eq hp hf_bdd (show 1 ≤ k + 1 by omega)
  rw [Nat.add_sub_cancel] at hrec
  have hpk1 := hp_open (k + 1) (by omega)
  have hfk1_lt_gk : f (k + 1) < continuationPayoff p f k := by rw [hrec]; nlinarith
  have hfk1_lt_fk : f (k + 1) < f k := lt_of_lt_of_le hfk1_lt_gk hgk
  have htail_le : ∀ j : ℕ, f (k + 1 + j) ≤ f (k + 1) := fun j ↦ by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · have hmin := (isQuasiUnimodalSeq_iff_min_le f).mp hf_quasi k (k + 1) (k + 1 + j)
        hk (by omega) (by omega)
      rcases le_total (f k) (f (k + 1 + j)) with hle | hge
      · rw [min_eq_left hle] at hmin; linarith
      · rw [min_eq_right hge] at hmin; exact hmin
  have hgk_le := continuationPayoff_le_of_tail_le hp hf_bdd (hf_nn (k + 1) (by omega)) htail_le
  linarith

private noncomputable def pShift (p : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1 / 2
  | k + 2 => p (k + 1)

private def fShift (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => f 1
  | k + 2 => f (k + 1)

private lemma isQuasiUnimodalSeq_fShift {f : ℕ → ℝ} (hf : IsQuasiUnimodalSeq f) :
    IsQuasiUnimodalSeq (fShift f) := by
  rw [isQuasiUnimodalSeq_iff_min_le] at hf ⊢
  intro i j k hi1 hij hjk
  obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, j = b + 1 := ⟨j - 1, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, k = c + 1 := ⟨k - 1, by omega⟩
  cases a with
  | zero =>
    cases b with
    | zero => omega
    | succ b' =>
      cases b' with
      | zero => exact min_le_left (f 1) (fShift f (c + 1))
      | succ b'' =>
        obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
        exact hf 1 (b'' + 2) (c' + 1) le_rfl (by omega) (by omega)
  | succ a' =>
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    exact hf (a' + 1) (b' + 1) (c' + 1) (by omega) (by omega) (by omega)

private lemma continuationPayoff_pShift_fShift (p f : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    continuationPayoff (pShift p) (fShift f) k = continuationPayoff p f (k - 1) := by
  rw [continuationPayoff_def, continuationPayoff_def]
  refine tsum_congr fun j ↦ ?_
  have h1 : k + 1 + j = ((k - 1) + 1 + j) + 1 := by omega
  rw [h1, embeddedTransition_coe_coe, embeddedTransition_coe_coe,
    ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
    ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
  obtain ⟨m, hm⟩ : ∃ m, (k - 1) + 1 + j = m + 1 := ⟨(k - 1) + j, by omega⟩
  have hp_eq : pShift p (((k - 1) + 1 + j) + 1) = p ((k - 1) + 1 + j) := by rw [hm]; rfl
  have hf_eq : fShift f (((k - 1) + 1 + j) + 1) = f ((k - 1) + 1 + j) := by rw [hm]; rfl
  have himg : Finset.Ioo k (((k - 1) + 1 + j) + 1) =
      (Finset.Ioo (k - 1) ((k - 1) + 1 + j)).image (fun r ↦ r + 1) := by
    ext x; simp only [Finset.mem_Ioo, Finset.mem_image]
    exact ⟨fun ⟨hx1, hx2⟩ ↦ ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩, fun ⟨r, _, hrx⟩ ↦ by omega⟩
  rw [hp_eq, hf_eq, himg, Finset.prod_image (fun _ _ _ _ h ↦ by omega)]
  congr 2; refine Finset.prod_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_Ioo] at hr; obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩; rfl

private lemma isUnimodalSeqFromZero_continuationPayoff {p f : ℕ → ℝ}
    (hp_open : ∀ k ≥ 1, 0 < p k ∧ p k < 1) (hp_sum : Summable (fun k : ℕ ↦ p (k + 1)))
    (hf_nn : ∀ k ≥ 1, 0 ≤ f k) (hf_bdd : ∃ M : ℝ, ∀ k ≥ 1, |f k| ≤ M)
    (hf_quasi : IsQuasiUnimodalSeq f) :
    IsUnimodalSeqFromZero (continuationPayoff p f) := by
  obtain ⟨M, hf⟩ := hf_bdd
  have hp_shift : ∀ k ≥ 1, 0 ≤ pShift p k ∧ pShift p k ≤ 1 := by
    intro k hk; cases k with | zero => omega | succ m =>
      cases m with | zero => norm_num [pShift] | succ r =>
        exact ⟨(hp_open (r + 1) (by omega)).1.le, (hp_open (r + 1) (by omega)).2.le⟩
  have hf_shift_nn : ∀ k : ℕ, 0 ≤ fShift f (k + 1) := fun k ↦ by
    cases k with | zero => exact hf_nn 1 le_rfl | succ r => exact hf_nn (r + 1) (by omega)
  have hf_shift_bdd : ∀ k ≥ 1, |fShift f k| ≤ M := fun k hk ↦ by
    cases k with | zero => omega | succ m =>
      cases m with | zero => exact hf 1 le_rfl | succ r => exact hf (r + 1) (by omega)
  have hquasi_shift : IsQuasiUnimodalSeq
      (fun k ↦ embeddedSeqApply (pShift p) 1 (rewardExtTop (fShift f)) (k : WithTop ℕ)) := by
    refine embeddedSeqApply_preserves_quasiUnimodal hp_shift 1
      ⟨M, fun k hk ↦ by rw [rewardExtTop_coe, ite_eq_right (by omega)]; exact hf_shift_bdd k hk⟩
      (fun k ↦ by rw [rewardExtTop_coe_succ]; exact hf_shift_nn k) (rewardExtTop_top _) ?_
    have heq : (fun (k : ℕ) ↦ rewardExtTop (fShift f) (k : WithTop ℕ)) = fShift f := by
      ext k; cases k <;> rfl
    rw [heq]; exact isQuasiUnimodalSeq_fShift hf_quasi
  have hquasi_g : IsQuasiUnimodalSeq (fun k ↦ continuationPayoff p f (k - 1)) := by
    rw [isQuasiUnimodalSeq_iff_min_le] at hquasi_shift ⊢
    intro i j k hi1 hij hjk
    have h := hquasi_shift i j k hi1 hij hjk
    rw [embeddedSeqApply_one_eq_continuationPayoff hp_shift ⟨M, hf_shift_bdd⟩ i,
      embeddedSeqApply_one_eq_continuationPayoff hp_shift ⟨M, hf_shift_bdd⟩ j,
      embeddedSeqApply_one_eq_continuationPayoff hp_shift ⟨M, hf_shift_bdd⟩ k,
      continuationPayoff_pShift_fShift p f hi1,
      continuationPayoff_pShift_fShift p f (hi1.trans hij.le),
      continuationPayoff_pShift_fShift p f (hi1.trans (hij.trans hjk).le)] at h
    exact h
  have hp : ∀ k ≥ 1, 0 ≤ p k ∧ p k ≤ 1 := fun k hk ↦ ⟨(hp_open k hk).1.le, (hp_open k hk).2.le⟩
  have hsup : AttainsSupremumSeq (fun k ↦ continuationPayoff p f (k - 1)) := by
    refine lemma_sup (fun k _ ↦ continuationPayoff_nonneg hp hf_nn (k - 1)) ⟨M, ?_⟩ ?_
    · rintro _ ⟨k, rfl⟩; exact (le_abs_self _).trans (continuationPayoff_le_bound hp hf _)
    · simpa using tendsto_continuationPayoff_zero hp hp_sum ⟨M, hf⟩
  exact (lemma_sign_chg (fun k ↦ continuationPayoff p f (k - 1))).mpr ⟨hquasi_g, hsup⟩

/-- **Theorem**: suppose `0 < p_k < 1` for all
`k ≥ 1`, `∑_k p_k < ∞`, and `f` is nonnegative, bounded, and quasi-unimodal with `f_∞ = 0`.
Then:
1. the continuation payoff sequence `g = continuationPayoff p f` is unimodal from `0`;
2. the Bernoulli stopping problem is monotone (`IsMonotoneBernoulliProblem f g`);
3. the myopic stopping rule `myopicRule X f g` is admissible and optimal in the infinite-horizon
   Bernoulli stopping problem. -/
theorem thm_unimodality_stopping_reward {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p f : ℕ → ℝ} {X : ℕ → Ω → ℝ}
    (hX : IsBernoulliTrials μ p X) (hp_open : ∀ k ≥ 1, 0 < p k ∧ p k < 1)
    (hp_sum : Summable (fun k : ℕ ↦ p (k + 1)))
    (hf_nn : ∀ k ≥ 1, 0 ≤ f k) (hf_bdd : ∃ M : ℝ, ∀ k ≥ 1, |f k| ≤ M)
    (hf_quasi : IsQuasiUnimodalSeq f) :
    let ℱ := bernoulliFiltration X (fun _ hk ↦ hX.measurable hk)
    let Y := bernoulliReward X f 0
    let g := continuationPayoff p f
    let τ := myopicRule X f g
    IsUnimodalSeqFromZero g ∧
      IsMonotoneBernoulliProblem f g ∧
      IsInfiniteAdmissibleStoppingTime ℱ τ ∧
      ∫ ω, stoppedBernoulliReward Y τ ω ∂μ = optimalStoppingValue Y ℱ μ := by
  intro ℱ Y g τ
  obtain ⟨M, hf⟩ := hf_bdd
  have hmono := isMonotoneBernoulliProblem_of_quasiUnimodal hp_open hf_nn ⟨M, hf⟩ hf_quasi
  obtain ⟨hτ_adm, hτ_opt⟩ := cor_monotone hX hf_nn ⟨M, hf⟩ (Or.inl hp_sum) hmono
  exact ⟨isUnimodalSeqFromZero_continuationPayoff hp_open hp_sum hf_nn ⟨M, hf⟩ hf_quasi,
    hmono, hτ_adm, hτ_opt⟩

/-- **Corollary**: under the hypotheses of
`thm_unimodality_stopping_reward`, for every `n ≥ 1`, the `n`-step continuation payoff sequence
`((P^n f)_0, (P^n f)_1, ...)` is unimodal (`IsUnimodalSeq` on `k ↦ (P^n f)(k - 1)`). -/
theorem cor_quasi_unimodality_nstopping {p f : ℕ → ℝ}
    (hp_open : ∀ k ≥ 1, 0 < p k ∧ p k < 1) (hp_sum : Summable (fun k : ℕ ↦ p (k + 1)))
    (hf_nn : ∀ k ≥ 1, 0 ≤ f k) (hf_bdd : ∃ M : ℝ, ∀ k ≥ 1, |f k| ≤ M)
    (hf_quasi : IsQuasiUnimodalSeq f) {n : ℕ} (hn : 1 ≤ n) :
    IsUnimodalSeq
      (fun k ↦ embeddedSeqApply p n (rewardExtTop f) ((k - 1 : ℕ) : WithTop ℕ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨M, hf⟩ := hf_bdd
  have hp : ∀ k ≥ 1, 0 ≤ p k ∧ p k ≤ 1 := fun k hk ↦ ⟨(hp_open k hk).1.le, (hp_open k hk).2.le⟩
  let fm : ℕ → ℝ := fun r ↦ embeddedSeqApply p m (rewardExtTop f) (r : WithTop ℕ)
  have hfm_quasi : IsQuasiUnimodalSeq fm :=
    embeddedSeqApply_preserves_quasiUnimodal hp m
      ⟨M, fun k hk ↦ by rw [rewardExtTop_coe, ite_eq_right (by omega)]; exact hf k hk⟩
      (fun k ↦ by rw [rewardExtTop_coe_succ]; exact hf_nn (k + 1) (by omega)) (rewardExtTop_top _)
      (by rw [isQuasiUnimodalSeq_iff_min_le] at hf_quasi ⊢; intro i j k hi1 hij hjk
          rw [rewardExtTop_coe, ite_eq_right (by omega), rewardExtTop_coe, ite_eq_right (by omega),
            rewardExtTop_coe, ite_eq_right (by omega)]
          exact hf_quasi i j k hi1 hij hjk)
  have huni := isUnimodalSeqFromZero_continuationPayoff hp_open hp_sum
    (fun r _ ↦ embeddedSeqApply_rewardExtTop_nonneg hp m hf_nn r)
    ⟨M, fun r _ ↦ abs_embeddedSeqApply_rewardExtTop_le hp m hf r⟩ hfm_quasi
  rw [isUnimodalSeqFromZero_def] at huni
  simp_rw [fun k ↦ embeddedSeqApply_succ_eq_continuationPayoff hp m ⟨M, hf⟩ (k - 1)]; exact huni

private lemma continuationPayoff_antitone {p f : ℕ → ℝ}
    (hp : ∀ k ≥ 1, 0 ≤ p k ∧ p k ≤ 1) (hf_nn : ∀ k ≥ 1, 0 ≤ f k)
    (hf_bdd : ∃ M : ℝ, ∀ k ≥ 1, |f k| ≤ M) (hf_anti : AntitoneOn f (Set.Ici 1)) :
    Antitone (continuationPayoff p f) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hrec := continuationPayoff_pred_eq hp hf_bdd (Nat.succ_pos k)
  change continuationPayoff p f k =
    p (k + 1) * f (k + 1) + (1 - p (k + 1)) * continuationPayoff p f (k + 1) at hrec
  have hgk1_le := continuationPayoff_le_of_tail_le hp hf_bdd (hf_nn (k + 2) (by omega))
    fun j ↦ hf_anti (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) (by omega)
  have hf_step : f (k + 2) ≤ f (k + 1) :=
    hf_anti (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) (by omega)
  have hpk1 := (hp (k + 1) (by omega)).1
  nlinarith

/-- **Lemma**: if `f` is nonnegative, bounded,
and nonincreasing on `ℕ_{\ge 1}`, then for every finite collection `I : Finset ℕ` of positive
integers, the sum `k ↦ ∑ m ∈ I, (P^m f)(k - 1)` is antitone and unimodal on `ℕ_{\ge 1}`. -/
theorem lem_quasi_unimodality_sum_nstopping {p f : ℕ → ℝ}
    (hp : ∀ k ≥ 1, 0 ≤ p k ∧ p k ≤ 1)
    (hf_nn : ∀ k ≥ 1, 0 ≤ f k) (hf_bdd : ∃ M : ℝ, ∀ k ≥ 1, |f k| ≤ M)
    (hf_anti : AntitoneOn f (Set.Ici 1))
    {I : Finset ℕ} (hI : ∀ m ∈ I, 1 ≤ m) :
    Antitone (fun k ↦ ∑ m ∈ I, embeddedSeqApply p m (rewardExtTop f) ((k - 1 : ℕ) : WithTop ℕ)) ∧
      IsUnimodalSeq
        (fun k ↦ ∑ m ∈ I, embeddedSeqApply p m (rewardExtTop f) ((k - 1 : ℕ) : WithTop ℕ)) := by
  obtain ⟨M, hf⟩ := hf_bdd
  have hstep : ∀ d : ℕ,
      (∀ (r : ℕ), 1 ≤ r → 0 ≤ embeddedSeqApply p (d + 1) (rewardExtTop f) (r : WithTop ℕ)) ∧
      (∃ M', ∀ (r : ℕ), 1 ≤ r →
        |embeddedSeqApply p (d + 1) (rewardExtTop f) (r : WithTop ℕ)| ≤ M') ∧
      Antitone (fun (k : ℕ) ↦ embeddedSeqApply p (d + 1) (rewardExtTop f) (k : WithTop ℕ)) := by
    intro d; induction d with
    | zero =>
      simp_rw [fun k ↦ embeddedSeqApply_one_eq_continuationPayoff hp ⟨M, hf⟩ k]
      exact ⟨fun r _ ↦ continuationPayoff_nonneg hp hf_nn r,
        ⟨M, fun r _ ↦ continuationPayoff_le_bound hp hf r⟩,
        continuationPayoff_antitone hp hf_nn ⟨M, hf⟩ hf_anti⟩
    | succ d ih =>
      obtain ⟨ih_nn, ih_bdd, ih_anti⟩ := ih
      simp_rw [fun k ↦ embeddedSeqApply_succ_eq_continuationPayoff hp (d + 1) ⟨M, hf⟩ k]
      exact ⟨fun r _ ↦ continuationPayoff_nonneg hp ih_nn r,
        ⟨ih_bdd.choose, fun r _ ↦ continuationPayoff_le_bound hp ih_bdd.choose_spec r⟩,
        continuationPayoff_antitone hp ih_nn ih_bdd (ih_anti.antitoneOn _)⟩
  have hanti_sum : Antitone (fun k ↦
      ∑ m ∈ I, embeddedSeqApply p m (rewardExtTop f) ((k - 1 : ℕ) : WithTop ℕ)) := by
    intro i j hij; refine Finset.sum_le_sum fun m hm ↦ ?_
    obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by have := hI m hm; omega⟩
    exact (hstep d).2.2 (Nat.sub_le_sub_right hij 1)
  exact ⟨hanti_sum, antitone_isUnimodalSeq hanti_sum⟩

end QuasiUnimodalReward

/-! ### Section 4: Concrete infinite-horizon counterexamples -/

section Counterexamples

private lemma continuationPayoff_eq_zero_of_reward_support {p f : ℕ → ℝ} (N : ℕ)
    (hsupp : ∀ j > N, f j = 0) {k : ℕ} (hk : N ≤ k) :
    continuationPayoff p f k = 0 := by
  rw [continuationPayoff_def]
  have hzero : (fun j : ℕ ↦
      embeddedTransition p (k : WithTop ℕ) ((k + 1 + j : ℕ) : WithTop ℕ) *
        f (k + 1 + j)) = 0 := by
    ext j; rw [hsupp (k + 1 + j) (by omega), mul_zero]; rfl
  rw [hzero]; exact tsum_zero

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

private lemma exists_infinite_bernoulliTrials {p : ℕ → ℝ} (hp : ∀ k ≥ 1, 0 ≤ p k ∧ p k ≤ 1) :
    ∃ (μ : Measure (ℕ → Bool)), IsProbabilityMeasure μ ∧ IsBernoulliTrials μ p geomTrial := by
  let _ : IsProbabilityMeasure (infiniteBernoulliMeasure p hp) := by
    dsimp [infiniteBernoulliMeasure]; infer_instance
  exact ⟨infiniteBernoulliMeasure p hp, inferInstance, isBernoulliTrials_infinite hp⟩

/-- **Counterexample 1**: with strictly positive summable success
probabilities `p = (1/2, 1/2, 1/3, 1/16, 1/32, ...)` (`p k = (1/2)^k` for `k ≥ 4`) and reward
`f = (1/3, 2/3, 1, 0, ...)`, the continuation payoff sequence `g = (5/12, 1/2, 1/3, 0, ...)` has
unique mode at index `k_- = 1` with mode value `g 1 = 1/2`, yet at `k = 1` we have
`f 1 = 1/3 < 1/2 = g 1`, so the true stopping threshold is `k_* = 2 = k_- + 1` (expected payoff
`1/2`) rather than `k_- = 1` (expected payoff `5/12`). -/
theorem counterexample_cor_threshold :
    let p : ℕ → ℝ := fun k ↦
      if k = 0 then 0 else if k = 1 then 1 / 2 else if k = 2 then 1 / 2
      else if k = 3 then 1 / 3 else ((1 / 2 : ℝ)) ^ k
    let f : ℕ → ℝ := fun k ↦
      if k = 1 then 1 / 3 else if k = 2 then 2 / 3 else if k = 3 then 1 else 0
    let g := continuationPayoff p f
    (∀ k ≥ 1, 0 < p k ∧ p k < 1) ∧ Summable (fun k : ℕ ↦ p (k + 1)) ∧
      g 0 = 5 / 12 ∧ g 1 = 1 / 2 ∧ g 2 = 1 / 3 ∧
      (∀ k ≥ 3, g k = 0) ∧ IsStrictAscentUnimodalFromZero g ∧ f 1 < g 1 ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
        (X : ℕ → Ω → ℝ), IsBernoulliTrials μ p X ∧
        (∀ ω, myopicRule X f g ω = thresholdRule X 2 ω) ∧
        ∫ ω, stoppedBernoulliReward (bernoulliReward X f 0) (thresholdRule X 1) ω ∂μ = 5 / 12 ∧
        ∫ ω, stoppedBernoulliReward (bernoulliReward X f 0) (thresholdRule X 2) ω ∂μ = 1 / 2 := by
  intro p f g
  have hp_open : ∀ k ≥ 1, 0 < p k ∧ p k < 1 := fun k hk ↦ by
    dsimp only [p]
    split_ifs with h0 h1 h2 h3
    · omega
    · norm_num
    · norm_num
    · norm_num
    · exact ⟨pow_pos (by norm_num) k, pow_lt_one₀ (by norm_num) (by norm_num) (by omega)⟩
  have hp : ∀ k ≥ 1, 0 ≤ p k ∧ p k ≤ 1 := fun k hk ↦ ⟨(hp_open k hk).1.le, (hp_open k hk).2.le⟩
  have hp_sum : Summable (fun k : ℕ ↦ p (k + 1)) := by
    rw [← summable_nat_add_iff 3]
    have htail :
        (fun k : ℕ ↦ p (k + 3 + 1)) = fun k : ℕ ↦ ((1 / 2 : ℝ) ^ 4) * ((1 / 2 : ℝ)) ^ k := by
      ext k
      simp only [p, show k + 3 + 1 ≠ 0 by omega, show k + 3 + 1 ≠ 1 by omega,
        show k + 3 + 1 ≠ 2 by omega, show k + 3 + 1 ≠ 3 by omega, ↓reduceIte]
      rw [show k + 3 + 1 = 4 + k by omega, pow_add]
    rw [htail]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left ((1 / 2 : ℝ) ^ 4)
  have hf_bdd : ∃ M : ℝ, ∀ k ≥ 1, |f k| ≤ M := ⟨1, fun k _ ↦ by dsimp [f]; split_ifs <;> norm_num⟩
  have hstep : ∀ k ≥ 1, g (k - 1) = p k * f k + (1 - p k) * g k :=
    fun k hk ↦ continuationPayoff_pred_eq hp hf_bdd hk
  have hg_ge3 : ∀ k ≥ 3, g k = 0 := fun k hk ↦
    continuationPayoff_eq_zero_of_reward_support 3
      (fun j hj ↦ by dsimp [f]; split_ifs <;> first | rfl | omega) hk
  have hg2 : g 2 = 1 / 3 := by rw [hstep 3 (by omega), hg_ge3 3 le_rfl]; norm_num [p, f]
  have hg1 : g 1 = 1 / 2 := by rw [hstep 2 (by omega), hg2]; norm_num [p, f]
  have hg0 : g 0 = 5 / 12 := by rw [hstep 1 (by omega), hg1]; norm_num [p, f]
  have huni : IsStrictAscentUnimodalFromZero g := by
    refine ⟨1, 1, le_rfl, ?_,
      fun i j h1 hij h2 ↦ by obtain rfl := le_antisymm hij (h2.trans h1); rfl, ?_⟩
    · intro i j hij hj1; have hi1 : i ≤ 1 := by omega
      interval_cases i
      · interval_cases j; linarith [hg0, hg1]
      · omega
    · intro i j hi1 hij
      by_cases hi3 : 3 ≤ i
      · rw [hg_ge3 i hi3, hg_ge3 j (by omega)]
      · by_cases hj3 : 3 ≤ j
        · rw [hg_ge3 j hj3]; interval_cases i <;> linarith [hg1, hg2]
        · interval_cases i <;> interval_cases j <;> linarith [hg1, hg2]
  obtain ⟨μ, hprob, hX⟩ := exists_infinite_bernoulliTrials hp
  refine ⟨hp_open, hp_sum, hg0, hg1, hg2, hg_ge3, huni, by norm_num [f, hg1],
    ℕ → Bool, inferInstance, μ, hprob, geomTrial, hX, ?_, ?_, ?_⟩
  · intro ω; rw [myopicRule_def, thresholdRule_def]
    refine iInf_congr fun j ↦ iInf_congr_Prop ?_ fun _ ↦ rfl
    refine ⟨fun ⟨hj1, hXj, hgj⟩ ↦ ⟨?_, hj1, hXj⟩, fun ⟨hj2, hj1, hXj⟩ ↦ ⟨hj1, hXj, ?_⟩⟩
    · by_contra hlt; obtain rfl : j = 1 := by omega
      linarith [show f 1 = 1 / 3 by norm_num [f], hg1]
    · rcases eq_or_lt_of_le hj2 with rfl | hj3
      · norm_num [f, hg2]
      · have hf_nn : 0 ≤ f j := by dsimp [f]; split_ifs <;> norm_num
        linarith [hg_ge3 j hj3]
  · rw [integral_stoppedBernoulliReward_thresholdRule hX hf_bdd 0]; exact hg0
  · rw [integral_stoppedBernoulliReward_thresholdRule hX hf_bdd 1]; exact hg1

/-- **Counterexample 2**: with strictly positive summable success
probabilities `p = (1/2, 1/2, 1/2, 1/2, 1/32, ...)` (`p k = (1/2)^k` for `k ≥ 5`) and reward
`f = (1, 0, 3, 2, 0, ...)`, the continuation payoff sequence `g = (1, 1, 2, 1, 0, 0, ...)` is
unimodal from `0` (`IsUnimodalSeqFromZero g`) with mode value `g 2 = 2`, yet `g 1 = 1 ≤ 1 = f 1`
while `g 2 = 2 > 0 = f 2` (so `¬ IsMonotoneBernoulliProblem f g`), and `myopicRule X f g` stops
prematurely at `k = 1`, achieving expected payoff `3/2 < 2`. -/
theorem counterexample_thm_unimodal_myopic :
    let p : ℕ → ℝ := fun k ↦
      if k = 0 then 0 else if k ≤ 4 then 1 / 2 else ((1 / 2 : ℝ)) ^ k
    let f : ℕ → ℝ := fun k ↦
      if k = 1 then 1 else if k = 2 then 0 else if k = 3 then 3 else if k = 4 then 2 else 0
    let g := continuationPayoff p f
    (∀ k ≥ 1, 0 < p k ∧ p k < 1) ∧ Summable (fun k : ℕ ↦ p (k + 1)) ∧
      g 0 = 1 ∧ g 1 = 1 ∧ g 2 = 2 ∧ g 3 = 1 ∧ (∀ k ≥ 4, g k = 0) ∧
      IsUnimodalSeqFromZero g ∧
      ¬ IsMonotoneBernoulliProblem f g ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
        (X : ℕ → Ω → ℝ),
        IsBernoulliTrials μ p X ∧
        ∫ ω, stoppedBernoulliReward (bernoulliReward X f 0) (myopicRule X f g) ω ∂μ = 3 / 2 ∧
        ∫ ω, stoppedBernoulliReward (bernoulliReward X f 0) (thresholdRule X 3) ω ∂μ = 2 := by
  intro p f g
  have hp_open : ∀ k ≥ 1, 0 < p k ∧ p k < 1 := fun k hk ↦ by
    dsimp only [p]
    split_ifs with h0 h4
    · omega
    · norm_num
    · exact ⟨pow_pos (by norm_num) k, pow_lt_one₀ (by norm_num) (by norm_num) (by omega)⟩
  have hp : ∀ k ≥ 1, 0 ≤ p k ∧ p k ≤ 1 := fun k hk ↦ ⟨(hp_open k hk).1.le, (hp_open k hk).2.le⟩
  have hp_sum : Summable (fun k : ℕ ↦ p (k + 1)) := by
    rw [← summable_nat_add_iff 4]
    have htail :
        (fun k : ℕ ↦ p (k + 4 + 1)) = fun k : ℕ ↦ ((1 / 2 : ℝ) ^ 5) * ((1 / 2 : ℝ)) ^ k := by
      ext k
      simp only [p, show k + 4 + 1 ≠ 0 by omega, show ¬ (k + 4 + 1 ≤ 4) by omega, ↓reduceIte]
      rw [show k + 4 + 1 = 5 + k by omega, pow_add]
    rw [htail]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left ((1 / 2 : ℝ) ^ 5)
  have hf_bdd : ∃ M : ℝ, ∀ k ≥ 1, |f k| ≤ M := ⟨3, fun k _ ↦ by dsimp [f]; split_ifs <;> norm_num⟩
  have hstep : ∀ k ≥ 1, g (k - 1) = p k * f k + (1 - p k) * g k :=
    fun k hk ↦ continuationPayoff_pred_eq hp hf_bdd hk
  have hg_ge4 : ∀ k ≥ 4, g k = 0 := fun k hk ↦
    continuationPayoff_eq_zero_of_reward_support 4
      (fun j hj ↦ by dsimp [f]; split_ifs <;> first | rfl | omega) hk
  have hg3 : g 3 = 1 := by rw [hstep 4 (by omega), hg_ge4 4 le_rfl]; norm_num [p, f]
  have hg2 : g 2 = 2 := by rw [hstep 3 (by omega), hg3]; norm_num [p, f]
  have hg1 : g 1 = 1 := by rw [hstep 2 (by omega), hg2]; norm_num [p, f]
  have hg0 : g 0 = 1 := by rw [hstep 1 (by omega), hg1]; norm_num [p, f]
  have huni : IsUnimodalSeqFromZero g := by
    refine (isUnimodalSeqFromZero_iff_exists_mode g).mpr ⟨2, 2, le_rfl, ?_,
      fun i j h1 hij h2 ↦ by obtain rfl := le_antisymm hij (h2.trans h1); rfl, ?_⟩
    · intro i j hij hj2; have hi2 : i ≤ 2 := by omega
      interval_cases i <;> interval_cases j <;> linarith [hg0, hg1, hg2]
    · intro i j hi2 hij
      by_cases hi4 : 4 ≤ i
      · rw [hg_ge4 i hi4, hg_ge4 j (by omega)]
      · by_cases hj4 : 4 ≤ j
        · rw [hg_ge4 j hj4]; interval_cases i <;> linarith [hg2, hg3]
        · interval_cases i <;> interval_cases j <;> linarith [hg2, hg3]
  have hnot_mono : ¬ IsMonotoneBernoulliProblem f g := by
    rw [isMonotoneBernoulliProblem_iff]; intro hmono
    have h2 := hmono 1 le_rfl (by norm_num [f, hg1]); norm_num [f, hg2] at h2
  obtain ⟨μ, hprob, hX⟩ := exists_infinite_bernoulliTrials hp
  let X := geomTrial
  have hmyopic_cases : ∀ ω,
      stoppedBernoulliReward (bernoulliReward X f 0) (myopicRule X f g) ω =
        X 1 ω + (1 - X 1 ω) *
          stoppedBernoulliReward (bernoulliReward X f 0) (thresholdRule X 3) ω := by
    intro ω
    have hstop_set : ∀ j ≥ 1, g j ≤ f j ↔ j ≠ 2 := by
      intro j hj; by_cases hj4 : 4 ≤ j
      · have hf_nn : 0 ≤ f j := by dsimp [f]; split_ifs <;> norm_num
        exact ⟨fun _ ↦ by omega, fun _ ↦ by linarith [hg_ge4 j hj4]⟩
      · interval_cases j <;> norm_num [f, hg1, hg2, hg3]
    have hX1_val : X 1 ω = if ω 0 then 1 else 0 := by simp [X, geomTrial]
    cases h0 : ω 0
    · have hX1 : X 1 ω = 0 := by simp [hX1_val, h0]
      have hmyopic_eq : myopicRule X f g ω = thresholdRule X 3 ω := by
        rw [myopicRule_def, thresholdRule_def]
        refine iInf_congr fun j ↦ iInf_congr_Prop ?_ fun _ ↦ rfl
        refine ⟨fun ⟨hj1, hXj, hgj⟩ ↦ ?_,
          fun ⟨hj3, hj1, hXj⟩ ↦ ⟨hj1, hXj, (hstop_set j hj1).mpr (by omega)⟩⟩
        have hne2 := (hstop_set j hj1).mp hgj
        have hne1 : j ≠ 1 := by rintro rfl; linarith [hX1]
        exact ⟨by omega, hj1, hXj⟩
      simp [stoppedBernoulliReward_apply, hX1, hmyopic_eq]
    · have hX1 : X 1 ω = 1 := by simp [hX1_val, h0]
      have heq1 : myopicRule X f g ω = ((1 : ℕ) : WithTop ℕ) :=
        le_antisymm ((myopicRule_le_coe_iff X f g ω 1).mpr
          ⟨1, Finset.left_mem_Icc.mpr le_rfl, hX1, by norm_num [f, hg1]⟩)
          (one_le_myopicRule X f g ω)
      rw [stoppedBernoulliReward_apply, heq1, bernoulliReward_coe_of_pos X f 0 le_rfl ω, hX1]
      norm_num [f]
  let g1 : (ℕ → Bool) → ℝ := fun ω ↦ 1 - X 1 ω
  let g2 : (ℕ → Bool) → ℝ :=
    stoppedBernoulliReward (bernoulliReward X f 0) (thresholdRule X 3)
  let S1 : Finset ℕ := {0}; let S2 : Finset ℕ := {2, 3}
  have hind_finset := hX.iIndepFun.indepFun_finset S1 S2 (by simp [S1, S2])
    fun k ↦ hX.measurable (by omega)
  let φ2 : (S2 → ℝ) → ℝ := fun u ↦
    if u ⟨2, by simp [S2]⟩ = 1 then f 3 else if u ⟨3, by simp [S2]⟩ = 1 then f 4 else 0
  have hg2_eq : g2 = φ2 ∘ (fun ω (i : S2) ↦ X (i.1 + 1) ω) := by
    ext ω; dsimp [g2, φ2]
    have hthr_val (n : ℕ) (hn3 : 3 ≤ n) (hXn : X n ω = 1)
        (hprev : ∀ r, 3 ≤ r → r < n → X r ω ≠ 1) :
        thresholdRule X 3 ω = ((n : ℕ) : WithTop ℕ) := by
      apply le_antisymm ((thresholdRule_le_coe_iff X 3 ω n).mpr
        ⟨n, Finset.mem_Icc.mpr ⟨max_le hn3 (by omega), le_rfl⟩, hXn⟩)
      rw [thresholdRule_def]; refine le_iInf₂ fun k hk ↦ Nat.cast_le.mpr ?_
      by_contra hlt; push Not at hlt; exact hprev k hk.1 (by omega) hk.2.2
    by_cases h3 : X 3 ω = 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h3 h), stoppedBernoulliReward_apply,
        hthr_val 3 le_rfl h3 (fun _ _ h ↦ by omega),
        bernoulliReward_coe_of_pos X f 0 (by omega) ω, h3, one_mul]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h3)]
      by_cases h4 : X 4 ω = 1
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h4 h), stoppedBernoulliReward_apply,
          hthr_val 4 (by omega) h4 (fun r _ hr2 ↦ (by omega : r = 3) ▸ h3),
          bernoulliReward_coe_of_pos X f 0 (by omega) ω, h4, one_mul]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h4), stoppedBernoulliReward_apply]
        cases h : thresholdRule X 3 ω with
        | top => rw [bernoulliReward_top]
        | coe n =>
          obtain ⟨k, hk, hXk⟩ := (thresholdRule_le_coe_iff X 3 ω n).mp h.le
          rw [Finset.mem_Icc] at hk
          have hk3 : 3 ≤ k := (le_max_left 3 1).trans hk.1
          have hn5 : 5 ≤ n := by
            by_contra hlt; have hk4 : k ≤ 4 := by omega
            interval_cases k <;> contradiction
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          rw [bernoulliReward_def]
          simp [f, show m ≠ 0 by omega, show m + 1 ≠ 2 by omega,
            show m + 1 ≠ 3 by omega, show m + 1 ≠ 4 by omega]
  have hg1_meas : Measurable g1 := measurable_const.sub (hX.measurable le_rfl)
  have hφ2_meas : Measurable φ2 :=
    Measurable.ite ((measurable_pi_apply _) (measurableSet_singleton 1)) measurable_const <|
      Measurable.ite ((measurable_pi_apply _) (measurableSet_singleton 1)) measurable_const
        measurable_const
  have hg2_meas : Measurable g2 := by
    rw [hg2_eq]
    exact hφ2_meas.comp (measurable_pi_iff.mpr fun i ↦ hX.measurable (by omega))
  have hind : IndepFun g1 g2 μ := by
    rw [show g1 = (fun u : S1 → ℝ ↦ 1 - u ⟨0, by simp [S1]⟩) ∘
        (fun ω (i : S1) ↦ X (i.1 + 1) ω) by ext ω; rfl, hg2_eq]
    exact hind_finset.comp (measurable_const.sub (measurable_pi_apply _)) hφ2_meas
  have hint_prod :
      ∫ ω : ℕ → Bool, g1 ω * g2 ω ∂μ =
        (∫ ω : ℕ → Bool, g1 ω ∂μ) * ∫ ω : ℕ → Bool, g2 ω ∂μ :=
    IndepFun.integral_fun_mul_eq_mul_integral hind hg1_meas.aestronglyMeasurable
      hg2_meas.aestronglyMeasurable
  have hX1_int : Integrable (X 1) μ :=
    Integrable.of_bound (hX.measurable le_rfl).aestronglyMeasurable 1
      (ae_of_all μ fun ω ↦ by rw [Real.norm_eq_abs]; exact hX.abs_le_one le_rfl ω)
  have hprod_int : Integrable (fun ω ↦ g1 ω * g2 ω) μ := by
    refine Integrable.of_bound (hg1_meas.mul hg2_meas).aestronglyMeasurable 3
      (ae_of_all μ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hg1_le : |g1 ω| ≤ 1 := by
      dsimp [g1, X]; rcases hX.zero_or_one le_rfl ω with h | h <;> rw [h] <;> norm_num
    have hg2_le : |g2 ω| ≤ 3 := by
      rw [hg2_eq]; dsimp [φ2]; split_ifs <;> norm_num [f]
    exact (mul_le_mul hg1_le hg2_le (abs_nonneg _) zero_le_one).trans (by norm_num)
  have hint_x1 : ∫ ω : ℕ → Bool, X 1 ω ∂μ = 1 / 2 := by
    rw [hX.integral_eq le_rfl]; norm_num [p]
  have hint_thr3 : ∫ ω : ℕ → Bool, g2 ω ∂μ = 2 := by
    rw [integral_stoppedBernoulliReward_thresholdRule hX hf_bdd 2]; exact hg2
  have hint_myopic : ∫ ω : ℕ → Bool,
      stoppedBernoulliReward (bernoulliReward X f 0) (myopicRule X f g) ω ∂μ = 3 / 2 := by
    simp_rw [hmyopic_cases]
    rw [integral_add hX1_int hprod_int, hint_x1, hint_prod,
      integral_sub (integrable_const 1) hX1_int, integral_const,
      probReal_univ, one_smul, hint_x1, hint_thr3]; norm_num
  exact ⟨hp_open, hp_sum, hg0, hg1, hg2, hg3, hg_ge4, huni, hnot_mono,
    ℕ → Bool, inferInstance, μ, hprob, X, hX, hint_myopic, hint_thr3⟩

end Counterexamples
end
end Papers.arxiv_2411_07103
