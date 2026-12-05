module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sijin Chen, Omar Hagrass, Jason M.
   Klusowski, "Decoding Game: On Minimax Optimality of Heuristic Text Generation Strategies",
   arXiv:2410.03968 (v1), https://arxiv.org/abs/2410.03968. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Papers.arxiv_2410_03968.GeneralMinimax
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Log-Likelihood Decoding Game and Surprisal-Entropy Equivalence (`arXiv:2410.03968v1`)

This module specializes the general $f$-Decoding Game theory to $f = \log$, proving the exact
inner-minimization characterization (`thm_opt_p_log`), the minimax-optimal Strategist strategy
(`thm_opt_q_log`), its first-order approximation (`coro_opt_q_log`), and the information-theoretic
surprisal-entropy equivalence with prefix-mass bounds for *Decoding Game: On Minimax Optimality of
Heuristic Text Generation Strategies* by Sijin Chen, Omar Hagrass, and Jason M. Klusowski
(`arXiv:2410.03968v1`), all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_03968.lt_weights_iff_le_activeThreshold`,
  `Papers.arxiv_2410_03968.weights_le_iff_activeThreshold_lt`,
  `Papers.arxiv_2410_03968.logRegWeight_pos_le_activeThreshold`,
  `Papers.arxiv_2410_03968.satisfiesGenObjectiveAss_log`: active-index cutoff equivalence,
  positivity and correspondence of `logRegWeight`, and verification of `SatisfiesGenObjectiveAss`.
- `Papers.arxiv_2410_03968.oneStepWorstCase_eq_bot_of_activeThreshold_lt`,
  `Papers.arxiv_2410_03968.oneStepWorstCase_eq_sup'_of_tail_eq_zero`,
  `Papers.arxiv_2410_03968.oneStepWorstCase_eq_norm_of_tail_eq_zero`,
  `Papers.arxiv_2410_03968.thm_opt_p_log`: Theorem 3.3 characterization of Nature's worst-case
  log-likelihood payoff (both `⊥` and $\ell_\infty$-regularized branches) and attainment.
- `Papers.arxiv_2410_03968.logSupportThreshold_eq_genSupportThreshold`,
  `Papers.arxiv_2410_03968.logSupportThreshold_le_activeThreshold`,
  `Papers.arxiv_2410_03968.thm_opt_q_log`: Theorem 3.4 closed-form optimal Strategist
  distribution for `(ODG)` derived from `thm_general_form_of_strictMonoOn`.
- `Papers.arxiv_2410_03968.logFirstOrderThresholdSum`,
  `Papers.arxiv_2410_03968.logFirstOrderSupportThreshold`,
  `Papers.arxiv_2410_03968.tendsto_logRegWeight_nhdsGT_zero`,
  `Papers.arxiv_2410_03968.coro_opt_q_log`: Corollary 3.5 first-order weight convergence and
  first-order $\ell_\infty$-regularized optimality of tail-truncated rescaled probabilities.
- `Papers.arxiv_2410_03968.prefixMass`, `Papers.arxiv_2410_03968.prefixTruncatedSimplex`,
  `Papers.arxiv_2410_03968.prefixNormalizedPMF`,
  `Papers.arxiv_2410_03968.logFirstOrderThresholdSum_le_iff_surprisal_le_entropy`,
  `Papers.arxiv_2410_03968.prefixMass_bounds_of_lt`: surprisal-entropy equivalence and
  prefix-mass bounds.

## Source correspondence

- `theory.tex:5–24`:
  standing assumptions and Theorem 3.3.
- `theory.tex:35, 39–54`: zero-budget greedy
  limit, Theorem 3.4, Corollary 3.5, surprisal-entropy equivalence, and Footnote 2.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-wide formalization notes.
-/

public section

namespace Papers.arxiv_2410_03968

open Convexity Finset Filter Set
open scoped Topology

section ActiveThresholdAndLogWeights

/-- Under sorted positive weights and `SatisfiesLogBudget`, the TV budget `ε` is positive. -/
theorem eps_pos_of_satisfiesLogBudget {d : ℕ} [NeZero d] {pHat : StdSimplex ℝ (Fin d)} {ε : ℝ}
    (hOrd : IsSortedPosSimplex pHat) (hbud : SatisfiesLogBudget pHat ε) : 0 < ε :=
  lt_of_lt_of_le ((isSortedPosSimplex_iff pHat).mp hOrd |>.1 (Fin.rev 0))
    ((satisfiesLogBudget_iff pHat ε).mp hbud).1

/-- Under `SatisfiesLogBudget`, the vocabulary size `d` is at least `2`. -/
theorem two_le_of_satisfiesLogBudget {d : ℕ} [NeZero d] {pHat : StdSimplex ℝ (Fin d)} {ε : ℝ}
    (hbud : SatisfiesLogBudget pHat ε) : 2 ≤ d := by
  rw [satisfiesLogBudget_iff] at hbud
  by_contra hd
  have hd1 : d = 1 := by have := NeZero.ne d; omega
  have hrev : Fin.rev (0 : Fin d) = 0 := by ext; simp [hd1]
  rw [hrev] at hbud
  exact not_lt_of_ge hbud.1 hbud.2

/-- Under `IsSortedPosSimplex` and `SatisfiesLogBudget`, `Real.log` satisfies
`SatisfiesGenObjectiveAss` in regime (i). -/
theorem satisfiesGenObjectiveAss_log {d : ℕ} [NeZero d] {pHat : StdSimplex ℝ (Fin d)} {ε : ℝ}
    (hbud : SatisfiesLogBudget pHat ε) :
    SatisfiesGenObjectiveAss Real.log pHat ε := by
  rw [satisfiesLogBudget_iff] at hbud
  rw [satisfiesGenObjectiveAss_def]
  exact ⟨Real.strictMonoOn_log.monotoneOn, strictConcaveOn_log_Ioi.concaveOn,
    Or.inl ⟨hbud.1, hbud.2, Real.tendsto_log_nhdsGT_zero⟩⟩

/-- When `ε < pHat.weights 0`, `activeThreshold pHat ε` satisfies `ε < pHat.weights hatI` and is
the maximum index in `Fin d` with this property. -/
theorem activeThreshold_spec {d : ℕ} [NeZero d] {pHat : StdSimplex ℝ (Fin d)} {ε : ℝ}
    (hε0 : ε < pHat.weights 0) :
    ε < pHat.weights (activeThreshold pHat ε) ∧
      ∀ i : Fin d, ε < pHat.weights i → i ≤ activeThreshold pHat ε := by
  let A := Finset.univ.filter fun i : Fin d ↦ ε < pHat.weights i
  have hAne : A.Nonempty := activeSet_nonempty_of_lt_zero hε0
  have heq : activeThreshold pHat ε = A.max' hAne := by
    simp [activeThreshold_def, A, hAne]
  rw [heq]
  exact ⟨(Finset.mem_filter.mp (Finset.max'_mem A hAne)).2,
    fun i hi ↦ Finset.le_max' A i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)⟩

/-- Active-index characterization: under `IsSortedPosSimplex pHat` and `ε < pHat.weights 0`,
`ε < pHat.weights i` if and only if `i ≤ activeThreshold pHat ε`. -/
theorem lt_weights_iff_le_activeThreshold {d : ℕ} [NeZero d] {pHat : StdSimplex ℝ (Fin d)}
    {ε : ℝ} (hOrd : IsSortedPosSimplex pHat) (hε0 : ε < pHat.weights 0) (i : Fin d) :
    ε < pHat.weights i ↔ i ≤ activeThreshold pHat ε := by
  obtain ⟨hActive, hMax⟩ := activeThreshold_spec hε0
  exact ⟨hMax i, fun hi ↦ lt_of_lt_of_le hActive
    (((isSortedPosSimplex_iff pHat).mp hOrd).2 hi)⟩

/-- Inactive-tail characterization: under `IsSortedPosSimplex pHat` and `ε < pHat.weights 0`,
`pHat.weights i ≤ ε` if and only if `activeThreshold pHat ε < i`. -/
theorem weights_le_iff_activeThreshold_lt {d : ℕ} [NeZero d] {pHat : StdSimplex ℝ (Fin d)}
    {ε : ℝ} (hOrd : IsSortedPosSimplex pHat) (hε0 : ε < pHat.weights 0) (i : Fin d) :
    pHat.weights i ≤ ε ↔ activeThreshold pHat ε < i := by
  rw [← not_lt, lt_weights_iff_le_activeThreshold hOrd hε0 i, not_le]

/-- Under `SatisfiesLogBudget pHat ε`, the active cutoff `activeThreshold pHat ε` is strictly less
than `Fin.rev 0`. -/
theorem activeThreshold_lt_last {d : ℕ} [NeZero d] {pHat : StdSimplex ℝ (Fin d)} {ε : ℝ}
    (hOrd : IsSortedPosSimplex pHat) (hbud : SatisfiesLogBudget pHat ε) :
    activeThreshold pHat ε < Fin.rev 0 :=
  (weights_le_iff_activeThreshold_lt hOrd ((satisfiesLogBudget_iff pHat ε).mp hbud).2
    (Fin.rev 0)).mp ((satisfiesLogBudget_iff pHat ε).mp hbud).1

/-- For any positive weight `pHat.weights i > ε`, `logRegWeight pHat ε i` coincides with
`genRegWeight Real.log pHat ε i`. -/
theorem logRegWeight_eq_genRegWeight_log {d : ℕ} {pHat : StdSimplex ℝ (Fin d)} {ε : ℝ}
    {i : Fin d} (hp : 0 < pHat.weights i) (hi : ε < pHat.weights i) :
    logRegWeight pHat ε i = genRegWeight Real.log pHat ε i := by
  rw [logRegWeight_def, genRegWeight_def, Real.log_div hp.ne' (sub_pos.mpr hi).ne']

/-- Whenever `0 < ε` and `ε < pHat.weights i`, the log-regularization weight
`logRegWeight pHat ε i` is strictly positive. -/
theorem logRegWeight_pos {d : ℕ} {pHat : StdSimplex ℝ (Fin d)} {ε : ℝ} {i : Fin d}
    (hε : 0 < ε) (hi : ε < pHat.weights i) :
    0 < logRegWeight pHat ε i := by
  rw [logRegWeight_def]
  have hsub : 0 < pHat.weights i - ε := sub_pos.mpr hi
  have hgt_one : 1 < pHat.weights i / (pHat.weights i - ε) := by
    rw [one_lt_div hsub]
    linarith
  exact div_pos hε (Real.log_pos hgt_one)

/-- Under `IsSortedPosSimplex pHat` and `SatisfiesLogBudget pHat ε`, `logRegWeight pHat ε i`
is strictly positive and equals `genRegWeight Real.log pHat ε i` for all active indices
`i ≤ activeThreshold pHat ε`. -/
theorem logRegWeight_pos_le_activeThreshold {d : ℕ} [NeZero d] {pHat : StdSimplex ℝ (Fin d)}
    {ε : ℝ} (hOrd : IsSortedPosSimplex pHat) (hbud : SatisfiesLogBudget pHat ε) :
    ∀ i ≤ activeThreshold pHat ε,
      0 < logRegWeight pHat ε i ∧ logRegWeight pHat ε i = genRegWeight Real.log pHat ε i := by
  intro i hi
  have hε : 0 < ε := eps_pos_of_satisfiesLogBudget hOrd hbud
  have hε0 : ε < pHat.weights 0 := ((satisfiesLogBudget_iff pHat ε).mp hbud).2
  have hi_gt : ε < pHat.weights i := (lt_weights_iff_le_activeThreshold hOrd hε0 i).mpr hi
  have hp_pos : 0 < pHat.weights i := ((isSortedPosSimplex_iff pHat).mp hOrd).1 i
  exact ⟨logRegWeight_pos hε hi_gt, logRegWeight_eq_genRegWeight_log hp_pos hi_gt⟩

end ActiveThresholdAndLogWeights

section OneStepPOptimality

/-- When `d > 0`, the active-prefix index set `{i : Fin d | i ≤ activeThreshold pHat ε}`
always contains `0` and is therefore nonempty. -/
lemma activePrefix_nonempty {d : ℕ} [NeZero d] (pHat : StdSimplex ℝ (Fin d)) (ε : ℝ) :
    (Finset.univ.filter (· ≤ activeThreshold pHat ε)).Nonempty :=
  ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, Fin.zero_le _⟩⟩

/-- Tail-truncation penalty (`thm:opt-p-log`, `⊥` branch): if `q` assigns nonzero probability to
some token `i > activeThreshold pHat ε`, Nature drives the worst-case payoff to `-∞` (`⊥`). -/
theorem oneStepWorstCase_eq_bot_of_activeThreshold_lt {d : ℕ} [NeZero d]
    {q pHat : StdSimplex ℝ (Fin d)} {ε : ℝ} (hOrd : IsSortedPosSimplex pHat)
    (hbud : SatisfiesLogBudget pHat ε)
    (hTail : ∃ i : Fin d, activeThreshold pHat ε < i ∧ q.weights i ≠ 0) :
    oneStepWorstCase q pHat ε = ⊥ := by
  have hε0 : ε < pHat.weights 0 := ((satisfiesLogBudget_iff pHat ε).mp hbud).2
  rw [← oneStepObjWorstCase_log]
  refine oneStepObjWorstCase_eq_bot_of_tail_ne_zero hε0 Real.tendsto_log_nhdsGT_zero ?_
  rcases hTail with ⟨i, hi, hqi⟩
  exact ⟨i, (weights_le_iff_activeThreshold_lt hOrd hε0 i).mpr hi, hqi⟩

/-- Finite branch of Theorem 3.3 in `Finset.sup'` form: when `q` vanishes on
`i > activeThreshold pHat ε`, the worst-case log-likelihood payoff equals
`qᵀ log pHat - ε * sup_{i ≤ activeThreshold pHat ε} (q i / logRegWeight pHat ε i)`. -/
theorem oneStepWorstCase_eq_sup'_of_tail_eq_zero {d : ℕ} [NeZero d]
    {q pHat : StdSimplex ℝ (Fin d)} {ε : ℝ} (hOrd : IsSortedPosSimplex pHat)
    (hbud : SatisfiesLogBudget pHat ε)
    (hqTail : ∀ i : Fin d, activeThreshold pHat ε < i → q.weights i = 0) :
    oneStepWorstCase q pHat ε =
      Real.toEReal ((∑ i : Fin d, q.weights i * Real.log (pHat.weights i)) -
        ε * (Finset.univ.filter (· ≤ activeThreshold pHat ε)).sup'
          (activePrefix_nonempty pHat ε) (fun i ↦ q.weights i / logRegWeight pHat ε i)) := by
  have hε : 0 < ε := eps_pos_of_satisfiesLogBudget hOrd hbud
  have hε0 : ε < pHat.weights 0 := ((satisfiesLogBudget_iff pHat ε).mp hbud).2
  have hLast : pHat.weights (Fin.rev 0) ≤ ε := ((satisfiesLogBudget_iff pHat ε).mp hbud).1
  have hTail' : ∀ j : Fin d, pHat.weights j ≤ ε → q.weights j = 0 := fun j hj ↦
    hqTail j ((weights_le_iff_activeThreshold_lt hOrd hε0 j).mp hj)
  have hmain := (oneStepObjWorstCase_eq_of_tail_eq_zero hOrd Real.strictMonoOn_log.monotoneOn
    strictConcaveOn_log_Ioi.concaveOn hLast hε0 hTail').1
  rw [oneStepObjWorstCase_log] at hmain
  rw [hmain]
  congr 2
  let P := Finset.univ.filter (· ≤ activeThreshold pHat ε)
  let A := Finset.univ.filter fun i : Fin d ↦ ε < pHat.weights i
  have hAP : A = P := by
    ext i
    simp only [A, P, Finset.mem_filter, Finset.mem_univ, true_and]
    exact lt_weights_iff_le_activeThreshold hOrd hε0 i
  have hPne : P.Nonempty := activePrefix_nonempty pHat ε
  have hAne : A.Nonempty := activeSet_nonempty_of_lt_zero hε0
  have hmul :
      A.sup' hAne (fun i ↦ q.weights i * (Real.log (pHat.weights i) -
          Real.log (pHat.weights i - ε))) =
        ε * P.sup' hPne (fun i ↦ q.weights i / logRegWeight pHat ε i) := by
    apply le_antisymm
    · refine Finset.sup'_le hAne _ fun i hiA ↦ ?_
      have hiP : i ∈ P := hAP ▸ hiA
      have hi_le : i ≤ activeThreshold pHat ε := (Finset.mem_filter.mp hiP).2
      have hlog : Real.log (pHat.weights i) - Real.log (pHat.weights i - ε) =
          ε / logRegWeight pHat ε i := by
        have hgt : ε < pHat.weights i := (lt_weights_iff_le_activeThreshold hOrd hε0 i).mpr hi_le
        have hw := (logRegWeight_pos_le_activeThreshold hOrd hbud i hi_le).1
        rw [logRegWeight_def]
        rw [Real.log_div (((isSortedPosSimplex_iff pHat).mp hOrd).1 i).ne'
          (sub_pos.mpr hgt).ne']
        field_simp [hε.ne', hw.ne']
      have heq : q.weights i * (Real.log (pHat.weights i) - Real.log (pHat.weights i - ε)) =
          ε * (q.weights i / logRegWeight pHat ε i) := by
        rw [hlog]; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun k ↦ q.weights k / logRegWeight pHat ε k) hiP) hε.le
    · obtain ⟨i₀, hi₀P, hi₀_eq⟩ :=
        Finset.exists_mem_eq_sup' hPne (fun i ↦ q.weights i / logRegWeight pHat ε i)
      have hi₀A : i₀ ∈ A := hAP.symm ▸ hi₀P
      have hi₀_le : i₀ ≤ activeThreshold pHat ε := (Finset.mem_filter.mp hi₀P).2
      have hi₀_gt : ε < pHat.weights i₀ :=
        (lt_weights_iff_le_activeThreshold hOrd hε0 i₀).mpr hi₀_le
      have hsub_pos : 0 < Real.log (pHat.weights i₀) - Real.log (pHat.weights i₀ - ε) :=
        sub_pos.mpr (Real.log_lt_log (sub_pos.mpr hi₀_gt) (by linarith))
      have heq : ε * (q.weights i₀ / logRegWeight pHat ε i₀) =
          q.weights i₀ * (Real.log (pHat.weights i₀) - Real.log (pHat.weights i₀ - ε)) := by
        rw [logRegWeight_def,
          Real.log_div (((isSortedPosSimplex_iff pHat).mp hOrd).1 i₀).ne'
            (sub_pos.mpr hi₀_gt).ne']
        field_simp [hε.ne', hsub_pos.ne']
      rw [hi₀_eq, heq]
      exact Finset.le_sup' (fun i ↦ q.weights i *
        (Real.log (pHat.weights i) - Real.log (pHat.weights i - ε))) hi₀A
  exact hmul

/-- Equality between the $\ell_\infty$ pi-norm of the masked ratio vector and the `Finset.sup'`
over active prefix indices `i ≤ activeThreshold pHat ε`. -/
theorem norm_activePrefixRatio_eq_sup' {d : ℕ} [NeZero d] (q pHat : StdSimplex ℝ (Fin d))
    {ε : ℝ} (hOrd : IsSortedPosSimplex pHat) (hbud : SatisfiesLogBudget pHat ε) :
    ‖fun i : Fin d ↦
        if i ≤ activeThreshold pHat ε then q.weights i / logRegWeight pHat ε i else 0‖ =
      (Finset.univ.filter (· ≤ activeThreshold pHat ε)).sup'
        (activePrefix_nonempty pHat ε) (fun i ↦ q.weights i / logRegWeight pHat ε i) := by
  let hatI := activeThreshold pHat ε
  let P := Finset.univ.filter (· ≤ hatI)
  let hPne := activePrefix_nonempty pHat ε
  let v : Fin d → ℝ := fun i ↦ if i ≤ hatI then q.weights i / logRegWeight pHat ε i else 0
  have hv_nonneg : ∀ i : Fin d, 0 ≤ v i := fun i ↦ by
    dsimp [v]
    split_ifs with hi
    · exact div_nonneg (q.weights_nonneg i)
        (logRegWeight_pos_le_activeThreshold hOrd hbud i hi).1.le
    · exact le_rfl
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonempty]
    intro i
    rw [Real.norm_of_nonneg (hv_nonneg i)]
    dsimp [v]
    split_ifs with hi
    · exact Finset.le_sup' (fun k ↦ q.weights k / logRegWeight pHat ε k)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    · have h0_nonneg : 0 ≤ q.weights 0 / logRegWeight pHat ε 0 :=
        div_nonneg (q.weights_nonneg 0)
          (logRegWeight_pos_le_activeThreshold hOrd hbud 0 (Fin.zero_le hatI)).1.le
      exact h0_nonneg.trans (Finset.le_sup' (fun k ↦ q.weights k / logRegWeight pHat ε k)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, Fin.zero_le hatI⟩))
  · refine Finset.sup'_le hPne _ fun i hi ↦ ?_
    have hi_le : i ≤ hatI := (Finset.mem_filter.mp hi).2
    have hvi : q.weights i / logRegWeight pHat ε i = ‖v i‖ := by
      rw [Real.norm_of_nonneg (hv_nonneg i)]
      simp [v, hi_le]
    rw [hvi]
    exact norm_le_pi_norm v i

/-- Finite branch of Theorem 3.3 in $\ell_\infty$-norm form (`theory.tex:20`). -/
theorem oneStepWorstCase_eq_norm_of_tail_eq_zero {d : ℕ} [NeZero d]
    {q pHat : StdSimplex ℝ (Fin d)} {ε : ℝ} (hOrd : IsSortedPosSimplex pHat)
    (hbud : SatisfiesLogBudget pHat ε)
    (hqTail : ∀ i : Fin d, activeThreshold pHat ε < i → q.weights i = 0) :
    oneStepWorstCase q pHat ε =
      Real.toEReal ((∑ i : Fin d, q.weights i * Real.log (pHat.weights i)) -
        ε * ‖fun i : Fin d ↦
          if i ≤ activeThreshold pHat ε then q.weights i / logRegWeight pHat ε i else 0‖) := by
  rw [oneStepWorstCase_eq_sup'_of_tail_eq_zero hOrd hbud hqTail,
    norm_activePrefixRatio_eq_sup' q pHat hOrd hbud]

/-- **Theorem 3.3 (`theory.tex:16-24`)** — Under `IsSortedPosSimplex`
and `SatisfiesLogBudget`, Nature attains its worst-case payoff `oneStepWorstCase q pHat ε`, which
equals `qᵀ log pHat - ε ‖q_{1:\hat\imath} / ŵ‖_∞` when `q` is supported on
`i ≤ activeThreshold pHat ε` and `⊥` (`-∞`) otherwise. -/
theorem thm_opt_p_log {d : ℕ} [NeZero d] {q pHat : StdSimplex ℝ (Fin d)} {ε : ℝ}
    (hOrd : IsSortedPosSimplex pHat) (hbud : SatisfiesLogBudget pHat ε) :
    let hatI := activeThreshold pHat ε
    (∃ pOpt : StdSimplex ℝ (Fin d), IsOptOneStepLogP q pHat ε pOpt) ∧
      ((∀ i : Fin d, hatI < i → q.weights i = 0) →
        oneStepWorstCase q pHat ε =
          Real.toEReal ((∑ i : Fin d, q.weights i * Real.log (pHat.weights i)) -
            ε * ‖fun i : Fin d ↦
              if i ≤ hatI then q.weights i / logRegWeight pHat ε i else 0‖)) ∧
      ((∃ i : Fin d, hatI < i ∧ q.weights i ≠ 0) →
        oneStepWorstCase q pHat ε = ⊥) := by
  have hε : 0 < ε := eps_pos_of_satisfiesLogBudget hOrd hbud
  have hε0 : ε < pHat.weights 0 := ((satisfiesLogBudget_iff pHat ε).mp hbud).2
  have hLast : pHat.weights (Fin.rev 0) ≤ ε := ((satisfiesLogBudget_iff pHat ε).mp hbud).1
  refine ⟨?_, fun hTail ↦ oneStepWorstCase_eq_norm_of_tail_eq_zero hOrd hbud hTail,
    fun hTail ↦ oneStepWorstCase_eq_bot_of_activeThreshold_lt hOrd hbud hTail⟩
  by_cases hTail : ∃ i : Fin d, activeThreshold pHat ε < i ∧ q.weights i ≠ 0
  · obtain ⟨i, hi, hqi⟩ := hTail
    have hi_ne0 : i ≠ 0 := fun h0 ↦ not_lt_of_ge (Fin.zero_le (activeThreshold pHat ε)) (h0 ▸ hi)
    have hp_le : pHat.weights i ≤ ε :=
      (weights_le_iff_activeThreshold_lt hOrd hε0 i).mpr hi
    let pOpt := pairPerturb pHat (pHat.weights i) i 0 hi_ne0 (pHat.weights_nonneg i) le_rfl
    refine ⟨pOpt, ?_⟩
    rw [isOptOneStepLogP_iff]
    refine ⟨pairPerturb_mem_tvBall pHat i 0 hi_ne0 (pHat.weights_nonneg i) le_rfl hp_le, ?_⟩
    rw [oneStepWorstCase_eq_bot_of_activeThreshold_lt hOrd hbud ⟨i, hi, hqi⟩,
      oneStepLogPayoff_eq_bot_iff]
    exact ⟨i, hqi, by simp [pOpt, hi_ne0]⟩
  · push Not at hTail
    have hTail' : ∀ j : Fin d, pHat.weights j ≤ ε → q.weights j = 0 := fun j hj ↦
      hTail j ((weights_le_iff_activeThreshold_lt hOrd hε0 j).mp hj)
    obtain ⟨pOpt, hpOpt_mem, hpOpt_eq⟩ :=
      (oneStepObjWorstCase_eq_of_tail_eq_zero hOrd Real.strictMonoOn_log.monotoneOn
        strictConcaveOn_log_Ioi.concaveOn hLast hε0 hTail').2
    rw [oneStepObjPayoff_log, oneStepObjWorstCase_log] at hpOpt_eq
    refine ⟨pOpt, ?_⟩
    rw [isOptOneStepLogP_iff]
    exact ⟨hpOpt_mem, hpOpt_eq⟩

/-- Zero-budget greedy remark (`theory.tex:35`): when `ε = 0` and `pHat` has sorted positive
weights, there is no adversary perturbation and the point mass at index `0` is optimal for
`(ODG)`. -/
theorem isOptOneStepLogQ_zero_single_zero {d : ℕ} [NeZero d] {pHat : StdSimplex ℝ (Fin d)}
    (hOrd : IsSortedPosSimplex pHat) :
    IsOptOneStepLogQ pHat 0 (StdSimplex.single (0 : Fin d)) := by
  have hOrd' := (isSortedPosSimplex_iff pHat).mp hOrd
  have hworst : ∀ q : StdSimplex ℝ (Fin d),
      oneStepWorstCase q pHat 0 = oneStepLogPayoff q pHat := fun q ↦ by
    rw [oneStepWorstCase_def]
    apply le_antisymm
    · exact biInf_le _ (self_mem_tvBall pHat le_rfl)
    · refine le_iInf₂ fun p hp ↦ ?_
      rw [mem_tvBall_iff] at hp
      have hpeq : p = pHat := (tvDist_eq_zero_iff p pHat).mp
        (le_antisymm hp (tvDist_nonneg p pHat))
      subst hpeq
      exact le_rfl
  rw [isOptOneStepLogQ_iff]
  intro q
  rw [hworst q, hworst (StdSimplex.single 0),
    oneStepLogPayoff_eq_sum_real q pHat (fun i _ ↦ hOrd'.1 i),
    oneStepLogPayoff_eq_sum_real (StdSimplex.single 0) pHat (fun i _ ↦ hOrd'.1 i),
    EReal.coe_le_coe_iff]
  simp only [StdSimplex.weights_single, Finsupp.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  calc
    ∑ i : Fin d, q.weights i * Real.log (pHat.weights i)
      ≤ ∑ i : Fin d, q.weights i * Real.log (pHat.weights 0) := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            (Real.log_le_log (hOrd'.1 i) (hOrd'.2 (Fin.zero_le i))) (q.weights_nonneg i)
    _ = Real.log (pHat.weights 0) := by
          rw [← Finset.sum_mul, q.total_of_fintype, one_mul]

end OneStepPOptimality

section OneStepQOptimality

private lemma log_thresholdSum_eq_eps_mul_genThresholdSum {d : ℕ}
    {pHat : StdSimplex ℝ (Fin d)} {ε : ℝ} (hOrd : IsSortedPosSimplex pHat)
    (I : Fin d) (hI : ε < pHat.weights I) :
    ∑ i ∈ Finset.univ.filter (· < I),
        logRegWeight pHat ε i * Real.log (pHat.weights i / pHat.weights I) =
      ε * genThresholdSum Real.log pHat ε I := by
  have hOrd' := (isSortedPosSimplex_iff pHat).mp hOrd
  rw [genThresholdSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_lt : i < I := (Finset.mem_filter.mp hi).2
  have hi_gt : ε < pHat.weights i := lt_of_lt_of_le hI (hOrd'.2 hi_lt.le)
  rw [logRegWeight_eq_genRegWeight_log (hOrd'.1 i) hi_gt, genRegWeight_def,
    Real.log_div (hOrd'.1 i).ne' (hOrd'.1 I).ne']
  ring

/-- Equivalence of support cutoffs (`theory.tex:41` vs `theory.tex:84`): under
`IsSortedPosSimplex pHat` and `SatisfiesLogBudget pHat ε`,
`logSupportThreshold pHat ε = genSupportThreshold Real.log pHat ε`. -/
theorem logSupportThreshold_eq_genSupportThreshold {d : ℕ} [NeZero d]
    {pHat : StdSimplex ℝ (Fin d)} {ε : ℝ} (hOrd : IsSortedPosSimplex pHat)
    (hbud : SatisfiesLogBudget pHat ε) :
    logSupportThreshold pHat ε = genSupportThreshold Real.log pHat ε := by
  have hε : 0 < ε := eps_pos_of_satisfiesLogBudget hOrd hbud
  have hfilt :
      (Finset.univ.filter fun I : Fin d ↦
        (∑ i ∈ Finset.univ.filter (· < I),
          logRegWeight pHat ε i * Real.log (pHat.weights i / pHat.weights I)) ≤ ε ∧
          ε < pHat.weights I) =
      (Finset.univ.filter fun I : Fin d ↦
        genThresholdSum Real.log pHat ε I ≤ 1 ∧ ε < pHat.weights I) := by
    ext I
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hle, hI⟩
      rw [log_thresholdSum_eq_eps_mul_genThresholdSum hOrd I hI] at hle
      exact ⟨(mul_le_iff_le_one_right hε).mp hle, hI⟩
    · rintro ⟨hle, hI⟩
      rw [log_thresholdSum_eq_eps_mul_genThresholdSum hOrd I hI]
      exact ⟨(mul_le_iff_le_one_right hε).mpr hle, hI⟩
  simp only [logSupportThreshold_def, genSupportThreshold_def, hfilt]

/-- `logSupportThreshold pHat ε` satisfies the cumulative weighted-surprisal threshold and stays
within the active region `{I | ε < pHat.weights I}`. -/
theorem logSupportThreshold_spec {d : ℕ} [NeZero d] {pHat : StdSimplex ℝ (Fin d)} {ε : ℝ}
    (hOrd : IsSortedPosSimplex pHat) (hbud : SatisfiesLogBudget pHat ε) :
    (∑ i ∈ Finset.univ.filter (· < logSupportThreshold pHat ε),
        logRegWeight pHat ε i *
          Real.log (pHat.weights i / pHat.weights (logSupportThreshold pHat ε))) ≤ ε ∧
      ε < pHat.weights (logSupportThreshold pHat ε) := by
  have hε : 0 < ε := eps_pos_of_satisfiesLogBudget hOrd hbud
  have hε0 : ε < pHat.weights 0 := ((satisfiesLogBudget_iff pHat ε).mp hbud).2
  have hSpec := genSupportThreshold_spec (f := Real.log) hε0
  rw [← logSupportThreshold_eq_genSupportThreshold hOrd hbud] at hSpec
  refine ⟨?_, hSpec.2⟩
  rw [log_thresholdSum_eq_eps_mul_genThresholdSum hOrd _ hSpec.2]
  exact (mul_le_iff_le_one_right hε).mpr hSpec.1

/-- Support bound (`theory.tex:52`): `logSupportThreshold pHat ε ≤ activeThreshold pHat ε`. -/
theorem logSupportThreshold_le_activeThreshold {d : ℕ} [NeZero d]
    {pHat : StdSimplex ℝ (Fin d)} {ε : ℝ} (hOrd : IsSortedPosSimplex pHat)
    (hbud : SatisfiesLogBudget pHat ε) :
    logSupportThreshold pHat ε ≤ activeThreshold pHat ε :=
  (lt_weights_iff_le_activeThreshold hOrd ((satisfiesLogBudget_iff pHat ε).mp hbud).2 _).mp
    (logSupportThreshold_spec hOrd hbud).2

/-- **Theorem 3.4 (`theory.tex:39-43`)** — Under `IsSortedPosSimplex`
and `SatisfiesLogBudget`, the Strategist distribution proportional to `logRegWeight pHat ε` on
`{i | i ≤ logSupportThreshold pHat ε}` is minimax optimal for the one-step log-likelihood
Decoding Game `(ODG)`. -/
theorem thm_opt_q_log {d : ℕ} [NeZero d] {pHat : StdSimplex ℝ (Fin d)} {ε : ℝ}
    (hOrd : IsSortedPosSimplex pHat) (hbud : SatisfiesLogBudget pHat ε) :
    ∃ hPos : ∀ i ≤ logSupportThreshold pHat ε, 0 < logRegWeight pHat ε i,
      IsOptOneStepLogQ pHat ε
        (prefixNormalizedSimplex (logRegWeight pHat ε) (logSupportThreshold pHat ε) hPos) ∧
      ∀ qTilde : StdSimplex ℝ (Fin d),
        IsPrefixProportional qTilde (logRegWeight pHat ε) (logSupportThreshold pHat ε) →
        IsOptOneStepLogQ pHat ε qTilde := by
  have hAss := satisfiesGenObjectiveAss_log hbud
  obtain ⟨hGenPos, hGenOpt, hGenProp⟩ :=
    thm_general_form_of_strictMonoOn hOrd hAss Real.strictMonoOn_log
  have hCut : logSupportThreshold pHat ε = genSupportThreshold Real.log pHat ε :=
    logSupportThreshold_eq_genSupportThreshold hOrd hbud
  have hLogLe := logSupportThreshold_le_activeThreshold hOrd hbud
  have hPos : ∀ i ≤ logSupportThreshold pHat ε, 0 < logRegWeight pHat ε i := fun i hi ↦
    (logRegWeight_pos_le_activeThreshold hOrd hbud i (hi.trans hLogLe)).1
  have hW_eq : ∀ i : Fin d, i ≤ logSupportThreshold pHat ε →
      logRegWeight pHat ε i = genRegWeight Real.log pHat ε i := fun i hi ↦
    (logRegWeight_pos_le_activeThreshold hOrd hbud i (hi.trans hLogLe)).2
  have hSimp_eq :
      prefixNormalizedSimplex (logRegWeight pHat ε) (logSupportThreshold pHat ε) hPos =
        prefixNormalizedSimplex (genRegWeight Real.log pHat ε)
          (genSupportThreshold Real.log pHat ε) hGenPos := by
    apply stdSimplex_ext
    intro i
    rw [prefixNormalizedSimplex_def, prefixNormalizedSimplex_def, ← hCut]
    by_cases hi : i ≤ logSupportThreshold pHat ε
    · simp only [hi, ↓reduceIte, hW_eq i hi]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      exact hW_eq j (Finset.mem_filter.mp hj).2
    · simp [hi]
  refine ⟨hPos, ?_, ?_⟩
  · rw [hSimp_eq, ← isOptOneStepObjQ_log_iff]
    exact hGenOpt
  · intro qTilde hProp
    rw [eq_prefixNormalizedSimplex_of_isPrefixProportional hPos hProp, hSimp_eq,
      ← isOptOneStepObjQ_log_iff]
    exact hGenOpt

end OneStepQOptimality

section FirstOrderLogApproximation

/-- First-order logarithmic threshold sum
$S_{\mathrm{FO}}(I) = \sum_{i < I} \hat p_i \log(\hat p_i / \hat p_I)$ (`theory.tex:47`). -/
noncomputable def logFirstOrderThresholdSum {d : ℕ} (pHat : StdSimplex ℝ (Fin d))
    (I : Fin d) : ℝ :=
  ∑ i ∈ Finset.univ.filter (· < I),
    pHat.weights i * Real.log (pHat.weights i / pHat.weights I)

lemma logFirstOrderThresholdSum_def {d : ℕ} (pHat : StdSimplex ℝ (Fin d)) (I : Fin d) :
    logFirstOrderThresholdSum pHat I =
      ∑ i ∈ Finset.univ.filter (· < I),
        pHat.weights i * Real.log (pHat.weights i / pHat.weights I) := by
  rfl

@[simp]
lemma logFirstOrderThresholdSum_zero {d : ℕ} [NeZero d] (pHat : StdSimplex ℝ (Fin d)) :
    logFirstOrderThresholdSum pHat 0 = 0 := by
  rw [logFirstOrderThresholdSum_def]
  convert Finset.sum_empty
  ext i
  simp

/-- First-order support cutoff
$\hat I = \max\{I : \sum_{i < I} \hat p_i \log(\hat p_i / \hat p_I) \le \epsilon,\;
\hat p_I > \epsilon\}$ (`theory.tex:47`). -/
noncomputable def logFirstOrderSupportThreshold {d : ℕ} [NeZero d] (pHat : StdSimplex ℝ (Fin d))
    (ε : ℝ) : Fin d :=
  if h : (Finset.univ.filter fun I : Fin d ↦
      logFirstOrderThresholdSum pHat I ≤ ε ∧ ε < pHat.weights I).Nonempty then
    (Finset.univ.filter fun I : Fin d ↦
      logFirstOrderThresholdSum pHat I ≤ ε ∧ ε < pHat.weights I).max' h
  else 0

lemma logFirstOrderSupportThreshold_def {d : ℕ} [NeZero d] (pHat : StdSimplex ℝ (Fin d))
    (ε : ℝ) :
    logFirstOrderSupportThreshold pHat ε =
      if h : (Finset.univ.filter fun I : Fin d ↦
          logFirstOrderThresholdSum pHat I ≤ ε ∧ ε < pHat.weights I).Nonempty then
        (Finset.univ.filter fun I : Fin d ↦
          logFirstOrderThresholdSum pHat I ≤ ε ∧ ε < pHat.weights I).max' h
      else 0 := by
  rfl

/-- On any strictly positive probability vector, `logFirstOrderThresholdSum pHat I` equals
`genFirstOrderThresholdSum Real.log pHat I`. -/
theorem logFirstOrderThresholdSum_eq_genFirstOrderThresholdSum {d : ℕ}
    {pHat : StdSimplex ℝ (Fin d)} (hp : ∀ i : Fin d, 0 < pHat.weights i) (I : Fin d) :
    logFirstOrderThresholdSum pHat I = genFirstOrderThresholdSum Real.log pHat I := by
  rw [logFirstOrderThresholdSum_def, genFirstOrderThresholdSum_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.deriv_log, div_inv_eq_mul, mul_comm, Real.log_div (hp i).ne' (hp I).ne']

/-- On any strictly positive probability vector, `logFirstOrderSupportThreshold pHat ε` equals
`genFirstOrderSupportThreshold Real.log pHat ε`. -/
theorem logFirstOrderSupportThreshold_eq_genFirstOrderSupportThreshold {d : ℕ} [NeZero d]
    {pHat : StdSimplex ℝ (Fin d)} (hp : ∀ i : Fin d, 0 < pHat.weights i) (ε : ℝ) :
    logFirstOrderSupportThreshold pHat ε = genFirstOrderSupportThreshold Real.log pHat ε := by
  have hfilt :
      (Finset.univ.filter fun I : Fin d ↦
        logFirstOrderThresholdSum pHat I ≤ ε ∧ ε < pHat.weights I) =
      (Finset.univ.filter fun I : Fin d ↦
        genFirstOrderThresholdSum Real.log pHat I ≤ ε ∧ ε < pHat.weights I) := by
    ext I
    simp [logFirstOrderThresholdSum_eq_genFirstOrderThresholdSum hp I]
  simp only [logFirstOrderSupportThreshold_def, genFirstOrderSupportThreshold_def, hfilt]

/-- When `0 ≤ ε` and `ε < pHat.weights 0`, `logFirstOrderSupportThreshold pHat ε` satisfies both
the threshold bound and `ε < pHat.weights hatI`, and is the largest such index. -/
theorem logFirstOrderSupportThreshold_spec {d : ℕ} [NeZero d] {pHat : StdSimplex ℝ (Fin d)}
    {ε : ℝ} (hε : 0 ≤ ε) (hε0 : ε < pHat.weights 0) :
    logFirstOrderThresholdSum pHat (logFirstOrderSupportThreshold pHat ε) ≤ ε ∧
      ε < pHat.weights (logFirstOrderSupportThreshold pHat ε) ∧
      ∀ I : Fin d, logFirstOrderThresholdSum pHat I ≤ ε → ε < pHat.weights I →
        I ≤ logFirstOrderSupportThreshold pHat ε := by
  let S := Finset.univ.filter fun I : Fin d ↦
    logFirstOrderThresholdSum pHat I ≤ ε ∧ ε < pHat.weights I
  have hne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by simp [hε, hε0]⟩⟩
  have heq : logFirstOrderSupportThreshold pHat ε = S.max' hne := by
    simp [logFirstOrderSupportThreshold_def, S, hne]
  rw [heq]
  exact ⟨(Finset.mem_filter.mp (Finset.max'_mem S hne)).2.1,
    (Finset.mem_filter.mp (Finset.max'_mem S hne)).2.2,
    fun I hS hI ↦ Finset.le_max' S I (Finset.mem_filter.mpr ⟨Finset.mem_univ I, hS, hI⟩)⟩

/-- Every index `I ≤ logFirstOrderSupportThreshold pHat ε` satisfies the first-order threshold
bound and `ε < pHat.weights I`. -/
theorem mem_logFirstOrderSupport_le {d : ℕ} [NeZero d] {pHat : StdSimplex ℝ (Fin d)}
    {ε : ℝ} (hOrd : IsSortedPosSimplex pHat) (hε : 0 ≤ ε) (hε0 : ε < pHat.weights 0)
    {I : Fin d} (hI : I ≤ logFirstOrderSupportThreshold pHat ε) :
    logFirstOrderThresholdSum pHat I ≤ ε ∧ ε < pHat.weights I := by
  have hOrd' := (isSortedPosSimplex_iff pHat).mp hOrd
  obtain ⟨hS_hatI, hε_hatI, _⟩ := logFirstOrderSupportThreshold_spec hε hε0
  have hMono : logFirstOrderThresholdSum pHat I ≤
      logFirstOrderThresholdSum pHat (logFirstOrderSupportThreshold pHat ε) := by
    rw [logFirstOrderThresholdSum_eq_genFirstOrderThresholdSum hOrd'.1,
      logFirstOrderThresholdSum_eq_genFirstOrderThresholdSum hOrd'.1,
      genFirstOrderThresholdSum_def, genFirstOrderThresholdSum_def]
    refine thresholdSum_mono_general hOrd Real.strictMonoOn_log.monotoneOn hI fun k _ ↦ ?_
    rw [Real.deriv_log]
    exact inv_nonneg.mpr (hOrd'.1 k).le
  exact ⟨hMono.trans hS_hatI, lt_of_lt_of_le hε_hatI (hOrd'.2 hI)⟩

/-- `logFirstOrderSupportThreshold pHat ε ≤ activeThreshold pHat ε`. -/
theorem logFirstOrderSupportThreshold_le_activeThreshold {d : ℕ} [NeZero d]
    {pHat : StdSimplex ℝ (Fin d)} {ε : ℝ} (hOrd : IsSortedPosSimplex pHat)
    (hε : 0 ≤ ε) (hε0 : ε < pHat.weights 0) :
    logFirstOrderSupportThreshold pHat ε ≤ activeThreshold pHat ε :=
  (lt_weights_iff_le_activeThreshold hOrd hε0 _).mp
    (logFirstOrderSupportThreshold_spec hε hε0).2.1

/-- First-order weight limit (`theory.tex:35, 45`): as `ε ↓ 0`, `logRegWeight pHat ε i`
converges to `pHat.weights i` whenever `0 < pHat.weights i`. -/
theorem tendsto_logRegWeight_nhdsGT_zero {d : ℕ} {pHat : StdSimplex ℝ (Fin d)} {i : Fin d}
    (hp : 0 < pHat.weights i) :
    Tendsto (fun ε ↦ logRegWeight pHat ε i) (𝓝[>] 0) (𝓝 (pHat.weights i)) := by
  have hd : HasDerivAt Real.log (deriv Real.log (pHat.weights i)) (pHat.weights i) := by
    rw [Real.deriv_log]
    exact Real.hasDerivAt_log hp.ne'
  have hne : deriv Real.log (pHat.weights i) ≠ 0 := by
    rw [Real.deriv_log]
    exact inv_ne_zero hp.ne'
  have hlim := tendsto_genRegWeight_nhdsGT_zero hd hne
  rw [Real.deriv_log, inv_inv] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hp] with ε hε
  exact (logRegWeight_eq_genRegWeight_log hp hε.2).symm

/-- As `ε ↓ 0`, the exact logarithmic threshold sum converges to `logFirstOrderThresholdSum`. -/
theorem tendsto_logThresholdSum_nhdsGT_zero {d : ℕ} {pHat : StdSimplex ℝ (Fin d)}
    (hp : ∀ i : Fin d, 0 < pHat.weights i) (I : Fin d) :
    Tendsto (fun ε ↦ ∑ i ∈ Finset.univ.filter (· < I),
        logRegWeight pHat ε i * Real.log (pHat.weights i / pHat.weights I))
      (𝓝[>] 0) (𝓝 (logFirstOrderThresholdSum pHat I)) := by
  rw [logFirstOrderThresholdSum_eq_genFirstOrderThresholdSum hp I]
  have hd : ∀ i < I, HasDerivAt Real.log (deriv Real.log (pHat.weights i)) (pHat.weights i) :=
    fun i _ ↦ by
      rw [Real.deriv_log]
      exact Real.hasDerivAt_log (hp i).ne'
  have hne : ∀ i < I, deriv Real.log (pHat.weights i) ≠ 0 := fun i _ ↦ by
    rw [Real.deriv_log]
    exact inv_ne_zero (hp i).ne'
  have hlim := tendsto_mul_genThresholdSum_nhdsGT_zero hd hne
  rcases (Finset.univ.filter (· < I)).eq_empty_or_nonempty with hemp | hneI
  · simp [hemp, genFirstOrderThresholdSum_def]
  · let δ : ℝ := (Finset.univ.filter (· < I)).inf' hneI fun i ↦ pHat.weights i
    have hδ : 0 < δ := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hp i
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    rw [genThresholdSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_gt : ε < pHat.weights i := lt_of_lt_of_le hε.2 (Finset.inf'_le _ hi)
    rw [logRegWeight_eq_genRegWeight_log (hp i) hi_gt, genRegWeight_def,
      Real.log_div (hp i).ne' (hp I).ne']
    ring

/-- **Corollary 3.5 (`theory.tex:44-50`)** — Under first-order
approximation, any distribution `qTilde` proportional to `pHat.weights` on
`{i | i ≤ logFirstOrderSupportThreshold pHat ε}` maximizes the first-order $\ell_\infty$-regularized
log-likelihood objective
`∑ q_i log(pHat_i) - ε max_{i : pHat_i > ε} (q_i / pHat_i)` over all distributions supported on
`{i | ε < pHat.weights i}`. -/
theorem coro_opt_q_log {d : ℕ} [NeZero d] {pHat : StdSimplex ℝ (Fin d)} {ε : ℝ}
    (hOrd : IsSortedPosSimplex pHat) (hε0_pos : 0 < ε) (hε0 : ε < pHat.weights 0) :
    let hatI := logFirstOrderSupportThreshold pHat ε
    let A := Finset.univ.filter fun i : Fin d ↦ ε < pHat.weights i
    have hAne : A.Nonempty := activeSet_nonempty_of_lt_zero hε0
    ∃ hPos : ∀ i ≤ hatI, 0 < pHat.weights i,
      (∀ j : Fin d, pHat.weights j ≤ ε →
        (prefixNormalizedSimplex pHat.weights hatI hPos).weights j = 0) ∧
      ∀ qTilde : StdSimplex ℝ (Fin d),
        IsPrefixProportional qTilde pHat.weights hatI →
        ∀ q : StdSimplex ℝ (Fin d),
          (∀ j : Fin d, pHat.weights j ≤ ε → q.weights j = 0) →
          (∑ i : Fin d, q.weights i * Real.log (pHat.weights i)) -
              ε * A.sup' hAne (fun i ↦ q.weights i / pHat.weights i) ≤
            (∑ i : Fin d, qTilde.weights i * Real.log (pHat.weights i)) -
              ε * A.sup' hAne (fun i ↦ qTilde.weights i / pHat.weights i) := by
  have hOrd' := (isSortedPosSimplex_iff pHat).mp hOrd
  have hCut : logFirstOrderSupportThreshold pHat ε =
      genFirstOrderSupportThreshold Real.log pHat ε :=
    logFirstOrderSupportThreshold_eq_genFirstOrderSupportThreshold hOrd'.1 ε
  obtain ⟨_, _, hGenOpt⟩ := coro_opt_q_gen_of_strictMonoOn hOrd Real.strictMonoOn_log
    strictConcaveOn_log_Ioi.concaveOn (Real.differentiableOn_log.mono fun x hx ↦ hx.ne')
    hε0_pos hε0
  have hPos : ∀ i ≤ logFirstOrderSupportThreshold pHat ε, 0 < pHat.weights i := fun i _ ↦
    hOrd'.1 i
  have hInv : (fun i : Fin d ↦ (deriv Real.log (pHat.weights i))⁻¹) = pHat.weights := by
    ext i
    rw [Real.deriv_log, inv_inv]
  refine ⟨hPos, fun j hj ↦ ?_, fun qTilde hProp q hqTail ↦ ?_⟩
  · refine prefixNormalizedSimplex_weights_of_gt pHat.weights _ hPos ?_
    by_contra hle
    exact not_lt_of_ge hj (lt_of_lt_of_le (logFirstOrderSupportThreshold_spec hε0_pos.le hε0).2.1
      (hOrd'.2 (not_lt.mp hle)))
  · have hProp' : IsPrefixProportional qTilde
        (fun i ↦ (deriv Real.log (pHat.weights i))⁻¹)
        (genFirstOrderSupportThreshold Real.log pHat ε) := by
      rwa [hInv, ← hCut]
    have hmain := hGenOpt qTilde hProp' q hqTail
    simpa only [Real.deriv_log, div_eq_mul_inv] using hmain

end FirstOrderLogApproximation

section SurprisalEntropyEquivalence

private lemma sum_subtype_lt_eq {d : ℕ} (I : Fin d) (g : Fin d → ℝ) :
    (∑ i : {i : Fin d // i < I}, g i.1) = ∑ i ∈ Finset.univ.filter (· < I), g i :=
  Finset.sum_bij (fun (i : {i : Fin d // i < I}) _ ↦ i.1)
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i.1, i.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Prefix probability mass $Z_I = \sum_{i < I} \hat p_i$ (`theory.tex:54`). -/
noncomputable def prefixMass {d : ℕ} (pHat : StdSimplex ℝ (Fin d)) (I : Fin d) : ℝ :=
  ∑ i ∈ Finset.univ.filter (· < I), pHat.weights i

lemma prefixMass_def {d : ℕ} (pHat : StdSimplex ℝ (Fin d)) (I : Fin d) :
    prefixMass pHat I = ∑ i ∈ Finset.univ.filter (· < I), pHat.weights i := by
  rfl

@[simp]
lemma prefixMass_zero {d : ℕ} [NeZero d] (pHat : StdSimplex ℝ (Fin d)) :
    prefixMass pHat 0 = 0 := by
  simp [prefixMass]

theorem prefixMass_pos {d : ℕ} [NeZero d] {pHat : StdSimplex ℝ (Fin d)}
    (hp : ∀ i : Fin d, 0 < pHat.weights i) {I : Fin d} (hI : 0 < I) :
    0 < prefixMass pHat I := by
  rw [prefixMass_def]
  exact Finset.sum_pos (fun i _ ↦ hp i)
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hI⟩⟩

theorem prefixMass_le_one {d : ℕ} (pHat : StdSimplex ℝ (Fin d)) (I : Fin d) :
    prefixMass pHat I ≤ 1 := by
  rw [prefixMass_def]
  calc
    ∑ i ∈ Finset.univ.filter (· < I), pHat.weights i ≤ ∑ i : Fin d, pHat.weights i :=
      Finset.sum_le_univ_sum_of_nonneg fun i ↦ pHat.weights_nonneg i
    _ = 1 := pHat.total_of_fintype

/-- Normalized prefix distribution $\hat{\bm p}_{1:I-1} / Z_I$ on `{i : Fin d // i < I}` in
`StdSimplex ℝ {i : Fin d // i < I}` (`theory.tex:54`). -/
noncomputable def prefixTruncatedSimplex {d : ℕ} (pHat : StdSimplex ℝ (Fin d)) {I : Fin d}
    (hZ : 0 < prefixMass pHat I) : StdSimplex ℝ {i : Fin d // i < I} :=
  mkStdSimplex
    (fun i ↦ pHat.weights i.1 / prefixMass pHat I)
    (fun i ↦ div_nonneg (pHat.weights_nonneg i.1) hZ.le)
    (by
      rw [← Finset.sum_div, sum_subtype_lt_eq, ← prefixMass_def, div_self hZ.ne'])

lemma prefixTruncatedSimplex_def {d : ℕ} (pHat : StdSimplex ℝ (Fin d)) {I : Fin d}
    (hZ : 0 < prefixMass pHat I) (i : {i : Fin d // i < I}) :
    (prefixTruncatedSimplex pHat hZ).weights i = pHat.weights i.1 / prefixMass pHat I := by
  simp [prefixTruncatedSimplex]

@[simp]
lemma prefixTruncatedSimplex_weights_apply {d : ℕ} (pHat : StdSimplex ℝ (Fin d)) {I : Fin d}
    (hZ : 0 < prefixMass pHat I) (i : {i : Fin d // i < I}) :
    (prefixTruncatedSimplex pHat hZ).weights i = pHat.weights i.1 / prefixMass pHat I := by
  simp [prefixTruncatedSimplex]

/-- Normalized prefix distribution $\hat{\bm p}_{1:I-1} / Z_I$ as a `PMF {i : Fin d // i < I}`. -/
noncomputable def prefixNormalizedPMF {d : ℕ} (pHat : StdSimplex ℝ (Fin d)) {I : Fin d}
    (hZ : 0 < prefixMass pHat I) : PMF {i : Fin d // i < I} :=
  simplexToPMF (prefixTruncatedSimplex pHat hZ)

lemma prefixNormalizedPMF_def {d : ℕ} (pHat : StdSimplex ℝ (Fin d)) {I : Fin d}
    (hZ : 0 < prefixMass pHat I) :
    prefixNormalizedPMF pHat hZ = simplexToPMF (prefixTruncatedSimplex pHat hZ) := by
  rfl

@[simp]
lemma prefixNormalizedPMF_apply {d : ℕ} (pHat : StdSimplex ℝ (Fin d)) {I : Fin d}
    (hZ : 0 < prefixMass pHat I) (i : {i : Fin d // i < I}) :
    prefixNormalizedPMF pHat hZ i = ENNReal.ofReal (pHat.weights i.1 / prefixMass pHat I) := by
  simp [prefixNormalizedPMF]

/-- Surprisal-entropy algebraic identity (`theory.tex:54`):
$\sum_{i < I} \hat p_i \log(\hat p_i / \hat p_I) =
  Z_I \bigl(\log(1 / \hat p_I) - H(\hat{\bm p}_{1:I-1}) - \log(1 / Z_I)\bigr)$. -/
theorem logFirstOrderThresholdSum_eq_prefixMass_mul {d : ℕ} [NeZero d]
    {pHat : StdSimplex ℝ (Fin d)} (hp : ∀ i : Fin d, 0 < pHat.weights i) {I : Fin d}
    (hI : 0 < I) :
    let hZ : 0 < prefixMass pHat I := prefixMass_pos hp hI
    logFirstOrderThresholdSum pHat I =
      prefixMass pHat I *
        (Real.log (1 / pHat.weights I) -
          InformationTheory.pmfShannonEntropyReal (prefixNormalizedPMF pHat hZ) -
          Real.log (1 / prefixMass pHat I)) := by
  intro hZ
  have hEnt :
      InformationTheory.pmfShannonEntropyReal (prefixNormalizedPMF pHat hZ) =
        ∑ i ∈ Finset.univ.filter (· < I),
          -(pHat.weights i / prefixMass pHat I) *
            Real.log (pHat.weights i / prefixMass pHat I) := by
    rw [InformationTheory.pmfShannonEntropyReal_def]
    trans ∑ i : {i : Fin d // i < I},
        -(pHat.weights i.1 / prefixMass pHat I) *
          Real.log (pHat.weights i.1 / prefixMass pHat I)
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [prefixNormalizedPMF_apply, ENNReal.toReal_ofReal (div_nonneg (hp i.1).le hZ.le),
        Real.negMulLog]
    · exact sum_subtype_lt_eq I fun i ↦
        -(pHat.weights i / prefixMass pHat I) * Real.log (pHat.weights i / prefixMass pHat I)
  have hDiv_sum :
      prefixMass pHat I * InformationTheory.pmfShannonEntropyReal (prefixNormalizedPMF pHat hZ) =
        ∑ i ∈ Finset.univ.filter (· < I),
          -pHat.weights i * Real.log (pHat.weights i / prefixMass pHat I) := by
    rw [hEnt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [hZ.ne']
  have hMain :
      ∑ i ∈ Finset.univ.filter (· < I),
          pHat.weights i * Real.log (pHat.weights i / pHat.weights I) =
        ∑ i ∈ Finset.univ.filter (· < I),
          (pHat.weights i * Real.log (1 / pHat.weights I) -
            (-pHat.weights i * Real.log (pHat.weights i / prefixMass pHat I)) -
            pHat.weights i * Real.log (1 / prefixMass pHat I)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.log_div (hp i).ne' (hp I).ne', one_div, Real.log_inv,
      Real.log_div (hp i).ne' hZ.ne', one_div, Real.log_inv]
    ring
  rw [logFirstOrderThresholdSum_def, hMain, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.sum_mul, ← prefixMass_def, ← hDiv_sum]
  ring

/-- Surprisal-entropy equivalence (`theory.tex:54`): for `0 < I`,
$\sum_{i < I} \hat p_i \log(\hat p_i / \hat p_I) \le \epsilon$ if and only if
$\log(1 / \hat p_I) \le H(\hat{\bm p}_{1:I-1}) + \log(1 / Z_I) + \epsilon / Z_I$. -/
theorem logFirstOrderThresholdSum_le_iff_surprisal_le_entropy {d : ℕ} [NeZero d]
    {pHat : StdSimplex ℝ (Fin d)} (hp : ∀ i : Fin d, 0 < pHat.weights i) {I : Fin d}
    (hI : 0 < I) (ε : ℝ) :
    let hZ : 0 < prefixMass pHat I := prefixMass_pos hp hI
    logFirstOrderThresholdSum pHat I ≤ ε ↔
      Real.log (1 / pHat.weights I) ≤
        InformationTheory.pmfShannonEntropyReal (prefixNormalizedPMF pHat hZ) +
          (Real.log (1 / prefixMass pHat I) + ε / prefixMass pHat I) := by
  intro hZ
  rw [logFirstOrderThresholdSum_eq_prefixMass_mul hp hI, ← le_div_iff₀' hZ]
  constructor <;> intro h <;> linarith

/-- Uniform-average prefix lower bound for antitone probability vectors on `Fin d`:
`(I.val : ℝ) / (d : ℝ) ≤ ∑ i < I, pHat.weights i`. -/
theorem prefixMass_ge_div_dim {d : ℕ} [NeZero d] {pHat : StdSimplex ℝ (Fin d)}
    (hAnti : Antitone pHat.weights) (I : Fin d) :
    (I.val : ℝ) / (d : ℝ) ≤ prefixMass pHat I := by
  let P := Finset.univ.filter (· < I)
  let Q := Finset.univ.filter (fun j : Fin d ↦ I ≤ j)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hP_card : P.card = I.val := by
    have heq : P = Finset.Iio I := by
      ext i
      simp [P]
    rw [heq, Fin.card_Iio]
  have hQ_card : Q.card = d - I.val := by
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
      (· < I)
    have hQeq : Q = Finset.univ.filter (fun j : Fin d ↦ ¬ j < I) := by
      ext j
      simp [Q, not_lt]
    rw [← hQeq, Finset.card_univ, Fintype.card_fin] at hadd
    change P.card + Q.card = d at hadd
    omega
  have hsplit : prefixMass pHat I + ∑ j ∈ Q, pHat.weights j = 1 := by
    rw [prefixMass_def]
    have hsp := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin d)))
      (· < I) pHat.weights
    have hQeq : Q = Finset.univ.filter (fun j : Fin d ↦ ¬ j < I) := by
      ext j
      simp [Q, not_lt]
    rw [← hQeq, pHat.total_of_fintype] at hsp
    exact hsp
  have hP_ge : (P.card : ℝ) * pHat.weights I ≤ prefixMass pHat I := by
    rw [prefixMass_def, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun i hi ↦ hAnti (Finset.mem_filter.mp hi).2.le
  have hQ_le : ∑ j ∈ Q, pHat.weights j ≤ (Q.card : ℝ) * pHat.weights I := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun j hj ↦ hAnti (Finset.mem_filter.mp hj).2
  have hPQ : (Q.card : ℝ) * prefixMass pHat I ≥ (P.card : ℝ) * ∑ j ∈ Q, pHat.weights j := by
    calc
      (Q.card : ℝ) * prefixMass pHat I
        ≥ (Q.card : ℝ) * ((P.card : ℝ) * pHat.weights I) :=
          mul_le_mul_of_nonneg_left hP_ge (Nat.cast_nonneg _)
      _ = (P.card : ℝ) * ((Q.card : ℝ) * pHat.weights I) := by ring
      _ ≥ (P.card : ℝ) * ∑ j ∈ Q, pHat.weights j :=
          mul_le_mul_of_nonneg_left hQ_le (Nat.cast_nonneg _)
  have hcard_sum : (P.card : ℝ) + (Q.card : ℝ) = (d : ℝ) := by
    rw [hP_card, hQ_card]
    have hle : I.val ≤ d := I.isLt.le
    exact_mod_cast Nat.add_sub_cancel' hle
  have hmul : (I.val : ℝ) ≤ (d : ℝ) * prefixMass pHat I := by
    have hQ_sum : ∑ j ∈ Q, pHat.weights j = 1 - prefixMass pHat I := by linarith [hsplit]
    have hmul_sum : (P.card : ℝ) ≤ ((P.card : ℝ) + (Q.card : ℝ)) * prefixMass pHat I := by
      nlinarith [hPQ, hQ_sum]
    rw [hcard_sum, hP_card] at hmul_sum
    exact hmul_sum
  exact (div_le_iff₀' hd_pos).mpr hmul

/-- Active-weight prefix lower bound: under `IsSortedPosSimplex pHat` and `ε < pHat.weights I`,
`(I.val : ℝ) * ε ≤ prefixMass pHat I`. -/
theorem prefixMass_ge_mul_eps {d : ℕ} {pHat : StdSimplex ℝ (Fin d)}
    (hOrd : IsSortedPosSimplex pHat) {ε : ℝ} {I : Fin d} (hI : ε < pHat.weights I) :
    (I.val : ℝ) * ε ≤ prefixMass pHat I := by
  have hOrd' := (isSortedPosSimplex_iff pHat).mp hOrd
  let P := Finset.univ.filter (· < I)
  have hP_card : P.card = I.val := by
    have heq : P = Finset.Iio I := by
      ext i
      simp [P]
    rw [heq, Fin.card_Iio]
  calc
    (I.val : ℝ) * ε = ∑ _i ∈ P, ε := by rw [Finset.sum_const, hP_card, nsmul_eq_mul]
    _ ≤ ∑ i ∈ P, pHat.weights i := Finset.sum_le_sum fun i hi ↦
        (lt_of_lt_of_le hI (hOrd'.2 (Finset.mem_filter.mp hi).2.le)).le
    _ = prefixMass pHat I := rfl

/-- Footnote 2 bounds (`theory.tex:54`): under `IsSortedPosSimplex pHat`, `0 < ε`, and
`ε < pHat.weights I`, the prefix mass $Z_I = \sum_{i < I} \hat p_i$ satisfies
$(I - 1) / \min(d, \epsilon^{-1}) \le Z_I \le 1$ (where `I.val` is $I - 1$ in `0`-indexed
`Fin d`). -/
theorem prefixMass_bounds_of_lt {d : ℕ} [NeZero d] {pHat : StdSimplex ℝ (Fin d)}
    (hOrd : IsSortedPosSimplex pHat) {ε : ℝ} (hε : 0 < ε) {I : Fin d}
    (hI : ε < pHat.weights I) :
    (I.val : ℝ) / min (d : ℝ) ε⁻¹ ≤ prefixMass pHat I ∧ prefixMass pHat I ≤ 1 := by
  have hOrd' := (isSortedPosSimplex_iff pHat).mp hOrd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hm_pos : 0 < min (d : ℝ) ε⁻¹ := lt_min hd_pos (inv_pos.mpr hε)
  refine ⟨?_, prefixMass_le_one pHat I⟩
  rcases le_total (d : ℝ) ε⁻¹ with hle | hge
  · rw [min_eq_left hle]
    exact prefixMass_ge_div_dim hOrd'.2 I
  · rw [min_eq_right hge, div_inv_eq_mul]
    exact prefixMass_ge_mul_eps hOrd hI

end SurprisalEntropyEquivalence

end Papers.arxiv_2410_03968

