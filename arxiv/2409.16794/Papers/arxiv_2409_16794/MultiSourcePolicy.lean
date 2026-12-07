module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saad Kriouile, Mohamad Assaad, Amira
   Alloum, Touraj Soleymani, "Optimal Denial-of-Service Attacks Against Partially-Observable
   Real-Time Monitoring Systems", arXiv:2409.16794 (v2), https://arxiv.org/abs/2409.16794.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16794.WhittleAlgorithm
public import Papers.arxiv_2409_16794.LagrangianRelaxation

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Multi-Source Whittle Index Jamming Policy, Intended-Domain Witnesses, and Source Discrepancies

This module formalizes Algorithm 2 (`Whittle's Index Jamming Policy`), intended-domain joint
non-vacuity witnesses for Sections 4.1 and 4.2, and genuine-carrier counterexamples for all
compiled source discrepancies in `main.tex` (`arXiv:2409.16794v2`) under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_16794.whittleScore`, `Papers.arxiv_2409_16794.whittleHigher`,
  `Papers.arxiv_2409_16794.whittleRank`, `Papers.arxiv_2409_16794.whittleIndexAction`,
  `Papers.arxiv_2409_16794.whittleIndexCausalPolicy`: deterministic Whittle-score ranking on
  `Fin N`, top-`M` jamming action selector, budget feasibility, score-sum optimality, and the
  Lagrangian dual upper bound (`multiAvgEAoII_whittleIndexCausalPolicy_le_dual_bound`).
* `Papers.arxiv_2409_16794.singleSourceSection41_witness`,
  `Papers.arxiv_2409_16794.multiSourceSection42_witness`: intended-domain joint non-vacuity
  witnesses for the single-source (`p = q = 9/10, r = 1/10`) and two-class multi-source
  (`N = 2, M = 1`) numerical scenarios.
* `Papers.arxiv_2409_16794.erratum_theorem1_ge_top`,
  `Papers.arxiv_2409_16794.erratum_theorem1_counterexample`,
  `Papers.arxiv_2409_16794.printedAvgEAoII`,
  `Papers.arxiv_2409_16794.erratum_prop2_counterexample`,
  `Papers.arxiv_2409_16794.erratum_prop2_proof_sum_counterexample`,
  `Papers.arxiv_2409_16794.erratum_prop1_proof_recurrence_counterexample`,
  `Papers.arxiv_2409_16794.erratum_alg1_step2_denom_zero`,
  `Papers.arxiv_2409_16794.erratum_alg1_closed_interval_counterexample`: genuine-carrier
  errata counterexamples and exact sharp repairs.

## Source correspondence

* `main.tex` (`arXiv:2409.16794v2`):
  * Section 3.3 (Algorithm 2, `main.tex:747-754`): `whittleScore`, `whittleHigher`, `whittleRank`,
    `whittleIndexAction`, `sum_whittleScore_le_whittleIndexAction`, `whittleIndexCausalPolicy`,
    `isBudgetFeasiblePolicy_whittleIndexCausalPolicy`,
    `multiAvgEAoII_whittleIndexCausalPolicy_le_dual_bound`.
  * Section 4.1 (`main.tex:777-800`): `singleSourceSection41_witness`.
  * Section 4.2 (`main.tex:809-811`): `multiSourceSection42_witness`.

## Formalization Notes

* Theorem 1 (`\label{theo:threshold_policy}`, `main.tex:300-302`) asserts a finite optimal
  threshold `n ∈ ℕ` for every `λ`; whenever `intersectionLambdaTop p q r ≤ λ`, every finite
  `n : ℕ` fails `IsCanonicalPolicy` and strictly underperforms `thresholdPolicy ⊤`
  (`erratum_theorem1_ge_top`, `erratum_theorem1_counterexample`).
* Proposition 2 (`\label{prop:average_reward_expression}`, `\eqref{eq:ss-EAoII}`,
  `main.tex:388-395`) prints `(1 - x)` instead of `(1 - w)` in the third denominator
  (`printedAvgEAoII`, `erratum_prop2_counterexample`) and writes `∑ k * u_n(s_k)` instead of
  `∑ s_k * u_n(s_k)` in the proof (`erratum_prop2_proof_sum_counterexample`).
* Proposition 1 proof (`\label{prop:stationary_distribution}`, `main.tex:377`) writes
  `p(1 - q) u_n(s_{k-1})` instead of `(1 - p(1 - q)) u_n(s_{k-1})`
  (`erratum_prop1_proof_recurrence_counterexample`).
* Algorithm 1 (`\label{euclid}`, `main.tex:641-657`) and Lemma 5 (`\label{rem:WI_exp_alg}`,
  `main.tex:659-661`) include `n = 0` in Step 2 (zero denominator,
  `erratum_alg1_step2_denom_zero`) and assign closed intervals `n_j < k ≤ n_{j+1}` instead of
  `[n_j, n_{j+1})` (`erratum_alg1_closed_interval_counterexample`).
-/

public section

namespace Papers.arxiv_2409_16794

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

section Algorithm2MultiSourcePolicy

/-- Closed-form Whittle index score of subsystem `i : Fin N` at state vector `s : Fin N → ℕ`
used in Algorithm 2 (`main.tex:751`). -/
noncomputable def whittleScore {N : ℕ} (p q r : Fin N → ℝ) (s : Fin N → ℕ) (i : Fin N) : ℝ :=
  intersectionLambdaClosedForm (p i) (q i) (r i) (s i)

/-- Definitional formula for `whittleScore`. -/
lemma whittleScore_def {N : ℕ} (p q r : Fin N → ℝ) (s : Fin N → ℕ) :
    whittleScore p q r s = fun i ↦ intersectionLambdaClosedForm (p i) (q i) (r i) (s i) := by
  rfl

/-- Pointwise evaluation of `whittleScore`. -/
@[simp, grind =]
lemma whittleScore_apply {N : ℕ} (p q r : Fin N → ℝ) (s : Fin N → ℕ) (i : Fin N) :
    whittleScore p q r s i = intersectionLambdaClosedForm (p i) (q i) (r i) (s i) := by
  rfl

/-- `whittleScore` equals the adjacent-threshold intersection `intersectionLambda` on the
intended domain. -/
theorem whittleScore_eq_intersectionLambda {N : ℕ} {p q r : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (hr₀ : ∀ i, 0 < r i) (hr₁ : ∀ i, r i ≤ 1 / 2) (s : Fin N → ℕ) (i : Fin N) :
    whittleScore p q r s i = intersectionLambda (p i) (q i) (r i) (s i) := by
  rw [whittleScore_apply,
    ← intersectionLambda_eq_closedForm (hp₀ i) (hp₁ i) (hq₀ i) (hq₁ i) (hr₀ i) (hr₁ i) (s i)]

/-- `whittleScore` equals `whittleIndex (passiveStates ...)` on the intended domain. -/
theorem whittleScore_eq_whittleIndex {N : ℕ} {p q r : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (hr₀ : ∀ i, 0 < r i) (hr₁ : ∀ i, r i ≤ 1 / 2) (s : Fin N → ℕ) (i : Fin N) :
    whittleScore p q r s i = whittleIndex (passiveStates (p i) (q i) (r i)) (s i) := by
  rw [whittleScore_apply,
    ← whittleIndex_eq_closedForm (hp₀ i) (hp₁ i) (hq₀ i) (hq₁ i) (hr₀ i) (hr₁ i) (s i)]

/-- Strict positivity of `whittleScore` on the intended domain. -/
theorem whittleScore_pos {N : ℕ} {p q r : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (hr₀ : ∀ i, 0 < r i) (hr₁ : ∀ i, r i ≤ 1 / 2) (s : Fin N → ℕ) (i : Fin N) :
    0 < whittleScore p q r s i := by
  rw [whittleScore_eq_intersectionLambda hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ s i]
  exact intersectionLambda_pos (hp₀ i) (hp₁ i) (hq₀ i) (hq₁ i) (hr₀ i) (hr₁ i) (s i)

/-- Strict priority order on `Fin N`: `whittleHigher p q r s i j` holds when source `j` has
strictly higher Whittle score than `i`, or equal score with larger index `i < j`. -/
def whittleHigher {N : ℕ} (p q r : Fin N → ℝ) (s : Fin N → ℕ) (i j : Fin N) : Prop :=
  whittleScore p q r s i < whittleScore p q r s j ∨
    (whittleScore p q r s i = whittleScore p q r s j ∧ i < j)

/-- Definitional characterization of `whittleHigher`. -/
lemma whittleHigher_iff {N : ℕ} (p q r : Fin N → ℝ) (s : Fin N → ℕ) (i j : Fin N) :
    whittleHigher p q r s i j ↔
      whittleScore p q r s i < whittleScore p q r s j ∨
        (whittleScore p q r s i = whittleScore p q r s j ∧ i < j) :=
  Iff.rfl

private lemma whittleHigher_irrefl {N : ℕ} (p q r : Fin N → ℝ) (s : Fin N → ℕ) (i : Fin N) :
    ¬ whittleHigher p q r s i i := by
  rw [whittleHigher_iff]
  rintro (hlt | ⟨_, hlt⟩) <;> exact lt_irrefl _ hlt

private lemma whittleHigher_trans {N : ℕ} {p q r : Fin N → ℝ} {s : Fin N → ℕ} {i j k : Fin N}
    (hij : whittleHigher p q r s i j) (hjk : whittleHigher p q r s j k) :
    whittleHigher p q r s i k := by
  rw [whittleHigher_iff] at hij hjk ⊢
  rcases hij with h1 | ⟨e1, l1⟩ <;> rcases hjk with h2 | ⟨e2, l2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1 ▸ h2)
  · exact Or.inr ⟨e1.trans e2, lt_trans l1 l2⟩

private lemma whittleHigher_trichotomous {N : ℕ} (p q r : Fin N → ℝ) (s : Fin N → ℕ)
    (i j : Fin N) :
    whittleHigher p q r s i j ∨ i = j ∨ whittleHigher p q r s j i := by
  rcases lt_trichotomy (whittleScore p q r s i) (whittleScore p q r s j) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases lt_trichotomy i j with hij | rfl | hji
    · exact Or.inl (Or.inr ⟨heq, hij⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, hji⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

/-- Deterministic priority rank (`0`-indexed from highest priority) of source `i : Fin N`: the
number of sources `j` that strictly outrank `i` under `whittleHigher`. -/
noncomputable def whittleRank {N : ℕ} (p q r : Fin N → ℝ) (s : Fin N → ℕ) (i : Fin N) : ℕ := by
  classical
  exact (Finset.univ.filter fun j : Fin N ↦ whittleHigher p q r s i j).card

/-- Definitional formula for `whittleRank`. -/
lemma whittleRank_def {N : ℕ} (p q r : Fin N → ℝ) (s : Fin N → ℕ)
    [∀ i, DecidablePred (whittleHigher p q r s i)] :
    whittleRank p q r s =
      fun i ↦ (Finset.univ.filter fun j : Fin N ↦ whittleHigher p q r s i j).card := by
  ext i
  dsimp only [whittleRank]
  congr 1
  ext j
  simp

/-- Pointwise evaluation of `whittleRank`. -/
lemma whittleRank_apply {N : ℕ} (p q r : Fin N → ℝ) (s : Fin N → ℕ) (i : Fin N)
    [DecidablePred (whittleHigher p q r s i)] :
    whittleRank p q r s i =
      (Finset.univ.filter fun j : Fin N ↦ whittleHigher p q r s i j).card := by
  dsimp only [whittleRank]
  congr 1
  ext j
  simp

private lemma whittleRank_lt_of_whittleHigher {N : ℕ} {p q r : Fin N → ℝ} {s : Fin N → ℕ}
    {i j : Fin N} (hij : whittleHigher p q r s i j) :
    whittleRank p q r s j < whittleRank p q r s i := by
  classical
  rw [whittleRank_apply, whittleRank_apply]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro k hk
    rw [Finset.mem_filter] at hk ⊢
    exact ⟨Finset.mem_univ k, whittleHigher_trans hij hk.2⟩
  · intro heq
    have hj_in : j ∈ Finset.univ.filter fun k : Fin N ↦ whittleHigher p q r s i k :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩
    rw [← heq, Finset.mem_filter] at hj_in
    exact whittleHigher_irrefl p q r s j hj_in.2

/-- `whittleRank p q r s` is injective on `Fin N`. -/
theorem whittleRank_injective {N : ℕ} (p q r : Fin N → ℝ) (s : Fin N → ℕ) :
    Function.Injective (whittleRank p q r s) := by
  intro i j heq
  rcases whittleHigher_trichotomous p q r s i j with hij | rfl | hji
  · exact False.elim ((whittleRank_lt_of_whittleHigher hij).ne' heq)
  · rfl
  · exact False.elim ((whittleRank_lt_of_whittleHigher hji).ne heq)

/-- Every rank `whittleRank p q r s i` lies strictly below `N`. -/
theorem whittleRank_lt {N : ℕ} (p q r : Fin N → ℝ) (s : Fin N → ℕ) (i : Fin N) :
    whittleRank p q r s i < N := by
  classical
  rw [whittleRank_apply]
  have hss : (Finset.univ.filter fun j : Fin N ↦ whittleHigher p q r s i j) ⊂ Finset.univ := by
    rw [Finset.ssubset_univ_iff]
    intro huniv
    have hi : i ∈ Finset.univ.filter fun j : Fin N ↦ whittleHigher p q r s i j := by
      rw [huniv]; exact Finset.mem_univ i
    exact whittleHigher_irrefl p q r s i (Finset.mem_filter.mp hi).2
  exact (Finset.card_lt_card hss).trans_eq (Finset.card_fin N)

/-- `whittleRank p q r s` induces a bijection `Fin N → Fin N`. -/
theorem whittleRank_bijective {N : ℕ} (p q r : Fin N → ℝ) (s : Fin N → ℕ) :
    Function.Bijective
      (fun i : Fin N ↦ (⟨whittleRank p q r s i, whittleRank_lt p q r s i⟩ : Fin N)) :=
  Finite.injective_iff_bijective.mp fun _ _ h ↦
    whittleRank_injective p q r s (congrArg Fin.val h)

/-- Lower rank index implies higher priority: if `whittleRank ... j < whittleRank ... i`, then
`whittleHigher ... i j`. -/
theorem whittleHigher_of_whittleRank_lt {N : ℕ} {p q r : Fin N → ℝ} {s : Fin N → ℕ}
    {i j : Fin N} (h : whittleRank p q r s j < whittleRank p q r s i) :
    whittleHigher p q r s i j := by
  rcases whittleHigher_trichotomous p q r s i j with hij | rfl | hji
  · exact hij
  · exact False.elim (lt_irrefl _ h)
  · exact False.elim (lt_asymm h (whittleRank_lt_of_whittleHigher hji))

/-- Algorithm 2 (`main.tex:751-752`) action selector: jam the top `M` sources ranked by
`whittleRank`. -/
noncomputable def whittleIndexAction {N : ℕ} (p q r : Fin N → ℝ) (M : ℕ) (s : Fin N → ℕ)
    (i : Fin N) : Bool :=
  decide (whittleRank p q r s i < M)

/-- Definitional formula for `whittleIndexAction`. -/
lemma whittleIndexAction_def {N : ℕ} (p q r : Fin N → ℝ) (M : ℕ) (s : Fin N → ℕ) :
    whittleIndexAction p q r M s = fun i ↦ decide (whittleRank p q r s i < M) := by
  rfl

/-- Pointwise evaluation of `whittleIndexAction`. -/
@[simp, grind =]
lemma whittleIndexAction_apply {N : ℕ} (p q r : Fin N → ℝ) (M : ℕ) (s : Fin N → ℕ)
    (i : Fin N) :
    whittleIndexAction p q r M s i = decide (whittleRank p q r s i < M) := by
  rfl

/-- Exact number of sources actively jammed by `whittleIndexAction p q r M s`: `min M N`. -/
theorem activeJamCount_whittleIndexAction {N : ℕ} (p q r : Fin N → ℝ) (M : ℕ)
    (s : Fin N → ℕ) :
    activeJamCount (whittleIndexAction p q r M s) = min M N := by
  have himg : Finset.univ.image (whittleRank p q r s) = Finset.range N := by
    refine Finset.eq_of_subset_of_card_le (fun k hk ↦ ?_) ?_
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_range.mpr (whittleRank_lt p q r s i)
    · rw [Finset.card_image_of_injective _ (whittleRank_injective p q r s), Finset.card_fin,
        Finset.card_range]
  have hcard :
      (Finset.univ.filter fun i : Fin N ↦ whittleRank p q r s i < M).card =
        ((Finset.univ.image (whittleRank p q r s)).filter (· < M)).card := by
    rw [← Finset.card_image_of_injective (Finset.univ.filter fun i : Fin N ↦
        whittleRank p q r s i < M) (whittleRank_injective p q r s)]
    congr 1
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, rfl⟩, hi⟩
    · rintro ⟨⟨i, rfl⟩, hk⟩; exact ⟨i, hk, rfl⟩
  have hrange : (Finset.range N).filter (· < M) = Finset.range (min M N) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [activeJamCount_def]
  simp only [whittleIndexAction_apply, decide_eq_true_eq]
  rw [hcard, himg, hrange, Finset.card_range]

/-- Budget feasibility bound `activeJamCount (whittleIndexAction p q r M s) ≤ M`. -/
theorem activeJamCount_whittleIndexAction_le {N : ℕ} (p q r : Fin N → ℝ) (M : ℕ)
    (s : Fin N → ℕ) :
    activeJamCount (whittleIndexAction p q r M s) ≤ M := by
  rw [activeJamCount_whittleIndexAction]
  exact min_le_left M N

/-- Priority monotonicity of `whittleIndexAction`: every selected source has Whittle score at
least as large as every passive source. -/
theorem whittleIndexAction_priority {N : ℕ} (p q r : Fin N → ℝ) (M : ℕ) (s : Fin N → ℕ)
    {i j : Fin N} (hi : whittleIndexAction p q r M s i = true)
    (hj : whittleIndexAction p q r M s j = false) :
    whittleScore p q r s j ≤ whittleScore p q r s i := by
  rw [whittleIndexAction_apply, decide_eq_true_eq] at hi
  rw [whittleIndexAction_apply, decide_eq_false_iff_not, not_lt] at hj
  have hlt : whittleRank p q r s i < whittleRank p q r s j := lt_of_lt_of_le hi hj
  rcases (whittleHigher_iff p q r s j i).mp (whittleHigher_of_whittleRank_lt hlt) with
    hscore | ⟨heq, _⟩
  · exact hscore.le
  · exact heq.le

/-- Sum-of-Whittle-scores optimality of Algorithm 2: among all action vectors `d : Fin N → Bool`
satisfying `activeJamCount d ≤ M`, `whittleIndexAction p q r M s` maximizes the sum of active
Whittle scores. -/
theorem sum_whittleScore_le_whittleIndexAction {N : ℕ} {p q r : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (hr₀ : ∀ i, 0 < r i) (hr₁ : ∀ i, r i ≤ 1 / 2) (M : ℕ) (s : Fin N → ℕ)
    (d : Fin N → Bool) (hd : activeJamCount d ≤ M) :
    ∑ i : Fin N, (if d i then whittleScore p q r s i else 0) ≤
      ∑ i : Fin N, (if whittleIndexAction p q r M s i then whittleScore p q r s i else 0) := by
  let A : Finset (Fin N) := Finset.univ.filter fun i ↦ d i = true
  let B : Finset (Fin N) := Finset.univ.filter fun i ↦ whittleIndexAction p q r M s i = true
  have hsumA :
      (∑ i : Fin N, if d i then whittleScore p q r s i else 0) =
        ∑ i ∈ A, whittleScore p q r s i := by
    rw [← Finset.sum_filter]
  have hsumB :
      (∑ i : Fin N, if whittleIndexAction p q r M s i then whittleScore p q r s i else 0) =
        ∑ i ∈ B, whittleScore p q r s i := by
    rw [← Finset.sum_filter]
  have hAB_card : A.card ≤ B.card := by
    have hA_M : A.card ≤ M := by simpa only [A, activeJamCount_def] using hd
    have hA_N : A.card ≤ N := (Finset.card_le_univ A).trans_eq (Finset.card_fin N)
    have hB_eq : B.card = min M N := by
      simpa only [B, activeJamCount_def] using activeJamCount_whittleIndexAction p q r M s
    rw [hB_eq]
    exact le_min hA_M hA_N
  have hdiff_card : (A \ B).card ≤ (B \ A).card := by
    have hA_split := Finset.card_sdiff_add_card_inter A B
    have hB_split := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm] at hB_split
    omega
  have hdiff_sum :
      ∑ j ∈ A \ B, whittleScore p q r s j ≤ ∑ i ∈ B \ A, whittleScore p q r s i := by
    by_cases hAne : (A \ B).Nonempty
    · obtain ⟨j₀, hj₀, hsup⟩ := Finset.exists_mem_eq_sup' hAne (whittleScore p q r s)
      set c : ℝ := (A \ B).sup' hAne (whittleScore p q r s)
      have hc0 : 0 ≤ c := by
        rw [hsup]
        exact (whittleScore_pos hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ s j₀).le
      have hleft : ∑ j ∈ A \ B, whittleScore p q r s j ≤ ((A \ B).card : ℝ) * c := by
        calc
          ∑ j ∈ A \ B, whittleScore p q r s j ≤ ∑ _j ∈ A \ B, c :=
            Finset.sum_le_sum fun j hj ↦ Finset.le_sup' (whittleScore p q r s) hj
          _ = ((A \ B).card : ℝ) * c := by simp [Finset.sum_const, nsmul_eq_mul]
      have hright : ((B \ A).card : ℝ) * c ≤ ∑ i ∈ B \ A, whittleScore p q r s i := by
        calc
          ((B \ A).card : ℝ) * c = ∑ _i ∈ B \ A, c := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ i ∈ B \ A, whittleScore p q r s i := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rw [hsup]
            have hiB : whittleIndexAction p q r M s i = true := by
              simpa [B] using (Finset.mem_sdiff.mp hi).1
            have hjB : whittleIndexAction p q r M s j₀ = false := by
              have hj_notB : j₀ ∉ B := (Finset.mem_sdiff.mp hj₀).2
              simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true]
                at hj_notB
              exact hj_notB
            exact whittleIndexAction_priority p q r M s hiB hjB
      exact hleft.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdiff_card) hc0).trans
        hright)
    · rw [Finset.not_nonempty_iff_eq_empty] at hAne
      rw [hAne, Finset.sum_empty]
      exact Finset.sum_nonneg fun i _ ↦ (whittleScore_pos hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ s i).le
  have hAsplit :
      ∑ i ∈ A, whittleScore p q r s i =
        ∑ i ∈ A \ B, whittleScore p q r s i + ∑ i ∈ A ∩ B, whittleScore p q r s i := by
    have h := Finset.sum_sdiff (Finset.inter_subset_left (s₁ := A) (s₂ := B))
      (f := whittleScore p q r s)
    rw [show A \ (A ∩ B) = A \ B by ext x; simp] at h
    exact h.symm
  have hBsplit :
      ∑ i ∈ B, whittleScore p q r s i =
        ∑ i ∈ B \ A, whittleScore p q r s i + ∑ i ∈ A ∩ B, whittleScore p q r s i := by
    have h := Finset.sum_sdiff (Finset.inter_subset_left (s₁ := B) (s₂ := A))
      (f := whittleScore p q r s)
    rw [show B \ (B ∩ A) = B \ A by ext x; simp, Finset.inter_comm B A] at h
    exact h.symm
  rw [hsumA, hsumB, hAsplit, hBsplit]
  exact add_le_add hdiff_sum le_rfl

/-- Multi-source causal jamming policy implementing Algorithm 2 (`Whittle's Index Jamming
Policy`). -/
noncomputable def whittleIndexCausalPolicy {N : ℕ} (p q r : Fin N → ℝ) (M : ℕ) :
    MultiCausalJammingPolicy N :=
  multiStationaryCausalPolicy (whittleIndexAction p q r M)

/-- Definitional formula for `whittleIndexCausalPolicy`. -/
lemma whittleIndexCausalPolicy_def {N : ℕ} (p q r : Fin N → ℝ) (M : ℕ) :
    whittleIndexCausalPolicy p q r M =
      multiStationaryCausalPolicy (whittleIndexAction p q r M) := by
  rfl

/-- Pointwise evaluation of `whittleIndexCausalPolicy` at slot `n`. -/
@[simp, grind =]
lemma whittleIndexCausalPolicy_apply {N : ℕ} (p q r : Fin N → ℝ) (M n : ℕ) :
    whittleIndexCausalPolicy p q r M n =
      multiStationaryCausalPolicy (whittleIndexAction p q r M) n := by
  rfl

instance instIsMarkovKernelWhittleIndexCausalPolicy {N : ℕ} (p q r : Fin N → ℝ) (M n : ℕ) :
    IsMarkovKernel (whittleIndexCausalPolicy p q r M n) := by
  rw [whittleIndexCausalPolicy_def]
  infer_instance

/-- Algorithm 2 (`whittleIndexCausalPolicy`) satisfies the per-slot hard budget constraint
`IsBudgetFeasiblePolicy M`. -/
theorem isBudgetFeasiblePolicy_whittleIndexCausalPolicy {N : ℕ} (p q r : Fin N → ℝ) (M : ℕ) :
    IsBudgetFeasiblePolicy M (whittleIndexCausalPolicy p q r M) := by
  rw [isBudgetFeasiblePolicy_iff]
  intro n h
  rw [whittleIndexCausalPolicy_def, multiStationaryCausalPolicy_def, Kernel.deterministic_apply,
    Measure.dirac_apply' _ .of_discrete]
  exact Set.indicator_of_mem (activeJamCount_whittleIndexAction_le p q r M _) _

/-- Lagrangian dual upper bound (`multiAvgEAoII_le_dual_bound_of_budgetFeasible`) instantiated for
Algorithm 2 (`whittleIndexCausalPolicy`). -/
theorem multiAvgEAoII_whittleIndexCausalPolicy_le_dual_bound {N M : ℕ} {p q r : Fin N → ℝ}
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
    (hr₀ : ∀ i, 0 < r i) (hr₁ : ∀ i, r i ≤ 1 / 2) {alpha W : ℝ}
    (hM : (M : ℝ) ≤ alpha * (N : ℝ)) (hW : 0 ≤ W) (s₀ : Fin N → ℕ) :
    multiAvgEAoII hp₀ hp₁ hq₀ hq₁ r (whittleIndexCausalPolicy p q r M) s₀ ≤
      W * alpha * (N : ℝ) +
        ∑ i : Fin N, bellmanGain (hp₀ i) (hp₁ i) (hq₀ i) (hq₁ i) (hr₀ i) (hr₁ i) W :=
  multiAvgEAoII_le_dual_bound_of_budgetFeasible hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ hM hW
    (isBudgetFeasiblePolicy_whittleIndexCausalPolicy p q r M) s₀

end Algorithm2MultiSourcePolicy

section IntendedDomainWitnesses

/-- Section 4.1 (`main.tex:780-799`) intended-domain joint witness: for `p = q = 9 / 10` and
`r = 1 / 10`, all standing bounds hold jointly, `whittleIndex` is positive and strictly
increasing, `4 < intersectionLambdaTop p q r < 5`, and `optimalThreshold p q r 5 = ⊤`. -/
theorem singleSourceSection41_witness :
    let p : ℝ := 9 / 10
    let q : ℝ := 9 / 10
    let r : ℝ := 1 / 10
    0 < p ∧ p < 1 ∧ 0 < q ∧ q < 1 ∧ 0 < r ∧ r ≤ 1 / 2 ∧
      0 < whittleIndex (passiveStates p q r) 0 ∧
      whittleIndex (passiveStates p q r) 0 < whittleIndex (passiveStates p q r) 1 ∧
      4 < intersectionLambdaTop p q r ∧ intersectionLambdaTop p q r < 5 ∧
      optimalThreshold p q r 5 = ⊤ := by
  intro p q r
  have hp₀ : 0 < p := by norm_num [p]
  have hp₁ : p < 1 := by norm_num [p]
  have hq₀ : 0 < q := by norm_num [q]
  have hq₁ : q < 1 := by norm_num [q]
  have hr₀ : 0 < r := by norm_num [r]
  have hr₁ : r ≤ 1 / 2 := by norm_num [r]
  have htop_lo : 4 < intersectionLambdaTop p q r := by
    rw [intersectionLambdaTop_def]; norm_num [p, q, r]
  have htop_hi : intersectionLambdaTop p q r < 5 := by
    rw [intersectionLambdaTop_def]; norm_num [p, q, r]
  refine ⟨hp₀, hp₁, hq₀, hq₁, hr₀, hr₁,
    whittleIndex_pos hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ 0,
    whittleIndex_strictMono hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ Nat.zero_lt_one,
    htop_lo, htop_hi,
    optimalThreshold_of_ge_top hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ htop_hi.le⟩

/-- Section 4.2 (`main.tex:809-811`) intended-domain joint witness: two source classes
`(1/5, 1/5, 2/5)` and `(4/5, 4/5, 1/5)` with `N = 2`, `M = 1`, verifying domain admissibility,
strict ordering of Whittle indices at `![0, 0]`, budget feasibility, exact active count `1`, and
the Lagrangian dual upper bound at `alpha = 1/2`, `W = 1`. -/
theorem multiSourceSection42_witness :
    let p : Fin 2 → ℝ := ![1 / 5, 4 / 5]
    let q : Fin 2 → ℝ := ![1 / 5, 4 / 5]
    let r : Fin 2 → ℝ := ![2 / 5, 1 / 5]
    ∃ (hp₀ : ∀ i, 0 < p i) (hp₁ : ∀ i, p i < 1) (hq₀ : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1)
      (hr₀ : ∀ i, 0 < r i) (hr₁ : ∀ i, r i ≤ 1 / 2),
      whittleScore p q r ![0, 0] 0 ≠ whittleScore p q r ![0, 0] 1 ∧
        whittleScore p q r ![0, 0] 0 < whittleScore p q r ![0, 0] 1 ∧
        IsBudgetFeasiblePolicy 1 (whittleIndexCausalPolicy p q r 1) ∧
        activeJamCount (whittleIndexAction p q r 1 ![0, 0]) = 1 ∧
        whittleIndexAction p q r 1 ![0, 0] 0 = false ∧
        whittleIndexAction p q r 1 ![0, 0] 1 = true ∧
        multiAvgEAoII hp₀ hp₁ hq₀ hq₁ r (whittleIndexCausalPolicy p q r 1) ![0, 0] ≤
          1 * (1 / 2) * (2 : ℝ) +
            ∑ i : Fin 2, bellmanGain (hp₀ i) (hp₁ i) (hq₀ i) (hq₁ i) (hr₀ i) (hr₁ i) 1 := by
  intro p q r
  have hp₀ : ∀ i, 0 < p i := fun i ↦ by fin_cases i <;> norm_num [p]
  have hp₁ : ∀ i, p i < 1 := fun i ↦ by fin_cases i <;> norm_num [p]
  have hq₀ : ∀ i, 0 < q i := fun i ↦ by fin_cases i <;> norm_num [q]
  have hq₁ : ∀ i, q i < 1 := fun i ↦ by fin_cases i <;> norm_num [q]
  have hr₀ : ∀ i, 0 < r i := fun i ↦ by fin_cases i <;> norm_num [r]
  have hr₁ : ∀ i, r i ≤ 1 / 2 := fun i ↦ by fin_cases i <;> norm_num [r]
  have hscore01 : whittleScore p q r ![0, 0] 0 < whittleScore p q r ![0, 0] 1 := by
    rw [whittleScore_apply, whittleScore_apply, intersectionLambdaClosedForm_def,
      intersectionLambdaClosedForm_def]
    norm_num [p, q, r]
  have hhigher : whittleHigher p q r ![0, 0] 0 1 := Or.inl hscore01
  have hrank1 : whittleRank p q r ![0, 0] 1 = 0 := by
    classical
    rw [whittleRank_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _
    fin_cases j
    · intro h
      rcases (whittleHigher_iff p q r ![0, 0] 1 0).mp h with hlt | ⟨heq, _⟩
      · exact absurd hlt (not_lt_of_gt hscore01)
      · exact absurd heq hscore01.ne'
    · exact whittleHigher_irrefl p q r ![0, 0] 1
  have hrank0 : whittleRank p q r ![0, 0] 0 = 1 := by
    classical
    have hsub : (Finset.univ.filter fun j : Fin 2 ↦ whittleHigher p q r ![0, 0] 0 j) = {1} := by
      ext j
      fin_cases j
      · simp [whittleHigher_irrefl]
      · simp [hhigher]
    rw [whittleRank_apply, hsub, Finset.card_singleton]
  have hact0 : whittleIndexAction p q r 1 ![0, 0] 0 = false := by
    rw [whittleIndexAction_apply, hrank0]
    decide
  have hact1 : whittleIndexAction p q r 1 ![0, 0] 1 = true := by
    rw [whittleIndexAction_apply, hrank1]
    decide
  refine ⟨hp₀, hp₁, hq₀, hq₁, hr₀, hr₁, hscore01.ne, hscore01,
    isBudgetFeasiblePolicy_whittleIndexCausalPolicy p q r 1,
    activeJamCount_whittleIndexAction p q r 1 ![0, 0],
    hact0, hact1,
    multiAvgEAoII_whittleIndexCausalPolicy_le_dual_bound hp₀ hp₁ hq₀ hq₁ hr₀ hr₁
      (alpha := 1 / 2) (W := 1) (by norm_num) zero_le_one ![0, 0]⟩

end IntendedDomainWitnesses

section ErrataCounterexamples

/-- Erratum verification for Theorem 1 (`theo:threshold_policy`, `main.tex:300-302`): for ANY
valid `(p, q, r)` and ANY `lam` with `intersectionLambdaTop p q r ≤ lam`, EVERY finite threshold
`n : ℕ` fails `IsCanonicalPolicy` and strictly underperforms `thresholdPolicy ⊤`. -/
theorem erratum_theorem1_ge_top {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) {lam : ℝ}
    (hlam : intersectionLambdaTop p q r ≤ lam) (n k₀ : ℕ) :
    ¬ IsCanonicalPolicy (fun x _ ↦ eaoii r x) actionCost
        (jammingExpOp hp₀ hp₁ hq₀ hq₁) lam
        (bellmanGain hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam)
        (bellmanPotential hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam) (thresholdPolicy (n : ℕ∞)) ∧
      avgCausalReward hp₀ hp₁ hq₀ hq₁ r lam
          (stationaryCausalPolicy (thresholdPolicy (n : ℕ∞))) k₀ <
        avgCausalReward hp₀ hp₁ hq₀ hq₁ r lam
          (stationaryCausalPolicy (thresholdPolicy ⊤)) k₀ := by
  refine ⟨fun hcan ↦ ?_, ?_⟩
  · have hbt : bellmanThreshold hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam = ⊤ := by
      rw [bellmanThreshold_eq_optimalThreshold hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam]
      exact optimalThreshold_of_ge_top hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ hlam
    have hlt_bt : (n : ℕ∞) < bellmanThreshold hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam := by
      rw [hbt]; exact WithTop.coe_lt_top n
    have hadv := bellmanAdvantage_neg_of_lt hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam hlt_bt
    rw [bellmanAdvantage_apply, marginalAverageQValue_apply] at hadv
    have hacoe := hcan.1 n
    have hpoiss := hcan.2 n
    rw [averageBellmanOp_bool_apply] at hacoe
    have hact : thresholdPolicy (n : ℕ∞) n = true := by
      rw [thresholdPolicy_coe]; simp
    rw [hact] at hpoiss
    linarith [le_max_left
      (averageQValue (fun x _ ↦ eaoii r x) actionCost (jammingExpOp hp₀ hp₁ hq₀ hq₁) lam
        (bellmanPotential hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam) n false)
      (averageQValue (fun x _ ↦ eaoii r x) actionCost (jammingExpOp hp₀ hp₁ hq₀ hq₁) lam
        (bellmanPotential hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam) n true)]
  · rw [avgCausalReward_threshold_eq_steadyReward hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam (n : ℕ∞) k₀,
      avgCausalReward_threshold_eq_steadyReward hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam ⊤ k₀]
    exact (steadyReward_lt_top_of_ge hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ hlam n).2

/-- Concrete counterexample for Theorem 1 (`main.tex:300-302`) at `p = 1/2, q = 1/2, r = 1/4,
lam = 2, k₀ = 0`, where `q / (2 * r) = 1 < 2` and `intersectionLambdaTop p q r < 2`. -/
theorem erratum_theorem1_counterexample :
    let p : ℝ := 1 / 2
    let q : ℝ := 1 / 2
    let r : ℝ := 1 / 4
    let lam : ℝ := 2
    ∃ (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2),
      q / (2 * r) = 1 ∧ (1 : ℝ) < lam ∧ intersectionLambdaTop p q r < lam ∧
      ∀ n : ℕ,
        ¬ IsCanonicalPolicy (fun x _ ↦ eaoii r x) actionCost
            (jammingExpOp hp₀ hp₁ hq₀ hq₁) lam
            (bellmanGain hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam)
            (bellmanPotential hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam) (thresholdPolicy (n : ℕ∞)) ∧
          avgCausalReward hp₀ hp₁ hq₀ hq₁ r lam
              (stationaryCausalPolicy (thresholdPolicy (n : ℕ∞))) 0 <
            avgCausalReward hp₀ hp₁ hq₀ hq₁ r lam
              (stationaryCausalPolicy (thresholdPolicy ⊤)) 0 := by
  intro p q r lam
  have hp₀ : 0 < p := by norm_num [p]
  have hp₁ : p < 1 := by norm_num [p]
  have hq₀ : 0 < q := by norm_num [q]
  have hq₁ : q < 1 := by norm_num [q]
  have hr₀ : 0 < r := by norm_num [r]
  have hr₁ : r ≤ 1 / 2 := by norm_num [r]
  have htop : intersectionLambdaTop p q r < lam := by
    rw [intersectionLambdaTop_def]; norm_num [p, q, r, lam]
  exact ⟨hp₀, hp₁, hq₀, hq₁, hr₀, hr₁, by norm_num [q, r], by norm_num [lam], htop,
    fun n ↦ erratum_theorem1_ge_top hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ htop.le n 0⟩

/-- Exact formula printed in Proposition 2 (`\eqref{eq:ss-EAoII}`, `main.tex:388-391`), which
prints `(1 - x)` instead of `(1 - w)` in the third bracketed denominator. -/
noncomputable def printedAvgEAoII (p q r : ℝ) (n : ℕ) : ℝ :=
  let y := (1 - 2 * r) * (1 - p)
  let z := (1 - r) * (1 - p)
  let x := (1 - p + p * q) * (1 - 2 * r)
  ((1 - q) * p / (1 - q + q * (1 - p) ^ n)) *
    (r * (1 - p) / (p * (1 - y) * (1 - z)) +
      q * (1 - p) ^ n / (2 * p * r * (1 - q)) -
      p * q * (1 - p) ^ n * (1 - r) ^ (n + 2) / (r * (1 - z) * (1 - x)) +
      p * q * (1 - p) ^ n * (1 - 2 * r) ^ (n + 2) / (2 * r * (1 - y) * (1 - x)))

/-- Definitional formula for `printedAvgEAoII`. -/
lemma printedAvgEAoII_def (p q r : ℝ) (n : ℕ) :
    printedAvgEAoII p q r n =
      let y := (1 - 2 * r) * (1 - p)
      let z := (1 - r) * (1 - p)
      let x := (1 - p + p * q) * (1 - 2 * r)
      ((1 - q) * p / (1 - q + q * (1 - p) ^ n)) *
        (r * (1 - p) / (p * (1 - y) * (1 - z)) +
          q * (1 - p) ^ n / (2 * p * r * (1 - q)) -
          p * q * (1 - p) ^ n * (1 - r) ^ (n + 2) / (r * (1 - z) * (1 - x)) +
          p * q * (1 - p) ^ n * (1 - 2 * r) ^ (n + 2) / (2 * r * (1 - y) * (1 - x))) := by
  rfl

/-- Pointwise evaluation of `printedAvgEAoII`. -/
@[simp, grind =]
lemma printedAvgEAoII_apply (p q r : ℝ) (n : ℕ) :
    printedAvgEAoII p q r n =
      let y := (1 - 2 * r) * (1 - p)
      let z := (1 - r) * (1 - p)
      let x := (1 - p + p * q) * (1 - 2 * r)
      ((1 - q) * p / (1 - q + q * (1 - p) ^ n)) *
        (r * (1 - p) / (p * (1 - y) * (1 - z)) +
          q * (1 - p) ^ n / (2 * p * r * (1 - q)) -
          p * q * (1 - p) ^ n * (1 - r) ^ (n + 2) / (r * (1 - z) * (1 - x)) +
          p * q * (1 - p) ^ n * (1 - 2 * r) ^ (n + 2) / (2 * r * (1 - y) * (1 - x))) := by
  rfl

/-- Concrete counterexample for Proposition 2 (`\eqref{eq:ss-EAoII}`, `main.tex:388-392`) at
`p = 1/2, q = 1/2, r = 1/4, n = 0`: `printedAvgEAoII = 21/25 ≠ 24/35 = avgEAoII`. -/
theorem erratum_prop2_counterexample :
    printedAvgEAoII (1 / 2) (1 / 2) (1 / 4) 0 = 21 / 25 ∧
      avgEAoII (1 / 2) (1 / 2) (1 / 4) 0 = 24 / 35 ∧
      printedAvgEAoII (1 / 2) (1 / 2) (1 / 4) 0 ≠ avgEAoII (1 / 2) (1 / 2) (1 / 4) 0 := by
  have hpr : printedAvgEAoII (1 / 2) (1 / 2) (1 / 4) 0 = 21 / 25 := by
    rw [printedAvgEAoII_apply]; norm_num
  have htrue : avgEAoII (1 / 2) (1 / 2) (1 / 4) 0 = 24 / 35 := by
    change avgEAoII (1 / 2) (1 / 2) (1 / 4) ((0 : ℕ) : ℕ∞) = 24 / 35
    rw [avgEAoII_coe_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) 0, avgEAoIIClosedForm_def]
    norm_num
  refine ⟨hpr, htrue, ?_⟩
  rw [hpr, htrue]
  norm_num

/-- Counterexample for the Proposition 2 proof line (`main.tex:395`): summing `k * u_0(s_k)`
yields `3` at `p = 1/2, q = 1/2, r = 1/4, n = 0`, whereas `avgEAoII = 24/35`. -/
theorem erratum_prop2_proof_sum_counterexample :
    (∑' k : ℕ, thresholdProb (1 / 2) (1 / 2) 0 k * (k : ℝ)) = 3 ∧
      avgEAoII (1 / 2) (1 / 2) (1 / 4) 0 = 24 / 35 ∧
      (∑' k : ℕ, thresholdProb (1 / 2) (1 / 2) 0 k * (k : ℝ)) ≠
        avgEAoII (1 / 2) (1 / 2) (1 / 4) 0 := by
  have hterm : (fun k : ℕ ↦ thresholdProb (1 / 2) (1 / 2) 0 k * (k : ℝ)) =
      fun k : ℕ ↦ (1 / 4 : ℝ) * ((k : ℝ) * (3 / 4 : ℝ) ^ k) := by
    ext k
    change thresholdProb (1 / 2) (1 / 2) ((0 : ℕ) : ℕ∞) k * (k : ℝ) = _
    cases k with
    | zero => simp
    | succ m =>
      rw [thresholdProb_coe_gt (1 / 2) (1 / 2) (Nat.zero_lt_succ m)]
      norm_num
      ring
  have hsum : (∑' k : ℕ, thresholdProb (1 / 2) (1 / 2) 0 k * (k : ℝ)) = 3 := by
    rw [hterm, tsum_mul_left, tsum_coe_mul_geometric_of_norm_lt_one (r := (3 / 4 : ℝ))
      (by norm_num)]
    norm_num
  have htrue : avgEAoII (1 / 2) (1 / 2) (1 / 4) 0 = 24 / 35 := by
    change avgEAoII (1 / 2) (1 / 2) (1 / 4) ((0 : ℕ) : ℕ∞) = 24 / 35
    rw [avgEAoII_coe_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) 0, avgEAoIIClosedForm_def]
    norm_num
  refine ⟨hsum, htrue, ?_⟩
  rw [hsum, htrue]
  norm_num

/-- Counterexample for the Proposition 1 proof recurrence (`main.tex:377`) at
`p = 1/2, q = 1/2, n = 0`: `p * (1 - q) * u_0(s_0) = 1/16 ≠ 3/16 = u_0(s_1)`. -/
theorem erratum_prop1_proof_recurrence_counterexample :
    let p : ℝ := 1 / 2
    let q : ℝ := 1 / 2
    p * (1 - q) * thresholdProb p q 0 0 = 1 / 16 ∧
      thresholdProb p q 0 1 = 3 / 16 ∧
      p * (1 - q) * thresholdProb p q 0 0 ≠ thresholdProb p q 0 1 := by
  intro p q
  have h0 : thresholdProb p q 0 0 = 1 / 4 := by
    change thresholdProb p q ((0 : ℕ) : ℕ∞) 0 = 1 / 4
    rw [thresholdProb_coe_zero]
    norm_num [p, q]
  have h1 : thresholdProb p q 0 1 = 3 / 16 := by
    change thresholdProb p q ((0 : ℕ) : ℕ∞) 1 = 3 / 16
    rw [thresholdProb_coe_gt p q Nat.zero_lt_one]
    norm_num [p, q]
  have hlhs : p * (1 - q) * thresholdProb p q 0 0 = 1 / 16 := by
    rw [h0]; norm_num [p, q]
  refine ⟨hlhs, h1, ?_⟩
  rw [hlhs, h1]
  norm_num

/-- Erratum verification for Algorithm 1 Step 2 (`\label{euclid}`, `main.tex:645`): `0` belongs to
the literal Step 2 index set `paperLiteralStep2IndexSet` and yields a zero denominator
`d̄_0 - d̄_0 = 0`. -/
theorem erratum_alg1_step2_denom_zero :
    (0 : ℕ) ∈ paperLiteralStep2IndexSet ∧
      avgActiveTime (1 / 2) (1 / 2) (0 : ℕ∞) - avgActiveTime (1 / 2) (1 / 2) (0 : ℕ∞) = 0 :=
  ⟨zero_mem_paperLiteralStep2IndexSet, paperStep2_zero_denom_eq_zero (1 / 2) (1 / 2)⟩

/-- Counterexample for Algorithm 1 closed-interval assignments (`main.tex:647,653`) and Lemma 5
(`rem:WI_exp_alg`, `main.tex:659-661`) at `p = 1/2, q = 1/2, r = 1/4, k = 1`: the literal
closed-interval output is strictly below `whittleIndex (passiveStates ...) 1`, while
`repairedWhittleAlg` matches it exactly. -/
theorem erratum_alg1_closed_interval_counterexample :
    paperClosedIntervalWhittleAlg (avgEAoII (1 / 2) (1 / 2) (1 / 4))
        (avgActiveTime (1 / 2) (1 / 2)) 1 <
      whittleIndex (passiveStates (1 / 2) (1 / 2) (1 / 4)) 1 ∧
    repairedWhittleAlg (avgEAoII (1 / 2) (1 / 2) (1 / 4))
        (avgActiveTime (1 / 2) (1 / 2)) 1 =
      whittleIndex (passiveStates (1 / 2) (1 / 2) (1 / 4)) 1 :=
  ⟨(paperClosedIntervalWhittleAlg_eaoii_succ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) 0).2,
    repairedWhittleAlg_eaoii_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) 1⟩

end ErrataCounterexamples

end Papers.arxiv_2409_16794

end
