module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ege C. Kaya, Michael Hibbard, Takashi
   Tanaka, Ufuk Topcu, Abolfazl Hashemi, "Randomized Greedy Methods for Weak Submodular Sensor
   Selection with Robustness Considerations", arXiv:2404.03740 (arXiv:2404.03740v2),
   https://arxiv.org/abs/2404.03740, DOI: https://doi.org/10.1016/j.automatica.2024.111984.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03740.DeterministicSetCover

/-!
# Worst-Case Multi-Objective Formulation and Midpoint Bisection Infrastructure

Defines the worst-case multi-objective utility `worstCaseObj`, budget- and cardinality-constrained
minimax optima `robustBudgetOpt` and `robustCardOpt`, multi-objective singleton and WSC bounds
`maxObjSingletonVal` and `maxObjWsc`, and the dyadic midpoint bisection query infrastructure
(`bisectRounds`, `bisectQuerySet`, `bisectMinPosGain`).

## Main declarations

* `Papers.arxiv_2404_03740.worstCaseObj`, `Papers.arxiv_2404_03740.robustBudgetOpt`,
  `Papers.arxiv_2404_03740.robustCardOpt`, `Papers.arxiv_2404_03740.maxObjSingletonVal`,
  `Papers.arxiv_2404_03740.maxObjWsc`
* `Papers.arxiv_2404_03740.bisectRounds`, `Papers.arxiv_2404_03740.bisectQuerySet`,
  `Papers.arxiv_2404_03740.bisectMinPosGain`, `Papers.arxiv_2404_03740.bisectMinPosGain_pos`,
  `Papers.arxiv_2404_03740.bisectMinPosGain_le_drgMinPosGain`

## Source correspondence

Formalizes `\label{robust}` (`main.tex:721–728`) and the bisection parameters `$P$`, `$M$`, `$m$`
for `\label{alg:ssa}` (`main.tex:732–755`) and `\label{alg:random-wssa}` (`main.tex:845–888`)
in `main.tex` (`arXiv:2404.03740v2`).
-/

public section

namespace Papers.arxiv_2404_03740

section WorstCaseFormulation

variable {E : Type*}

/-- Worst-case utility $\min_{i \in [n]} f^i(S)$ across a nonempty finite family of `n` real-valued
set functions (`0 < n`). -/
noncomputable def worstCaseObj {n : ℕ} (hn : 0 < n) (f : Fin n → Finset E → ℝ)
    (S : Finset E) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) (fun i ↦ f i S)

/-- Definitional formula for `worstCaseObj`. -/
theorem worstCaseObj_def {n : ℕ} (hn : 0 < n) (f : Fin n → Finset E → ℝ) (S : Finset E) :
    worstCaseObj hn f S =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) (fun i ↦ f i S) := by rfl

@[simp, grind =] theorem le_worstCaseObj_iff {n : ℕ} {hn : 0 < n} {f : Fin n → Finset E → ℝ}
    {S : Finset E} {k : ℝ} :
    k ≤ worstCaseObj hn f S ↔ ∀ i : Fin n, k ≤ f i S := by
  rw [worstCaseObj_def, Finset.le_inf'_iff]
  exact ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩

/-- For every objective index `i : Fin n`, `worstCaseObj hn f S ≤ f i S`. -/
theorem worstCaseObj_le {n : ℕ} (hn : 0 < n) (f : Fin n → Finset E → ℝ) (S : Finset E)
    (i : Fin n) :
    worstCaseObj hn f S ≤ f i S :=
  Finset.inf'_le (fun j ↦ f j S) (Finset.mem_univ i)

/-- For every subset `S`, some objective `i : Fin n` attains `worstCaseObj hn f S`. -/
theorem exists_eq_worstCaseObj {n : ℕ} (hn : 0 < n) (f : Fin n → Finset E → ℝ) (S : Finset E) :
    ∃ i : Fin n, f i S = worstCaseObj hn f S := by
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_mem_eq_inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) (fun j ↦ f j S)
  exact ⟨i, hi.symm⟩

/-- When every objective vanishes on `∅`, `worstCaseObj hn f ∅ = 0`. -/
theorem worstCaseObj_empty {n : ℕ} (hn : 0 < n) {f : Fin n → Finset E → ℝ}
    (hf0 : ∀ i, f i ∅ = 0) :
    worstCaseObj hn f ∅ = 0 := by
  obtain ⟨i, hi⟩ := exists_eq_worstCaseObj hn f ∅
  rw [← hi, hf0 i]

/-- When every objective is monotone, `worstCaseObj hn f` is monotone with respect to subset
inclusion. -/
theorem worstCaseObj_mono {n : ℕ} (hn : 0 < n) {f : Fin n → Finset E → ℝ}
    (hf_mono : ∀ i, Monotone (f i)) :
    Monotone (worstCaseObj hn f) :=
  fun S _ hST ↦ le_worstCaseObj_iff.mpr fun i ↦ (worstCaseObj_le hn f S i).trans (hf_mono i hST)

/-- When every objective is normalized (`f i ∅ = 0`) and monotone, `worstCaseObj hn f S` is
nonnegative for every subset `S`. -/
theorem worstCaseObj_nonneg {n : ℕ} (hn : 0 < n) {f : Fin n → Finset E → ℝ}
    (hf0 : ∀ i, f i ∅ = 0) (hf_mono : ∀ i, Monotone (f i)) (S : Finset E) :
    0 ≤ worstCaseObj hn f S := by
  rw [← worstCaseObj_empty hn hf0]
  exact worstCaseObj_mono hn hf_mono (Finset.empty_subset S)

/-- **Multi-objective saturation equivalence**: `k ≤ avgTruncSetFn f k S` holds if and only if
`k ≤ worstCaseObj hn f S`. -/
theorem k_le_avgTruncSetFn_iff_le_worstCaseObj {n : ℕ} (hn : 0 < n) {f : Fin n → Finset E → ℝ}
    {k : ℝ} {S : Finset E} :
    k ≤ avgTruncSetFn f k S ↔ k ≤ worstCaseObj hn f S :=
  (k_le_avgTruncSetFn_iff hn).trans le_worstCaseObj_iff.symm

/-- Equality form of multi-objective saturation: `avgTruncSetFn f k S = k` holds if and only if
`k ≤ worstCaseObj hn f S`. -/
theorem avgTruncSetFn_eq_iff_le_worstCaseObj {n : ℕ} (hn : 0 < n) {f : Fin n → Finset E → ℝ}
    {k : ℝ} {S : Finset E} :
    avgTruncSetFn f k S = k ↔ k ≤ worstCaseObj hn f S :=
  (avgTruncSetFn_eq_iff hn).trans le_worstCaseObj_iff.symm

end WorstCaseFormulation

section RobustOptima

variable {E : Type*} [Fintype E]

/-- Optimal value $\max_{S \subseteq E,\, c(S) \le B} \min_{i \in [n]} f^i(S)$ of the
budget-constrained worst-case multi-objective maximization problem for `0 ≤ B`. -/
noncomputable def robustBudgetOpt {n : ℕ} (hn : 0 < n) (f : Fin n → Finset E → ℝ) (c : E → ℝ)
    {B : ℝ} (hB : 0 ≤ B) : ℝ :=
  ({S ∈ (Finset.univ : Finset E).powerset | setCost c S ≤ B}).sup'
    ⟨∅, by simp [hB]⟩ (worstCaseObj hn f)

/-- Definitional formula for `robustBudgetOpt`. -/
theorem robustBudgetOpt_def {n : ℕ} (hn : 0 < n) (f : Fin n → Finset E → ℝ) (c : E → ℝ)
    {B : ℝ} (hB : 0 ≤ B) :
    robustBudgetOpt hn f c hB =
      ({S ∈ (Finset.univ : Finset E).powerset | setCost c S ≤ B}).sup'
        ⟨∅, by simp [hB]⟩ (worstCaseObj hn f) := by rfl

/-- Every budget-feasible subset `S` (`setCost c S ≤ B`) has worst-case utility at most
`robustBudgetOpt hn f c hB`. -/
theorem worstCaseObj_le_robustBudgetOpt {n : ℕ} (hn : 0 < n) (f : Fin n → Finset E → ℝ)
    {c : E → ℝ} {B : ℝ} (hB : 0 ≤ B) {S : Finset E} (hS : setCost c S ≤ B) :
    worstCaseObj hn f S ≤ robustBudgetOpt hn f c hB := by
  rw [robustBudgetOpt_def]
  exact Finset.le_sup' (worstCaseObj hn f)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ S), hS⟩)

/-- `robustBudgetOpt hn f c hB ≤ M` holds if and only if every budget-feasible subset `S` satisfies
`worstCaseObj hn f S ≤ M`. -/
theorem robustBudgetOpt_le_iff {n : ℕ} {hn : 0 < n} {f : Fin n → Finset E → ℝ} {c : E → ℝ}
    {B M : ℝ} {hB : 0 ≤ B} :
    robustBudgetOpt hn f c hB ≤ M ↔
      ∀ S : Finset E, setCost c S ≤ B → worstCaseObj hn f S ≤ M :=
  ⟨fun h _ hS ↦ (worstCaseObj_le_robustBudgetOpt hn f hB hS).trans h, fun h ↦ by
    rw [robustBudgetOpt_def]
    exact Finset.sup'_le _ _ fun S hS ↦ h S (Finset.mem_filter.mp hS).2⟩

/-- There exists a budget-feasible subset `S_opt` attaining `robustBudgetOpt hn f c hB`. -/
theorem exists_setCost_le_and_worstCaseObj_eq_robustBudgetOpt {n : ℕ} (hn : 0 < n)
    (f : Fin n → Finset E → ℝ) (c : E → ℝ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ S_opt : Finset E, setCost c S_opt ≤ B ∧
      worstCaseObj hn f S_opt = robustBudgetOpt hn f c hB := by
  rw [robustBudgetOpt_def]
  have hne : ({S ∈ (Finset.univ : Finset E).powerset | setCost c S ≤ B}).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      by simpa using hB⟩⟩
  obtain ⟨S_opt, hmem, heq⟩ := Finset.exists_mem_eq_sup' hne (worstCaseObj hn f)
  exact ⟨S_opt, (Finset.mem_filter.mp hmem).2, heq.symm⟩

/-- When every objective vanishes on `∅`, `robustBudgetOpt hn f c hB` is nonnegative. -/
theorem robustBudgetOpt_nonneg {n : ℕ} (hn : 0 < n) {f : Fin n → Finset E → ℝ}
    (hf0 : ∀ i, f i ∅ = 0) (c : E → ℝ) {B : ℝ} (hB : 0 ≤ B) :
    0 ≤ robustBudgetOpt hn f c hB := by
  simpa [worstCaseObj_empty hn hf0] using
    worstCaseObj_le_robustBudgetOpt hn f hB (S := ∅) (by simpa using hB)

/-- When every objective is monotone, `robustBudgetOpt` never exceeds
`worstCaseObj hn f Finset.univ`. -/
theorem robustBudgetOpt_le_worstCaseObj_univ {n : ℕ} (hn : 0 < n) {f : Fin n → Finset E → ℝ}
    (hf_mono : ∀ i, Monotone (f i)) (c : E → ℝ) {B : ℝ} (hB : 0 ≤ B) :
    robustBudgetOpt hn f c hB ≤ worstCaseObj hn f Finset.univ :=
  robustBudgetOpt_le_iff.mpr fun S _ ↦ worstCaseObj_mono hn hf_mono (Finset.subset_univ S)

/-- Optimal value $\max_{S \subseteq E,\, |S| \le K} \min_{i \in [n]} f^i(S)$ of the
cardinality-constrained worst-case multi-objective maximization problem. -/
noncomputable def robustCardOpt {n : ℕ} (hn : 0 < n) (f : Fin n → Finset E → ℝ) (K : ℕ) : ℝ :=
  robustBudgetOpt hn f (fun _ ↦ 1) (Nat.cast_nonneg K)

/-- Definitional formula for `robustCardOpt`. -/
theorem robustCardOpt_def {n : ℕ} (hn : 0 < n) (f : Fin n → Finset E → ℝ) (K : ℕ) :
    robustCardOpt hn f K = robustBudgetOpt hn f (fun _ ↦ 1) (Nat.cast_nonneg K) := by rfl

/-- Characterization of `robustCardOpt` directly over subsets `S` with `S.card ≤ K`. -/
theorem robustCardOpt_eq_sup' {n : ℕ} (hn : 0 < n) (f : Fin n → Finset E → ℝ) (K : ℕ) :
    robustCardOpt hn f K =
      ({S ∈ (Finset.univ : Finset E).powerset | S.card ≤ K}).sup'
        ⟨∅, by simp⟩ (worstCaseObj hn f) := by
  rw [robustCardOpt_def, robustBudgetOpt_def]
  refine Finset.sup'_congr ⟨∅, by simp⟩ ?_ fun _ _ ↦ rfl
  ext S
  simp [setCost_const_one]

/-- Every subset `S` with `S.card ≤ K` has worst-case utility at most `robustCardOpt hn f K`. -/
theorem worstCaseObj_le_robustCardOpt {n : ℕ} (hn : 0 < n) (f : Fin n → Finset E → ℝ) {K : ℕ}
    {S : Finset E} (hS : S.card ≤ K) :
    worstCaseObj hn f S ≤ robustCardOpt hn f K := by
  rw [robustCardOpt_def]
  exact worstCaseObj_le_robustBudgetOpt hn f (Nat.cast_nonneg K)
    (by simpa [setCost_const_one] using hS)

/-- `robustCardOpt hn f K ≤ M` holds if and only if `worstCaseObj hn f S ≤ M` for all `S` with
`S.card ≤ K`. -/
theorem robustCardOpt_le_iff {n : ℕ} {hn : 0 < n} {f : Fin n → Finset E → ℝ} {K : ℕ} {M : ℝ} :
    robustCardOpt hn f K ≤ M ↔ ∀ S : Finset E, S.card ≤ K → worstCaseObj hn f S ≤ M := by
  rw [robustCardOpt_def, robustBudgetOpt_le_iff]
  simp [setCost_const_one]

/-- There exists a subset `S_opt` with `S_opt.card ≤ K` attaining `robustCardOpt hn f K`. -/
theorem exists_card_le_and_worstCaseObj_eq_robustCardOpt {n : ℕ} (hn : 0 < n)
    (f : Fin n → Finset E → ℝ) (K : ℕ) :
    ∃ S_opt : Finset E, S_opt.card ≤ K ∧ worstCaseObj hn f S_opt = robustCardOpt hn f K := by
  rw [robustCardOpt_def]
  obtain ⟨S_opt, hcost, heq⟩ :=
    exists_setCost_le_and_worstCaseObj_eq_robustBudgetOpt hn f (fun _ ↦ 1) (Nat.cast_nonneg K)
  exact ⟨S_opt, by simpa [setCost_const_one] using hcost, heq⟩

/-- When every objective vanishes on `∅`, `robustCardOpt hn f K` is nonnegative. -/
theorem robustCardOpt_nonneg {n : ℕ} (hn : 0 < n) {f : Fin n → Finset E → ℝ}
    (hf0 : ∀ i, f i ∅ = 0) (K : ℕ) :
    0 ≤ robustCardOpt hn f K :=
  robustBudgetOpt_nonneg hn hf0 (fun _ ↦ 1) (Nat.cast_nonneg K)

/-- When every objective is monotone, `robustCardOpt hn f K ≤ worstCaseObj hn f Finset.univ`. -/
theorem robustCardOpt_le_worstCaseObj_univ {n : ℕ} (hn : 0 < n) {f : Fin n → Finset E → ℝ}
    (hf_mono : ∀ i, Monotone (f i)) (K : ℕ) :
    robustCardOpt hn f K ≤ worstCaseObj hn f Finset.univ :=
  robustBudgetOpt_le_worstCaseObj_univ hn hf_mono (fun _ ↦ 1) (Nat.cast_nonneg K)

/-- Multi-objective singleton maximum $M = \max_{i \in [n]} \max_{j \in E} f^i(\{j\})$ (`0` if `E`
is empty). -/
noncomputable def maxObjSingletonVal {n : ℕ} (hn : 0 < n) (f : Fin n → Finset E → ℝ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) (fun i ↦ maxSingletonVal (f i))

/-- Definitional formula for `maxObjSingletonVal`. -/
theorem maxObjSingletonVal_def {n : ℕ} (hn : 0 < n) (f : Fin n → Finset E → ℝ) :
    maxObjSingletonVal hn f =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
        (fun i ↦ maxSingletonVal (f i)) := by rfl

/-- Each single-objective `maxSingletonVal (f i)` is at most `maxObjSingletonVal hn f`. -/
theorem maxSingletonVal_le_maxObjSingletonVal {n : ℕ} (hn : 0 < n) (f : Fin n → Finset E → ℝ)
    (i : Fin n) :
    maxSingletonVal (f i) ≤ maxObjSingletonVal hn f :=
  Finset.le_sup' (fun k ↦ maxSingletonVal (f k)) (Finset.mem_univ i)

/-- Every singleton value `f i {j}` is bounded above by `maxObjSingletonVal hn f`. -/
theorem singleton_le_maxObjSingletonVal {n : ℕ} (hn : 0 < n) (f : Fin n → Finset E → ℝ)
    (i : Fin n) (j : E) :
    f i {j} ≤ maxObjSingletonVal hn f :=
  (singleton_le_maxSingletonVal (f i) j).trans (maxSingletonVal_le_maxObjSingletonVal hn f i)

/-- When every objective is normalized (`f i ∅ = 0`) and monotone, `maxObjSingletonVal hn f` is
nonnegative. -/
theorem maxObjSingletonVal_nonneg {n : ℕ} (hn : 0 < n) {f : Fin n → Finset E → ℝ}
    (hf0 : ∀ i, f i ∅ = 0) (hf_mono : ∀ i, Monotone (f i)) :
    0 ≤ maxObjSingletonVal hn f := by
  have hi0 : 0 ≤ maxSingletonVal (f ⟨0, hn⟩) := by
    rw [maxSingletonVal_def]
    split_ifs with hE
    · obtain ⟨j, _⟩ := hE
      have hj0 : 0 ≤ f ⟨0, hn⟩ {j} := by
        rw [← hf0 ⟨0, hn⟩]; exact hf_mono ⟨0, hn⟩ (Finset.empty_subset {j})
      exact hj0.trans (Finset.le_sup' (fun k ↦ f ⟨0, hn⟩ {k}) (Finset.mem_univ j))
    · exact le_rfl
  exact hi0.trans (maxSingletonVal_le_maxObjSingletonVal hn f ⟨0, hn⟩)

/-- For every threshold `k : ℝ`, the maximum singleton utility of `avgTruncSetFn f k` is at most
`maxObjSingletonVal hn f`. -/
theorem maxSingletonVal_avgTruncSetFn_le {n : ℕ} (hn : 0 < n) (f : Fin n → Finset E → ℝ)
    (k : ℝ) :
    maxSingletonVal (avgTruncSetFn f k) ≤ maxObjSingletonVal hn f := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [maxSingletonVal_def]
  split_ifs with hE
  · refine Finset.sup'_le hE _ fun j _ ↦ ?_
    rw [avgTruncSetFn_apply]
    have hsum : ∑ i : Fin n, min (f i {j}) k ≤ (n : ℝ) * maxObjSingletonVal hn f := by
      calc ∑ i : Fin n, min (f i {j}) k
          ≤ ∑ _i : Fin n, maxObjSingletonVal hn f :=
            Finset.sum_le_sum fun i _ ↦
              (min_le_left _ _).trans (singleton_le_maxObjSingletonVal hn f i j)
        _ = (n : ℝ) * maxObjSingletonVal hn f := by simp
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)).trans_eq
      (inv_mul_cancel_left₀ hn_pos.ne' _)
  · rw [maxObjSingletonVal_def]
    have hall0 : ∀ i : Fin n, maxSingletonVal (f i) = 0 := fun i ↦ by
      rw [maxSingletonVal_def, dite_eq_right_of_eq_false (eq_false hE)]
    simp [hall0]

end RobustOptima

/-! ### Midpoint bisection infrastructure -/

section MidpointBisection

/-- For every `0 < n` and `M₀ : ℝ`, there exists `P : ℕ` such that `M₀ / 2 ^ P < 1 / n`. -/
theorem exists_div_two_pow_lt_one_div {n : ℕ} (hn : 0 < n) (M₀ : ℝ) :
    ∃ P : ℕ, M₀ / (2 : ℝ) ^ P < 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let P : ℕ := ⌊M₀ * (n : ℝ)⌋₊ + 1
  refine ⟨P, ?_⟩
  rw [div_lt_div_iff₀ (by positivity) hn_pos, one_mul]
  have h1 : M₀ * (n : ℝ) < (P : ℝ) := by
    dsimp only [P]; push_cast; exact Nat.lt_floor_add_one _
  have h2 : (P : ℝ) < (2 : ℝ) ^ P := by exact_mod_cast Nat.lt_two_pow_self
  exact h1.trans h2

/-- Number of midpoint bisection rounds $P$: the smallest `P : ℕ` such that
`M₀ / 2 ^ P < 1 / n` when `0 < n`, and `0` when `n = 0`. -/
noncomputable def bisectRounds (n : ℕ) (M₀ : ℝ) : ℕ :=
  if hn : 0 < n then
    @Nat.find _ (Classical.decPred _) (exists_div_two_pow_lt_one_div hn M₀)
  else 0

/-- Definitional formula for `bisectRounds`. -/
theorem bisectRounds_def (n : ℕ) (M₀ : ℝ) :
    bisectRounds n M₀ =
      if hn : 0 < n then
        @Nat.find _ (Classical.decPred _) (exists_div_two_pow_lt_one_div hn M₀)
      else 0 := by rfl

/-- After `bisectRounds n M₀` halving steps (`0 < n`), the interval width `M₀ / 2 ^ P` is strictly
less than `1 / n`. -/
theorem div_two_pow_bisectRounds_lt {n : ℕ} (hn : 0 < n) (M₀ : ℝ) :
    M₀ / (2 : ℝ) ^ bisectRounds n M₀ < 1 / (n : ℝ) := by
  rw [bisectRounds_def, dite_eq_left_of_eq_true (eq_true hn)]
  exact @Nat.find_spec _ (Classical.decPred _) (exists_div_two_pow_lt_one_div hn M₀)

/-- At every round `p < bisectRounds n M₀` (`0 < n`), the interval width `M₀ / 2 ^ p` is at least
`1 / n`. -/
theorem one_div_le_div_two_pow_of_lt_bisectRounds {n : ℕ} (hn : 0 < n) {M₀ : ℝ} {p : ℕ}
    (hp : p < bisectRounds n M₀) :
    1 / (n : ℝ) ≤ M₀ / (2 : ℝ) ^ p := by
  rw [bisectRounds_def, dite_eq_left_of_eq_true (eq_true hn)] at hp
  exact not_lt.mp (@Nat.find_min _ (Classical.decPred _) (exists_div_two_pow_lt_one_div hn M₀) p hp)

/-- For `0 < n`, `bisectRounds n M₀ = 0` holds if and only if `M₀ < 1 / n`. -/
theorem bisectRounds_eq_zero_iff {n : ℕ} (hn : 0 < n) {M₀ : ℝ} :
    bisectRounds n M₀ = 0 ↔ M₀ < 1 / (n : ℝ) := by
  refine ⟨fun h0 ↦ ?_, fun hlt ↦ ?_⟩
  · have h := div_two_pow_bisectRounds_lt hn M₀
    rwa [h0, pow_zero, div_one] at h
  · rw [bisectRounds_def, dite_eq_left_of_eq_true (eq_true hn), Nat.le_zero.symm]
    exact @Nat.find_min' _ (Classical.decPred _) (exists_div_two_pow_lt_one_div hn M₀) 0
      (by simpa using hlt)

/-- For `0 < n`, `0 < bisectRounds n M₀` holds if and only if `1 / n ≤ M₀`. -/
theorem bisectRounds_pos_iff {n : ℕ} (hn : 0 < n) {M₀ : ℝ} :
    0 < bisectRounds n M₀ ↔ 1 / (n : ℝ) ≤ M₀ := by
  rw [Nat.pos_iff_ne_zero, ne_eq, bisectRounds_eq_zero_iff hn, not_lt]

/-- Finite set of all dyadic midpoint thresholds `(2 * a + 1) / 2 ^ (p + 1) * M₀` with
`p < bisectRounds n M₀` and `a < 2 ^ p` reachable during a `bisectRounds n M₀`-step midpoint
bisection of `[0, M₀]`. -/
noncomputable def bisectQuerySet (n : ℕ) (M₀ : ℝ) : Finset ℝ :=
  @Finset.biUnion ℕ ℝ (Classical.decEq ℝ) (Finset.range (bisectRounds n M₀)) fun p ↦
    @Finset.image ℕ ℝ (Classical.decEq ℝ)
      (fun a ↦ (2 * (a : ℝ) + 1) / (2 : ℝ) ^ (p + 1) * M₀) (Finset.range (2 ^ p))

/-- Definitional formula for `bisectQuerySet`. -/
theorem bisectQuerySet_def (n : ℕ) (M₀ : ℝ) :
    bisectQuerySet n M₀ =
      @Finset.biUnion ℕ ℝ (Classical.decEq ℝ) (Finset.range (bisectRounds n M₀)) fun p ↦
        @Finset.image ℕ ℝ (Classical.decEq ℝ)
          (fun a ↦ (2 * (a : ℝ) + 1) / (2 : ℝ) ^ (p + 1) * M₀)
          (Finset.range (2 ^ p)) := by rfl

@[simp, grind =] theorem mem_bisectQuerySet_iff {n : ℕ} {M₀ k : ℝ} :
    k ∈ bisectQuerySet n M₀ ↔
      ∃ p : ℕ, p < bisectRounds n M₀ ∧ ∃ a : ℕ, a < 2 ^ p ∧
        (2 * (a : ℝ) + 1) / (2 : ℝ) ^ (p + 1) * M₀ = k := by
  rw [bisectQuerySet_def, @Finset.mem_biUnion]
  simp [Finset.mem_range, @Finset.mem_image]

/-- When `0 < n`, every midpoint query `k ∈ bisectQuerySet n M₀` satisfies `0 < M₀`, `0 < k`, and
`k < M₀`. -/
theorem pos_and_lt_of_mem_bisectQuerySet {n : ℕ} (hn : 0 < n) {M₀ k : ℝ}
    (hk : k ∈ bisectQuerySet n M₀) :
    0 < M₀ ∧ 0 < k ∧ k < M₀ := by
  obtain ⟨p, hp, a, ha, rfl⟩ := mem_bisectQuerySet_iff.mp hk
  have hp0 : 0 < bisectRounds n M₀ := Nat.zero_le p |>.trans_lt hp
  have h1n_pos : (0 : ℝ) < 1 / (n : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hn)
  have hM₀_pos : 0 < M₀ := h1n_pos.trans_le ((bisectRounds_pos_iff hn).mp hp0)
  have hnum_pos : (0 : ℝ) < 2 * (a : ℝ) + 1 := by positivity
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (p + 1) := by positivity
  have ha_lt : 2 * a + 1 < 2 ^ (p + 1) := by rw [pow_succ']; omega
  have hnum_lt : 2 * (a : ℝ) + 1 < (2 : ℝ) ^ (p + 1) := by exact_mod_cast ha_lt
  have hfrac_lt : (2 * (a : ℝ) + 1) / (2 : ℝ) ^ (p + 1) < 1 := (div_lt_one hden_pos).mpr hnum_lt
  exact ⟨hM₀_pos, mul_pos (div_pos hnum_pos hden_pos) hM₀_pos,
    (mul_lt_mul_of_pos_right hfrac_lt hM₀_pos).trans_eq (one_mul M₀)⟩

/-- Along any midpoint bisection sequence `(lo p, hi p)` initialized at `(0, M₀)` where each step
`p < m` sets `k = (hi p + lo p) / 2` and updates either `(lo p, k)` or `(k, hi p)`, the width at
step `p ≤ m` equals `M₀ / 2 ^ p`, `(lo p, hi p)` is a dyadic subinterval of `[0, M₀]`, and when
`m ≤ bisectRounds n M₀`, every midpoint `(hi p + lo p) / 2` (`p < m`) belongs to
`bisectQuerySet n M₀`. -/
theorem midpoint_bisect_sub_eq_and_mem_bisectQuerySet {n m : ℕ} {M₀ : ℝ} {lo hi : ℕ → ℝ}
    (hlo0 : lo 0 = 0) (hhi0 : hi 0 = M₀)
    (hstep : ∀ p < m,
      let k := (hi p + lo p) / 2
      (lo (p + 1) = lo p ∧ hi (p + 1) = k) ∨ (lo (p + 1) = k ∧ hi (p + 1) = hi p)) :
    (∀ p ≤ m, hi p - lo p = M₀ / (2 : ℝ) ^ p ∧
      ∃ a : ℕ, a < 2 ^ p ∧ lo p = (a : ℝ) / (2 : ℝ) ^ p * M₀ ∧
        hi p = ((a : ℝ) + 1) / (2 : ℝ) ^ p * M₀) ∧
    (m ≤ bisectRounds n M₀ →
      ∀ p < m, (hi p + lo p) / 2 ∈ bisectQuerySet n M₀) := by
  have hinv : ∀ p ≤ m, ∃ a : ℕ, a < 2 ^ p ∧ lo p = (a : ℝ) / (2 : ℝ) ^ p * M₀ ∧
      hi p = ((a : ℝ) + 1) / (2 : ℝ) ^ p * M₀ := by
    intro p hp
    induction p with
    | zero =>
      exact ⟨0, by decide, by simp [hlo0], by simp [hhi0]⟩
    | succ p ih =>
      obtain ⟨a, ha, hlop, hhip⟩ := ih (Nat.le_of_succ_le hp)
      have hp_lt : p < m := Nat.lt_of_succ_le hp
      have hmid : (hi p + lo p) / 2 = (2 * (a : ℝ) + 1) / (2 : ℝ) ^ (p + 1) * M₀ := by
        rw [hlop, hhip, pow_succ]; ring
      rcases hstep p hp_lt with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨2 * a, by rw [pow_succ']; omega, ?_, ?_⟩
        · rw [h1, hlop, Nat.cast_mul, Nat.cast_ofNat, pow_succ]; ring
        · rw [h2, hmid, Nat.cast_mul, Nat.cast_ofNat]
      · refine ⟨2 * a + 1, by rw [pow_succ']; omega, ?_, ?_⟩
        · rw [h1, hmid, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        · rw [h2, hhip, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, pow_succ]; ring
  refine ⟨fun p hp ↦ ?_, fun hm p hp ↦ ?_⟩
  · obtain ⟨a, ha, hlop, hhip⟩ := hinv p hp
    refine ⟨?_, a, ha, hlop, hhip⟩
    rw [hlop, hhip]; ring
  · obtain ⟨a, ha, hlop, hhip⟩ := hinv p hp.le
    rw [mem_bisectQuerySet_iff]
    refine ⟨p, hp.trans_le hm, a, ha, ?_⟩
    rw [hlop, hhip, pow_succ]; ring

/-- Finite set of triples `(k, S, j)` with `k ∈ bisectQuerySet n (worstCaseObj hn f Finset.univ)`
and strictly positive marginal return `0 < marginalReturn (avgTruncSetFn f k) j S`. -/
noncomputable def bisectPosGainTriples {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
    (hn : 0 < n) (f : Fin n → Finset E → ℝ) : Finset (ℝ × Finset E × E) :=
  ((bisectQuerySet n (worstCaseObj hn f Finset.univ) ×ˢ
      ((Finset.univ : Finset E).powerset ×ˢ (Finset.univ : Finset E)))).filter
    fun q ↦ 0 < marginalReturn (avgTruncSetFn f q.1) q.2.2 q.2.1

/-- Definitional formula for `bisectPosGainTriples`. -/
theorem bisectPosGainTriples_def {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
    (hn : 0 < n) (f : Fin n → Finset E → ℝ) :
    bisectPosGainTriples hn f =
      ((bisectQuerySet n (worstCaseObj hn f Finset.univ) ×ˢ
          ((Finset.univ : Finset E).powerset ×ˢ (Finset.univ : Finset E)))).filter
        fun q ↦ 0 < marginalReturn (avgTruncSetFn f q.1) q.2.2 q.2.1 := by rfl

@[simp, grind =] theorem mem_bisectPosGainTriples_iff {E : Type*} [Fintype E] [DecidableEq E]
    {n : ℕ} {hn : 0 < n} {f : Fin n → Finset E → ℝ} {q : ℝ × Finset E × E} :
    q ∈ bisectPosGainTriples hn f ↔
      q.1 ∈ bisectQuerySet n (worstCaseObj hn f Finset.univ) ∧
        0 < marginalReturn (avgTruncSetFn f q.1) q.2.2 q.2.1 := by
  rw [bisectPosGainTriples_def, Finset.mem_filter, Finset.mem_product, Finset.mem_product]
  exact ⟨fun ⟨⟨hk, _, _⟩, hpos⟩ ↦ ⟨hk, hpos⟩,
    fun ⟨hk, hpos⟩ ↦ ⟨⟨hk, Finset.mem_powerset.mpr (Finset.subset_univ _), Finset.mem_univ _⟩,
      hpos⟩⟩

/-- Minimum strictly positive marginal return of `avgTruncSetFn f k` across all midpoint thresholds
`k ∈ bisectQuerySet n (worstCaseObj hn f Finset.univ)`, subsets `S ⊆ E`, and elements `j : E`
(defaulting to `1` if no such triple exists). -/
noncomputable def bisectMinPosGain {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
    (hn : 0 < n) (f : Fin n → Finset E → ℝ) : ℝ :=
  if h : (bisectPosGainTriples hn f).Nonempty then
    (bisectPosGainTriples hn f).inf' h
      (fun q ↦ marginalReturn (avgTruncSetFn f q.1) q.2.2 q.2.1)
  else 1

/-- Definitional formula for `bisectMinPosGain`. -/
theorem bisectMinPosGain_def {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
    (hn : 0 < n) (f : Fin n → Finset E → ℝ) :
    bisectMinPosGain hn f =
      if h : (bisectPosGainTriples hn f).Nonempty then
        (bisectPosGainTriples hn f).inf' h
          (fun q ↦ marginalReturn (avgTruncSetFn f q.1) q.2.2 q.2.1)
      else 1 := by rfl

/-- `bisectMinPosGain hn f` is strictly positive for all inputs. -/
theorem bisectMinPosGain_pos {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
    (hn : 0 < n) (f : Fin n → Finset E → ℝ) :
    0 < bisectMinPosGain hn f := by
  rw [bisectMinPosGain_def]
  split_ifs with h
  · exact (Finset.lt_inf'_iff h).mpr fun q hq ↦ (mem_bisectPosGainTriples_iff.mp hq).2
  · exact zero_lt_one

/-- Every strictly positive marginal return of `avgTruncSetFn f k` at a reachable midpoint
`k ∈ bisectQuerySet n (worstCaseObj hn f Finset.univ)` is at least `bisectMinPosGain hn f`. -/
theorem bisectMinPosGain_le_marginalReturn {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
    (hn : 0 < n) {f : Fin n → Finset E → ℝ} {k : ℝ}
    (hk : k ∈ bisectQuerySet n (worstCaseObj hn f Finset.univ)) (S : Finset E) (j : E)
    (hpos : 0 < marginalReturn (avgTruncSetFn f k) j S) :
    bisectMinPosGain hn f ≤ marginalReturn (avgTruncSetFn f k) j S := by
  have hmem : (k, S, j) ∈ bisectPosGainTriples hn f :=
    mem_bisectPosGainTriples_iff.mpr ⟨hk, hpos⟩
  have hne : (bisectPosGainTriples hn f).Nonempty := ⟨(k, S, j), hmem⟩
  rw [bisectMinPosGain_def, dite_eq_left_of_eq_true (eq_true hne)]
  exact Finset.inf'_le (fun q : ℝ × Finset E × E ↦
    marginalReturn (avgTruncSetFn f q.1) q.2.2 q.2.1) hmem

/-- Along any DRG trajectory on `avgTruncSetFn f k` at a reachable midpoint
`k ∈ bisectQuerySet n (worstCaseObj hn f Finset.univ)` with `0 < drgSteps`, `bisectMinPosGain hn f`
bounds `drgMinPosGain` from below. -/
theorem bisectMinPosGain_le_drgMinPosGain {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
    (hn : 0 < n) {f : Fin n → Finset E → ℝ} (hf : ∀ i, IsWeakSubmodular (f i))
    {c : E → ℝ} {k : ℝ} (hk : k ∈ bisectQuerySet n (worstCaseObj hn f Finset.univ))
    {R : ℕ → Finset E} (hL : 0 < drgSteps (avgTruncSetFn f k) c k R) :
    bisectMinPosGain hn f ≤ drgMinPosGain (avgTruncSetFn f k) c k R := by
  have hk_lt := (pos_and_lt_of_mem_bisectQuerySet hn hk).2.2
  have hk_univ : k ≤ avgTruncSetFn f k Finset.univ :=
    (k_le_avgTruncSetFn_iff_le_worstCaseObj hn).mpr hk_lt.le
  exact le_drgMinPosGain (isWeakSubmodular_avgTruncSetFn hf k) hk_univ hL
    fun _ _ j hpos ↦ bisectMinPosGain_le_marginalReturn hn hk _ j hpos

/-- Whenever `0 < bisectRounds n (worstCaseObj hn f Finset.univ)` and the objectives are normalized
and weak submodular, `bisectPosGainTriples hn f` is nonempty. -/
theorem bisectPosGainTriples_nonempty_of_pos_bisectRounds {E : Type*} [Fintype E] [DecidableEq E]
    {n : ℕ} (hn : 0 < n) {f : Fin n → Finset E → ℝ} (hf : ∀ i, IsWeakSubmodular (f i))
    (hf0 : ∀ i, f i ∅ = 0)
    (hP : 0 < bisectRounds n (worstCaseObj hn f Finset.univ)) :
    (bisectPosGainTriples hn f).Nonempty := by
  let M₀ := worstCaseObj hn f Finset.univ
  let k₀ := M₀ / 2
  have hk₀_mem : k₀ ∈ bisectQuerySet n M₀ := by
    rw [mem_bisectQuerySet_iff]
    refine ⟨0, hP, 0, by decide, ?_⟩
    dsimp only [k₀]; ring
  obtain ⟨_, hk₀_pos, hk₀_lt⟩ := pos_and_lt_of_mem_bisectQuerySet hn hk₀_mem
  let g := avgTruncSetFn f k₀
  have hg : IsWeakSubmodular g := isWeakSubmodular_avgTruncSetFn hf k₀
  have hg0 : g ∅ = 0 := avgTruncSetFn_empty hf0 hk₀_pos.le
  have hg_univ : k₀ ≤ g Finset.univ :=
    (k_le_avgTruncSetFn_iff_le_worstCaseObj hn).mpr hk₀_lt.le
  have hex : ∃ j : E, 0 < marginalReturn g j ∅ := by
    by_contra! hall0
    have hsum : ∑ j : E, g {j} ≤ 0 := Finset.sum_nonpos fun j _ ↦ by
      simpa [marginalReturn_empty_of_map_empty hg0] using hall0 j
    linarith [hg_univ, (hg.le_weakSubmodularityConst_mul_sum_singleton hg0 Finset.univ).trans
      (mul_nonpos_of_nonneg_of_nonpos (weakSubmodularityConst_nonneg g) hsum)]
  obtain ⟨j, hj⟩ := hex
  exact ⟨(k₀, ∅, j), mem_bisectPosGainTriples_iff.mpr ⟨hk₀_mem, hj⟩⟩

/-- **Grid lower bound on `bisectMinPosGain`**: if `0 < γ`, every `f i S` and every reachable
midpoint `k ∈ bisectQuerySet n (worstCaseObj hn f Finset.univ)` is an integer multiple of `γ`, and
either `bisectPosGainTriples hn f` is nonempty or `γ ≤ n`, then
`γ / n ≤ bisectMinPosGain hn f`. -/
theorem div_le_bisectMinPosGain_of_grid {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
    (hn : 0 < n) {f : Fin n → Finset E → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hf_grid : ∀ (i : Fin n) (S : Finset E), ∃ z : ℤ, f i S = (z : ℝ) * γ)
    (hk_grid : ∀ k ∈ bisectQuerySet n (worstCaseObj hn f Finset.univ),
      ∃ z : ℤ, k = (z : ℝ) * γ)
    (hne_or : (bisectPosGainTriples hn f).Nonempty ∨ γ ≤ (n : ℝ)) :
    γ / (n : ℝ) ≤ bisectMinPosGain hn f := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [bisectMinPosGain_def]
  split_ifs with hne
  · refine Finset.le_inf' hne _ fun q hq ↦ ?_
    obtain ⟨hk_mem, hpos⟩ := mem_bisectPosGainTriples_iff.mp hq
    obtain ⟨zk, hzk⟩ := hk_grid q.1 hk_mem
    have hsum_grid : ∀ T : Finset E,
        ∃ Z : ℤ, ∑ i : Fin n, min (f i T) q.1 = (Z : ℝ) * γ := fun T ↦ by
      have hterm : ∀ i : Fin n, ∃ z : ℤ, min (f i T) q.1 = (z : ℝ) * γ := fun i ↦ by
        obtain ⟨zi, hzi⟩ := hf_grid i T
        refine ⟨min zi zk, ?_⟩
        rw [hzi, hzk, Int.cast_min]
        rcases le_total (zi : ℝ) (zk : ℝ) with hle | hle
        · rw [min_eq_left hle, min_eq_left (mul_le_mul_of_nonneg_right hle hγ.le)]
        · rw [min_eq_right hle, min_eq_right (mul_le_mul_of_nonneg_right hle hγ.le)]
      choose z hz using hterm
      exact ⟨∑ i : Fin n, z i, by simp [hz, ← Finset.sum_mul]⟩
    obtain ⟨Z₁, hZ₁⟩ := hsum_grid (insert q.2.2 q.2.1)
    obtain ⟨Z₂, hZ₂⟩ := hsum_grid q.2.1
    have hmrg : marginalReturn (avgTruncSetFn f q.1) q.2.2 q.2.1 =
        ((Z₁ - Z₂ : ℤ) : ℝ) * (γ / (n : ℝ)) := by
      rw [marginalReturn_def, avgTruncSetFn_apply, avgTruncSetFn_apply, hZ₁, hZ₂, Int.cast_sub]
      ring
    rw [hmrg] at hpos ⊢
    have hZ_pos : (0 : ℝ) < ((Z₁ - Z₂ : ℤ) : ℝ) :=
      pos_of_mul_pos_left hpos (div_pos hγ hn_pos).le
    have hZ_ge1 : (1 : ℝ) ≤ ((Z₁ - Z₂ : ℤ) : ℝ) := by
      have hz1 : (1 : ℤ) ≤ Z₁ - Z₂ := Int.lt_iff_add_one_le.mp (Int.cast_pos.mp hZ_pos)
      exact_mod_cast hz1
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hZ_ge1 (div_pos hγ hn_pos).le
  · rcases hne_or with h | hγn
    · exact absurd h hne
    · exact (div_le_one hn_pos).mpr hγn

end MidpointBisection

section MaxObjWsc

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Canonical a priori weak-submodularity upper bound `max 1 (max_i w_{f^i})` across a nonempty
finite family of `n` set functions (`0 < n`). -/
noncomputable def maxObjWsc {n : ℕ} (hn : 0 < n) (f : Fin n → Finset E → ℝ) : ℝ :=
  max 1 (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
    (fun i ↦ weakSubmodularityConst (f i)))

/-- Definitional formula for `maxObjWsc`. -/
theorem maxObjWsc_def {n : ℕ} (hn : 0 < n) (f : Fin n → Finset E → ℝ) :
    maxObjWsc hn f = max 1 (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
      (fun i ↦ weakSubmodularityConst (f i))) := by rfl

/-- `maxObjWsc hn f` is always at least `1`. -/
theorem one_le_maxObjWsc {n : ℕ} (hn : 0 < n) (f : Fin n → Finset E → ℝ) :
    1 ≤ maxObjWsc hn f :=
  le_max_left _ _

/-- Every objective `f i` has `weakSubmodularityConst (f i) ≤ maxObjWsc hn f`. -/
theorem weakSubmodularityConst_le_maxObjWsc {n : ℕ} (hn : 0 < n) (f : Fin n → Finset E → ℝ)
    (i : Fin n) :
    weakSubmodularityConst (f i) ≤ maxObjWsc hn f :=
  (Finset.le_sup' (fun j ↦ weakSubmodularityConst (f j)) (Finset.mem_univ i)).trans
    (le_max_right _ _)

end MaxObjWsc


end Papers.arxiv_2404_03740

end
