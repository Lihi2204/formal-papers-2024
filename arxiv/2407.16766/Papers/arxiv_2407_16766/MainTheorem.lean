module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Carles Cardó, "A note on the probability of a groupoid having deficient sets", arXiv:2407.16766
(v1, 2024-07-23), https://arxiv.org/abs/2407.16766v1. Original paper copyright (c) 2024 Carles
Cardó,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/


public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2407_16766.ConfigAsymptotics
public import Papers.arxiv_2407_16766.Observations

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Theorem 2.11: Exact Asymptotic Probability of Having a Deficient 2-Element Set

Formalizes Theorem 2.11 (`\label{TheoremProb}`, lines 274--312) of
`anotedef.tex` (`arXiv:2407.16766v1`, 2024-07-23).

## Main declarations

- `Papers.arxiv_2407_16766.intersectionTerm`,
  `Papers.arxiv_2407_16766.bonferroni_even_le`,
  `Papers.arxiv_2407_16766.bonferroni_le_odd`,
  `Papers.arxiv_2407_16766.bonferroni_proper_even_le`,
  `Papers.arxiv_2407_16766.bonferroni_proper_le_odd`,
  `Papers.arxiv_2407_16766.bonferroni_paper_proper_counterexample`,
  `Papers.arxiv_2407_16766.bonferroni_paper_deficient_counterexample`:
  finite Bonferroni inequalities on uniform finite probability spaces, specialization to proper
  deficient 2-element subsets, and explicit `n = 4, K = 1` counterexamples to the reversed
  inequality directions printed in the source.
- `Papers.arxiv_2407_16766.one_sub_sum_neg_div_factorial_tendsto`,
  `Papers.arxiv_2407_16766.one_sub_exp_neg_seven_div_two_eq`,
  `Papers.arxiv_2407_16766.one_sub_exp_neg_half_eq`,
  `Papers.arxiv_2407_16766.one_sub_inv_sqrt_exp_one_mem_Ioo`,
  `Papers.arxiv_2407_16766.one_sub_inv_sqrt_exp_seven_mem_Ioo`:
  exponential alternating partial-sum limits and numerical enclosures
  $1 - \frac{1}{\sqrt{e^7}} \in (0.9698, 0.9699)$ and
  $1 - \frac{1}{\sqrt{e}} \in (0.3934, 0.3935)$.
- `Papers.arxiv_2407_16766.tendsto_probReal_exists_proper_two`,
  `Papers.arxiv_2407_16766.theorem_prob_exists_deficient_two`,
  `Papers.arxiv_2407_16766.tendsto_probReal_countDeficientTwo_pos`:
  asymptotic limit $\lim_{n \to \infty} \Pr(X_n \ge 1) = 1 - \frac{1}{\sqrt{e^7}}$ under standard
  Lean axioms.

## Source correspondence

Source file: `anotedef.tex` (`arXiv:2407.16766v1`):
- Section 2, Theorem 2.11 (`\label{TheoremProb}`, lines 274--312): `bonferroni_even_le`,
  `bonferroni_le_odd`, `bonferroni_proper_even_le`, `bonferroni_proper_le_odd`,
  `bonferroni_paper_proper_counterexample`, `bonferroni_paper_deficient_counterexample`,
  `one_sub_exp_neg_seven_div_two_eq`, `one_sub_inv_sqrt_exp_seven_mem_Ioo`,
  `tendsto_probReal_exists_proper_two`, `theorem_prob_exists_deficient_two`,
  `tendsto_probReal_countDeficientTwo_pos`.
- Section 2, line 315: `one_sub_exp_neg_half_eq`, `one_sub_inv_sqrt_exp_one_mem_Ioo`.

## Formalization Notes

In `anotedef.tex` (`arXiv:2407.16766v1`, lines 280--282), the
Bonferroni partial-sum inequalities print the odd partial sum $\sum_{k=1}^{2K-1}$ as a lower bound
and the even partial sum $\sum_{k=1}^{2K}$ as an upper bound; for $(-1)^{k+1}$, the odd partial sum
is an upper bound (`bonferroni_le_odd`, `bonferroni_proper_le_odd`) and the even partial sum is a
lower bound (`bonferroni_even_le`, `bonferroni_proper_even_le`). Both printed reversed directions
fail strictly at `n = 4, K = 1` (`bonferroni_paper_proper_counterexample` and
`bonferroni_paper_deficient_counterexample`), while both repaired partial sums converge to
$1 - e^{-7/2}$, so the squeeze argument and Theorem 2.11 hold verbatim.
-/

@[expose] public section

namespace Papers.arxiv_2407_16766

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators Nat

private lemma tendsto_finset_sum_real {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds (x := (0 : ℝ))
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-! ### Finite inclusion-exclusion and Bonferroni inequalities -/

section Bonferroni

/-- The $k$-th intersection sum
$\sum_{J \in \binom{s}{k}} \mu_{\mathrm{unif}}(\bigcap_{i \in J} E_i)$
for a finite indexed family of events $E : \iota \to \mathrm{Set}\ \Omega$ on a finite space
`Ω`. -/
noncomputable def intersectionTerm {ι Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] (s : Finset ι) (E : ι → Set Ω) (k : ℕ) : ℝ :=
  ∑ J ∈ s.powersetCard k,
    (Measure.uniformOfFinset (Finset.univ : Finset Ω)).real (⋂ i ∈ J, E i)

/-- Unfolding identity for `intersectionTerm`. -/
theorem intersectionTerm_def {ι Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] (s : Finset ι) (E : ι → Set Ω) (k : ℕ) :
    intersectionTerm s E k =
      ∑ J ∈ s.powersetCard k,
        (Measure.uniformOfFinset (Finset.univ : Finset Ω)).real (⋂ i ∈ J, E i) :=
  rfl

/-- Telescoping binomial identity for alternating partial sums:
for `1 ≤ m` and `1 ≤ M`,
$\sum_{k=1}^{M} (-1)^{k+1} \binom{m}{k} = 1 + (-1)^{M+1} \binom{m-1}{M}$. -/
theorem alternatingChoose_eq {m M : ℕ} (hm : 1 ≤ m) (hM : 1 ≤ M) :
    ∑ k ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (k + 1) * (m.choose k : ℝ) =
      1 + (-1 : ℝ) ^ (M + 1) * ((m - 1).choose M : ℝ) := by
  induction M, hM using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.reduceAdd, even_two, Even.neg_pow,
      one_pow, one_mul, Nat.choose_one_right]
    rw [Nat.cast_sub hm, Nat.cast_one]
    ring
  | succ M hM ih =>
    have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : M + 1 ∉ Finset.Icc 1 M := by simp
    rw [hIcc, Finset.sum_insert hnot, ih]
    have hm' : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
    have hch : (m.choose (M + 1) : ℝ) =
        ((m - 1).choose M : ℝ) + ((m - 1).choose (M + 1) : ℝ) := by
      conv_lhs => rw [hm']
      rw [Nat.choose_succ_succ, Nat.cast_add]
    rw [hch, show M + 1 + 1 = (M + 1) + 1 by rfl, pow_succ]
    ring

private lemma intersectionTerm_eq_choose_sum_div {ι Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (s : Finset ι) (E : ι → Set Ω) [∀ ω, DecidablePred (fun i ↦ ω ∈ E i)] (k : ℕ) :
    intersectionTerm s E k =
      (∑ ω : Ω, (((s.filter (fun i ↦ ω ∈ E i)).card.choose k : ℕ) : ℝ)) /
        (Fintype.card Ω : ℝ) := by
  classical
  let μ := Measure.uniformOfFinset (Finset.univ : Finset Ω)
  rw [intersectionTerm_def]
  have hmeas : ∀ J ∈ s.powersetCard k,
      μ.real (⋂ i ∈ J, E i) =
        (∑ ω : Ω, if ω ∈ ⋂ i ∈ J, E i then (1 : ℝ) else 0) / (Fintype.card Ω : ℝ) := by
    intro J _
    rw [Measure.real, Measure.uniformOfFinset_apply]
    have hcard : ((Finset.univ.filter (· ∈ ⋂ i ∈ J, E i)).card : ℝ) =
        ∑ ω : Ω, if ω ∈ ⋂ i ∈ J, E i then (1 : ℝ) else 0 := by
      rw [Finset.card_filter, Nat.cast_sum]
      simp
    rw [Finset.card_univ, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      hcard]
  rw [Finset.sum_congr rfl hmeas, ← Finset.sum_div, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have heq : ∑ J ∈ s.powersetCard k, (if ω ∈ ⋂ i ∈ J, E i then (1 : ℝ) else 0) =
      (((s.powersetCard k).filter (fun J ↦ ω ∈ ⋂ i ∈ J, E i)).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    simp
  have hfilt : (s.powersetCard k).filter (fun J ↦ ω ∈ ⋂ i ∈ J, E i) =
      (s.filter (fun i ↦ ω ∈ E i)).powersetCard k := by
    ext J
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Set.mem_iInter]
    constructor
    · rintro ⟨⟨hJs, hJk⟩, hω⟩
      exact ⟨fun i hi ↦ Finset.mem_filter.mpr ⟨hJs hi, hω i hi⟩, hJk⟩
    · rintro ⟨hJI, hJk⟩
      exact ⟨⟨fun i hi ↦ (Finset.mem_filter.mp (hJI hi)).1, hJk⟩,
        fun i hi ↦ (Finset.mem_filter.mp (hJI hi)).2⟩
  rw [heq, hfilt, Finset.card_powersetCard]

private lemma uniformReal_iUnion_eq_sum_div {ι Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (s : Finset ι) (E : ι → Set Ω)
    [∀ ω, Decidable (ω ∈ ⋃ i ∈ s, E i)] :
    (Measure.uniformOfFinset (Finset.univ : Finset Ω)).real (⋃ i ∈ s, E i) =
      (∑ ω : Ω, if ω ∈ ⋃ i ∈ s, E i then (1 : ℝ) else 0) / (Fintype.card Ω : ℝ) := by
  rw [Measure.real, Measure.uniformOfFinset_apply, Finset.card_univ, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  congr 1
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  split_ifs <;> simp_all

private lemma bonferroni_sum_eq_zero_of_empty {ι Ω : Type*} (s : Finset ι) (E : ι → Set Ω)
    (ω : Ω) (M : ℕ) [DecidablePred (fun i ↦ ω ∈ E i)]
    (h0 : (s.filter (fun i ↦ ω ∈ E i)).card = 0) :
    ω ∉ ⋃ i ∈ s, E i ∧
      ∑ k ∈ Finset.Icc 1 M,
        (-1 : ℝ) ^ (k + 1) * (((s.filter (fun i ↦ ω ∈ E i)).card.choose k : ℕ) : ℝ) = 0 := by
  constructor
  · simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
    intro i his hiE
    have hne : (s.filter (fun j ↦ ω ∈ E j)).card ≠ 0 :=
      Finset.card_ne_zero.mpr ⟨i, Finset.mem_filter.mpr ⟨his, hiE⟩⟩
    omega
  · refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [h0, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]

private lemma bonferroni_mem_iUnion_of_card_pos {ι Ω : Type*} (s : Finset ι) (E : ι → Set Ω)
    (ω : Ω) [DecidablePred (fun i ↦ ω ∈ E i)]
    (hpos : 0 < (s.filter (fun i ↦ ω ∈ E i)).card) :
    ω ∈ ⋃ i ∈ s, E i := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  obtain ⟨his, hiE⟩ := Finset.mem_filter.mp hi
  exact Set.mem_biUnion his hiE

private lemma bonferroni_even_pointwise {ι Ω : Type*} (s : Finset ι) (E : ι → Set Ω)
    (K : ℕ) (ω : Ω) [DecidablePred (fun i ↦ ω ∈ E i)] [Decidable (ω ∈ ⋃ i ∈ s, E i)] :
    ∑ k ∈ Finset.Icc 1 (2 * K),
        (-1 : ℝ) ^ (k + 1) * (((s.filter (fun i ↦ ω ∈ E i)).card.choose k : ℕ) : ℝ) ≤
      if ω ∈ ⋃ i ∈ s, E i then 1 else 0 := by
  rcases Nat.eq_zero_or_pos (s.filter (fun i ↦ ω ∈ E i)).card with h0 | hpos
  · obtain ⟨hnot, hsum⟩ := bonferroni_sum_eq_zero_of_empty s E ω (2 * K) h0
    simp only [hnot, hsum, ↓reduceIte, le_refl]
  · simp only [bonferroni_mem_iUnion_of_card_pos s E ω hpos, ↓reduceIte]
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp
    · rw [alternatingChoose_eq hpos (by omega), Odd.neg_one_pow ⟨K, rfl⟩]
      have hnonneg :
          (0 : ℝ) ≤ (((s.filter (fun i ↦ ω ∈ E i)).card - 1).choose (2 * K) : ℝ) :=
        Nat.cast_nonneg _
      linarith

private lemma bonferroni_odd_pointwise {ι Ω : Type*} (s : Finset ι) (E : ι → Set Ω)
    {K : ℕ} (hK : 1 ≤ K) (ω : Ω) [DecidablePred (fun i ↦ ω ∈ E i)]
    [Decidable (ω ∈ ⋃ i ∈ s, E i)] :
    (if ω ∈ ⋃ i ∈ s, E i then (1 : ℝ) else 0) ≤
      ∑ k ∈ Finset.Icc 1 (2 * K - 1),
        (-1 : ℝ) ^ (k + 1) * (((s.filter (fun i ↦ ω ∈ E i)).card.choose k : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos (s.filter (fun i ↦ ω ∈ E i)).card with h0 | hpos
  · obtain ⟨hnot, hsum⟩ := bonferroni_sum_eq_zero_of_empty s E ω (2 * K - 1) h0
    simp only [hnot, hsum, ↓reduceIte, le_refl]
  · simp only [bonferroni_mem_iUnion_of_card_pos s E ω hpos, ↓reduceIte]
    rw [alternatingChoose_eq hpos (by omega),
      show 2 * K - 1 + 1 = 2 * K by omega, Even.neg_one_pow ⟨K, by ring⟩]
    have hnonneg :
        (0 : ℝ) ≤ (((s.filter (fun i ↦ ω ∈ E i)).card - 1).choose (2 * K - 1) : ℝ) :=
      Nat.cast_nonneg _
    linarith

/-- Even-order Bonferroni lower bound: for any finite family of events `E` indexed by `s` on a
finite space `Ω` and any `K : ℕ`,
$\sum_{k=1}^{2K} (-1)^{k+1} S_k \le \mu_{\mathrm{unif}}(\bigcup_{i \in s} E_i)$. -/
theorem bonferroni_even_le {ι Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (s : Finset ι) (E : ι → Set Ω) (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 (2 * K), (-1 : ℝ) ^ (k + 1) * intersectionTerm s E k ≤
      (Measure.uniformOfFinset (Finset.univ : Finset Ω)).real (⋃ i ∈ s, E i) := by
  classical
  simp_rw [intersectionTerm_eq_choose_sum_div s E, mul_div_assoc', ← Finset.sum_div]
  rw [uniformReal_iUnion_eq_sum_div s E]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun ω _ ↦ bonferroni_even_pointwise s E K ω

/-- Odd-order Bonferroni upper bound: for any finite family of events `E` indexed by `s` on a
finite space `Ω` and any `K ≥ 1`,
$\mu_{\mathrm{unif}}(\bigcup_{i \in s} E_i) \le \sum_{k=1}^{2K-1} (-1)^{k+1} S_k$. -/
theorem bonferroni_le_odd {ι Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (s : Finset ι) (E : ι → Set Ω) {K : ℕ} (hK : 1 ≤ K) :
    (Measure.uniformOfFinset (Finset.univ : Finset Ω)).real (⋃ i ∈ s, E i) ≤
      ∑ k ∈ Finset.Icc 1 (2 * K - 1), (-1 : ℝ) ^ (k + 1) * intersectionTerm s E k := by
  classical
  simp_rw [intersectionTerm_eq_choose_sum_div s E, mul_div_assoc', ← Finset.sum_div]
  rw [uniformReal_iUnion_eq_sum_div s E]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun ω _ ↦ bonferroni_odd_pointwise s E hK ω

/-- Specialization of `bonferroni_even_le` to proper deficient 2-element subsets of `Fin n`. -/
theorem bonferroni_proper_even_le (K n : ℕ) :
    ∑ k ∈ Finset.Icc 1 (2 * K), (-1 : ℝ) ^ (k + 1) * intersectionSum k n ≤
      (uniformGroupoidMeasure n).real
        {op | ∃ X : Finset (Fin n), X.card = 2 ∧ ∃ t : Fin 7, HasProperType op X t} := by
  let s : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard 2
  let E : Finset (Fin n) → Set (Fin n → Fin n → Fin n) :=
    fun D ↦ {op | ∃ t : Fin 7, HasProperType op D t}
  have hunion : (⋃ D ∈ s, E D) =
      {op : Fin n → Fin n → Fin n |
        ∃ X : Finset (Fin n), X.card = 2 ∧ ∃ t : Fin 7, HasProperType op X t} := by
    ext op
    simp only [Set.mem_iUnion, exists_prop, s, E, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, Set.mem_ofPred_eq]
  have hterm : ∀ k : ℕ, intersectionTerm s E k = intersectionSum k n := by
    intro k
    rw [intersectionTerm_def, intersectionSum_def]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    congr 1
    ext op
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, E]
  have h := bonferroni_even_le s E K
  simp_rw [hterm, hunion] at h
  exact h

/-- Specialization of `bonferroni_le_odd` to proper deficient 2-element subsets of `Fin n`. -/
theorem bonferroni_proper_le_odd {K : ℕ} (hK : 1 ≤ K) (n : ℕ) :
    (uniformGroupoidMeasure n).real
        {op | ∃ X : Finset (Fin n), X.card = 2 ∧ ∃ t : Fin 7, HasProperType op X t} ≤
      ∑ k ∈ Finset.Icc 1 (2 * K - 1), (-1 : ℝ) ^ (k + 1) * intersectionSum k n := by
  let s : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard 2
  let E : Finset (Fin n) → Set (Fin n → Fin n → Fin n) :=
    fun D ↦ {op | ∃ t : Fin 7, HasProperType op D t}
  have hunion : (⋃ D ∈ s, E D) =
      {op : Fin n → Fin n → Fin n |
        ∃ X : Finset (Fin n), X.card = 2 ∧ ∃ t : Fin 7, HasProperType op X t} := by
    ext op
    simp only [Set.mem_iUnion, exists_prop, s, E, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, Set.mem_ofPred_eq]
  have hterm : ∀ k : ℕ, intersectionTerm s E k = intersectionSum k n := by
    intro k
    rw [intersectionTerm_def, intersectionSum_def]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    congr 1
    ext op
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, E]
  have h := bonferroni_le_odd s E hK
  simp_rw [hterm, hunion] at h
  exact h

private lemma bonferroni_even_one_lt_of_witness {ι Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (s : Finset ι) (E : ι → Set Ω) (ω₀ : Ω) (T : Finset ι)
    (hTcard : 3 ≤ T.card) (hTs : T ⊆ s) (hTE : ∀ i ∈ T, ω₀ ∈ E i) :
    ∑ k ∈ Finset.Icc 1 (2 * 1), (-1 : ℝ) ^ (k + 1) * intersectionTerm s E k <
      (Measure.uniformOfFinset (Finset.univ : Finset Ω)).real (⋃ i ∈ s, E i) := by
  classical
  have hw : 3 ≤ (s.filter (fun i ↦ ω₀ ∈ E i)).card :=
    hTcard.trans (Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr ⟨hTs hi, hTE i hi⟩)
  have hposΩ : (0 : ℝ) < (Fintype.card Ω : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨ω₀⟩)
  simp_rw [intersectionTerm_eq_choose_sum_div s E, mul_div_assoc', ← Finset.sum_div]
  rw [uniformReal_iUnion_eq_sum_div s E]
  refine div_lt_div_of_pos_right ?_ hposΩ
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_lt_sum (fun ω _ ↦ bonferroni_even_pointwise s E 1 ω)
    ⟨ω₀, Finset.mem_univ ω₀, ?_⟩
  have hpos : 0 < (s.filter (fun i ↦ ω₀ ∈ E i)).card := by omega
  simp only [bonferroni_mem_iUnion_of_card_pos s E ω₀ hpos, ↓reduceIte]
  rw [alternatingChoose_eq hpos (by omega)]
  have hpow : (-1 : ℝ) ^ (2 * 1 + 1) = -1 := by norm_num
  rw [hpow]
  have hch : 1 ≤ ((s.filter (fun i ↦ ω₀ ∈ E i)).card - 1).choose 2 := by
    simpa using Nat.choose_le_choose 2 (show 2 ≤ (s.filter (fun i ↦ ω₀ ∈ E i)).card - 1 by omega)
  have hchR : (1 : ℝ) ≤ (((s.filter (fun i ↦ ω₀ ∈ E i)).card - 1).choose (2 * 1) : ℝ) := by
    exact_mod_cast hch
  linarith

private lemma bonferroni_lt_odd_one_of_witness {ι Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (s : Finset ι) (E : ι → Set Ω) (ω₀ : Ω) (T : Finset ι)
    (hTcard : 2 ≤ T.card) (hTs : T ⊆ s) (hTE : ∀ i ∈ T, ω₀ ∈ E i) :
    (Measure.uniformOfFinset (Finset.univ : Finset Ω)).real (⋃ i ∈ s, E i) <
      ∑ k ∈ Finset.Icc 1 (2 * 1 - 1), (-1 : ℝ) ^ (k + 1) * intersectionTerm s E k := by
  classical
  have hw : 2 ≤ (s.filter (fun i ↦ ω₀ ∈ E i)).card :=
    hTcard.trans (Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr ⟨hTs hi, hTE i hi⟩)
  have hposΩ : (0 : ℝ) < (Fintype.card Ω : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨ω₀⟩)
  simp_rw [intersectionTerm_eq_choose_sum_div s E, mul_div_assoc', ← Finset.sum_div]
  rw [uniformReal_iUnion_eq_sum_div s E]
  refine div_lt_div_of_pos_right ?_ hposΩ
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_lt_sum (fun ω _ ↦ bonferroni_odd_pointwise s E le_rfl ω)
    ⟨ω₀, Finset.mem_univ ω₀, ?_⟩
  have hpos : 0 < (s.filter (fun i ↦ ω₀ ∈ E i)).card := by omega
  simp only [bonferroni_mem_iUnion_of_card_pos s E ω₀ hpos, ↓reduceIte]
  rw [alternatingChoose_eq hpos (by omega)]
  have hpow : (-1 : ℝ) ^ (2 * 1 - 1 + 1) = 1 := by norm_num
  rw [hpow]
  have hch : 1 ≤ ((s.filter (fun i ↦ ω₀ ∈ E i)).card - 1).choose 1 := by
    simpa using (show 1 ≤ (s.filter (fun i ↦ ω₀ ∈ E i)).card - 1 by omega)
  have hchR : (1 : ℝ) ≤ (((s.filter (fun i ↦ ω₀ ∈ E i)).card - 1).choose (2 * 1 - 1) : ℝ) := by
    exact_mod_cast hch
  linarith

private def bonferroniCounterOp (a b : Fin 4) : Fin 4 :=
  if a = 0 ∧ b = 0 then 0 else 1

private lemma bonferroniCounterOp_proper {j : Fin 4} (hj : 0 < j) :
    HasProperType bonferroniCounterOp ({0, j} : Finset (Fin 4)) 0 := by
  rw [hasProperType_iff]
  change HasTwoSetType bonferroniCounterOp {0, j} 1
  rw [hasTwoSetType_pair_iff _ hj, hasPairType_one_iff]
  refine ⟨0, 1, by decide, ?_, ?_, ?_, ?_⟩
  · simp [bonferroniCounterOp]
  · simp [bonferroniCounterOp, hj.ne']
  · simp [bonferroniCounterOp, hj.ne']
  · simp [bonferroniCounterOp, hj.ne']

private lemma bonferroniCounterOp_deficient {j : Fin 4} (hj : 0 < j) :
    IsDeficientOp bonferroniCounterOp ({0, j} : Finset (Fin 4)) := by
  rw [isDeficientOp_iff]
  have hsub : opImage bonferroniCounterOp ({0, j} : Finset (Fin 4)) ⊆ {0, 1} := by
    intro z hz
    rw [mem_opImage_iff] at hz
    rcases hz with ⟨a, _, b, _, rfl⟩
    by_cases h : a = 0 ∧ b = 0
    · simp [bonferroniCounterOp, h]
    · simp [bonferroniCounterOp, h]
  have hcard1 : (opImage bonferroniCounterOp ({0, j} : Finset (Fin 4))).card ≤ 2 :=
    (Finset.card_le_card hsub).trans (by decide)
  have hcard2 : ({0, j} : Finset (Fin 4)).card = 2 :=
    Finset.card_pair hj.ne
  omega

/-- Explicit finite-probability counterexample at `n = 4, K = 1` (satisfying `1 < 2 * 1 ≤
Nat.choose 4 2`) refuting the reversed Bonferroni inequality directions printed in `anotedef.tex`
(lines 280--282) for the proper deficient 2-set family (`intersectionSum`). -/
theorem bonferroni_paper_proper_counterexample :
    1 < 2 * 1 ∧ 2 * 1 ≤ Nat.choose 4 2 ∧
      ∑ k ∈ Finset.Icc 1 (2 * 1), (-1 : ℝ) ^ (k + 1) * intersectionSum k 4 <
        (uniformGroupoidMeasure 4).real
          {op | ∃ X : Finset (Fin 4), X.card = 2 ∧ ∃ t : Fin 7, HasProperType op X t} ∧
      (uniformGroupoidMeasure 4).real
          {op | ∃ X : Finset (Fin 4), X.card = 2 ∧ ∃ t : Fin 7, HasProperType op X t} <
        ∑ k ∈ Finset.Icc 1 (2 * 1 - 1), (-1 : ℝ) ^ (k + 1) * intersectionSum k 4 := by
  classical
  let s : Finset (Finset (Fin 4)) := (Finset.univ : Finset (Fin 4)).powersetCard 2
  let E : Finset (Fin 4) → Set (Fin 4 → Fin 4 → Fin 4) :=
    fun D ↦ {op | ∃ t : Fin 7, HasProperType op D t}
  let T : Finset (Finset (Fin 4)) := {({0, 1} : Finset (Fin 4)), {0, 2}, {0, 3}}
  have hunion : (⋃ D ∈ s, E D) =
      {op : Fin 4 → Fin 4 → Fin 4 |
        ∃ X : Finset (Fin 4), X.card = 2 ∧ ∃ t : Fin 7, HasProperType op X t} := by
    ext op
    simp only [Set.mem_iUnion, exists_prop, s, E, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, Set.mem_ofPred_eq]
  have hterm : ∀ k : ℕ, intersectionTerm s E k = intersectionSum k 4 := by
    intro k
    rw [intersectionTerm_def, intersectionSum_def]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    congr 1
    ext op
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, E]
  have hTcard : 3 ≤ T.card := by
    have hc : T.card = 3 := by decide
    omega
  have hTs : T ⊆ s := by
    intro D hD
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hD
    rcases hD with rfl | rfl | rfl <;>
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by decide⟩
  have hTE : ∀ D ∈ T, bonferroniCounterOp ∈ E D := by
    intro D hD
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hD
    rcases hD with rfl | rfl | rfl
    · exact ⟨0, bonferroniCounterOp_proper (by decide)⟩
    · exact ⟨0, bonferroniCounterOp_proper (by decide)⟩
    · exact ⟨0, bonferroniCounterOp_proper (by decide)⟩
  have hev := bonferroni_even_one_lt_of_witness s E bonferroniCounterOp T hTcard hTs hTE
  have hod := bonferroni_lt_odd_one_of_witness s E bonferroniCounterOp T (by omega) hTs hTE
  simp_rw [hterm, hunion] at hev hod
  exact ⟨by decide, by decide, hev, hod⟩

/-- Explicit finite-cardinality counterexample at `n = 4, K = 1` (satisfying `1 < 2 * 1 ≤
Nat.choose 4 2`) refuting both reversed Bonferroni inequalities printed in `anotedef.tex`
(`\label{TheoremProb}`, lines 277--282) for the literal 2-element deficient-set family
$\mathcal{G}_D^n$. -/
theorem bonferroni_paper_deficient_counterexample :
    let s : Finset (Finset (Fin 4)) := (Finset.univ : Finset (Fin 4)).powersetCard 2
    let G : Finset (Fin 4) → Set (Fin 4 → Fin 4 → Fin 4) := fun D ↦ {op | IsDeficientOp op D}
    let S : ℕ → ℝ := fun k ↦
      ∑ J ∈ s.powersetCard k, (Nat.card {op : Fin 4 → Fin 4 → Fin 4 | op ∈ ⋂ D ∈ J, G D} : ℝ)
    let U : ℝ := (Nat.card {op : Fin 4 → Fin 4 → Fin 4 | op ∈ ⋃ D ∈ s, G D} : ℝ)
    1 < 2 * 1 ∧ 2 * 1 ≤ Nat.choose 4 2 ∧
      ∑ k ∈ Finset.Icc 1 (2 * 1), (-1 : ℝ) ^ (k + 1) * S k < U ∧
        U < ∑ k ∈ Finset.Icc 1 (2 * 1 - 1), (-1 : ℝ) ^ (k + 1) * S k := by
  classical
  let s : Finset (Finset (Fin 4)) := (Finset.univ : Finset (Fin 4)).powersetCard 2
  let G : Finset (Fin 4) → Set (Fin 4 → Fin 4 → Fin 4) := fun D ↦ {op | IsDeficientOp op D}
  let S : ℕ → ℝ := fun k ↦
    ∑ J ∈ s.powersetCard k, (Nat.card {op : Fin 4 → Fin 4 → Fin 4 | op ∈ ⋂ D ∈ J, G D} : ℝ)
  let U : ℝ := (Nat.card {op : Fin 4 → Fin 4 → Fin 4 | op ∈ ⋃ D ∈ s, G D} : ℝ)
  change 1 < 2 * 1 ∧ 2 * 1 ≤ Nat.choose 4 2 ∧
    ∑ k ∈ Finset.Icc 1 (2 * 1), (-1 : ℝ) ^ (k + 1) * S k < U ∧
      U < ∑ k ∈ Finset.Icc 1 (2 * 1 - 1), (-1 : ℝ) ^ (k + 1) * S k
  let T : Finset (Finset (Fin 4)) := {({0, 1} : Finset (Fin 4)), {0, 2}, {0, 3}}
  have hTcard : 3 ≤ T.card := by
    have hc : T.card = 3 := by decide
    omega
  have hTs : T ⊆ s := by
    intro D hD
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hD
    rcases hD with rfl | rfl | rfl <;>
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by decide⟩
  have hTG : ∀ D ∈ T, bonferroniCounterOp ∈ G D := by
    intro D hD
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hD
    rcases hD with rfl | rfl | rfl
    · exact bonferroniCounterOp_deficient (by decide)
    · exact bonferroniCounterOp_deficient (by decide)
    · exact bonferroniCounterOp_deficient (by decide)
  have hev := bonferroni_even_one_lt_of_witness s G bonferroniCounterOp T hTcard hTs hTG
  have hod := bonferroni_lt_odd_one_of_witness s G bonferroniCounterOp T (by omega) hTs hTG
  let N : ℝ := (Fintype.card (Fin 4 → Fin 4 → Fin 4) : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨bonferroniCounterOp⟩)
  have hcardReal : ∀ A : Set (Fin 4 → Fin 4 → Fin 4),
      (Nat.card A : ℝ) =
        N * (Measure.uniformOfFinset (Finset.univ : Finset (Fin 4 → Fin 4 → Fin 4))).real A := by
    intro A
    rw [Measure.real, Measure.uniformOfFinset_apply, Finset.card_univ,
      ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      mul_div_cancel₀ _ hNpos.ne', Nat.cast_inj, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hS : ∀ k : ℕ, S k = N * intersectionTerm s G k := by
    intro k
    dsimp only [S]
    rw [intersectionTerm_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    exact hcardReal (⋂ D ∈ J, G D)
  have hU : U =
      N * (Measure.uniformOfFinset (Finset.univ : Finset (Fin 4 → Fin 4 → Fin 4))).real
        (⋃ D ∈ s, G D) := by
    dsimp only [U]
    exact hcardReal (⋃ D ∈ s, G D)
  have hev' : ∑ k ∈ Finset.Icc 1 (2 * 1), (-1 : ℝ) ^ (k + 1) * S k < U := by
    simp_rw [hS, hU]
    have hmul := mul_lt_mul_of_pos_left hev hNpos
    simpa [Finset.mul_sum, mul_left_comm, mul_assoc] using hmul
  have hod' : U < ∑ k ∈ Finset.Icc 1 (2 * 1 - 1), (-1 : ℝ) ^ (k + 1) * S k := by
    simp_rw [hS, hU]
    have hmul := mul_lt_mul_of_pos_left hod hNpos
    simpa [Finset.mul_sum, mul_left_comm, mul_assoc] using hmul
  exact ⟨by decide, by decide, hev', hod'⟩

end Bonferroni

/-! ### Exponential alternating partial sums and numerical bounds -/

section ExpSeriesBounds

/-- Convergence of the alternating exponential partial sums
$\sum_{k=1}^{M} (-1)^{k+1} \frac{x^k}{k!} \to 1 - e^{-x}$ as $M \to \infty$. -/
theorem one_sub_sum_neg_div_factorial_tendsto (x : ℝ) :
    Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (k + 1) * (x ^ k / (k ! : ℝ)))
      atTop (𝓝 (1 - Real.exp (-x))) := by
  have hhas : HasSum (fun k : ℕ ↦ (-x) ^ k / (k ! : ℝ)) (Real.exp (-x)) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (-x)
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_add_atTop_iff_nat 1).mpr hhas.tendsto_sum_nat)
  refine ht.congr' (eventually_atTop.mpr ⟨1, fun M _ ↦ ?_⟩)
  dsimp only
  have hsplit : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hnot0 : (0 : ℕ) ∉ Finset.Icc 1 M := by simp
  rw [hsplit, Finset.sum_insert hnot0]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, sub_add_cancel_left]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [neg_pow, pow_succ]
  ring

/-- Algebraic identity $1 - e^{-7/2} = 1 - \frac{1}{\sqrt{e^7}}$. -/
theorem one_sub_exp_neg_seven_div_two_eq :
    1 - Real.exp (-(7 / 2 : ℝ)) = 1 - 1 / Real.sqrt (Real.exp 7) := by
  congr 1
  rw [Real.exp_neg, one_div (Real.sqrt _), inv_inj]
  have hsq : Real.exp (7 / 2 : ℝ) * Real.exp (7 / 2 : ℝ) = Real.exp 7 := by
    rw [← Real.exp_add]
    norm_num
  rw [← hsq, Real.sqrt_mul_self (Real.exp_nonneg _)]

/-- Algebraic identity $1 - e^{-1/2} = 1 - \frac{1}{\sqrt{e}}$. -/
theorem one_sub_exp_neg_half_eq :
    1 - Real.exp (-(1 / 2 : ℝ)) = 1 - 1 / Real.sqrt (Real.exp 1) := by
  congr 1
  rw [Real.exp_neg, one_div (Real.sqrt _), inv_inj]
  have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  rw [← hsq, Real.sqrt_mul_self (Real.exp_nonneg _)]

private lemma exp_half_bounds :
    (1.6487212 : ℝ) < Real.exp (1 / 2 : ℝ) ∧ Real.exp (1 / 2 : ℝ) < 1.6487214 := by
  have hlo0 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) 9
  have hhi0 := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) (by omega : 0 < 9)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hlo0 hhi0
  norm_num at hlo0 hhi0
  exact ⟨by linarith, by linarith⟩

/-- Numerical enclosure $1 - \frac{1}{\sqrt{e}} \in (0.3934, 0.3935)$. -/
theorem one_sub_inv_sqrt_exp_one_mem_Ioo :
    1 - 1 / Real.sqrt (Real.exp 1) ∈ Set.Ioo (0.3934 : ℝ) 0.3935 := by
  rw [← one_sub_exp_neg_half_eq, Real.exp_neg]
  obtain ⟨hlo, hhi⟩ := exp_half_bounds
  have hpos : (0 : ℝ) < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hinv_lo : (Real.exp (1 / 2 : ℝ))⁻¹ < 0.6066 := by
    rw [inv_lt_comm₀ hpos (by norm_num : (0 : ℝ) < 0.6066)]
    linarith
  have hinv_hi : (0.6065 : ℝ) < (Real.exp (1 / 2 : ℝ))⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num : (0 : ℝ) < 0.6065) hpos]
    linarith
  exact ⟨by linarith, by linarith⟩

/-- Numerical enclosure $1 - \frac{1}{\sqrt{e^7}} \in (0.9698, 0.9699)$. -/
theorem one_sub_inv_sqrt_exp_seven_mem_Ioo :
    1 - 1 / Real.sqrt (Real.exp 7) ∈ Set.Ioo (0.9698 : ℝ) 0.9699 := by
  rw [← one_sub_exp_neg_seven_div_two_eq]
  have hexp7 : Real.exp (-(7 / 2 : ℝ)) = (Real.exp (1 / 2 : ℝ))⁻¹ ^ 7 := by
    rw [Real.exp_neg, show (7 / 2 : ℝ) = (7 : ℕ) * (1 / 2 : ℝ) by norm_num, Real.exp_nat_mul,
      inv_pow]
  rw [hexp7]
  obtain ⟨hlo, hhi⟩ := exp_half_bounds
  have hpos : (0 : ℝ) < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hinv_lo : (Real.exp (1 / 2 : ℝ))⁻¹ ≤ 0.6065308 := by
    rw [inv_le_comm₀ hpos (by norm_num : (0 : ℝ) < 0.6065308)]
    linarith
  have hinv_hi : (0.6065306 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
    rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 0.6065306) hpos]
    linarith
  have hpow_hi : (Real.exp (1 / 2 : ℝ))⁻¹ ^ 7 ≤ (0.6065308 : ℝ) ^ 7 :=
    pow_le_pow_left₀ (inv_nonneg.mpr hpos.le) hinv_lo 7
  have hpow_lo : (0.6065306 : ℝ) ^ 7 ≤ (Real.exp (1 / 2 : ℝ))⁻¹ ^ 7 :=
    pow_le_pow_left₀ (by norm_num) hinv_hi 7
  have hc1 : (0.6065308 : ℝ) ^ 7 < 0.0302 := by norm_num
  have hc2 : (0.0301 : ℝ) < (0.6065306 : ℝ) ^ 7 := by norm_num
  exact ⟨by linarith, by linarith⟩

end ExpSeriesBounds

/-! ### Theorem 1: Asymptotic probability of having a deficient 2-element set -/

section TheoremOne

/-- Asymptotic probability of having at least one proper deficient 2-element subset (types
$T_1, \dots, T_7$):
$\lim_{n \to \infty} \Pr(\exists X \subseteq \mathrm{Fin}\ n,\ |X| = 2 \wedge
\exists t,\ \mathrm{HasProperType}\ op\ X\ t) = 1 - \frac{1}{\sqrt{e^7}}$. -/
theorem tendsto_probReal_exists_proper_two :
    Tendsto (fun n : ℕ ↦
        (uniformGroupoidMeasure n).real
          {op | ∃ X : Finset (Fin n), X.card = 2 ∧ ∃ t : Fin 7, HasProperType op X t})
      atTop (𝓝 (1 - 1 / Real.sqrt (Real.exp 7))) := by
  rw [← one_sub_exp_neg_seven_div_two_eq, Metric.tendsto_atTop]
  intro ε hε
  have hlim := one_sub_sum_neg_div_factorial_tendsto (7 / 2 : ℝ)
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨M₀, hM₀⟩ := hlim (ε / 2) (half_pos hε)
  let K := max 1 M₀
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKM : M₀ ≤ 2 * K := by have := le_max_right 1 M₀; omega
  have hKM' : M₀ ≤ 2 * K - 1 := by have := le_max_right 1 M₀; omega
  have hlowK : 1 - Real.exp (-(7 / 2 : ℝ)) - ε / 2 <
      ∑ k ∈ Finset.Icc 1 (2 * K), (-1 : ℝ) ^ (k + 1) * ((7 / 2 : ℝ) ^ k / (k ! : ℝ)) := by
    have := abs_sub_lt_iff.mp (hM₀ (2 * K) hKM)
    linarith
  have hhiK : ∑ k ∈ Finset.Icc 1 (2 * K - 1),
      (-1 : ℝ) ^ (k + 1) * ((7 / 2 : ℝ) ^ k / (k ! : ℝ)) <
      1 - Real.exp (-(7 / 2 : ℝ)) + ε / 2 := by
    have := abs_sub_lt_iff.mp (hM₀ (2 * K - 1) hKM')
    linarith
  have hsum_even : Tendsto (fun n : ℕ ↦
        ∑ k ∈ Finset.Icc 1 (2 * K), (-1 : ℝ) ^ (k + 1) * intersectionSum k n)
      atTop (𝓝 (∑ k ∈ Finset.Icc 1 (2 * K),
        (-1 : ℝ) ^ (k + 1) * ((7 / 2 : ℝ) ^ k / (k ! : ℝ)))) :=
    tendsto_finset_sum_real _ fun k _ ↦ tendsto_const_nhds.mul (tendsto_intersectionSum_eq k)
  have hsum_odd : Tendsto (fun n : ℕ ↦
        ∑ k ∈ Finset.Icc 1 (2 * K - 1), (-1 : ℝ) ^ (k + 1) * intersectionSum k n)
      atTop (𝓝 (∑ k ∈ Finset.Icc 1 (2 * K - 1),
        (-1 : ℝ) ^ (k + 1) * ((7 / 2 : ℝ) ^ k / (k ! : ℝ)))) :=
    tendsto_finset_sum_real _ fun k _ ↦ tendsto_const_nhds.mul (tendsto_intersectionSum_eq k)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (hsum_even.eventually (lt_mem_nhds hlowK))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (hsum_odd.eventually (gt_mem_nhds hhiK))
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hn₁ := hN₁ n (le_trans (le_max_left _ _) hn)
  have hn₂ := hN₂ n (le_trans (le_max_right _ _) hn)
  have hbon_lo := bonferroni_proper_even_le K n
  have hbon_hi := bonferroni_proper_le_odd hK1 n
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith

/-- The asymptotic probability that a uniform random groupoid on `Fin n` has at least one
deficient 2-element subset is $1 - \frac{1}{\sqrt{e^7}}$. -/
theorem theorem_prob_exists_deficient_two :
    Tendsto (fun n : ℕ ↦
        (uniformGroupoidMeasure n).real
          {op | ∃ X : Finset (Fin n), X.card = 2 ∧ IsDeficientOp op X})
      atTop (𝓝 (1 - 1 / Real.sqrt (Real.exp 7))) := by
  have hsum := tendsto_probReal_deficientTwo_sub_proper.add tendsto_probReal_exists_proper_two
  rw [zero_add] at hsum
  refine hsum.congr fun n ↦ ?_
  ring

/-- In terms of the deficient 2-set count random variable `countDeficientTwo`,
$\lim_{n \to \infty} \Pr(X_n \ge 1) = 1 - \frac{1}{\sqrt{e^7}}$. -/
theorem tendsto_probReal_countDeficientTwo_pos :
    Tendsto (fun n : ℕ ↦ (uniformGroupoidMeasure n).real {op | 1 ≤ countDeficientTwo n op})
      atTop (𝓝 (1 - 1 / Real.sqrt (Real.exp 7))) := by
  refine theorem_prob_exists_deficient_two.congr fun n ↦ ?_
  congr 1
  ext op
  simp only [Set.mem_ofPred_eq, countDeficientTwo_pos_iff]

end TheoremOne

end Papers.arxiv_2407_16766
