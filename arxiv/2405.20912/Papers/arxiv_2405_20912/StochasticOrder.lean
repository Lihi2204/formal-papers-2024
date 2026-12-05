module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Hagn, Rainer Kolisch, Giacomo
   Dall'Olio, Stefan Weltge, "A Branch-Price-Cut-And-Switch Approach for Optimizing Team
   Formation and Routing for Airport Baggage Handling Tasks with Stochastic Travel Times",
   arXiv:2405.20912 (v1), https://arxiv.org/abs/2405.20912. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20912.FinDist

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# First-Order Stochastic Dominance, Start/Finish Convolutions, and Quantiles

Formalization of discrete Abel summation, first-order stochastic dominance (`FsdLe`, `FsdLeOn`),
start and finish time distribution recurrences (`\eqref{calcul_start_time_distr}`), and discrete
quantiles / medians for finite-support distributions on `ℕ` in Hagn, Kolisch, Dall'Olio, and
Weltge (`arXiv:2405.20912v1`).

## Main declarations

- `Papers.arxiv_2405_20912.FinDist.expect_eq_abel_sum`: discrete Abel summation formula.
- `Papers.arxiv_2405_20912.FinDist.FsdLe`, `Papers.arxiv_2405_20912.FinDist.FsdLeOn`,
  `Papers.arxiv_2405_20912.FinDist.FsdLe.expect_le`: first-order stochastic dominance and
  expectation monotonicity for monotone functions.
- `Papers.arxiv_2405_20912.FinDist.startDist`, `Papers.arxiv_2405_20912.FinDist.stepDist`,
  `Papers.arxiv_2405_20912.FinDist.FsdLe.stepDist`: exact start and finish time distributions
  (`\eqref{calcul_start_time_distr}`) and FSD preservation under convolution and left-truncation.
- `Papers.arxiv_2405_20912.FinDist.quantile`, `Papers.arxiv_2405_20912.FinDist.median`,
  `Papers.arxiv_2405_20912.FinDist.quantile_le_of_fsdLe`: lower $q$-quantiles and FSD quantile
  monotonicity.

## Source correspondence

- `main.tex` (`\label{section:problem_description}`,
  `\eqref{calcul_start_time_distr}`, `\eqref{dominance:stochastic_dom}`, `arXiv:2405.20912v1`).

## Formalization notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2405_20912

namespace FinDist

private lemma ite_true_eq {α : Sort*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := by
  split_ifs
  rfl

private lemma ite_false_eq {α : Sort*} {P : Prop} [Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b := by
  split_ifs
  rfl

private lemma dite_true_eq {α : Sort*} {P : Prop} [Decidable P] (h : P)
    (a : P → α) (b : ¬ P → α) : (if hp : P then a hp else b hp) = a h := by
  split_ifs
  rfl

private lemma sum_range_prob_mul_abel (d : FinDist) (f : ℕ → ℝ) (M : ℕ) :
    ∑ n ∈ Finset.range (M + 1), d.prob n * f n =
      f M * d.cdf M - ∑ τ ∈ Finset.range M, (f (τ + 1) - f τ) * d.cdf τ := by
  induction M with
  | zero =>
    simp [cdf_zero, mul_comm]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have hprob : d.prob (M + 1) = d.cdf (M + 1) - d.cdf M := by
      linarith [d.cdf_succ M]
    rw [hprob]
    ring

/-- Discrete Abel summation identity expressing $\mathbb{E}(f(X))$ via cumulative probabilities. -/
theorem expect_eq_abel_sum (d : FinDist) (f : ℕ → ℝ) {M : ℕ} (hM : ∀ n ∈ d.support, n ≤ M) :
    d.expect f = f M - ∑ τ ∈ Finset.range M, (f (τ + 1) - f τ) * d.cdf τ := by
  have hsub : d.support ⊆ Finset.range (M + 1) := by
    intro n hn
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (hM n hn)
  rw [d.expect_eq_sum_of_subset hsub, sum_range_prob_mul_abel]
  have hcdf : d.cdf M = 1 := d.cdf_eq_one_of_maxSupport_le (hM _ d.maxSupport_mem_support)
  rw [hcdf, mul_one]

/-- First-order stochastic dominance $d_1 \preceq_{\mathrm{FSD}} d_2$, meaning
$\mathbb{P}(X_1 \le \tau) \ge \mathbb{P}(X_2 \le \tau)$ for all $\tau \in \mathbb{N}$
(so $X_1$ takes smaller values than $X_2$). -/
def FsdLe (d₁ d₂ : FinDist) : Prop :=
  ∀ τ : ℕ, d₂.cdf τ ≤ d₁.cdf τ

/-- Definitional unfolding for `FinDist.FsdLe`. -/
theorem fsdLe_def (d₁ d₂ : FinDist) : FsdLe d₁ d₂ = ∀ τ : ℕ, d₂.cdf τ ≤ d₁.cdf τ :=
  rfl

/-- Reflexivity of `FsdLe`. -/
theorem FsdLe.refl (d : FinDist) : FsdLe d d :=
  fun _ ↦ le_rfl

/-- Transitivity of `FsdLe`. -/
theorem FsdLe.trans {d₁ d₂ d₃ : FinDist} (h₁₂ : FsdLe d₁ d₂) (h₂₃ : FsdLe d₂ d₃) :
    FsdLe d₁ d₃ :=
  fun τ ↦ (h₂₃ τ).trans (h₁₂ τ)

/-- Antisymmetry of `FsdLe`. -/
theorem FsdLe.antisymm {d₁ d₂ : FinDist} (h₁₂ : FsdLe d₁ d₂) (h₂₁ : FsdLe d₂ d₁) :
    d₁ = d₂ := by
  apply ext_prob
  intro n
  cases n with
  | zero =>
    have h0 : d₁.cdf 0 = d₂.cdf 0 := le_antisymm (h₂₁ 0) (h₁₂ 0)
    simpa [cdf_zero] using h0
  | succ n =>
    have hn : d₁.cdf n = d₂.cdf n := le_antisymm (h₂₁ n) (h₁₂ n)
    have hn1 : d₁.cdf (n + 1) = d₂.cdf (n + 1) := le_antisymm (h₂₁ (n + 1)) (h₁₂ (n + 1))
    linarith [d₁.cdf_succ n, d₂.cdf_succ n]

/-- Interval-restricted first-order stochastic dominance on `[a, b]` as in
`\eqref{dominance:stochastic_dom}`. -/
def FsdLeOn (a b : ℕ) (d₁ d₂ : FinDist) : Prop :=
  ∀ τ ∈ Finset.Icc a b, d₂.cdf τ ≤ d₁.cdf τ

/-- Definitional unfolding for `FinDist.FsdLeOn`. -/
theorem fsdLeOn_def (a b : ℕ) (d₁ d₂ : FinDist) :
    FsdLeOn a b d₁ d₂ = ∀ τ ∈ Finset.Icc a b, d₂.cdf τ ≤ d₁.cdf τ :=
  rfl

/-- When both distributions have support inside `[a, b]`, interval FSD on `[a, b]` is equivalent
to global FSD on `ℕ`. -/
theorem fsdLe_iff_fsdLeOn {a b : ℕ} {d₁ d₂ : FinDist}
    (ha₁ : a ≤ d₁.minSupport) (hb₁ : d₁.maxSupport ≤ b)
    (ha₂ : a ≤ d₂.minSupport) (hb₂ : d₂.maxSupport ≤ b) :
    FsdLe d₁ d₂ ↔ FsdLeOn a b d₁ d₂ := by
  refine ⟨fun h τ _ ↦ h τ, fun h τ ↦ ?_⟩
  by_cases hlt : τ < a
  · rw [d₁.cdf_eq_zero_of_lt_minSupport (lt_of_lt_of_le hlt ha₁),
      d₂.cdf_eq_zero_of_lt_minSupport (lt_of_lt_of_le hlt ha₂)]
  · by_cases hgt : b < τ
    · rw [d₁.cdf_eq_one_of_maxSupport_le (hb₁.trans hgt.le),
        d₂.cdf_eq_one_of_maxSupport_le (hb₂.trans hgt.le)]
    · exact h τ (Finset.mem_Icc.mpr ⟨Nat.not_lt.mp hlt, Nat.not_lt.mp hgt⟩)

/-- If $d_1 \preceq_{\mathrm{FSD}} d_2$ and $f : \mathbb{N} \to \mathbb{R}$ is monotone
non-decreasing, then $\mathbb{E}(f(X_1)) \le \mathbb{E}(f(X_2))$. -/
theorem FsdLe.expect_le {d₁ d₂ : FinDist} (hfsd : FsdLe d₁ d₂) {f : ℕ → ℝ} (hf : Monotone f) :
    d₁.expect f ≤ d₂.expect f := by
  let M := max d₁.maxSupport d₂.maxSupport
  have hM₁ : ∀ n ∈ d₁.support, n ≤ M := fun n hn ↦ (d₁.le_maxSupport hn).trans (le_max_left _ _)
  have hM₂ : ∀ n ∈ d₂.support, n ≤ M := fun n hn ↦ (d₂.le_maxSupport hn).trans (le_max_right _ _)
  rw [d₁.expect_eq_abel_sum f hM₁, d₂.expect_eq_abel_sum f hM₂]
  have hsum :
      ∑ τ ∈ Finset.range M, (f (τ + 1) - f τ) * d₂.cdf τ ≤
        ∑ τ ∈ Finset.range M, (f (τ + 1) - f τ) * d₁.cdf τ := by
    refine Finset.sum_le_sum fun τ _ ↦ ?_
    have hdiff : 0 ≤ f (τ + 1) - f τ := sub_nonneg.mpr (hf (Nat.le_succ τ))
    exact mul_le_mul_of_nonneg_left (hfsd τ) hdiff
  linarith

/-- Monotone pushforwards preserve first-order stochastic dominance. -/
theorem FsdLe.map {d₁ d₂ : FinDist} (hfsd : FsdLe d₁ d₂) {f : ℕ → ℕ} (hf : Monotone f) :
    FsdLe (d₁.map f) (d₂.map f) := by
  intro τ
  rw [cdf_map, cdf_map]
  have hneg :
      d₁.expect (fun n ↦ if τ < f n then (1 : ℝ) else 0) ≤
        d₂.expect (fun n ↦ if τ < f n then (1 : ℝ) else 0) := by
    refine hfsd.expect_le ?_
    intro n₁ n₂ hn
    dsimp only
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · exact absurd (lt_of_lt_of_le h₁ (hf hn)) h₂
    · exact zero_le_one
    · exact le_rfl
  have hid₁ :
      d₁.expect (fun n ↦ if f n ≤ τ then (1 : ℝ) else 0) +
        d₁.expect (fun n ↦ if τ < f n then (1 : ℝ) else 0) = 1 := by
    rw [← expect_add]
    have hconst :
        (fun n ↦ (if f n ≤ τ then (1 : ℝ) else 0) + (if τ < f n then (1 : ℝ) else 0)) =
          fun _ ↦ 1 := by
      ext n
      split_ifs with h₁ h₂ h₂
      · exfalso; omega
      · norm_num
      · norm_num
      · exfalso; omega
    rw [hconst, expect_const]
  have hid₂ :
      d₂.expect (fun n ↦ if f n ≤ τ then (1 : ℝ) else 0) +
        d₂.expect (fun n ↦ if τ < f n then (1 : ℝ) else 0) = 1 := by
    rw [← expect_add]
    have hconst :
        (fun n ↦ (if f n ≤ τ then (1 : ℝ) else 0) + (if τ < f n then (1 : ℝ) else 0)) =
          fun _ ↦ 1 := by
      ext n
      split_ifs with h₁ h₂ h₂
      · exfalso; omega
      · norm_num
      · norm_num
      · exfalso; omega
    rw [hconst, expect_const]
  linarith

/-- Right-monotonicity of independent addition with respect to FSD. -/
theorem FsdLe.add_right (d₁ : FinDist) {d₂ d₂' : FinDist} (h₂ : FsdLe d₂ d₂') :
    FsdLe (d₁.add d₂) (d₁.add d₂') := by
  intro τ
  rw [cdf_add, cdf_add]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (d₁.prob_nonneg x)
  exact h₂.map (fun y₁ y₂ hy ↦ Nat.add_le_add_left hy x) τ

/-- Left-monotonicity of independent addition with respect to FSD. -/
theorem FsdLe.add_left {d₁ d₁' : FinDist} (h₁ : FsdLe d₁ d₁') (d₂ : FinDist) :
    FsdLe (d₁.add d₂) (d₁'.add d₂) := by
  rw [add_comm d₁ d₂, add_comm d₁' d₂]
  exact FsdLe.add_right d₂ h₁

/-- Joint monotonicity of independent addition with respect to FSD. -/
theorem FsdLe.add {d₁ d₁' d₂ d₂' : FinDist} (h₁ : FsdLe d₁ d₁') (h₂ : FsdLe d₂ d₂') :
    FsdLe (d₁.add d₂) (d₁'.add d₂') :=
  (FsdLe.add_left h₁ d₂).trans (FsdLe.add_right d₁' h₂)

/-- Start time distribution $S_j = \max(F_i + t_{i,j}, \mathrm{ES}_j)$ at task $j$ from
predecessor finish distribution `prev`, travel time distribution `travel`, and earliest start
`es`. -/
noncomputable def startDist (prev travel : FinDist) (es : ℕ) : FinDist :=
  (prev.add travel).map (fun arr ↦ max arr es)

/-- Definitional unfolding for `FinDist.startDist`. -/
theorem startDist_def (prev travel : FinDist) (es : ℕ) :
    startDist prev travel es = (prev.add travel).map (fun arr ↦ max arr es) :=
  rfl

/-- Every start time lies at or above `es`. -/
theorem es_le_minSupport_startDist (prev travel : FinDist) (es : ℕ) :
    es ≤ (startDist prev travel es).minSupport := by
  have hmem := (startDist prev travel es).minSupport_mem_support
  rw [startDist_def, support_map, Finset.mem_image] at hmem
  obtain ⟨arr, _, harr⟩ := hmem
  rw [startDist_def, ← harr]
  exact le_max_right arr es

/-- Zero-mass branch (`τ < es`) of `\eqref{calcul_start_time_distr}`. -/
theorem prob_startDist_lt (prev travel : FinDist) (es τ : ℕ) (hτ : τ < es) :
    (startDist prev travel es).prob τ = 0 := by
  rw [startDist_def, prob_map]
  apply Finset.sum_eq_zero
  intro arr _
  have hne : τ ≠ max arr es := by omega
  simp [hne]

/-- Accumulated mass branch (`τ = es`) of `\eqref{calcul_start_time_distr}`. -/
theorem prob_startDist_eq_es (prev travel : FinDist) (es : ℕ) :
    (startDist prev travel es).prob es = (prev.add travel).cdf es := by
  rw [startDist_def, prob_map, (prev.add travel).cdf_eq_expect_le es, expect_def]
  refine Finset.sum_congr rfl fun arr _ ↦ ?_
  by_cases hle : arr ≤ es
  · have heq : es = max arr es := by omega
    rw [ite_true_eq hle, ite_true_eq heq, mul_one]
  · have hne : es ≠ max arr es := by omega
    rw [ite_false_eq hle, ite_false_eq hne, mul_zero]

/-- Shifted-tail branch (`es < τ`) of `\eqref{calcul_start_time_distr}`. -/
theorem prob_startDist_gt (prev travel : FinDist) (es τ : ℕ) (hτ : es < τ) :
    (startDist prev travel es).prob τ = (prev.add travel).prob τ := by
  rw [startDist_def, prob_map]
  by_cases hmem : τ ∈ (prev.add travel).support
  · rw [Finset.sum_eq_single τ]
    · have heq : τ = max τ es := by omega
      exact ite_true_eq heq _ _
    · intro arr _ harr
      have hne : τ ≠ max arr es := by omega
      simp [hne]
    · intro hnot
      exact absurd hmem hnot
  · rw [(prev.add travel).prob_eq_zero_of_notMem_support hmem]
    apply Finset.sum_eq_zero
    intro arr harr
    have hne : τ ≠ max arr es := by
      intro heq
      have hsame : arr = τ := by omega
      exact hmem (hsame ▸ harr)
    simp [hne]

/-- Finish time distribution $F_j = \max(F_i + t_{i,j}, \mathrm{ES}_j) + p_{j,q}$ after executing
task $j$ with earliest start `es` and processing time `proc`. -/
noncomputable def stepDist (prev travel : FinDist) (es proc : ℕ) : FinDist :=
  (startDist prev travel es).map (fun s ↦ s + proc)

/-- Definitional unfolding for `FinDist.stepDist`. -/
theorem stepDist_def (prev travel : FinDist) (es proc : ℕ) :
    stepDist prev travel es proc = (startDist prev travel es).map (fun s ↦ s + proc) :=
  rfl

/-- Combined map representation of `stepDist` directly from `prev.add travel`. -/
theorem stepDist_eq_map_add (prev travel : FinDist) (es proc : ℕ) :
    stepDist prev travel es proc = (prev.add travel).map (fun arr ↦ max arr es + proc) := by
  apply FinDist.ext
  exact PMF.map_comp _ _ _

/-- Zero-mass branch (`τ < es + proc`) of finish-time distribution `stepDist`. -/
theorem prob_stepDist_lt (prev travel : FinDist) (es proc τ : ℕ) (hτ : τ < es + proc) :
    (stepDist prev travel es proc).prob τ = 0 := by
  rw [stepDist_def, prob_map]
  apply Finset.sum_eq_zero
  intro s hs
  have hs_ge : es ≤ s :=
    (es_le_minSupport_startDist prev travel es).trans ((startDist prev travel es).minSupport_le hs)
  have hne : τ ≠ s + proc := by omega
  simp [hne]

/-- Accumulated mass branch (`τ = es + proc`) of finish-time distribution `stepDist`. -/
theorem prob_stepDist_eq_base (prev travel : FinDist) (es proc : ℕ) :
    (stepDist prev travel es proc).prob (es + proc) = (prev.add travel).cdf es := by
  rw [stepDist_def, prob_map, ← prob_startDist_eq_es prev travel es]
  by_cases hmem : es ∈ (startDist prev travel es).support
  · rw [Finset.sum_eq_single es]
    · exact ite_true_eq rfl _ _
    · intro s _ hs
      have hne : es + proc ≠ s + proc := by omega
      exact ite_false_eq hne _ _
    · intro hnot
      exact absurd hmem hnot
  · rw [(startDist prev travel es).prob_eq_zero_of_notMem_support hmem]
    apply Finset.sum_eq_zero
    intro s hs
    have hne : es + proc ≠ s + proc := by
      intro heq
      have hsame : s = es := by omega
      exact hmem (hsame ▸ hs)
    exact ite_false_eq hne _ _

/-- Shifted-tail branch (`es + proc < τ`) of finish-time distribution `stepDist`. -/
theorem prob_stepDist_gt (prev travel : FinDist) (es proc τ : ℕ) (hτ : es + proc < τ) :
    (stepDist prev travel es proc).prob τ = (prev.add travel).prob (τ - proc) := by
  have hgt : es < τ - proc := by omega
  rw [stepDist_def, prob_map, ← prob_startDist_gt prev travel es (τ - proc) hgt]
  by_cases hmem : τ - proc ∈ (startDist prev travel es).support
  · rw [Finset.sum_eq_single (τ - proc)]
    · have heq : τ = (τ - proc) + proc := by omega
      exact ite_true_eq heq _ _
    · intro s _ hs
      have hne : τ ≠ s + proc := by omega
      simp [hne]
    · intro hnot
      exact absurd hmem hnot
  · rw [(startDist prev travel es).prob_eq_zero_of_notMem_support hmem]
    apply Finset.sum_eq_zero
    intro s hs
    have hne : τ ≠ s + proc := by
      intro heq
      have hsame : s = τ - proc := by omega
      exact hmem (hsame ▸ hs)
    simp [hne]

/-- Every point in the support of `stepDist` is at least `es + proc`. -/
theorem es_add_proc_le_minSupport_stepDist (prev travel : FinDist) (es proc : ℕ) :
    es + proc ≤ (stepDist prev travel es proc).minSupport := by
  have hmem := (stepDist prev travel es proc).minSupport_mem_support
  rw [stepDist_eq_map_add, support_map, Finset.mem_image] at hmem
  obtain ⟨arr, _, harr⟩ := hmem
  rw [stepDist_eq_map_add, ← harr]
  omega

/-- First-order stochastic dominance is preserved by `stepDist`. -/
theorem FsdLe.stepDist {prev₁ prev₂ travel₁ travel₂ : FinDist}
    (hprev : FsdLe prev₁ prev₂) (htravel : FsdLe travel₁ travel₂) (es proc : ℕ) :
    FsdLe (stepDist prev₁ travel₁ es proc) (stepDist prev₂ travel₂ es proc) := by
  rw [stepDist_eq_map_add, stepDist_eq_map_add]
  refine (hprev.add htravel).map ?_
  intro a₁ a₂ ha
  exact Nat.add_le_add_right (max_le_max_right es ha) proc

/-- Lower $q$-quantile $\min \{t \in \mathrm{supp}(d) : \mathbb{P}(X \le t) \ge q\}$ of a
finite-support distribution $d$ for $q \le 1$. -/
noncomputable def quantile (d : FinDist) (q : ℝ) : ℕ :=
  if h : (d.support.filter (fun t ↦ q ≤ d.cdf t)).Nonempty then
    (d.support.filter (fun t ↦ q ≤ d.cdf t)).min' h
  else
    d.maxSupport

/-- Definitional unfolding for `FinDist.quantile`. -/
theorem quantile_def (d : FinDist) (q : ℝ) :
    d.quantile q =
      if h : (d.support.filter (fun t ↦ q ≤ d.cdf t)).Nonempty then
        (d.support.filter (fun t ↦ q ≤ d.cdf t)).min' h
      else
        d.maxSupport :=
  rfl

/-- Median $\bar{F} = \mathrm{quantile}_{1/2}(F)$ of a finite-support distribution. -/
noncomputable def median (d : FinDist) : ℕ :=
  d.quantile (1 / 2)

/-- Definitional unfolding for `FinDist.median`. -/
theorem median_def (d : FinDist) : d.median = d.quantile (1 / 2) :=
  rfl

/-- For `q ≤ 1`, the quantile candidate filter set is nonempty. -/
theorem quantile_set_nonempty (d : FinDist) {q : ℝ} (hq : q ≤ 1) :
    (d.support.filter (fun t ↦ q ≤ d.cdf t)).Nonempty := by
  refine ⟨d.maxSupport, Finset.mem_filter.mpr ⟨d.maxSupport_mem_support, ?_⟩⟩
  rw [d.cdf_eq_one_of_maxSupport_le le_rfl]
  exact hq

/-- Every quantile lies inside `d.support`. -/
theorem quantile_mem_support (d : FinDist) (q : ℝ) : d.quantile q ∈ d.support := by
  rw [quantile_def]
  split_ifs with h
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).1
  · exact d.maxSupport_mem_support

/-- `d.minSupport ≤ d.quantile q`. -/
theorem minSupport_le_quantile (d : FinDist) (q : ℝ) : d.minSupport ≤ d.quantile q :=
  d.minSupport_le (d.quantile_mem_support q)

/-- `d.quantile q ≤ d.maxSupport`. -/
theorem quantile_le_maxSupport (d : FinDist) (q : ℝ) : d.quantile q ≤ d.maxSupport :=
  d.le_maxSupport (d.quantile_mem_support q)

/-- When `q ≤ 1`, the CDF at `d.quantile q` is at least `q`. -/
theorem le_cdf_quantile (d : FinDist) {q : ℝ} (hq : q ≤ 1) : q ≤ d.cdf (d.quantile q) := by
  have h := d.quantile_set_nonempty hq
  rw [quantile_def, dite_true_eq h]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).2

/-- Any support element `t` with `q ≤ d.cdf t` bounds `d.quantile q` above. -/
theorem quantile_le_of_le_cdf (d : FinDist) {q : ℝ} {t : ℕ}
    (ht : t ∈ d.support) (h : q ≤ d.cdf t) : d.quantile q ≤ t := by
  have hne : (d.support.filter (fun s ↦ q ≤ d.cdf s)).Nonempty :=
    ⟨t, Finset.mem_filter.mpr ⟨ht, h⟩⟩
  rw [quantile_def, dite_true_eq hne]
  exact Finset.min'_le _ t (Finset.mem_filter.mpr ⟨ht, h⟩)

/-- For `0 < q`, any point `t < d.quantile q` satisfies `d.cdf t < q`. -/
theorem lt_quantile_imp_cdf_lt (d : FinDist) {q : ℝ} (hq_pos : 0 < q) {t : ℕ}
    (ht : t < d.quantile q) :
    d.cdf t < q := by
  by_contra hnot
  push Not at hnot
  by_cases hemp : (d.support.filter (fun s ↦ s ≤ t)).Nonempty
  · let s := (d.support.filter (fun s ↦ s ≤ t)).max' hemp
    have hs_mem : s ∈ d.support := (Finset.mem_filter.mp (Finset.max'_mem _ hemp)).1
    have hs_le_t : s ≤ t := (Finset.mem_filter.mp (Finset.max'_mem _ hemp)).2
    have hcdf_eq : d.cdf s = d.cdf t := by
      rw [cdf_def, cdf_def]
      refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hs_le_t 1)) ?_
      intro u hu hnot_s
      rw [Finset.mem_range] at hu hnot_s
      apply d.prob_eq_zero_of_notMem_support
      intro hu_supp
      have hu_le : u ≤ s :=
        Finset.le_max' (d.support.filter (fun s ↦ s ≤ t)) u
          (Finset.mem_filter.mpr ⟨hu_supp, by omega⟩)
      omega
    have hq_le : d.quantile q ≤ s := d.quantile_le_of_le_cdf hs_mem (hcdf_eq.symm ▸ hnot)
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hlt_min : t < d.minSupport := by
      by_contra hge
      have hle : d.minSupport ≤ t := Nat.not_lt.mp hge
      have hmem_f : d.minSupport ∈ d.support.filter (fun s ↦ s ≤ t) :=
        Finset.mem_filter.mpr ⟨d.minSupport_mem_support, hle⟩
      rw [hemp] at hmem_f
      exact Finset.notMem_empty _ hmem_f
    have hzero := d.cdf_eq_zero_of_lt_minSupport hlt_min
    linarith

@[simp]
theorem quantile_one_eq_maxSupport (d : FinDist) : d.quantile 1 = d.maxSupport := by
  refine le_antisymm (d.quantile_le_maxSupport 1) ?_
  by_contra hlt
  push Not at hlt
  linarith [d.cdf_lt_one_of_lt_maxSupport hlt, d.le_cdf_quantile (q := 1) le_rfl]

/-- First-order stochastic dominance implies quantile dominance `d₁.quantile q ≤ d₂.quantile q`
for every `q ≤ 1`. -/
theorem quantile_le_of_fsdLe {d₁ d₂ : FinDist} (hfsd : FsdLe d₁ d₂) {q : ℝ} (hq : q ≤ 1) :
    d₁.quantile q ≤ d₂.quantile q := by
  by_cases hq_pos : 0 < q
  · by_contra hlt
    push Not at hlt
    have h1 : d₁.cdf (d₂.quantile q) < q := d₁.lt_quantile_imp_cdf_lt hq_pos hlt
    have h2 : q ≤ d₂.cdf (d₂.quantile q) := d₂.le_cdf_quantile hq
    have h3 : d₂.cdf (d₂.quantile q) ≤ d₁.cdf (d₂.quantile q) := hfsd (d₂.quantile q)
    linarith
  · push Not at hq_pos
    have hle₁ : d₁.quantile q ≤ d₁.minSupport :=
      d₁.quantile_le_of_le_cdf d₁.minSupport_mem_support (hq_pos.trans (d₁.cdf_nonneg _))
    have hle₂ : d₂.minSupport ≤ d₂.quantile q := d₂.minSupport_le_quantile q
    have hmin : d₁.minSupport ≤ d₂.minSupport := by
      by_contra hlt
      push Not at hlt
      have hzero : d₁.cdf d₂.minSupport = 0 := d₁.cdf_eq_zero_of_lt_minSupport hlt
      have hprob_pos : 0 < d₂.prob d₂.minSupport :=
        d₂.prob_pos_of_mem_support d₂.minSupport_mem_support
      have hprob_le : d₂.prob d₂.minSupport ≤ d₂.cdf d₂.minSupport := by
        rw [cdf_def]
        exact Finset.single_le_sum (fun n _ ↦ d₂.prob_nonneg n)
          (Finset.mem_range.mpr (Nat.lt_succ_self _))
      have hfsd_min : d₂.cdf d₂.minSupport ≤ d₁.cdf d₂.minSupport := hfsd d₂.minSupport
      linarith
    exact hle₁.trans (hmin.trans hle₂)

end FinDist

end Papers.arxiv_2405_20912
