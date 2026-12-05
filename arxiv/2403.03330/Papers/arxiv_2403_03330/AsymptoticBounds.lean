module

/- Source paper attribution (adapted work):
Authors: Fernanda Gutiérrez and Bernardo Subercaseaux
Title: Assortment Optimization for Conference Goodies with Indifferent Attendees
Source: arXiv:2403.03330v1 (https://arxiv.org/abs/2403.03330v1)
Copyright © 2024 Fernanda Gutiérrez and Bernardo Subercaseaux.
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode)
Provided without warranties (see Section 5 of CC BY 4.0).
Modifications: This Lean 4 file is an AI-generated formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work. -/

public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import Papers.arxiv_2403_03330.CouplingAndWald
public import Papers.arxiv_2403_03330.FirstEmptyProb

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Asymptotic Bounds and Heuristic Approximations for Model M

This module formalizes Section 4 (`chernof-stuff.tex`) of Gutiérrez and Subercaseaux,
*Assortment Optimization for Conference Goodies with Indifferent Attendees*, developing:

1. **Recursive heuristic approximation $\hat{h}$** (`activeCount`, `activeMin`, `approxGamma`,
   `approxHappy`), where each step subtracts `approxGamma x / activeCount x = activeMin x` from
   all coordinates until at most one type has stock at least `1`.
2. **First-emptying tail bounds** combining the monotonicity comparison of `FirstEmptyProb`, the
   infinite-supply uniform coupling of `CouplingAndWald`, and `MultiplicativeChernoff` to obtain
   unconditional Bennett and rational Chernoff bounds on
   `(assortmentLaw n₀).real {ω | firstEmptyTime ω ≤ n}` and the expectation lower bound
   `expectedFirstEmptyTime_ge_succ_mul_one_sub_bennett`.
3. **Repaired Chernoff–Hoeffding lower bound (`\label{lemma:chernoff-hoeffding}`) and asymptotic
   tightness (`\label{cor:chernof}`)**: explicit non-asymptotic $\Omega$-bounds
   (`expectedFirstEmptyTime_ge_explicit_omega`) and the asymptotic limit
   `expectedFirstEmptyTime n₀ / (K * min_c n₀ c) → 1` as `K → ∞` and `log K / min_c n₀ c → 0`
   (`expectedFirstEmptyTime_div_mul_min_tendsto_one`).

## Main declarations

- `Papers.arxiv_2403_03330.activeCount`,
  `Papers.arxiv_2403_03330.activeMin`,
  `Papers.arxiv_2403_03330.approxGamma`,
  `Papers.arxiv_2403_03330.approxHappy`: recursive heuristic approximation $\hat{h}$ and its
  defining recurrence, base-case, and concrete benchmark evaluations (`approxHappy_const`,
  `approxHappy_four_300`, `approxHappy_fig_ex1`).
- `Papers.arxiv_2403_03330.prob_firstEmptyType_and_firstEmptyTime_le_le_min`,
  `Papers.arxiv_2403_03330.prob_firstEmptyTime_le_le_K_mul_bin`,
  `Papers.arxiv_2403_03330.prob_firstEmptyTime_le_le_bennett`,
  `Papers.arxiv_2403_03330.prob_firstEmptyTime_le_le_chernoff`,
  `Papers.arxiv_2403_03330.expectedFirstEmptyTime_ge_succ_mul_one_sub_bennett`:
  binomial coupling and unconditional Bennett/Chernoff lower bounds on `expectedFirstEmptyTime`.
- `Papers.arxiv_2403_03330.chernoffError`,
  `Papers.arxiv_2403_03330.chernoffError_pos`,
  `Papers.arxiv_2403_03330.chernoffError_nonneg`,
  `Papers.arxiv_2403_03330.expectedFirstEmptyTime_ge_chernoff_hoeffding`,
  `Papers.arxiv_2403_03330.expectedFirstEmptyTime_ge_explicit_omega`,
  `Papers.arxiv_2403_03330.expectedFirstEmptyTime_div_mul_min_tendsto_one`:
  repaired Chernoff–Hoeffding lemma, explicit non-asymptotic lower bounds, and asymptotic ratio
  convergence to `1`.

## Source correspondence

Compiled TeX references in `arXiv:2403.03330`:
- `chernof-stuff.tex` (lines 19–27): recursive heuristic approximation $\hat{h}$ (`activeCount`,
  `activeMin`, `approxGamma`, `approxHappy`).
- `chernof-stuff.tex` (lines 57–62): `\label{lemma:prob-inequality}` combined with minimum-stock
  symmetry (`prob_firstEmptyType_and_firstEmptyTime_le_le_min`).
- `chernof-stuff.tex` (lines 72–81, 83–141): repaired `\label{lemma:chernoff-hoeffding}`
  (`chernoffError`, `chernoffError_pos`, `expectedFirstEmptyTime_ge_chernoff_hoeffding`).
- `chernof-stuff.tex` (lines 145–149): `\label{cor:chernof}`
  (`expectedFirstEmptyTime_ge_explicit_omega`, `expectedFirstEmptyTime_div_mul_min_tendsto_one`).

## Formalization notes

In `chernof-stuff.tex` (`\label{lemma:chernoff-hoeffding}`, lines 78–79), the statement writes
`0 \ge \delta \ge (K - 2)(\sqrt{3\ln K \cdot (2 n_m + 3\ln K)} - 3\ln K)`, whereas for
`3 \le K` and `0 < n_m` the right-hand side `chernoffError K n_m` is strictly positive
(`chernoffError_pos`), matching `\delta \ge \dots` in the proof (lines 135–138). In addition,
replacing the paper's two-sided Chernoff step with the valid rational upper-tail bound requires
`\delta_n \le 3 / 2`, ensured here under the explicit regime hypothesis
`K = 2 ∨ 12 * Real.log K \le minStock hK0 n₀`, and the lower expectation step uses
`(n + 1) * \Pr[\tau > n]` so that `K * n_m - x < n + 1` compensates for flooring `n`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2403_03330

/-! ### Heuristic recursive approximation $\hat{h}$ -/

/-- Number of active goodie types in `x` with stock at least `1`. -/
def activeCount {K : ℕ} (x : Fin K → ℝ) : ℕ :=
  (Finset.univ.filter fun i ↦ 1 ≤ x i).card

/-- Definitional unfolding of `activeCount`. -/
theorem activeCount_def {K : ℕ} (x : Fin K → ℝ) :
    activeCount x = (Finset.univ.filter fun i ↦ 1 ≤ x i).card := rfl

/-- On the zero stock vector, `activeCount` vanishes. -/
@[simp, grind =]
theorem activeCount_zero {K : ℕ} : activeCount (fun _ : Fin K ↦ (0 : ℝ)) = 0 := by
  rw [activeCount_def]
  simp

/-- Minimum stock among active goodie types (`1 ≤ x i`), defaulting to `0` when none is active. -/
def activeMin {K : ℕ} (x : Fin K → ℝ) : ℝ :=
  if h : (Finset.univ.filter fun i ↦ 1 ≤ x i).Nonempty then
    (Finset.univ.filter fun i ↦ 1 ≤ x i).inf' h x
  else
    0

/-- Definitional unfolding of `activeMin`. -/
theorem activeMin_def {K : ℕ} (x : Fin K → ℝ) :
    activeMin x =
      if h : (Finset.univ.filter fun i ↦ 1 ≤ x i).Nonempty then
        (Finset.univ.filter fun i ↦ 1 ≤ x i).inf' h x
      else
        0 := rfl

/-- On the zero stock vector, `activeMin` vanishes. -/
@[simp, grind =]
theorem activeMin_zero {K : ℕ} : activeMin (fun _ : Fin K ↦ (0 : ℝ)) = 0 := by
  rw [activeMin_def]
  simp

/-- When `1 ≤ x i`, `activeMin x ≤ x i`. -/
theorem activeMin_le {K : ℕ} {x : Fin K → ℝ} {i : Fin K} (hi : 1 ≤ x i) :
    activeMin x ≤ x i := by
  have hmem : i ∈ Finset.univ.filter fun j ↦ 1 ≤ x j :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  have hne : (Finset.univ.filter fun j ↦ 1 ≤ x j).Nonempty := ⟨i, hmem⟩
  rw [activeMin_def, dite_eq_left hne]
  exact Finset.inf'_le x hmem

/-- When at least one coordinate satisfies `1 ≤ x i`, `1 ≤ activeMin x` and some active coordinate
attains `activeMin x`. -/
theorem exists_eq_activeMin {K : ℕ} {x : Fin K → ℝ}
    (h : (Finset.univ.filter fun i ↦ 1 ≤ x i).Nonempty) :
    1 ≤ activeMin x ∧ ∃ i, 1 ≤ x i ∧ x i = activeMin x := by
  rw [activeMin_def, dite_eq_left h]
  obtain ⟨i, hi_mem, hi_eq⟩ := Finset.exists_mem_eq_inf' h x
  have hi : 1 ≤ x i := (Finset.mem_filter.mp hi_mem).2
  refine ⟨?_, i, hi, hi_eq.symm⟩
  rw [← hi_eq] at hi
  exact hi

/-- One-step approximation $\gamma(x) = S \cdot \min_{i \in S} x_i$ over active types
(`1 ≤ x i`), agreeing with `K * min_i x_i` when all `K` coordinates satisfy `1 ≤ x i`. -/
def approxGamma {K : ℕ} (x : Fin K → ℝ) : ℝ :=
  (activeCount x : ℝ) * activeMin x

/-- Definitional unfolding of `approxGamma`. -/
theorem approxGamma_def {K : ℕ} (x : Fin K → ℝ) :
    approxGamma x = (activeCount x : ℝ) * activeMin x := rfl

/-- On the zero stock vector, `approxGamma` vanishes. -/
@[simp, grind =]
theorem approxGamma_zero {K : ℕ} : approxGamma (fun _ : Fin K ↦ (0 : ℝ)) = 0 := by
  rw [approxGamma_def, activeCount_zero, Nat.cast_zero, zero_mul]

/-- When `0 < K` and every coordinate satisfies `1 ≤ x i`, `approxGamma x` equals
`K * min_i x_i`. -/
theorem approxGamma_eq_mul_min_of_one_le {K : ℕ} (hK : 0 < K) {x : Fin K → ℝ}
    (hx : ∀ i : Fin K, 1 ≤ x i) :
    approxGamma x =
      (K : ℝ) * Finset.univ.inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ x := by
  have hfilt : (Finset.univ.filter fun i : Fin K ↦ 1 ≤ x i) = Finset.univ := by
    ext i
    simp [hx i]
  have hcnt : activeCount x = K := by
    rw [activeCount_def, hfilt, Finset.card_univ, Fintype.card_fin]
  have hne : (Finset.univ.filter fun i : Fin K ↦ 1 ≤ x i).Nonempty := by
    rw [hfilt]
    exact ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  rw [approxGamma_def, hcnt, activeMin_def, dite_eq_left hne]
  congr 1
  simp [hfilt]

private lemma activeCount_step_lt {K : ℕ} {x : Fin K → ℝ} (h : 1 < activeCount x) :
    activeCount (fun i ↦ max 0 (x i - approxGamma x / activeCount x)) < activeCount x := by
  let s : Finset (Fin K) := Finset.univ.filter fun i ↦ 1 ≤ x i
  have hs_card : 1 < s.card := by simpa [activeCount_def] using h
  have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
  have hcnt_ne : (activeCount x : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : activeCount x ≠ 0)
  have hstep_eq : approxGamma x / activeCount x = activeMin x := by
    rw [approxGamma_def, mul_div_cancel_left₀ _ hcnt_ne]
  obtain ⟨hmin_ge1, i₀, hi₀, hi₀_eq⟩ := exists_eq_activeMin hs_ne
  let x' : Fin K → ℝ := fun i ↦ max 0 (x i - approxGamma x / activeCount x)
  let s' : Finset (Fin K) := Finset.univ.filter fun i ↦ 1 ≤ x' i
  have hsub : s' ⊆ s := by
    intro j hj
    have hj1 : 1 ≤ x' j := (Finset.mem_filter.mp hj).2
    have hxj : 1 ≤ x j - activeMin x := by
      simpa [x', hstep_eq, show ¬(1 ≤ (0 : ℝ)) by norm_num] using hj1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, by linarith⟩
  have hi₀_mem : i₀ ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩
  have hi₀_not : i₀ ∉ s' := by
    intro hmem
    have h1 : 1 ≤ x' i₀ := (Finset.mem_filter.mp hmem).2
    simp only [x', hstep_eq, hi₀_eq, sub_self, max_self] at h1
    linarith
  have hssub : s' ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ hi₀_not (heq ▸ hi₀_mem)⟩
  simpa [activeCount_def, s, s', x'] using Finset.card_lt_card hssub

/-- Heuristic recursive approximation $\hat{h}(x)$ (`chernof-stuff.tex` lines 19–27): while more
than one type has stock at least `1`, add `approxGamma x` and recurse after subtracting
`approxGamma x / activeCount x = activeMin x` truncated at `0`. -/
def approxHappy {K : ℕ} (x : Fin K → ℝ) : ℝ :=
  if 1 < activeCount x then
    approxGamma x + approxHappy (fun i ↦ max 0 (x i - approxGamma x / activeCount x))
  else
    0
termination_by activeCount x
decreasing_by
  rename_i h
  exact activeCount_step_lt h

/-- Definitional unfolding of `approxHappy`. -/
theorem approxHappy_def {K : ℕ} (x : Fin K → ℝ) :
    approxHappy x =
      if 1 < activeCount x then
        approxGamma x + approxHappy (fun i ↦ max 0 (x i - approxGamma x / activeCount x))
      else
        0 := by
  rw [approxHappy]

/-- Base case of `approxHappy` when at most one type has stock at least `1`. -/
theorem approxHappy_of_activeCount_le_one {K : ℕ} {x : Fin K → ℝ} (h : activeCount x ≤ 1) :
    approxHappy x = 0 := by
  rw [approxHappy_def, ite_eq_right (Nat.not_lt.mpr h)]

/-- Recursive step of `approxHappy` when more than one type has stock at least `1`. -/
theorem approxHappy_step {K : ℕ} {x : Fin K → ℝ} (h : 1 < activeCount x) :
    approxHappy x =
      approxGamma x + approxHappy (fun i ↦ max 0 (x i - approxGamma x / activeCount x)) := by
  rw [approxHappy_def, ite_eq_left h]

/-- On the zero stock vector, `approxHappy` vanishes. -/
@[simp, grind =]
theorem approxHappy_zero {K : ℕ} : approxHappy (fun _ : Fin K ↦ (0 : ℝ)) = 0 := by
  rw [approxHappy_of_activeCount_le_one]
  simp

/-- `approxHappy x` is nonnegative for every `x : Fin K → ℝ`. -/
theorem approxHappy_nonneg {K : ℕ} (x : Fin K → ℝ) : 0 ≤ approxHappy x := by
  suffices h : ∀ m : ℕ, ∀ y : Fin K → ℝ, activeCount y ≤ m → 0 ≤ approxHappy y from
    h (activeCount x) x le_rfl
  intro m
  induction m with
  | zero =>
    intro y hy
    rw [approxHappy_of_activeCount_le_one (by omega)]
  | succ m ih =>
    intro y hy
    by_cases hgt : 1 < activeCount y
    · rw [approxHappy_step hgt]
      have hne : (Finset.univ.filter fun i : Fin K ↦ 1 ≤ y i).Nonempty := by
        rw [← Finset.card_pos, ← activeCount_def]
        omega
      have hmin_nn : 0 ≤ activeMin y := by
        linarith [(exists_eq_activeMin hne).1]
      have hgamma_nn : 0 ≤ approxGamma y := by
        rw [approxGamma_def]
        exact mul_nonneg (Nat.cast_nonneg _) hmin_nn
      have hdec := activeCount_step_lt hgt
      exact add_nonneg hgamma_nn (ih _ (by omega))
    · rw [approxHappy_of_activeCount_le_one (Nat.not_lt.mp hgt)]

/-- Evaluation of `approxHappy` on a uniform vector with `1 < K` and `1 ≤ c`:
`approxHappy (fun _ ↦ c) = K * c`. -/
theorem approxHappy_const {K : ℕ} (hK : 1 < K) {c : ℝ} (hc : 1 ≤ c) :
    approxHappy (fun _ : Fin K ↦ c) = (K : ℝ) * c := by
  have hK0 : 0 < K := Nat.zero_lt_of_lt hK
  have hfilt : (Finset.univ.filter fun _ : Fin K ↦ 1 ≤ c) = Finset.univ := by
    ext i
    simp [hc]
  have hcnt : activeCount (fun _ : Fin K ↦ c) = K := by
    rw [activeCount_def, hfilt, Finset.card_univ, Fintype.card_fin]
  have hgamma : approxGamma (fun _ : Fin K ↦ c) = (K : ℝ) * c := by
    rw [approxGamma_eq_mul_min_of_one_le hK0 (fun _ ↦ hc)]
    congr 1
    refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ ⟨0, hK0⟩)) ?_
    exact Finset.le_inf' _ _ fun _ _ ↦ le_rfl
  have hgt : 1 < activeCount (fun _ : Fin K ↦ c) := by
    rw [hcnt]
    exact hK
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK0.ne'
  have hzero : (fun _ : Fin K ↦ max 0 (c - approxGamma (fun _ : Fin K ↦ c) /
      activeCount (fun _ : Fin K ↦ c))) = fun _ ↦ (0 : ℝ) := by
    ext i
    rw [hgamma, hcnt, mul_div_cancel_left₀ _ hK_ne, sub_self, max_self]
  rw [approxHappy_step hgt, hzero, hgamma, approxHappy_zero, add_zero]

/-- Benchmark evaluation of `approxHappy` on the four-type uniform vector `(300, 300, 300, 300)`. -/
theorem approxHappy_four_300 : approxHappy (fun _ : Fin 4 ↦ (300 : ℝ)) = 1200 := by
  have h := approxHappy_const (K := 4) (by omega) (c := 300) (by norm_num)
  norm_num at h
  exact h

/-- Benchmark evaluation of `approxHappy` on Figure 1 of the paper (`(3, 4, 2)`). -/
theorem approxHappy_fig_ex1 : approxHappy (![3, 4, 2] : Fin 3 → ℝ) = 8 := by
  have h1 : activeCount (![3, 4, 2] : Fin 3 → ℝ) = 3 := by
    rw [activeCount_def]
    have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ 1 ≤ (![3, 4, 2] : Fin 3 → ℝ) i) =
        Finset.univ := by
      ext i
      fin_cases i <;> norm_num
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  have hg1 : approxGamma (![3, 4, 2] : Fin 3 → ℝ) = 6 := by
    rw [approxGamma_eq_mul_min_of_one_le (by omega) (fun i ↦ by fin_cases i <;> norm_num)]
    have hinf : Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ (![3, 4, 2] : Fin 3 → ℝ) = 2 := by
      refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ 2)) ?_
      refine Finset.le_inf' _ _ fun i _ ↦ ?_
      fin_cases i <;> norm_num
    rw [hinf]
    norm_num
  have hnext1 : (fun i : Fin 3 ↦ max 0 ((![3, 4, 2] : Fin 3 → ℝ) i -
      approxGamma (![3, 4, 2] : Fin 3 → ℝ) / activeCount (![3, 4, 2] : Fin 3 → ℝ))) =
      ![1, 2, 0] := by
    rw [hg1, h1]
    ext i
    fin_cases i <;> norm_num
  have h2 : activeCount (![1, 2, 0] : Fin 3 → ℝ) = 2 := by
    rw [activeCount_def]
    have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ 1 ≤ (![1, 2, 0] : Fin 3 → ℝ) i) = {0, 1} := by
      ext i
      fin_cases i <;> norm_num
    rw [hfilt]
    decide
  have hg2 : approxGamma (![1, 2, 0] : Fin 3 → ℝ) = 2 := by
    rw [approxGamma_def, h2, activeMin_def]
    have hne : (Finset.univ.filter fun i : Fin 3 ↦ 1 ≤ (![1, 2, 0] : Fin 3 → ℝ) i).Nonempty := by
      rw [← Finset.card_pos, ← activeCount_def, h2]
      omega
    rw [dite_eq_left hne]
    have hinf : (Finset.univ.filter fun i : Fin 3 ↦ 1 ≤ (![1, 2, 0] : Fin 3 → ℝ) i).inf'
        hne (![1, 2, 0] : Fin 3 → ℝ) = 1 := by
      refine le_antisymm ?_ ?_
      · exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by norm_num⟩)
      · refine Finset.le_inf' _ _ fun i hi ↦ ?_
        have hi' := (Finset.mem_filter.mp hi).2
        fin_cases i
        · norm_num
        · norm_num
        · norm_num at hi'
    rw [hinf]
    norm_num
  have hnext2 : (fun i : Fin 3 ↦ max 0 ((![1, 2, 0] : Fin 3 → ℝ) i -
      approxGamma (![1, 2, 0] : Fin 3 → ℝ) / activeCount (![1, 2, 0] : Fin 3 → ℝ))) =
      ![0, 1, 0] := by
    rw [hg2, h2]
    ext i
    fin_cases i <;> norm_num
  have h3 : activeCount (![0, 1, 0] : Fin 3 → ℝ) = 1 := by
    rw [activeCount_def]
    have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ 1 ≤ (![0, 1, 0] : Fin 3 → ℝ) i) = {1} := by
      ext i
      fin_cases i <;> norm_num
    rw [hfilt, Finset.card_singleton]
  rw [approxHappy_step (by omega), hnext1, hg1, approxHappy_step (by omega), hnext2, hg2,
    approxHappy_of_activeCount_le_one (by omega)]
  norm_num

/-! ### First-emptying tail bounds via Bennett and multiplicative Chernoff -/

private lemma prob_firstEmptyType_and_firstEmptyTime_le_eq_of_eq {K : ℕ} (hK : 1 < K)
    {n₀ : Fin K → ℕ} (hpos : ∀ c, 0 < n₀ c) {i m : Fin K} (heq : n₀ i = n₀ m) (t : ℕ) :
    (assortmentLaw n₀).real
        {ω | firstEmptyType (Nat.zero_lt_of_lt hK) ω = i ∧ firstEmptyTime ω ≤ t} =
      (assortmentLaw n₀).real
        {ω | firstEmptyType (Nat.zero_lt_of_lt hK) ω = m ∧ firstEmptyTime ω ≤ t} := by
  have hK0 := Nat.zero_lt_of_lt hK
  let σ : Fin K ≃ Fin K := Equiv.swap i m
  have hn₀_σ : n₀ ∘ σ = n₀ := by
    ext c
    by_cases hci : c = i
    · subst hci; simp [σ, heq]
    · by_cases hcm : c = m
      · subst hcm; simp [σ, heq]
      · simp [σ, Equiv.swap_apply_of_ne_of_ne hci hcm]
  let Φ : (ℕ → Fin K → ℕ) → (ℕ → Fin K → ℕ) := fun ω s ↦ (ω s) ∘ σ
  have hΦ_meas : Measurable Φ :=
    Measurable.of_eval fun s ↦
      (measurable_of_countable (fun x : Fin K → ℕ ↦ x ∘ σ)).comp (measurable_pi_apply s)
  let Em : Set (ℕ → Fin K → ℕ) :=
    {π | firstEmptyType hK0 π = m ∧ firstEmptyTime π ≤ t}
  let Ei : Set (ℕ → Fin K → ℕ) :=
    {ω | firstEmptyType hK0 ω = i ∧ firstEmptyTime ω ≤ t}
  have hEm_meas : MeasurableSet Em :=
    (measurable_firstEmptyType hK0 (measurableSet_singleton m)).inter
      (measurable_firstEmptyTime measurableSet_Iic)
  have hlaw : (assortmentLaw n₀).map Φ = assortmentLaw n₀ := by
    rw [assortmentLaw_map_comp_equiv n₀ σ, hn₀_σ]
  have hpre_ae : Φ ⁻¹' Em =ᵐ[assortmentLaw n₀] Ei := by
    filter_upwards [ae_validPath_assortmentLaw n₀] with ω hω
    have htime : firstEmptyTime (Φ ω) = firstEmptyTime ω := by
      rw [firstEmptyTime_def, firstEmptyTime_def]
      congr 1
      ext s
      simp only [Set.mem_ofPred_eq, Φ, Function.comp_apply]
      exact ⟨fun ⟨a, ha⟩ ↦ ⟨σ a, ha⟩, fun ⟨b, hb⟩ ↦ ⟨σ.symm b, by simpa using hb⟩⟩
    have huniq := (unique_empty_at_firstEmptyTime_of_validPath hK hpos hω).1
    have hzero := (unique_empty_at_firstEmptyTime_of_validPath hK hpos hω).2
    have hω0 : ω 0 = n₀ := (validPath_def n₀ ω).mp hω |>.1
    have hfilter : Finset.univ.filter
        (fun d : Fin K ↦ 0 < (Φ ω) 0 d ∧ (Φ ω) (firstEmptyTime (Φ ω)) d = 0) =
        {σ.symm (firstEmptyType hK0 ω)} := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, htime, Φ,
        Function.comp_apply, hω0]
      constructor
      · rintro ⟨_, hd0⟩
        exact (Equiv.eq_symm_apply σ).mpr (huniq.unique hd0 hzero)
      · intro hd
        rw [hd, Equiv.apply_symm_apply]
        exact ⟨hpos _, hzero⟩
    have htype : firstEmptyType hK0 (Φ ω) = σ.symm (firstEmptyType hK0 ω) := by
      rw [firstEmptyType_def]
      split_ifs with hne
      · simp [hfilter]
      · rw [hfilter] at hne
        exact absurd ⟨_, Finset.mem_singleton_self _⟩ hne
    have hm_iff : σ.symm (firstEmptyType hK0 ω) = m ↔ firstEmptyType hK0 ω = i := by
      rw [Equiv.symm_apply_eq]
      simp [σ]
    simp only [Set.mem_preimage, Em, Ei, Set.mem_ofPred_eq, htime, htype,
      hm_iff]
  calc
    (assortmentLaw n₀).real Ei = (assortmentLaw n₀).real (Φ ⁻¹' Em) :=
      (measureReal_congr hpre_ae).symm
    _ = ((assortmentLaw n₀).map Φ).real Em := by
      rw [measureReal_def, measureReal_def, Measure.map_apply hΦ_meas hEm_meas]
    _ = (assortmentLaw n₀).real Em := by rw [hlaw]

/-- Every goodie type `i` is at most as likely as a minimum-stock type `m` to be the first type
to empty by time `t`. -/
theorem prob_firstEmptyType_and_firstEmptyTime_le_le_min {K : ℕ} (hK : 1 < K)
    {n₀ : Fin K → ℕ} (hpos : ∀ c, 0 < n₀ c) {m : Fin K}
    (hm : n₀ m = minStock (Nat.zero_lt_of_lt hK) n₀) (i : Fin K) (t : ℕ) :
    (assortmentLaw n₀).real
        {ω | firstEmptyType (Nat.zero_lt_of_lt hK) ω = i ∧ firstEmptyTime ω ≤ t} ≤
      (assortmentLaw n₀).real
        {ω | firstEmptyType (Nat.zero_lt_of_lt hK) ω = m ∧ firstEmptyTime ω ≤ t} := by
  have hle : n₀ m ≤ n₀ i := hm.symm ▸ minStock_le (Nat.zero_lt_of_lt hK) n₀ i
  rcases hle.eq_or_lt with heq | hlt
  · exact (prob_firstEmptyType_and_firstEmptyTime_le_eq_of_eq hK hpos heq.symm t).le
  · exact prob_firstEmptyType_and_firstEmptyTime_le_ge hK hpos hlt t

/-- Union and binomial coupling bound on the cumulative first-emptying probability:
`P[firstEmptyTime ≤ n] ≤ K * P[min_c n₀ c ≤ drawCount m n]` when `n₀ m = min_c n₀ c`. -/
theorem prob_firstEmptyTime_le_le_K_mul_bin {K : ℕ} (hK : 1 < K) {n₀ : Fin K → ℕ}
    (hpos : ∀ c, 0 < n₀ c) {m : Fin K}
    (hm : n₀ m = minStock (Nat.zero_lt_of_lt hK) n₀) (n : ℕ) :
    (assortmentLaw n₀).real {ω | firstEmptyTime ω ≤ n} ≤
      (K : ℝ) * (uniformDraws (Nat.zero_lt_of_lt hK)).real
        {ω | minStock (Nat.zero_lt_of_lt hK) n₀ ≤ drawCount m n ω} := by
  have hK0 := Nat.zero_lt_of_lt hK
  have hunion : {ω : ℕ → Fin K → ℕ | firstEmptyTime ω ≤ n} =
      ⋃ i ∈ (Finset.univ : Finset (Fin K)),
        {ω | firstEmptyType hK0 ω = i ∧ firstEmptyTime ω ≤ n} := by
    ext ω
    simp
  have hdisj : ((Finset.univ : Finset (Fin K)) : Set (Fin K)).PairwiseDisjoint
      (fun i : Fin K ↦ {ω : ℕ → Fin K → ℕ |
        firstEmptyType hK0 ω = i ∧ firstEmptyTime ω ≤ n}) :=
    fun i₁ _ i₂ _ hne ↦ Set.disjoint_left.mpr fun ω ⟨h₁, _⟩ ⟨h₂, _⟩ ↦ hne (h₁.symm.trans h₂)
  have hmeas : ∀ i ∈ (Finset.univ : Finset (Fin K)), MeasurableSet
      {ω : ℕ → Fin K → ℕ | firstEmptyType hK0 ω = i ∧ firstEmptyTime ω ≤ n} := fun i _ ↦
    ((measurable_firstEmptyType hK0) (measurableSet_singleton i)).inter
      (measurable_firstEmptyTime measurableSet_Iic)
  calc
    (assortmentLaw n₀).real {ω | firstEmptyTime ω ≤ n}
      = ∑ i : Fin K, (assortmentLaw n₀).real
          {ω | firstEmptyType hK0 ω = i ∧ firstEmptyTime ω ≤ n} := by
        rw [hunion, measureReal_biUnion_finset hdisj hmeas (fun _ _ ↦ measure_ne_top _ _)]
    _ ≤ ∑ _i : Fin K, (assortmentLaw n₀).real
          {ω | firstEmptyType hK0 ω = m ∧ firstEmptyTime ω ≤ n} :=
        Finset.sum_le_sum fun i _ ↦ prob_firstEmptyType_and_firstEmptyTime_le_le_min hK hpos hm i n
    _ = (K : ℝ) * (assortmentLaw n₀).real
          {ω | firstEmptyType hK0 ω = m ∧ firstEmptyTime ω ≤ n} := by
        simp
    _ ≤ (K : ℝ) * (uniformDraws hK0).real {ω | n₀ m ≤ drawCount m n ω} := by
        exact mul_le_mul_of_nonneg_left
          (prob_firstEmptyType_and_firstEmptyTime_le_le_bin hK hpos m n) (Nat.cast_nonneg K)
    _ = (K : ℝ) * (uniformDraws hK0).real {ω | minStock hK0 n₀ ≤ drawCount m n ω} := by
        simp [hm]

/-- Unconditional Bennett-rate tail bound on the first emptying time: for `1 < K`, positive
initial stocks, and `0 < n ≤ K * min_c n₀ c`, letting `μ = n / K` and `δ = min_c n₀ c / μ - 1`,
`P[firstEmptyTime ≤ n] ≤ K * exp (-μ * bennettRate δ)`. -/
theorem prob_firstEmptyTime_le_le_bennett {K : ℕ} (hK : 1 < K) {n₀ : Fin K → ℕ}
    (hpos : ∀ c, 0 < n₀ c) {n : ℕ} (hn_pos : 0 < n)
    (hn_le : (n : ℝ) ≤ (K : ℝ) * (minStock (Nat.zero_lt_of_lt hK) n₀ : ℝ)) :
    (assortmentLaw n₀).real {ω | firstEmptyTime ω ≤ n} ≤
      (K : ℝ) * Real.exp (-((n : ℝ) / (K : ℝ)) *
        bennettRate ((minStock (Nat.zero_lt_of_lt hK) n₀ : ℝ) / ((n : ℝ) / (K : ℝ)) - 1)) := by
  have hK0 := Nat.zero_lt_of_lt hK
  obtain ⟨m, hm⟩ := exists_eq_minStock hK0 n₀
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK0
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  set μ : ℝ := (n : ℝ) / (K : ℝ)
  have hμ_pos : 0 < μ := div_pos hn_real hK_pos
  have hμ_le : μ ≤ (minStock hK0 n₀ : ℝ) :=
    (div_le_iff₀ hK_pos).mpr (by simpa [mul_comm] using hn_le)
  set δ : ℝ := (minStock hK0 n₀ : ℝ) / μ - 1
  have hδ : 0 ≤ δ := sub_nonneg.mpr ((one_le_div hμ_pos).mpr hμ_le)
  let p : unitInterval :=
    ⟨(K : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg K), inv_le_one_of_one_le₀ (by exact_mod_cast hK0)⟩
  have hpn : (p : ℝ) * (n : ℝ) = μ := by
    change (K : ℝ)⁻¹ * (n : ℝ) = (n : ℝ) / (K : ℝ)
    ring
  have hthresh : (1 + δ) * ((p : ℝ) * (n : ℝ)) = (minStock hK0 n₀ : ℝ) := by
    rw [hpn]
    have h1d : 1 + δ = (minStock hK0 n₀ : ℝ) / μ := by dsimp [δ]; ring
    rw [h1d, div_mul_cancel₀ _ hμ_pos.ne']
  have hset : {ω : ℕ → Fin K | minStock hK0 n₀ ≤ drawCount m n ω} =
      {ω : ℕ → Fin K | (1 + δ) * μ ≤ (drawCount m n ω : ℝ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, ← hpn, hthresh]
    exact Nat.cast_le.symm
  have hbin := measureReal_ge_one_add_mul_le_exp_bennettRate_of_hasLaw_binomial
    (hasLaw_drawCount_binomial hK0 m n) hδ
  rw [hpn, ← hset] at hbin
  exact (prob_firstEmptyTime_le_le_K_mul_bin hK hpos hm n).trans
    (mul_le_mul_of_nonneg_left hbin (Nat.cast_nonneg K))

/-- Unconditional rational Chernoff upper bound on `P[firstEmptyTime ≤ n]` for `1 < K`,
positive initial stocks, and `0 < n ≤ K * min_c n₀ c`. -/
theorem prob_firstEmptyTime_le_le_chernoff {K : ℕ} (hK : 1 < K) {n₀ : Fin K → ℕ}
    (hpos : ∀ c, 0 < n₀ c) {n : ℕ} (hn_pos : 0 < n)
    (hn_le : (n : ℝ) ≤ (K : ℝ) * (minStock (Nat.zero_lt_of_lt hK) n₀ : ℝ)) :
    (assortmentLaw n₀).real {ω | firstEmptyTime ω ≤ n} ≤
      (K : ℝ) * Real.exp (-((n : ℝ) / (K : ℝ)) *
        ((minStock (Nat.zero_lt_of_lt hK) n₀ : ℝ) / ((n : ℝ) / (K : ℝ)) - 1) ^ 2 /
          (2 + 2 * ((minStock (Nat.zero_lt_of_lt hK) n₀ : ℝ) / ((n : ℝ) / (K : ℝ)) - 1) / 3)) := by
  have hK0 := Nat.zero_lt_of_lt hK
  obtain ⟨m, hm⟩ := exists_eq_minStock hK0 n₀
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK0
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  set μ : ℝ := (n : ℝ) / (K : ℝ)
  have hμ_pos : 0 < μ := div_pos hn_real hK_pos
  have hμ_le : μ ≤ (minStock hK0 n₀ : ℝ) :=
    (div_le_iff₀ hK_pos).mpr (by simpa [mul_comm] using hn_le)
  set δ : ℝ := (minStock hK0 n₀ : ℝ) / μ - 1
  have hδ : 0 ≤ δ := sub_nonneg.mpr ((one_le_div hμ_pos).mpr hμ_le)
  let p : unitInterval :=
    ⟨(K : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg K), inv_le_one_of_one_le₀ (by exact_mod_cast hK0)⟩
  have hpn : (p : ℝ) * (n : ℝ) = μ := by
    change (K : ℝ)⁻¹ * (n : ℝ) = (n : ℝ) / (K : ℝ)
    ring
  have hthresh : (1 + δ) * ((p : ℝ) * (n : ℝ)) = (minStock hK0 n₀ : ℝ) := by
    rw [hpn]
    have h1d : 1 + δ = (minStock hK0 n₀ : ℝ) / μ := by dsimp [δ]; ring
    rw [h1d, div_mul_cancel₀ _ hμ_pos.ne']
  have hset : {ω : ℕ → Fin K | minStock hK0 n₀ ≤ drawCount m n ω} =
      {ω : ℕ → Fin K | (1 + δ) * μ ≤ (drawCount m n ω : ℝ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, ← hpn, hthresh]
    exact Nat.cast_le.symm
  have hbin := measureReal_ge_one_add_mul_le_exp_of_hasLaw_binomial
    (hasLaw_drawCount_binomial hK0 m n) hδ
  rw [hpn, ← hset] at hbin
  exact (prob_firstEmptyTime_le_le_K_mul_bin hK hpos hm n).trans
    (mul_le_mul_of_nonneg_left hbin (Nat.cast_nonneg K))

/-- Markov-type lower bound `((n : ℝ) + 1) * P[n < firstEmptyTime] ≤ expectedFirstEmptyTime n₀`
for every `n : ℕ` and initial assortment `n₀`. -/
theorem succ_mul_one_sub_prob_firstEmptyTime_le_expectedFirstEmptyTime {K : ℕ}
    (n₀ : Fin K → ℕ) (n : ℕ) :
    ((n : ℝ) + 1) * (1 - (assortmentLaw n₀).real {ω | firstEmptyTime ω ≤ n}) ≤
      expectedFirstEmptyTime n₀ := by
  have hmeas_le : MeasurableSet {ω : ℕ → Fin K → ℕ | firstEmptyTime ω ≤ n} :=
    measurable_firstEmptyTime measurableSet_Iic
  have hcompl : {ω : ℕ → Fin K → ℕ | n < firstEmptyTime ω} =
      {ω : ℕ → Fin K → ℕ | firstEmptyTime ω ≤ n}ᶜ := by
    ext ω
    simp [not_le]
  have hprob : (assortmentLaw n₀).real {ω | n < firstEmptyTime ω} =
      1 - (assortmentLaw n₀).real {ω | firstEmptyTime ω ≤ n} := by
    rw [hcompl, measureReal_compl hmeas_le, probReal_univ]
  have hpt : ∀ ω : ℕ → Fin K → ℕ,
      {ω | n < firstEmptyTime ω}.indicator (fun _ ↦ ((n : ℝ) + 1)) ω ≤
        (firstEmptyTime ω : ℝ) := by
    intro ω
    by_cases hgt : n < firstEmptyTime ω
    · rw [Set.indicator_of_mem hgt]
      exact_mod_cast Nat.succ_le_of_lt hgt
    · rw [Set.indicator_of_notMem hgt]
      exact Nat.cast_nonneg _
  have hint_ind : Integrable
      ({ω : ℕ → Fin K → ℕ | n < firstEmptyTime ω}.indicator (fun _ ↦ ((n : ℝ) + 1)))
      (assortmentLaw n₀) :=
    (integrable_const _).indicator (hcompl ▸ hmeas_le.compl)
  calc
    ((n : ℝ) + 1) * (1 - (assortmentLaw n₀).real {ω | firstEmptyTime ω ≤ n})
      = (assortmentLaw n₀).real {ω | n < firstEmptyTime ω} * ((n : ℝ) + 1) := by
        rw [hprob, mul_comm]
    _ = ∫ ω, {ω | n < firstEmptyTime ω}.indicator (fun _ ↦ ((n : ℝ) + 1)) ω
          ∂(assortmentLaw n₀) := by
        rw [integral_indicator_const _ (hcompl ▸ hmeas_le.compl), smul_eq_mul]
    _ ≤ ∫ ω, (firstEmptyTime ω : ℝ) ∂(assortmentLaw n₀) :=
        integral_mono hint_ind (integrable_firstEmptyTime n₀) hpt
    _ = expectedFirstEmptyTime n₀ := (expectedFirstEmptyTime_def n₀).symm

/-- Unconditional lower bound on `expectedFirstEmptyTime` via Bennett's inequality: for any
`1 < K`, positive initial stocks, and `0 < n ≤ K * min_c n₀ c`,
`(n + 1) * (1 - K * exp (-(n / K) * bennettRate (min_c n₀ c / (n / K) - 1))) ≤ E[τ]`. -/
theorem expectedFirstEmptyTime_ge_succ_mul_one_sub_bennett {K : ℕ} (hK : 1 < K)
    {n₀ : Fin K → ℕ} (hpos : ∀ c, 0 < n₀ c) {n : ℕ} (hn_pos : 0 < n)
    (hn_le : (n : ℝ) ≤ (K : ℝ) * (minStock (Nat.zero_lt_of_lt hK) n₀ : ℝ)) :
    ((n : ℝ) + 1) * (1 - (K : ℝ) * Real.exp (-((n : ℝ) / (K : ℝ)) *
      bennettRate ((minStock (Nat.zero_lt_of_lt hK) n₀ : ℝ) /
        ((n : ℝ) / (K : ℝ)) - 1))) ≤ expectedFirstEmptyTime n₀ := by
  calc
    ((n : ℝ) + 1) * (1 - (K : ℝ) * Real.exp (-((n : ℝ) / (K : ℝ)) *
        bennettRate ((minStock (Nat.zero_lt_of_lt hK) n₀ : ℝ) / ((n : ℝ) / (K : ℝ)) - 1)))
      ≤ ((n : ℝ) + 1) * (1 - (assortmentLaw n₀).real {ω | firstEmptyTime ω ≤ n}) :=
        mul_le_mul_of_nonneg_left
          (sub_le_sub_left (prob_firstEmptyTime_le_le_bennett hK hpos hn_pos hn_le) 1)
          (by positivity)
    _ ≤ expectedFirstEmptyTime n₀ :=
        succ_mul_one_sub_prob_firstEmptyTime_le_expectedFirstEmptyTime n₀ n

/-! ### Repaired Lemma `lemma:chernoff-hoeffding` and Corollary `cor:chernof` -/

/-- Error term `(K - 2) * (√(3 ln K * (2 n_m + 3 ln K)) - 3 ln K)` in Lemma
`\label{lemma:chernoff-hoeffding}` (`chernof-stuff.tex` line 78). -/
def chernoffError (K n_m : ℕ) : ℝ :=
  ((K : ℝ) - 2) *
    (Real.sqrt (3 * Real.log (K : ℝ) * (2 * (n_m : ℝ) + 3 * Real.log (K : ℝ))) -
      3 * Real.log (K : ℝ))

/-- Definitional unfolding of `chernoffError`. -/
theorem chernoffError_def (K n_m : ℕ) :
    chernoffError K n_m =
      ((K : ℝ) - 2) *
        (Real.sqrt (3 * Real.log (K : ℝ) * (2 * (n_m : ℝ) + 3 * Real.log (K : ℝ))) -
          3 * Real.log (K : ℝ)) := rfl

/-- At `K = 2`, `chernoffError 2 n_m = 0`. -/
@[simp]
theorem chernoffError_two (n_m : ℕ) : chernoffError 2 n_m = 0 := by
  simp [chernoffError_def]

/-- For `3 ≤ K` and `0 < n_m`, `chernoffError K n_m` is strictly positive, showing why the
source paper's `0 ≥ δ ≥ chernoffError K n_m` cannot hold for `K ≥ 3, n_m ≥ 1`. -/
theorem chernoffError_pos {K n_m : ℕ} (hK : 3 ≤ K) (hn : 0 < n_m) :
    0 < chernoffError K n_m := by
  have hK2 : (0 : ℝ) < (K : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hK1 : (1 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 1 < K)
  have hL : 0 < 3 * Real.log (K : ℝ) := mul_pos (by norm_num) (Real.log_pos hK1)
  have hn_real : (0 : ℝ) < (n_m : ℝ) := Nat.cast_pos.mpr hn
  have hsq : (3 * Real.log (K : ℝ)) ^ 2 <
      3 * Real.log (K : ℝ) * (2 * (n_m : ℝ) + 3 * Real.log (K : ℝ)) := by
    nlinarith
  have hsqrt : 3 * Real.log (K : ℝ) <
      Real.sqrt (3 * Real.log (K : ℝ) * (2 * (n_m : ℝ) + 3 * Real.log (K : ℝ))) :=
    Real.lt_sqrt_of_sq_lt hsq
  rw [chernoffError_def]
  exact mul_pos hK2 (sub_pos.mpr hsqrt)

/-- For `2 ≤ K` and any `n_m : ℕ`, `0 ≤ chernoffError K n_m`. -/
theorem chernoffError_nonneg {K : ℕ} (hK : 2 ≤ K) (n_m : ℕ) : 0 ≤ chernoffError K n_m := by
  rcases hK.eq_or_lt with rfl | hK3
  · rw [chernoffError_two]
  · rcases Nat.eq_zero_or_pos n_m with rfl | hn
    · have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
      have hlog_nn : 0 ≤ 3 * Real.log (K : ℝ) := mul_nonneg (by norm_num) (Real.log_nonneg hK1)
      rw [chernoffError_def, Nat.cast_zero, mul_zero, zero_add, ← sq, Real.sqrt_sq hlog_nn,
        sub_self, mul_zero]
    · exact (chernoffError_pos hK3 hn).le

private lemma thirteen_div_twelve_lt_log_three : (13 / 12 : ℝ) < Real.log 3 := by
  have hneg : (11 / 12 : ℝ) ≤ Real.exp (-(1 / 12 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 12 : ℝ))]
  have hinv : Real.exp (1 / 12 : ℝ) ≤ 12 / 11 := by
    rw [Real.exp_neg] at hneg
    have hexp_pos : 0 < Real.exp (1 / 12 : ℝ) := Real.exp_pos _
    have hmul : (11 / 12 : ℝ) * Real.exp (1 / 12 : ℝ) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hneg hexp_pos.le
      rwa [inv_mul_cancel₀ hexp_pos.ne'] at this
    linarith
  have hexp_lt : Real.exp (13 / 12 : ℝ) < 3 := by
    calc
      Real.exp (13 / 12 : ℝ) = Real.exp 1 * Real.exp (1 / 12 : ℝ) := by
        rw [← Real.exp_add]
        norm_num
      _ < 2.7182818286 * (12 / 11 : ℝ) := by
        exact mul_lt_mul_of_pos_of_nonneg' Real.exp_one_lt_d9 hinv
          (Real.exp_pos _) (by norm_num)
      _ < 3 := by norm_num
  exact (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 3)).mpr hexp_lt

/-- **Sharp Repaired Lemma `\label{lemma:chernoff-hoeffding}`** (`chernof-stuff.tex` lines 72–81):
for `1 < K`, positive initial stocks `n₀`, under the regime `K = 2 ∨ 12 * log K ≤ minStock hK0 n₀`,
and for every `δ` with `chernoffError K (minStock hK0 n₀) ≤ δ`,
`(K - 2) * min_c n₀ c - δ ≤ expectedFirstEmptyTime n₀`. -/
theorem expectedFirstEmptyTime_ge_chernoff_hoeffding {K : ℕ} (hK : 1 < K)
    {n₀ : Fin K → ℕ} (hpos : ∀ c, 0 < n₀ c)
    (hreg : K = 2 ∨ 12 * Real.log (K : ℝ) ≤ (minStock (Nat.zero_lt_of_lt hK) n₀ : ℝ))
    {δ : ℝ} (hδ : chernoffError K (minStock (Nat.zero_lt_of_lt hK) n₀) ≤ δ) :
    ((K : ℝ) - 2) * (minStock (Nat.zero_lt_of_lt hK) n₀ : ℝ) - δ ≤
      expectedFirstEmptyTime n₀ := by
  have hK0 := Nat.zero_lt_of_lt hK
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hK) with rfl | hK_gt2
  · rw [chernoffError_two] at hδ
    have hnn := expectedFirstEmptyTime_nonneg n₀
    norm_num
    linarith
  · have hK3 : 3 ≤ K := hK_gt2
    have hreg' : 12 * Real.log (K : ℝ) ≤ (minStock hK0 n₀ : ℝ) :=
      hreg.resolve_left (by omega)
    set n_m : ℕ := minStock hK0 n₀
    have hK_real : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK3
    have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
    have hlog3 : (13 / 12 : ℝ) < Real.log (K : ℝ) :=
      thirteen_div_twelve_lt_log_three.trans_le (Real.log_le_log (by norm_num) hK_real)
    have hnm_gt13 : (13 : ℝ) < (n_m : ℝ) := by linarith
    have hnm_ge14 : 14 ≤ n_m := by
      by_contra hlt
      have : (n_m : ℝ) ≤ 13 := by exact_mod_cast (by omega : n_m ≤ 13)
      linarith
    set L : ℝ := 3 * Real.log (K : ℝ)
    have hL_pos : 0 < L := by dsimp [L]; linarith
    set r : ℝ := Real.sqrt (L * (2 * (n_m : ℝ) + L)) - L
    have hr_pos : 0 < r := by
      have hsq : L ^ 2 < L * (2 * (n_m : ℝ) + L) := by
        have hnm_pos : (0 : ℝ) < (n_m : ℝ) := by linarith
        nlinarith
      exact sub_pos.mpr (Real.lt_sqrt_of_sq_lt hsq)
    have hr_le_half : r ≤ (n_m : ℝ) / 2 := by
      have h4L : 4 * L ≤ (n_m : ℝ) := by dsimp [L]; linarith
      have hsq : L * (2 * (n_m : ℝ) + L) ≤ (L + (n_m : ℝ) / 2) ^ 2 := by nlinarith
      have hrt : Real.sqrt (L * (2 * (n_m : ℝ) + L)) ≤ L + (n_m : ℝ) / 2 :=
        Real.sqrt_le_iff.mpr ⟨by linarith, hsq⟩
      dsimp [r]
      linarith
    set x : ℝ := (K : ℝ) * r
    have hx_pos : 0 < x := mul_pos hK_pos hr_pos
    have hx_le_half : x ≤ (K : ℝ) * (n_m : ℝ) / 2 := by
      calc
        x = (K : ℝ) * r := rfl
        _ ≤ (K : ℝ) * ((n_m : ℝ) / 2) := mul_le_mul_of_nonneg_left hr_le_half hK_pos.le
        _ = (K : ℝ) * (n_m : ℝ) / 2 := by ring
    have hr_sq : r ^ 2 = 2 * L * ((n_m : ℝ) - r) := by
      have harg_nn : 0 ≤ L * (2 * (n_m : ℝ) + L) := by positivity
      have hrt_sq : (r + L) ^ 2 = L * (2 * (n_m : ℝ) + L) := by
        have heq : r + L = Real.sqrt (L * (2 * (n_m : ℝ) + L)) := by dsimp [r]; ring
        rw [heq, Real.sq_sqrt harg_nn]
      linarith
    have hx_sq : x ^ 2 = 6 * (K : ℝ) * Real.log (K : ℝ) * ((K : ℝ) * (n_m : ℝ) - x) := by
      calc
        x ^ 2 = (K : ℝ) ^ 2 * r ^ 2 := by dsimp [x]; ring
        _ = (K : ℝ) ^ 2 * (2 * (3 * Real.log (K : ℝ)) * ((n_m : ℝ) - r)) := by
            rw [hr_sq]
        _ = 6 * (K : ℝ) * Real.log (K : ℝ) * ((K : ℝ) * (n_m : ℝ) - (K : ℝ) * r) := by ring
        _ = 6 * (K : ℝ) * Real.log (K : ℝ) * ((K : ℝ) * (n_m : ℝ) - x) := rfl
    have hKnm_ge42 : (42 : ℝ) ≤ (K : ℝ) * (n_m : ℝ) := by
      have hnm_r : (14 : ℝ) ≤ (n_m : ℝ) := by exact_mod_cast hnm_ge14
      nlinarith
    have hsub_ge21 : (21 : ℝ) ≤ (K : ℝ) * (n_m : ℝ) - x := by linarith
    set n : ℕ := Nat.floor ((K : ℝ) * (n_m : ℝ) - x)
    have hn_ge21 : 21 ≤ n := Nat.le_floor hsub_ge21
    have hn_pos : 0 < n := by omega
    have hn_real_ge21 : (21 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge21
    have hn_real_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hn_le_sub : (n : ℝ) ≤ (K : ℝ) * (n_m : ℝ) - x := Nat.floor_le (by linarith)
    have hsub_lt_succ : (K : ℝ) * (n_m : ℝ) - x < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    have hn_le_Knm : (n : ℝ) ≤ (K : ℝ) * (n_m : ℝ) := by linarith
    set μ : ℝ := (n : ℝ) / (K : ℝ)
    have hμ_pos : 0 < μ := div_pos hn_real_pos hK_pos
    set δn : ℝ := (n_m : ℝ) / μ - 1
    have hδn_eq : δn = ((K : ℝ) * (n_m : ℝ) - (n : ℝ)) / (n : ℝ) := by
      dsimp [δn, μ]
      field_simp [hK_pos.ne', hn_real_pos.ne']
    have hδn_nn : 0 ≤ δn := by
      rw [hδn_eq]
      exact div_nonneg (by linarith) hn_real_pos.le
    have hδn_le : δn ≤ 3 / 2 := by
      have hnum : (K : ℝ) * (n_m : ℝ) - (n : ℝ) < (n : ℝ) + 2 := by linarith
      have hnum2 : (K : ℝ) * (n_m : ℝ) - (n : ℝ) ≤ (3 / 2 : ℝ) * (n : ℝ) := by linarith
      rw [hδn_eq, div_le_iff₀ hn_real_pos]
      linarith
    have hden_pos : 0 < 2 + 2 * δn / 3 := by linarith
    have hden_le3 : 2 + 2 * δn / 3 ≤ 3 := by linarith
    have hexp_ident : μ * δn ^ 2 / 3 =
        ((K : ℝ) * (n_m : ℝ) - (n : ℝ)) ^ 2 / (3 * (K : ℝ) * (n : ℝ)) := by
      rw [hδn_eq]
      dsimp [μ]
      field_simp [hK_pos.ne', hn_real_pos.ne']
    have hx_le_diff : x ≤ (K : ℝ) * (n_m : ℝ) - (n : ℝ) := by linarith
    have hsub_pos : 0 < (K : ℝ) * (n_m : ℝ) - x := by linarith
    have h2log_le : 2 * Real.log (K : ℝ) ≤ μ * δn ^ 2 / (2 + 2 * δn / 3) := by
      have h1 : 2 * Real.log (K : ℝ) =
          x ^ 2 / (3 * (K : ℝ) * ((K : ℝ) * (n_m : ℝ) - x)) := by
        rw [hx_sq]
        field_simp [hK_pos.ne', hsub_pos.ne']
        norm_num
      have h2 : x ^ 2 / (3 * (K : ℝ) * ((K : ℝ) * (n_m : ℝ) - x)) ≤
          ((K : ℝ) * (n_m : ℝ) - (n : ℝ)) ^ 2 / (3 * (K : ℝ) * (n : ℝ)) := by
        refine div_le_div₀ (by positivity) (by nlinarith) (by positivity) ?_
        exact mul_le_mul_of_nonneg_left hn_le_sub (by positivity)
      have h3 : μ * δn ^ 2 / 3 ≤ μ * δn ^ 2 / (2 + 2 * δn / 3) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos hden_le3
      linarith [h1, h2, hexp_ident, h3]
    have htail : (assortmentLaw n₀).real {ω | firstEmptyTime ω ≤ n} ≤ 2 / (K : ℝ) := by
      have hch := prob_firstEmptyTime_le_le_chernoff hK hpos hn_pos hn_le_Knm
      have hexp_le : Real.exp (-μ * δn ^ 2 / (2 + 2 * δn / 3)) ≤ (K : ℝ)⁻¹ ^ 2 := by
        have hneg : -μ * δn ^ 2 / (2 + 2 * δn / 3) ≤ -(2 * Real.log (K : ℝ)) := by
          have hrew : -μ * δn ^ 2 / (2 + 2 * δn / 3) = -(μ * δn ^ 2 / (2 + 2 * δn / 3)) := by ring
          linarith
        calc
          Real.exp (-μ * δn ^ 2 / (2 + 2 * δn / 3))
            ≤ Real.exp (-(2 * Real.log (K : ℝ))) := Real.exp_le_exp.mpr hneg
          _ = Real.exp (-Real.log ((K : ℝ) ^ 2)) := by rw [Real.log_pow]; norm_num
          _ = ((K : ℝ) ^ 2)⁻¹ := by
              rw [Real.exp_neg, Real.exp_log (pow_pos hK_pos 2)]
          _ = (K : ℝ)⁻¹ ^ 2 := (inv_pow (K : ℝ) 2).symm
      have hmul : (K : ℝ) * Real.exp (-μ * δn ^ 2 / (2 + 2 * δn / 3)) ≤ (K : ℝ) * ((K : ℝ)⁻¹ ^ 2) :=
        mul_le_mul_of_nonneg_left hexp_le hK_pos.le
      have halg : (K : ℝ) * ((K : ℝ)⁻¹ ^ 2) = 1 / (K : ℝ) := by
        field_simp [hK_pos.ne']
      have h12 : 1 / (K : ℝ) ≤ 2 / (K : ℝ) := div_le_div_of_nonneg_right (by norm_num) hK_pos.le
      exact hch.trans (hmul.trans (halg ▸ h12))
    have hfactor_nn : 0 ≤ 1 - 2 / (K : ℝ) := by
      rw [sub_nonneg, div_le_one hK_pos]
      linarith
    have hprod_eq : ((K : ℝ) * (n_m : ℝ) - x) * (1 - 2 / (K : ℝ)) =
        ((K : ℝ) - 2) * (n_m : ℝ) - chernoffError K n_m := by
      dsimp [x, chernoffError, r, L]
      field_simp [hK_pos.ne']
    calc
      ((K : ℝ) - 2) * (n_m : ℝ) - δ
        ≤ ((K : ℝ) - 2) * (n_m : ℝ) - chernoffError K n_m := sub_le_sub_left hδ _
      _ = ((K : ℝ) * (n_m : ℝ) - x) * (1 - 2 / (K : ℝ)) := hprod_eq.symm
      _ ≤ ((n : ℝ) + 1) * (1 - 2 / (K : ℝ)) :=
          mul_le_mul_of_nonneg_right hsub_lt_succ.le hfactor_nn
      _ ≤ ((n : ℝ) + 1) * (1 - (assortmentLaw n₀).real {ω | firstEmptyTime ω ≤ n}) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_left htail 1) (by positivity)
      _ ≤ expectedFirstEmptyTime n₀ :=
          succ_mul_one_sub_prob_firstEmptyTime_le_expectedFirstEmptyTime n₀ n

/-- **Explicit non-asymptotic $\Omega$-bounds (`\label{cor:chernof}`)** (`chernof-stuff.tex`
lines 145–149): for `3 ≤ K`, positive initial stocks `n₀`, and `12 * log K ≤ minStock hK0 n₀`,
both `((K - 2) * n_m * (1 - √(6 ln K / n_m)) ≤ E[τ])` and
`((1 / 6) * K * n_m * (1 - √(ln K / n_m)) ≤ E[τ])`. -/
theorem expectedFirstEmptyTime_ge_explicit_omega {K : ℕ} (hK : 3 ≤ K) {n₀ : Fin K → ℕ}
    (hpos : ∀ c, 0 < n₀ c)
    (hreg : 12 * Real.log (K : ℝ) ≤ (minStock (Nat.zero_lt_of_lt (by omega : 1 < K)) n₀ : ℝ)) :
    ((K : ℝ) - 2) * (minStock (Nat.zero_lt_of_lt (by omega : 1 < K)) n₀ : ℝ) *
        (1 - Real.sqrt (6 * Real.log (K : ℝ) /
          (minStock (Nat.zero_lt_of_lt (by omega : 1 < K)) n₀ : ℝ))) ≤
          expectedFirstEmptyTime n₀ ∧
      (1 / 6 : ℝ) * (K : ℝ) *
        (minStock (Nat.zero_lt_of_lt (by omega : 1 < K)) n₀ : ℝ) *
        (1 - Real.sqrt (Real.log (K : ℝ) /
          (minStock (Nat.zero_lt_of_lt (by omega : 1 < K)) n₀ : ℝ))) ≤
          expectedFirstEmptyTime n₀ := by
  have hK1 : 1 < K := by omega
  have hK0 := Nat.zero_lt_of_lt hK1
  set n_m : ℕ := minStock hK0 n₀
  have hnm_pos : (0 : ℝ) < (n_m : ℝ) := by
    have h1 : 1 ≤ n_m := (le_minStock_iff hK0 n₀ 1).mpr hpos
    exact_mod_cast (by omega : 0 < n_m)
  have hK_real : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK2 : (0 : ℝ) ≤ (K : ℝ) - 2 := by linarith
  have hlog_nn : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by linarith)
  set L : ℝ := 3 * Real.log (K : ℝ)
  have hL_nn : 0 ≤ L := by dsimp [L]; positivity
  have hbase := expectedFirstEmptyTime_ge_chernoff_hoeffding hK1 hpos (Or.inr hreg)
    (le_rfl : chernoffError K n_m ≤ chernoffError K n_m)
  constructor
  · have hsqrt_le : Real.sqrt (L * (2 * (n_m : ℝ) + L)) ≤
        Real.sqrt (2 * L * (n_m : ℝ)) + L := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have h2Ln_nn : 0 ≤ 2 * L * (n_m : ℝ) := by positivity
      have hsq : (Real.sqrt (2 * L * (n_m : ℝ)) + L) ^ 2 =
          2 * L * (n_m : ℝ) + 2 * L * Real.sqrt (2 * L * (n_m : ℝ)) + L ^ 2 := by
        have := Real.sq_sqrt h2Ln_nn
        nlinarith
      have hrhs_nn : 0 ≤ 2 * L * Real.sqrt (2 * L * (n_m : ℝ)) := by positivity
      linarith [show L * (2 * (n_m : ℝ) + L) = 2 * L * (n_m : ℝ) + L ^ 2 by ring]
    have herr_le : Real.sqrt (L * (2 * (n_m : ℝ) + L)) - L ≤
        (n_m : ℝ) * Real.sqrt (6 * Real.log (K : ℝ) / (n_m : ℝ)) := by
      have hmul : (n_m : ℝ) * Real.sqrt (6 * Real.log (K : ℝ) / (n_m : ℝ)) =
          Real.sqrt (2 * L * (n_m : ℝ)) := by
        have hsq : (n_m : ℝ) = Real.sqrt ((n_m : ℝ) ^ 2) := (Real.sqrt_sq hnm_pos.le).symm
        conv_lhs =>
          arg 1
          rw [hsq]
        rw [← Real.sqrt_mul (sq_nonneg _)]
        congr 1
        dsimp [L]
        field_simp [hnm_pos.ne']
        ring
      rw [hmul]
      linarith
    have hleft : ((K : ℝ) - 2) * (n_m : ℝ) *
        (1 - Real.sqrt (6 * Real.log (K : ℝ) / (n_m : ℝ))) ≤
        ((K : ℝ) - 2) * (n_m : ℝ) - chernoffError K n_m := by
      have hdiff : (n_m : ℝ) * (1 - Real.sqrt (6 * Real.log (K : ℝ) / (n_m : ℝ))) ≤
          (n_m : ℝ) - (Real.sqrt (L * (2 * (n_m : ℝ) + L)) - L) := by
        linarith
      calc
        ((K : ℝ) - 2) * (n_m : ℝ) * (1 - Real.sqrt (6 * Real.log (K : ℝ) / (n_m : ℝ)))
          = ((K : ℝ) - 2) * ((n_m : ℝ) * (1 - Real.sqrt (6 * Real.log (K : ℝ) / (n_m : ℝ)))) := by
              ring
        _ ≤ ((K : ℝ) - 2) * ((n_m : ℝ) - (Real.sqrt (L * (2 * (n_m : ℝ) + L)) - L)) :=
              mul_le_mul_of_nonneg_left hdiff hK2
        _ = ((K : ℝ) - 2) * (n_m : ℝ) - chernoffError K n_m := by
              rw [chernoffError_def]
              dsimp [L]
              ring
    exact hleft.trans hbase
  · have h4L : 4 * L ≤ (n_m : ℝ) := by dsimp [L]; linarith
    have hsq : L * (2 * (n_m : ℝ) + L) ≤ (L + (n_m : ℝ) / 2) ^ 2 := by nlinarith
    have hrt : Real.sqrt (L * (2 * (n_m : ℝ) + L)) ≤ L + (n_m : ℝ) / 2 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
    have hnm_half : (n_m : ℝ) / 2 ≤
        (n_m : ℝ) - (Real.sqrt (L * (2 * (n_m : ℝ) + L)) - L) := by linarith
    have hK3_div : (K : ℝ) / 3 ≤ (K : ℝ) - 2 := by linarith
    have hsqrt_nn : 0 ≤ Real.sqrt (Real.log (K : ℝ) / (n_m : ℝ)) := Real.sqrt_nonneg _
    have hone_sub_le : 1 - Real.sqrt (Real.log (K : ℝ) / (n_m : ℝ)) ≤ 1 := by linarith
    have hKnm_nn : 0 ≤ (1 / 6 : ℝ) * (K : ℝ) * (n_m : ℝ) := by positivity
    calc
      (1 / 6 : ℝ) * (K : ℝ) * (n_m : ℝ) *
          (1 - Real.sqrt (Real.log (K : ℝ) / (n_m : ℝ)))
        ≤ (1 / 6 : ℝ) * (K : ℝ) * (n_m : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hone_sub_le hKnm_nn
      _ = ((K : ℝ) / 3) * ((n_m : ℝ) / 2) := by ring
      _ ≤ ((K : ℝ) - 2) * ((n_m : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hK3_div (by positivity)
      _ ≤ ((K : ℝ) - 2) * ((n_m : ℝ) - (Real.sqrt (L * (2 * (n_m : ℝ) + L)) - L)) :=
          mul_le_mul_of_nonneg_left hnm_half hK2
      _ = ((K : ℝ) - 2) * (n_m : ℝ) - chernoffError K n_m := by
          rw [chernoffError_def]
          dsimp [L]
          ring
      _ ≤ expectedFirstEmptyTime n₀ := hbase

/-- **Asymptotic tightness of Wald's bound (`\label{cor:chernof}`)** (`chernof-stuff.tex`
lines 145–149): along any filter `l` with `K i → ∞`, eventually positive initial stocks, and
`log (K i) / minStock (hK i) (n₀ i) → 0`, the ratio
`expectedFirstEmptyTime (n₀ i) / (K i * minStock (hK i) (n₀ i))` converges to `1`. -/
theorem expectedFirstEmptyTime_div_mul_min_tendsto_one {ι : Type*} (l : Filter ι)
    {K : ι → ℕ} (hK : ∀ i, 0 < K i) (n₀ : (i : ι) → Fin (K i) → ℕ)
    (hpos : ∀ᶠ i in l, ∀ c : Fin (K i), 0 < n₀ i c)
    (hK_top : Tendsto (fun i ↦ (K i : ℝ)) l atTop)
    (hlog : Tendsto (fun i ↦ Real.log (K i : ℝ) / (minStock (hK i) (n₀ i) : ℝ)) l (𝓝 0)) :
    Tendsto
      (fun i ↦ expectedFirstEmptyTime (n₀ i) / ((K i : ℝ) * (minStock (hK i) (n₀ i) : ℝ)))
      l (𝓝 1) := by
  let lb : ι → ℝ := fun i ↦
    (1 - 2 / (K i : ℝ)) *
      (1 - Real.sqrt (6 * (Real.log (K i : ℝ) / (minStock (hK i) (n₀ i) : ℝ))))
  have hK3_ev : ∀ᶠ i in l, 3 ≤ K i := by
    filter_upwards [hK_top.eventually (eventually_ge_atTop (3 : ℝ))] with i hi
    exact_mod_cast hi
  have hlog_lt : ∀ᶠ i in l,
      Real.log (K i : ℝ) / (minStock (hK i) (n₀ i) : ℝ) < 1 / 12 :=
    hlog.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 12))
  have h_le : ∀ᶠ i in l,
      lb i ≤ expectedFirstEmptyTime (n₀ i) / ((K i : ℝ) * (minStock (hK i) (n₀ i) : ℝ)) := by
    filter_upwards [hK3_ev, hpos, hlog_lt] with i hK3 hposi hlogi
    have hnm_pos : (0 : ℝ) < (minStock (hK i) (n₀ i) : ℝ) := by
      have h1 : 1 ≤ minStock (hK i) (n₀ i) := (le_minStock_iff (hK i) (n₀ i) 1).mpr hposi
      exact_mod_cast (by omega : 0 < minStock (hK i) (n₀ i))
    have hK_pos : (0 : ℝ) < (K i : ℝ) := Nat.cast_pos.mpr (hK i)
    have hreg : 12 * Real.log (K i : ℝ) ≤ (minStock (hK i) (n₀ i) : ℝ) := by
      have hmul := (div_lt_iff₀ hnm_pos).mp hlogi
      linarith
    have homega := (expectedFirstEmptyTime_ge_explicit_omega hK3 hposi hreg).1
    have hdiv := div_le_div_of_nonneg_right homega (mul_pos hK_pos hnm_pos).le
    have hl_eq :
        ((K i : ℝ) - 2) * (minStock (hK i) (n₀ i) : ℝ) *
            (1 - Real.sqrt (6 * Real.log (K i : ℝ) / (minStock (hK i) (n₀ i) : ℝ))) /
          ((K i : ℝ) * (minStock (hK i) (n₀ i) : ℝ)) = lb i := by
      dsimp [lb]
      field_simp [hK_pos.ne', hnm_pos.ne']
    exact hl_eq ▸ hdiv
  have h_ge : ∀ᶠ i in l,
      expectedFirstEmptyTime (n₀ i) / ((K i : ℝ) * (minStock (hK i) (n₀ i) : ℝ)) ≤ 1 := by
    filter_upwards [hK3_ev, hpos] with i hK3 hposi
    have hnm_pos : (0 : ℝ) < (minStock (hK i) (n₀ i) : ℝ) := by
      have h1 : 1 ≤ minStock (hK i) (n₀ i) := (le_minStock_iff (hK i) (n₀ i) 1).mpr hposi
      exact_mod_cast (by omega : 0 < minStock (hK i) (n₀ i))
    have hK_pos : (0 : ℝ) < (K i : ℝ) := Nat.cast_pos.mpr (hK i)
    have hwald := expectedFirstEmptyTime_le_mul_min (by omega : 1 < K i) hposi
    exact (div_le_one (mul_pos hK_pos hnm_pos)).mpr hwald
  have h_inv : Tendsto (fun i ↦ (K i : ℝ)⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hK_top
  have h_fac1 : Tendsto (fun i ↦ 1 - 2 / (K i : ℝ)) l (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (h_inv.const_mul 2)
    simpa [div_eq_mul_inv] using h
  have h_fac2 : Tendsto
      (fun i ↦ 1 - Real.sqrt (6 * (Real.log (K i : ℝ) / (minStock (hK i) (n₀ i) : ℝ))))
      l (𝓝 1) := by
    have hmul : Tendsto (fun i ↦ 6 * (Real.log (K i : ℝ) / (minStock (hK i) (n₀ i) : ℝ)))
        l (𝓝 0) := by
      simpa using hlog.const_mul 6
    have hsqrt : Tendsto
        (fun i ↦ Real.sqrt (6 * (Real.log (K i : ℝ) / (minStock (hK i) (n₀ i) : ℝ))))
        l (𝓝 0) := by
      have hc := Real.continuous_sqrt.continuousAt.tendsto.comp hmul
      simpa only [Function.comp_def, Real.sqrt_zero] using hc
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsqrt
  have h_lb : Tendsto lb l (𝓝 1) := by
    simpa [lb] using h_fac1.mul h_fac2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lb tendsto_const_nhds h_le h_ge

/-- Concrete intended-domain witness for `expectedFirstEmptyTime_div_mul_min_tendsto_one` on the
diagonal family `K i = i + 3` and `n₀ i = fun _ ↦ i + 3`. -/
theorem expectedFirstEmptyTime_div_mul_min_tendsto_one_diag :
    Tendsto
      (fun i : ℕ ↦
        expectedFirstEmptyTime (fun _ : Fin (i + 3) ↦ i + 3) /
          (((i + 3 : ℕ) : ℝ) * ((i + 3 : ℕ) : ℝ)))
      atTop (𝓝 1) := by
  have hK : ∀ i : ℕ, 0 < i + 3 := fun i ↦ by omega
  have hmin : ∀ i : ℕ, minStock (hK i) (fun _ : Fin (i + 3) ↦ i + 3) = i + 3 := fun i ↦ by
    refine le_antisymm ?_ ?_
    · exact minStock_le (hK i) _ ⟨0, hK i⟩
    · exact (le_minStock_iff (hK i) _ _).mpr fun _ ↦ le_rfl
  have hK_top : Tendsto (fun i : ℕ ↦ ((i + 3 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3)
  have hlog : Tendsto
      (fun i : ℕ ↦ Real.log ((i + 3 : ℕ) : ℝ) /
        (minStock (hK i) (fun _ : Fin (i + 3) ↦ i + 3) : ℝ))
      atTop (𝓝 0) := by
    have hreal : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    simpa only [Function.comp_def, hmin] using hreal.comp hK_top
  have hres := expectedFirstEmptyTime_div_mul_min_tendsto_one atTop hK
    (fun i _ ↦ i + 3) (Eventually.of_forall fun i _ ↦ by omega) hK_top hlog
  simpa only [hmin] using hres

/-- Concrete intended-domain witness for `expectedFirstEmptyTime_ge_chernoff_hoeffding` and
`expectedFirstEmptyTime_ge_explicit_omega` on the non-uniform 3-type assortment `![14, 20, 30]`. -/
theorem expectedFirstEmptyTime_ge_chernoff_hoeffding_example :
    ((3 : ℝ) - 2) * (minStock (by omega : 0 < 3) ![14, 20, 30] : ℝ) -
        chernoffError 3 (minStock (by omega : 0 < 3) ![14, 20, 30]) ≤
      expectedFirstEmptyTime ![14, 20, 30] ∧
      ((3 : ℝ) - 2) * (minStock (by omega : 0 < 3) ![14, 20, 30] : ℝ) *
        (1 - Real.sqrt (6 * Real.log 3 /
          (minStock (by omega : 0 < 3) ![14, 20, 30] : ℝ))) ≤
        expectedFirstEmptyTime ![14, 20, 30] := by
  have hpos : ∀ c : Fin 3, 0 < (![14, 20, 30] : Fin 3 → ℕ) c := by
    intro c
    fin_cases c <;> decide
  have hmin : minStock (by omega : 0 < 3) ![14, 20, 30] = 14 := by
    refine le_antisymm (minStock_le _ _ 0) ?_
    rw [le_minStock_iff]
    intro c
    fin_cases c <;> decide
  have hlog3 : Real.log 3 ≤ 7 / 6 := by
    rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 3)]
    have h16 : (7 / 6 : ℝ) ≤ Real.exp (1 / 6 : ℝ) := by
      linarith [Real.add_one_le_exp (1 / 6 : ℝ)]
    calc
      (3 : ℝ) ≤ 2.7182818283 * (7 / 6 : ℝ) := by norm_num
      _ ≤ Real.exp 1 * Real.exp (1 / 6 : ℝ) :=
          mul_le_mul Real.exp_one_gt_d9.le h16 (by norm_num) (Real.exp_pos _).le
      _ = Real.exp (7 / 6 : ℝ) := by
          rw [← Real.exp_add]
          norm_num
  have hreg : 12 * Real.log ((3 : ℕ) : ℝ) ≤
      (minStock (by omega : 0 < 3) ![14, 20, 30] : ℝ) := by
    rw [hmin]
    norm_num
    linarith
  exact ⟨expectedFirstEmptyTime_ge_chernoff_hoeffding (by omega : 1 < 3) hpos (Or.inr hreg) le_rfl,
    (expectedFirstEmptyTime_ge_explicit_omega (by omega : 3 ≤ 3) hpos hreg).1⟩

end Papers.arxiv_2403_03330

end
