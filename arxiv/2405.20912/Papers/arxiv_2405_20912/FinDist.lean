module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Hagn, Rainer Kolisch, Giacomo
   Dall'Olio, Stefan Weltge, "A Branch-Price-Cut-And-Switch Approach for Optimizing Team
   Formation and Routing for Airport Baggage Handling Tasks with Stochastic Travel Times",
   arXiv:2405.20912 (v6), https://arxiv.org/abs/2405.20912. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite-Support Discrete Probability Distributions on `ℕ`

Formalization of discrete finite-support probability distributions on `ℕ` wrapping `PMF ℕ`,
providing supports, extrema, point probabilities, cumulative distribution functions, expectations,
point-mass distributions, pushforwards, and independent sums for the stochastic travel-time and
schedule calculus of Hagn, Kolisch, Dall'Olio, and Weltge (`arXiv:2405.20912v6`).

## Main declarations

- `Papers.arxiv_2405_20912.FinDist`: discrete probability distributions on `ℕ` with finite
  support, wrapping `PMF ℕ`, together with `support`, `minSupport`, `maxSupport`, `prob`, `cdf`,
  and `expect`.
- `Papers.arxiv_2405_20912.FinDist.ofFinset`: constructor from a real-valued probability mass
  function on a finite set `S : Finset ℕ`.
- `Papers.arxiv_2405_20912.FinDist.dirac`, `Papers.arxiv_2405_20912.FinDist.map`,
  `Papers.arxiv_2405_20912.FinDist.add`: point-mass distributions, pushforwards, and independent
  sums with commutativity `FinDist.add_comm`.

## Source correspondence

- `sections/problem_description.tex` (Section 2, `arXiv:2405.20912v6`).

## Formalization notes

None.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2405_20912

/-! ### Finite-Support Discrete Distributions on `ℕ` -/

/-- A discrete probability distribution on `ℕ` with finite support. -/
@[ext]
structure FinDist where
  /-- Underlying Mathlib probability mass function on `ℕ`. -/
  pmf : PMF ℕ
  /-- Finiteness of the support of `pmf`. -/
  finite_support : pmf.support.Finite

namespace FinDist

/-- Finite support `Finset ℕ` of a `FinDist`. -/
noncomputable def support (d : FinDist) : Finset ℕ :=
  d.finite_support.toFinset

/-- Definitional unfolding for `FinDist.support`. -/
theorem support_def (d : FinDist) : d.support = d.finite_support.toFinset := by rfl

/-- Membership in `d.support` characterizes nonzero probability mass. -/
@[simp, grind =]
theorem mem_support_iff (d : FinDist) (n : ℕ) : n ∈ d.support ↔ d.pmf n ≠ 0 := by
  dsimp [support]; rw [Set.Finite.mem_toFinset]; exact PMF.mem_support_iff d.pmf n

/-- Every `FinDist` has nonempty finite support. -/
theorem support_nonempty (d : FinDist) : d.support.Nonempty := by
  obtain ⟨n, hn⟩ := d.pmf.support_nonempty
  exact ⟨n, (d.mem_support_iff n).mpr hn⟩

/-- Minimum element in the support of `d`. -/
noncomputable def minSupport (d : FinDist) : ℕ :=
  d.support.min' d.support_nonempty

/-- Definitional unfolding for `FinDist.minSupport`. -/
theorem minSupport_def (d : FinDist) : d.minSupport = d.support.min' d.support_nonempty := by rfl

/-- Maximum element in the support of `d`. -/
noncomputable def maxSupport (d : FinDist) : ℕ :=
  d.support.max' d.support_nonempty

/-- Definitional unfolding for `FinDist.maxSupport`. -/
theorem maxSupport_def (d : FinDist) : d.maxSupport = d.support.max' d.support_nonempty := by rfl

/-- The minimum support point lies in `d.support`. -/
theorem minSupport_mem_support (d : FinDist) : d.minSupport ∈ d.support :=
  Finset.min'_mem d.support d.support_nonempty

/-- The maximum support point lies in `d.support`. -/
theorem maxSupport_mem_support (d : FinDist) : d.maxSupport ∈ d.support :=
  Finset.max'_mem d.support d.support_nonempty

/-- Every element of `d.support` is at least `d.minSupport`. -/
theorem minSupport_le (d : FinDist) {n : ℕ} (hn : n ∈ d.support) : d.minSupport ≤ n :=
  Finset.min'_le d.support n hn

/-- Every element of `d.support` is at most `d.maxSupport`. -/
theorem le_maxSupport (d : FinDist) {n : ℕ} (hn : n ∈ d.support) : n ≤ d.maxSupport :=
  Finset.le_max' d.support n hn

/-- The minimum support element is at most the maximum support element. -/
theorem minSupport_le_maxSupport (d : FinDist) : d.minSupport ≤ d.maxSupport :=
  d.minSupport_le d.maxSupport_mem_support

/-- Real-valued probability mass $\mathbb{P}(X = n)$ at $n \in \mathbb{N}$. -/
noncomputable def prob (d : FinDist) (n : ℕ) : ℝ :=
  (d.pmf n).toReal

/-- Definitional unfolding for `FinDist.prob`. -/
theorem prob_def (d : FinDist) (n : ℕ) : d.prob n = (d.pmf n).toReal := by rfl

/-- Probability masses are nonnegative. -/
theorem prob_nonneg (d : FinDist) (n : ℕ) : 0 ≤ d.prob n :=
  ENNReal.toReal_nonneg (a := d.pmf n)

/-- Probability masses are at most `1`. -/
theorem prob_le_one (d : FinDist) (n : ℕ) : d.prob n ≤ 1 := by
  rw [prob_def, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (d.pmf.coe_le_one n)

/-- Points outside `d.support` have zero probability mass. -/
theorem prob_eq_zero_of_notMem_support (d : FinDist) {n : ℕ} (hn : n ∉ d.support) :
    d.prob n = 0 := by
  rw [prob_def, (d.pmf.apply_eq_zero_iff n).mpr (by simpa [mem_support_iff] using hn),
    ENNReal.toReal_zero]

/-- Points inside `d.support` have strictly positive probability mass. -/
theorem prob_pos_of_mem_support (d : FinDist) {n : ℕ} (hn : n ∈ d.support) :
    0 < d.prob n := by
  rw [prob_def]
  exact ENNReal.toReal_pos ((d.mem_support_iff n).mp hn) (d.pmf.apply_ne_top n)

/-- Membership in `d.support` is equivalent to strictly positive `prob`. -/
theorem mem_support_iff_prob_pos (d : FinDist) (n : ℕ) : n ∈ d.support ↔ 0 < d.prob n := by
  refine ⟨d.prob_pos_of_mem_support, fun hpos ↦ ?_⟩
  by_contra hnot
  linarith [d.prob_eq_zero_of_notMem_support hnot]

/-- Two `FinDist` values with identical pointwise probabilities are equal. -/
theorem ext_prob {d₁ d₂ : FinDist} (h : ∀ n : ℕ, d₁.prob n = d₂.prob n) : d₁ = d₂ := by
  ext n
  have h1 := ENNReal.ofReal_toReal (d₁.pmf.apply_ne_top n)
  have h2 := ENNReal.ofReal_toReal (d₂.pmf.apply_ne_top n)
  rw [← h1, ← h2]
  exact congrArg ENNReal.ofReal (h n)

/-- Total probability mass over `d.support` equals `1`. -/
theorem sum_prob_eq_one (d : FinDist) : ∑ n ∈ d.support, d.prob n = 1 := by
  simp only [prob_def]
  rw [← ENNReal.toReal_sum (fun n _ ↦ d.pmf.apply_ne_top n)]
  have htsum : ∑ n ∈ d.support, d.pmf n = ∑' n, d.pmf n :=
    (tsum_eq_sum fun n hn ↦
      (d.pmf.apply_eq_zero_iff n).mpr fun hm ↦ hn ((d.mem_support_iff n).mpr hm)).symm
  rw [htsum, d.pmf.tsum_coe, ENNReal.toReal_one]

/-- Total probability mass over any finite superset of `d.support` equals `1`. -/
theorem sum_prob_subset_eq_one (d : FinDist) {S : Finset ℕ} (hsub : d.support ⊆ S) :
    ∑ n ∈ S, d.prob n = 1 := by
  rw [← Finset.sum_subset hsub (fun n _ hn ↦ d.prob_eq_zero_of_notMem_support hn)]
  exact d.sum_prob_eq_one

/-- Cumulative distribution function $\mathbb{P}(X \le \tau)$ at $\tau \in \mathbb{N}$. -/
noncomputable def cdf (d : FinDist) (τ : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (τ + 1), d.prob n

/-- Definitional unfolding for `FinDist.cdf`. -/
theorem cdf_def (d : FinDist) (τ : ℕ) : d.cdf τ = ∑ n ∈ Finset.range (τ + 1), d.prob n := by rfl

/-- The CDF is nonnegative everywhere. -/
theorem cdf_nonneg (d : FinDist) (τ : ℕ) : 0 ≤ d.cdf τ :=
  Finset.sum_nonneg (fun n _ ↦ d.prob_nonneg n)

/-- The CDF is bounded above by `1`. -/
theorem cdf_le_one (d : FinDist) (τ : ℕ) : d.cdf τ ≤ 1 := by
  have hsub : d.support ⊆ Finset.range (τ + 1) ∪ d.support := Finset.subset_union_right
  rw [cdf_def, ← d.sum_prob_subset_eq_one hsub]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    (fun n _ _ ↦ d.prob_nonneg n)

/-- The CDF is monotone non-decreasing on `ℕ`. -/
theorem cdf_monotone (d : FinDist) : Monotone d.cdf := by
  intro τ₁ τ₂ hτ
  unfold cdf
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right hτ 1))
    (fun n _ _ ↦ d.prob_nonneg n)

@[simp]
theorem cdf_zero (d : FinDist) : d.cdf 0 = d.prob 0 := by
  simp [cdf_def (d := d)]

/-- Recurrence relation `d.cdf (τ + 1) = d.cdf τ + d.prob (τ + 1)`. -/
theorem cdf_succ (d : FinDist) (τ : ℕ) : d.cdf (τ + 1) = d.cdf τ + d.prob (τ + 1) := by
  simp [cdf_def (d := d), Finset.sum_range_succ]

/-- The CDF vanishes strictly below `d.minSupport`. -/
theorem cdf_eq_zero_of_lt_minSupport (d : FinDist) {τ : ℕ} (hτ : τ < d.minSupport) :
    d.cdf τ = 0 := by
  rw [cdf_def]
  apply Finset.sum_eq_zero
  intro n hn
  apply d.prob_eq_zero_of_notMem_support
  intro hmem
  have hle := d.minSupport_le hmem
  rw [Finset.mem_range] at hn
  omega

/-- The CDF equals `1` at and above `d.maxSupport`. -/
theorem cdf_eq_one_of_maxSupport_le (d : FinDist) {τ : ℕ} (hτ : d.maxSupport ≤ τ) :
    d.cdf τ = 1 := by
  rw [cdf_def]
  apply d.sum_prob_subset_eq_one
  intro n hn
  rw [Finset.mem_range]
  have hle := d.le_maxSupport hn
  omega

/-- The CDF is strictly less than `1` strictly below `d.maxSupport`. -/
theorem cdf_lt_one_of_lt_maxSupport (d : FinDist) {τ : ℕ} (hτ : τ < d.maxSupport) :
    d.cdf τ < 1 := by
  have hmax_mem := d.maxSupport_mem_support
  have hpos : 0 < d.prob d.maxSupport := d.prob_pos_of_mem_support hmax_mem
  have hnot : d.maxSupport ∉ Finset.range (τ + 1) := by
    rw [Finset.mem_range]
    omega
  have hsub : d.support ⊆ insert d.maxSupport (Finset.range (τ + 1)) ∪ d.support :=
    Finset.subset_union_right
  have hsum :
      ∑ n ∈ insert d.maxSupport (Finset.range (τ + 1)), d.prob n ≤ 1 := by
    rw [← d.sum_prob_subset_eq_one hsub]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (fun n _ _ ↦ d.prob_nonneg n)
  rw [Finset.sum_insert hnot, ← cdf_def] at hsum
  linarith

/-- Expected value $\mathbb{E}(f(X)) = \sum_{n \in \mathrm{supp}(d)} \mathbb{P}(X = n) f(n)$. -/
noncomputable def expect (d : FinDist) (f : ℕ → ℝ) : ℝ :=
  ∑ n ∈ d.support, d.prob n * f n

/-- Definitional unfolding for `FinDist.expect`. -/
theorem expect_def (d : FinDist) (f : ℕ → ℝ) :
    d.expect f = ∑ n ∈ d.support, d.prob n * f n := by rfl

/-- Expected value over any finite superset of `d.support`. -/
theorem expect_eq_sum_of_subset (d : FinDist) {S : Finset ℕ} (hsub : d.support ⊆ S) (f : ℕ → ℝ) :
    d.expect f = ∑ n ∈ S, d.prob n * f n := by
  rw [expect_def, ← Finset.sum_subset hsub]
  intro n _ hn
  rw [d.prob_eq_zero_of_notMem_support hn, zero_mul]

/-- Expectations of nonnegative functions on `d.support` are nonnegative. -/
theorem expect_nonneg (d : FinDist) {f : ℕ → ℝ} (hf : ∀ n ∈ d.support, 0 ≤ f n) :
    0 ≤ d.expect f :=
  Finset.sum_nonneg (fun n hn ↦ mul_nonneg (d.prob_nonneg n) (hf n hn))

/-- Pointwise monotonicity of `FinDist.expect` on `d.support`. -/
theorem expect_mono (d : FinDist) {f g : ℕ → ℝ} (hfg : ∀ n ∈ d.support, f n ≤ g n) :
    d.expect f ≤ d.expect g :=
  Finset.sum_le_sum (fun n hn ↦ mul_le_mul_of_nonneg_left (hfg n hn) (d.prob_nonneg n))

/-- Expectation of a constant function equals the constant. -/
theorem expect_const (d : FinDist) (c : ℝ) : d.expect (fun _ ↦ c) = c := by
  rw [expect_def, ← Finset.sum_mul, d.sum_prob_eq_one, one_mul]

/-- Additivity of `FinDist.expect`. -/
theorem expect_add (d : FinDist) (f g : ℕ → ℝ) :
    d.expect (fun n ↦ f n + g n) = d.expect f + d.expect g := by
  simp only [expect_def (d := d), mul_add, Finset.sum_add_distrib]

/-- Subtraction linearity of `FinDist.expect`. -/
theorem expect_sub (d : FinDist) (f g : ℕ → ℝ) :
    d.expect (fun n ↦ f n - g n) = d.expect f - d.expect g := by
  simp only [expect_def (d := d), mul_sub, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `FinDist.expect`. -/
theorem expect_const_mul (d : FinDist) (c : ℝ) (f : ℕ → ℝ) :
    d.expect (fun n ↦ c * f n) = c * d.expect f := by
  simp only [expect_def (d := d), Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- Expression of the CDF as an indicator expectation. -/
theorem cdf_eq_expect_le (d : FinDist) (τ : ℕ) :
    d.cdf τ = d.expect (fun n ↦ if n ≤ τ then (1 : ℝ) else 0) := by
  rw [cdf_def, expect_eq_sum_of_subset _
    (Finset.subset_union_right (s₁ := Finset.range (τ + 1)))]
  rw [← Finset.sum_subset (Finset.subset_union_left (s₂ := d.support))]
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_range] at hn
    simp [Nat.lt_succ_iff.mp hn]
  · intro n _ hn
    rw [Finset.mem_range, not_lt] at hn
    simp [Nat.not_le.mpr hn]

/-- Construct a `FinDist` from a real-valued probability mass function `w : ℕ → ℝ` supported on a
finite set `S : Finset ℕ` with `0 ≤ w n` for `n ∈ S`, `∑ n ∈ S, w n = 1`, and `w n = 0` outside
`S`. -/
@[expose] noncomputable def ofFinset (S : Finset ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ n ∈ S, 0 ≤ w n) (hw_sum : ∑ n ∈ S, w n = 1)
    (hw_zero : ∀ n ∉ S, w n = 0) : FinDist where
  pmf := PMF.ofFinset (fun n ↦ ENNReal.ofReal (w n)) S
    (by rw [← ENNReal.ofReal_sum_of_nonneg hw_nonneg, hw_sum, ENNReal.ofReal_one])
    (fun n hn ↦ by rw [hw_zero n hn, ENNReal.ofReal_zero])
  finite_support := by
    refine S.finite_toSet.subset ?_
    rw [PMF.support_ofFinset]
    exact Set.inter_subset_left

/-- Definitional unfolding for `FinDist.ofFinset`. -/
theorem ofFinset_def (S : Finset ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ n ∈ S, 0 ≤ w n) (hw_sum : ∑ n ∈ S, w n = 1)
    (hw_zero : ∀ n ∉ S, w n = 0) :
    ofFinset S w hw_nonneg hw_sum hw_zero =
      ⟨PMF.ofFinset (fun n ↦ ENNReal.ofReal (w n)) S
        (by rw [← ENNReal.ofReal_sum_of_nonneg hw_nonneg, hw_sum, ENNReal.ofReal_one])
        (fun n hn ↦ by rw [hw_zero n hn, ENNReal.ofReal_zero]),
       (ofFinset S w hw_nonneg hw_sum hw_zero).finite_support⟩ := by rfl

@[simp]
theorem prob_ofFinset (S : Finset ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ n ∈ S, 0 ≤ w n) (hw_sum : ∑ n ∈ S, w n = 1)
    (hw_zero : ∀ n ∉ S, w n = 0) (n : ℕ) :
    (ofFinset S w hw_nonneg hw_sum hw_zero).prob n = w n := by
  rw [prob_def, ofFinset]
  dsimp only
  rw [PMF.ofFinset_apply]
  by_cases hn : n ∈ S
  · exact ENNReal.toReal_ofReal (hw_nonneg n hn)
  · rw [hw_zero n hn, ENNReal.ofReal_zero, ENNReal.toReal_zero]

@[simp]
theorem support_ofFinset (S : Finset ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ n ∈ S, 0 ≤ w n) (hw_sum : ∑ n ∈ S, w n = 1)
    (hw_zero : ∀ n ∉ S, w n = 0) :
    (ofFinset S w hw_nonneg hw_sum hw_zero).support = S.filter (fun n ↦ w n ≠ 0) := by
  ext n
  rw [mem_support_iff_prob_pos, prob_ofFinset, Finset.mem_filter]
  refine ⟨fun h ↦ ⟨?_, h.ne'⟩, fun ⟨hn, hne⟩ ↦ lt_of_le_of_ne (hw_nonneg n hn) hne.symm⟩
  by_contra hn
  linarith [hw_zero n hn]

/-- Dirac point-mass distribution at `n : ℕ`. -/
noncomputable def dirac (n : ℕ) : FinDist where
  pmf := PMF.pure n
  finite_support := by simp

/-- Definitional unfolding for `FinDist.dirac`. -/
theorem dirac_def (n : ℕ) : dirac n = ⟨PMF.pure n, by simp⟩ := by rfl

@[simp]
theorem support_dirac (n : ℕ) : (dirac n).support = {n} := by
  ext m
  simp [dirac]

@[simp]
theorem prob_dirac (n m : ℕ) : (dirac n).prob m = if m = n then 1 else 0 := by
  rw [prob_def, dirac]
  simp only [PMF.pure_apply]
  split_ifs <;> simp

@[simp]
theorem minSupport_dirac (n : ℕ) : (dirac n).minSupport = n := by
  simp [minSupport]

@[simp]
theorem maxSupport_dirac (n : ℕ) : (dirac n).maxSupport = n := by
  simp [maxSupport]

@[simp]
theorem expect_dirac (n : ℕ) (f : ℕ → ℝ) : (dirac n).expect f = f n := by
  simp [expect]

@[simp]
theorem cdf_dirac (n τ : ℕ) : (dirac n).cdf τ = if n ≤ τ then 1 else 0 := by
  rw [cdf_def]
  split_ifs with h
  · have hsub : (dirac n).support ⊆ Finset.range (τ + 1) := by
      simp [Nat.lt_succ_of_le h]
    exact (dirac n).sum_prob_subset_eq_one hsub
  · apply Finset.sum_eq_zero
    intro m hm
    rw [Finset.mem_range] at hm
    rw [prob_dirac]
    split_ifs with hmn
    · omega
    · rfl

/-- Pushforward of a `FinDist` along `f : ℕ → ℕ`. -/
noncomputable def map (f : ℕ → ℕ) (d : FinDist) : FinDist where
  pmf := d.pmf.map f
  finite_support := by
    rw [PMF.support_map]
    exact d.finite_support.image f

/-- Definitional unfolding for `FinDist.map`. -/
theorem map_def (f : ℕ → ℕ) (d : FinDist) :
    d.map f = ⟨d.pmf.map f, by rw [PMF.support_map]; exact d.finite_support.image f⟩ := by rfl

@[simp]
theorem support_map (f : ℕ → ℕ) (d : FinDist) : (d.map f).support = d.support.image f := by
  ext m
  simp [support, map, PMF.support_map f d.pmf]

private lemma ite_true_eq {α : Sort*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := by
  split_ifs
  rfl

private lemma ite_false_eq {α : Sort*} {P : Prop} [Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b := by
  split_ifs
  rfl

/-- Pointwise probability mass of a pushforward `d.map f`. -/
theorem prob_map (f : ℕ → ℕ) (d : FinDist) (m : ℕ) :
    (d.map f).prob m = ∑ n ∈ d.support, if m = f n then d.prob n else 0 := by
  rw [prob_def]
  dsimp only [map]
  rw [PMF.map_apply, tsum_eq_sum (s := d.support) (L := .unconditional ℕ) fun n hn ↦ ?_]
  · rw [ENNReal.toReal_sum fun n _ ↦ by
      split_ifs
      · exact d.pmf.apply_ne_top n
      · exact ENNReal.zero_ne_top]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs <;> simp [prob_def]
  · have hzero : d.pmf n = 0 :=
      (d.pmf.apply_eq_zero_iff n).mpr (by simpa [mem_support_iff] using hn)
    simp [hzero]

/-- Change-of-variables formula for expectations under `FinDist.map`. -/
theorem expect_map (f : ℕ → ℕ) (d : FinDist) (g : ℕ → ℝ) :
    (d.map f).expect g = d.expect (fun n ↦ g (f n)) := by
  classical
  rw [expect_def, expect_def]
  simp only [support_map, prob_map, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hinner :
      (∑ m ∈ d.support.image f, if m = f n then d.prob n * g m else 0) = d.prob n * g (f n) := by
    rw [Finset.sum_eq_single (f n)]
    · simp
    · intro m _ hm
      simp [hm]
    · intro hnot
      exact absurd (Finset.mem_image_of_mem f hn) hnot
  simpa only [ite_mul, zero_mul] using hinner

/-- Cumulative distribution function of a pushforward `d.map f`. -/
theorem cdf_map (f : ℕ → ℕ) (d : FinDist) (τ : ℕ) :
    (d.map f).cdf τ = d.expect (fun n ↦ if f n ≤ τ then 1 else 0) := by
  rw [(d.map f).cdf_eq_expect_le τ, expect_map]

/-- Distribution of the sum $X_1 + X_2$ of two independent `FinDist` variables. -/
@[expose] noncomputable def add (d₁ d₂ : FinDist) : FinDist where
  pmf := d₁.pmf.bind fun x ↦ d₂.pmf.map (fun y ↦ x + y)
  finite_support := by
    have hsupp :
        (d₁.pmf.bind fun x ↦ d₂.pmf.map (fun y ↦ x + y)).support =
          Set.image2 (· + ·) d₁.pmf.support d₂.pmf.support := by
      ext z
      simp [PMF.support_bind, PMF.support_map, Set.mem_add]
    rw [hsupp]
    exact d₁.finite_support.image2 (· + ·) d₂.finite_support

/-- Definitional unfolding for `FinDist.add`. -/
theorem add_def (d₁ d₂ : FinDist) :
    d₁.add d₂ =
      ⟨d₁.pmf.bind fun x ↦ d₂.pmf.map (fun y ↦ x + y), (d₁.add d₂).finite_support⟩ := by rfl

@[simp]
theorem support_add (d₁ d₂ : FinDist) :
    (d₁.add d₂).support = Finset.image₂ (· + ·) d₁.support d₂.support := by
  ext z
  simp [support, add, PMF.support_bind, PMF.support_map, Finset.mem_image₂]

private lemma sum_ite_eq_add_right (d₂ : FinDist) (x z : ℕ) :
    (∑ y ∈ d₂.support, if z = x + y then d₂.prob y else 0) =
      if x ≤ z then d₂.prob (z - x) else 0 := by
  split_ifs with hxz
  · by_cases hmem : z - x ∈ d₂.support
    · rw [Finset.sum_eq_single (z - x)]
      · have heq : z = x + (z - x) := by omega
        exact ite_true_eq heq _ _
      · intro y _ hy
        have hne : z ≠ x + y := by omega
        exact ite_false_eq hne _ _
      · intro hnot
        exact absurd hmem hnot
    · rw [d₂.prob_eq_zero_of_notMem_support hmem]
      apply Finset.sum_eq_zero
      intro y hy
      have hne : z ≠ x + y := by
        intro heq
        apply hmem
        have : y = z - x := by omega
        rwa [← this]
      exact ite_false_eq hne _ _
  · apply Finset.sum_eq_zero
    intro y _
    have hne : z ≠ x + y := by omega
    exact ite_false_eq hne _ _

/-- Discrete convolution formula for the probability mass of `d₁.add d₂`. -/
theorem prob_add (d₁ d₂ : FinDist) (z : ℕ) :
    (d₁.add d₂).prob z =
      ∑ x ∈ d₁.support, d₁.prob x * (if x ≤ z then d₂.prob (z - x) else 0) := by
  classical
  rw [prob_def, add, PMF.bind_apply]
  have htsum :
      (∑' x : ℕ, d₁.pmf x * (d₂.pmf.map (fun y ↦ x + y)) z) =
        ∑ x ∈ d₁.support, d₁.pmf x * (d₂.pmf.map (fun y ↦ x + y)) z := by
    refine tsum_eq_sum fun x hx ↦ ?_
    have hzero : d₁.pmf x = 0 :=
      (d₁.pmf.apply_eq_zero_iff x).mpr (by simpa [mem_support_iff] using hx)
    simp [hzero]
  rw [htsum, ENNReal.toReal_sum (fun x _ ↦
    ENNReal.mul_ne_top (d₁.pmf.apply_ne_top x) ((d₂.pmf.map _).apply_ne_top z))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [ENNReal.toReal_mul, ← prob_def]
  congr 1
  change (d₂.map (fun y ↦ x + y)).prob z = if x ≤ z then d₂.prob (z - x) else 0
  rw [prob_map]
  exact sum_ite_eq_add_right d₂ x z

/-- Cumulative distribution function of `d₁.add d₂`. -/
theorem cdf_add (d₁ d₂ : FinDist) (τ : ℕ) :
    (d₁.add d₂).cdf τ = ∑ x ∈ d₁.support, d₁.prob x * (d₂.map (fun y ↦ x + y)).cdf τ := by
  have hcdf_eq :
      ∀ x : ℕ, (d₂.map (fun y ↦ x + y)).cdf τ =
        ∑ z ∈ Finset.range (τ + 1), if x ≤ z then d₂.prob (z - x) else 0 := by
    intro x
    rw [cdf_def]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [prob_map]
    exact sum_ite_eq_add_right d₂ x z
  rw [cdf_def]
  simp only [prob_add, Finset.mul_sum, hcdf_eq]
  exact Finset.sum_comm

private lemma sum_support_mul_ite_le (d₁ d₂ : FinDist) (z : ℕ) :
    (∑ x ∈ d₁.support, d₁.prob x * (if x ≤ z then d₂.prob (z - x) else 0)) =
      ∑ x ∈ Finset.range (z + 1), d₁.prob x * d₂.prob (z - x) := by
  have h1 :
      (∑ x ∈ d₁.support, d₁.prob x * (if x ≤ z then d₂.prob (z - x) else 0)) =
        ∑ x ∈ d₁.support ∪ Finset.range (z + 1),
          d₁.prob x * (if x ≤ z then d₂.prob (z - x) else 0) := by
    refine Finset.sum_subset Finset.subset_union_left fun x _ hx ↦ ?_
    rw [d₁.prob_eq_zero_of_notMem_support hx, zero_mul]
  have h3 :
      (∑ x ∈ Finset.range (z + 1), d₁.prob x * d₂.prob (z - x)) =
        ∑ x ∈ Finset.range (z + 1),
          d₁.prob x * (if x ≤ z then d₂.prob (z - x) else 0) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.mem_range] at hx
    rw [ite_true_eq (Nat.lt_succ_iff.mp hx)]
  have h4 :
      (∑ x ∈ Finset.range (z + 1),
        d₁.prob x * (if x ≤ z then d₂.prob (z - x) else 0)) =
        ∑ x ∈ d₁.support ∪ Finset.range (z + 1),
          d₁.prob x * (if x ≤ z then d₂.prob (z - x) else 0) := by
    refine Finset.sum_subset Finset.subset_union_right fun x _ hx ↦ ?_
    rw [Finset.mem_range, not_lt] at hx
    rw [ite_false_eq (Nat.not_le.mpr hx), mul_zero]
  rw [h1, ← h4, ← h3]

/-- Commutativity of independent convolution `d₁.add d₂ = d₂.add d₁`. -/
theorem add_comm (d₁ d₂ : FinDist) : d₁.add d₂ = d₂.add d₁ := by
  apply ext_prob
  intro z
  rw [prob_add, prob_add, sum_support_mul_ite_le d₁ d₂ z, sum_support_mul_ite_le d₂ d₁ z,
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Finset.mem_range] at hx
  have hsub₁ : z + 1 - 1 - x = z - x := by omega
  have hsub₂ : z - (z - x) = x := by omega
  rw [hsub₁, hsub₂, mul_comm]

end FinDist

end Papers.arxiv_2405_20912
