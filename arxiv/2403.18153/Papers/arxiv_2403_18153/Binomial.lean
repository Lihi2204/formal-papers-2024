/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David J. Aldous, Madelyn Cruz, Shi Feng,
   "Markov chains and mappings of distributions on compact spaces II: Numerics and Conjectures",
   arXiv:2403.18153, https://arxiv.org/abs/2403.18153. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2403_18153.SymmetryFixedPoints

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Two Elements — The Binomial Case and $2^k$ Mixing Time

Formalizes the two-element space $S = \{a, b\}$ (modeled on `Bool` with `true` $= a$, `false` $= b$,
and the discrete $0$–$1$ metric) for `nearestKernel` and `nearestStationary` ($\pi_{j,k}$), under
standard Lean axioms:

* **Two-point bridge**: `twoElemProb`, `binomialTransitionAB`, `binomialTransitionBA`, exact
  identities with `ProbabilityTheory.binomial` and `nearestKernel`, and conjugacy of
  `nearestStationary` and its iterates with `binomialStationaryMap`.
* **Symmetry, continuity, and monotonicity**: fixed points $0, 1/2, 1$, reflection symmetry
  $\pi_{j,k}(1 - p) = 1 - \pi_{j,k}(p)$, global continuity, and strict monotonicity on $[0, 1]$.
* **Order-$2^k$ mixing time**: exact variation distance $\frac{1}{2}(1 - 2^{-(k-1)})^t$ for $j = 1$
  and uniform $\theta$, giving $2^{k-2} \le t_{\mathrm{mix}}(1/4) \le 2^{k-1}$.
* **Qualitative regimes and $2 \le k \le 9$ classification**: `IsBinomialTypeI`, `IsBinomialTypeII`,
  `IsBinomialTypeIII`, universal Type I ($2j \le k + 1$) and Type II ($j = k$) theorems, $10^{-5}$
  brackets for critical fixed points, `binomial_table_one_classification`, and
  `not_isBinomialTypeII_seven_eight`.

## Source correspondence & errata

* `mappings_long.tex` (`arXiv:2403.18153`), Section 2 Remark (b)
  (lines 299–301) and Section 4 (`\label{sec:binomial}`, lines 484–561, Table `\ref{Table:1}`).
* **Erratum**: Table `\ref{Table:1}` (row $k = 8$, line 548) lists $(j, k) = (7, 8)$ under `(ii)`,
  whereas $(7, 8)$ has type `(iii)` with $p_{\mathrm{crit}} \in (0.04476, 0.04477)$
  (`exists_critical_seven_eight`, `isBinomialTypeIII_seven_eight`,
  `not_isBinomialTypeII_seven_eight`).
-/

public section

noncomputable section

namespace Papers.arxiv_2403_18153

open MeasureTheory Set Filter Topology ProbabilityTheory Finset
open scoped ENNReal NNReal ProbabilityTheory

section TwoPointSpace

/-- Discrete `0`–`1` metric on `Bool` modeling $S = \{a, b\}$ (`true` $= a$, `false` $= b$). -/
scoped instance instMetricSpaceBool : MetricSpace Bool :=
  MetricSpace.ofDistTopology (fun a b : Bool ↦ if a = b then 0 else 1)
    (fun _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd rfl h)
    (fun a b ↦ by cases a <;> cases b <;> rfl)
    (fun a b c ↦ by cases a <;> cases b <;> cases c <;> norm_num)
    (fun s ↦ by
      refine ⟨fun _ x hx ↦ ⟨1, zero_lt_one, fun y hy ↦ ?_⟩, fun _ ↦ isOpen_discrete s⟩
      have hxy : x = y := by
        by_contra hne; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hy; linarith
      rwa [← hxy])
    (fun a b h ↦ by
      by_contra hne; rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hne] at h; norm_num at h)

private lemma dist_bool_eq (a b : Bool) : dist a b = if a = b then 0 else 1 := rfl

private lemma isometry_bool_not : Isometry Bool.not :=
  Isometry.of_dist_eq fun a b ↦ by cases a <;> cases b <;> rfl

/-- For `p ∈ [0, 1]`, `p • δ_true + (1 - p) • δ_false` on `Bool` is a probability measure. -/
theorem isProbabilityMeasure_twoElemMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure
      (ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false) :=
  ⟨by
    simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]⟩

/-- Probability distribution on `Bool` assigning mass `p` to `true` and `1 - p` to `false`. -/
def twoElemProb (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ProbabilityMeasure Bool :=
  ⟨ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false,
    isProbabilityMeasure_twoElemMeasure hp0 hp1⟩

/-- Definitional unfolding of `twoElemProb`. -/
theorem twoElemProb_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    twoElemProb p hp0 hp1 =
      ⟨ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false,
        isProbabilityMeasure_twoElemMeasure hp0 hp1⟩ := by rfl

/-- Underlying measure of `twoElemProb p hp0 hp1`. -/
@[simp]
theorem coe_twoElemProb (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (twoElemProb p hp0 hp1 : Measure Bool) =
      ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false := by
  rfl

private lemma twoElemProb_apply_true {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (twoElemProb p hp0 hp1 : Measure Bool) {true} = ENNReal.ofReal p := by simp

private lemma twoElemProb_apply_false {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (twoElemProb p hp0 hp1 : Measure Bool) {false} = ENNReal.ofReal (1 - p) := by simp

/-- `twoElemProb p hp0 hp1` assigns real mass `p` to `{true}`. -/
theorem twoElemProb_real_true (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (twoElemProb p hp0 hp1 : Measure Bool).real {true} = p := by
  rw [measureReal_def, twoElemProb_apply_true, ENNReal.toReal_ofReal hp0]

/-- `twoElemProb p hp0 hp1` assigns real mass `1 - p` to `{false}`. -/
theorem twoElemProb_real_false (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (twoElemProb p hp0 hp1 : Measure Bool).real {false} = 1 - p := by
  rw [measureReal_def, twoElemProb_apply_false, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

private lemma measure_bool_real_false (μ : Measure Bool) [IsProbabilityMeasure μ] :
    μ.real {false} = 1 - μ.real {true} := by
  have hcompl : ({true} : Set Bool)ᶜ = {false} := by ext b; cases b <;> simp
  have hsum := probReal_add_probReal_compl (μ := μ) (measurableSet_singleton true)
  rw [hcompl] at hsum; linarith

private lemma measure_bool_eq_of_real_true {μ ν : Measure Bool} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : μ.real {true} = ν.real {true}) : μ = ν := by
  rw [Measure.ext_iff_singleton]; intro b; cases b
  · rw [← ofReal_measureReal (μ := μ), ← ofReal_measureReal (μ := ν),
      measure_bool_real_false, measure_bool_real_false, h]
  · rw [← ofReal_measureReal (μ := μ), ← ofReal_measureReal (μ := ν), h]

/-- Every probability measure on `Bool` equals `twoElemProb (θ.real {true}) ...`. -/
theorem eq_twoElemProb (θ : ProbabilityMeasure Bool) :
    θ = twoElemProb ((θ : Measure Bool).real {true}) measureReal_nonneg (by simp) :=
  ProbabilityMeasure.toMeasure_injective
    (measure_bool_eq_of_real_true (by simp only [twoElemProb_real_true]))

/-- At `p = 0`, `twoElemProb` equals `diracProb false`. -/
theorem twoElemProb_zero (hp0 : (0 : ℝ) ≤ 0 := le_rfl) (hp1 : (0 : ℝ) ≤ 1 := zero_le_one) :
    twoElemProb 0 hp0 hp1 = diracProb false :=
  ProbabilityMeasure.toMeasure_injective
    (measure_bool_eq_of_real_true (by simp [coe_diracProb, measureReal_def]))

/-- At `p = 1`, `twoElemProb` equals `diracProb true`. -/
theorem twoElemProb_one (hp0 : (0 : ℝ) ≤ 1 := zero_le_one) (hp1 : (1 : ℝ) ≤ 1 := le_rfl) :
    twoElemProb 1 hp0 hp1 = diracProb true :=
  ProbabilityMeasure.toMeasure_injective
    (measure_bool_eq_of_real_true (by simp [coe_diracProb, measureReal_def]))

/-- At `p = 1 / 2`, `twoElemProb` equals the uniform distribution `twoPointProb true false`. -/
theorem twoElemProb_half (hp0 : (0 : ℝ) ≤ 1 / 2 := by norm_num)
    (hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num) :
    twoElemProb (1 / 2) hp0 hp1 = twoPointProb true false := by
  apply ProbabilityMeasure.toMeasure_injective; refine measure_bool_eq_of_real_true ?_
  rw [twoElemProb_real_true, coe_twoPointProb, measureReal_def]
  simp only [smul_apply, add_apply, Measure.dirac_apply' _ (measurableSet_singleton true),
    Set.indicator_of_mem (Set.mem_singleton true),
    Set.indicator_of_notMem (by decide : false ∉ ({true} : Set Bool)), Pi.one_apply, add_zero,
    smul_eq_mul, mul_one, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num

private lemma tvDist_div_two_bool_eq (μ ν : Measure Bool) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : tvDist μ ν / 2 = |μ.real {true} - ν.real {true}| := by
  have huniv : μ univ = ν univ := by rw [measure_univ, measure_univ]
  refine le_antisymm ?_
    (abs_measureReal_sub_le_tvDist_div_two huniv (measurableSet_singleton true))
  rw [tvDist_div_two_le_iff huniv (abs_nonneg _)]; intro A _
  by_cases ht : true ∈ A <;> by_cases hf : false ∈ A
  · rw [show A = univ by ext b; cases b <;> simp [ht, hf], probReal_univ, probReal_univ,
      sub_self, abs_zero]
    exact abs_nonneg _
  · simp [show A = {true} by ext b; cases b <;> simp [ht, hf]]
  · rw [show A = {false} by ext b; cases b <;> simp [ht, hf], measure_bool_real_false,
      measure_bool_real_false, show 1 - μ.real {true} - (1 - ν.real {true}) =
        -(μ.real {true} - ν.real {true}) by ring, abs_neg]
  · simp [show A = ∅ by ext b; cases b <;> simp [ht, hf]]

end TwoPointSpace

section BinomialBridge

/-- Transition probability $k_{a,b} = \Pr(\mathrm{Bin}(k, p) < j)$ from `true` to `false`. -/
def binomialTransitionAB (j k : ℕ) (p : ℝ) : ℝ :=
  ∑ i ∈ Finset.range j, (k.choose i : ℝ) * p ^ i * (1 - p) ^ (k - i)

/-- Definitional unfolding of `binomialTransitionAB`. -/
theorem binomialTransitionAB_def (j k : ℕ) (p : ℝ) :
    binomialTransitionAB j k p =
      ∑ i ∈ Finset.range j, (k.choose i : ℝ) * p ^ i * (1 - p) ^ (k - i) := by rfl

/-- Transition probability $k_{b,a} = \Pr(\mathrm{Bin}(k, p) > k - j)$ from `false` to `true`. -/
def binomialTransitionBA (j k : ℕ) (p : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc (k - j + 1) k, (k.choose i : ℝ) * p ^ i * (1 - p) ^ (k - i)

/-- Definitional unfolding of `binomialTransitionBA`. -/
theorem binomialTransitionBA_def (j k : ℕ) (p : ℝ) :
    binomialTransitionBA j k p =
      ∑ i ∈ Finset.Icc (k - j + 1) k, (k.choose i : ℝ) * p ^ i * (1 - p) ^ (k - i) := by rfl

private lemma binomialTransitionAB_nonneg (j k : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binomialTransitionAB j k p := by
  have : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  rw [binomialTransitionAB_def]; exact Finset.sum_nonneg fun _ _ ↦ by positivity

private lemma binomialTransitionBA_nonneg (j k : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binomialTransitionBA j k p := by
  have : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  rw [binomialTransitionBA_def]; exact Finset.sum_nonneg fun _ _ ↦ by positivity

private lemma binomial_measureReal_finset (k : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (s : Finset ℕ) :
    (ProbabilityTheory.binomial k ⟨p, hp0, hp1⟩).real (s : Set ℕ) =
      ∑ i ∈ s, (k.choose i : ℝ) * p ^ i * (1 - p) ^ (k - i) := by
  rw [measureReal_def, ← MeasureTheory.sum_measure_singleton,
    ENNReal.toReal_sum (fun i _ ↦ measure_ne_top _ _)]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simpa [measureReal_def] using ProbabilityTheory.binomial_real_singleton k i ⟨p, hp0, hp1⟩

/-- Exact identity $\mathrm{binomialTransitionAB}\ j\ k\ p = \Pr(\mathrm{Bin}(k, p) < j)$. -/
theorem binomialTransitionAB_eq_binomial (j k : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binomialTransitionAB j k p =
      (ProbabilityTheory.binomial k ⟨p, hp0, hp1⟩).real (Set.Iio j) := by
  rw [← Finset.coe_range j, binomial_measureReal_finset k hp0 hp1, binomialTransitionAB_def]

/-- Exact identity $\mathrm{binomialTransitionBA}\ j\ k\ p = \Pr(\mathrm{Bin}(k, p) > k - j)$. -/
theorem binomialTransitionBA_eq_binomial (j k : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binomialTransitionBA j k p =
      (ProbabilityTheory.binomial k ⟨p, hp0, hp1⟩).real (Set.Ioi (k - j)) := by
  let μ := ProbabilityTheory.binomial k ⟨p, hp0, hp1⟩
  have hae := ProbabilityTheory.ae_le_of_hasLaw_binomial (X := id) (n := k) (p := ⟨p, hp0, hp1⟩)
    (P := μ) ⟨aemeasurable_id, Measure.map_id⟩
  have hsupp : μ (Set.Ioi k) = 0 := by rw [ae_iff] at hae; convert hae using 2; ext m; simp
  have heq : μ (Set.Ioi (k - j)) = μ (Finset.Icc (k - j + 1) k : Set ℕ) := by
    refine le_antisymm ?_ (measure_mono fun m hm ↦ by
      simp only [Finset.coe_Icc, Set.mem_Icc, Set.mem_Ioi] at hm ⊢; omega)
    calc μ (Set.Ioi (k - j))
      _ ≤ μ ((Finset.Icc (k - j + 1) k : Set ℕ) ∪ Set.Ioi k) := measure_mono fun m hm ↦ by
          simp only [Set.mem_Ioi, Set.mem_union, Finset.coe_Icc, Set.mem_Icc] at hm ⊢; omega
      _ ≤ μ (Finset.Icc (k - j + 1) k : Set ℕ) + μ (Set.Ioi k) := measure_union_le _ _
      _ = μ (Finset.Icc (k - j + 1) k : Set ℕ) := by rw [hsupp, add_zero]
  rw [measureReal_def, heq, ← measureReal_def, binomial_measureReal_finset k hp0 hp1,
    binomialTransitionBA_def]

private lemma binomialTransitionBA_eq_AB_one_sub {j k : ℕ} (hjk : j ≤ k) (p : ℝ) :
    binomialTransitionBA j k p = binomialTransitionAB j k (1 - p) := by
  rw [binomialTransitionBA_def, binomialTransitionAB_def]
  refine Finset.sum_bij (fun i _ ↦ k - i)
    (fun i hi ↦ by rcases Finset.mem_Icc.mp hi with ⟨_, _⟩; exact Finset.mem_range.mpr (by omega))
    (fun i₁ hi₁ i₂ hi₂ h ↦ by
      have := (Finset.mem_Icc.mp hi₁).2; have := (Finset.mem_Icc.mp hi₂).2; omega)
    (fun r hr ↦ by
      have := Finset.mem_range.mp hr
      exact ⟨k - r, Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le k r⟩, by omega⟩)
    (fun i hi ↦ by
      have hi2 := (Finset.mem_Icc.mp hi).2
      rw [Nat.choose_symm hi2, Nat.sub_sub_self hi2, sub_sub_cancel]; ring)

private lemma card_true_add_card_false {k : ℕ} (y : Fin k → Bool) :
    #{i : Fin k | y i = true} + #{i : Fin k | y i = false} = k := by
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin k ↦ y i = true)
      (Finset.univ.filter fun i : Fin k ↦ y i = false) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ Bool.noConfusion (h1.symm.trans h2)
  rw [← Finset.card_union_of_disjoint hdisj, show (Finset.univ.filter fun i : Fin k ↦ y i = true) ∪
      (Finset.univ.filter fun i : Fin k ↦ y i = false) = Finset.univ by ext i; cases y i <;> simp,
    Finset.card_univ, Fintype.card_fin]

private lemma bool_tieGroup_step_eq {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) (b : Bool)
    (y : Fin k → Bool) :
    ((tieGroup b y j).card : ℝ≥0∞)⁻¹ *
        ∑ i ∈ tieGroup b y j, ({!b} : Set Bool).indicator 1 (y i) =
      if #{i : Fin k | y i = b} < j then 1 else 0 := by
  have hcloser_not : ∀ i : Fin k, y i = !b → closerCount b y i = #{m : Fin k | y m = b} := by
    intro i hi; rw [closerCount_def]; congr 1; ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, dist_bool_eq, hi]
    cases b <;> cases y m <;> simp
  split_ifs with hlt
  · have hall : ∀ i ∈ tieGroup b y j, y i = !b := by
      intro i hi; rcases mem_tieGroup.mp hi with ⟨_, hhi2⟩; by_contra hne
      have hyb : y i = b := by cases hb : b <;> cases hy : y i <;> simp_all
      have hc0 : closerCount b y i = 0 := by
        rw [closerCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro m _; simp only [dist_bool_eq, hyb]; split_ifs <;> norm_num
      have ht : tieCount b y i = #{m : Fin k | y m = b} := by
        rw [tieCount_def]; congr 1; ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, dist_bool_eq, hyb]
        cases b <;> cases y m <;> simp
      omega
    have hsum : ∑ i ∈ tieGroup b y j, ({!b} : Set Bool).indicator (1 : Bool → ℝ≥0∞) (y i) =
        ((tieGroup b y j).card : ℝ≥0∞) := by
      rw [Finset.sum_congr rfl (fun i hi ↦ by
        rw [hall i hi, Set.indicator_of_mem (Set.mem_singleton _) 1, Pi.one_apply]),
        Finset.sum_const, nsmul_eq_mul, mul_one]
    have hpos : ((tieGroup b y j).card : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (tieGroup_nonempty b y hj1 hjk).card_pos.ne'
    rw [hsum, ENNReal.inv_mul_cancel hpos (ENNReal.natCast_ne_top _)]
  · have hall : ∀ i ∈ tieGroup b y j, y i = b := by
      intro i hi; rcases mem_tieGroup.mp hi with ⟨hhi1, _⟩; by_contra hne
      have hynot : y i = !b := by cases hb : b <;> cases hy : y i <;> simp_all
      exact hlt (hcloser_not i hynot ▸ hhi1)
    rw [Finset.sum_eq_zero fun i hi ↦ by
      rw [hall i hi]; exact Set.indicator_of_notMem (by cases b <;> simp) 1, mul_zero]

private lemma pi_twoElemProb_singleton {k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (y : Fin k → Bool) :
    (Measure.pi fun _ : Fin k ↦ (twoElemProb p hp0 hp1 : Measure Bool)) {y} =
      ENNReal.ofReal (p ^ #{i : Fin k | y i = true} *
        (1 - p) ^ (k - #{i : Fin k | y i = true})) := by
  rw [show ({y} : Set (Fin k → Bool)) = Set.univ.pi (fun i : Fin k ↦ {y i}) by
      ext z; simp [funext_iff],
    Measure.pi_pi, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun i : Fin k ↦ y i = true)]
  have htrue : ∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ y i = true),
      (twoElemProb p hp0 hp1 : Measure Bool) {y i} =
      (ENNReal.ofReal p) ^ #{i : Fin k | y i = true} := by
    rw [Finset.prod_congr rfl (fun i hi ↦ by
      rw [(Finset.mem_filter.mp hi).2, twoElemProb_apply_true]), Finset.prod_const]
  have hcard_f : #{i : Fin k | y i = false} = k - #{i : Fin k | y i = true} := by
    have := card_true_add_card_false y; omega
  have hfalse : ∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ ¬ y i = true),
      (twoElemProb p hp0 hp1 : Measure Bool) {y i} =
      (ENNReal.ofReal (1 - p)) ^ (k - #{i : Fin k | y i = true}) := by
    rw [show Finset.univ.filter (fun i : Fin k ↦ ¬ y i = true) =
      Finset.univ.filter (fun i : Fin k ↦ y i = false) by ext i; cases y i <;> simp,
      Finset.prod_congr rfl (fun i hi ↦ by
        rw [(Finset.mem_filter.mp hi).2, twoElemProb_apply_false]), Finset.prod_const, hcard_f]
  rw [htrue, hfalse, ← ENNReal.ofReal_pow hp0, ← ENNReal.ofReal_pow (sub_nonneg.mpr hp1),
    ← ENNReal.ofReal_mul (pow_nonneg hp0 _)]

private lemma card_filter_card_true_eq (k i : ℕ) :
    #{y : Fin k → Bool | #{r : Fin k | y r = true} = i} = k.choose i := by
  rw [show k.choose i = ((Finset.univ : Finset (Fin k)).powersetCard i).card by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]]
  refine Finset.card_bij (fun y _ ↦ Finset.univ.filter fun r : Fin k ↦ y r = true)
    (fun y hy ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hy).2⟩)
    (fun y₁ _ y₂ _ h ↦ funext fun r ↦ Bool.eq_iff_iff.mpr (by simpa using Finset.ext_iff.mp h r))
    (fun s hs ↦ ⟨fun r ↦ decide (r ∈ s), ?_, by ext r; simp⟩)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
  rw [show (Finset.univ.filter fun r : Fin k ↦ r ∈ s) = s by ext r; simp]
  exact (Finset.mem_powersetCard.mp hs).2

/-- From state `true`, `nearestKernel (twoElemProb p hp0 hp1) j k` jumps to `false` with
probability `binomialTransitionAB j k p`. -/
theorem nearestKernel_twoElemProb_true_false {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (nearestKernel (twoElemProb p hp0 hp1) j k true).real {false} =
      binomialTransitionAB j k p := by
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hstep : ∀ y : Fin k → Bool,
      ((tieGroup true y j).card : ℝ≥0∞)⁻¹ *
        ∑ i ∈ tieGroup true y j, ({false} : Set Bool).indicator 1 (y i) =
      if #{i : Fin k | y i = true} < j then 1 else 0 := bool_tieGroup_step_eq hj1 hjk true
  have hker : nearestKernel (twoElemProb p hp0 hp1) j k true {false} =
      ENNReal.ofReal (binomialTransitionAB j k p) := by
    rw [nearestKernel_apply_of_le hj1 hjk true (measurableSet_singleton false)]
    simp_rw [hstep, lintegral_fintype, pi_twoElemProb_singleton hp0 hp1]
    have hite : ∀ y : Fin k → Bool,
        (if #{i : Fin k | y i = true} < j then (1 : ℝ≥0∞) else 0) *
            ENNReal.ofReal (p ^ #{i : Fin k | y i = true} *
              (1 - p) ^ (k - #{i : Fin k | y i = true})) =
          if #{i : Fin k | y i = true} < j then
            ENNReal.ofReal (p ^ #{i : Fin k | y i = true} *
              (1 - p) ^ (k - #{i : Fin k | y i = true}))
          else 0 := fun y ↦ by split_ifs <;> simp
    simp_rw [hite, ← Finset.sum_filter]
    have hdisj : (↑(Finset.range j) : Set ℕ).PairwiseDisjoint
        (fun i ↦ Finset.univ.filter fun y : Fin k → Bool ↦ #{r : Fin k | y r = true} = i) :=
      fun _ _ _ _ hne ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
    rw [show (Finset.univ.filter fun y : Fin k → Bool ↦ #{r : Fin k | y r = true} < j) =
        (Finset.range j).biUnion
          (fun i ↦ Finset.univ.filter fun y : Fin k → Bool ↦ #{r : Fin k | y r = true} = i) by
        ext y; simp [Finset.mem_biUnion, Finset.mem_range],
      Finset.sum_biUnion hdisj, binomialTransitionAB_def,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_congr rfl (fun y hy ↦ by rw [(Finset.mem_filter.mp hy).2]),
      Finset.sum_const, card_filter_card_true_eq, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity), mul_assoc]
  rw [measureReal_def, hker, ENNReal.toReal_ofReal (binomialTransitionAB_nonneg j k hp0 hp1)]

/-- From state `false`, `nearestKernel (twoElemProb p hp0 hp1) j k` jumps to `true` with
probability `binomialTransitionBA j k p`. -/
theorem nearestKernel_twoElemProb_false_true {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (nearestKernel (twoElemProb p hp0 hp1) j k false).real {true} =
      binomialTransitionBA j k p := by
  have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have h1p1 : 1 - p ≤ 1 := sub_le_self 1 hp0
  have hpre : Bool.not ⁻¹' ({true} : Set Bool) = {false} := by ext b; cases b <;> simp
  have hmap : (twoElemProb (1 - p) h1p0 h1p1).map Bool.not = twoElemProb p hp0 hp1 := by
    apply ProbabilityMeasure.toMeasure_injective; refine measure_bool_eq_of_real_true ?_
    rw [ProbabilityMeasure.toMeasure_map, twoElemProb_real_true, measureReal_def,
      Measure.map_apply isometry_bool_not.continuous.measurable (measurableSet_singleton true),
      hpre, twoElemProb_apply_false, sub_sub_cancel, ENNReal.toReal_ofReal hp0]
  have hker : (nearestKernel (twoElemProb (1 - p) h1p0 h1p1) j k true).map Bool.not =
      nearestKernel (twoElemProb p hp0 hp1) j k false :=
    nearestKernel_map_of_isometry_to isometry_bool_not hmap j k true
  have htrue : (nearestKernel (twoElemProb p hp0 hp1) j k false) {true} =
      (nearestKernel (twoElemProb (1 - p) h1p0 h1p1) j k true) {false} := by
    rw [← hker, Measure.map_apply isometry_bool_not.continuous.measurable
      (measurableSet_singleton true), hpre]
  rw [measureReal_def, htrue, ← measureReal_def,
    nearestKernel_twoElemProb_true_false hj1 hjk h1p0 h1p1, binomialTransitionBA_eq_AB_one_sub hjk]

private lemma binomialTransitionAB_zero {j : ℕ} (hj1 : 1 ≤ j) (k : ℕ) :
    binomialTransitionAB j k 0 = 1 := by
  rw [binomialTransitionAB_def, Finset.sum_eq_single 0 (fun _ _ hi ↦ by simp [zero_pow hi])
    (fun h0 ↦ absurd (Finset.mem_range.mpr hj1) h0)]; simp

private lemma binomialTransitionAB_one {j k : ℕ} (hjk : j ≤ k) :
    binomialTransitionAB j k 1 = 0 := by
  rw [binomialTransitionAB_def]
  exact Finset.sum_eq_zero fun i hi ↦ by
    have hik : k - i ≠ 0 := by have := Finset.mem_range.mp hi; omega
    simp [zero_pow hik]

private lemma binomialTransition_denom_pos {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 < binomialTransitionBA j k p + binomialTransitionAB j k p := by
  rcases eq_or_lt_of_le hp1 with rfl | hp1_lt
  · rw [binomialTransitionBA_eq_AB_one_sub hjk, sub_self, binomialTransitionAB_zero hj1 k,
      binomialTransitionAB_one hjk]; norm_num
  · have h1p : 0 < 1 - p := sub_pos.mpr hp1_lt
    refine add_pos_of_nonneg_of_pos (binomialTransitionBA_nonneg j k hp0 hp1) ?_
    rw [binomialTransitionAB_def]
    exact (show (0 : ℝ) < (k.choose 0 : ℝ) * p ^ 0 * (1 - p) ^ (k - 0) by simp [h1p]).trans_le
      (Finset.single_le_sum (f := fun i ↦ (k.choose i : ℝ) * p ^ i * (1 - p) ^ (k - i))
        (fun _ _ ↦ by positivity) (Finset.mem_range.mpr hj1))

/-- Scalar stationary distribution map $\pi_{j,k} : \mathbb{R} \to \mathbb{R}$ clamped outside
`[0, 1]` and given on `(0, 1)` by $k_{b,a} / (k_{b,a} + k_{a,b})$. -/
def binomialStationaryMap (j k : ℕ) (p : ℝ) : ℝ :=
  if p ≤ 0 then 0
  else if 1 ≤ p then 1
  else binomialTransitionBA j k p / (binomialTransitionBA j k p + binomialTransitionAB j k p)

/-- Definitional unfolding of `binomialStationaryMap`. -/
theorem binomialStationaryMap_def (j k : ℕ) (p : ℝ) :
    binomialStationaryMap j k p =
      if p ≤ 0 then 0
      else if 1 ≤ p then 1
      else binomialTransitionBA j k p /
        (binomialTransitionBA j k p + binomialTransitionAB j k p) := by rfl

private lemma binomialStationaryMap_eq_div {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binomialStationaryMap j k p =
      binomialTransitionBA j k p / (binomialTransitionBA j k p + binomialTransitionAB j k p) := by
  rcases eq_or_lt_of_le hp0 with rfl | hp0_pos
  · simp [binomialStationaryMap_def, binomialTransitionBA_eq_AB_one_sub hjk,
      binomialTransitionAB_one hjk]
  · rcases eq_or_lt_of_le hp1 with rfl | hp1_lt
    · simp [binomialStationaryMap_def, binomialTransitionBA_eq_AB_one_sub hjk,
        binomialTransitionAB_zero hj1 k, binomialTransitionAB_one hjk]
    · rw [binomialStationaryMap_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hp0_pos)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hp1_lt))]

/-- `binomialStationaryMap j k p` is always nonnegative. -/
theorem binomialStationaryMap_nonneg (j k : ℕ) (p : ℝ) : 0 ≤ binomialStationaryMap j k p := by
  rw [binomialStationaryMap_def]; split_ifs with h0 h1
  · exact le_rfl
  · exact zero_le_one
  · exact div_nonneg (binomialTransitionBA_nonneg j k (le_of_not_ge h0) (le_of_not_ge h1))
      (add_nonneg (binomialTransitionBA_nonneg j k (le_of_not_ge h0) (le_of_not_ge h1))
        (binomialTransitionAB_nonneg j k (le_of_not_ge h0) (le_of_not_ge h1)))

/-- `binomialStationaryMap j k p` is always at most `1`. -/
theorem binomialStationaryMap_le_one (j k : ℕ) (p : ℝ) : binomialStationaryMap j k p ≤ 1 := by
  rw [binomialStationaryMap_def]; split_ifs with h0 h1
  · exact zero_le_one
  · exact le_rfl
  · have hBA := binomialTransitionBA_nonneg j k (le_of_not_ge h0) (le_of_not_ge h1)
    have hAB := binomialTransitionAB_nonneg j k (le_of_not_ge h0) (le_of_not_ge h1)
    exact div_le_one_of_le₀ (le_add_of_nonneg_right hAB) (add_nonneg hBA hAB)

/-- Nonnegativity of all iterates `(binomialStationaryMap j k)^[n] p` starting from `0 ≤ p`. -/
theorem binomialStationaryMap_iterate_nonneg {p : ℝ} (hp0 : 0 ≤ p) (j k n : ℕ) :
    0 ≤ (binomialStationaryMap j k)^[n] p := by
  induction n with
  | zero => exact hp0
  | succ n _ => rw [Function.iterate_succ_apply']; exact binomialStationaryMap_nonneg j k _

/-- Upper bound `≤ 1` for all iterates `(binomialStationaryMap j k)^[n] p` starting from `p ≤ 1`.
-/
theorem binomialStationaryMap_iterate_le_one {p : ℝ} (hp1 : p ≤ 1) (j k n : ℕ) :
    (binomialStationaryMap j k)^[n] p ≤ 1 := by
  induction n with
  | zero => exact hp1
  | succ n _ => rw [Function.iterate_succ_apply']; exact binomialStationaryMap_le_one j k _

private lemma bind_bool_real_true (μ : Measure Bool) [IsProbabilityMeasure μ]
    (κ : Kernel Bool Bool) [IsMarkovKernel κ] :
    (μ.bind κ).real {true} =
      μ.real {true} * (κ true).real {true} + μ.real {false} * (κ false).real {true} := by
  have hbind : (μ.bind κ) {true} = μ {true} * κ true {true} + μ {false} * κ false {true} := by
    rw [Measure.bind_apply (measurableSet_singleton true) (Kernel.aemeasurable _),
      lintegral_fintype, Fintype.sum_bool, mul_comm (κ true {true}), mul_comm (κ false {true})]
  rw [measureReal_def, hbind, ENNReal.toReal_add
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul]; rfl

/-- Exact bridge theorem: on `Bool`, `nearestStationary` sends `twoElemProb p hp0 hp1` to
`twoElemProb (binomialStationaryMap j k p) ...` whenever `1 ≤ j ≤ k` and `2 ≤ k`. -/
theorem nearestStationary_twoElemProb {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) (hk : 2 ≤ k)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    nearestStationary (twoElemProb p hp0 hp1) j k =
      twoElemProb (binomialStationaryMap j k p)
        (binomialStationaryMap_nonneg j k p) (binomialStationaryMap_le_one j k p) := by
  symm; refine eq_nearestStationary_of_invariant (twoElemProb p hp0 hp1) hj1 hjk hk ?_
  rw [Kernel.Invariant]; refine measure_bool_eq_of_real_true ?_
  rw [bind_bool_real_true, twoElemProb_real_true, twoElemProb_real_false]
  have hktr : (nearestKernel (twoElemProb p hp0 hp1) j k true).real {true} =
      1 - binomialTransitionAB j k p := by
    have := measure_bool_real_false (nearestKernel (twoElemProb p hp0 hp1) j k true)
    rw [nearestKernel_twoElemProb_true_false hj1 hjk hp0 hp1] at this; linarith
  rw [hktr, nearestKernel_twoElemProb_false_true hj1 hjk hp0 hp1,
    binomialStationaryMap_eq_div hj1 hjk hp0 hp1]
  have hden := (binomialTransition_denom_pos hj1 hjk hp0 hp1).ne'
  field_simp [hden]; ring

/-- Exact iterate bridge between `(nearestStationary · j k)^[n]` on `Bool` and
`(binomialStationaryMap j k)^[n]` on `[0, 1]`. -/
theorem iterate_nearestStationary_twoElemProb {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) (hk : 2 ≤ k)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    (fun μ ↦ nearestStationary μ j k)^[n] (twoElemProb p hp0 hp1) =
      twoElemProb ((binomialStationaryMap j k)^[n] p)
        (binomialStationaryMap_iterate_nonneg hp0 j k n)
        (binomialStationaryMap_iterate_le_one hp1 j k n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, nearestStationary_twoElemProb hj1 hjk hk]
    simp_rw [Function.iterate_succ_apply']

end BinomialBridge

section SymmetryAndMonotonicity

/-- `0` is a universal fixed point of `binomialStationaryMap j k`. -/
@[simp]
theorem binomialStationaryMap_zero (j k : ℕ) : binomialStationaryMap j k 0 = 0 := by
  simp [binomialStationaryMap_def]

/-- `1` is a universal fixed point of `binomialStationaryMap j k`. -/
@[simp]
theorem binomialStationaryMap_one (j k : ℕ) : binomialStationaryMap j k 1 = 1 := by
  simp [binomialStationaryMap_def]

/-- Reflection symmetry $\pi_{j,k}(1 - p) = 1 - \pi_{j,k}(p)$ on `[0, 1]` for `1 ≤ j ≤ k`. -/
theorem binomialStationaryMap_one_sub {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binomialStationaryMap j k (1 - p) = 1 - binomialStationaryMap j k p := by
  rw [binomialStationaryMap_eq_div hj1 hjk (sub_nonneg.mpr hp1) (sub_le_self 1 hp0),
    binomialStationaryMap_eq_div hj1 hjk hp0 hp1]
  have hBA : binomialTransitionBA j k (1 - p) = binomialTransitionAB j k p := by
    rw [binomialTransitionBA_eq_AB_one_sub hjk, sub_sub_cancel]
  have hAB : binomialTransitionAB j k (1 - p) = binomialTransitionBA j k p :=
    (binomialTransitionBA_eq_AB_one_sub hjk p).symm
  rw [hBA, hAB]
  have hden := (binomialTransition_denom_pos hj1 hjk hp0 hp1).ne'
  have hden' : binomialTransitionAB j k p + binomialTransitionBA j k p ≠ 0 := by
    linarith [binomialTransition_denom_pos hj1 hjk hp0 hp1]
  field_simp [hden, hden']; ring

/-- `1 / 2` is a fixed point of `binomialStationaryMap j k` for all `1 ≤ j ≤ k`. -/
theorem binomialStationaryMap_half {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    binomialStationaryMap j k (1 / 2) = 1 / 2 := by
  have hsym := binomialStationaryMap_one_sub hj1 hjk (p := 1 / 2) (by norm_num) (by norm_num)
  norm_num at hsym; linarith

/-- Reflection symmetry along all iterates of `binomialStationaryMap j k` on `[0, 1]`. -/
theorem binomialStationaryMap_iterate_one_sub {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    (binomialStationaryMap j k)^[n] (1 - p) = 1 - (binomialStationaryMap j k)^[n] p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih,
      binomialStationaryMap_one_sub hj1 hjk (binomialStationaryMap_iterate_nonneg hp0 j k n)
        (binomialStationaryMap_iterate_le_one hp1 j k n), Function.iterate_succ_apply']

/-- `binomialStationaryMap j k` is continuous on `ℝ` whenever `1 ≤ j ≤ k`. -/
theorem continuous_binomialStationaryMap {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    Continuous (binomialStationaryMap j k) := by
  have hAB : Continuous (binomialTransitionAB j k) := by
    rw [show binomialTransitionAB j k = fun p ↦
      ∑ i ∈ Finset.range j, (k.choose i : ℝ) * p ^ i * (1 - p) ^ (k - i) from rfl]; fun_prop
  have hBA : Continuous (binomialTransitionBA j k) := by
    rw [show binomialTransitionBA j k = fun p ↦
      ∑ i ∈ Finset.Icc (k - j + 1) k, (k.choose i : ℝ) * p ^ i * (1 - p) ^ (k - i) from rfl]
    fun_prop
  have hIcc : ContinuousOn (binomialStationaryMap j k) (Set.Icc 0 1) :=
    (hBA.continuousOn.div (hBA.add hAB).continuousOn fun _ (hp : _ ∈ Set.Icc (0 : ℝ) 1) ↦
      (binomialTransition_denom_pos hj1 hjk hp.1 hp.2).ne').congr
      fun _ (hp : _ ∈ Set.Icc (0 : ℝ) 1) ↦ binomialStationaryMap_eq_div hj1 hjk hp.1 hp.2
  have hIic : ContinuousOn (binomialStationaryMap j k) (Set.Iic 0) :=
    (continuousOn_const (c := (0 : ℝ))).congr fun _ (hp : _ ≤ 0) ↦ by
      simp [binomialStationaryMap_def, hp]
  have hIci : ContinuousOn (binomialStationaryMap j k) (Set.Ici 1) :=
    (continuousOn_const (c := (1 : ℝ))).congr fun _ (hp : 1 ≤ _) ↦ by
      simp [binomialStationaryMap_def, show ¬ _ ≤ (0 : ℝ) by linarith, hp]
  have h01 : ContinuousOn (binomialStationaryMap j k) (Set.Iic 1) := by
    rw [show Set.Iic (1 : ℝ) = Set.Iic 0 ∪ Set.Icc 0 1 by
      ext x; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Icc]
      exact ⟨fun h ↦ if hx : x ≤ 0 then Or.inl hx else Or.inr ⟨le_of_not_ge hx, h⟩,
        fun h ↦ by rcases h with h | ⟨_, h⟩ <;> linarith⟩]
    exact hIic.union_of_isClosed hIcc isClosed_Iic isClosed_Icc
  rw [← continuousOn_univ, ← Set.Iic_union_Ici (a := (1 : ℝ))]
  exact h01.union_of_isClosed hIci isClosed_Iic isClosed_Ici

private lemma hasDerivAt_binomialTransitionAB {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) (p : ℝ) :
    HasDerivAt (binomialTransitionAB j k)
      (-(k : ℝ) * ((k - 1).choose (j - 1) : ℝ) * p ^ (j - 1) * (1 - p) ^ (k - j)) p := by
  let g : ℕ → ℝ := fun i ↦
    if i = 0 then 0 else (k : ℝ) * ((k - 1).choose (i - 1) : ℝ) * p ^ (i - 1) * (1 - p) ^ (k - i)
  have hterm : ∀ i ∈ Finset.range j,
      HasDerivAt (fun x : ℝ ↦ (k.choose i : ℝ) * x ^ i * (1 - x) ^ (k - i))
        (g i - g (i + 1)) p := by
    intro i hi
    have hik : i < k := (Finset.mem_range.mp hi).trans_le hjk
    have hk1 : 1 ≤ k := Nat.one_le_of_lt hik
    have hki1 : 1 ≤ k - i := by omega
    have h1_sub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) p := by
      simpa using (hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id p)
    have h1x : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (k - i))
        (-((k - i : ℕ) : ℝ) * (1 - p) ^ (k - i - 1)) p :=
      (h1_sub.pow (k - i)).congr_deriv (by ring)
    have hchoose_r : (k.choose i : ℝ) * ((k - i : ℕ) : ℝ) = (k : ℝ) * ((k - 1).choose i : ℝ) := by
      have hsym1 : k.choose (k - i) = k.choose i := Nat.choose_symm hik.le
      have hsym2 : (k - 1).choose (k - i - 1) = (k - 1).choose i := by
        rw [← Nat.choose_symm (by omega : i ≤ k - 1)]; congr 1; omega
      have h2 := Nat.add_one_mul_choose_eq (k - 1) (k - i - 1)
      rw [Nat.sub_add_cancel hk1, Nat.sub_add_cancel hki1, hsym1, hsym2] at h2
      exact_mod_cast h2.symm
    rcases eq_or_ne i 0 with rfl | hi0
    · have hd := h1x.const_mul (k.choose 0 : ℝ)
      rw [show (fun x : ℝ ↦ (k.choose 0 : ℝ) * (1 - x) ^ (k - 0)) =
        (fun x : ℝ ↦ (k.choose 0 : ℝ) * x ^ 0 * (1 - x) ^ (k - 0)) by ext x; ring] at hd
      exact hd.congr_deriv (by simp [g])
    · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
      have hx := (hasDerivAt_pow i p).const_mul (k.choose i : ℝ)
      have hchoose_l : (k.choose i : ℝ) * (i : ℝ) = (k : ℝ) * ((k - 1).choose (i - 1) : ℝ) := by
        have h2 := Nat.add_one_mul_choose_eq (k - 1) (i - 1)
        rw [Nat.sub_add_cancel hk1, Nat.sub_add_cancel hi1] at h2; exact_mod_cast h2.symm
      refine (hx.mul h1x).congr_deriv ?_
      simp only [g, hi0, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel, show k - (i + 1) = k - i - 1 by omega]
      linear_combination p ^ (i - 1) * (1 - p) ^ (k - i) * hchoose_l -
        p ^ i * (1 - p) ^ (k - i - 1) * hchoose_r
  have hsum := HasDerivAt.fun_sum hterm
  rw [show (fun x : ℝ ↦ ∑ i ∈ Finset.range j, (k.choose i : ℝ) * x ^ i * (1 - x) ^ (k - i)) =
    binomialTransitionAB j k by ext x; exact (binomialTransitionAB_def j k x).symm,
    Finset.sum_range_sub' g j] at hsum
  simpa [g, show j ≠ 0 by omega] using hsum

/-- `binomialStationaryMap j k` is strictly increasing on `[0, 1]` for `1 ≤ j ≤ k`. -/
theorem strictMonoOn_binomialStationaryMap {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    StrictMonoOn (binomialStationaryMap j k) (Set.Icc 0 1) := by
  have hcont : ContinuousOn (binomialTransitionAB j k) (Set.Icc 0 1) := by
    rw [show binomialTransitionAB j k = fun p ↦
      ∑ i ∈ Finset.range j, (k.choose i : ℝ) * p ^ i * (1 - p) ^ (k - i) from rfl]; fun_prop
  have hanti : StrictAntiOn (binomialTransitionAB j k) (Set.Icc 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) hcont fun p hp ↦ ?_
    rw [interior_Icc] at hp; rw [(hasDerivAt_binomialTransitionAB hj1 hjk p).deriv]
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (hj1.trans hjk)
    have hch : (0 : ℝ) < ((k - 1).choose (j - 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : j - 1 ≤ k - 1)
    have hpos := mul_pos (mul_pos (mul_pos hk0 hch) (pow_pos hp.1 (j - 1)))
      (pow_pos (sub_pos.mpr hp.2) (k - j))
    linarith
  intro p hp q hq hpq
  rw [binomialStationaryMap_eq_div hj1 hjk hp.1 hp.2,
    binomialStationaryMap_eq_div hj1 hjk hq.1 hq.2,
    div_lt_div_iff₀ (binomialTransition_denom_pos hj1 hjk hp.1 hp.2)
      (binomialTransition_denom_pos hj1 hjk hq.1 hq.2)]
  have hBA_lt : binomialTransitionBA j k p < binomialTransitionBA j k q := by
    rw [binomialTransitionBA_eq_AB_one_sub hjk, binomialTransitionBA_eq_AB_one_sub hjk]
    exact hanti ⟨sub_nonneg.mpr hq.2, sub_le_self 1 hq.1⟩
      ⟨sub_nonneg.mpr hp.2, sub_le_self 1 hp.1⟩ (by linarith)
  have hAB_gt := hanti hp hq hpq
  have hBA_p := binomialTransitionBA_nonneg j k hp.1 hp.2
  have hAB_q := binomialTransitionAB_nonneg j k hq.1 hq.2
  nlinarith

end SymmetryAndMonotonicity

section MixingTimeRemark

private lemma twoPointProb_one_pow_real_true {k : ℕ} (hk : 1 ≤ k) (t : ℕ) :
    (((nearestKernel (twoPointProb true false) 1 k ^ t : Kernel Bool Bool) ∘ₘ
      Measure.dirac true).real {true}) =
      1 / 2 + (1 / 2 : ℝ) * (1 - 1 / (2 : ℝ) ^ (k - 1)) ^ t := by
  let q : ℝ := 1 / (2 : ℝ) ^ (k - 1)
  have hq : (1 / 2 : ℝ) ^ k = q / 2 := by
    calc (1 / 2 : ℝ) ^ k = (1 / 2 : ℝ) ^ ((k - 1) + 1) := by rw [Nat.sub_add_cancel hk]
      _ = q / 2 := by dsimp [q]; rw [pow_succ, one_div_pow]; ring
  have hhalf : twoPointProb true false = twoElemProb (1 / 2) (by norm_num) (by norm_num) :=
    (twoElemProb_half (by norm_num) (by norm_num)).symm
  have hAB : (nearestKernel (twoPointProb true false) 1 k true).real {false} = q / 2 := by
    rw [hhalf, nearestKernel_twoElemProb_true_false le_rfl hk, binomialTransitionAB_def]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right, Nat.cast_one,
      pow_zero, Nat.sub_zero, one_mul]
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hq]
  have hBA : (nearestKernel (twoPointProb true false) 1 k false).real {true} = q / 2 := by
    rw [hhalf, nearestKernel_twoElemProb_false_true le_rfl hk,
      binomialTransitionBA_eq_AB_one_sub hk, binomialTransitionAB_def]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right, Nat.cast_one,
      pow_zero, Nat.sub_zero, one_mul]
    rw [show (1 : ℝ) - (1 - 1 / 2) = 1 / 2 by norm_num, hq]
  have hAA : (nearestKernel (twoPointProb true false) 1 k true).real {true} = 1 - q / 2 := by
    have := measure_bool_real_false (nearestKernel (twoPointProb true false) 1 k true); linarith
  induction t with
  | zero => rw [pow_zero, Kernel.one_def, Measure.id_comp, measureReal_def]; norm_num
  | succ t ih =>
    let K : Kernel Bool Bool := nearestKernel (twoPointProb true false) 1 k
    have hstep : ((K ^ (t + 1) : Kernel Bool Bool) ∘ₘ Measure.dirac true) =
        K ∘ₘ ((K ^ t : Kernel Bool Bool) ∘ₘ Measure.dirac true) := by
      rw [pow_succ']
      exact (Measure.comp_assoc (μ := Measure.dirac true) (κ := K ^ t) (η := K)).symm
    rw [hstep]
    change (((K ^ t : Kernel Bool Bool) ∘ₘ Measure.dirac true).bind K).real {true} = _
    rw [bind_bool_real_true, measure_bool_real_false, ih, hAA, hBA, pow_succ]
    dsimp [q]; ring

/-- Exact total-variation distance formula for `nearestKernel (twoPointProb true false) 1 k`
starting from `true`: at step `t`, $D(t) = \frac{1}{2}(1 - 2^{-(k - 1)})^t$. -/
theorem tvDist_div_two_twoPointProb_one_pow_eq {k : ℕ} (hk : 1 ≤ k) (t : ℕ) :
    tvDist
        ((nearestKernel (twoPointProb true false) 1 k ^ t : Kernel Bool Bool) ∘ₘ
          Measure.dirac true)
        (twoPointProb true false : Measure Bool) / 2 =
      (1 / 2 : ℝ) * (1 - 1 / (2 : ℝ) ^ (k - 1)) ^ t := by
  rw [tvDist_div_two_bool_eq, twoPointProb_one_pow_real_true hk t]
  have h12 : (twoPointProb true false : Measure Bool).real {true} = 1 / 2 := by
    rw [← twoElemProb_half (by norm_num) (by norm_num), twoElemProb_real_true]
  have hr0 : 0 ≤ 1 - 1 / (2 : ℝ) ^ (k - 1) := by
    have := div_le_one_of_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k - 1)) (by positivity)
    linarith
  rw [h12, add_sub_cancel_left, abs_of_nonneg (mul_nonneg (by norm_num) (pow_nonneg hr0 t))]

/-- Lower bound of order $2^k$ on the $1/4$-mixing time: for $k \ge 2$, whenever the variation
distance to `twoPointProb true false` is at most $1/4$, the step count satisfies
$2^{k - 2} \le t$. -/
theorem two_pow_sub_two_le_of_tvDist_div_two_le_quarter {k t : ℕ} (hk : 2 ≤ k)
    (hmix : tvDist
        ((nearestKernel (twoPointProb true false) 1 k ^ t : Kernel Bool Bool) ∘ₘ
          Measure.dirac true)
        (twoPointProb true false : Measure Bool) / 2 ≤ 1 / 4) :
    2 ^ (k - 2) ≤ t := by
  rw [tvDist_div_two_twoPointProb_one_pow_eq (Nat.one_le_of_lt hk) t] at hmix
  let x : ℝ := 1 / (2 : ℝ) ^ (k - 1)
  have hx_le : x ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  have hbern : 1 - (t : ℝ) * x ≤ (1 - x) ^ t := by
    simpa [sub_eq_add_neg, mul_neg] using one_add_mul_le_pow (a := -x) (by linarith) t
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
  have hmul := (mul_le_mul_iff_of_pos_right hpos).mpr (show (1 : ℝ) / 2 ≤ (t : ℝ) * x by linarith)
  rw [show (t : ℝ) * x * (2 : ℝ) ^ (k - 1) = (t : ℝ) by dsimp [x]; field_simp [hpos.ne'],
    show (2 : ℝ) ^ (k - 1) = 2 * (2 : ℝ) ^ (k - 2) by
      rw [show k - 1 = (k - 2) + 1 by omega, pow_succ, mul_comm]] at hmul
  exact_mod_cast (show ((2 ^ (k - 2) : ℕ) : ℝ) ≤ (t : ℝ) by push_cast; linarith)

/-- Complementary upper bound of order $2^k$: for $k \ge 1$ and $t \ge 2^{k - 1}$, the variation
distance to `twoPointProb true false` is at most $1/4$. -/
theorem tvDist_div_two_twoPointProb_one_pow_le_quarter {k t : ℕ} (hk : 1 ≤ k)
    (ht : 2 ^ (k - 1) ≤ t) :
    tvDist
        ((nearestKernel (twoPointProb true false) 1 k ^ t : Kernel Bool Bool) ∘ₘ
          Measure.dirac true)
        (twoPointProb true false : Measure Bool) / 2 ≤ 1 / 4 := by
  rw [tvDist_div_two_twoPointProb_one_pow_eq hk t]
  let x : ℝ := 1 / (2 : ℝ) ^ (k - 1)
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  have hpow_prod : (1 - x) ^ t * (1 + x) ^ t ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (sub_nonneg.mpr hx1) (by linarith)) (by nlinarith [sq_nonneg x])
  have hbern : 1 + (t : ℝ) * x ≤ (1 + x) ^ t := one_add_mul_le_pow (by linarith) t
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
  have htx : 1 ≤ (t : ℝ) * x :=
    (show (1 : ℝ) = (2 : ℝ) ^ (k - 1) * x by dsimp [x]; field_simp [hpos.ne']).trans_le
      (mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hx0)
  have hmul : (1 - x) ^ t * 2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (sub_nonneg.mpr hx1) t)).trans hpow_prod
  linarith

end MixingTimeRemark

section QualitativeClassification

/-- Qualitative type `(i)`: iterates converge to `0` from every `p ∈ (0, 1 / 2)`. -/
def IsBinomialTypeI (j k : ℕ) : Prop :=
  ∀ p ∈ Set.Ioo (0 : ℝ) (1 / 2), Tendsto (fun n ↦ (binomialStationaryMap j k)^[n] p) atTop (𝓝 0)

/-- Definitional unfolding of `IsBinomialTypeI`. -/
theorem isBinomialTypeI_def (j k : ℕ) :
    IsBinomialTypeI j k = (∀ p ∈ Set.Ioo (0 : ℝ) (1 / 2),
      Tendsto (fun n ↦ (binomialStationaryMap j k)^[n] p) atTop (𝓝 0)) := by rfl

/-- Characterization of `IsBinomialTypeI`. -/
@[simp, grind =]
theorem isBinomialTypeI_iff {j k : ℕ} :
    IsBinomialTypeI j k ↔ ∀ p ∈ Set.Ioo (0 : ℝ) (1 / 2),
      Tendsto (fun n ↦ (binomialStationaryMap j k)^[n] p) atTop (𝓝 0) := by rfl

/-- Qualitative type `(ii)`: iterates converge to `1 / 2` from every `p ∈ (0, 1 / 2)`. -/
def IsBinomialTypeII (j k : ℕ) : Prop :=
  ∀ p ∈ Set.Ioo (0 : ℝ) (1 / 2),
    Tendsto (fun n ↦ (binomialStationaryMap j k)^[n] p) atTop (𝓝 (1 / 2))

/-- Definitional unfolding of `IsBinomialTypeII`. -/
theorem isBinomialTypeII_def (j k : ℕ) :
    IsBinomialTypeII j k = (∀ p ∈ Set.Ioo (0 : ℝ) (1 / 2),
      Tendsto (fun n ↦ (binomialStationaryMap j k)^[n] p) atTop (𝓝 (1 / 2))) := by rfl

/-- Characterization of `IsBinomialTypeII`. -/
@[simp, grind =]
theorem isBinomialTypeII_iff {j k : ℕ} :
    IsBinomialTypeII j k ↔ ∀ p ∈ Set.Ioo (0 : ℝ) (1 / 2),
      Tendsto (fun n ↦ (binomialStationaryMap j k)^[n] p) atTop (𝓝 (1 / 2)) := by rfl

/-- Qualitative type `(iii)`: existence of an unstable fixed point `p_crit ∈ (0, 1 / 2)`
separating the basins of `0` and `1 / 2`. -/
def IsBinomialTypeIII (j k : ℕ) : Prop :=
  ∃ p_crit ∈ Set.Ioo (0 : ℝ) (1 / 2), binomialStationaryMap j k p_crit = p_crit ∧
    (∀ p ∈ Set.Ioo 0 p_crit, Tendsto (fun n ↦ (binomialStationaryMap j k)^[n] p) atTop (𝓝 0)) ∧
    (∀ p ∈ Set.Ioo p_crit (1 / 2),
      Tendsto (fun n ↦ (binomialStationaryMap j k)^[n] p) atTop (𝓝 (1 / 2)))

/-- Definitional unfolding of `IsBinomialTypeIII`. -/
theorem isBinomialTypeIII_def (j k : ℕ) :
    IsBinomialTypeIII j k = (∃ p_crit ∈ Set.Ioo (0 : ℝ) (1 / 2),
      binomialStationaryMap j k p_crit = p_crit ∧
      (∀ p ∈ Set.Ioo 0 p_crit, Tendsto (fun n ↦ (binomialStationaryMap j k)^[n] p) atTop (𝓝 0)) ∧
      (∀ p ∈ Set.Ioo p_crit (1 / 2),
        Tendsto (fun n ↦ (binomialStationaryMap j k)^[n] p) atTop (𝓝 (1 / 2)))) := by rfl

/-- Characterization of `IsBinomialTypeIII`. -/
@[simp, grind =]
theorem isBinomialTypeIII_iff {j k : ℕ} :
    IsBinomialTypeIII j k ↔ ∃ p_crit ∈ Set.Ioo (0 : ℝ) (1 / 2),
      binomialStationaryMap j k p_crit = p_crit ∧
      (∀ p ∈ Set.Ioo 0 p_crit, Tendsto (fun n ↦ (binomialStationaryMap j k)^[n] p) atTop (𝓝 0)) ∧
      (∀ p ∈ Set.Ioo p_crit (1 / 2),
        Tendsto (fun n ↦ (binomialStationaryMap j k)^[n] p) atTop (𝓝 (1 / 2))) := by rfl

/-- Mutual exclusivity between `IsBinomialTypeI` and `IsBinomialTypeII`. -/
theorem IsBinomialTypeI.not_typeII {j k : ℕ} (hI : IsBinomialTypeI j k) :
    ¬ IsBinomialTypeII j k := fun hII ↦ by
  have hp : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := by constructor <;> norm_num
  have heq := tendsto_nhds_unique (hI _ hp) (hII _ hp); norm_num at heq

/-- Mutual exclusivity between `IsBinomialTypeI` and `IsBinomialTypeIII`. -/
theorem IsBinomialTypeI.not_typeIII {j k : ℕ} (hI : IsBinomialTypeI j k) :
    ¬ IsBinomialTypeIII j k := by
  rintro ⟨pc, hpc, _, _, hup⟩
  have heq := tendsto_nhds_unique (hI ((pc + 1 / 2) / 2) ⟨by linarith [hpc.1], by linarith [hpc.2]⟩)
    (hup ((pc + 1 / 2) / 2) ⟨by linarith [hpc.2], by linarith [hpc.2]⟩)
  norm_num at heq

/-- Mutual exclusivity between `IsBinomialTypeII` and `IsBinomialTypeIII`. -/
theorem IsBinomialTypeII.not_typeIII {j k : ℕ} (hII : IsBinomialTypeII j k) :
    ¬ IsBinomialTypeIII j k := by
  rintro ⟨pc, hpc, _, hlo, _⟩
  have heq := tendsto_nhds_unique (hlo (pc / 2) ⟨by linarith [hpc.1], by linarith [hpc.1]⟩)
    (hII (pc / 2) ⟨by linarith [hpc.1], by linarith [hpc.2]⟩)
  norm_num at heq

private lemma tendsto_iterate_down {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) {a b : ℝ}
    (ha0 : 0 ≤ a) (hb1 : b ≤ 1) (hfa : binomialStationaryMap j k a = a)
    (hdown : ∀ p ∈ Set.Ioo a b, binomialStationaryMap j k p < p)
    {p : ℝ} (hp : p ∈ Set.Ioo a b) :
    Tendsto (fun n ↦ (binomialStationaryMap j k)^[n] p) atTop (𝓝 a) := by
  let f := binomialStationaryMap j k
  have hmono := strictMonoOn_binomialStationaryMap hj1 hjk
  have hmem : ∀ n, f^[n] p ∈ Set.Ioo a b := fun n ↦ by
    induction n with
    | zero => exact hp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨hfa ▸ hmono ⟨ha0, (ih.1.trans ih.2).le.trans hb1⟩
        ⟨ha0.trans ih.1.le, ih.2.le.trans hb1⟩ ih.1, (hdown _ ih).trans ih.2⟩
  have hanti : Antitone (fun n ↦ f^[n] p) :=
    antitone_nat_of_succ_le fun n ↦ Function.iterate_succ_apply' f n p ▸ (hdown _ (hmem n)).le
  have hbdd : BddBelow (Set.range fun n ↦ f^[n] p) := ⟨a, by rintro _ ⟨n, rfl⟩; exact (hmem n).1.le⟩
  have htend := tendsto_atTop_ciInf hanti hbdd
  have htend1 : Tendsto (fun n ↦ f (f^[n] p)) atTop (𝓝 (⨅ n, f^[n] p)) := by
    simpa only [Function.iterate_succ_apply'] using (tendsto_add_atTop_iff_nat 1).mpr htend
  have hfix : f (⨅ n, f^[n] p) = ⨅ n, f^[n] p :=
    tendsto_nhds_unique (((continuous_binomialStationaryMap hj1 hjk).tendsto _).comp htend) htend1
  have heq : (⨅ n, f^[n] p) = a := by
    rcases eq_or_lt_of_le (le_ciInf fun n ↦ (hmem n).1.le) with heq | hlt
    · exact heq.symm
    · exact absurd hfix (hdown _ ⟨hlt, (ciInf_le hbdd 0).trans_lt hp.2⟩).ne
  rwa [heq] at htend

private lemma tendsto_iterate_up {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) {a b : ℝ}
    (ha0 : 0 ≤ a) (hb1 : b ≤ 1)
    (hfb : binomialStationaryMap j k b = b)
    (hup : ∀ p ∈ Set.Ioo a b, p < binomialStationaryMap j k p)
    {p : ℝ} (hp : p ∈ Set.Ioo a b) :
    Tendsto (fun n ↦ (binomialStationaryMap j k)^[n] p) atTop (𝓝 b) := by
  have hdown := tendsto_iterate_down hj1 hjk (a := 1 - b) (b := 1 - a) (sub_nonneg.mpr hb1)
    (sub_le_self 1 ha0)
    (by rw [binomialStationaryMap_one_sub hj1 hjk (ha0.trans (hp.1.trans hp.2).le) hb1, hfb])
    (fun q hq ↦ by
      have h := hup (1 - q) ⟨by linarith [hq.2], by linarith [hq.1]⟩
      rw [binomialStationaryMap_one_sub hj1 hjk (by linarith [hq.1, hb1])
        (by linarith [hq.2, ha0])] at h
      linarith)
    (p := 1 - p) ⟨by linarith [hp.2], by linarith [hp.1]⟩
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hdown
  simp_rw [binomialStationaryMap_iterate_one_sub hj1 hjk (ha0.trans hp.1.le) (hp.2.le.trans hb1),
    sub_sub_cancel] at hsub
  exact hsub

private lemma binomialStationaryMap_sub_eq {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binomialStationaryMap j k p - p =
      ((1 - p) * binomialTransitionBA j k p - p * binomialTransitionAB j k p) /
        (binomialTransitionBA j k p + binomialTransitionAB j k p) := by
  rw [binomialStationaryMap_eq_div hj1 hjk hp0 hp1]
  have hden := (binomialTransition_denom_pos hj1 hjk hp0 hp1).ne'
  field_simp [hden]; ring

/-- Universal Type II theorem: for every $k \ge 2$, $(k, k)$ has qualitative type `(ii)`. -/
theorem isBinomialTypeII_self {k : ℕ} (hk : 2 ≤ k) : IsBinomialTypeII k k := by
  have hk1 : 1 ≤ k := Nat.one_le_of_lt hk
  have hAB_eq : ∀ y : ℝ, binomialTransitionAB k k y = 1 - y ^ k := fun y ↦ by
    have hfull : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * y ^ i * (1 - y) ^ (k - i) = 1 := by
      rw [Finset.sum_congr rfl fun i _ ↦ show (k.choose i : ℝ) * y ^ i * (1 - y) ^ (k - i) =
        y ^ i * (1 - y) ^ (k - i) * (k.choose i : ℝ) by ring, ← add_pow, add_sub_cancel, one_pow]
    rw [Finset.sum_range_succ, ← binomialTransitionAB_def] at hfull
    simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_mul] at hfull
    linarith
  intro p hp
  refine tendsto_iterate_up hk1 le_rfl le_rfl (by norm_num)
    (binomialStationaryMap_half hk1 le_rfl) (fun x hx ↦ ?_) hp
  have hx1_le : x ≤ 1 := by linarith [hx.2]
  rw [← sub_pos, binomialStationaryMap_sub_eq hk1 le_rfl hx.1.le hx1_le]
  refine div_pos ?_ (binomialTransition_denom_pos hk1 le_rfl hx.1.le hx1_le)
  rw [hAB_eq x, binomialTransitionBA_eq_AB_one_sub le_rfl, hAB_eq (1 - x)]
  have hgeom1 : 1 - (1 - x) ^ k = x * ∑ r ∈ Finset.range k, (1 - x) ^ r := by
    have := mul_geom_sum (1 - x) k; linarith
  have hgeom2 : 1 - x ^ k = (1 - x) * ∑ r ∈ Finset.range k, x ^ r := by
    have := mul_geom_sum x k; linarith
  rw [hgeom1, hgeom2, show (1 - x) * (x * ∑ r ∈ Finset.range k, (1 - x) ^ r) -
      x * ((1 - x) * ∑ r ∈ Finset.range k, x ^ r) =
      x * (1 - x) * (∑ r ∈ Finset.range k, (1 - x) ^ r - ∑ r ∈ Finset.range k, x ^ r) by ring,
    ← Finset.sum_sub_distrib]
  have hxlt : x < 1 - x := by linarith [hx.2]
  exact mul_pos (mul_pos hx.1 (by linarith [hx.2]))
    ((show (0 : ℝ) < (1 - x) ^ 1 - x ^ 1 by linarith).trans_le
      (Finset.single_le_sum (fun r _ ↦ sub_nonneg.mpr (pow_le_pow_left₀ hx.1.le hxlt.le r))
        (Finset.mem_range.mpr hk)))

/-- Universal Type I theorem: for every $k \ge 2$ and $1 \le j$ with $2 j \le k + 1$, $(j, k)$
has qualitative type `(i)`. -/
theorem isBinomialTypeI_of_two_mul_le_succ {j k : ℕ} (hk : 2 ≤ k) (hj1 : 1 ≤ j)
    (h2j : 2 * j ≤ k + 1) : IsBinomialTypeI j k := by
  have hjk : j ≤ k := by omega
  intro p hp
  refine tendsto_iterate_down hj1 hjk le_rfl (by norm_num) (binomialStationaryMap_zero j k)
    (fun x hx ↦ ?_) hp
  have hx1_le : x ≤ 1 := by linarith [hx.2]
  rw [← sub_neg, binomialStationaryMap_sub_eq hj1 hjk hx.1.le hx1_le]
  refine div_neg_of_neg_of_pos ?_ (binomialTransition_denom_pos hj1 hjk hx.1.le hx1_le)
  rw [binomialTransitionBA_eq_AB_one_sub hjk, binomialTransitionAB_def, binomialTransitionAB_def]
  simp only [sub_sub_cancel]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hx0 : 0 < x := hx.1
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  have hxlt : x < 1 - x := by linarith [hx.2]
  have hle : ∀ i ∈ Finset.range j,
      (1 - x) * ((k.choose i : ℝ) * (1 - x) ^ i * x ^ (k - i)) -
        x * ((k.choose i : ℝ) * x ^ i * (1 - x) ^ (k - i)) ≤ 0 := fun i hi ↦ by
    have hexp : i + 1 ≤ k - i := by have := Finset.mem_range.mp hi; omega
    have h1 : x ^ (k - i) = x ^ (i + 1) * x ^ (k - i - (i + 1)) := by
      rw [← pow_add, Nat.add_sub_of_le hexp]
    have h2 : (1 - x) ^ (k - i) = (1 - x) ^ (i + 1) * (1 - x) ^ (k - i - (i + 1)) := by
      rw [← pow_add, Nat.add_sub_of_le hexp]
    rw [h1, h2, show (1 - x) * ((k.choose i : ℝ) * (1 - x) ^ i *
        (x ^ (i + 1) * x ^ (k - i - (i + 1)))) -
        x * ((k.choose i : ℝ) * x ^ i * ((1 - x) ^ (i + 1) * (1 - x) ^ (k - i - (i + 1)))) =
        (k.choose i : ℝ) * x ^ (i + 1) * (1 - x) ^ (i + 1) *
          (x ^ (k - i - (i + 1)) - (1 - x) ^ (k - i - (i + 1))) by
        rw [pow_succ' x i, pow_succ' (1 - x) i]; ring]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (pow_le_pow_left₀ hx0.le hxlt.le _))
  have h0_lt : (1 - x) * ((k.choose 0 : ℝ) * (1 - x) ^ 0 * x ^ (k - 0)) -
      x * ((k.choose 0 : ℝ) * x ^ 0 * (1 - x) ^ (k - 0)) < 0 := by
    rw [show (1 - x) * ((k.choose 0 : ℝ) * (1 - x) ^ 0 * x ^ (k - 0)) -
        x * ((k.choose 0 : ℝ) * x ^ 0 * (1 - x) ^ (k - 0)) =
        x * (1 - x) * (x ^ (k - 1) - (1 - x) ^ (k - 1)) by
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, Nat.sub_zero]
      conv_lhs => rw [← Nat.sub_add_cancel (Nat.one_le_of_lt hk), pow_succ, pow_succ]
      ring]
    exact mul_neg_of_pos_of_neg (mul_pos hx0 hx1)
      (sub_neg.mpr (pow_lt_pow_left₀ hxlt hx0.le (by omega)))
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hj1)]
  exact add_neg_of_neg_of_nonpos h0_lt
    (Finset.sum_nonpos fun i hi ↦ hle i (Finset.mem_of_mem_erase hi))

private def evalPoly : List ℝ → ℝ → ℝ
  | [], _ => 0
  | a :: l, s => a + s * evalPoly l s

private lemma continuous_evalPoly (c : List ℝ) : Continuous (evalPoly c) := by
  induction c with
  | nil => exact continuous_const
  | cons _ _ ih => exact continuous_const.add (continuous_id.mul ih)

private lemma evalPoly_append (l₁ l₂ : List ℝ) (s : ℝ) :
    evalPoly (l₁ ++ l₂) s = evalPoly l₁ s + s ^ l₁.length * evalPoly l₂ s := by
  induction l₁ with
  | nil => simp [evalPoly]
  | cons a l ih => simp only [List.cons_append, evalPoly, ih, List.length_cons, pow_succ']; ring

private lemma evalPoly_neg_of_all_neg {c : List ℝ} (hne : c ≠ []) (hc : ∀ a ∈ c, a < 0) {s : ℝ}
    (hs : 0 < s) : evalPoly c s < 0 := by
  induction c with
  | nil => exact absurd rfl hne
  | cons a l ih =>
    rcases eq_or_ne l [] with rfl | hl
    · simpa [evalPoly] using hc a List.mem_cons_self
    · exact add_neg (hc a List.mem_cons_self)
        (mul_neg_of_pos_of_neg hs (ih hl fun b hb ↦ hc b (List.mem_cons_of_mem a hb)))

private lemma evalPoly_nonneg_of_nonneg {c : List ℝ} (hc : ∀ a ∈ c, 0 ≤ a) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ evalPoly c s := by
  induction c with
  | nil => exact le_rfl
  | cons a l ih =>
    exact add_nonneg (hc a List.mem_cons_self)
      (mul_nonneg hs (ih fun b hb ↦ hc b (List.mem_cons_of_mem a hb)))

private lemma evalPoly_pos_of_all_pos {c : List ℝ} (hne : c ≠ []) (hc : ∀ a ∈ c, 0 < a) {s : ℝ}
    (hs : 0 < s) : 0 < evalPoly c s := by
  cases c with
  | nil => exact absurd rfl hne
  | cons a l =>
    exact add_pos_of_pos_of_nonneg (hc a List.mem_cons_self)
      (mul_nonneg hs.le (evalPoly_nonneg_of_nonneg
        (fun b hb ↦ (hc b (List.mem_cons_of_mem a hb)).le) hs.le))

private lemma monotoneOn_evalPoly {c : List ℝ} (hc : ∀ a ∈ c, 0 ≤ a) :
    MonotoneOn (evalPoly c) (Set.Ici 0) := by
  induction c with
  | nil => exact monotoneOn_const
  | cons a l ih =>
    intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
    have hl : ∀ b ∈ l, 0 ≤ b := fun b hb ↦ hc b (List.mem_cons_of_mem a hb)
    exact add_le_add_right
      (mul_le_mul hxy (ih hl hx hy hxy) (evalPoly_nonneg_of_nonneg hl hx) hy) a

private lemma monotoneOn_evalPoly_div_pow {l : List ℝ} (hl : ∀ a ∈ l, a ≤ 0) :
    MonotoneOn (fun s ↦ evalPoly l s / s ^ (l.length - 1)) (Set.Ioi 0) := by
  induction l with
  | nil => simpa [evalPoly] using monotoneOn_const
  | cons a t ih =>
    cases t with
    | nil => simpa [evalPoly] using monotoneOn_const
    | cons b u =>
      intro x (hx : 0 < x) y (hy : 0 < y) hxy
      have hsplit : ∀ s > 0, evalPoly (a :: b :: u) s / s ^ (u.length + 1) =
          a * (1 / s ^ (u.length + 1)) + evalPoly (b :: u) s / s ^ u.length := fun s hs ↦ by
        simp only [evalPoly, pow_succ']; field_simp [hs.ne']
      simp only [List.length_cons, Nat.add_sub_cancel] at ih ⊢
      rw [hsplit x hx, hsplit y hy]
      have hinv : 1 / y ^ (u.length + 1) ≤ 1 / x ^ (u.length + 1) :=
        one_div_le_one_div_of_le (pow_pos hx _) (pow_le_pow_left₀ hx.le hxy _)
      exact add_le_add (mul_le_mul_of_nonpos_left hinv (hl a List.mem_cons_self))
        (ih (fun c hc ↦ hl c (List.mem_cons_of_mem a hc)) hx hy hxy)

private lemma sum_binomial_scale (j k : ℕ) (hjk : j ≤ k) (u v c : ℝ) :
    c ^ (k + 1) * (u * ∑ i ∈ Finset.range j, (k.choose i : ℝ) * u ^ i * v ^ (k - i)) =
      (u * c) * ∑ i ∈ Finset.range j, (k.choose i : ℝ) * (u * c) ^ i * (v * c) ^ (k - i) := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hkpow : c ^ k = c ^ i * c ^ (k - i) := by
    rw [← pow_add, Nat.add_sub_of_le ((Finset.mem_range.mp hi).le.trans hjk)]
  rw [pow_succ, mul_pow, mul_pow]
  linear_combination (u * ((k.choose i : ℝ) * u ^ i * v ^ (k - i))) * c * hkpow

private lemma binomial_drift_eq_poly (j k : ℕ) (hjk : j ≤ k) {p : ℝ} (hp2 : p < 1 / 2) :
    (1 + 2 * (p / (1 - 2 * p))) ^ (k + 1) *
        ((1 - p) * binomialTransitionBA j k p - p * binomialTransitionAB j k p) =
      let s := p / (1 - 2 * p)
      (1 + s) * (∑ i ∈ Finset.range j, (k.choose i : ℝ) * (1 + s) ^ i * s ^ (k - i)) -
        s * (∑ i ∈ Finset.range j, (k.choose i : ℝ) * s ^ i * (1 + s) ^ (k - i)) := by
  set s := p / (1 - 2 * p)
  have hs_def : s * (1 - 2 * p) = p := div_mul_cancel₀ p (by linarith)
  have hps : p * (1 + 2 * s) = s := by linear_combination -hs_def
  have h1ps : (1 - p) * (1 + 2 * s) = 1 + s := by linear_combination hs_def
  rw [binomialTransitionBA_eq_AB_one_sub hjk, binomialTransitionAB_def, binomialTransitionAB_def]
  simp only [sub_sub_cancel]
  rw [mul_sub, sum_binomial_scale j k hjk, sum_binomial_scale j k hjk, h1ps, hps]

private lemma isBinomialTypeI_of_neg_coeffs {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) (c : List ℝ)
    (hne : c ≠ []) (hc : ∀ a ∈ c, a < 0)
    (hpoly : ∀ s : ℝ,
      (1 + s) * (∑ i ∈ Finset.range j, (k.choose i : ℝ) * (1 + s) ^ i * s ^ (k - i)) -
        s * (∑ i ∈ Finset.range j, (k.choose i : ℝ) * s ^ i * (1 + s) ^ (k - i)) =
      s * (1 + s) * evalPoly c s) : IsBinomialTypeI j k := by
  intro p hp
  refine tendsto_iterate_down hj1 hjk le_rfl (by norm_num) (binomialStationaryMap_zero j k)
    (fun x hx ↦ ?_) hp
  have hx1_le : x ≤ 1 := by linarith [hx.2]
  rw [← sub_neg, binomialStationaryMap_sub_eq hj1 hjk hx.1.le hx1_le]
  refine div_neg_of_neg_of_pos ?_ (binomialTransition_denom_pos hj1 hjk hx.1.le hx1_le)
  let s := x / (1 - 2 * x)
  have hs : 0 < s := div_pos hx.1 (by linarith [hx.2])
  have hdr := (binomial_drift_eq_poly j k hjk hx.2).trans (hpoly s)
  have hrhs : s * (1 + s) * evalPoly c s < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hs (by linarith)) (evalPoly_neg_of_all_neg hne hc hs)
  exact neg_of_mul_neg_right (hdr.trans_lt hrhs) (by positivity)

private lemma exists_critical_of_sign_change {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k)
    (p_lo p_hi : ℝ) (hlo0 : 0 < p_lo) (hlohi : p_lo < p_hi) (hhi2 : p_hi < 1 / 2)
    (l₁ l₂ : List ℝ) (hl₁_ne : l₁ ≠ []) (hl₂_ne : l₂ ≠ [])
    (hl₁ : ∀ a ∈ l₁, a ≤ 0) (hl₂ : ∀ a ∈ l₂, 0 < a)
    (hpoly : ∀ s : ℝ,
      (1 + s) * (∑ i ∈ Finset.range j, (k.choose i : ℝ) * (1 + s) ^ i * s ^ (k - i)) -
        s * (∑ i ∈ Finset.range j, (k.choose i : ℝ) * s ^ i * (1 + s) ^ (k - i)) =
      s * (1 + s) * evalPoly (l₁ ++ l₂) s)
    (hPlo : evalPoly (l₁ ++ l₂) (p_lo / (1 - 2 * p_lo)) < 0)
    (hPhi : 0 < evalPoly (l₁ ++ l₂) (p_hi / (1 - 2 * p_hi))) :
    ∃ p_crit ∈ Set.Ioo p_lo p_hi, binomialStationaryMap j k p_crit = p_crit ∧
      (∀ p ∈ Set.Ioo 0 p_crit, Tendsto (fun n ↦ (binomialStationaryMap j k)^[n] p) atTop (𝓝 0)) ∧
      (∀ p ∈ Set.Ioo p_crit (1 / 2),
        Tendsto (fun n ↦ (binomialStationaryMap j k)^[n] p) atTop (𝓝 (1 / 2))) := by
  let P := evalPoly (l₁ ++ l₂)
  let m := l₁.length - 1
  let Q := fun s : ℝ ↦ evalPoly l₁ s / s ^ m + s * evalPoly l₂ s
  have hm1 : m + 1 = l₁.length := Nat.sub_add_cancel (List.length_pos_iff.mpr hl₁_ne)
  have hPQ : ∀ s > 0, P s = s ^ m * Q s := fun s hs ↦ by
    dsimp [P, Q]; rw [evalPoly_append, ← hm1, pow_succ, mul_add,
      mul_div_cancel₀ _ (pow_ne_zero m hs.ne'), mul_assoc]
  have hQ_mono : StrictMonoOn Q (Set.Ioi 0) := fun a (ha : 0 < a) b (hb : 0 < b) hab ↦
    add_lt_add_of_le_of_lt (monotoneOn_evalPoly_div_pow hl₁ ha hb hab.le)
      ((mul_lt_mul_of_pos_right hab (evalPoly_pos_of_all_pos hl₂_ne hl₂ ha)).trans_le
        (mul_le_mul_of_nonneg_left
          (monotoneOn_evalPoly (fun c hc ↦ (hl₂ c hc).le) ha.le hb.le hab.le) hb.le))
  let s_lo := p_lo / (1 - 2 * p_lo)
  let s_hi := p_hi / (1 - 2 * p_hi)
  have hd_lo : 0 < 1 - 2 * p_lo := by linarith
  have hd_hi : 0 < 1 - 2 * p_hi := by linarith
  have hs_lt : s_lo < s_hi := by dsimp [s_lo, s_hi]; rw [div_lt_div_iff₀ hd_lo hd_hi]; nlinarith
  obtain ⟨sc, hsc_mem, hPsc⟩ := intermediate_value_Icc hs_lt.le
    (continuous_evalPoly (l₁ ++ l₂)).continuousOn ⟨hPlo.le, hPhi.le⟩
  have hsc_pos : 0 < sc := (div_pos hlo0 hd_lo).trans_le hsc_mem.1
  have hsc_oo : sc ∈ Set.Ioo s_lo s_hi :=
    ⟨lt_of_le_of_ne hsc_mem.1 fun h ↦ by rw [← h] at hPsc; exact hPlo.ne hPsc,
      lt_of_le_of_ne hsc_mem.2 fun h ↦ by rw [h] at hPsc; exact hPhi.ne' hPsc⟩
  have hQsc : Q sc = 0 :=
    (mul_eq_zero.mp ((hPQ sc hsc_pos).symm.trans hPsc)).resolve_left (pow_ne_zero m hsc_pos.ne')
  let pc := sc / (1 + 2 * sc)
  have h12sc : 0 < 1 + 2 * sc := by linarith
  have hpc_pos : 0 < pc := div_pos hsc_pos h12sc
  have hpc_half : pc < 1 / 2 := by dsimp [pc]; rw [div_lt_iff₀ h12sc]; linarith
  have hsc_of_pc : pc / (1 - 2 * pc) = sc := by
    have hden : 1 - 2 * pc = 1 / (1 + 2 * sc) := by dsimp [pc]; field_simp [h12sc.ne']; ring
    rw [hden]; dsimp [pc]; field_simp [h12sc.ne']
  have hpc_oo : pc ∈ Set.Ioo p_lo p_hi := ⟨by
    dsimp [pc]; rw [lt_div_iff₀ h12sc]; have := (div_lt_iff₀ hd_lo).mp hsc_oo.1; nlinarith, by
    dsimp [pc]; rw [div_lt_iff₀ h12sc]; have := (lt_div_iff₀ hd_hi).mp hsc_oo.2; nlinarith⟩
  have hfix : binomialStationaryMap j k pc = pc := by
    rw [← sub_eq_zero, binomialStationaryMap_sub_eq hj1 hjk hpc_pos.le (by linarith),
      div_eq_iff (binomialTransition_denom_pos hj1 hjk hpc_pos.le (by linarith)).ne', zero_mul]
    have hdr := (binomial_drift_eq_poly j k hjk hpc_half).trans (hpoly (pc / (1 - 2 * pc)))
    rw [hsc_of_pc, show evalPoly (l₁ ++ l₂) sc = 0 from hPsc, mul_zero] at hdr
    exact (mul_eq_zero.mp hdr).resolve_left (pow_ne_zero (k + 1) (by positivity))
  refine ⟨pc, hpc_oo, hfix, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · refine tendsto_iterate_down hj1 hjk le_rfl (by linarith) (binomialStationaryMap_zero j k)
      (fun x hx ↦ ?_) hp
    have hx_half : x < 1 / 2 := hx.2.trans hpc_half
    have hx1_le : x ≤ 1 := by linarith
    rw [← sub_neg, binomialStationaryMap_sub_eq hj1 hjk hx.1.le hx1_le]
    refine div_neg_of_neg_of_pos ?_ (binomialTransition_denom_pos hj1 hjk hx.1.le hx1_le)
    let s := x / (1 - 2 * x)
    have hdx : 0 < 1 - 2 * x := by linarith
    have hs_pos : 0 < s := div_pos hx.1 hdx
    have hs_lt_sc : s < sc := by
      rw [← hsc_of_pc]; dsimp [s]
      rw [div_lt_div_iff₀ hdx (by linarith : 0 < 1 - 2 * pc)]; nlinarith [hx.2]
    have hPs_neg : P s < 0 := (hPQ s hs_pos).trans_lt
      (mul_neg_of_pos_of_neg (pow_pos hs_pos m) ((hQ_mono hs_pos hsc_pos hs_lt_sc).trans_eq hQsc))
    have hdr := (binomial_drift_eq_poly j k hjk hx_half).trans (hpoly s)
    exact neg_of_mul_neg_right
      (hdr.trans_lt (mul_neg_of_pos_of_neg (mul_pos hs_pos (by linarith)) hPs_neg)) (by positivity)
  · refine tendsto_iterate_up hj1 hjk hpc_pos.le (by norm_num)
      (binomialStationaryMap_half hj1 hjk) (fun x hx ↦ ?_) hp
    have hx1_le : x ≤ 1 := by linarith [hx.2]
    rw [← sub_pos, binomialStationaryMap_sub_eq hj1 hjk (hpc_pos.trans hx.1).le hx1_le]
    refine div_pos ?_ (binomialTransition_denom_pos hj1 hjk (hpc_pos.trans hx.1).le hx1_le)
    let s := x / (1 - 2 * x)
    have hdx : 0 < 1 - 2 * x := by linarith [hx.2]
    have hs_pos : 0 < s := div_pos (hpc_pos.trans hx.1) hdx
    have hsc_lt_s : sc < s := by
      rw [← hsc_of_pc]; dsimp [s]
      rw [div_lt_div_iff₀ (by linarith : 0 < 1 - 2 * pc) hdx]; nlinarith [hx.1]
    have hPs_pos : 0 < P s :=
      (mul_pos (pow_pos hs_pos m) (hQsc ▸ hQ_mono hsc_pos hs_pos hsc_lt_s)).trans_eq
        (hPQ s hs_pos).symm
    have hdr := (binomial_drift_eq_poly j k hjk hx.2).trans (hpoly s)
    exact pos_of_mul_pos_right
      ((mul_pos (mul_pos hs_pos (by linarith)) hPs_pos).trans_eq hdr.symm) (by positivity)

/-- Critical fixed point witness for $(j, k) = (4, 5)$, with
$p_{\mathrm{crit}} \in (0.17267, 0.17268)$. -/
theorem exists_critical_four_five :
    ∃ p_crit ∈ Set.Ioo (17267 / 100000 : ℝ) (17268 / 100000),
      binomialStationaryMap 4 5 p_crit = p_crit ∧
        (∀ p ∈ Set.Ioo 0 p_crit, Tendsto (fun n ↦ (binomialStationaryMap 4 5)^[n] p) atTop (𝓝 0)) ∧
        (∀ p ∈ Set.Ioo p_crit (1 / 2),
          Tendsto (fun n ↦ (binomialStationaryMap 4 5)^[n] p) atTop (𝓝 (1 / 2))) :=
  exists_critical_of_sign_change (by decide) (by decide) _ _ (by norm_num) (by norm_num)
    (by norm_num) [-1] [1, 9, 6] (by simp) (by simp) (by simp) (by simp)
    (fun s ↦ by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      List.cons_append, List.nil_append, evalPoly]; norm_num [Nat.choose]; ring)
    (by norm_num [evalPoly]) (by norm_num [evalPoly])

/-- Critical fixed point witness for $(j, k) = (7, 8)$, with
$p_{\mathrm{crit}} \in (0.04476, 0.04477)$. -/
theorem exists_critical_seven_eight :
    ∃ p_crit ∈ Set.Ioo (4476 / 100000 : ℝ) (4477 / 100000),
      binomialStationaryMap 7 8 p_crit = p_crit ∧
        (∀ p ∈ Set.Ioo 0 p_crit, Tendsto (fun n ↦ (binomialStationaryMap 7 8)^[n] p) atTop (𝓝 0)) ∧
        (∀ p ∈ Set.Ioo p_crit (1 / 2),
          Tendsto (fun n ↦ (binomialStationaryMap 7 8)^[n] p) atTop (𝓝 (1 / 2))) :=
  exists_critical_of_sign_change (by decide) (by decide) _ _ (by norm_num) (by norm_num)
    (by norm_num) [-1] [13, 127, 419, 687, 573, 191] (by simp) (by simp) (by simp) (by simp)
    (fun s ↦ by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      List.cons_append, List.nil_append, evalPoly]; norm_num [Nat.choose]; ring)
    (by norm_num [evalPoly]) (by norm_num [evalPoly])

/-- The pair $(j, k) = (7, 8)$ has qualitative type `(iii)`. -/
theorem isBinomialTypeIII_seven_eight : IsBinomialTypeIII 7 8 := by
  obtain ⟨pc, hpc, hfix, hlo, hhi⟩ := exists_critical_seven_eight
  exact ⟨pc, ⟨by linarith [hpc.1], by linarith [hpc.2]⟩, hfix, hlo, hhi⟩

/-- Refutation of Type II for $(j, k) = (7, 8)$: iterates starting below
$p_{\mathrm{crit}} \approx 0.04476$ converge to `0` rather than `1 / 2`. -/
theorem not_isBinomialTypeII_seven_eight : ¬ IsBinomialTypeII 7 8 :=
  fun hII ↦ hII.not_typeIII isBinomialTypeIII_seven_eight

private lemma typeI_triple {j k : ℕ} {P₁ P₂ P₃ : Prop} (hI : IsBinomialTypeI j k)
    (h1 : P₁) (h2 : ¬ P₂) (h3 : ¬ P₃) :
    (IsBinomialTypeI j k ↔ P₁) ∧ (IsBinomialTypeII j k ↔ P₂) ∧ (IsBinomialTypeIII j k ↔ P₃) :=
  ⟨iff_of_true hI h1, iff_of_false hI.not_typeII h2, iff_of_false hI.not_typeIII h3⟩

private lemma typeII_triple {j k : ℕ} {P₁ P₂ P₃ : Prop} (hII : IsBinomialTypeII j k)
    (h1 : ¬ P₁) (h2 : P₂) (h3 : ¬ P₃) :
    (IsBinomialTypeI j k ↔ P₁) ∧ (IsBinomialTypeII j k ↔ P₂) ∧ (IsBinomialTypeIII j k ↔ P₃) :=
  ⟨iff_of_false (fun hI ↦ hI.not_typeII hII) h1, iff_of_true hII h2,
    iff_of_false hII.not_typeIII h3⟩

private lemma typeIII_triple {j k : ℕ} {a b : ℝ} {P₁ P₂ P₃ : Prop}
    (h : ∃ p_crit ∈ Set.Ioo a b, binomialStationaryMap j k p_crit = p_crit ∧
      (∀ p ∈ Set.Ioo 0 p_crit, Tendsto (fun n ↦ (binomialStationaryMap j k)^[n] p) atTop (𝓝 0)) ∧
      (∀ p ∈ Set.Ioo p_crit (1 / 2),
        Tendsto (fun n ↦ (binomialStationaryMap j k)^[n] p) atTop (𝓝 (1 / 2))))
    (ha : 0 ≤ a) (hb : b ≤ 1 / 2) (h1 : ¬ P₁) (h2 : ¬ P₂) (h3 : P₃) :
    (IsBinomialTypeI j k ↔ P₁) ∧ (IsBinomialTypeII j k ↔ P₂) ∧ (IsBinomialTypeIII j k ↔ P₃) := by
  obtain ⟨pc, hpc, hfix, hlo, hhi⟩ := h
  have hIII : IsBinomialTypeIII j k := ⟨pc, ⟨ha.trans_lt hpc.1, hpc.2.trans_le hb⟩, hfix, hlo, hhi⟩
  exact ⟨iff_of_false (fun hI ↦ hI.not_typeIII hIII) h1,
    iff_of_false (fun hII ↦ hII.not_typeIII hIII) h2, iff_of_true hIII h3⟩

/-- Complete classification of qualitative behaviors `(i)`, `(ii)`, and `(iii)` for all pairs
`(j, k)` with `2 ≤ k ≤ 9` and `1 ≤ j ≤ k` (with `(7, 8)` placed in its true Type III class),
together with 5-decimal critical brackets for all seven Type III pairs. -/
theorem binomial_table_one_classification {j k : ℕ} (hk2 : 2 ≤ k) (hk9 : k ≤ 9)
    (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    (IsBinomialTypeI j k ↔
      (k = 2 ∧ j = 1) ∨ (k = 3 ∧ j ≤ 2) ∨ (k = 4 ∧ j ≤ 3) ∨ (k = 5 ∧ j ≤ 3) ∨
        (k = 6 ∧ j ≤ 4) ∨ (k = 7 ∧ j ≤ 5) ∨ (k = 8 ∧ j ≤ 5) ∨ (k = 9 ∧ j ≤ 6)) ∧
    (IsBinomialTypeII j k ↔ j = k) ∧
    (IsBinomialTypeIII j k ↔
      (j = 4 ∧ k = 5) ∨ (j = 5 ∧ k = 6) ∨ (j = 6 ∧ k = 7) ∨ (j = 6 ∧ k = 8) ∨
        (j = 7 ∧ k = 8) ∨ (j = 7 ∧ k = 9) ∨ (j = 8 ∧ k = 9)) := by
  rcases eq_or_lt_of_le hjk with rfl | hjlt
  · exact typeII_triple (isBinomialTypeII_self hk2) (by omega) rfl (by omega)
  · by_cases h2j : 2 * j ≤ k + 1
    · exact typeI_triple (isBinomialTypeI_of_two_mul_le_succ hk2 hj1 h2j) (by omega) (by omega)
        (by omega)
    · interval_cases k <;> interval_cases j <;> try omega
      · exact typeI_triple (isBinomialTypeI_of_neg_coeffs (by decide) (by decide) [-1, -1, -1]
          (by simp) (by simp) fun s ↦ by simp only [Finset.sum_range_succ, Finset.range_zero,
            Finset.sum_empty, evalPoly]; norm_num [Nat.choose]; ring)
          (by decide) (by decide) (by decide)
      · exact typeIII_triple exists_critical_four_five (by norm_num) (by norm_num)
          (by decide) (by decide) (by decide)
      · exact typeI_triple (isBinomialTypeI_of_neg_coeffs (by decide) (by decide)
          [-1, -11, -29, -36, -18] (by simp) (by simp) fun s ↦ by
            simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, evalPoly]
            norm_num [Nat.choose]; ring) (by decide) (by decide) (by decide)
      · exact typeIII_triple (exists_critical_of_sign_change (by decide) (by decide)
          (9558 / 100000) (9559 / 100000) (by norm_num) (by norm_num) (by norm_num) [-1]
          [4, 31, 54, 27] (by simp) (by simp) (by simp) (by simp)
          (fun s ↦ by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
            List.cons_append, List.nil_append, evalPoly]; norm_num [Nat.choose]; ring)
          (by norm_num [evalPoly]) (by norm_num [evalPoly]))
          (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      · exact typeI_triple (isBinomialTypeI_of_neg_coeffs (by decide) (by decide)
          [-1, -13, -36, -34, -15, -6] (by simp) (by simp) fun s ↦ by
            simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, evalPoly]
            norm_num [Nat.choose]; ring) (by decide) (by decide) (by decide)
      · exact typeIII_triple (exists_critical_of_sign_change (by decide) (by decide)
          (6276 / 100000) (6277 / 100000) (by norm_num) (by norm_num) (by norm_num) [-1]
          [8, 69, 176, 195, 78] (by simp) (by simp) (by simp) (by simp)
          (fun s ↦ by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
            List.cons_append, List.nil_append, evalPoly]; norm_num [Nat.choose]; ring)
          (by norm_num [evalPoly]) (by norm_num [evalPoly]))
          (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      · exact typeI_triple (isBinomialTypeI_of_neg_coeffs (by decide) (by decide)
          [-1, -15, -97, -281, -433, -351, -117] (by simp) (by simp) fun s ↦ by
            simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, evalPoly]
            norm_num [Nat.choose]; ring) (by decide) (by decide) (by decide)
      · exact typeIII_triple (exists_critical_of_sign_change (by decide) (by decide)
          (26404 / 100000) (26405 / 100000) (by norm_num) (by norm_num) (by norm_num)
          [-1, -15, -41, -1] [127, 153, 51] (by simp) (by simp) (by simp) (by simp)
          (fun s ↦ by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
            List.cons_append, List.nil_append, evalPoly]; norm_num [Nat.choose]; ring)
          (by norm_num [evalPoly]) (by norm_num [evalPoly]))
          (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      · exact typeIII_triple exists_critical_seven_eight (by norm_num) (by norm_num)
          (by decide) (by decide) (by decide)
      · exact typeI_triple (isBinomialTypeI_of_neg_coeffs (by decide) (by decide)
          [-1, -17, -127, -419, -715, -713, -427, -122] (by simp) (by simp) fun s ↦ by
            simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, evalPoly]
            norm_num [Nat.choose]; ring) (by decide) (by decide) (by decide)
      · exact typeIII_triple (exists_critical_of_sign_change (by decide) (by decide)
          (18883 / 100000) (18884 / 100000) (by norm_num) (by norm_num) (by norm_num)
          [-1, -17, -43] [85, 545, 967, 749, 214] (by simp) (by simp) (by simp) (by simp)
          (fun s ↦ by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
            List.cons_append, List.nil_append, evalPoly]; norm_num [Nat.choose]; ring)
          (by norm_num [evalPoly]) (by norm_num [evalPoly]))
          (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      · exact typeIII_triple (exists_critical_of_sign_change (by decide) (by decide)
          (3364 / 100000) (3365 / 100000) (by norm_num) (by norm_num) (by norm_num) [-1]
          [19, 209, 841, 1805, 2227, 1505, 430] (by simp) (by simp) (by simp) (by simp)
          (fun s ↦ by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
            List.cons_append, List.nil_append, evalPoly]; norm_num [Nat.choose]; ring)
          (by norm_num [evalPoly]) (by norm_num [evalPoly]))
          (by norm_num) (by norm_num) (by decide) (by decide) (by decide)

end QualitativeClassification

end Papers.arxiv_2403_18153
