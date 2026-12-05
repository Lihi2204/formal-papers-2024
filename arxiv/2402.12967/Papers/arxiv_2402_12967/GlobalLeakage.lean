module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonhard Grosse, Sara Saeidian, Parastoo
   Sadeghi, Tobias J. Oechtering, Mikael Skoglund, "Quantifying Privacy via Information
   Density", arXiv:2402.12967 (v1), https://arxiv.org/abs/2402.12967v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_12967.CostOperationalization

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Maximal Cost Leakage, Maximal Realizable Cost, and QIF Counterexample

This module formalizes the relationships between pointwise maximal guessing leakage
$\Lambda_{P_{XY}}(X \to y)$, maximal cost leakage $\mathcal{L}^{\mathsf{c}}(X \to Y)$, maximal
realizable cost $\mathcal{L}^{\mathsf{rc}}(X \to Y)$, and quantitative information flow (QIF)
initial uncertainty from Grosse, Saeidian, Sadeghi, Oechtering, and Skoglund, *"Quantifying
Privacy via Information Density"* (`arXiv:2402.12967v1`):

1. **Global cost-based leakage measures**: `maximalCostLeakage` and `maximalRealizableCost`.
2. **Log-expectation and Jensen underestimation bound**:
   `maximalCostLeakage_eq_neg_log_expectation` expresses maximal cost leakage via
   $-\log \mathbb{E}_{Y \sim P_Y}[\exp(-\Lambda_{P_{UY}}(U \to Y))]$, and
   `maximalCostLeakage_le_expectation_maxGuessingLeakage` establishes via concavity of $\log$ that
   $\mathcal{L}^{\mathsf{c}}(X \to Y) \le \mathbb{E}_{Y \sim P_Y}[\Lambda_{P_{XY}}(X \to Y)]$.
3. **Worst-case outcome characterization**: `maximalRealizableCost_eq_sup_maxGuessingLeakage`
   proves $\mathcal{L}^{\mathsf{rc}}(X \to Y) = \max_{y : P_Y(y) > 0} \Lambda_{P_{XY}}(X \to y)$.
4. **QIF non-additivity example**: `binarySkewedPrior` ($P_X(0) = 99/100$, $P_X(1) = 1/100$) under
   the identity channel at $y = 0$ exhibits `maxGuessingLeakage = ⊤` despite finite positive
   initial Shannon entropy (`pmfShannonEntropyReal_binarySkewedPrior_pos`,
   `pmfShannonEntropy_binarySkewedPrior_ne_top`).

## Main declarations

- `Papers.arxiv_2402_12967.maximalCostLeakage`,
  `Papers.arxiv_2402_12967.maximalRealizableCost`: maximal cost leakage and maximal realizable
  cost.
- `Papers.arxiv_2402_12967.maximalCostLeakage_eq_neg_log_expectation`,
  `Papers.arxiv_2402_12967.maximalCostLeakage_le_neg_log_expectation_maxGuessingLeakage`,
  `Papers.arxiv_2402_12967.maximalCostLeakage_le_expectation_maxGuessingLeakage`,
  `Papers.arxiv_2402_12967.maximalCostLeakage_lt_expectation_maxGuessingLeakage_asymmetricBinary`:
  log-expectation representation, Jensen underestimation inequality, and finite strict-inequality
  witness for maximal cost leakage.
- `Papers.arxiv_2402_12967.maximalRealizableCost_eq_sup_maxGuessingLeakage`: worst-case outcome
  characterization of maximal realizable cost.
- `Papers.arxiv_2402_12967.binarySkewedPrior`,
  `Papers.arxiv_2402_12967.maxGuessingLeakage_binarySkewedPrior_eq_top`: binary example showing
  infinite guessing leakage alongside finite initial uncertainty.

## Source correspondence

From `sections/operationalization.tex` (`arXiv:2402.12967v1`):

- `\label{ssec:lower_bound_discuss}`, `\label{eq:mrc}`: `maximalCostLeakage`,
  `maximalRealizableCost`, `maximalCostLeakage_eq_neg_log_expectation`,
  `maximalCostLeakage_le_neg_log_expectation_maxGuessingLeakage`,
  `maximalCostLeakage_le_expectation_maxGuessingLeakage`,
  `asymmetricBinaryChannel`,
  `maximalCostLeakage_lt_expectation_maxGuessingLeakage_asymmetricBinary`,
  `maximalRealizableCost_eq_sup_maxGuessingLeakage`.
- Subsection Discussion, `\label{eq:info_leakage}`:
  `binarySkewedPrior`, `maxGuessingLeakage_binarySkewedPrior_eq_top`,
  `pmfShannonEntropyReal_binarySkewedPrior_pos`, `pmfShannonEntropy_binarySkewedPrior_ne_top`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open ProbabilityTheory InformationTheory

namespace Papers.arxiv_2402_12967

section GlobalLeakageAndBinaryExample

variable {X Y : Type*}

/-- Maximal cost leakage $\mathcal{L}^{\mathsf{c}}(X \to Y)$ defined as the supremum over
Markov chains $U - X - Y$ and nonnegative cost functions $c : U \times \hat{U} \to \mathbb{R}_+$
of the logarithmic ratio of minimum prior cost to minimum expected posterior cost. -/
def maximalCostLeakage [Fintype X] [Fintype Y]
    (P_X : X → ℝ) (P_YgX : X → Y → ℝ) : EReal :=
  ⨆ (n : ℕ) (_ : NeZero n)
    (P_UgX : {K : X → Fin n → ℝ // IsDiscreteMarkovKernel K})
    (m : ℕ) (hm : NeZero m)
    (c : {c : Fin n → Fin m → ℝ // ∀ u w, 0 ≤ c u w}),
    ENNReal.log
      (ENNReal.ofReal
          (Finset.univ.inf' ⟨⟨0, hm.pos⟩, Finset.mem_univ _⟩ fun w : Fin m ↦
            ∑ u : Fin n, c.1 u w * marginalU P_X P_UgX.1 u) /
        ENNReal.ofReal
          (sInf {e : ℝ | ∃ uhat : Y → Fin m,
            e = ∑ y : Y, ∑ u : Fin n, ∑ x : X,
              P_X x * P_UgX.1 x u * P_YgX x y * c.1 u (uhat y)}))

/-- Definitional unfolding of `maximalCostLeakage`. -/
lemma maximalCostLeakage_def [Fintype X] [Fintype Y]
    (P_X : X → ℝ) (P_YgX : X → Y → ℝ) :
    maximalCostLeakage P_X P_YgX =
      ⨆ (n : ℕ) (_ : NeZero n)
        (P_UgX : {K : X → Fin n → ℝ // IsDiscreteMarkovKernel K})
        (m : ℕ) (hm : NeZero m)
        (c : {c : Fin n → Fin m → ℝ // ∀ u w, 0 ≤ c u w}),
        ENNReal.log
          (ENNReal.ofReal
              (Finset.univ.inf' ⟨⟨0, hm.pos⟩, Finset.mem_univ _⟩ fun w : Fin m ↦
                ∑ u : Fin n, c.1 u w * marginalU P_X P_UgX.1 u) /
            ENNReal.ofReal
              (sInf {e : ℝ | ∃ uhat : Y → Fin m,
                e = ∑ y : Y, ∑ u : Fin n, ∑ x : X,
                  P_X x * P_UgX.1 x u * P_YgX x y * c.1 u (uhat y)})) := rfl

/-- Maximal realizable cost $\mathcal{L}^{\mathsf{rc}}(X \to Y)$ defined as the supremum over
Markov chains $U - X - Y$ and nonnegative cost functions $c : U \times \hat{U} \to \mathbb{R}_+$
of the logarithmic ratio of minimum prior cost to the worst-case conditional minimum cost across
positive-probability outcomes $y \in Y$. -/
def maximalRealizableCost [Fintype X]
    (P_X : X → ℝ) (P_YgX : X → Y → ℝ) : EReal :=
  ⨆ (n : ℕ) (_ : NeZero n)
    (P_UgX : {K : X → Fin n → ℝ // IsDiscreteMarkovKernel K})
    (m : ℕ) (hm : NeZero m)
    (c : {c : Fin n → Fin m → ℝ // ∀ u w, 0 ≤ c u w}),
    ENNReal.log
      (ENNReal.ofReal
          (Finset.univ.inf' ⟨⟨0, hm.pos⟩, Finset.mem_univ _⟩ fun w : Fin m ↦
            ∑ u : Fin n, c.1 u w * marginalU P_X P_UgX.1 u) /
        ENNReal.ofReal
          (sInf {e : ℝ | ∃ y : Y, 0 < marginalY P_X P_YgX y ∧
            e = Finset.univ.inf' ⟨⟨0, hm.pos⟩, Finset.mem_univ _⟩ fun w : Fin m ↦
              ∑ u : Fin n, c.1 u w * posteriorU P_X P_UgX.1 P_YgX y u}))

/-- Definitional unfolding of `maximalRealizableCost`. -/
lemma maximalRealizableCost_def [Fintype X]
    (P_X : X → ℝ) (P_YgX : X → Y → ℝ) :
    maximalRealizableCost P_X P_YgX =
      ⨆ (n : ℕ) (_ : NeZero n)
        (P_UgX : {K : X → Fin n → ℝ // IsDiscreteMarkovKernel K})
        (m : ℕ) (hm : NeZero m)
        (c : {c : Fin n → Fin m → ℝ // ∀ u w, 0 ≤ c u w}),
        ENNReal.log
          (ENNReal.ofReal
              (Finset.univ.inf' ⟨⟨0, hm.pos⟩, Finset.mem_univ _⟩ fun w : Fin m ↦
                ∑ u : Fin n, c.1 u w * marginalU P_X P_UgX.1 u) /
            ENNReal.ofReal
              (sInf {e : ℝ | ∃ y : Y, 0 < marginalY P_X P_YgX y ∧
                e = Finset.univ.inf' ⟨⟨0, hm.pos⟩, Finset.mem_univ _⟩
                  fun w : Fin m ↦
                    ∑ u : Fin n, c.1 u w * posteriorU P_X P_UgX.1 P_YgX y u})) := rfl

private lemma exp_inf'_ereal {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → EReal) :
    EReal.exp (s.inf' hs f) = s.inf' hs fun i ↦ EReal.exp (f i) := by
  apply le_antisymm
  · exact Finset.le_inf' hs _ fun i hi ↦ EReal.expOrderIso.monotone (Finset.inf'_le f hi)
  · obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_inf' hs f
    exact heq ▸ Finset.inf'_le (fun i ↦ EReal.exp (f i)) hi₀

private lemma ofReal_inf' {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) :
    ENNReal.ofReal (s.inf' hs f) = s.inf' hs fun i ↦ ENNReal.ofReal (f i) := by
  apply le_antisymm
  · exact Finset.le_inf' hs _ fun i hi ↦ ENNReal.ofReal_le_ofReal (Finset.inf'_le f hi)
  · obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_inf' hs f
    exact heq ▸ Finset.inf'_le (fun i ↦ ENNReal.ofReal (f i)) hi₀

private lemma coe_finset_sum_ereal {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma sInf_postCost_eq_sum_inf [Fintype X] [Nonempty X] [Fintype Y]
    {P_X : X → ℝ} {P_YgX : X → Y → ℝ}
    (hPX : IsProbDist P_X) (hPY : ∀ x y, 0 ≤ P_YgX x y)
    {n : ℕ} (P_UgX : X → Fin n → ℝ) (hPU : IsDiscreteMarkovKernel P_UgX)
    {m : ℕ} [NeZero m] (c : Fin n → Fin m → ℝ) :
    sInf {e : ℝ | ∃ uhat : Y → Fin m,
        e = ∑ y : Y, ∑ u : Fin n, ∑ x : X,
          P_X x * P_UgX x u * P_YgX x y * c u (uhat y)} =
      ∑ y ∈ Finset.univ.filter (fun y : Y ↦ 0 < marginalY P_X P_YgX y),
        marginalY P_X P_YgX y *
          (Finset.univ.inf' Finset.univ_nonempty fun w : Fin m ↦
            ∑ u : Fin n, c u w *
              posterior (marginalU P_X P_UgX) (inducedChannel P_X P_UgX P_YgX) y u) := by
  classical
  let P_U := marginalU P_X P_UgX
  let P_YgU := inducedChannel P_X P_UgX P_YgX
  let suppY : Finset Y := Finset.univ.filter (fun y : Y ↦ 0 < marginalY P_X P_YgX y)
  have hy_term : ∀ (y : Y) (w : Fin m),
      (∑ u : Fin n, ∑ x : X, P_X x * P_UgX x u * P_YgX x y * c u w) =
        marginalY P_X P_YgX y * ∑ u : Fin n, c u w * posterior P_U P_YgU y u := by
    intro y w
    have hsum_u :
        (∑ u : Fin n, ∑ x : X, P_X x * P_UgX x u * P_YgX x y * c u w) =
          ∑ u : Fin n, c u w * (P_U u * P_YgU u y) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [marginalU_mul_inducedChannel P_YgX hPX.nonneg hPU.nonneg u y, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hsum_u, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [posterior_apply, marginalY_inducedChannel P_YgX hPX.nonneg hPU y]
    rcases eq_or_lt_of_le (marginalY_nonneg hPX.nonneg hPY y) with hy0 | hy_pos
    · have hy0' : marginalY P_X P_YgX y = 0 := hy0.symm
      have hzero : P_U u * P_YgU u y = 0 := by
        rw [marginalU_mul_inducedChannel P_YgX hPX.nonneg hPU.nonneg u y]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        have hpxy0 : P_X x * P_YgX x y = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦
            mul_nonneg (hPX.nonneg z) (hPY z y)).mp
            ((marginalY_apply P_X P_YgX y).symm.trans hy0') x (Finset.mem_univ x)
        rw [mul_right_comm, hpxy0, zero_mul]
      simp [hy0', hzero]
    · have hy_ne : marginalY P_X P_YgX y ≠ 0 := hy_pos.ne'
      field_simp
  let B : Y → ℝ := fun y ↦
    Finset.univ.inf' Finset.univ_nonempty fun w : Fin m ↦
      ∑ u : Fin n, c u w * posterior P_U P_YgU y u
  have hsum_supp : ∀ uhat : Y → Fin m,
      (∑ y : Y, marginalY P_X P_YgX y * ∑ u : Fin n, c u (uhat y) * posterior P_U P_YgU y u) =
        ∑ y ∈ suppY,
          marginalY P_X P_YgX y * ∑ u : Fin n, c u (uhat y) * posterior P_U P_YgU y u := by
    intro uhat
    refine (Finset.sum_subset (Finset.subset_univ suppY) fun y _ hy_not ↦ ?_).symm
    simp only [suppY, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hy_not
    rw [le_antisymm hy_not (marginalY_nonneg hPX.nonneg hPY y), zero_mul]
  let S : Set ℝ := {e : ℝ | ∃ uhat : Y → Fin m,
    e = ∑ y : Y, ∑ u : Fin n, ∑ x : X, P_X x * P_UgX x u * P_YgX x y * c u (uhat y)}
  have hex : ∀ y : Y, ∃ w : Fin m,
      (∑ u : Fin n, c u w * posterior P_U P_YgU y u) = B y := fun y ↦ by
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun w : Fin m ↦ ∑ u : Fin n, c u w * posterior P_U P_YgU y u)
    exact ⟨w, hw.symm⟩
  choose uhat huhat using hex
  have hmem : (∑ y ∈ suppY, marginalY P_X P_YgX y * B y) ∈ S := by
    refine ⟨uhat, ?_⟩
    simp_rw [hy_term, hsum_supp]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [huhat y]
  have hle : ∀ e ∈ S, (∑ y ∈ suppY, marginalY P_X P_YgX y * B y) ≤ e := by
    rintro e ⟨uhat', rfl⟩
    simp_rw [hy_term, hsum_supp]
    exact Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
      (Finset.inf'_le (fun w : Fin m ↦ ∑ u : Fin n, c u w * posterior P_U P_YgU y u)
        (Finset.mem_univ (uhat' y)))
      (marginalY_nonneg hPX.nonneg hPY y)
  exact le_antisymm (csInf_le ⟨_, hle⟩ hmem) (le_csInf ⟨_, hmem⟩ hle)

private lemma cost_achiever_for_marginal [Fintype X] [Nonempty X] [Fintype Y]
    {P_X : X → ℝ} {P_YgX : X → Y → ℝ}
    (hPX : IsProbDist P_X) (hPY : IsDiscreteMarkovKernel P_YgX)
    {n : ℕ} (P_UgX : X → Fin n → ℝ) (hPU : IsDiscreteMarkovKernel P_UgX) :
    -ENNReal.log
        (∑ y ∈ Finset.univ.filter (fun y : Y ↦ 0 < marginalY P_X P_YgX y),
          ENNReal.ofReal (marginalY P_X P_YgX y) *
            EReal.exp (-maxGuessingLeakage (marginalU P_X P_UgX)
              (inducedChannel P_X P_UgX P_YgX) y)) ≤
      ⨆ (m : ℕ) (hm : NeZero m) (c : {c : Fin n → Fin m → ℝ // ∀ u w, 0 ≤ c u w}),
        ENNReal.log
          (ENNReal.ofReal
              (Finset.univ.inf' ⟨⟨0, hm.pos⟩, Finset.mem_univ _⟩ fun w : Fin m ↦
                ∑ u : Fin n, c.1 u w * marginalU P_X P_UgX u) /
            ENNReal.ofReal
              (sInf {e : ℝ | ∃ uhat : Y → Fin m,
                e = ∑ y : Y, ∑ u : Fin n, ∑ x : X,
                  P_X x * P_UgX x u * P_YgX x y * c.1 u (uhat y)})) := by
  classical
  let P_U := marginalU P_X P_UgX
  let P_YgU := inducedChannel P_X P_UgX P_YgX
  have hPU_dist : IsProbDist P_U := isProbDist_marginalU hPX hPU
  have hPYgU : IsDiscreteMarkovKernel P_YgU :=
    isDiscreteMarkovKernel_inducedChannel hPX.nonneg hPU.nonneg hPY
  let suppY : Finset Y := Finset.univ.filter (fun y : Y ↦ 0 < marginalY P_X P_YgX y)
  have hy_eq : ∀ y : Y, marginalY P_U P_YgU y = marginalY P_X P_YgX y := fun y ↦
    marginalY_inducedChannel P_YgX hPX.nonneg hPU y
  let suppU : Finset (Fin n) := Finset.univ.filter (fun u : Fin n ↦ 0 < P_U u)
  have hsuppU : suppU.Nonempty := by
    obtain ⟨u, hu⟩ := hPU_dist.exists_pos
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
  let m : ℕ := suppU.card
  have hm : NeZero m := ⟨Finset.card_ne_zero.mpr hsuppU⟩
  let e : Fin m ≃ suppU := (Finset.equivFin suppU).symm
  let c : Fin n → Fin m → ℝ := fun u j ↦ if u = (e j).1 then 1 / P_U u else 0
  have hc : ∀ u j, 0 ≤ c u j := fun u j ↦ by
    dsimp [c]
    split_ifs with h
    · subst h
      exact div_nonneg zero_le_one (Finset.mem_filter.mp (e j).2).2.le
    · exact le_rfl
  have hprior_j : ∀ j : Fin m, (∑ u : Fin n, c u j * P_U u) = 1 := fun j ↦ by
    have huj_pos : 0 < P_U (e j).1 := (Finset.mem_filter.mp (e j).2).2
    calc ∑ u : Fin n, c u j * P_U u
        = ∑ u : Fin n, if u = (e j).1 then (1 / P_U u) * P_U u else 0 :=
          Finset.sum_congr rfl fun u _ ↦ by
            by_cases h : u = (e j).1
            · simp [c, h]
            · simp [c, h]
      _ = (1 / P_U (e j).1) * P_U (e j).1 := by simp
      _ = 1 := one_div_mul_cancel huj_pos.ne'
  have hA_eq : (Finset.univ.inf' Finset.univ_nonempty fun w : Fin m ↦
      ∑ u : Fin n, c u w * P_U u) = 1 :=
    le_antisymm
      ((hprior_j (⟨0, hm.pos⟩ : Fin m)) ▸
        Finset.inf'_le _ (Finset.mem_univ (⟨0, hm.pos⟩ : Fin m)))
      (Finset.le_inf' Finset.univ_nonempty _ fun w _ ↦ by rw [hprior_j w])
  have hpost_j : ∀ (y : Y) (j : Fin m),
      (∑ u : Fin n, c u j * posterior P_U P_YgU y u) =
        posterior P_U P_YgU y (e j).1 / P_U (e j).1 := fun y j ↦ by
    calc ∑ u : Fin n, c u j * posterior P_U P_YgU y u
        = ∑ u : Fin n, if u = (e j).1 then (1 / P_U u) * posterior P_U P_YgU y u else 0 :=
          Finset.sum_congr rfl fun u _ ↦ by
            by_cases h : u = (e j).1
            · simp [c, h]
            · simp [c, h]
      _ = (1 / P_U (e j).1) * posterior P_U P_YgU y (e j).1 := by simp
      _ = posterior P_U P_YgU y (e j).1 / P_U (e j).1 := by ring
  have hexp_eq : ∀ y ∈ suppY,
      ENNReal.ofReal (Finset.univ.inf' Finset.univ_nonempty fun w : Fin m ↦
        ∑ u : Fin n, c u w * posterior P_U P_YgU y u) =
        EReal.exp (-maxGuessingLeakage P_U P_YgU y) := fun y hy ↦ by
    have hy_pos : 0 < marginalY P_U P_YgU y := hy_eq y ▸ (Finset.mem_filter.mp hy).2
    rw [maxGuessingLeakage_eq_sup_neg_infoDensity hPU_dist hPYgU.nonneg hy_pos]
    change ENNReal.ofReal (Finset.univ.inf' Finset.univ_nonempty fun w : Fin m ↦
      ∑ u : Fin n, c u w * posterior P_U P_YgU y u) =
      EReal.exp (-(suppU.sup' hsuppU fun u ↦ -infoDensity P_U P_YgU u y))
    have hneg_sup :
        -(suppU.sup' hsuppU fun u ↦ -infoDensity P_U P_YgU u y) =
          suppU.inf' hsuppU fun u ↦ infoDensity P_U P_YgU u y := by
      apply le_antisymm
      · obtain ⟨u₀, hu₀, hmin⟩ :=
          Finset.exists_mem_eq_inf' hsuppU (fun u ↦ infoDensity P_U P_YgU u y)
        rw [hmin, EReal.neg_le]
        exact Finset.le_sup' (fun u ↦ -infoDensity P_U P_YgU u y) hu₀
      · obtain ⟨u₁, hu₁, hmax⟩ :=
          Finset.exists_mem_eq_sup' hsuppU (fun u ↦ -infoDensity P_U P_YgU u y)
        rw [hmax, neg_neg]
        exact Finset.inf'_le (fun u ↦ infoDensity P_U P_YgU u y) hu₁
    rw [hneg_sup, exp_inf'_ereal, ofReal_inf']
    simp_rw [hpost_j]
    have hterm : ∀ u : Fin n,
        EReal.exp (infoDensity P_U P_YgU u y) =
          ENNReal.ofReal (posterior P_U P_YgU y u) / ENNReal.ofReal (P_U u) := fun u ↦ by
      rw [infoDensity_def, ENNReal.exp_log]
    simp_rw [hterm]
    apply le_antisymm
    · refine Finset.le_inf' hsuppU _ fun u hu ↦ ?_
      rw [← ENNReal.ofReal_div_of_pos (Finset.mem_filter.mp hu).2]
      have hle := Finset.inf'_le
        (fun j : Fin m ↦ ENNReal.ofReal (posterior P_U P_YgU y (e j).1 / P_U (e j).1))
        (Finset.mem_univ (e.symm ⟨u, hu⟩))
      rw [Equiv.apply_symm_apply] at hle
      exact hle
    · refine Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ ?_
      rw [ENNReal.ofReal_div_of_pos (Finset.mem_filter.mp (e j).2).2]
      exact Finset.inf'_le
        (fun u : Fin n ↦ ENNReal.ofReal (posterior P_U P_YgU y u) / ENNReal.ofReal (P_U u))
        (e j).2
  refine le_trans ?_ (le_iSup_of_le m (le_iSup_of_le hm
    (le_iSup_of_le (⟨c, hc⟩ : {c : Fin n → Fin m → ℝ // ∀ u w, 0 ≤ c u w}) le_rfl)))
  rw [sInf_postCost_eq_sum_inf hPX hPY.nonneg P_UgX hPU c, hA_eq, ENNReal.ofReal_one,
    one_div, ENNReal.log_inv, EReal.neg_le_neg_iff]
  refine ENNReal.log_le_log ?_
  have hB_nn : ∀ y ∈ suppY, 0 ≤ Finset.univ.inf' Finset.univ_nonempty fun w : Fin m ↦
      ∑ u : Fin n, c u w * posterior P_U P_YgU y u := fun y _ ↦
    Finset.le_inf' Finset.univ_nonempty _ fun w _ ↦ Finset.sum_nonneg fun u _ ↦
      mul_nonneg (hc u w) (posterior_nonneg hPU_dist.nonneg hPYgU.nonneg y u)
  rw [ENNReal.ofReal_sum_of_nonneg fun y hy ↦
    mul_nonneg (marginalY_nonneg hPX.nonneg hPY.nonneg y) (hB_nn y hy)]
  exact Finset.sum_le_sum fun y hy ↦ by
    rw [ENNReal.ofReal_mul (marginalY_nonneg hPX.nonneg hPY.nonneg y), hexp_eq y hy]

private lemma inner_maxCostLeakage_eq_neg_log_expectation
    [Fintype X] [Nonempty X] [Fintype Y]
    {P_X : X → ℝ} {P_YgX : X → Y → ℝ}
    (hPX : IsProbDist P_X) (hPY : IsDiscreteMarkovKernel P_YgX)
    {n : ℕ} (P_UgX : X → Fin n → ℝ) (hPU : IsDiscreteMarkovKernel P_UgX) :
    (⨆ (m : ℕ) (hm : NeZero m) (c : {c : Fin n → Fin m → ℝ // ∀ u w, 0 ≤ c u w}),
        ENNReal.log
          (ENNReal.ofReal
              (Finset.univ.inf' ⟨⟨0, hm.pos⟩, Finset.mem_univ _⟩ fun w : Fin m ↦
                ∑ u : Fin n, c.1 u w * marginalU P_X P_UgX u) /
            ENNReal.ofReal
              (sInf {e : ℝ | ∃ uhat : Y → Fin m,
                e = ∑ y : Y, ∑ u : Fin n, ∑ x : X,
                  P_X x * P_UgX x u * P_YgX x y * c.1 u (uhat y)}))) =
      -ENNReal.log
        (∑ y ∈ Finset.univ.filter (fun y : Y ↦ 0 < marginalY P_X P_YgX y),
          ENNReal.ofReal (marginalY P_X P_YgX y) *
            EReal.exp (-maxGuessingLeakage (marginalU P_X P_UgX)
              (inducedChannel P_X P_UgX P_YgX) y)) := by
  classical
  let P_U := marginalU P_X P_UgX
  let P_YgU := inducedChannel P_X P_UgX P_YgX
  have hPU_dist : IsProbDist P_U := isProbDist_marginalU hPX hPU
  have hPYgU : IsDiscreteMarkovKernel P_YgU :=
    isDiscreteMarkovKernel_inducedChannel hPX.nonneg hPU.nonneg hPY
  let suppY : Finset Y := Finset.univ.filter (fun y : Y ↦ 0 < marginalY P_X P_YgX y)
  have hy_eq : ∀ y : Y, marginalY P_U P_YgU y = marginalY P_X P_YgX y := fun y ↦
    marginalY_inducedChannel P_YgX hPX.nonneg hPU y
  refine le_antisymm ?_ (cost_achiever_for_marginal hPX hPY P_UgX hPU)
  refine iSup_le fun m ↦ iSup_le fun hm ↦ iSup_le fun c ↦ ?_
  have _ : Nonempty (Fin m) := ⟨⟨0, hm.pos⟩⟩
  rw [sInf_postCost_eq_sum_inf hPX hPY.nonneg P_UgX hPU c.1]
  have hlog_inv :
      -ENNReal.log
          (∑ y ∈ Finset.univ.filter (fun y : Y ↦ 0 < marginalY P_X P_YgX y),
            ENNReal.ofReal (marginalY P_X P_YgX y) *
              EReal.exp (-maxGuessingLeakage (marginalU P_X P_UgX)
                (inducedChannel P_X P_UgX P_YgX) y)) =
        ENNReal.log
          (∑ y ∈ Finset.univ.filter (fun y : Y ↦ 0 < marginalY P_X P_YgX y),
            ENNReal.ofReal (marginalY P_X P_YgX y) *
              EReal.exp (-maxGuessingLeakage (marginalU P_X P_UgX)
                (inducedChannel P_X P_UgX P_YgX) y))⁻¹ :=
    ENNReal.log_inv.symm
  rw [hlog_inv]
  let A : ℝ := Finset.univ.inf' Finset.univ_nonempty fun w : Fin m ↦ ∑ u : Fin n, c.1 u w * P_U u
  let B : Y → ℝ := fun y ↦ Finset.univ.inf' Finset.univ_nonempty fun w : Fin m ↦
    ∑ u : Fin n, c.1 u w * posterior P_U P_YgU y u
  have hA_nn : 0 ≤ A := Finset.le_inf' Finset.univ_nonempty _ fun w _ ↦
    Finset.sum_nonneg fun u _ ↦ mul_nonneg (c.2 u w) (hPU_dist.nonneg u)
  have hB_nn : ∀ y : Y, 0 ≤ B y := fun y ↦ Finset.le_inf' Finset.univ_nonempty _ fun w _ ↦
    Finset.sum_nonneg fun u _ ↦
      mul_nonneg (c.2 u w) (posterior_nonneg hPU_dist.nonneg hPYgU.nonneg y u)
  have hA_def : (Finset.univ.inf' ⟨⟨0, hm.pos⟩, Finset.mem_univ _⟩ fun w : Fin m ↦
      ∑ u : Fin n, c.1 u w * marginalU P_X P_UgX u) = A := rfl
  have hB_def : (∑ y ∈ Finset.univ.filter (fun y : Y ↦ 0 < marginalY P_X P_YgX y),
      marginalY P_X P_YgX y *
        Finset.univ.inf' Finset.univ_nonempty fun w : Fin m ↦
          ∑ u : Fin n, c.1 u w * posterior (marginalU P_X P_UgX)
            (inducedChannel P_X P_UgX P_YgX) y u) =
      ∑ y ∈ suppY, marginalY P_X P_YgX y * B y := rfl
  rw [hA_def, hB_def]
  refine ENNReal.log_le_log ?_
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · obtain ⟨w₀, _, hw₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun w : Fin m ↦ ∑ u : Fin n, c.1 u w * P_U u)
    have hB0 : ∀ y ∈ suppY, B y = 0 := fun y hy ↦ by
      have hyU : 0 < marginalY P_U P_YgU y := hy_eq y ▸ (Finset.mem_filter.mp hy).2
      have hsum0 : ∑ u : Fin n, c.1 u w₀ * posterior P_U P_YgU y u = 0 := by
        refine Finset.sum_eq_zero fun u _ ↦ ?_
        rcases eq_or_lt_of_le (hPU_dist.nonneg u) with hu0 | hu_pos
        · rw [posterior_eq_zero_of_prior_zero P_U P_YgU y hu0.symm, mul_zero]
        · have hcu0 : c.1 u w₀ * P_U u = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦
              mul_nonneg (c.2 z w₀) (hPU_dist.nonneg z)).mp (hw₀.symm.trans hA0.symm)
              u (Finset.mem_univ u)
          rw [(mul_eq_zero.mp hcu0).resolve_right hu_pos.ne', zero_mul]
      exact le_antisymm (hsum0 ▸ Finset.inf'_le _ (Finset.mem_univ w₀)) (hB_nn y)
    have hsumB0 : (∑ y ∈ suppY, marginalY P_X P_YgX y * B y) = 0 :=
      Finset.sum_eq_zero fun y hy ↦ by rw [hB0 y hy, mul_zero]
    rw [← hA0, hsumB0, ENNReal.ofReal_zero, ENNReal.zero_div]
    exact zero_le
  · have hterm_le : ∀ y ∈ suppY,
        ENNReal.ofReal (marginalY P_X P_YgX y) *
            EReal.exp (-maxGuessingLeakage P_U P_YgU y) ≤
          ENNReal.ofReal (marginalY P_X P_YgX y * B y) / ENNReal.ofReal A := fun y hy ↦ by
      have hy_pos : 0 < marginalY P_X P_YgX y := (Finset.mem_filter.mp hy).2
      have hexp_le : EReal.exp (-maxGuessingLeakage P_U P_YgU y) ≤
          EReal.exp (-costLeakage P_U P_YgU c.1 y) :=
        EReal.expOrderIso.monotone (EReal.neg_le_neg_iff.mpr
          (costLeakage_le_maxGuessingLeakage hPU_dist hPYgU.nonneg (hy_eq y ▸ hy_pos) c.1 c.2))
      have hexp_cost : EReal.exp (-costLeakage P_U P_YgU c.1 y) =
          ENNReal.ofReal (B y) / ENNReal.ofReal A := by
        rw [costLeakage_def, ← ENNReal.log_inv,
          ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top)
            (Or.inr (ENNReal.ofReal_pos.mpr hA_pos).ne'),
          ENNReal.exp_log]
      rw [ENNReal.ofReal_mul hy_pos.le, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hexp_cost ▸ hexp_le) zero_le
    have hsum_le :
        (∑ y ∈ suppY,
            ENNReal.ofReal (marginalY P_X P_YgX y) *
              EReal.exp (-maxGuessingLeakage P_U P_YgU y)) ≤
          ENNReal.ofReal (∑ y ∈ suppY, marginalY P_X P_YgX y * B y) / ENNReal.ofReal A := by
      calc (∑ y ∈ suppY,
              ENNReal.ofReal (marginalY P_X P_YgX y) *
                EReal.exp (-maxGuessingLeakage P_U P_YgU y))
          ≤ ∑ y ∈ suppY, ENNReal.ofReal (marginalY P_X P_YgX y * B y) / ENNReal.ofReal A :=
            Finset.sum_le_sum hterm_le
        _ = (∑ y ∈ suppY, ENNReal.ofReal (marginalY P_X P_YgX y * B y)) / ENNReal.ofReal A := by
            simp only [div_eq_mul_inv, Finset.sum_mul]
        _ = ENNReal.ofReal (∑ y ∈ suppY, marginalY P_X P_YgX y * B y) / ENNReal.ofReal A := by
            rw [ENNReal.ofReal_sum_of_nonneg fun y _ ↦
              mul_nonneg (marginalY_nonneg hPX.nonneg hPY.nonneg y) (hB_nn y)]
    calc ENNReal.ofReal A / ENNReal.ofReal (∑ y ∈ suppY, marginalY P_X P_YgX y * B y)
        = (ENNReal.ofReal (∑ y ∈ suppY, marginalY P_X P_YgX y * B y) / ENNReal.ofReal A)⁻¹ :=
          (@ENNReal.inv_div (ENNReal.ofReal (∑ y ∈ suppY, marginalY P_X P_YgX y * B y))
            (ENNReal.ofReal A) (Or.inr ENNReal.ofReal_ne_top)
            (Or.inl (ENNReal.ofReal_pos.mpr hA_pos).ne')).symm
      _ ≤ (∑ y ∈ suppY,
            ENNReal.ofReal (marginalY P_X P_YgX y) *
              EReal.exp (-maxGuessingLeakage P_U P_YgU y))⁻¹ :=
          ENNReal.inv_le_inv.mpr hsum_le

/-- Exact log-expectation representation of maximal cost leakage:
$\mathcal{L}^{\mathsf{c}}(X \to Y) = \sup_{U : U - X - Y}
-\log \mathbb{E}_{Y \sim P_Y}[\exp(-\Lambda_{P_{UY}}(U \to Y))]$. -/
theorem maximalCostLeakage_eq_neg_log_expectation [Fintype X] [Nonempty X] [Fintype Y]
    {P_X : X → ℝ} {P_YgX : X → Y → ℝ}
    (hPX : IsProbDist P_X) (hPY : IsDiscreteMarkovKernel P_YgX) :
    maximalCostLeakage P_X P_YgX =
      ⨆ (n : ℕ) (_ : NeZero n)
        (P_UgX : {K : X → Fin n → ℝ // IsDiscreteMarkovKernel K}),
        -ENNReal.log
          (∑ y ∈ Finset.univ.filter (fun y : Y ↦ 0 < marginalY P_X P_YgX y),
            ENNReal.ofReal (marginalY P_X P_YgX y) *
              EReal.exp (-maxGuessingLeakage (marginalU P_X P_UgX.1)
                (inducedChannel P_X P_UgX.1 P_YgX) y)) := by
  rw [maximalCostLeakage_def]
  exact iSup_congr fun n ↦ iSup_congr fun _ ↦ iSup_congr fun P_UgX ↦
    inner_maxCostLeakage_eq_neg_log_expectation hPX hPY P_UgX.1 P_UgX.2

/-- Maximal cost leakage is bounded above by the expected maximal guessing leakage
$\mathbb{E}_{Y \sim P_Y}[\Lambda_{P_{XY}}(X \to Y)]$. -/
theorem maximalCostLeakage_le_expectation_maxGuessingLeakage [Fintype X] [Fintype Y]
    {P_X : X → ℝ} {P_YgX : X → Y → ℝ}
    (hPX : IsProbDist P_X) (hPY : IsDiscreteMarkovKernel P_YgX) :
    maximalCostLeakage P_X P_YgX ≤
      ∑ y ∈ Finset.univ.filter (fun y : Y ↦ 0 < marginalY P_X P_YgX y),
        (marginalY P_X P_YgX y : EReal) * maxGuessingLeakage P_X P_YgX y := by
  classical
  have _ : Nonempty X := hPX.nonempty
  let suppY : Finset Y := Finset.univ.filter (fun y : Y ↦ 0 < marginalY P_X P_YgX y)
  have hsuppY : suppY.Nonempty := by
    obtain ⟨y, hy⟩ := exists_marginalY_pos hPX hPY
    exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩⟩
  have hsum_suppY : ∑ y ∈ suppY, marginalY P_X P_YgX y = 1 :=
    (Finset.sum_subset (Finset.subset_univ suppY) fun y _ hy ↦ by
      simp only [suppY, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hy
      exact le_antisymm hy (marginalY_nonneg hPX.nonneg hPY.nonneg y)).trans
      (isProbDist_marginalY hPX hPY).sum_eq_one
  have hg_nonneg : ∀ y ∈ suppY, 0 ≤ maxGuessingLeakage P_X P_YgX y := fun y hy ↦
    maxGuessingLeakage_nonneg hPX hPY.nonneg (Finset.mem_filter.mp hy).2
  rw [maximalCostLeakage_eq_neg_log_expectation hPX hPY]
  refine iSup_le fun n ↦ iSup_le fun _ ↦ iSup_le fun P_UgX ↦ ?_
  let P_U := marginalU P_X P_UgX.1
  let P_YgU := inducedChannel P_X P_UgX.1 P_YgX
  have hPU_dist : IsProbDist P_U := isProbDist_marginalU hPX P_UgX.2
  have hPYgU : IsDiscreteMarkovKernel P_YgU :=
    isDiscreteMarkovKernel_inducedChannel hPX.nonneg P_UgX.2.nonneg hPY
  let f : Y → EReal := fun y ↦ maxGuessingLeakage P_U P_YgU y
  have hf_le : ∀ y ∈ suppY, f y ≤ maxGuessingLeakage P_X P_YgX y := fun y _ ↦
    maxGuessingLeakage_preproc_le hPX P_UgX.2 y
  have hf_nonneg : ∀ y ∈ suppY, 0 ≤ f y := fun y hy ↦
    maxGuessingLeakage_nonneg hPU_dist hPYgU.nonneg
      ((marginalY_inducedChannel P_YgX hPX.nonneg P_UgX.2 y).symm ▸
        (Finset.mem_filter.mp hy).2)
  by_cases htop : ∃ y₁ ∈ suppY, f y₁ = ⊤
  · obtain ⟨y₁, hy₁_mem, hy₁_top⟩ := htop
    have hg_top : maxGuessingLeakage P_X P_YgX y₁ = ⊤ := top_unique (hy₁_top ▸ hf_le y₁ hy₁_mem)
    have hterm_top : (marginalY P_X P_YgX y₁ : EReal) * maxGuessingLeakage P_X P_YgX y₁ = ⊤ := by
      rw [hg_top, EReal.coe_mul_top_of_pos (Finset.mem_filter.mp hy₁_mem).2]
    have hrest_nn : 0 ≤ ∑ y ∈ suppY.erase y₁,
        (marginalY P_X P_YgX y : EReal) * maxGuessingLeakage P_X P_YgX y :=
      Finset.sum_nonneg fun y hy ↦ mul_nonneg
        (EReal.coe_nonneg.mpr (Finset.mem_filter.mp (Finset.mem_of_mem_erase hy)).2.le)
        (hg_nonneg y (Finset.mem_of_mem_erase hy))
    have hrest_ne_bot : (∑ y ∈ suppY.erase y₁,
        (marginalY P_X P_YgX y : EReal) * maxGuessingLeakage P_X P_YgX y) ≠ ⊥ := fun hbot ↦ by
      rw [hbot] at hrest_nn
      exact EReal.bot_lt_zero.not_ge hrest_nn
    have hsum_top : (∑ y ∈ suppY,
        (marginalY P_X P_YgX y : EReal) * maxGuessingLeakage P_X P_YgX y) = ⊤ := by
      rw [← Finset.add_sum_erase suppY _ hy₁_mem, hterm_top, EReal.top_add_of_ne_bot hrest_ne_bot]
    exact le_top.trans_eq hsum_top.symm
  · push Not at htop
    let r : Y → ℝ := fun y ↦ (f y).toReal
    have hr_eq : ∀ y ∈ suppY, (r y : EReal) = f y := fun y hy ↦
      EReal.coe_toReal (htop y hy) fun hbot ↦ by
        have h0 := hf_nonneg y hy
        rw [hbot] at h0
        exact EReal.bot_lt_zero.not_ge h0
    have hexp_eq : ∀ y ∈ suppY,
        ENNReal.ofReal (marginalY P_X P_YgX y) * EReal.exp (-f y) =
          ENNReal.ofReal (marginalY P_X P_YgX y * Real.exp (-r y)) := fun y hy ↦ by
      rw [← hr_eq y hy, ← EReal.coe_neg, EReal.exp_coe,
        ENNReal.ofReal_mul (Finset.mem_filter.mp hy).2.le]
    let E : ℝ := ∑ y ∈ suppY, marginalY P_X P_YgX y * Real.exp (-r y)
    have hE_pos : 0 < E := by
      obtain ⟨y₀, hy₀⟩ := hsuppY
      exact lt_of_lt_of_le (mul_pos (Finset.mem_filter.mp hy₀).2 (Real.exp_pos _))
        (Finset.single_le_sum (f := fun y ↦ marginalY P_X P_YgX y * Real.exp (-r y))
          (fun y hy ↦ mul_nonneg (Finset.mem_filter.mp hy).2.le (Real.exp_pos _).le) hy₀)
    have hsum_enn : (∑ y ∈ suppY, ENNReal.ofReal (marginalY P_X P_YgX y) * EReal.exp (-f y)) =
        ENNReal.ofReal E := by
      rw [Finset.sum_congr rfl hexp_eq, ← ENNReal.ofReal_sum_of_nonneg fun y hy ↦
        mul_nonneg (Finset.mem_filter.mp hy).2.le (Real.exp_pos _).le]
    have hjensen : -Real.log E ≤ ∑ y ∈ suppY, marginalY P_X P_YgX y * r y := by
      have hconc := ConcaveOn.le_map_sum strictConcaveOn_log_Ioi.concaveOn
        (fun y hy ↦ (Finset.mem_filter.mp hy).2.le) hsum_suppY
        (fun y _ ↦ Set.mem_Ioi.mpr (Real.exp_pos (-r y)))
      simp only [smul_eq_mul, Real.log_exp] at hconc
      have hneg : ∑ y ∈ suppY, marginalY P_X P_YgX y * (-r y) =
          -∑ y ∈ suppY, marginalY P_X P_YgX y * r y := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun y _ ↦ by ring
      linarith
    have hcoe_le : ((-Real.log E : ℝ) : EReal) ≤
        ∑ y ∈ suppY, (marginalY P_X P_YgX y : EReal) * f y := by
      refine (EReal.coe_le_coe_iff.mpr hjensen).trans_eq ?_
      rw [coe_finset_sum_ereal]
      exact Finset.sum_congr rfl fun y hy ↦ by rw [EReal.coe_mul, hr_eq y hy]
    have hsum_le : (∑ y ∈ suppY, (marginalY P_X P_YgX y : EReal) * f y) ≤
        ∑ y ∈ suppY, (marginalY P_X P_YgX y : EReal) * maxGuessingLeakage P_X P_YgX y :=
      Finset.sum_le_sum fun y hy ↦
        mul_le_mul_of_nonneg_left (hf_le y hy) (EReal.coe_nonneg.mpr (Finset.mem_filter.mp hy).2.le)
    rw [hsum_enn, ENNReal.log_ofReal_of_pos hE_pos, ← EReal.coe_neg]
    exact hcoe_le.trans hsum_le

/-- Upper bound on maximal cost leakage via the log-moment of pointwise maximal guessing leakage:
$\mathcal{L}^{\mathsf{c}}(X \to Y) \le
-\log \mathbb{E}_{Y \sim P_Y}[\exp(-\Lambda_{P_{XY}}(X \to Y))]$. -/
lemma maximalCostLeakage_le_neg_log_expectation_maxGuessingLeakage [Fintype X] [Fintype Y]
    {P_X : X → ℝ} {P_YgX : X → Y → ℝ}
    (hPX : IsProbDist P_X) (hPY : IsDiscreteMarkovKernel P_YgX) :
    maximalCostLeakage P_X P_YgX ≤
      -ENNReal.log
        (∑ y ∈ Finset.univ.filter (fun y : Y ↦ 0 < marginalY P_X P_YgX y),
          ENNReal.ofReal (marginalY P_X P_YgX y) *
            EReal.exp (-maxGuessingLeakage P_X P_YgX y)) := by
  classical
  have _ : Nonempty X := hPX.nonempty
  rw [maximalCostLeakage_eq_neg_log_expectation hPX hPY]
  refine iSup_le fun n ↦ iSup_le fun _ ↦ iSup_le fun P_UgX ↦ ?_
  rw [EReal.neg_le_neg_iff]
  refine ENNReal.log_le_log (Finset.sum_le_sum fun y _ ↦ ?_)
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  exact EReal.expOrderIso.monotone
    (EReal.neg_le_neg_iff.mpr (maxGuessingLeakage_preproc_le hPX P_UgX.2 y))

private lemma log_div_inf'_eq_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (a : ℝ) (b : ι → ℝ) :
    ENNReal.log (ENNReal.ofReal a / ENNReal.ofReal (s.inf' hs b)) =
      s.sup' hs fun i ↦ ENNReal.log (ENNReal.ofReal a / ENNReal.ofReal (b i)) := by
  obtain ⟨i₀, hi₀, hi₀_eq⟩ := Finset.exists_mem_eq_inf' hs b
  apply le_antisymm
  · rw [hi₀_eq]
    exact Finset.le_sup' (fun i ↦ ENNReal.log (ENNReal.ofReal a / ENNReal.ofReal (b i))) hi₀
  · exact Finset.sup'_le hs _ fun i hi ↦
      ENNReal.log_le_log
        (ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal (Finset.inf'_le b hi)) _)

private lemma sum_mul_ite_equiv {X : Type*} [Fintype X] {n : ℕ}
    (e : X ≃ Fin n) (g : X → ℝ) (u : Fin n) :
    (∑ x : X, g x * if e x = u then (1 : ℝ) else 0) = g (e.symm u) := by
  classical
  calc ∑ x : X, g x * (if e x = u then (1 : ℝ) else 0)
      = ∑ x : X, if x = e.symm u then g x else 0 :=
        Finset.sum_congr rfl fun x _ ↦ by
          by_cases hx : x = e.symm u
          · subst hx
            simp
          · have hne : e x ≠ u := fun heq ↦ hx (e.symm_apply_eq.mpr heq.symm).symm
            simp [hx, hne]
    _ = g (e.symm u) := by simp

/-- Maximal realizable cost equals the worst-case maximal guessing leakage across
positive-probability outcomes $y \in Y$:
$\mathcal{L}^{\mathsf{rc}}(X \to Y) = \max_{y : P_Y(y) > 0} \Lambda_{P_{XY}}(X \to y)$. -/
theorem maximalRealizableCost_eq_sup_maxGuessingLeakage [Fintype X] [Fintype Y]
    {P_X : X → ℝ} {P_YgX : X → Y → ℝ}
    (hPX : IsProbDist P_X) (hPY : IsDiscreteMarkovKernel P_YgX) :
    maximalRealizableCost P_X P_YgX =
      (Finset.univ.filter (fun y : Y ↦ 0 < marginalY P_X P_YgX y)).sup'
        (by
          obtain ⟨y, hy⟩ := exists_marginalY_pos hPX hPY
          exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩⟩)
        fun y ↦ maxGuessingLeakage P_X P_YgX y := by
  classical
  have _ : Nonempty X := hPX.nonempty
  let suppY : Finset Y := Finset.univ.filter (fun y : Y ↦ 0 < marginalY P_X P_YgX y)
  have hsuppY : suppY.Nonempty := by
    obtain ⟨y, hy⟩ := exists_marginalY_pos hPX hPY
    exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩⟩
  apply le_antisymm
  · rw [maximalRealizableCost_def]
    refine iSup_le fun n ↦ iSup_le fun _ ↦ iSup_le fun P_UgX ↦
      iSup_le fun m ↦ iSup_le fun hm ↦ iSup_le fun c ↦ ?_
    have _ : Nonempty (Fin m) := ⟨⟨0, hm.pos⟩⟩
    let P_U := marginalU P_X P_UgX.1
    let P_YgU := inducedChannel P_X P_UgX.1 P_YgX
    have hPU_dist : IsProbDist P_U := isProbDist_marginalU hPX P_UgX.2
    have hPYgU : IsDiscreteMarkovKernel P_YgU :=
      isDiscreteMarkovKernel_inducedChannel hPX.nonneg P_UgX.2.nonneg hPY
    let A : ℝ := Finset.univ.inf' Finset.univ_nonempty fun w : Fin m ↦
      ∑ u : Fin n, c.1 u w * P_U u
    let B : Y → ℝ := fun y ↦ Finset.univ.inf' Finset.univ_nonempty fun w : Fin m ↦
      ∑ u : Fin n, c.1 u w * posterior P_U P_YgU y u
    have hsInf_eq :
        sInf {e : ℝ | ∃ y : Y, 0 < marginalY P_X P_YgX y ∧
          e = Finset.univ.inf' Finset.univ_nonempty fun w : Fin m ↦
            ∑ u : Fin n, c.1 u w * posteriorU P_X P_UgX.1 P_YgX y u} =
          suppY.inf' hsuppY B := by
      let S : Set ℝ := {e : ℝ | ∃ y : Y, 0 < marginalY P_X P_YgX y ∧
        e = Finset.univ.inf' Finset.univ_nonempty fun w : Fin m ↦
          ∑ u : Fin n, c.1 u w * posteriorU P_X P_UgX.1 P_YgX y u}
      have hB_eq : ∀ y : Y,
          (Finset.univ.inf' Finset.univ_nonempty fun w : Fin m ↦
            ∑ u : Fin n, c.1 u w * posteriorU P_X P_UgX.1 P_YgX y u) = B y := fun y ↦ by
        congr 1
        ext w
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [posterior_inducedChannel P_YgX hPX.nonneg P_UgX.2 y u]
      obtain ⟨y₀, hy₀_mem, hy₀_eq⟩ := Finset.exists_mem_eq_inf' hsuppY B
      have hmem : suppY.inf' hsuppY B ∈ S :=
        ⟨y₀, (Finset.mem_filter.mp hy₀_mem).2, hy₀_eq.trans (hB_eq y₀).symm⟩
      have hle : ∀ e ∈ S, suppY.inf' hsuppY B ≤ e := by
        rintro e ⟨y, hy_pos, rfl⟩
        rw [hB_eq y]
        exact Finset.inf'_le B (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy_pos⟩)
      exact le_antisymm (csInf_le ⟨_, hle⟩ hmem) (le_csInf ⟨_, hmem⟩ hle)
    change ENNReal.log (ENNReal.ofReal A / ENNReal.ofReal (sInf _)) ≤ _
    rw [hsInf_eq, log_div_inf'_eq_sup' suppY hsuppY A B]
    refine Finset.sup'_le hsuppY _ fun y hy ↦ ?_
    have hy_pos : 0 < marginalY P_U P_YgU y :=
      (marginalY_inducedChannel P_YgX hPX.nonneg P_UgX.2 y).symm ▸ (Finset.mem_filter.mp hy).2
    exact ((costLeakage_le_maxGuessingLeakage hPU_dist hPYgU.nonneg hy_pos c.1 c.2).trans
      (maxGuessingLeakage_preproc_le hPX P_UgX.2 y)).trans
      (Finset.le_sup' (fun z ↦ maxGuessingLeakage P_X P_YgX z) hy)
  · refine Finset.sup'_le hsuppY _ fun y hy ↦ ?_
    have hy_pos : 0 < marginalY P_X P_YgX y := (Finset.mem_filter.mp hy).2
    rw [maxGuessingLeakage_eq_iSup_costLeakage hPX hPY.nonneg hy_pos]
    refine iSup_le fun m ↦ iSup_le fun hm ↦ iSup_le fun c_X ↦ ?_
    let n : ℕ := Fintype.card X
    have hn : NeZero n := ⟨Fintype.card_ne_zero⟩
    let e : X ≃ Fin n := Fintype.equivFin X
    let P_UgX : X → Fin n → ℝ := fun x u ↦ if e x = u then 1 else 0
    have hPU : IsDiscreteMarkovKernel P_UgX := by
      rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
      refine ⟨fun x u ↦ ?_, fun x ↦ by simp [P_UgX]⟩
      dsimp [P_UgX]
      split_ifs
      · positivity
      · positivity
    let c_U : Fin n → Fin m → ℝ := fun u w ↦ c_X.1 (e.symm u) w
    have hc_U : ∀ u w, 0 ≤ c_U u w := fun u w ↦ c_X.2 (e.symm u) w
    have hmargU : ∀ u : Fin n, marginalU P_X P_UgX u = P_X (e.symm u) := fun u ↦ by
      rw [marginalU_apply]
      exact sum_mul_ite_equiv e P_X u
    have hpostU : ∀ (y' : Y) (u : Fin n),
        posteriorU P_X P_UgX P_YgX y' u = posterior P_X P_YgX y' (e.symm u) := fun y' u ↦ by
      rw [posteriorU_eq_sum_posterior_mul]
      exact sum_mul_ite_equiv e (posterior P_X P_YgX y') u
    have hprior_eq :
        (Finset.univ.inf' Finset.univ_nonempty fun w : Fin m ↦
          ∑ u : Fin n, c_U u w * marginalU P_X P_UgX u) =
        Finset.univ.inf' Finset.univ_nonempty fun w : Fin m ↦ ∑ x : X, c_X.1 x w * P_X x := by
      congr 1
      ext w
      simp_rw [hmargU]
      exact e.symm.sum_comp fun x ↦ c_X.1 x w * P_X x
    have hpost_eq : ∀ y' : Y,
        (Finset.univ.inf' Finset.univ_nonempty fun w : Fin m ↦
          ∑ u : Fin n, c_U u w * posteriorU P_X P_UgX P_YgX y' u) =
        Finset.univ.inf' Finset.univ_nonempty fun w : Fin m ↦
          ∑ x : X, c_X.1 x w * posterior P_X P_YgX y' x := fun y' ↦ by
      congr 1
      ext w
      simp_rw [hpostU]
      exact e.symm.sum_comp fun x ↦ c_X.1 x w * posterior P_X P_YgX y' x
    let S : Set ℝ := {e' : ℝ | ∃ y' : Y, 0 < marginalY P_X P_YgX y' ∧
      e' = Finset.univ.inf' Finset.univ_nonempty fun w : Fin m ↦
        ∑ u : Fin n, c_U u w * posteriorU P_X P_UgX P_YgX y' u}
    have hmem_y : (Finset.univ.inf' Finset.univ_nonempty fun w : Fin m ↦
        ∑ x : X, c_X.1 x w * posterior P_X P_YgX y x) ∈ S :=
      ⟨y, hy_pos, (hpost_eq y).symm⟩
    have hbdd : BddBelow S := ⟨0, fun e' ⟨y', _, he'⟩ ↦ he' ▸
      Finset.le_inf' Finset.univ_nonempty _ fun w _ ↦ Finset.sum_nonneg fun u _ ↦
        mul_nonneg (hc_U u w) (by
          rw [hpostU]
          exact posterior_nonneg hPX.nonneg hPY.nonneg y' _)⟩
    have hsInf_le : sInf S ≤ Finset.univ.inf' Finset.univ_nonempty fun w : Fin m ↦
        ∑ x : X, c_X.1 x w * posterior P_X P_YgX y x := csInf_le hbdd hmem_y
    have hle_cost : costLeakage P_X P_YgX c_X.1 y ≤
        ENNReal.log
          (ENNReal.ofReal
              (Finset.univ.inf' Finset.univ_nonempty fun w : Fin m ↦
                ∑ u : Fin n, c_U u w * marginalU P_X P_UgX u) /
            ENNReal.ofReal (sInf S)) := by
      rw [costLeakage_def, hprior_eq]
      exact ENNReal.log_le_log (ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal hsInf_le) _)
    rw [maximalRealizableCost_def]
    exact hle_cost.trans (le_iSup_of_le n (le_iSup_of_le hn
      (le_iSup_of_le ⟨P_UgX, hPU⟩ (le_iSup_of_le m (le_iSup_of_le hm
        (le_iSup_of_le ⟨c_U, hc_U⟩ le_rfl))))))

/-- Strictly positive asymmetric binary channel on `Fin 2` sending state $0$ uniformly to
$(1/2, 1/2)$ and state $1$ to $(1/4, 3/4)$. -/
def asymmetricBinaryChannel (x y : Fin 2) : ℝ :=
  if x = 0 then 1 / 2 else if y = 0 then 1 / 4 else 3 / 4

/-- Definitional unfolding of `asymmetricBinaryChannel`. -/
lemma asymmetricBinaryChannel_def :
    asymmetricBinaryChannel =
      fun x y : Fin 2 ↦ if x = 0 then (1 / 2 : ℝ) else if y = 0 then 1 / 4 else 3 / 4 := rfl

/-- `asymmetricBinaryChannel` is a discrete Markov kernel on `Fin 2`. -/
lemma isDiscreteMarkovKernel_asymmetricBinaryChannel :
    IsDiscreteMarkovKernel asymmetricBinaryChannel := by
  rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · fin_cases x
    · fin_cases y
      · norm_num [asymmetricBinaryChannel]
      · norm_num [asymmetricBinaryChannel]
    · fin_cases y
      · norm_num [asymmetricBinaryChannel]
      · norm_num [asymmetricBinaryChannel]
  · fin_cases x
    · rw [Fin.sum_univ_two]
      norm_num [asymmetricBinaryChannel]
    · rw [Fin.sum_univ_two]
      norm_num [asymmetricBinaryChannel]

/-- Finite strict-inequality witness for the Jensen underestimation bound: under the uniform
binary prior `binaryPrior (1 / 2)` and `asymmetricBinaryChannel`, maximal cost leakage is
strictly smaller than expected maximal guessing leakage
$\mathbb{E}_{Y \sim P_Y}[\Lambda_{P_{XY}}(X \to Y)]$. -/
theorem maximalCostLeakage_lt_expectation_maxGuessingLeakage_asymmetricBinary :
    maximalCostLeakage (binaryPrior (1 / 2)) asymmetricBinaryChannel <
      ∑ y ∈ Finset.univ.filter
          (fun y : Fin 2 ↦ 0 < marginalY (binaryPrior (1 / 2)) asymmetricBinaryChannel y),
        (marginalY (binaryPrior (1 / 2)) asymmetricBinaryChannel y : EReal) *
          maxGuessingLeakage (binaryPrior (1 / 2)) asymmetricBinaryChannel y := by
  have hPX : IsProbDist (binaryPrior (1 / 2)) :=
    isProbDist_binaryPrior (by norm_num) (by norm_num)
  have hsupp : ∀ x : Fin 2, 0 < binaryPrior (1 / 2) x := fun x ↦ by
    fin_cases x
    · norm_num
    · norm_num
  have hPY : IsDiscreteMarkovKernel asymmetricBinaryChannel :=
    isDiscreteMarkovKernel_asymmetricBinaryChannel
  have hPY_pos : ∀ x y : Fin 2, 0 < asymmetricBinaryChannel x y := fun x y ↦ by
    fin_cases x
    · fin_cases y
      · norm_num [asymmetricBinaryChannel]
      · norm_num [asymmetricBinaryChannel]
    · fin_cases y
      · norm_num [asymmetricBinaryChannel]
      · norm_num [asymmetricBinaryChannel]
  have hmarg0 : marginalY (binaryPrior (1 / 2)) asymmetricBinaryChannel 0 = 3 / 8 := by
    rw [marginalY_apply, Fin.sum_univ_two]
    norm_num [asymmetricBinaryChannel]
  have hmarg1 : marginalY (binaryPrior (1 / 2)) asymmetricBinaryChannel 1 = 5 / 8 := by
    rw [marginalY_apply, Fin.sum_univ_two]
    norm_num [asymmetricBinaryChannel]
  have hy0 : 0 < marginalY (binaryPrior (1 / 2)) asymmetricBinaryChannel 0 := by
    rw [hmarg0]
    norm_num
  have hy1 : 0 < marginalY (binaryPrior (1 / 2)) asymmetricBinaryChannel 1 := by
    rw [hmarg1]
    norm_num
  have hfilter :
      Finset.univ.filter
          (fun y : Fin 2 ↦ 0 < marginalY (binaryPrior (1 / 2)) asymmetricBinaryChannel y) =
        Finset.univ := by
    refine Finset.filter_eq_self.mpr fun y _ ↦ ?_
    fin_cases y
    · exact hy0
    · exact hy1
  have hid00 :
      infoDensity (binaryPrior (1 / 2)) asymmetricBinaryChannel 0 0 =
        (Real.log (4 / 3) : EReal) := by
    rw [infoDensity_eq_coe_real_log (hsupp 0) (hPY_pos 0 0) hy0,
      posterior_div_prior _ _ 0 (hsupp 0), hmarg0]
    congr 1
    congr 1
    norm_num [asymmetricBinaryChannel]
  have hid10 :
      infoDensity (binaryPrior (1 / 2)) asymmetricBinaryChannel 1 0 =
        (Real.log (2 / 3) : EReal) := by
    rw [infoDensity_eq_coe_real_log (hsupp 1) (hPY_pos 1 0) hy0,
      posterior_div_prior _ _ 0 (hsupp 1), hmarg0]
    congr 1
    congr 1
    norm_num [asymmetricBinaryChannel]
  have hid01 :
      infoDensity (binaryPrior (1 / 2)) asymmetricBinaryChannel 0 1 =
        (Real.log (4 / 5) : EReal) := by
    rw [infoDensity_eq_coe_real_log (hsupp 0) (hPY_pos 0 1) hy1,
      posterior_div_prior _ _ 1 (hsupp 0), hmarg1]
    congr 1
    congr 1
    norm_num [asymmetricBinaryChannel]
  have hid11 :
      infoDensity (binaryPrior (1 / 2)) asymmetricBinaryChannel 1 1 =
        (Real.log (6 / 5) : EReal) := by
    rw [infoDensity_eq_coe_real_log (hsupp 1) (hPY_pos 1 1) hy1,
      posterior_div_prior _ _ 1 (hsupp 1), hmarg1]
    congr 1
    congr 1
    norm_num [asymmetricBinaryChannel]
  have hmin0 :
      minInfoDensity (binaryPrior (1 / 2)) asymmetricBinaryChannel 0 =
        (Real.log (2 / 3) : EReal) := by
    apply le_antisymm
    · exact (minInfoDensity_le _ _ 0 1).trans_eq hid10
    · rw [le_minInfoDensity_iff]
      intro x
      fin_cases x
      · exact (EReal.coe_le_coe_iff.mpr
          (Real.log_le_log (by norm_num) (by norm_num))).trans_eq hid00.symm
      · exact hid10.symm.le
  have hmin1 :
      minInfoDensity (binaryPrior (1 / 2)) asymmetricBinaryChannel 1 =
        (Real.log (4 / 5) : EReal) := by
    apply le_antisymm
    · exact (minInfoDensity_le _ _ 1 0).trans_eq hid01
    · rw [le_minInfoDensity_iff]
      intro x
      fin_cases x
      · exact hid01.symm.le
      · exact (EReal.coe_le_coe_iff.mpr
          (Real.log_le_log (by norm_num) (by norm_num))).trans_eq hid11.symm
  have hmgl0 :
      maxGuessingLeakage (binaryPrior (1 / 2)) asymmetricBinaryChannel 0 =
        (Real.log (3 / 2) : EReal) := by
    rw [maxGuessingLeakage_eq_neg_minInfoDensity hPX hsupp hPY.nonneg hy0, hmin0, ← EReal.coe_neg]
    congr 1
    rw [← Real.log_inv]
    norm_num
  have hmgl1 :
      maxGuessingLeakage (binaryPrior (1 / 2)) asymmetricBinaryChannel 1 =
        (Real.log (5 / 4) : EReal) := by
    rw [maxGuessingLeakage_eq_neg_minInfoDensity hPX hsupp hPY.nonneg hy1, hmin1, ← EReal.coe_neg]
    congr 1
    rw [← Real.log_inv]
    norm_num
  have hmcl_le :
      maximalCostLeakage (binaryPrior (1 / 2)) asymmetricBinaryChannel ≤
        (Real.log (4 / 3) : EReal) := by
    refine (maximalCostLeakage_le_neg_log_expectation_maxGuessingLeakage hPX hPY).trans_eq ?_
    rw [hfilter, Fin.sum_univ_two, hmarg0, hmarg1, hmgl0, hmgl1,
      ← EReal.coe_neg, ← EReal.coe_neg, EReal.exp_coe, EReal.exp_coe,
      Real.exp_neg, Real.exp_log (by norm_num),
      Real.exp_neg, Real.exp_log (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    have hsum_34 : (3 / 8 : ℝ) * (3 / 2)⁻¹ + 5 / 8 * (5 / 4)⁻¹ = 3 / 4 := by norm_num
    rw [hsum_34, ENNReal.log_ofReal_of_pos (by norm_num), ← EReal.coe_neg]
    congr 1
    rw [← Real.log_inv]
    norm_num
  have hrhs_eq :
      (∑ y ∈ Finset.univ.filter
          (fun y : Fin 2 ↦ 0 < marginalY (binaryPrior (1 / 2)) asymmetricBinaryChannel y),
        (marginalY (binaryPrior (1 / 2)) asymmetricBinaryChannel y : EReal) *
          maxGuessingLeakage (binaryPrior (1 / 2)) asymmetricBinaryChannel y) =
        ((3 / 8 * Real.log (3 / 2) + 5 / 8 * Real.log (5 / 4) : ℝ) : EReal) := by
    rw [hfilter, Fin.sum_univ_two, hmarg0, hmarg1, hmgl0, hmgl1,
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
  have hstrict : Real.log (4 / 3) < 3 / 8 * Real.log (3 / 2) + 5 / 8 * Real.log (5 / 4) := by
    have hpow : ((4 / 3 : ℝ) ^ 8) < (3 / 2 : ℝ) ^ 3 * (5 / 4 : ℝ) ^ 5 := by norm_num
    have hlog_pow : Real.log ((4 / 3 : ℝ) ^ 8) <
        Real.log ((3 / 2 : ℝ) ^ 3 * (5 / 4 : ℝ) ^ 5) :=
      Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow] at hlog_pow
    push_cast at hlog_pow
    linarith
  rw [hrhs_eq]
  exact hmcl_le.trans_lt (EReal.coe_lt_coe_iff.mpr hstrict)

/-- Skewed binary prior $P_X(0) = 99 / 100$, $P_X(1) = 1 / 100$ on $\mathrm{Fin}\,2$. -/
def binarySkewedPrior : Fin 2 → ℝ := fun i ↦ if i = 0 then 99 / 100 else 1 / 100

/-- Definitional unfolding of `binarySkewedPrior`. -/
lemma binarySkewedPrior_def :
    binarySkewedPrior = fun i : Fin 2 ↦ if i = 0 then (99 / 100 : ℝ) else 1 / 100 := rfl

/-- Evaluation of `binarySkewedPrior` at $0$. -/
@[simp, grind =]
lemma binarySkewedPrior_zero : binarySkewedPrior 0 = 99 / 100 := rfl

/-- Evaluation of `binarySkewedPrior` at $1$. -/
@[simp, grind =]
lemma binarySkewedPrior_one : binarySkewedPrior 1 = 1 / 100 := rfl

/-- `binarySkewedPrior` is a finite probability distribution on $\mathrm{Fin}\,2$. -/
lemma isProbDist_binarySkewedPrior : IsProbDist binarySkewedPrior := by
  rw [isProbDist_iff, Fin.sum_univ_two]
  refine ⟨fun i ↦ ?_, by norm_num⟩
  fin_cases i
  · norm_num
  · norm_num

/-- Under `binarySkewedPrior` and the deterministic channel
$P_{Y|X}(y \mid x) = \mathbf{1}_{x = y}$, observing $y = 0$ yields posterior mass
$P_{X|Y=0}(0) = 1$ and infinite maximal guessing leakage $\Lambda_{P_{XY}}(X \to 0) = \infty$. -/
theorem maxGuessingLeakage_binarySkewedPrior_eq_top :
    maxGuessingLeakage binarySkewedPrior
      (fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else 0) 0 = ⊤ := by
  let P_YgX : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 1 else 0
  have hPY : ∀ x y : Fin 2, 0 ≤ P_YgX x y := fun x y ↦ by
    dsimp [P_YgX]
    split_ifs
    · norm_num
    · norm_num
  have hy : 0 < marginalY binarySkewedPrior P_YgX 0 := by
    simp [marginalY_apply, P_YgX]
  rw [maxGuessingLeakage_eq_sup_neg_infoDensity isProbDist_binarySkewedPrior hPY hy]
  have h1_mem : (1 : Fin 2) ∈ Finset.univ.filter (fun x : Fin 2 ↦ 0 < binarySkewedPrior x) := by
    simp
  have hbot : infoDensity binarySkewedPrior P_YgX 1 0 = ⊥ :=
    infoDensity_eq_bot_of_zero binarySkewedPrior P_YgX 1 0 (by simp [P_YgX])
  refine top_unique ?_
  rw [← EReal.neg_bot, ← hbot]
  exact Finset.le_sup' (fun x ↦ -infoDensity binarySkewedPrior P_YgX x 0) h1_mem

/-- The initial Shannon entropy of `binarySkewedPrior` is strictly positive. -/
lemma pmfShannonEntropyReal_binarySkewedPrior_pos :
    0 < InformationTheory.pmfShannonEntropyReal isProbDist_binarySkewedPrior.toPMF := by
  have hnn := InformationTheory.pmfShannonEntropyReal_nonneg isProbDist_binarySkewedPrior.toPMF
  refine lt_of_le_of_ne hnn fun h0 ↦ ?_
  obtain ⟨a, ha⟩ :=
    (InformationTheory.pmfShannonEntropyReal_eq_zero_iff isProbDist_binarySkewedPrior.toPMF).1
      h0.symm
  fin_cases a
  · have h1 := congrArg (fun p : PMF (Fin 2) ↦ (p 1).toReal) ha
    simp only [isProbDist_binarySkewedPrior.toReal_toPMF_apply, binarySkewedPrior_one,
      PMF.pure_apply] at h1
    norm_num at h1
  · have h0' := congrArg (fun p : PMF (Fin 2) ↦ (p 0).toReal) ha
    simp only [isProbDist_binarySkewedPrior.toReal_toPMF_apply, binarySkewedPrior_zero,
      PMF.pure_apply] at h0'
    norm_num at h0'

/-- The initial extended Shannon entropy of `binarySkewedPrior` is finite. -/
lemma pmfShannonEntropy_binarySkewedPrior_ne_top :
    InformationTheory.pmfShannonEntropy isProbDist_binarySkewedPrior.toPMF ≠ ⊤ := by
  rw [InformationTheory.pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal]
  exact ENNReal.ofReal_ne_top

end GlobalLeakageAndBinaryExample

end Papers.arxiv_2402_12967
