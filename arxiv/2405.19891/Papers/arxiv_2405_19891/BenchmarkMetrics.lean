module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dohun Kim, Minyoung Kim, Sarah Meng Li,
   Michele Mosca, "Improving the Fidelity of CNOT Circuits on NISQ Hardware", arXiv:2405.19891
   (v1), https://arxiv.org/abs/2405.19891. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2405_19891.HardwareGraphs
public import Papers.arxiv_2405_19891.PrelimCNOT
public import Papers.arxiv_2405_19891.SteinerRouting

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Benchmark Cost Functions, Goodness-of-Fit Metrics, Circuit Generation, and Backends

This module formalizes the noisy CNOT circuit cost functions, goodness-of-fit benchmark metrics,
topology-based CNOT circuit generation, induced-subgraph initial qubit placements, and empirical
backend weight bounds of Dohun Kim, Minyoung Kim, Sarah Meng Li, and Michele Mosca,
"Improving the Fidelity of CNOT Circuits on NISQ Hardware" (`arXiv:2405.19891v1`), in Lean with
standard axioms.

## Main declarations

- `Papers.arxiv_2405_19891.alphaFactor`,
  `Papers.arxiv_2405_19891.alphaFactor_gt_one`,
  `Papers.arxiv_2405_19891.alphaFactor_ge_one`,
  `Papers.arxiv_2405_19891.alphaFactor_lt_five_fourths`,
  `Papers.arxiv_2405_19891.alphaFactor_two_eq_one`,
  `Papers.arxiv_2405_19891.alphaFactor_mul_lt_one`:
  the width-dependent weight factor $\alpha(n) = 1 + (2^{n-2} - 1)/(2^n + 1)$, its sharp upper
  and lower bounds across circuit widths $n \in \mathbb{N}$, and product bounds for gate error
  rates $p \in (0, 4/5)$.
- `Papers.arxiv_2405_19891.circuitCost`,
  `Papers.arxiv_2405_19891.sumErrorCost`,
  `Papers.arxiv_2405_19891.failureRateCost`,
  `Papers.arxiv_2405_19891.circuitCost_nonneg`,
  `Papers.arxiv_2405_19891.circuitCost_le_one`,
  `Papers.arxiv_2405_19891.failureRateCost_lt_circuitCost`,
  `Papers.arxiv_2405_19891.circuitCost_lt_alpha_mul_sumErrorCost`,
  `Papers.arxiv_2405_19891.circuitCost_strictMono_of_edge_replace`:
  the three benchmark cost functions, `[0, 1]` range bounds, strict comparison inequalities, and
  strict monotonicity under lower-weight gate replacement.
- `Papers.arxiv_2405_19891.rmseMetric`,
  `Papers.arxiv_2405_19891.maxDistanceMetric`,
  `Papers.arxiv_2405_19891.rmseMetric_nonneg`,
  `Papers.arxiv_2405_19891.rmseMetric_eq_zero_iff`,
  `Papers.arxiv_2405_19891.abs_sub_le_maxDistanceMetric`,
  `Papers.arxiv_2405_19891.rmseMetric_le_maxDistanceMetric`,
  `Papers.arxiv_2405_19891.maxDistanceMetric_le_sqrt_mul_rmseMetric`:
  Root Mean Square Error ($\mathrm{RMSE}$) and maximum-distance goodness-of-fit metrics with
  exact equivalence bounds.
- `Papers.arxiv_2405_19891.orientedEdges`,
  `Papers.arxiv_2405_19891.card_orientedEdges_eq_two_mul`,
  `Papers.arxiv_2405_19891.IsTopologyGeneratedWalk`,
  `Papers.arxiv_2405_19891.toCNOTCircuit`,
  `Papers.arxiv_2405_19891.isValid_toCNOTCircuit`,
  `Papers.arxiv_2405_19891.isUnit_parityMatrix_toCNOTCircuit`:
  directed edge sets of cardinality $2|E_G|$, non-backtracking directed edge sequences, conversion
  to valid hardware-allowed CNOT circuits, and parity-matrix invertibility.
- `Papers.arxiv_2405_19891.inducedHardwareSubgraph`,
  `Papers.arxiv_2405_19891.inducedSubgraphMap`,
  `Papers.arxiv_2405_19891.nairobi5QubitSubgraphMap`,
  `Papers.arxiv_2405_19891.not_connected_ibmNairobi_induce_01234`,
  `Papers.arxiv_2405_19891.connected_ibmNairobi_induce_01235`:
  order-preserving initial qubit embeddings into induced subgraphs and connectivity verification
  on IBM's fake Nairobi 5-qubit subgraphs.
- `Papers.arxiv_2405_19891.ibmNairobi_edge_weight_bounds`,
  `Papers.arxiv_2405_19891.ibmGuadalupe_edge_weight_bounds`,
  `Papers.arxiv_2405_19891.ibmCairo_edge_weight_bounds`:
  unconditional edge-weight, cost-range, and no-crossover bounds across all circuit widths
  $n \ge 2$ on IBM's fake Nairobi, Guadalupe, and Cairo backends.

## Source correspondence

Corresponds to `arXiv:2405.19891v1`:
- `scripts/3-costfunc.tex` (`\label{def:generalization}`, lines
  314–335): `alphaFactor` and its sharp bounds.
- `scripts/5-bchk.tex` (`\label{subsec: compare functions}`, lines 21–52): `circuitCost`,
  `sumErrorCost`, `failureRateCost`, `rmseMetric`, and `maxDistanceMetric`.
- `scripts/5-bchk.tex` (lines 100–116): `orientedEdges`, `card_orientedEdges_eq_two_mul`,
  `IsTopologyGeneratedWalk`, and `toCNOTCircuit`.
- `scripts/5-bchk.tex` (`\label{subsec: compare algorithms}`, lines 139–150):
  `inducedHardwareSubgraph`,
  `inducedSubgraphMap`, `nairobi5QubitSubgraphMap`, and 5-qubit Nairobi induced-subgraph
  connectivity.
- `scripts/8-5-comp_v3.tex` (`\label{sec:backends}`, lines 1–113): backend error-bound theorems on
  `ibmNairobi`, `ibmGuadalupe`, and `ibmCairo`.

## Formalization Notes

- In `\label{rem:range of alpha}` (`arXiv:2405.19891v1`, `scripts/3-costfunc.tex`, lines 322–333),
  the paper writes $1 < \alpha < 5/4$ for all $n \in \mathbb{N}$. At $n = 2$ (a valid $2$-qubit
  CNOT circuit width), $2^{2-2} - 1 = 0$ gives $\alpha(2) = 1$ (`alphaFactor_two_eq_one`), while
  $\alpha(0) = 5/8 < 1$ and $\alpha(1) = 5/6 < 1$ (`erratum_rem_range_of_alpha`). The strict bound
  $1 < \alpha(n)$ holds for all $n \ge 3$ (`alphaFactor_gt_one`), $1 \le \alpha(n)$ holds for all
  $n \ge 2$ (`alphaFactor_ge_one`), and $0 < \alpha(n) < 5/4$ holds for all $n \in \mathbb{N}$
  (`alphaFactor_pos`, `alphaFactor_lt_five_fourths`), so $0 < \alpha(n) p < 1$ whenever
  $0 < p < 4/5$ (`alphaFactor_mul_lt_one`).
- In `\label{subsec: compare algorithms}` (`arXiv:2405.19891v1`, `scripts/5-bchk.tex`, lines
  139–140), the text selects $V_{G'} = \{0, 1, 2, 3, 4\}$ as a $5$-vertex connected subset of
  IBM's fake Nairobi topology. In Nairobi's coupling graph
  $E_G = \{(0,1), (1,2), (1,3), (3,5), (4,5), (5,6)\}$, vertex $4$ is adjacent only to
  $5 \notin V_{G'}$, so the induced subgraph on $\{0, 1, 2, 3, 4\}$ is disconnected
  (`not_connected_ibmNairobi_induce_01234`), whereas $\{0, 1, 2, 3, 5\}$ (and $\{1, 3, 4, 5, 6\}$)
  is a connected $5$-vertex induced subgraph (`connected_ibmNairobi_induce_01235`).
-/

@[expose] public section

namespace Papers.arxiv_2405_19891

open SimpleGraph Finset

/-! ### 1. Weight Factor and Sharp Bounds -/

section AlphaFactor

/-- Width-dependent fidelity weight factor
$\alpha(n) = 1 + \frac{2^{n-2} - 1}{2^n + 1}$ for an $n$-qubit CNOT circuit. -/
noncomputable def alphaFactor (n : ℕ) : ℝ :=
  1 + ((2 : ℝ) ^ ((n : ℤ) - 2) - 1) / ((2 : ℝ) ^ n + 1)

/-- Definitional expansion of `alphaFactor`. -/
lemma alphaFactor_def (n : ℕ) :
    alphaFactor n = 1 + ((2 : ℝ) ^ ((n : ℤ) - 2) - 1) / ((2 : ℝ) ^ n + 1) := rfl

/-- Simplified rational form $\alpha(n) = \frac{5 \cdot 2^n}{4 (2^n + 1)}$ valid for all
$n \in \mathbb{N}$. -/
lemma alphaFactor_eq_div (n : ℕ) :
    alphaFactor n = 5 * (2 : ℝ) ^ n / (4 * ((2 : ℝ) ^ n + 1)) := by
  rw [alphaFactor_def]
  have hzpow : (2 : ℝ) ^ ((n : ℤ) - 2) = (2 : ℝ) ^ n / 4 := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    norm_num
  have hden : (2 : ℝ) ^ n + 1 ≠ 0 := by positivity
  rw [hzpow]
  field_simp [hden]
  ring

/-- Strict positivity of `alphaFactor n` for all $n \in \mathbb{N}$. -/
theorem alphaFactor_pos (n : ℕ) : 0 < alphaFactor n := by
  rw [alphaFactor_eq_div]
  positivity

/-- Exact value of `alphaFactor` at width $0$: $\alpha(0) = 5/8$. -/
theorem alphaFactor_zero_eq : alphaFactor 0 = 5 / 8 := by
  rw [alphaFactor_eq_div]
  norm_num

/-- Exact value of `alphaFactor` at width $1$: $\alpha(1) = 5/6$. -/
theorem alphaFactor_one_eq : alphaFactor 1 = 5 / 6 := by
  rw [alphaFactor_eq_div]
  norm_num

/-- Exact value of `alphaFactor` at width $2$: $\alpha(2) = 1$. -/
theorem alphaFactor_two_eq_one : alphaFactor 2 = 1 := by
  rw [alphaFactor_eq_div]
  norm_num

/-- Exact value of `alphaFactor` at width $3$: $\alpha(3) = 10/9$. -/
theorem alphaFactor_three_eq : alphaFactor 3 = 10 / 9 := by
  rw [alphaFactor_eq_div]
  norm_num

/-- Sharp lower bound $1 < \alpha(n)$ for all circuit widths $n \ge 3$. -/
theorem alphaFactor_gt_one : ∀ n ≥ 3, 1 < alphaFactor n := by
  intro n hn
  rw [alphaFactor_eq_div]
  have hpow : (8 : ℝ) ≤ (2 : ℝ) ^ n := by
    calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
  rw [lt_div_iff₀ (by positivity)]
  linarith

/-- Sharp non-strict lower bound $1 \le \alpha(n)$ for all valid CNOT circuit widths $n \ge 2$. -/
theorem alphaFactor_ge_one : ∀ n ≥ 2, 1 ≤ alphaFactor n := by
  intro n hn
  rw [alphaFactor_eq_div]
  have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ n := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- Strict upper bound $\alpha(n) < 5/4$ for all $n \in \mathbb{N}$. -/
theorem alphaFactor_lt_five_fourths : ∀ n : ℕ, alphaFactor n < 5 / 4 := by
  intro n
  rw [alphaFactor_eq_div]
  have hden : 0 < 4 * ((2 : ℝ) ^ n + 1) := by positivity
  rw [div_lt_div_iff₀ hden (by norm_num)]
  linarith

/-- Strict monotonicity of `alphaFactor` with respect to circuit width $n$. -/
theorem alphaFactor_strictMono : StrictMono alphaFactor := by
  intro m n hmn
  rw [alphaFactor_eq_div, alphaFactor_eq_div]
  have hm : 0 < 4 * ((2 : ℝ) ^ m + 1) := by positivity
  have hn : 0 < 4 * ((2 : ℝ) ^ n + 1) := by positivity
  rw [div_lt_div_iff₀ hm hn]
  have hpow : (2 : ℝ) ^ m < (2 : ℝ) ^ n := pow_lt_pow_right₀ (by norm_num) hmn
  linarith

/-- For any circuit width $n \in \mathbb{N}$ and any gate error rate $p \in (0, 4/5)$, the
rescaled error parameter satisfies $0 < \alpha(n) p < 1$. -/
theorem alphaFactor_mul_lt_one :
    ∀ n : ℕ, ∀ p : ℝ, 0 < p → p < 4 / 5 → 0 < alphaFactor n * p ∧ alphaFactor n * p < 1 := by
  intro n p hp0 hp1
  have ha0 : 0 < alphaFactor n := alphaFactor_pos n
  have ha1 : alphaFactor n < 5 / 4 := alphaFactor_lt_five_fourths n
  refine ⟨mul_pos ha0 hp0, ?_⟩
  calc alphaFactor n * p < (5 / 4) * (4 / 5) := mul_lt_mul'' ha1 hp1 ha0.le hp0.le
    _ = 1 := by norm_num

/-- Non-strict rescaled error bound $0 \le \alpha(n) p \le 1$ for $p \in [0, 4/5]$. -/
theorem alphaFactor_mul_le_one :
    ∀ n : ℕ, ∀ p : ℝ, 0 ≤ p → p ≤ 4 / 5 → 0 ≤ alphaFactor n * p ∧ alphaFactor n * p ≤ 1 := by
  intro n p hp0 hp1
  have ha0 : 0 < alphaFactor n := alphaFactor_pos n
  have ha1 : alphaFactor n < 5 / 4 := alphaFactor_lt_five_fourths n
  refine ⟨mul_nonneg ha0.le hp0, ?_⟩
  calc alphaFactor n * p ≤ (5 / 4) * (4 / 5) := mul_le_mul ha1.le hp1 hp0 (by norm_num)
    _ = 1 := by norm_num

/-- Counterexample and boundary characterization for the range of $\alpha$: at width $n = 2$,
$\alpha(2) = 1$, refuting $1 < \alpha(n)$ for all $n \in \mathbb{N}$, while $\alpha(1) = 5/6$ and
$\alpha(0) = 5/8$. -/
theorem erratum_rem_range_of_alpha :
    alphaFactor 2 = 1 ∧ ¬ (1 < alphaFactor 2) ∧ alphaFactor 1 = 5 / 6 ∧ alphaFactor 0 = 5 / 8 := by
  refine ⟨alphaFactor_two_eq_one, ?_, alphaFactor_one_eq, alphaFactor_zero_eq⟩
  rw [alphaFactor_two_eq_one]
  exact lt_irrefl 1

end AlphaFactor

/-! ### 2. Benchmark Cost Functions -/

section CostFunctions

/-- Noise-aware CNOT circuit cost function
$\mathrm{Cost}(C) = 1 - \prod_i (1 - \alpha(n) p_i)$. -/
noncomputable def circuitCost (n : ℕ) (ps : List ℝ) : ℝ :=
  1 - (ps.map fun p ↦ 1 - alphaFactor n * p).prod

/-- Definitional expansion of `circuitCost`. -/
lemma circuitCost_def (n : ℕ) (ps : List ℝ) :
    circuitCost n ps = 1 - (ps.map fun p ↦ 1 - alphaFactor n * p).prod := rfl

/-- Cost of an empty circuit under `circuitCost` is $0$. -/
@[simp, grind =]
lemma circuitCost_nil (n : ℕ) : circuitCost n [] = 0 := by
  simp [circuitCost_def]

/-- Inductive recurrence for `circuitCost` on `p :: ps`. -/
@[simp]
lemma circuitCost_cons (n : ℕ) (p : ℝ) (ps : List ℝ) :
    circuitCost n (p :: ps) = 1 - (1 - alphaFactor n * p) * (1 - circuitCost n ps) := by
  simp only [circuitCost_def, List.map_cons, List.prod_cons]
  ring

/-- Cost of a single-gate circuit `[p]` under `circuitCost` is $\alpha(n) p$. -/
lemma circuitCost_singleton (n : ℕ) (p : ℝ) :
    circuitCost n [p] = alphaFactor n * p := by
  simp [circuitCost_cons]

/-- Concatenation law for `circuitCost`. -/
lemma circuitCost_append (n : ℕ) (ps₁ ps₂ : List ℝ) :
    circuitCost n (ps₁ ++ ps₂) = 1 - (1 - circuitCost n ps₁) * (1 - circuitCost n ps₂) := by
  simp only [circuitCost_def, List.map_append, List.prod_append]
  ring

/-- Linear additive CNOT error cost function $\mathrm{Cost}_1(C) = \sum_i p_i$. -/
def sumErrorCost (ps : List ℝ) : ℝ := ps.sum

/-- Definitional expansion of `sumErrorCost`. -/
lemma sumErrorCost_def (ps : List ℝ) : sumErrorCost ps = ps.sum := rfl

/-- Cost of an empty circuit under `sumErrorCost` is $0$. -/
@[simp, grind =]
lemma sumErrorCost_nil : sumErrorCost [] = 0 := rfl

/-- Inductive recurrence for `sumErrorCost` on `p :: ps`. -/
@[simp]
lemma sumErrorCost_cons (p : ℝ) (ps : List ℝ) :
    sumErrorCost (p :: ps) = p + sumErrorCost ps := rfl

/-- Single-gate cost under `sumErrorCost`. -/
lemma sumErrorCost_singleton (p : ℝ) : sumErrorCost [p] = p := by
  simp [sumErrorCost_def]

/-- Additivity of `sumErrorCost` under list concatenation. -/
@[simp]
lemma sumErrorCost_append (ps₁ ps₂ : List ℝ) :
    sumErrorCost (ps₁ ++ ps₂) = sumErrorCost ps₁ + sumErrorCost ps₂ :=
  List.sum_append

/-- Independent gate failure-rate cost function $\mathrm{Cost}_2(C) = 1 - \prod_i (1 - p_i)$. -/
def failureRateCost (ps : List ℝ) : ℝ :=
  1 - (ps.map fun p ↦ 1 - p).prod

/-- Definitional expansion of `failureRateCost`. -/
lemma failureRateCost_def (ps : List ℝ) :
    failureRateCost ps = 1 - (ps.map fun p ↦ 1 - p).prod := rfl

/-- Cost of an empty circuit under `failureRateCost` is $0$. -/
@[simp, grind =]
lemma failureRateCost_nil : failureRateCost [] = 0 := by
  simp [failureRateCost_def]

/-- Inductive recurrence for `failureRateCost` on `p :: ps`. -/
@[simp]
lemma failureRateCost_cons (p : ℝ) (ps : List ℝ) :
    failureRateCost (p :: ps) = 1 - (1 - p) * (1 - failureRateCost ps) := by
  simp only [failureRateCost_def, List.map_cons, List.prod_cons]
  ring

/-- Single-gate cost under `failureRateCost`. -/
lemma failureRateCost_singleton (p : ℝ) : failureRateCost [p] = p := by
  simp [failureRateCost_cons]

/-- At circuit width $n = 2$, `failureRateCost` coincides identically with `circuitCost 2`. -/
theorem failureRateCost_eq_circuitCost_two (ps : List ℝ) :
    failureRateCost ps = circuitCost 2 ps := by
  simp only [failureRateCost_def, circuitCost_def, alphaFactor_two_eq_one, one_mul]

private lemma prod_map_mem_Icc {α : Type*} (l : List α) (f : α → ℝ)
    (hf : ∀ x ∈ l, 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ (l.map f).prod ∧ (l.map f).prod ≤ 1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := hf a List.mem_cons_self
    have ht := ih fun x hx ↦ hf x (List.mem_cons_of_mem a hx)
    simp only [List.map_cons, List.prod_cons]
    refine ⟨mul_nonneg ha.1 ht.1, ?_⟩
    calc f a * (t.map f).prod ≤ 1 * 1 := mul_le_mul ha.2 ht.2 ht.1 zero_le_one
      _ = 1 := one_mul 1

private lemma prod_map_pos_of_pos {α : Type*} (l : List α) (f : α → ℝ)
    (hf : ∀ x ∈ l, 0 < f x) : 0 < (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_pos (hf a List.mem_cons_self) (ih fun x hx ↦ hf x (List.mem_cons_of_mem a hx))

private lemma prod_map_lt_one_of_mem_Ioo {α : Type*} (l : List α) (hne : l ≠ []) (f : α → ℝ)
    (hf : ∀ x ∈ l, 0 < f x ∧ f x < 1) :
    0 < (l.map f).prod ∧ (l.map f).prod < 1 := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    have ha := hf a List.mem_cons_self
    cases t with
    | nil => simpa using ha
    | cons b t' =>
      have ht := ih (List.cons_ne_nil b t') fun x hx ↦ hf x (List.mem_cons_of_mem a hx)
      simp only [List.map_cons, List.prod_cons]
      refine ⟨mul_pos ha.1 ht.1, ?_⟩
      calc f a * ((b :: t').map f).prod < 1 * 1 := mul_lt_mul'' ha.2 ht.2 ha.1.le ht.1.le
        _ = 1 := one_mul 1

private lemma prod_map_lt_prod_map {α : Type*} (l : List α) (hne : l ≠ []) (f g : α → ℝ)
    (hf : ∀ x ∈ l, 0 < f x) (hfg : ∀ x ∈ l, f x < g x) :
    (l.map f).prod < (l.map g).prod := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    have hfa := hf a List.mem_cons_self
    have hfga := hfg a List.mem_cons_self
    cases t with
    | nil => simpa using hfga
    | cons b t' =>
      have hft := prod_map_pos_of_pos (b :: t') f fun x hx ↦ hf x (List.mem_cons_of_mem a hx)
      have ht := ih (List.cons_ne_nil b t')
        (fun x hx ↦ hf x (List.mem_cons_of_mem a hx))
        (fun x hx ↦ hfg x (List.mem_cons_of_mem a hx))
      simp only [List.map_cons, List.prod_cons]
      exact mul_lt_mul'' hfga ht hfa.le hft.le

/-- Nonnegativity of `circuitCost n ps` whenever every gate error rate $p \in ps$ satisfies
$0 \le p \le 1 / \alpha(n)$. -/
theorem circuitCost_nonneg_of_le_inv (n : ℕ) (ps : List ℝ)
    (hps : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1 / alphaFactor n) : 0 ≤ circuitCost n ps := by
  have ha : 0 < alphaFactor n := alphaFactor_pos n
  have hprod := prod_map_mem_Icc ps (fun p ↦ 1 - alphaFactor n * p) fun p hp ↦ by
    obtain ⟨hp0, hp1⟩ := hps p hp
    have hmul0 : 0 ≤ alphaFactor n * p := mul_nonneg ha.le hp0
    have hmul1 : alphaFactor n * p ≤ 1 := (le_div_iff₀' ha).mp hp1
    exact ⟨by linarith, by linarith⟩
  rw [circuitCost_def]
  linarith

/-- Sub-unit upper bound `circuitCost n ps ≤ 1` whenever every gate error rate $p \in ps$
satisfies $0 \le p \le 1 / \alpha(n)$. -/
theorem circuitCost_le_one_of_le_inv (n : ℕ) (ps : List ℝ)
    (hps : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1 / alphaFactor n) : circuitCost n ps ≤ 1 := by
  have ha : 0 < alphaFactor n := alphaFactor_pos n
  have hprod := prod_map_mem_Icc ps (fun p ↦ 1 - alphaFactor n * p) fun p hp ↦ by
    obtain ⟨hp0, hp1⟩ := hps p hp
    have hmul0 : 0 ≤ alphaFactor n * p := mul_nonneg ha.le hp0
    have hmul1 : alphaFactor n * p ≤ 1 := (le_div_iff₀' ha).mp hp1
    exact ⟨by linarith, by linarith⟩
  rw [circuitCost_def]
  linarith

/-- Nonnegativity of `circuitCost n ps` for all $n \in \mathbb{N}$ when all gate error rates
satisfy $0 \le p \le 4/5$. -/
theorem circuitCost_nonneg (n : ℕ) (ps : List ℝ)
    (hps : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 4 / 5) : 0 ≤ circuitCost n ps := by
  have ha : 0 < alphaFactor n := alphaFactor_pos n
  refine circuitCost_nonneg_of_le_inv n ps fun p hp ↦ ?_
  obtain ⟨hp0, hp1⟩ := hps p hp
  exact ⟨hp0, (le_div_iff₀' ha).mpr (alphaFactor_mul_le_one n p hp0 hp1).2⟩

/-- Upper bound `circuitCost n ps ≤ 1` for all $n \in \mathbb{N}$ when all gate error rates
satisfy $0 \le p \le 4/5$. -/
theorem circuitCost_le_one (n : ℕ) (ps : List ℝ)
    (hps : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 4 / 5) : circuitCost n ps ≤ 1 := by
  have ha : 0 < alphaFactor n := alphaFactor_pos n
  refine circuitCost_le_one_of_le_inv n ps fun p hp ↦ ?_
  obtain ⟨hp0, hp1⟩ := hps p hp
  exact ⟨hp0, (le_div_iff₀' ha).mpr (alphaFactor_mul_le_one n p hp0 hp1).2⟩

/-- Strict ordering `failureRateCost ps < circuitCost n ps` for any width $n \ge 3$ and any
nonempty circuit whose gate error rates satisfy $0 < p < 1 / \alpha(n)$. -/
theorem failureRateCost_lt_circuitCost {n : ℕ} (hn : 3 ≤ n) {ps : List ℝ} (hne : ps ≠ [])
    (hps : ∀ p ∈ ps, 0 < p ∧ p < 1 / alphaFactor n) :
    failureRateCost ps < circuitCost n ps := by
  have ha_pos : 0 < alphaFactor n := alphaFactor_pos n
  have ha_gt : 1 < alphaFactor n := alphaFactor_gt_one n hn
  have hprod : (ps.map fun p ↦ 1 - alphaFactor n * p).prod < (ps.map fun p ↦ 1 - p).prod := by
    refine prod_map_lt_prod_map ps hne (fun p ↦ 1 - alphaFactor n * p) (fun p ↦ 1 - p)
      (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    · have hmul : alphaFactor n * p < 1 := (lt_div_iff₀' ha_pos).mp (hps p hp).2
      linarith
    · have hp_pos : 0 < p := (hps p hp).1
      have hlt : p < alphaFactor n * p := lt_mul_of_one_lt_left hp_pos ha_gt
      linarith
  rw [failureRateCost_def, circuitCost_def]
  linarith

private lemma one_sub_prod_lt_sum {xs : List ℝ} (hlen : 2 ≤ xs.length)
    (hxs : ∀ x ∈ xs, 0 < x ∧ x < 1) :
    1 - (xs.map fun x ↦ 1 - x).prod < xs.sum := by
  match xs with
  | [] => simp at hlen
  | [_] => simp at hlen
  | [x, y] =>
    have hx := hxs x List.mem_cons_self
    have hy := hxs y (List.mem_cons_of_mem x List.mem_cons_self)
    have hxy : 0 < x * y := mul_pos hx.1 hy.1
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      List.sum_cons, List.sum_nil, add_zero]
    linarith
  | x :: y :: z :: rest =>
    have hx := hxs x List.mem_cons_self
    have htail_len : 2 ≤ (y :: z :: rest).length := by simp
    have htail_mem : ∀ w ∈ y :: z :: rest, 0 < w ∧ w < 1 :=
      fun w hw ↦ hxs w (List.mem_cons_of_mem x hw)
    have ih := one_sub_prod_lt_sum htail_len htail_mem
    have hprod := prod_map_lt_one_of_mem_Ioo (y :: z :: rest) (List.cons_ne_nil y _)
      (fun w ↦ 1 - w) fun w hw ↦ by
        obtain ⟨hw0, hw1⟩ := htail_mem w hw
        exact ⟨by linarith, by linarith⟩
    set P : ℝ := ((y :: z :: rest).map fun w ↦ 1 - w).prod
    have h1x : 1 - x < 1 := by linarith [hx.1]
    have h1P : 0 < 1 - P := by linarith [hprod.2]
    have hmul : (1 - x) * (1 - P) < 1 - P := mul_lt_of_lt_one_left h1P h1x
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    change 1 - (1 - x) * P < x + (y :: z :: rest).sum
    linarith

/-- Strict subadditivity `circuitCost n ps < alphaFactor n * sumErrorCost ps` for every circuit
with at least $2$ gates whose gate error rates satisfy $0 < p < 1 / \alpha(n)$. -/
theorem circuitCost_lt_alpha_mul_sumErrorCost (n : ℕ) {ps : List ℝ} (hlen : 2 ≤ ps.length)
    (hps : ∀ p ∈ ps, 0 < p ∧ p < 1 / alphaFactor n) :
    circuitCost n ps < alphaFactor n * sumErrorCost ps := by
  have ha : 0 < alphaFactor n := alphaFactor_pos n
  let xs : List ℝ := ps.map fun p ↦ alphaFactor n * p
  have hlen' : 2 ≤ xs.length := by simpa [xs] using hlen
  have hxs : ∀ x ∈ xs, 0 < x ∧ x < 1 := by
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨p, hp, rfl⟩
    obtain ⟨hp0, hp1⟩ := hps p hp
    exact ⟨mul_pos ha hp0, (lt_div_iff₀' ha).mp hp1⟩
  have hineq := one_sub_prod_lt_sum hlen' hxs
  have hprod_eq : (xs.map fun x ↦ 1 - x).prod = (ps.map fun p ↦ 1 - alphaFactor n * p).prod := by
    simp [xs, List.map_map, Function.comp_def]
  have hsum_eq : xs.sum = alphaFactor n * ps.sum := by
    clear hineq hprod_eq hxs hlen' hlen hps
    induction ps with
    | nil => simp [xs]
    | cons p t ih =>
      simp only [xs, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih, mul_add]
  rw [circuitCost_def, sumErrorCost_def, ← hprod_eq, ← hsum_eq]
  exact hineq

/-- Strict monotonicity of `circuitCost` under replacing a single gate of error rate `p₂` by one
of strictly lower error rate `p₁ < p₂`, provided all surrounding gates satisfy
$p < 1 / \alpha(n)$. -/
theorem circuitCost_strictMono_of_edge_replace (n : ℕ) (pre post : List ℝ) {p₁ p₂ : ℝ}
    (hpre : ∀ p ∈ pre, p < 1 / alphaFactor n)
    (hpost : ∀ p ∈ post, p < 1 / alphaFactor n)
    (hp : p₁ < p₂) :
    circuitCost n (pre ++ p₁ :: post) < circuitCost n (pre ++ p₂ :: post) := by
  have ha : 0 < alphaFactor n := alphaFactor_pos n
  let f : ℝ → ℝ := fun p ↦ 1 - alphaFactor n * p
  have hpre_pos : 0 < (pre.map f).prod := prod_map_pos_of_pos pre f fun p hmem ↦ by
    have hmul : alphaFactor n * p < 1 := (lt_div_iff₀' ha).mp (hpre p hmem)
    dsimp only [f]
    linarith
  have hpost_pos : 0 < (post.map f).prod := prod_map_pos_of_pos post f fun p hmem ↦ by
    have hmul : alphaFactor n * p < 1 := (lt_div_iff₀' ha).mp (hpost p hmem)
    dsimp only [f]
    linarith
  have hf_lt : f p₂ < f p₁ := by
    have hmul : alphaFactor n * p₁ < alphaFactor n * p₂ := mul_lt_mul_of_pos_left hp ha
    dsimp only [f]
    linarith
  have hprod_lt :
      ((pre ++ p₂ :: post).map f).prod < ((pre ++ p₁ :: post).map f).prod := by
    simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
    rw [← mul_assoc, ← mul_assoc]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hf_lt hpre_pos) hpost_pos
  rw [circuitCost_def, circuitCost_def]
  exact sub_lt_sub_left hprod_lt 1

/-- No-crossover property for `circuitCost`: two paths `w₀` and `w₁` sharing a bridge edge of
weight `q > 0` cannot simultaneously achieve extensions `w₀ ++ [q]` at least as cheap as `w₁`
and `w₁ ++ [q]` at least as cheap as `w₀`. -/
theorem not_circuitCost_snoc_le_and_le (n : ℕ) (w₀ w₁ : List ℝ) {q : ℝ}
    (hw₀ : ∀ p ∈ w₀, p < 1 / alphaFactor n)
    (hw₁ : ∀ p ∈ w₁, p < 1 / alphaFactor n)
    (hq_pos : 0 < q) :
    ¬ (circuitCost n (w₀ ++ [q]) ≤ circuitCost n w₁ ∧
        circuitCost n (w₁ ++ [q]) ≤ circuitCost n w₀) := by
  rintro ⟨h01, h10⟩
  have ha : 0 < alphaFactor n := alphaFactor_pos n
  let f : ℝ → ℝ := fun p ↦ 1 - alphaFactor n * p
  have hP₀ : 0 < (w₀.map f).prod := prod_map_pos_of_pos w₀ f fun p hp ↦ by
    have hmul : alphaFactor n * p < 1 := (lt_div_iff₀' ha).mp (hw₀ p hp)
    dsimp only [f]
    linarith
  have hP₁ : 0 < (w₁.map f).prod := prod_map_pos_of_pos w₁ f fun p hp ↦ by
    have hmul : alphaFactor n * p < 1 := (lt_div_iff₀' ha).mp (hw₁ p hp)
    dsimp only [f]
    linarith
  have haq : 0 < alphaFactor n * q := mul_pos ha hq_pos
  rw [circuitCost_def, circuitCost_def, List.map_append, List.map_cons, List.map_nil,
    List.prod_append, List.prod_cons, List.prod_nil, mul_one] at h01 h10
  have hP₀_lt : (w₁.map f).prod < (w₀.map f).prod := by
    have hle : (w₁.map f).prod ≤ (w₀.map f).prod * (1 - alphaFactor n * q) := by
      dsimp only [f] at h01 ⊢
      linarith
    have hstrict : (w₀.map f).prod * (1 - alphaFactor n * q) < (w₀.map f).prod := by
      nlinarith
    exact lt_of_le_of_lt hle hstrict
  have hP₁_lt : (w₀.map f).prod < (w₁.map f).prod := by
    have hle : (w₀.map f).prod ≤ (w₁.map f).prod * (1 - alphaFactor n * q) := by
      dsimp only [f] at h10 ⊢
      linarith
    have hstrict : (w₁.map f).prod * (1 - alphaFactor n * q) < (w₁.map f).prod := by
      nlinarith
    exact lt_of_le_of_lt hle hstrict
  exact lt_asymm hP₀_lt hP₁_lt

end CostFunctions

/-! ### 3. Goodness-of-Fit Benchmark Metrics -/

section GoodnessOfFitMetrics

/-- Root Mean Square Error ($\mathrm{RMSE}$) between two real-valued vectors `f, g : Fin N → ℝ`:
$\mathrm{RMSE}(f, g) = \sqrt{\frac{1}{N} \sum_{i=0}^{N-1} (f(i) - g(i))^2}$. -/
noncomputable def rmseMetric (N : ℕ) (f g : Fin N → ℝ) : ℝ :=
  Real.sqrt (((∑ i : Fin N, (f i - g i) ^ 2)) / (N : ℝ))

/-- Definitional expansion of `rmseMetric`. -/
lemma rmseMetric_def (N : ℕ) (f g : Fin N → ℝ) :
    rmseMetric N f g = Real.sqrt (((∑ i : Fin N, (f i - g i) ^ 2)) / (N : ℝ)) := rfl

/-- Nonnegativity of `rmseMetric N f g` for all $N \in \mathbb{N}$. -/
theorem rmseMetric_nonneg (N : ℕ) (f g : Fin N → ℝ) : 0 ≤ rmseMetric N f g :=
  Real.sqrt_nonneg _

/-- Symmetry of `rmseMetric`: `rmseMetric N f g = rmseMetric N g f`. -/
theorem rmseMetric_symm (N : ℕ) (f g : Fin N → ℝ) :
    rmseMetric N f g = rmseMetric N g f := by
  simp only [rmseMetric_def, sub_sq_comm]

/-- Self-distance under `rmseMetric` is zero. -/
@[simp]
theorem rmseMetric_self (N : ℕ) (f : Fin N → ℝ) : rmseMetric N f f = 0 := by
  simp [rmseMetric_def]

/-- Positivity-definiteness of `rmseMetric` for $N \ge 1$: `rmseMetric N f g = 0 ↔ f = g`. -/
theorem rmseMetric_eq_zero_iff {N : ℕ} (hN : 1 ≤ N) (f g : Fin N → ℝ) :
    rmseMetric N f g = 0 ↔ f = g := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsum_nonneg : 0 ≤ ∑ i : Fin N, (f i - g i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg (f i - g i)
  have hdiv_nonneg : 0 ≤ (∑ i : Fin N, (f i - g i) ^ 2) / (N : ℝ) :=
    div_nonneg hsum_nonneg hN_pos.le
  rw [rmseMetric_def, Real.sqrt_eq_zero hdiv_nonneg, div_eq_zero_iff,
    or_iff_left hN_pos.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (f i - g i))]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, sub_eq_zero, funext_iff]

/-- Maximum pointwise distance $d(f, g) = \max_{i \in \mathbb{Z}_N} |f(i) - g(i)|$ for $N \ge 1$. -/
def maxDistanceMetric (N : ℕ) [NeZero N] (f g : Fin N → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ |f i - g i|

/-- Definitional expansion of `maxDistanceMetric`. -/
lemma maxDistanceMetric_def (N : ℕ) [NeZero N] (f g : Fin N → ℝ) :
    maxDistanceMetric N f g = Finset.univ.sup' Finset.univ_nonempty fun i ↦ |f i - g i| := rfl

/-- Pointwise domination: $|f(i) - g(i)| \le d(f, g)$ for every index $i \in \mathrm{Fin}\,N$. -/
theorem abs_sub_le_maxDistanceMetric (N : ℕ) [NeZero N] (f g : Fin N → ℝ) (i : Fin N) :
    |f i - g i| ≤ maxDistanceMetric N f g :=
  Finset.le_sup' (fun j ↦ |f j - g j|) (Finset.mem_univ i)

/-- Nonnegativity of `maxDistanceMetric N f g`. -/
theorem maxDistanceMetric_nonneg (N : ℕ) [NeZero N] (f g : Fin N → ℝ) :
    0 ≤ maxDistanceMetric N f g :=
  (abs_nonneg (f 0 - g 0)).trans (abs_sub_le_maxDistanceMetric N f g 0)

/-- Symmetry of `maxDistanceMetric`: `maxDistanceMetric N f g = maxDistanceMetric N g f`. -/
theorem maxDistanceMetric_symm (N : ℕ) [NeZero N] (f g : Fin N → ℝ) :
    maxDistanceMetric N f g = maxDistanceMetric N g f := by
  simp only [maxDistanceMetric_def, abs_sub_comm]

/-- Self-distance under `maxDistanceMetric` is zero. -/
@[simp]
theorem maxDistanceMetric_self (N : ℕ) [NeZero N] (f : Fin N → ℝ) :
    maxDistanceMetric N f f = 0 := by
  refine le_antisymm ?_ (maxDistanceMetric_nonneg N f f)
  exact Finset.sup'_le _ _ fun i _ ↦ by simp

/-- Positive-definiteness of `maxDistanceMetric`: `maxDistanceMetric N f g = 0 ↔ f = g`. -/
theorem maxDistanceMetric_eq_zero_iff (N : ℕ) [NeZero N] (f g : Fin N → ℝ) :
    maxDistanceMetric N f g = 0 ↔ f = g := by
  constructor
  · intro h
    ext i
    have hle : |f i - g i| ≤ 0 := h ▸ abs_sub_le_maxDistanceMetric N f g i
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
  · rintro rfl
    exact maxDistanceMetric_self N f

/-- Upper bound $\mathrm{RMSE}(f, g) \le d(f, g)$ relating RMSE to maximum distance. -/
theorem rmseMetric_le_maxDistanceMetric (N : ℕ) [NeZero N] (f g : Fin N → ℝ) :
    rmseMetric N f g ≤ maxDistanceMetric N f g := by
  set d : ℝ := maxDistanceMetric N f g
  have hd : 0 ≤ d := maxDistanceMetric_nonneg N f g
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hsum : ∑ i : Fin N, (f i - g i) ^ 2 ≤ (N : ℝ) * d ^ 2 := by
    calc ∑ i : Fin N, (f i - g i) ^ 2
        ≤ ∑ _i : Fin N, d ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le_maxDistanceMetric N f g i) 2
      _ = (N : ℝ) * d ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hdiv : (∑ i : Fin N, (f i - g i) ^ 2) / (N : ℝ) ≤ d ^ 2 := by
    rw [div_le_iff₀ hN_pos]
    linarith
  rw [rmseMetric_def, ← Real.sqrt_sq hd]
  exact Real.sqrt_le_sqrt hdiv

/-- Lower bound $d(f, g) \le \sqrt{N} \, \mathrm{RMSE}(f, g)$ relating maximum distance to RMSE. -/
theorem maxDistanceMetric_le_sqrt_mul_rmseMetric (N : ℕ) [NeZero N] (f g : Fin N → ℝ) :
    maxDistanceMetric N f g ≤ Real.sqrt N * rmseMetric N f g := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hsum_nonneg : 0 ≤ ∑ i : Fin N, (f i - g i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg (f i - g i)
  have hprod_eq : Real.sqrt N * rmseMetric N f g =
      Real.sqrt (∑ i : Fin N, (f i - g i) ^ 2) := by
    rw [rmseMetric_def, ← Real.sqrt_mul (Nat.cast_nonneg N), mul_div_cancel₀ _ hN_pos.ne']
  rw [hprod_eq, maxDistanceMetric_def]
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ ↦ sq_nonneg (f j - g j))
    (Finset.mem_univ i))

end GoodnessOfFitMetrics

/-! ### 4. Topology-Based Larger CNOT Circuit Generator -/

section TopologyGenerator

variable {V : Type*}

/-- The finite set $E_G'$ of oriented edges $(u, v) \in V \times V$ such that
$G.\mathrm{Adj}\,u\,v$. -/
def orientedEdges [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset (V × V) :=
  Finset.univ.filter fun e : V × V ↦ G.Adj e.1 e.2

/-- Definitional expansion of `orientedEdges`. -/
lemma orientedEdges_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    orientedEdges G = Finset.univ.filter (fun e : V × V ↦ G.Adj e.1 e.2) := rfl

/-- Membership characterization for `orientedEdges G`. -/
@[simp, grind =]
lemma mem_orientedEdges [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : V × V) : e ∈ orientedEdges G ↔ G.Adj e.1 e.2 := by
  simp [orientedEdges_def]

/-- Orientation reversal symmetry on `orientedEdges G`. -/
lemma orientedEdges_symm [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (h : (u, v) ∈ orientedEdges G) : (v, u) ∈ orientedEdges G := by
  rw [mem_orientedEdges] at h ⊢
  exact h.symm

/-- Cardinality identity $|E_G'| = 2 |E_G|$: every undirected edge of $G$ gives two opposite
directed edges in `orientedEdges G`. -/
theorem card_orientedEdges_eq_two_mul [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (orientedEdges G).card = 2 * G.edgeFinset.card := by
  classical
  have hcard : (orientedEdges G).card = ∑ u : V, G.degree u := by
    rw [orientedEdges_def, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hsub : G.neighborFinset u = Finset.univ.filter (G.Adj u) := by
      ext v
      simp
    rw [← G.card_neighborFinset_eq_degree, hsub, Finset.card_filter]
  rw [hcard, G.sum_degrees_eq_twice_card_edges]

/-- Predicate characterizing a sequence of directed edges generated by the non-repeating edge
sampler on `G`: every directed edge `(u, v)` in `es` is an edge of `G`, and consecutive directed
edges are distinct (`e_k ≠ e_{k+1}`). -/
def IsTopologyGeneratedWalk (G : SimpleGraph V) (es : List (V × V)) : Prop :=
  (∀ e ∈ es, G.Adj e.1 e.2) ∧ es.IsChain (· ≠ ·)

/-- Definitional expansion of `IsTopologyGeneratedWalk`. -/
lemma isTopologyGeneratedWalk_def (G : SimpleGraph V) (es : List (V × V)) :
    IsTopologyGeneratedWalk G es = ((∀ e ∈ es, G.Adj e.1 e.2) ∧ es.IsChain (· ≠ ·)) := rfl

/-- Characterization of `IsTopologyGeneratedWalk` via indexwise non-repetition. -/
@[simp, grind =]
lemma isTopologyGeneratedWalk_iff (G : SimpleGraph V) (es : List (V × V)) :
    IsTopologyGeneratedWalk G es ↔
      (∀ e ∈ es, G.Adj e.1 e.2) ∧ ∀ (i : ℕ) (hi : i + 1 < es.length), es[i] ≠ es[i + 1] := by
  rw [isTopologyGeneratedWalk_def, List.isChain_iff_getElem]

/-- The empty edge list is a valid topology-generated sequence. -/
lemma isTopologyGeneratedWalk_nil (G : SimpleGraph V) :
    IsTopologyGeneratedWalk G [] :=
  ⟨fun _ h ↦ by simp at h, List.isChain_nil⟩

/-- Any single directed edge of `G` forms a length-1 topology-generated sequence. -/
lemma isTopologyGeneratedWalk_singleton (G : SimpleGraph V) {e : V × V} (he : G.Adj e.1 e.2) :
    IsTopologyGeneratedWalk G [e] :=
  ⟨fun x hx ↦ by simp only [List.mem_singleton] at hx; rw [hx]; exact he,
    List.isChain_singleton e⟩

/-- Prepending a distinct edge `e₁ ≠ e₂` to a topology-generated sequence `e₂ :: es` preserves
`IsTopologyGeneratedWalk`. -/
lemma isTopologyGeneratedWalk_cons_cons (G : SimpleGraph V) {e₁ e₂ : V × V} (es : List (V × V))
    (he₁ : G.Adj e₁.1 e₁.2) (hne : e₁ ≠ e₂) (h : IsTopologyGeneratedWalk G (e₂ :: es)) :
    IsTopologyGeneratedWalk G (e₁ :: e₂ :: es) := by
  refine ⟨fun x hx ↦ ?_, List.isChain_cons_cons.mpr ⟨hne, h.2⟩⟩
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact he₁
  · exact h.1 x hx'

/-- Right-appending a directed edge `e` distinct from the previous edge preserves
`IsTopologyGeneratedWalk`. -/
lemma isTopologyGeneratedWalk_snoc (G : SimpleGraph V) {es : List (V × V)} {e : V × V}
    (hes : IsTopologyGeneratedWalk G es) (he : G.Adj e.1 e.2)
    (hne : ∀ last, es.getLast? = some last → last ≠ e) :
    IsTopologyGeneratedWalk G (es ++ [e]) := by
  induction es with
  | nil => exact isTopologyGeneratedWalk_singleton G he
  | cons a t ih =>
    cases t with
    | nil =>
      exact isTopologyGeneratedWalk_cons_cons G [] (hes.1 a List.mem_cons_self)
        (hne a rfl) (isTopologyGeneratedWalk_singleton G he)
    | cons b rest =>
      have ht : IsTopologyGeneratedWalk G (b :: rest) :=
        ⟨fun x hx ↦ hes.1 x (List.mem_cons_of_mem a hx), (List.isChain_cons_cons.mp hes.2).2⟩
      have hab : a ≠ b := (List.isChain_cons_cons.mp hes.2).1
      have hne' : ∀ last, (b :: rest).getLast? = some last → last ≠ e := by
        intro last hlast
        exact hne last (by simpa using hlast)
      simpa using isTopologyGeneratedWalk_cons_cons G (rest ++ [e])
        (hes.1 a List.mem_cons_self) hab (ih ht hne')

/-- Whenever `G` has at least one edge `G.Adj u₀ v₀`, the topology-based generator can produce a
sequence of any desired length `m : ℕ`. -/
theorem exists_isTopologyGeneratedWalk_of_adj {G : SimpleGraph V} {u₀ v₀ : V}
    (hadj : G.Adj u₀ v₀) (m : ℕ) :
    ∃ es : List (V × V), es.length = m ∧ IsTopologyGeneratedWalk G es := by
  induction m with
  | zero => exact ⟨[], rfl, isTopologyGeneratedWalk_nil G⟩
  | succ m ih =>
    rcases ih with ⟨es, hlen, hes⟩
    rcases es with _ | ⟨e₁, rest⟩
    · exact ⟨[(u₀, v₀)], by simp [hlen], isTopologyGeneratedWalk_singleton G hadj⟩
    · have hne : (v₀, u₀) ≠ (u₀, v₀) := fun h ↦ G.ne_of_adj hadj (Prod.ext_iff.mp h).1.symm
      by_cases he : e₁ = (u₀, v₀)
      · refine ⟨(v₀, u₀) :: e₁ :: rest, by simp [hlen], ?_⟩
        exact isTopologyGeneratedWalk_cons_cons G rest hadj.symm (he ▸ hne) hes
      · refine ⟨(u₀, v₀) :: e₁ :: rest, by simp [hlen], ?_⟩
        exact isTopologyGeneratedWalk_cons_cons G rest hadj (Ne.symm he) hes

/-- Convert a list of directed qubit pairs `(ctrl, target)` into an $n$-qubit `CNOTCircuit n`. -/
def toCNOTCircuit (n : ℕ) (es : List (Fin n × Fin n)) : CNOTCircuit n :=
  es.map fun e ↦ ⟨e.1, e.2⟩

/-- Definitional expansion of `toCNOTCircuit`. -/
lemma toCNOTCircuit_def (n : ℕ) (es : List (Fin n × Fin n)) :
    toCNOTCircuit n es = es.map fun e ↦ ⟨e.1, e.2⟩ := rfl

/-- Conversion of an empty edge list yields the empty CNOT circuit. -/
@[simp]
lemma toCNOTCircuit_nil (n : ℕ) : toCNOTCircuit n [] = [] := rfl

/-- Conversion of `e :: es` prepends gate `⟨e.1, e.2⟩`. -/
@[simp]
lemma toCNOTCircuit_cons (n : ℕ) (e : Fin n × Fin n) (es : List (Fin n × Fin n)) :
    toCNOTCircuit n (e :: es) = ⟨e.1, e.2⟩ :: toCNOTCircuit n es := rfl

/-- Conversion of concatenated edge lists distributes over `++`. -/
@[simp]
lemma toCNOTCircuit_append (n : ℕ) (es₁ es₂ : List (Fin n × Fin n)) :
    toCNOTCircuit n (es₁ ++ es₂) = toCNOTCircuit n es₁ ++ toCNOTCircuit n es₂ :=
  List.map_append

/-- Gate count preservation under `toCNOTCircuit`. -/
@[simp]
lemma length_toCNOTCircuit (n : ℕ) (es : List (Fin n × Fin n)) :
    (toCNOTCircuit n es).length = es.length :=
  List.length_map _

/-- Every topology-generated sequence `es` on `G` converts to a hardware-allowed CNOT circuit. -/
theorem isAllowedCNOTCircuit_toCNOTCircuit {n : ℕ} {G : SimpleGraph (Fin n)}
    {es : List (Fin n × Fin n)} (h : IsTopologyGeneratedWalk G es) :
    IsAllowedCNOTCircuit G (toCNOTCircuit n es) := by
  rw [isAllowedCNOTCircuit_iff]
  intro g hg
  rw [toCNOTCircuit_def, List.mem_map] at hg
  rcases hg with ⟨e, he, rfl⟩
  exact h.1 e he

/-- Every topology-generated sequence `es` on `G` converts to a valid CNOT circuit (distinct
control and target wires on every gate). -/
theorem isValid_toCNOTCircuit {n : ℕ} {G : SimpleGraph (Fin n)}
    {es : List (Fin n × Fin n)} (h : IsTopologyGeneratedWalk G es) :
    CNOTCircuit.IsValid (toCNOTCircuit n es) :=
  (isAllowedCNOTCircuit_toCNOTCircuit h).isValid

/-- Every topology-generated sequence `es` on `G` yields a CNOT circuit whose binary parity
matrix is invertible over $\mathbb{Z}_2$. -/
theorem isUnit_parityMatrix_toCNOTCircuit {n : ℕ} {G : SimpleGraph (Fin n)}
    {es : List (Fin n × Fin n)} (h : IsTopologyGeneratedWalk G es) :
    IsUnit (parityMatrix n (toCNOTCircuit n es)) :=
  isUnit_parityMatrix (isValid_toCNOTCircuit h)

/-- Every topology-generated sequence `es` on `G` yields a CNOT circuit whose binary parity
matrix has determinant $1$ and full rank $n$ over $\mathbb{Z}_2$. -/
theorem det_and_rank_parityMatrix_toCNOTCircuit {n : ℕ} {G : SimpleGraph (Fin n)}
    {es : List (Fin n × Fin n)} (h : IsTopologyGeneratedWalk G es) :
    (parityMatrix n (toCNOTCircuit n es)).det = 1 ∧
      (parityMatrix n (toCNOTCircuit n es)).rank = n :=
  ⟨det_parityMatrix (isValid_toCNOTCircuit h), rank_parityMatrix (isValid_toCNOTCircuit h)⟩

end TopologyGenerator

/-! ### 5. Induced-Subgraph Initial Qubit Map -/

section InducedSubgraphPlacement

variable {V : Type*}

/-- Induced hardware subgraph $G' = (V_{G'}, E_{G'}, \omega_{G'})$ on a finite vertex subset
`S : Finset V`, preserving edge weights from `G`. -/
def inducedHardwareSubgraph (G : HardwareGraph V) (S : Finset V) : HardwareGraph S where
  graph := G.graph.induce (S : Set V)
  weight u v := G.weight u.1 v.1

/-- Definitional expansion of `inducedHardwareSubgraph`. -/
lemma inducedHardwareSubgraph_def (G : HardwareGraph V) (S : Finset V) :
    inducedHardwareSubgraph G S =
      ⟨G.graph.induce (S : Set V), fun u v ↦ G.weight u.1 v.1⟩ := rfl

/-- Adjacency characterization in `inducedHardwareSubgraph G S`. -/
@[simp, grind =]
lemma inducedHardwareSubgraph_adj (G : HardwareGraph V) (S : Finset V) (u v : S) :
    (inducedHardwareSubgraph G S).graph.Adj u v ↔ G.graph.Adj u.1 v.1 := Iff.rfl

/-- Edge-weight evaluation in `inducedHardwareSubgraph G S`. -/
@[simp, grind =]
lemma inducedHardwareSubgraph_weight (G : HardwareGraph V) (S : Finset V) (u v : S) :
    (inducedHardwareSubgraph G S).weight u v = G.weight u.1 v.1 := rfl

/-- If `G` is a valid hardware graph and `S : Finset V` induces a connected subgraph, then
`inducedHardwareSubgraph G S` is a valid hardware graph. -/
theorem inducedHardwareSubgraph_isValid {G : HardwareGraph V}
    (hG : G.IsValid) (S : Finset V) (hconn : (G.graph.induce (S : Set V)).Connected) :
    (inducedHardwareSubgraph G S).IsValid := by
  rw [HardwareGraph.isValid_iff]
  refine ⟨hconn, ?_, ?_, ?_⟩
  · intro u v
    exact hG.weight_symm u.1 v.1
  · intro u v hadj
    exact hG.weight_nonneg hadj
  · intro u v hadj
    exact hG.weight_lt_one hadj

/-- Order-preserving initial qubit placement $\Phi : \mathrm{Fin}\,|S| \hookrightarrow V$
assigning logical qubits $0, 1, \dots, |S|-1$ in strictly increasing order to the physical qubits
of `S ⊆ V` in `G`. -/
def inducedSubgraphMap (_G : HardwareGraph V) [LinearOrder V] (S : Finset V) :
    Fin S.card ↪ V :=
  (S.orderIsoOfFin rfl).toOrderEmbedding.toEmbedding.trans (Function.Embedding.subtype _)

/-- Definitional expansion of `inducedSubgraphMap`. -/
lemma inducedSubgraphMap_def (G : HardwareGraph V) [LinearOrder V] (S : Finset V) :
    inducedSubgraphMap G S =
      (S.orderIsoOfFin rfl).toOrderEmbedding.toEmbedding.trans (Function.Embedding.subtype _) :=
  rfl

/-- Every physical qubit selected by `inducedSubgraphMap G S` belongs to `S`. -/
@[simp]
lemma inducedSubgraphMap_mem (G : HardwareGraph V) [LinearOrder V] (S : Finset V)
    (i : Fin S.card) : inducedSubgraphMap G S i ∈ S :=
  (S.orderIsoOfFin rfl i).2

/-- `inducedSubgraphMap G S` is strictly order-preserving: $i < j \implies \Phi(i) < \Phi(j)$. -/
theorem inducedSubgraphMap_strictMono (G : HardwareGraph V) [LinearOrder V] (S : Finset V) :
    StrictMono (inducedSubgraphMap G S) := by
  intro i j hij
  exact (S.orderIsoOfFin rfl).strictMono hij

/-- Image of `inducedSubgraphMap G S` equals `(S : Set V)`. -/
theorem inducedSubgraphMap_range (G : HardwareGraph V) [LinearOrder V] (S : Finset V) :
    Set.range (inducedSubgraphMap G S) = (S : Set V) := by
  ext v
  simp only [Set.mem_range, Finset.mem_coe]
  constructor
  · rintro ⟨i, rfl⟩
    exact inducedSubgraphMap_mem G S i
  · intro hv
    refine ⟨(S.orderIsoOfFin rfl).symm ⟨v, hv⟩, ?_⟩
    simp [inducedSubgraphMap_def]

/-- The 5-qubit subset `S = {0, 1, 2, 3, 4}` of IBM's fake Nairobi topology (`Fin 7`). -/
def nairobi5QubitSet : Finset (Fin 7) := {0, 1, 2, 3, 4}

/-- Cardinality of `nairobi5QubitSet` is $5$. -/
lemma card_nairobi5QubitSet : nairobi5QubitSet.card = 5 := by decide

/-- Initial 5-qubit placement $\Phi = [0, 1, 2, 3, 4]$ (`Fin 5 ↪ Fin 7`) on
`nairobi5QubitSet` in `ibmNairobi`. -/
noncomputable def nairobi5QubitSubgraphMap : Fin 5 ↪ Fin 7 :=
  (finCongr card_nairobi5QubitSet.symm).toEmbedding.trans
    (inducedSubgraphMap ibmNairobi nairobi5QubitSet)

/-- `nairobi5QubitSubgraphMap` is strictly increasing. -/
theorem nairobi5QubitSubgraphMap_strictMono : StrictMono nairobi5QubitSubgraphMap := by
  intro a b hab
  exact inducedSubgraphMap_strictMono ibmNairobi nairobi5QubitSet hab

/-- Explicit coordinate evaluation of `nairobi5QubitSubgraphMap`: $\Phi(i) = i$ for all
$i \in \mathrm{Fin}\,5$. -/
theorem nairobi5QubitSubgraphMap_apply (i : Fin 5) :
    (nairobi5QubitSubgraphMap i).val = i.val := by
  have hmono : StrictMono nairobi5QubitSubgraphMap := nairobi5QubitSubgraphMap_strictMono
  have h4 : (nairobi5QubitSubgraphMap 4).val ≤ 4 := by
    have hm : nairobi5QubitSubgraphMap 4 ∈ nairobi5QubitSet :=
      inducedSubgraphMap_mem ibmNairobi nairobi5QubitSet _
    simp only [nairobi5QubitSet, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h | h | h <;> simp [h]
  have hlt01 : (nairobi5QubitSubgraphMap 0).val < (nairobi5QubitSubgraphMap 1).val :=
    hmono (by decide)
  have hlt12 : (nairobi5QubitSubgraphMap 1).val < (nairobi5QubitSubgraphMap 2).val :=
    hmono (by decide)
  have hlt23 : (nairobi5QubitSubgraphMap 2).val < (nairobi5QubitSubgraphMap 3).val :=
    hmono (by decide)
  have hlt34 : (nairobi5QubitSubgraphMap 3).val < (nairobi5QubitSubgraphMap 4).val :=
    hmono (by decide)
  fin_cases i <;> simp <;> omega

/-- The induced subgraph of `ibmNairobi` on `{0, 1, 2, 3, 4}` is disconnected because qubit `4`
is adjacent only to qubit `5` in `ibmNairobi`. -/
theorem not_connected_ibmNairobi_induce_01234 :
    ¬ (ibmNairobi.graph.induce (nairobi5QubitSet : Set (Fin 7))).Connected := by
  intro hconn
  have h0_mem : (0 : Fin 7) ∈ (nairobi5QubitSet : Set (Fin 7)) := by decide
  have h4_mem : (4 : Fin 7) ∈ (nairobi5QubitSet : Set (Fin 7)) := by decide
  obtain ⟨w⟩ := hconn ⟨4, h4_mem⟩ ⟨0, h0_mem⟩
  cases w with
  | @cons _ b _ hadj _ =>
    rcases b with ⟨bv, hbv⟩
    have hadj' : ibmNairobi.graph.Adj 4 bv := hadj
    have h40 : ¬ ibmNairobi.graph.Adj 4 0 := by decide
    have h41 : ¬ ibmNairobi.graph.Adj 4 1 := by decide
    have h42 : ¬ ibmNairobi.graph.Adj 4 2 := by decide
    have h43 : ¬ ibmNairobi.graph.Adj 4 3 := by decide
    have h44 : ¬ ibmNairobi.graph.Adj 4 4 := ibmNairobi.graph.loopless.irrefl 4
    have hbv' : bv ∈ nairobi5QubitSet := hbv
    simp only [nairobi5QubitSet, Finset.mem_insert, Finset.mem_singleton] at hbv'
    rcases hbv' with rfl | rfl | rfl | rfl | rfl
    · exact h40 hadj'
    · exact h41 hadj'
    · exact h42 hadj'
    · exact h43 hadj'
    · exact h44 hadj'

/-- Connected 5-qubit subset `{0, 1, 2, 3, 5}` of IBM's fake Nairobi topology (`Fin 7`). -/
def nairobiConnected5QubitSet : Finset (Fin 7) := {0, 1, 2, 3, 5}

/-- Cardinality of `nairobiConnected5QubitSet` is $5$. -/
lemma card_nairobiConnected5QubitSet : nairobiConnected5QubitSet.card = 5 := by decide

/-- Order-preserving initial 5-qubit placement $\Phi = [0, 1, 2, 3, 5]$ into the connected
5-qubit induced subgraph `{0, 1, 2, 3, 5}` of `ibmNairobi`. -/
noncomputable def nairobiConnected5QubitSubgraphMap : Fin 5 ↪ Fin 7 :=
  (finCongr card_nairobiConnected5QubitSet.symm).toEmbedding.trans
    (inducedSubgraphMap ibmNairobi nairobiConnected5QubitSet)

/-- Strict monotonicity of `nairobiConnected5QubitSubgraphMap`. -/
theorem nairobiConnected5QubitSubgraphMap_strictMono :
    StrictMono nairobiConnected5QubitSubgraphMap := by
  intro a b hab
  exact inducedSubgraphMap_strictMono ibmNairobi nairobiConnected5QubitSet hab

/-- The induced subgraph of `ibmNairobi` on `{0, 1, 2, 3, 5}` is connected. -/
theorem connected_ibmNairobi_induce_01235 :
    (ibmNairobi.graph.induce (nairobiConnected5QubitSet : Set (Fin 7))).Connected := by
  let H := ibmNairobi.graph.induce (nairobiConnected5QubitSet : Set (Fin 7))
  have h01 : ibmNairobi.graph.Adj 0 1 := by decide
  have h12 : ibmNairobi.graph.Adj 1 2 := by decide
  have h13 : ibmNairobi.graph.Adj 1 3 := by decide
  have h35 : ibmNairobi.graph.Adj 3 5 := by decide
  have hmem0 : (0 : Fin 7) ∈ (nairobiConnected5QubitSet : Set (Fin 7)) := by decide
  have hmem1 : (1 : Fin 7) ∈ (nairobiConnected5QubitSet : Set (Fin 7)) := by decide
  have hmem2 : (2 : Fin 7) ∈ (nairobiConnected5QubitSet : Set (Fin 7)) := by decide
  have hmem3 : (3 : Fin 7) ∈ (nairobiConnected5QubitSet : Set (Fin 7)) := by decide
  have hmem5 : (5 : Fin 7) ∈ (nairobiConnected5QubitSet : Set (Fin 7)) := by decide
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨1, hmem1⟩, fun ⟨v, hv⟩ ↦ ?_⟩
  have hv' : v ∈ nairobiConnected5QubitSet := hv
  simp only [nairobiConnected5QubitSet, Finset.mem_insert, Finset.mem_singleton] at hv'
  rcases hv' with rfl | rfl | rfl | rfl | rfl
  · exact ⟨Walk.cons (show H.Adj ⟨1, hmem1⟩ ⟨0, hmem0⟩ from h01.symm) .nil⟩
  · exact ⟨.nil⟩
  · exact ⟨Walk.cons (show H.Adj ⟨1, hmem1⟩ ⟨2, hmem2⟩ from h12) .nil⟩
  · exact ⟨Walk.cons (show H.Adj ⟨1, hmem1⟩ ⟨3, hmem3⟩ from h13) .nil⟩
  · exact ⟨Walk.cons (show H.Adj ⟨1, hmem1⟩ ⟨3, hmem3⟩ from h13)
      (Walk.cons (show H.Adj ⟨3, hmem3⟩ ⟨5, hmem5⟩ from h35) .nil)⟩

/-- `inducedHardwareSubgraph ibmNairobi nairobiConnected5QubitSet` is a valid 5-qubit hardware
graph. -/
theorem inducedHardwareSubgraph_ibmNairobi_01235_isValid :
    (inducedHardwareSubgraph ibmNairobi nairobiConnected5QubitSet).IsValid :=
  inducedHardwareSubgraph_isValid ibmNairobi_isValid nairobiConnected5QubitSet
    connected_ibmNairobi_induce_01235

/-- Witness for the 5-qubit Nairobi induced-subgraph erratum: `{0, 1, 2, 3, 4}` is disconnected
in `ibmNairobi`, whereas `{0, 1, 2, 3, 5}` is connected. -/
theorem erratum_nairobi_5qubit_induced_subgraph :
    ¬ (ibmNairobi.graph.induce (nairobi5QubitSet : Set (Fin 7))).Connected ∧
      (ibmNairobi.graph.induce (nairobiConnected5QubitSet : Set (Fin 7))).Connected :=
  ⟨not_connected_ibmNairobi_induce_01234, connected_ibmNairobi_induce_01235⟩

/-- Any topology-generated edge sequence `es` on the induced pullback graph of `G` along
`inducedSubgraphMap G S` yields a valid `S.card`-qubit CNOT circuit whose gates map to edges of
`G` and whose binary parity matrix is invertible over $\mathbb{Z}_2$. -/
theorem toCNOTCircuit_induced_valid_and_invertible (G : HardwareGraph V) [LinearOrder V]
    (S : Finset V) {es : List (Fin S.card × Fin S.card)}
    (hes : IsTopologyGeneratedWalk (G.graph.comap (inducedSubgraphMap G S)) es) :
    CNOTCircuit.IsValid (toCNOTCircuit S.card es) ∧
      (∀ g ∈ toCNOTCircuit S.card es,
        G.graph.Adj (inducedSubgraphMap G S g.ctrl) (inducedSubgraphMap G S g.target)) ∧
      IsUnit (parityMatrix S.card (toCNOTCircuit S.card es)) := by
  have hvalid : CNOTCircuit.IsValid (toCNOTCircuit S.card es) := isValid_toCNOTCircuit hes
  refine ⟨hvalid, ?_, isUnit_parityMatrix hvalid⟩
  intro g hg
  exact isAllowedCNOTCircuit_iff.mp (isAllowedCNOTCircuit_toCNOTCircuit hes) g hg

end InducedSubgraphPlacement

/-! ### 6. Backend Error-Bound Theorems on Nairobi, Guadalupe, and Cairo -/

section BackendVerification

variable {V : Type*}

/-- For any hardware graph `G` with positive edge weights bounded above by `1 / 10` and any circuit
width `n ≥ 2`, every edge `e` of `G` satisfies
`alphaFactor n * G.weight e.1 e.2 < 1 / 5 < 1` and `0 < G.weight e.1 e.2 < 1 / alphaFactor n`. -/
theorem hardwareGraph_edge_weight_bounds (G : HardwareGraph V)
    (hG : G.HasBoundedPositiveWeights (1 / 10)) {n : ℕ} (hn : 2 ≤ n)
    (e : V × V) (he : G.graph.Adj e.1 e.2) :
    (alphaFactor n * G.weight e.1 e.2 < 1 / 5 ∧ (1 / 5 : ℝ) < 1) ∧
      (0 < G.weight e.1 e.2 ∧ G.weight e.1 e.2 < 1 / alphaFactor n) := by
  have ha_ge : 1 ≤ alphaFactor n := alphaFactor_ge_one n hn
  have ha_pos : 0 < alphaFactor n := lt_of_lt_of_le zero_lt_one ha_ge
  have ha_lt : alphaFactor n < 5 / 4 := alphaFactor_lt_five_fourths n
  have hw_pos : 0 < G.weight e.1 e.2 := hG.pos he
  have hw_le : G.weight e.1 e.2 ≤ 1 / 10 := hG.le he
  have hprod_lt : alphaFactor n * G.weight e.1 e.2 < 1 / 5 := by
    calc alphaFactor n * G.weight e.1 e.2
        ≤ alphaFactor n * (1 / 10) := mul_le_mul_of_nonneg_left hw_le ha_pos.le
      _ < (5 / 4) * (1 / 10) := mul_lt_mul_of_pos_right ha_lt (by norm_num)
      _ < 1 / 5 := by norm_num
  have hprod_lt_one : alphaFactor n * G.weight e.1 e.2 < 1 := by linarith
  exact ⟨⟨hprod_lt, by norm_num⟩, ⟨hw_pos, (lt_div_iff₀' ha_pos).mpr hprod_lt_one⟩⟩

/-- For any hardware graph `G` with positive edge weights bounded above by `1 / 10`, any circuit
width `n ≥ 2`, and any edge sequence `es` in `G`, `circuitCost` lies in `[0, 1]`. -/
theorem hardwareGraph_circuitCost_bounds (G : HardwareGraph V)
    (hG : G.HasBoundedPositiveWeights (1 / 10)) {n : ℕ} (hn : 2 ≤ n)
    (es : List (V × V)) (hes : ∀ e ∈ es, G.graph.Adj e.1 e.2) :
    0 ≤ circuitCost n (es.map fun e ↦ G.weight e.1 e.2) ∧
      circuitCost n (es.map fun e ↦ G.weight e.1 e.2) ≤ 1 := by
  have hmem : ∀ p ∈ es.map (fun e ↦ G.weight e.1 e.2), 0 ≤ p ∧ p ≤ 4 / 5 := by
    intro p hp
    rw [List.mem_map] at hp
    rcases hp with ⟨e, he, rfl⟩
    have hb := (hardwareGraph_edge_weight_bounds G hG hn e (hes e he)).2
    have hle : G.weight e.1 e.2 ≤ 1 / 10 := hG.le (hes e he)
    exact ⟨hb.1.le, by linarith⟩
  exact ⟨circuitCost_nonneg n _ hmem, circuitCost_le_one n _ hmem⟩

/-- Unconditional no-crossover property on any hardware graph `G` with positive weights bounded by
`1 / 10` across all circuit widths `n ≥ 2`. -/
theorem hardwareGraph_no_crossover (G : HardwareGraph V)
    (hG : G.HasBoundedPositiveWeights (1 / 10)) {n : ℕ} (hn : 2 ≤ n)
    (w₀ w₁ : List (V × V)) (hw₀ : ∀ e ∈ w₀, G.graph.Adj e.1 e.2)
    (hw₁ : ∀ e ∈ w₁, G.graph.Adj e.1 e.2) (e : V × V) (he : G.graph.Adj e.1 e.2) :
    ¬ (circuitCost n ((w₀ ++ [e]).map fun x ↦ G.weight x.1 x.2) ≤
          circuitCost n (w₁.map fun x ↦ G.weight x.1 x.2) ∧
        circuitCost n ((w₁ ++ [e]).map fun x ↦ G.weight x.1 x.2) ≤
          circuitCost n (w₀.map fun x ↦ G.weight x.1 x.2)) := by
  have hb := (hardwareGraph_edge_weight_bounds G hG hn e he).2
  have hbw₀ : ∀ p ∈ w₀.map (fun x ↦ G.weight x.1 x.2), p < 1 / alphaFactor n := by
    intro p hp
    rw [List.mem_map] at hp
    rcases hp with ⟨x, hx, rfl⟩
    exact (hardwareGraph_edge_weight_bounds G hG hn x (hw₀ x hx)).2.2
  have hbw₁ : ∀ p ∈ w₁.map (fun x ↦ G.weight x.1 x.2), p < 1 / alphaFactor n := by
    intro p hp
    rw [List.mem_map] at hp
    rcases hp with ⟨x, hx, rfl⟩
    exact (hardwareGraph_edge_weight_bounds G hG hn x (hw₁ x hx)).2.2
  simpa only [List.map_append, List.map_cons, List.map_nil] using
    not_circuitCost_snoc_le_and_le n
      (w₀.map fun x ↦ G.weight x.1 x.2) (w₁.map fun x ↦ G.weight x.1 x.2)
      hbw₀ hbw₁ hb.1

/-- Backend verification theorem for IBM's fake Nairobi (`Fin 7`) topology: for every circuit
width `n ≥ 2` and every edge `e` of `ibmNairobi`,
`alphaFactor n * ibmNairobi.weight e.1 e.2 < 1 / 5` (`1 / 5 < 1`) and
`0 < ibmNairobi.weight e.1 e.2 < 1 / alphaFactor n`. -/
theorem ibmNairobi_edge_weight_bounds {n : ℕ} (hn : 2 ≤ n) (e : Fin 7 × Fin 7)
    (he : ibmNairobi.graph.Adj e.1 e.2) :
    (alphaFactor n * ibmNairobi.weight e.1 e.2 < 1 / 5 ∧ (1 / 5 : ℝ) < 1) ∧
      (0 < ibmNairobi.weight e.1 e.2 ∧ ibmNairobi.weight e.1 e.2 < 1 / alphaFactor n) :=
  hardwareGraph_edge_weight_bounds ibmNairobi ibmNairobi_weights_bounded hn e he

/-- Unconditional `[0, 1]` circuit cost bounds on `ibmNairobi` for all circuit widths `n ≥ 2`. -/
theorem ibmNairobi_circuitCost_bounds {n : ℕ} (hn : 2 ≤ n) (es : List (Fin 7 × Fin 7))
    (hes : ∀ e ∈ es, ibmNairobi.graph.Adj e.1 e.2) :
    0 ≤ circuitCost n (es.map fun e ↦ ibmNairobi.weight e.1 e.2) ∧
      circuitCost n (es.map fun e ↦ ibmNairobi.weight e.1 e.2) ≤ 1 :=
  hardwareGraph_circuitCost_bounds ibmNairobi ibmNairobi_weights_bounded hn es hes

/-- Unconditional no-crossover guarantee on `ibmNairobi` for all circuit widths `n ≥ 2`. -/
theorem ibmNairobi_no_crossover {n : ℕ} (hn : 2 ≤ n) (w₀ w₁ : List (Fin 7 × Fin 7))
    (hw₀ : ∀ e ∈ w₀, ibmNairobi.graph.Adj e.1 e.2)
    (hw₁ : ∀ e ∈ w₁, ibmNairobi.graph.Adj e.1 e.2)
    (e : Fin 7 × Fin 7) (he : ibmNairobi.graph.Adj e.1 e.2) :
    ¬ (circuitCost n ((w₀ ++ [e]).map fun x ↦ ibmNairobi.weight x.1 x.2) ≤
          circuitCost n (w₁.map fun x ↦ ibmNairobi.weight x.1 x.2) ∧
        circuitCost n ((w₁ ++ [e]).map fun x ↦ ibmNairobi.weight x.1 x.2) ≤
          circuitCost n (w₀.map fun x ↦ ibmNairobi.weight x.1 x.2)) :=
  hardwareGraph_no_crossover ibmNairobi ibmNairobi_weights_bounded hn w₀ w₁ hw₀ hw₁ e he

/-- Backend verification theorem for IBM's fake Guadalupe (`Fin 16`) topology: for every circuit
width `n ≥ 2` and every edge `e` of `ibmGuadalupe`,
`alphaFactor n * ibmGuadalupe.weight e.1 e.2 < 1 / 5` (`1 / 5 < 1`) and
`0 < ibmGuadalupe.weight e.1 e.2 < 1 / alphaFactor n`. -/
theorem ibmGuadalupe_edge_weight_bounds {n : ℕ} (hn : 2 ≤ n) (e : Fin 16 × Fin 16)
    (he : ibmGuadalupe.graph.Adj e.1 e.2) :
    (alphaFactor n * ibmGuadalupe.weight e.1 e.2 < 1 / 5 ∧ (1 / 5 : ℝ) < 1) ∧
      (0 < ibmGuadalupe.weight e.1 e.2 ∧ ibmGuadalupe.weight e.1 e.2 < 1 / alphaFactor n) :=
  hardwareGraph_edge_weight_bounds ibmGuadalupe ibmGuadalupe_weights_bounded hn e he

/-- Unconditional `[0, 1]` circuit cost bounds on `ibmGuadalupe` for all circuit widths
`n ≥ 2`. -/
theorem ibmGuadalupe_circuitCost_bounds {n : ℕ} (hn : 2 ≤ n) (es : List (Fin 16 × Fin 16))
    (hes : ∀ e ∈ es, ibmGuadalupe.graph.Adj e.1 e.2) :
    0 ≤ circuitCost n (es.map fun e ↦ ibmGuadalupe.weight e.1 e.2) ∧
      circuitCost n (es.map fun e ↦ ibmGuadalupe.weight e.1 e.2) ≤ 1 :=
  hardwareGraph_circuitCost_bounds ibmGuadalupe ibmGuadalupe_weights_bounded hn es hes

/-- Unconditional no-crossover guarantee on `ibmGuadalupe` for all circuit widths `n ≥ 2`. -/
theorem ibmGuadalupe_no_crossover {n : ℕ} (hn : 2 ≤ n) (w₀ w₁ : List (Fin 16 × Fin 16))
    (hw₀ : ∀ e ∈ w₀, ibmGuadalupe.graph.Adj e.1 e.2)
    (hw₁ : ∀ e ∈ w₁, ibmGuadalupe.graph.Adj e.1 e.2)
    (e : Fin 16 × Fin 16) (he : ibmGuadalupe.graph.Adj e.1 e.2) :
    ¬ (circuitCost n ((w₀ ++ [e]).map fun x ↦ ibmGuadalupe.weight x.1 x.2) ≤
          circuitCost n (w₁.map fun x ↦ ibmGuadalupe.weight x.1 x.2) ∧
        circuitCost n ((w₁ ++ [e]).map fun x ↦ ibmGuadalupe.weight x.1 x.2) ≤
          circuitCost n (w₀.map fun x ↦ ibmGuadalupe.weight x.1 x.2)) :=
  hardwareGraph_no_crossover ibmGuadalupe ibmGuadalupe_weights_bounded hn w₀ w₁ hw₀ hw₁ e he

/-- Backend verification theorem for IBM's fake Cairo (`Fin 27`) topology: for every circuit width
`n ≥ 2` and every edge `e` of `ibmCairo`, `alphaFactor n * ibmCairo.weight e.1 e.2 < 1 / 5`
(`1 / 5 < 1`) and `0 < ibmCairo.weight e.1 e.2 < 1 / alphaFactor n`. -/
theorem ibmCairo_edge_weight_bounds {n : ℕ} (hn : 2 ≤ n) (e : Fin 27 × Fin 27)
    (he : ibmCairo.graph.Adj e.1 e.2) :
    (alphaFactor n * ibmCairo.weight e.1 e.2 < 1 / 5 ∧ (1 / 5 : ℝ) < 1) ∧
      (0 < ibmCairo.weight e.1 e.2 ∧ ibmCairo.weight e.1 e.2 < 1 / alphaFactor n) :=
  hardwareGraph_edge_weight_bounds ibmCairo ibmCairo_weights_bounded hn e he

/-- Unconditional `[0, 1]` circuit cost bounds on `ibmCairo` for all circuit widths `n ≥ 2`. -/
theorem ibmCairo_circuitCost_bounds {n : ℕ} (hn : 2 ≤ n) (es : List (Fin 27 × Fin 27))
    (hes : ∀ e ∈ es, ibmCairo.graph.Adj e.1 e.2) :
    0 ≤ circuitCost n (es.map fun e ↦ ibmCairo.weight e.1 e.2) ∧
      circuitCost n (es.map fun e ↦ ibmCairo.weight e.1 e.2) ≤ 1 :=
  hardwareGraph_circuitCost_bounds ibmCairo ibmCairo_weights_bounded hn es hes

/-- Unconditional no-crossover guarantee on `ibmCairo` for all circuit widths `n ≥ 2`. -/
theorem ibmCairo_no_crossover {n : ℕ} (hn : 2 ≤ n) (w₀ w₁ : List (Fin 27 × Fin 27))
    (hw₀ : ∀ e ∈ w₀, ibmCairo.graph.Adj e.1 e.2)
    (hw₁ : ∀ e ∈ w₁, ibmCairo.graph.Adj e.1 e.2)
    (e : Fin 27 × Fin 27) (he : ibmCairo.graph.Adj e.1 e.2) :
    ¬ (circuitCost n ((w₀ ++ [e]).map fun x ↦ ibmCairo.weight x.1 x.2) ≤
          circuitCost n (w₁.map fun x ↦ ibmCairo.weight x.1 x.2) ∧
        circuitCost n ((w₁ ++ [e]).map fun x ↦ ibmCairo.weight x.1 x.2) ≤
          circuitCost n (w₀.map fun x ↦ ibmCairo.weight x.1 x.2)) :=
  hardwareGraph_no_crossover ibmCairo ibmCairo_weights_bounded hn w₀ w₁ hw₀ hw₁ e he

/-- Concrete 5-qubit Nairobi benchmark cost evaluation on coupling `(0, 1)`: at width $n = 5$,
$\alpha(5) = 40 / 33$, so the single-gate cost equals `(40 / 33) * 0.00777`. -/
theorem ibmNairobi_5qubit_gate_0_1_cost :
    circuitCost 5 [ibmNairobi.weight 0 1] = (40 / 33 : ℝ) * 0.00777 := by
  have h5 : alphaFactor 5 = 40 / 33 := by
    rw [alphaFactor_eq_div]
    norm_num
  rw [circuitCost_singleton, h5, ibmNairobi_weight_0_1]

/-- Concrete 5-qubit Guadalupe benchmark cost evaluation on coupling `(10, 12)`: at width $n = 5$,
the single-gate cost equals `(40 / 33) * 0.019895`. -/
theorem ibmGuadalupe_5qubit_gate_10_12_cost :
    circuitCost 5 [ibmGuadalupe.weight 10 12] = (40 / 33 : ℝ) * 0.019895 := by
  have h5 : alphaFactor 5 = 40 / 33 := by
    rw [alphaFactor_eq_div]
    norm_num
  rw [circuitCost_singleton, h5, ibmGuadalupe_weight_10_12]

/-- Concrete 5-qubit Cairo benchmark cost evaluation on coupling `(8, 11)`: at width $n = 5$,
the single-gate cost equals `(40 / 33) * 0.053568`. -/
theorem ibmCairo_5qubit_gate_8_11_cost :
    circuitCost 5 [ibmCairo.weight 8 11] = (40 / 33 : ℝ) * 0.053568 := by
  have h5 : alphaFactor 5 = 40 / 33 := by
    rw [alphaFactor_eq_div]
    norm_num
  rw [circuitCost_singleton, h5, ibmCairo_weight_8_11]

end BackendVerification

end Papers.arxiv_2405_19891
