module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihao Xu, Wenjie Shang, Seongmin Kim,
   Alexandria Bobbitt, Eungkyu Lee, Tengfei Luo, "Quantum-Inspired Genetic Algorithm for
   Designing Planar Multilayer Photonic Structure", arXiv:2405.05982,
   https://arxiv.org/abs/2405.05982. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Finset.Basic
public import Papers.arxiv_2405_05982.PhotonicFOM
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random Forest Ensemble Averaging, Active Learning Accounting, and Optimization Parameters

Formalizes the surrogate-model ensemble properties, active-learning dataset update invariant,
and computational-cost formulas of Xu–Shang–Kim–Bobbitt–Lee–Luo, *Quantum-Inspired Genetic
Algorithm for Designing Planar Multilayer Photonic Structure* (`arXiv:2405.05982`):

- **Random Forest ensemble averaging** (Methods, `paper.md:201–208, 271`): exact Krogh–Vedelsby
  ambiguity decomposition showing the ensemble squared error equals the mean individual-tree
  squared error minus ensemble variance, strict MSE improvement whenever trees disagree, RMSE
  comparison, and a counterexample clarifying the prose claim that ensemble averaging outperforms
  *every* individual tree (it improves on the *average* tree error, not necessarily the single
  best tree).
- **Active learning training-set growth** (Methods, `paper.md:169, 275–277`): exact `+1`
  dataset growth per iteration under the duplicate-fallback diversification rule, total TMM
  evaluation accounting, and comparison against `4^N` exhaustive search for `N = 6`.
- **Supplementary Table 1** (`paper.md:383–403`): exact RF fitness evaluation formula
  `generations * iterations * popSize` verified across all seven layer counts `N ∈ {6, …, 20}`.

## Main definitions

- `rfEnsembleAvg`, `datasetMSE`, `datasetRMSE`: Random Forest ensemble predictor and MSE/RMSE.
- `activeLearningStep`, `activeLearningTrace`: active-learning dataset update with unseen
  fallback diversification.
- `OptHyperparams`, `rfTotalEvaluations`: optimization parameter bundle and total RF evaluation
  count (Supplementary Table 1).

## Main results

- `rfEnsembleAvg_ambiguity_decomp`, `rfEnsembleAvg_sq_err_le_avg`,
  `rfEnsembleAvg_sq_err_lt_avg_of_disagree`, `rfEnsembleAvg_mse_le_avg`: Krogh–Vedelsby
  decomposition and ensemble MSE/RMSE bounds.
- `rfEnsembleAvg_not_always_lt_every_tree`: counterexample clarifying `paper.md:271`.
- `card_activeLearningStep`, `card_activeLearningTrace`: exact training-set growth invariant.
- `suppTable1_verified`: verification of all seven rows of Supplementary Table 1.
-/

public section

namespace Papers.arxiv_2405_05982

open Finset

/-! ### Random Forest ensemble averaging and MSE/RMSE (Methods, `paper.md:201, 271`) -/

/-- Random Forest ensemble regression prediction: arithmetic mean of the predictions of the
decision trees indexed by `s` (`paper.md:271`). -/
noncomputable def rfEnsembleAvg {ι X : Type*} (s : Finset ι) (pred : ι → X → ℝ) (x : X) : ℝ :=
  (∑ m ∈ s, pred m x) / (s.card : ℝ)

/-- Mean squared error (MSE) of a surrogate predictor `f` against ground truth `target` over a
finite test set `D`. -/
noncomputable def datasetMSE {X : Type*} (f target : X → ℝ) (D : Finset X) : ℝ :=
  (∑ x ∈ D, (f x - target x) ^ 2) / (D.card : ℝ)

/-- Root mean squared error (RMSE) of a surrogate predictor `f` against `target` over a finite
test set `D` (`paper.md:201–208`). -/
noncomputable def datasetRMSE {X : Type*} (f target : X → ℝ) (D : Finset X) : ℝ :=
  Real.sqrt (datasetMSE f target D)

/-- Dataset MSE is always non-negative. -/
theorem datasetMSE_nonneg {X : Type*} (f target : X → ℝ) (D : Finset X) :
    0 ≤ datasetMSE f target D := by
  unfold datasetMSE
  have hnum : 0 ≤ ∑ x ∈ D, (f x - target x) ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  positivity

/-- Dataset RMSE is always non-negative. -/
theorem datasetRMSE_nonneg {X : Type*} (f target : X → ℝ) (D : Finset X) :
    0 ≤ datasetRMSE f target D :=
  Real.sqrt_nonneg _

/-- **Krogh–Vedelsby Ambiguity Decomposition** for Random Forest averaging: the squared error
of the ensemble average equals the average squared error of individual trees minus the ensemble
variance around the mean prediction. -/
theorem rfEnsembleAvg_ambiguity_decomp {ι X : Type*} {s : Finset ι} (hs : s.Nonempty)
    (pred : ι → X → ℝ) (x : X) (y : ℝ) :
    (rfEnsembleAvg s pred x - y) ^ 2 =
      (∑ m ∈ s, (pred m x - y) ^ 2) / (s.card : ℝ) -
        (∑ m ∈ s, (pred m x - rfEnsembleAvg s pred x) ^ 2) / (s.card : ℝ) := by
  set avg := rfEnsembleAvg s pred x
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hcard_ne : (s.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have hsum_avg : ∑ m ∈ s, pred m x = (s.card : ℝ) * avg := by
    have : avg = (∑ m ∈ s, pred m x) / (s.card : ℝ) := rfl
    rw [this, mul_div_cancel₀ _ hcard_ne]
  have hzero : ∑ m ∈ s, (pred m x - avg) = 0 := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hsum_avg, sub_self]
  have hexpand : ∑ m ∈ s, (pred m x - y) ^ 2 =
      ∑ m ∈ s, (pred m x - avg) ^ 2 + (s.card : ℝ) * (avg - y) ^ 2 := by
    have hpt : ∀ m ∈ s, (pred m x - y) ^ 2 =
        (pred m x - avg) ^ 2 + 2 * (avg - y) * (pred m x - avg) + (avg - y) ^ 2 := by
      intro m _; ring
    calc
      ∑ m ∈ s, (pred m x - y) ^ 2
        = ∑ m ∈ s, ((pred m x - avg) ^ 2 + 2 * (avg - y) * (pred m x - avg) + (avg - y) ^ 2) :=
          sum_congr rfl hpt
      _ = ∑ m ∈ s, (pred m x - avg) ^ 2 +
            2 * (avg - y) * (∑ m ∈ s, (pred m x - avg)) + ∑ _m ∈ s, (avg - y) ^ 2 := by
          rw [sum_add_distrib, sum_add_distrib, ← mul_sum]
      _ = ∑ m ∈ s, (pred m x - avg) ^ 2 + (s.card : ℝ) * (avg - y) ^ 2 := by
          rw [hzero, mul_zero, add_zero, sum_const, nsmul_eq_mul]
  rw [← sub_div, hexpand, add_sub_cancel_left, mul_div_cancel_left₀ _ hcard_ne]

/-- The pointwise squared error of the Random Forest ensemble average never exceeds the average
squared error of its individual trees (`paper.md:271`). -/
theorem rfEnsembleAvg_sq_err_le_avg {ι X : Type*} {s : Finset ι} (hs : s.Nonempty)
    (pred : ι → X → ℝ) (x : X) (y : ℝ) :
    (rfEnsembleAvg s pred x - y) ^ 2 ≤ (∑ m ∈ s, (pred m x - y) ^ 2) / (s.card : ℝ) := by
  rw [rfEnsembleAvg_ambiguity_decomp hs pred x y]
  have hvar : 0 ≤ (∑ m ∈ s, (pred m x - rfEnsembleAvg s pred x) ^ 2) / (s.card : ℝ) := by
    have hsum : 0 ≤ ∑ m ∈ s, (pred m x - rfEnsembleAvg s pred x) ^ 2 :=
      sum_nonneg fun _ _ ↦ sq_nonneg _
    positivity
  linarith

/-- Strict ensemble improvement: whenever two trees in the Random Forest produce distinct
predictions at `x`, the ensemble squared error is strictly smaller than the average individual
tree squared error. -/
theorem rfEnsembleAvg_sq_err_lt_avg_of_disagree {ι X : Type*} {s : Finset ι} (hs : s.Nonempty)
    (pred : ι → X → ℝ) (x : X) (y : ℝ)
    {m₁ m₂ : ι} (hm₁ : m₁ ∈ s) (hm₂ : m₂ ∈ s) (hne : pred m₁ x ≠ pred m₂ x) :
    (rfEnsembleAvg s pred x - y) ^ 2 < (∑ m ∈ s, (pred m x - y) ^ 2) / (s.card : ℝ) := by
  rw [rfEnsembleAvg_ambiguity_decomp hs pred x y]
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hex : ∃ m ∈ s, pred m x ≠ rfEnsembleAvg s pred x := by
    by_cases h1 : pred m₁ x = rfEnsembleAvg s pred x
    · exact ⟨m₂, hm₂, fun h2 ↦ hne (h1.trans h2.symm)⟩
    · exact ⟨m₁, hm₁, h1⟩
  rcases hex with ⟨m, hm, hne_avg⟩
  have hterm_pos : 0 < (pred m x - rfEnsembleAvg s pred x) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr hne_avg)
  have hsum_pos : 0 < ∑ k ∈ s, (pred k x - rfEnsembleAvg s pred x) ^ 2 :=
    lt_of_lt_of_le hterm_pos
      (single_le_sum (f := fun k ↦ (pred k x - rfEnsembleAvg s pred x) ^ 2)
        (fun _ _ ↦ sq_nonneg _) hm)
  have hvar_pos : 0 < (∑ k ∈ s, (pred k x - rfEnsembleAvg s pred x) ^ 2) / (s.card : ℝ) :=
    div_pos hsum_pos hcard_pos
  linarith

/-- Dataset-level MSE bound: the Random Forest ensemble's test-set MSE is at most the average
test-set MSE of its constituent trees. -/
theorem rfEnsembleAvg_mse_le_avg {ι X : Type*} {s : Finset ι} (hs : s.Nonempty)
    (pred : ι → X → ℝ) (target : X → ℝ) (D : Finset X) :
    datasetMSE (rfEnsembleAvg s pred) target D ≤
      (∑ m ∈ s, datasetMSE (pred m) target D) / (s.card : ℝ) := by
  unfold datasetMSE
  have hsum_le : ∑ x ∈ D, (rfEnsembleAvg s pred x - target x) ^ 2 ≤
      ∑ x ∈ D, (∑ m ∈ s, (pred m x - target x) ^ 2) / (s.card : ℝ) :=
    sum_le_sum fun x _ ↦ rfEnsembleAvg_sq_err_le_avg hs pred x (target x)
  have hswap :
      (∑ x ∈ D, (∑ m ∈ s, (pred m x - target x) ^ 2) / (s.card : ℝ)) / (D.card : ℝ) =
      (∑ m ∈ s, (∑ x ∈ D, (pred m x - target x) ^ 2) / (D.card : ℝ)) / (s.card : ℝ) := by
    rw [← sum_div, ← sum_div, div_div, div_div, mul_comm (s.card : ℝ) (D.card : ℝ), sum_comm]
  calc
    (∑ x ∈ D, (rfEnsembleAvg s pred x - target x) ^ 2) / (D.card : ℝ)
      ≤ (∑ x ∈ D, (∑ m ∈ s, (pred m x - target x) ^ 2) / (s.card : ℝ)) / (D.card : ℝ) :=
        div_le_div_of_nonneg_right hsum_le (Nat.cast_nonneg D.card)
    _ = (∑ m ∈ s, (∑ x ∈ D, (pred m x - target x) ^ 2) / (D.card : ℝ)) / (s.card : ℝ) :=
        hswap

/-- Dataset-level RMSE bound: the Random Forest ensemble's test-set RMSE is at most the
root-mean-square of the individual trees' test-set MSEs. -/
theorem rfEnsembleAvg_rmse_le_sqrt_avg_mse {ι X : Type*} {s : Finset ι} (hs : s.Nonempty)
    (pred : ι → X → ℝ) (target : X → ℝ) (D : Finset X) :
    datasetRMSE (rfEnsembleAvg s pred) target D ≤
      Real.sqrt ((∑ m ∈ s, datasetMSE (pred m) target D) / (s.card : ℝ)) :=
  Real.sqrt_le_sqrt (rfEnsembleAvg_mse_le_avg hs pred target D)

/-- **Formalization Note (Methods: Random Forest prose, `paper.md:271`)**:
While `rfEnsembleAvg_sq_err_lt_avg_of_disagree` proves that ensemble averaging strictly improves
on the *average* individual-tree squared error whenever trees disagree, it need not outperform
*every* individual tree: for two trees predicting `0` and `2` on target `y = 0`, Tree 0 achieves
exact error `0` whereas the ensemble average predicts `1` with squared error `1 > 0`. -/
theorem rfEnsembleAvg_not_always_lt_every_tree :
    let pred : Fin 2 → Unit → ℝ := fun m _ ↦ if m = 0 then 0 else 2
    (pred 0 () - 0) ^ 2 = 0 ∧
    (rfEnsembleAvg Finset.univ pred () - 0) ^ 2 = 1 ∧
    (pred 0 () - 0) ^ 2 < (rfEnsembleAvg Finset.univ pred () - 0) ^ 2 := by
  have havg : rfEnsembleAvg Finset.univ (fun (m : Fin 2) (_ : Unit) ↦ if m = 0 then (0 : ℝ) else 2)
      () = 1 := by
    unfold rfEnsembleAvg
    rw [Fin.sum_univ_two, Finset.card_univ, Fintype.card_fin]
    norm_num
  dsimp only
  rw [havg]
  norm_num

/-! ### Active learning training-set growth invariant (Methods, `paper.md:169, 275–277`) -/

/-- One active-learning dataset update step (`paper.md:277`): if the QGA optimum `x_qga` is
already present in the training set `D`, insert the diversified fallback structure `x_rand`;
otherwise insert `x_qga`. -/
def activeLearningStep {α : Type*} [DecidableEq α] (D : Finset α) (x_qga x_rand : α) : Finset α :=
  insert (if x_qga ∈ D then x_rand else x_qga) D

/-- When a genuinely unseen fallback is chosen whenever `x_qga ∈ D`, each active-learning
iteration strictly increases the labeled training-set size by `1`. -/
theorem card_activeLearningStep {α : Type*} [DecidableEq α] (D : Finset α) (x_qga x_rand : α)
    (hfresh : x_qga ∈ D → x_rand ∉ D) :
    (activeLearningStep D x_qga x_rand).card = D.card + 1 := by
  unfold activeLearningStep
  by_cases hmem : x_qga ∈ D
  · simp only [hmem, ↓reduceIte]
    exact Finset.card_insert_of_notMem (hfresh hmem)
  · simp only [hmem, ↓reduceIte]
    exact Finset.card_insert_of_notMem hmem

/-- Training set after `τ` iterations of active learning starting from initial dataset `D₀`,
given QGA proposals `qga` and random fallback proposals `rand`. -/
def activeLearningTrace {α : Type*} [DecidableEq α] (D₀ : Finset α)
    (qga rand : ℕ → α) : ℕ → Finset α
  | 0 => D₀
  | τ + 1 => activeLearningStep (activeLearningTrace D₀ qga rand τ) (qga τ) (rand τ)

/-- Exact training-set size after `τ` active-learning iterations: `|D_τ| = |D₀| + τ`
(`paper.md:275–277`). -/
theorem card_activeLearningTrace {α : Type*} [DecidableEq α] (D₀ : Finset α)
    (qga rand : ℕ → α) (τ : ℕ)
    (hfresh : ∀ t < τ, qga t ∈ activeLearningTrace D₀ qga rand t →
      rand t ∉ activeLearningTrace D₀ qga rand t) :
    (activeLearningTrace D₀ qga rand τ).card = D₀.card + τ := by
  induction τ with
  | zero => simp [activeLearningTrace]
  | succ k ih =>
    simp only [activeLearningTrace]
    rw [card_activeLearningStep _ _ _ (hfresh k (Nat.lt_succ_self k)),
      ih (fun t ht ↦ hfresh t (Nat.lt_succ_of_lt ht))]
    omega

/-- Benchmark TMM evaluation comparison for `N = 6` (`paper.md:169`): initial training set
`m = 25` plus `5` active-learning iterations gives `30` total TMM evaluations, strictly below
the `4^6 = 4,096` exhaustive search cost. -/
theorem benchmark6_tmm_evals_lt_exhaustive :
    25 + 5 < Fintype.card (PMLStructure 6) := by
  rw [card_pmlStructure_six]
  norm_num

/-! ### Supplementary Table 1 optimization parameters (`paper.md:383–403`) -/

/-- Optimization hyperparameter configuration for an `N`-layer PML design run
(Supplementary Table 1, `paper.md:387–403`). -/
@[ext]
structure OptHyperparams where
  /-- Number of dielectric layers `N`. -/
  layers : ℕ
  /-- Size `m` of the initial TMM-labeled dataset. -/
  initDataset : ℕ
  /-- Maximum QGA generations per active-learning iteration. -/
  generations : ℕ
  /-- Maximum number of active-learning iterations. -/
  iterations : ℕ
  /-- Population size (number of quantum measurements per generation). -/
  popSize : ℕ

/-- Total number of RF surrogate fitness evaluations formula (Supplementary Note 2,
`paper.md:383`): `generations * iterations * popSize`. -/
def rfTotalEvaluations (p : OptHyperparams) : ℕ :=
  p.generations * p.iterations * p.popSize

/-- Exact verification of all seven rows of Supplementary Table 1 (`paper.md:390–402`). -/
theorem suppTable1_verified :
    rfTotalEvaluations ⟨6, 25, 100, 10, 25⟩ = 25000 ∧
    rfTotalEvaluations ⟨8, 25, 100, 10, 50⟩ = 50000 ∧
    rfTotalEvaluations ⟨10, 50, 200, 10, 50⟩ = 100000 ∧
    rfTotalEvaluations ⟨12, 100, 200, 15, 50⟩ = 150000 ∧
    rfTotalEvaluations ⟨14, 100, 400, 20, 100⟩ = 800000 ∧
    rfTotalEvaluations ⟨16, 150, 800, 50, 100⟩ = 4000000 ∧
    rfTotalEvaluations ⟨20, 150, 1000, 100, 500⟩ = 50000000 := by
  simp [rfTotalEvaluations]

end Papers.arxiv_2405_05982
