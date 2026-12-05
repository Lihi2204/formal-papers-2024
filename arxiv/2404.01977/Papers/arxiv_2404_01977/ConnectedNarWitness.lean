module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Lei, Kehui Chen, Haeun Moon, "Least
   Squares Inference for Data with Network Dependency", arXiv:2404.01977 (v1),
   https://arxiv.org/abs/2404.01977v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_01977.Assumptions
public import Papers.arxiv_2404_01977.NetworkAutoregressive
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Probability.Independence.Integration

/-!
# Connected Path-Graph Joint Non-Vacuity Witness

Constructs an explicit sequence of connected path-graph network autoregressive (NAR) linear
regression models satisfying all standing hypotheses of Proposition 2.2, Theorem 2.1, and the
end-to-end NAR central
limit theorems in `AdaptiveVariance.lean`, with strictly positive off-diagonal noise covariance
(`Σ 2 0 1 > 0`).

## Main declarations

- `Papers.arxiv_2404_01977.exists_nonvacuous_nar_ols_pathGraph_witness`: joint non-vacuity
  witness on `SimpleGraph.pathGraph n` with Rademacher innovations and symmetric nearest-neighbor
  autoregressive weight $1/128$.

## Source correspondence

Supports joint non-vacuity verification of `\label{ass:bound}`, and `\label{pro:NAR_condition}` in
`OLSnetwork.tex` (`arXiv:2404.01977v1`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal Topology

namespace Papers.arxiv_2404_01977

section ConnectedWitness

private noncomputable def cwFairBool : Measure Bool :=
  ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true + ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false

private instance : IsProbabilityMeasure cwFairBool := by
  refine ⟨?_⟩
  simp only [cwFairBool, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
    Pi.one_apply, smul_eq_mul, mul_one]
  exact_mod_cast (by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 = 1)

private noncomputable def cwRadPi (n : ℕ) : Measure (Fin n → Bool) :=
  Measure.pi fun _ ↦ cwFairBool

private instance (n : ℕ) : IsProbabilityMeasure (cwRadPi n) := by
  dsimp [cwRadPi]; infer_instance

private def cwRadU (n : ℕ) (ω : Fin n → Bool) (i : Fin n) : ℝ := if ω i then 1 else -1

private noncomputable def cwPathW (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if (SimpleGraph.pathGraph n).Adj i j then (1 / 128 : ℝ) else 0

private lemma cwPathW_symm (n : ℕ) : (cwPathW n)ᵀ = cwPathW n := by
  ext i j
  simp only [Matrix.transpose_apply, cwPathW, Matrix.of_apply, SimpleGraph.adj_comm]

private lemma cwPathW_nonneg (n : ℕ) (i j : Fin n) : 0 ≤ cwPathW n i j := by
  dsimp [cwPathW]; split_ifs <;> norm_num

private lemma cwPathW_pow_nonneg (n : ℕ) (k : ℕ) (i j : Fin n) : 0 ≤ (cwPathW n ^ k) i j := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (cwPathW_nonneg n i m) (ih m)

private lemma cwPathW_rowSum (n : ℕ) (i : Fin n) : ∑ j : Fin n, |cwPathW n i j| ≤ (1 / 64 : ℝ) := by
  have hSub : ∀ j : Fin n, cwPathW n i j ≠ 0 → j.val + 1 = i.val ∨ i.val + 1 = j.val := by
    intro j hj
    dsimp [cwPathW] at hj
    split_ifs at hj with hadj
    · exact (SimpleGraph.pathGraph_adj.mp hadj).symm
    · exact False.elim (hj rfl)
  let s₁ : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ i.val + 1 = j.val
  let s₂ : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.val + 1 = i.val
  have hCard1 : s₁.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    ext; omega
  have hCard2 : s₂.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    ext; omega
  have hSupport : Finset.univ.filter (fun j : Fin n ↦ cwPathW n i j ≠ 0) ⊆ s₁ ∪ s₂ := by
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases hSub j hj.2 with h1 | h2
    · exact Or.inr ⟨Finset.mem_univ j, h1⟩
    · exact Or.inl ⟨Finset.mem_univ j, h2⟩
  have hCardSup : (Finset.univ.filter fun j : Fin n ↦ cwPathW n i j ≠ 0).card ≤ 2 :=
    (Finset.card_le_card hSupport).trans ((Finset.card_union_le s₁ s₂).trans (by omega))
  calc ∑ j : Fin n, |cwPathW n i j|
      = ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ cwPathW n i j ≠ 0), |cwPathW n i j| := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with h
        · rfl
        · push Not at h; simp [h]
    _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin n ↦ cwPathW n i j ≠ 0), (1 / 128 : ℝ) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        dsimp [cwPathW]; split_ifs <;> norm_num
    _ = ((Finset.univ.filter (fun j : Fin n ↦ cwPathW n i j ≠ 0)).card : ℝ) * (1 / 128 : ℝ) := by
        simp
    _ ≤ 2 * (1 / 128 : ℝ) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCardSup) (by norm_num)
    _ = 1 / 64 := by norm_num

private lemma cwPathGraph_edist_abs_diff {n : ℕ} (i j : Fin n) (m : ℝ≥0)
    (h : graphEdist (SimpleGraph.pathGraph n) i j ≤ (m : ℝ≥0∞)) :
    |(i.val : ℤ) - (j.val : ℤ)| ≤ Int.floor (m : ℝ) := by
  have hNeTop : (SimpleGraph.pathGraph n).edist i j ≠ ⊤ := by
    intro hTop
    simp [graphEdist_def, hTop] at h
  obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top hNeTop
  have hDiffWalk : ∀ {u v : Fin n} (p : (SimpleGraph.pathGraph n).Walk u v),
      |(u.val : ℤ) - (v.val : ℤ)| ≤ (p.length : ℤ) := by
    intro u v p
    induction p with
    | nil => simp
    | @cons u v z hadj p ih =>
      rw [SimpleGraph.Walk.length_cons]
      have hAdjDiff : |(u.val : ℤ) - (v.val : ℤ)| ≤ 1 := by
        rcases SimpleGraph.pathGraph_adj.mp hadj with h1 | h1 <;> rw [abs_le] <;> omega
      have hTri : |(u.val : ℤ) - (z.val : ℤ)| ≤
          |(u.val : ℤ) - (v.val : ℤ)| + |(v.val : ℤ) - (z.val : ℤ)| := by
        calc |(u.val : ℤ) - (z.val : ℤ)|
            = |((u.val : ℤ) - (v.val : ℤ)) + ((v.val : ℤ) - (z.val : ℤ))| := by ring_nf
          _ ≤ |(u.val : ℤ) - (v.val : ℤ)| + |(v.val : ℤ) - (z.val : ℤ)| := abs_add_le _ _
      omega
  have hwLe : (w.length : ℝ) ≤ (m : ℝ) := by
    have h1 : ((w.length : ℕ) : ℝ≥0∞) ≤ (m : ℝ≥0∞) := by
      have hW : (w.length : ℕ∞) = (SimpleGraph.pathGraph n).edist i j := hw
      have hCast : ((w.length : ℕ) : ℝ≥0∞) = graphEdist (SimpleGraph.pathGraph n) i j := by
        rw [graphEdist_def, ← hW]
        rfl
      exact hCast.symm ▸ h
    exact_mod_cast h1
  have hwFloor : (w.length : ℤ) ≤ Int.floor (m : ℝ) := Int.le_floor.mpr (by exact_mod_cast hwLe)
  exact (hDiffWalk w).trans hwFloor

/-- **Joint non-vacuity witness** on a connected path-graph network autoregressive linear model:
simultaneously satisfies `IsBoundedDesignAndMoment`, `nar_satisfies_isExpCorrDecay`,
`IsSubExpNeighborGrowth` (`4 * c₁ < log τ⁻¹`), and strictly positive off-diagonal error
covariance `covMatrix P ε 2 0 1 > 0`. -/
theorem exists_nonvacuous_nar_ols_pathGraph_witness :
    ∃ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n)) (P : ∀ n, Measure (Ω n))
      (_ : ∀ n, IsProbabilityMeasure (P n)) (G : ∀ n, SimpleGraph (Fin n))
      (W : ∀ n, Matrix (Fin n) (Fin n) ℝ) (U ε Y : ∀ n, Ω n → Fin n → ℝ)
      (X : ∀ n, Matrix (Fin n) (Fin 1) ℝ) (β : Fin 1 → ℝ) (τ M c c₁ : ℝ),
      τ ∈ Set.Ico (0 : ℝ) 1 ∧ 0 < c ∧ 0 ≤ c₁ ∧ 4 * c₁ < Real.log τ⁻¹ ∧
      (∀ n ≥ 1, (G n).Connected) ∧
      0 < covMatrix P ε 2 0 1 ∧
      (∀ n i, Measurable (fun ω ↦ U n ω i)) ∧
      (∀ n, iIndepFun (fun i ω ↦ U n ω i) (P n)) ∧
      (∀ n i, ∫ ω, U n ω i ∂(P n) = 0) ∧
      (∀ n i, Integrable (fun ω ↦ (U n ω i) ^ 4) (P n)) ∧
      (∀ n i, ∫ ω, (U n ω i) ^ 4 ∂(P n) ≤ M ^ 4) ∧
      (∀ n ω i, ε n ω i = ∑ j : Fin n, W n i j * ε n ω j + U n ω i) ∧
      (∀ n i, ∑ j : Fin n, |W n i j| ≤ τ) ∧
      (∀ n i j, i ≠ j → ¬ (G n).Adj i j → W n i j = 0) ∧
      IsBoundedDesignAndMoment P X ε c ∧
      IsSubExpNeighborGrowth (fun n ↦ graphEdist (G n)) c c₁ ∧
      (∀ n ω, Y n ω = X n *ᵥ β + ε n ω) := by
  let ε : ∀ n, (Fin n → Bool) → Fin n → ℝ :=
    fun n ω ↦ (1 - cwPathW n)⁻¹ *ᵥ cwRadU n ω
  let X : ∀ n, Matrix (Fin n) (Fin 1) ℝ := fun n ↦ Matrix.of fun _ _ ↦ 1
  let β : Fin 1 → ℝ := fun _ ↦ 1
  let Y : ∀ n, (Fin n → Bool) → Fin n → ℝ := fun n ω ↦ X n *ᵥ β + ε n ω
  refine ⟨fun n ↦ Fin n → Bool, fun _ ↦ inferInstance, cwRadPi, fun _ ↦ inferInstance,
    SimpleGraph.pathGraph, cwPathW, cwRadU, ε, Y, X, β, 1 / 64, 1, 144, 1 / 2, ?_⟩
  have hMeasBool : Measurable (fun b : Bool ↦ if b then (1 : ℝ) else -1) :=
    Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
      measurable_const measurable_const
  have hU_meas : ∀ n i, Measurable (fun ω ↦ cwRadU n ω i) := fun n i ↦
    hMeasBool.comp (measurable_pi_apply i)
  have hU_indep : ∀ n, iIndepFun (fun i ω ↦ cwRadU n ω i) (cwRadPi n) := fun n ↦
    (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).comp
      (fun _ (b : Bool) ↦ if b then (1 : ℝ) else -1) fun _ ↦ hMeasBool
  have hU_abs : ∀ n ω i, |cwRadU n ω i| = 1 := fun n ω i ↦ by
    dsimp [cwRadU]; split_ifs <;> norm_num
  have hU_sq : ∀ n ω i, (cwRadU n ω i) ^ 2 = 1 := fun n ω i ↦ by
    dsimp [cwRadU]; split_ifs <;> norm_num
  have hU_mean : ∀ n i, ∫ ω, cwRadU n ω i ∂(cwRadPi n) = 0 := by
    intro n i
    have hMap := (measurePreserving_eval (fun _ : Fin n ↦ cwFairBool) i).map_eq
    have hEq : ∫ ω, cwRadU n ω i ∂(cwRadPi n) =
        ∫ b : Bool, (if b then (1 : ℝ) else -1) ∂cwFairBool := by
      rw [← hMap, integral_map (measurable_pi_apply i).aemeasurable hMeasBool.aestronglyMeasurable]
      rfl
    have hIntDirac : ∀ b₀ : Bool,
        Integrable (fun b : Bool ↦ if b then (1 : ℝ) else -1) (Measure.dirac b₀) :=
      fun _ ↦ integrable_dirac (by norm_num)
    rw [hEq, cwFairBool, integral_add_measure, integral_smul_measure, integral_smul_measure]
    · simp only [integral_dirac, smul_eq_mul]; norm_num
    · exact (hIntDirac true).smul_measure ENNReal.coe_ne_top
    · exact (hIntDirac false).smul_measure ENNReal.coe_ne_top
  have hU_int4 : ∀ n i, Integrable (fun ω ↦ (cwRadU n ω i) ^ 4) (cwRadPi n) := fun n i ↦ by
    have h4 : (fun ω ↦ (cwRadU n ω i) ^ 4) = fun _ ↦ (1 : ℝ) := funext fun ω ↦ by
      calc (cwRadU n ω i) ^ 4 = ((cwRadU n ω i) ^ 2) ^ 2 := by ring
        _ = 1 := by rw [hU_sq]; norm_num
    rw [h4]; exact integrable_const 1
  have hU_bound4 : ∀ n i, ∫ ω, (cwRadU n ω i) ^ 4 ∂(cwRadPi n) ≤ (1 : ℝ) ^ 4 := fun n i ↦ by
    have h4 : (fun ω ↦ (cwRadU n ω i) ^ 4) = fun _ ↦ (1 : ℝ) := funext fun ω ↦ by
      calc (cwRadU n ω i) ^ 4 = ((cwRadU n ω i) ^ 2) ^ 2 := by ring
        _ = 1 := by rw [hU_sq]; norm_num
    rw [h4, integral_const]; simp
  have hNAR : ∀ n ω i, ε n ω i = ∑ j : Fin n, cwPathW n i j * ε n ω j + cwRadU n ω i := by
    intro n ω i
    have hUnit := isUnit_det_one_sub_of_rowAbsSum_lt_one (cwPathW n)
      (by norm_num) (by norm_num) (cwPathW_rowSum n)
    have hMul : (1 - cwPathW n) *ᵥ ε n ω = cwRadU n ω := by
      dsimp [ε]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hUnit, Matrix.one_mulVec]
    have hi := congr_fun hMul i
    rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.one_mulVec, Matrix.mulVec, dotProduct] at hi
    linarith
  have hAdj : ∀ n i j, i ≠ j → ¬ (SimpleGraph.pathGraph n).Adj i j → cwPathW n i j = 0 :=
    fun n i j _ hnot ↦ ite_eq_right hnot
  have hRate : 4 * (1 / 2 : ℝ) < Real.log (1 / 64 : ℝ)⁻¹ := by
    have hInv : (1 / 64 : ℝ)⁻¹ = 64 := by norm_num
    rw [hInv, show (4 : ℝ) * (1 / 2 : ℝ) = 2 by norm_num, ← Real.log_exp 2]
    have hExp2 : Real.exp 2 < 64 := by
      have h3 : Real.exp 1 < 3 := Real.exp_one_lt_three
      have hSq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
      nlinarith [Real.exp_pos (1 : ℝ)]
    exact Real.log_lt_log (Real.exp_pos 2) hExp2
  have hU_mul : ∀ n i j,
      ∫ ω, cwRadU n ω i * cwRadU n ω j ∂(cwRadPi n) = if i = j then 1 else 0 := by
    intro n i j
    by_cases hij : i = j
    · subst hij
      have hSq : (fun ω ↦ cwRadU n ω i * cwRadU n ω i) = fun _ ↦ (1 : ℝ) :=
        funext fun ω ↦ by rw [← sq, hU_sq]
      simp [hSq]
    · have hInd := (hU_indep n).indepFun hij
      have hMul := ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral hInd
        (hU_meas n i).aestronglyMeasurable (hU_meas n j).aestronglyMeasurable
      simp only [Pi.mul_apply] at hMul
      rw [ite_eq_right hij, hMul, hU_mean n i, zero_mul]
  have hInvEq : ∀ n, ((1 - cwPathW n)⁻¹)ᵀ = (1 - cwPathW n)⁻¹ := fun n ↦ by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_sub, Matrix.transpose_one, cwPathW_symm]
  have hInvNonneg : ∀ n i j, 0 ≤ ((1 - cwPathW n)⁻¹) i j := fun n i j ↦ by
    rw [one_sub_inv_eq_tsum_pow (cwPathW n) (by norm_num) (by norm_num) (cwPathW_rowSum n) i j]
    exact tsum_nonneg fun k ↦ cwPathW_pow_nonneg n k i j
  have hInvDiagGeOne : ∀ n i, 1 ≤ ((1 - cwPathW n)⁻¹) i i := fun n i ↦ by
    rw [one_sub_inv_eq_tsum_pow (cwPathW n) (by norm_num) (by norm_num) (cwPathW_rowSum n) i i]
    have hSumm := summable_pow_apply_of_rowAbsSum_lt_one (cwPathW n)
      (by norm_num) (by norm_num) (cwPathW_rowSum n) i i
    have h0 : (cwPathW n ^ 0) i i = 1 := by simp
    have hLe : (cwPathW n ^ 0) i i ≤ ∑' k : ℕ, (cwPathW n ^ k) i i := by
      simpa using hSumm.le_tsum (0 : ℕ) fun k _ ↦ cwPathW_pow_nonneg n k i i
    linarith
  have hCovEq : ∀ n, covMatrix cwRadPi ε n = (1 - cwPathW n)⁻¹ * (1 - cwPathW n)⁻¹ := by
    intro n
    let A : Matrix (Fin n) (Fin n) ℝ := (1 - cwPathW n)⁻¹
    ext i j
    rw [covMatrix_apply]
    have hEps : ∀ ω k, ε n ω k = ∑ r : Fin n, A k r * cwRadU n ω r := fun ω k ↦ by
      simp [ε, A, Matrix.mulVec, dotProduct]
    have hInt : ∀ r s : Fin n,
        Integrable (fun ω ↦ (A i r * cwRadU n ω r) * (A j s * cwRadU n ω s)) (cwRadPi n) :=
      fun r s ↦ Integrable.of_bound
        (((measurable_const.mul (hU_meas n r)).mul
          (measurable_const.mul (hU_meas n s)))).aestronglyMeasurable (|A i r * A j s|)
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, hU_abs, hU_abs,
            mul_one, mul_one, ← abs_mul])
    have hExpand : (fun ω ↦ ε n ω i * ε n ω j) =
        fun ω ↦ ∑ r : Fin n, ∑ s : Fin n, (A i r * cwRadU n ω r) * (A j s * cwRadU n ω s) := by
      ext ω
      rw [hEps ω i, hEps ω j, Finset.sum_mul_sum]
    rw [hExpand, MeasureTheory.integral_finsetSum _ fun r _ ↦
      integrable_finsetSum _ fun s _ ↦ hInt r s]
    have hSumR : ∑ r : Fin n, ∫ ω, ∑ s : Fin n,
          (A i r * cwRadU n ω r) * (A j s * cwRadU n ω s) ∂(cwRadPi n) =
        ∑ r : Fin n, ∑ s : Fin n, A i r * A j s * if r = s then 1 else 0 := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [MeasureTheory.integral_finsetSum _ fun s _ ↦ hInt r s]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hFun : (fun ω ↦ (A i r * cwRadU n ω r) * (A j s * cwRadU n ω s)) =
          fun ω ↦ (A i r * A j s) * (cwRadU n ω r * cwRadU n ω s) := funext fun ω ↦ by ring
      rw [hFun, integral_const_mul, hU_mul n r s]
    rw [hSumR]
    have hAT : ∀ r, ((1 - cwPathW n)⁻¹) j r = ((1 - cwPathW n)⁻¹) r j := fun r ↦ by
      have h := congr_fun (congr_fun (hInvEq n) j) r
      exact (by simpa [Matrix.transpose_apply] using h :
        ((1 - cwPathW n)⁻¹) r j = ((1 - cwPathW n)⁻¹) j r).symm
    have hCollapse : ∀ r : Fin n,
        ∑ s : Fin n, A i r * A j s * (if r = s then 1 else 0) = A i r * A j r := fun r ↦ by
      simp
    simp_rw [hCollapse]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [A]
    rw [hAT r]
  have hCov01Pos : 0 < covMatrix cwRadPi ε 2 0 1 := by
    rw [hCovEq 2, Matrix.mul_apply, Fin.sum_univ_two]
    have h00 : 1 ≤ ((1 - cwPathW 2)⁻¹) 0 0 := hInvDiagGeOne 2 0
    have h11 : 0 ≤ ((1 - cwPathW 2)⁻¹) 1 1 := hInvNonneg 2 1 1
    have h01 : 1 / 128 ≤ ((1 - cwPathW 2)⁻¹) 0 1 := by
      rw [one_sub_inv_eq_tsum_pow (cwPathW 2) (by norm_num) (by norm_num) (cwPathW_rowSum 2) 0 1]
      have hSumm := summable_pow_apply_of_rowAbsSum_lt_one (cwPathW 2)
        (by norm_num) (by norm_num) (cwPathW_rowSum 2) 0 1
      have h1 : (cwPathW 2 ^ 1) 0 1 = 1 / 128 := by
        simp [pow_one, cwPathW, SimpleGraph.pathGraph_adj]
      have hLe : (cwPathW 2 ^ 1) 0 1 ≤ ∑' k : ℕ, (cwPathW 2 ^ k) 0 1 := by
        simpa using hSumm.le_tsum (1 : ℕ) fun k _ ↦ cwPathW_pow_nonneg 2 k 0 1
      linarith
    have h10 : 0 ≤ ((1 - cwPathW 2)⁻¹) 1 0 := hInvNonneg 2 1 0
    nlinarith
  have hEpsMeas : ∀ n i, Measurable (fun ω ↦ ε n ω i) := fun n i ↦ by
    simp only [ε, Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (hU_meas n j)
  have hEpsAbsLe : ∀ n ω i, |ε n ω i| ≤ 2 := fun n ω i ↦ by
    have hRowInv := rowAbsSum_one_sub_inv_le (cwPathW n)
      (by norm_num) (by norm_num) (cwPathW_rowSum n) i
    calc |ε n ω i| = |∑ j : Fin n, ((1 - cwPathW n)⁻¹) i j * cwRadU n ω j| := by
          simp [ε, Matrix.mulVec, dotProduct]
      _ ≤ ∑ j : Fin n, |((1 - cwPathW n)⁻¹) i j * cwRadU n ω j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, |((1 - cwPathW n)⁻¹) i j| := by
          refine Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, hU_abs, mul_one]
      _ ≤ (1 - (1 / 64 : ℝ))⁻¹ := hRowInv
      _ ≤ 2 := by norm_num
  have hEpsMean : ∀ n i, ∫ ω, ε n ω i ∂(cwRadPi n) = 0 := fun n i ↦ by
    have hEq : (fun ω ↦ ε n ω i) =
        fun ω ↦ ∑ j : Fin n, ((1 - cwPathW n)⁻¹) i j * cwRadU n ω j := funext fun ω ↦ by
      simp [ε, Matrix.mulVec, dotProduct]
    have hIntJ : ∀ j : Fin n,
        Integrable (fun ω ↦ ((1 - cwPathW n)⁻¹) i j * cwRadU n ω j) (cwRadPi n) := fun j ↦
      Integrable.of_bound (measurable_const.mul (hU_meas n j)).aestronglyMeasurable
        |((1 - cwPathW n)⁻¹) i j| (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, hU_abs, mul_one])
    rw [hEq, MeasureTheory.integral_finsetSum _ fun j _ ↦ hIntJ j]
    simp_rw [integral_const_mul, hU_mean]
    simp
  have hB : IsBoundedDesignAndMoment cwRadPi X ε 144 := by
    refine ⟨hEpsMeas, hEpsMean, fun n i j ↦ by simp [X], fun n i ↦ ?_, fun n i ↦ ?_, ?_⟩
    · exact Integrable.of_bound ((hEpsMeas n i).pow_const 4).aestronglyMeasurable (2 ^ 4)
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hEpsAbsLe n ω i) 4)
    · calc ∫ ω, (ε n ω i) ^ 4 ∂(cwRadPi n)
          ≤ ∫ _ω, (2 : ℝ) ^ 4 ∂(cwRadPi n) := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω ↦ ?_)
              (integrable_const ((2 : ℝ) ^ 4)) (Filter.Eventually.of_forall fun ω ↦ ?_)
            · dsimp
              rw [show (ε n ω i) ^ 4 = ((ε n ω i) ^ 2) ^ 2 by ring]
              exact pow_nonneg (sq_nonneg _) 2
            · dsimp
              have h4 : (ε n ω i) ^ 4 = |ε n ω i| ^ 4 := by
                calc (ε n ω i) ^ 4 = ((ε n ω i) ^ 2) ^ 2 := by ring
                  _ = (|ε n ω i| ^ 2) ^ 2 := by rw [sq_abs]
                  _ = |ε n ω i| ^ 4 := by ring
              rw [h4]
              exact pow_le_pow_left₀ (abs_nonneg _) (hEpsAbsLe n ω i) 4
        _ = (2 : ℝ) ^ 4 := by simp
        _ ≤ (144 : ℝ) ^ 4 := by norm_num
    · intro n hn
      have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      let A : Matrix (Fin n) (Fin n) ℝ := (1 - cwPathW n)⁻¹
      have hScalar : ((n : ℝ)⁻¹ • ((X n)ᵀ * covMatrix cwRadPi ε n * X n)) 0 0 =
          (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, covMatrix cwRadPi ε n i j := by
        simp only [X, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.of_apply, one_mul, mul_one]
        congr 1
        rw [Finset.sum_comm]
      have hRowSumA : ∀ i : Fin n, 1 ≤ ∑ j : Fin n, A i j ∧ ∑ j : Fin n, A i j ≤ 2 := fun i ↦ by
        constructor
        · have hi := hInvDiagGeOne n i
          calc 1 ≤ A i i := hi
            _ ≤ ∑ j : Fin n, A i j := Finset.single_le_sum (fun j _ ↦ hInvNonneg n i j)
                (Finset.mem_univ i)
        · have hRowAbs := rowAbsSum_one_sub_inv_le (cwPathW n)
            (by norm_num) (by norm_num) (cwPathW_rowSum n) i
          have hEqAbs : ∑ j : Fin n, A i j = ∑ j : Fin n, |A i j| :=
            Finset.sum_congr rfl fun j _ ↦ (abs_of_nonneg (hInvNonneg n i j)).symm
          rw [hEqAbs]
          exact hRowAbs.trans (by norm_num)
      have hSumCov : (n : ℝ) ≤ ∑ i : Fin n, ∑ j : Fin n, covMatrix cwRadPi ε n i j ∧
          ∑ i : Fin n, ∑ j : Fin n, covMatrix cwRadPi ε n i j ≤ 4 * (n : ℝ) := by
        have hCovAsSq : ∑ i : Fin n, ∑ j : Fin n, covMatrix cwRadPi ε n i j =
            ∑ k : Fin n, (∑ i : Fin n, A k i) ^ 2 := by
          have hEntry : ∀ i j : Fin n, covMatrix cwRadPi ε n i j = ∑ k : Fin n, A i k * A k j :=
            fun i j ↦ by rw [hCovEq n, Matrix.mul_apply]
          simp_rw [hEntry]
          have hSwapInner : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, A i k * A k j =
              ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, A i k * A k j :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
          rw [hSwapInner, Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [sq, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          have hSym := congr_fun (congr_fun (hInvEq n) i) k
          simpa [A, Matrix.transpose_apply] using congrArg (· * A k j) hSym.symm
        rw [hCovAsSq]
        constructor
        · calc (n : ℝ) = ∑ _k : Fin n, (1 : ℝ) ^ 2 := by simp
            _ ≤ ∑ k : Fin n, (∑ i : Fin n, A k i) ^ 2 :=
                Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (by positivity) (hRowSumA k).1 2
        · calc ∑ k : Fin n, (∑ i : Fin n, A k i) ^ 2
              ≤ ∑ _k : Fin n, (2 : ℝ) ^ 2 :=
                Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀
                  (Finset.sum_nonneg fun i _ ↦ hInvNonneg n k i) (hRowSumA k).2 2
            _ = 4 * (n : ℝ) := by simp; ring
      have hScalarLo : (144 : ℝ)⁻¹ ≤ ((n : ℝ)⁻¹ • ((X n)ᵀ * covMatrix cwRadPi ε n * X n)) 0 0 := by
        rw [hScalar]
        calc (144 : ℝ)⁻¹ ≤ 1 := by norm_num
          _ = (n : ℝ)⁻¹ * (n : ℝ) := (inv_mul_cancel₀ hnPos.ne').symm
          _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, covMatrix cwRadPi ε n i j :=
              mul_le_mul_of_nonneg_left hSumCov.1 (inv_nonneg.mpr hnPos.le)
      have hScalarHi : ((n : ℝ)⁻¹ • ((X n)ᵀ * covMatrix cwRadPi ε n * X n)) 0 0 ≤ 144 := by
        rw [hScalar]
        calc (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, covMatrix cwRadPi ε n i j
            ≤ (n : ℝ)⁻¹ * (4 * (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hSumCov.2 (inv_nonneg.mpr hnPos.le)
          _ = 4 := by field_simp [hnPos.ne']
          _ ≤ 144 := by norm_num
      constructor <;> rw [Matrix.le_iff]
      · set x₀ : ℝ := ((n : ℝ)⁻¹ • ((X n)ᵀ * covMatrix cwRadPi ε n * X n)) 0 0
        have hEqMat : ((n : ℝ)⁻¹ • ((X n)ᵀ * covMatrix cwRadPi ε n * X n)) -
            (144 : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
            (x₀ - (144 : ℝ)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
          ext i j; fin_cases i; fin_cases j; simp [x₀]
        rw [hEqMat]
        exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hScalarLo)
      · set x₀ : ℝ := ((n : ℝ)⁻¹ • ((X n)ᵀ * covMatrix cwRadPi ε n * X n)) 0 0
        have hEqMat : (144 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) -
            ((n : ℝ)⁻¹ • ((X n)ᵀ * covMatrix cwRadPi ε n * X n)) =
            (144 - x₀) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
          ext i j; fin_cases i; fin_cases j; simp [x₀]
        rw [hEqMat]
        exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hScalarHi)
  have hN : IsSubExpNeighborGrowth (fun n ↦ graphEdist (SimpleGraph.pathGraph n)) 144 (1 / 2) := by
    intro n hn m
    have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hSizeLe : ∀ i : Fin n, (neighborhoodSize (graphEdist (SimpleGraph.pathGraph n)) m i : ℝ) ≤
        2 * (m : ℝ) + 1 := by
      intro i
      let lo : ℤ := (i.val : ℤ) - Int.floor (m : ℝ)
      let hi : ℤ := (i.val : ℤ) + Int.floor (m : ℝ)
      have hSub : neighborhoodBall (graphEdist (SimpleGraph.pathGraph n)) (m : ℝ≥0∞) i ⊆
          (Finset.Icc lo hi).image (fun z : ℤ ↦ Fin.mk (Int.toNat (max 0 (min z ((n : ℤ) - 1))))
            (by omega)) := by
        intro j hj
        rw [mem_neighborhoodBall] at hj
        have hAbs := cwPathGraph_edist_abs_diff i j m hj
        have hjMem : (j.val : ℤ) ∈ Finset.Icc lo hi := by
          rw [Finset.mem_Icc]; rw [abs_le] at hAbs; omega
        rw [Finset.mem_image]
        refine ⟨(j.val : ℤ), hjMem, ?_⟩
        ext
        simp only
        omega
      have hCardLe : neighborhoodSize (graphEdist (SimpleGraph.pathGraph n)) m i ≤
          (Finset.Icc lo hi).card :=
        (Finset.card_le_card hSub).trans Finset.card_image_le
      have hIcc : ((Finset.Icc lo hi).card : ℝ) ≤ 2 * (m : ℝ) + 1 := by
        rw [Int.card_Icc]
        have hmNn : 0 ≤ Int.floor (m : ℝ) := Int.floor_nonneg.mpr m.2
        have hNat : Int.toNat (hi + 1 - lo) = Int.toNat (2 * Int.floor (m : ℝ) + 1) := by
          congr 1; simp only [hi, lo]; ring
        rw [hNat]
        have hCast : ((Int.toNat (2 * Int.floor (m : ℝ) + 1) : ℕ) : ℝ) =
            2 * (Int.floor (m : ℝ) : ℝ) + 1 := by
          have hGe : (0 : ℤ) ≤ 2 * Int.floor (m : ℝ) + 1 := by omega
          exact_mod_cast Int.toNat_of_nonneg hGe
        rw [hCast]
        have hFl : (Int.floor (m : ℝ) : ℝ) ≤ (m : ℝ) := Int.floor_le (m : ℝ)
        linarith
      exact (Nat.cast_le.mpr hCardLe).trans hIcc
    have hExpLin : 2 * (m : ℝ) + 1 ≤ 12 * Real.exp ((m : ℝ) / 6) := by
      have hLin := Real.add_one_le_exp ((m : ℝ) / 6)
      linarith
    have hMom2 : ∀ i : Fin n,
        (neighborhoodSize (graphEdist (SimpleGraph.pathGraph n)) m i : ℝ) ^ 2 ≤
          144 * Real.exp ((1 / 2 : ℝ) * (m : ℝ)) := fun i ↦ by
      have hSz := hSizeLe i
      have hNn : 0 ≤ (neighborhoodSize (graphEdist (SimpleGraph.pathGraph n)) m i : ℝ) :=
        Nat.cast_nonneg _
      have h2 := pow_le_pow_left₀ hNn (hSz.trans hExpLin) 2
      have hmNn : (0 : ℝ) ≤ (m : ℝ) := m.2
      have hExpArg : 2 * ((m : ℝ) / 6) ≤ (1 / 2 : ℝ) * (m : ℝ) := by linarith
      calc (neighborhoodSize (graphEdist (SimpleGraph.pathGraph n)) m i : ℝ) ^ 2
          ≤ (12 * Real.exp ((m : ℝ) / 6)) ^ 2 := h2
        _ = 144 * (Real.exp ((m : ℝ) / 6)) ^ 2 := by ring
        _ = 144 * Real.exp (2 * ((m : ℝ) / 6)) := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ 144 * Real.exp ((1 / 2 : ℝ) * (m : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExpArg) (by norm_num)
    have hMom3 : ∀ i : Fin n,
        (neighborhoodSize (graphEdist (SimpleGraph.pathGraph n)) m i : ℝ) ^ 3 ≤
          1728 * Real.exp ((1 / 2 : ℝ) * (m : ℝ)) := fun i ↦ by
      have hSz := hSizeLe i
      have hNn : 0 ≤ (neighborhoodSize (graphEdist (SimpleGraph.pathGraph n)) m i : ℝ) :=
        Nat.cast_nonneg _
      have h3 := pow_le_pow_left₀ hNn (hSz.trans hExpLin) 3
      calc (neighborhoodSize (graphEdist (SimpleGraph.pathGraph n)) m i : ℝ) ^ 3
          ≤ (12 * Real.exp ((m : ℝ) / 6)) ^ 3 := h3
        _ = 1728 * (Real.exp ((m : ℝ) / 6)) ^ 3 := by ring
        _ = 1728 * Real.exp (3 * ((m : ℝ) / 6)) := by rw [← Real.exp_nat_mul]; ring_nf
        _ = 1728 * Real.exp ((1 / 2 : ℝ) * (m : ℝ)) := by ring_nf
    have hAvg2 : (n : ℝ)⁻¹ * ∑ i : Fin n,
          (neighborhoodSize (graphEdist (SimpleGraph.pathGraph n)) m i : ℝ) ^ 2 ≤
        144 * Real.exp ((1 / 2 : ℝ) * (m : ℝ)) := by
      calc (n : ℝ)⁻¹ * ∑ i : Fin n,
            (neighborhoodSize (graphEdist (SimpleGraph.pathGraph n)) m i : ℝ) ^ 2
          ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (144 * Real.exp ((1 / 2 : ℝ) * (m : ℝ))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hMom2 i)
              (inv_nonneg.mpr hnPos.le)
        _ = 144 * Real.exp ((1 / 2 : ℝ) * (m : ℝ)) := by simp [hnPos.ne']
    have hAvg3 : (n : ℝ)⁻¹ * ∑ i : Fin n,
          (neighborhoodSize (graphEdist (SimpleGraph.pathGraph n)) m i : ℝ) ^ 3 ≤
        144 ^ 2 * (Real.exp ((1 / 2 : ℝ) * (m : ℝ))) ^ 2 := by
      have hOneExp : 1 ≤ Real.exp ((1 / 2 : ℝ) * (m : ℝ)) := Real.one_le_exp (by positivity)
      calc (n : ℝ)⁻¹ * ∑ i : Fin n,
            (neighborhoodSize (graphEdist (SimpleGraph.pathGraph n)) m i : ℝ) ^ 3
          ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (1728 * Real.exp ((1 / 2 : ℝ) * (m : ℝ))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hMom3 i)
              (inv_nonneg.mpr hnPos.le)
        _ = 1728 * Real.exp ((1 / 2 : ℝ) * (m : ℝ)) := by simp [hnPos.ne']
        _ ≤ 144 ^ 2 * (Real.exp ((1 / 2 : ℝ) * (m : ℝ))) ^ 2 := by
            nlinarith [Real.exp_pos ((1 / 2 : ℝ) * (m : ℝ))]
    constructor
    · calc ((n : ℝ)⁻¹ * ∑ i : Fin n,
            (neighborhoodSize (graphEdist (SimpleGraph.pathGraph n)) m i : ℝ) ^ 3) ^ (1 / 2 : ℝ)
          ≤ ((144 * Real.exp ((1 / 2 : ℝ) * (m : ℝ))) ^ 2) ^ (1 / 2 : ℝ) := by
            refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
            linarith [show (144 * Real.exp ((1 / 2 : ℝ) * (m : ℝ))) ^ 2 =
              144 ^ 2 * (Real.exp ((1 / 2 : ℝ) * (m : ℝ))) ^ 2 by ring]
        _ = 144 * Real.exp ((1 / 2 : ℝ) * (m : ℝ)) := by
            rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
    · exact hAvg2
  refine ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, hRate,
    fun n hn ↦ SimpleGraph.connected_pathGraph.mpr (Nat.ne_of_gt hn), hCov01Pos,
    hU_meas, hU_indep, hU_mean, hU_int4, hU_bound4, hNAR, cwPathW_rowSum, hAdj, hB, hN,
    fun _ _ ↦ rfl⟩

end ConnectedWitness

end Papers.arxiv_2404_01977
