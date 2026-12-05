module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Serik Sagitov, Lotta Eriksson, and Marija Cvijovic, "A multitype Galton-Watson model for
rejuvenating cells", arXiv:2402.07111, https://arxiv.org/abs/2402.07111v1. Original paper
copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2402_07111.MarkovChain
public import Papers.arxiv_2402_07111.BinomialCoupling
public import PaperLib.LinearAlgebra.Matrix.Substochastic

import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Expected Replicative Lifespan and Monotonicity in the `(m, α)`-Model

This module formalizes the replicative lifespan $L = \sum_{t \ge 1} \chi_t$ as a path-space
functional on the joint Markov chain $(\xi_t, \eta_t)$, the fundamental-matrix representation
$\boldsymbol{\lambda}^\intercal = (\mathbb{I} - \mathbb{P}_0)^{-1} \boldsymbol{\beta}^\intercal$
of expected replicative lifespans $\lambda_i = \mathbb{E}[L \mid \xi_0 = i]$, the truncated
`(m, α)`-case formula $\boldsymbol{\hat\lambda}^\intercal =
(\mathbb{I} - \mathbb{\hat P}_0)^{-1}\boldsymbol{\hat\beta}^\intercal$, and strict monotonicity of
$\lambda_i(p, m, \alpha)$ in all four parameters $i, p, m, \alpha$.

## Main declarations

* `Papers.arxiv_2402_07111.stepJointKernel` and
  `Papers.arxiv_2402_07111.jointChainLaw`: the joint `(ξ_t, η_t)` Markov transition
  kernel on `Fin (n + 1) × Fin (n + 2)` and its path law `markovChainLaw`, projecting onto
  `motherChainLaw` (`jointChainLaw_map_fst`).
* `Papers.arxiv_2402_07111.pathLifespan`: the path-space replicative lifespan
  functional `L = ∑' t, χ_{t+1}` taking values in `ℝ≥0∞`.
* `Papers.arxiv_2402_07111.subTransMatrix`,
  `Papers.arxiv_2402_07111.stepDivExpect`, and
  `Papers.arxiv_2402_07111.expectedLifespanVec`: the truncated transition matrix
  `P₀`, expected one-step division indicator vector `β`, and fundamental-matrix solution
  `(1 - P₀)⁻¹ *ᵥ β`, together with the one-step recursion (`expectedLifespanVec_eq_add_mulVec`),
  Neumann series (`hasSum_pow_mulVec_expectedLifespanVec`), and exact path-integral identity
  (`lintegral_pathLifespan_jointChainLaw`).
* `Papers.arxiv_2402_07111.subTransMatrixMA`,
  `Papers.arxiv_2402_07111.stepDivExpectMA`,
  `Papers.arxiv_2402_07111.expectedLifespanMA`,
  `Papers.arxiv_2402_07111.subTransMatrixMATrunc`,
  `Papers.arxiv_2402_07111.stepDivExpectMATrunc`, and
  `Papers.arxiv_2402_07111.expectedLifespanMATrunc`: the `(m, α)`-case
  specialization, unconditional absorption (`perronRoot_subTransMatrixMA_lt_one`), vanishing on
  `n - m ≤ i` (`expectedLifespanMA_eq_zero_of_ge`), and truncated fundamental-matrix identity
  (`expectedLifespanMA_eq_expectedLifespanMATrunc`).
* `Papers.arxiv_2402_07111.expectedLifespanMA_strictAnti_age`,
  `Papers.arxiv_2402_07111.expectedLifespanMA_strictAnti_p`,
  `Papers.arxiv_2402_07111.expectedLifespanMA_strictAnti_m`,
  `Papers.arxiv_2402_07111.expectedLifespanMA_strictMono_alpha`, and
  `Papers.arxiv_2402_07111.prop_coup`: the four strict monotonicity inequalities of
  expected replicative lifespan, together with explicit intended-domain witnesses.

## Source correspondence

Formalizes `\label{rig}`, and `\label{coup}` of `arXiv:2402.07111`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Matrix unitInterval

namespace Papers.arxiv_2402_07111

/-! ### 1. Joint `(ξ_t, η_t)` Markov Chain and Path Replicative Lifespan -/

section JointChain

/-- Joint one-step Markov transition kernel `(ξ_t, η_t) ↦ (ξ_{t+1}, η_{t+1})` on
`Fin (n + 1) × Fin (n + 2)` updating according to `stepJointPMF` via the mother age `x.1`. -/
noncomputable def stepJointKernel (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) :
    Kernel (Fin (n + 1) × Fin (n + 2)) (Fin (n + 1) × Fin (n + 2)) :=
  Kernel.ofPMF fun x ↦ stepJointPMF n q p b x.1

lemma stepJointKernel_def (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) :
    stepJointKernel n q p b = Kernel.ofPMF fun x ↦ stepJointPMF n q p b x.1 :=
  rfl

/-- `stepJointKernel` is a genuine Markov transition kernel on `Fin (n + 1) × Fin (n + 2)`. -/
instance instIsMarkovKernelStepJointKernel (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) :
    IsMarkovKernel (stepJointKernel n q p b) := by
  rw [stepJointKernel_def]
  infer_instance

/-- Pushing `stepJointKernel` forward to its first coordinate recovers `stepKernel` at `x.1`. -/
theorem stepJointKernel_map_fst (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I)
    (x : Fin (n + 1) × Fin (n + 2)) :
    (stepJointKernel n q p b x).map Prod.fst = stepKernel n q p b x.1 := by
  rw [stepJointKernel_def, Kernel.ofPMF_apply, stepKernel_def, Kernel.ofPMF_apply,
    PMF.toMeasure_map _ _ measurable_fst]

/-- Path law of the joint `(ξ_t, η_t)` Markov chain started from `(i, Fin.last (n + 1))`. -/
noncomputable def jointChainLaw (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I)
    (i : Fin (n + 1)) : Measure (ℕ → Fin (n + 1) × Fin (n + 2)) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac (i, Fin.last (n + 1)))
    (stepJointKernel n q p b)

lemma jointChainLaw_def (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) (i : Fin (n + 1)) :
    jointChainLaw n q p b i =
      TauCeti.Probability.markovChainLaw (Measure.dirac (i, Fin.last (n + 1)))
        (stepJointKernel n q p b) :=
  rfl

/-- `jointChainLaw` is a probability measure on joint trajectory space. -/
instance instIsProbabilityMeasureJointChainLaw (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I)
    (i : Fin (n + 1)) : IsProbabilityMeasure (jointChainLaw n q p b i) := by
  rw [jointChainLaw_def]
  infer_instance

/-- The first-coordinate trajectory `(ω t).1` under `jointChainLaw` has law `motherChainLaw`. -/
theorem jointChainLaw_map_fst (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) (i : Fin (n + 1)) :
    (jointChainLaw n q p b i).map (fun ω t ↦ (ω t).1) = motherChainLaw n q p b i := by
  rw [jointChainLaw_def, motherChainLaw_def]
  have h := Measure.markovChainLaw_map_comp
    (Measure.dirac (i, Fin.last (n + 1))) (stepJointKernel n q p b) (stepKernel n q p b)
    measurable_fst (stepJointKernel_map_fst n q p b)
  rwa [Measure.map_dirac' measurable_fst] at h

/-- Path replicative lifespan `L = ∑_{t ≥ 1} χ_t` on joint trajectory space, taking values in
`ℝ≥0∞`. -/
noncomputable def pathLifespan {n : ℕ} (ω : ℕ → Fin (n + 1) × Fin (n + 2)) : ℝ≥0∞ :=
  ∑' t : ℕ, (if (ω (t + 1)).2.1 ≤ n then 1 else 0)

lemma pathLifespan_def {n : ℕ} (ω : ℕ → Fin (n + 1) × Fin (n + 2)) :
    pathLifespan ω = ∑' t : ℕ, (if (ω (t + 1)).2.1 ≤ n then 1 else 0) :=
  rfl

end JointChain

/-! ### 2. Truncated Transition Matrix, Fundamental Matrix, and Path-Integral Identity -/

section GeneralFundamentalMatrix

/-- Truncated one-step transition matrix `P₀ = (p_{ij})_{i,j=0}^{n-1}` on the transient states
`Fin n`. -/
noncomputable def subTransMatrix (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ transProb n q p b i.castSucc j.castSucc

lemma subTransMatrix_def (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) :
    subTransMatrix n q p b = fun i j ↦ transProb n q p b i.castSucc j.castSucc :=
  rfl

@[simp, grind =]
lemma subTransMatrix_apply (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) (i j : Fin n) :
    subTransMatrix n q p b i j = transProb n q p b i.castSucc j.castSucc :=
  rfl

/-- All entries of `subTransMatrix` are nonnegative. -/
theorem subTransMatrix_nonneg (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) (i j : Fin n) :
    0 ≤ subTransMatrix n q p b i j :=
  transProb_nonneg n q p b i.castSucc j.castSucc

/-- Each row sum of `subTransMatrix` equals `1 - p_{i, n}`. -/
theorem subTransMatrix_rowSum_eq (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) (i : Fin n) :
    ∑ j : Fin n, subTransMatrix n q p b i j =
      1 - transProb n q p b i.castSucc (Fin.last n) := by
  have htot := sum_transProb n q p b i.castSucc
  rw [Fin.sum_univ_castSucc] at htot
  simp only [subTransMatrix_apply]
  linarith

/-- `subTransMatrix` is row-substochastic (`Matrix.IsRowSubstochastic`). -/
theorem subTransMatrix_isRowSubstochastic (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) :
    (subTransMatrix n q p b).IsRowSubstochastic := by
  rw [Matrix.isRowSubstochastic_iff]
  refine ⟨subTransMatrix_nonneg n q p b, fun i ↦ ?_⟩
  rw [subTransMatrix_rowSum_eq]
  linarith [transProb_nonneg n q p b i.castSucc (Fin.last n)]

/-- Expected one-step division indicator vector `β_i = E[b_{i+τ}]` on `Fin n`. -/
noncomputable def stepDivExpect (n : ℕ) (q : PMF ℕ) (b : ℕ → I) : Fin n → ℝ :=
  fun i ↦ ∑' k, (q k).toReal * (b (i.1 + k) : ℝ)

lemma stepDivExpect_def (n : ℕ) (q : PMF ℕ) (b : ℕ → I) :
    stepDivExpect n q b = fun i ↦ ∑' k, (q k).toReal * (b (i.1 + k) : ℝ) :=
  rfl

@[simp, grind =]
lemma stepDivExpect_apply (n : ℕ) (q : PMF ℕ) (b : ℕ → I) (i : Fin n) :
    stepDivExpect n q b i = ∑' k, (q k).toReal * (b (i.1 + k) : ℝ) :=
  rfl

/-- All entries of `stepDivExpect` are nonnegative. -/
theorem stepDivExpect_nonneg (n : ℕ) (q : PMF ℕ) (b : ℕ → I) (i : Fin n) :
    0 ≤ stepDivExpect n q b i := by
  rw [stepDivExpect_apply]
  exact tsum_nonneg fun k ↦ mul_nonneg ENNReal.toReal_nonneg (b (i.1 + k)).2.1

/-- `stepDivExpect` equals the row sum of division probabilities `∑ j, R_{ij}(p)` for any
`p : I`. -/
theorem stepDivExpect_eq_sum_divProb (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) (i : Fin n) :
    stepDivExpect n q b i = ∑ j : Fin (n + 1), divProb n q p b i.castSucc j := by
  rw [stepDivExpect_apply, sum_divProb_of_lt q p b i.2]
  rfl

/-- All entries of `stepDivExpect` are bounded above by `1`. -/
theorem stepDivExpect_le_one (n : ℕ) (q : PMF ℕ) (b : ℕ → I) (i : Fin n) :
    stepDivExpect n q b i ≤ 1 := by
  let p0 : I := ⟨0, by constructor <;> norm_num⟩
  rw [stepDivExpect_eq_sum_divProb n q p0 b i]
  have hle : ∑ j : Fin (n + 1), divProb n q p0 b i.castSucc j ≤
      ∑ j : Fin (n + 1), transProb n q p0 b i.castSucc j := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [transProb_eq_add]
    have hnn : 0 ≤ noDivProb n q p0 b i.castSucc j := by
      rw [noDivProb_def]
      exact measureReal_nonneg
    linarith
  rwa [sum_transProb] at hle

/-- If every transient state `i : Fin n` has some positive time `t` at which
`((subTransMatrix n q p b ^ t) *ᵥ 1) i < 1`, then `perronRoot (subTransMatrix n q p b) < 1`. -/
theorem perronRoot_subTransMatrix_lt_one {n : ℕ} {q : PMF ℕ} {p : I} {b : ℕ → I}
    (habs : ∀ i : Fin n, ∃ t : ℕ, 0 < t ∧ ((subTransMatrix n q p b ^ t) *ᵥ 1) i < 1) :
    Matrix.perronRoot (subTransMatrix n q p b) < 1 := by
  refine Matrix.perronRoot_lt_one_of_forall_exists_pow_rowSum_lt_one
    (subTransMatrix_isRowSubstochastic n q p b) fun i ↦ ?_
  obtain ⟨t, ht, hlt⟩ := habs i
  refine ⟨t, ht, ?_⟩
  simpa [Matrix.mulVec, dotProduct] using hlt

private lemma exists_pow_rowSum_lt_one_of_exists_pos_inflow {n : ℕ} {q : PMF ℕ} {p : I}
    {b : ℕ → I} (hq : ∃ k : ℕ, 0 < k ∧ 0 < (q k).toReal)
    (hb : ∀ r : ℕ, 0 < r → (b r : ℝ) < 1) :
    ∀ i : Fin n, ∃ t : ℕ, 0 < t ∧ ((subTransMatrix n q p b ^ t) *ᵥ 1) i < 1 := by
  obtain ⟨k, hk_pos, hqk_pos⟩ := hq
  let P := subTransMatrix n q p b
  have hP : P.IsRowSubstochastic := subTransMatrix_isRowSubstochastic n q p b
  intro i
  suffices h : ∀ d : ℕ, ∀ i : Fin n, n - i.1 ≤ d → ∃ t : ℕ, 0 < t ∧ ((P ^ t) *ᵥ 1) i < 1 from
    h (n - i.1) i le_rfl
  intro d
  induction d with
  | zero =>
    intro i hid
    omega
  | succ d ih =>
    intro i hid
    have hterm_pos : 0 < (q k).toReal * (1 - (b (i.1 + k) : ℝ)) :=
      mul_pos hqk_pos (sub_pos.mpr (hb (i.1 + k) (by omega)))
    by_cases hreach : n ≤ i.1 + k
    · have hnoDiv_pos : 0 < noDivProb n q p b i.castSucc (Fin.last n) := by
        rw [(prop_MC_absorbing q p b i.2 (Fin.val_last n)).1]
        let f : ℕ → ℝ := fun r ↦ if n ≤ r then (q (r - i.1)).toReal * (1 - (b r : ℝ)) else 0
        have hf_nn : ∀ r : ℕ, 0 ≤ f r := fun r ↦ by
          dsimp [f]
          split_ifs
          · exact mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (b r).2.2)
          · exact le_rfl
        have hf_sum : Summable f := by
          rw [← summable_nat_add_iff i.1]
          refine Summable.of_nonneg_of_le (fun r ↦ hf_nn (r + i.1)) (fun r ↦ ?_)
            (ENNReal.summable_toReal q.tsum_coe_ne_top)
          dsimp [f]
          split_ifs
          · rw [Nat.add_sub_cancel]
            exact mul_le_of_le_one_right ENNReal.toReal_nonneg (by linarith [(b (r + i.1)).2.1])
          · exact ENNReal.toReal_nonneg
        have hfik : f (i.1 + k) = (q k).toReal * (1 - (b (i.1 + k) : ℝ)) := by
          dsimp [f]
          rw [ite_eq_left hreach, Nat.add_sub_cancel_left]
        exact lt_of_lt_of_le (hfik ▸ hterm_pos) (hf_sum.le_tsum (i.1 + k) fun r _ ↦ hf_nn r)
      have hdiv_nn : 0 ≤ divProb n q p b i.castSucc (Fin.last n) := by
        rw [divProb_def]; exact measureReal_nonneg
      have htrans_pos : 0 < transProb n q p b i.castSucc (Fin.last n) := by
        rw [transProb_eq_add]; linarith
      refine ⟨1, Nat.one_pos, ?_⟩
      rw [pow_one]
      have hrow : (P *ᵥ 1) i = ∑ j : Fin n, P i j := by simp [Matrix.mulVec, dotProduct]
      rw [hrow, subTransMatrix_rowSum_eq]
      linarith
    · have hik_lt : i.1 + k < n := not_le.mp hreach
      let i' : Fin n := ⟨i.1 + k, hik_lt⟩
      have hi'_val : i'.1 = i.1 + k := rfl
      have hnoDiv_pos : 0 < noDivProb n q p b i.castSucc i'.castSucc := by
        have hmc := (prop_MC_le q p b (i := i.castSucc) (j := i'.castSucc)
          (by simp [i']) hik_lt).1
        rw [hmc]
        simpa [hi'_val, Nat.add_sub_cancel_left] using hterm_pos
      have hdiv_nn : 0 ≤ divProb n q p b i.castSucc i'.castSucc := by
        rw [divProb_def]; exact measureReal_nonneg
      have hP_pos : 0 < P i i' := by
        change 0 < transProb n q p b i.castSucc i'.castSucc
        rw [transProb_eq_add]; linarith
      obtain ⟨t, _, ht_lt⟩ := ih i' (by omega)
      refine ⟨t + 1, Nat.succ_pos t, ?_⟩
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      have hvec_le : ∀ j : Fin n, ((P ^ t) *ᵥ 1) j ≤ 1 := fun j ↦ by
        simpa [Matrix.mulVec, dotProduct] using (hP.pow t).rowSum_le_one j
      have hsum_lt : (P *ᵥ ((P ^ t) *ᵥ 1)) i < ∑ j : Fin n, P i j := by
        rw [Matrix.mulVec]
        refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i', Finset.mem_univ i', ?_⟩
        · exact mul_le_of_le_one_right (hP.nonneg i j) (hvec_le j)
        · exact mul_lt_of_lt_one_right hP_pos ht_lt
      exact hsum_lt.trans_le (hP.rowSum_le_one i)

/-- If the inflow distribution `q` assigns positive probability to at least one positive jump
`k > 0` and every positive biological age `r > 0` has non-unit division probability `b r < 1`, then
every state reaches senescence with positive probability and `perronRoot (subTransMatrix) < 1`. -/
theorem perronRoot_subTransMatrix_lt_one_of_exists_pos_inflow {n : ℕ} {q : PMF ℕ} {p : I}
    {b : ℕ → I} (hq : ∃ k : ℕ, 0 < k ∧ 0 < (q k).toReal)
    (hb : ∀ r : ℕ, 0 < r → (b r : ℝ) < 1) :
    Matrix.perronRoot (subTransMatrix n q p b) < 1 :=
  perronRoot_subTransMatrix_lt_one (exists_pow_rowSum_lt_one_of_exists_pos_inflow hq hb)

/-- Fundamental-matrix expected replicative lifespan vector `(I - P₀)⁻¹ β` on `Fin n`. -/
noncomputable def expectedLifespanVec (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) : Fin n → ℝ :=
  (1 - subTransMatrix n q p b)⁻¹ *ᵥ stepDivExpect n q b

lemma expectedLifespanVec_def (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) :
    expectedLifespanVec n q p b = (1 - subTransMatrix n q p b)⁻¹ *ᵥ stepDivExpect n q b :=
  rfl

/-- All entries of `expectedLifespanVec` are nonnegative whenever `perronRoot P₀ < 1`. -/
theorem expectedLifespanVec_nonneg {n : ℕ} {q : PMF ℕ} {p : I} {b : ℕ → I}
    (hρ : Matrix.perronRoot (subTransMatrix n q p b) < 1) (i : Fin n) :
    0 ≤ expectedLifespanVec n q p b i := by
  rw [expectedLifespanVec_def, Matrix.mulVec]
  refine Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ (stepDivExpect_nonneg n q b j)
  exact Matrix.inv_one_sub_nonneg_of_perronRoot_lt_one (subTransMatrix_nonneg n q p b) hρ i j

/-- One-step recursion `λ = β + P₀ λ` whenever `perronRoot P₀ < 1`. -/
theorem expectedLifespanVec_eq_add_mulVec {n : ℕ} {q : PMF ℕ} {p : I} {b : ℕ → I}
    (hρ : Matrix.perronRoot (subTransMatrix n q p b) < 1) :
    expectedLifespanVec n q p b =
      stepDivExpect n q b + subTransMatrix n q p b *ᵥ expectedLifespanVec n q p b := by
  have hunit : IsUnit ((1 : Matrix (Fin n) (Fin n) ℝ) - subTransMatrix n q p b) :=
    Matrix.isUnit_one_sub_of_perronRoot_lt_one hρ
  have hdet : IsUnit ((1 : Matrix (Fin n) (Fin n) ℝ) - subTransMatrix n q p b).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hmul : (1 - subTransMatrix n q p b) *ᵥ expectedLifespanVec n q p b =
      stepDivExpect n q b := by
    rw [expectedLifespanVec_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hmul
  ext i
  have hi := congrFun hmul i
  simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢
  linarith

/-- Componentwise one-step recursion `λ_i = β_i + ∑_{j < n} p_{ij} λ_j` whenever
`perronRoot P₀ < 1`. -/
theorem expectedLifespanVec_apply_eq {n : ℕ} {q : PMF ℕ} {p : I} {b : ℕ → I}
    (hρ : Matrix.perronRoot (subTransMatrix n q p b) < 1) (i : Fin n) :
    expectedLifespanVec n q p b i =
      stepDivExpect n q b i +
        ∑ j : Fin n, subTransMatrix n q p b i j * expectedLifespanVec n q p b j := by
  have h := congrFun (expectedLifespanVec_eq_add_mulVec hρ) i
  simpa [Matrix.mulVec, dotProduct] using h

/-- Uniqueness of the solution to the one-step recursion `v = β + P₀ v` whenever
`perronRoot P₀ < 1`. -/
theorem eq_expectedLifespanVec_of_eq_add_mulVec {n : ℕ} {q : PMF ℕ} {p : I} {b : ℕ → I}
    (hρ : Matrix.perronRoot (subTransMatrix n q p b) < 1) {v : Fin n → ℝ}
    (hv : v = stepDivExpect n q b + subTransMatrix n q p b *ᵥ v) :
    v = expectedLifespanVec n q p b := by
  have hunit : IsUnit ((1 : Matrix (Fin n) (Fin n) ℝ) - subTransMatrix n q p b) :=
    Matrix.isUnit_one_sub_of_perronRoot_lt_one hρ
  have hdet : IsUnit ((1 : Matrix (Fin n) (Fin n) ℝ) - subTransMatrix n q p b).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hsub : (1 - subTransMatrix n q p b) *ᵥ v = stepDivExpect n q b := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    ext i
    have hi := congrFun hv i
    simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢
    linarith
  calc
    v = ((1 - subTransMatrix n q p b)⁻¹ * (1 - subTransMatrix n q p b)) *ᵥ v := by
      rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    _ = (1 - subTransMatrix n q p b)⁻¹ *ᵥ ((1 - subTransMatrix n q p b) *ᵥ v) := by
      rw [Matrix.mulVec_mulVec]
    _ = expectedLifespanVec n q p b := by rw [hsub, expectedLifespanVec_def]

/-- Vector Neumann series `∑' t, (P₀ ^ t) *ᵥ β = expectedLifespanVec` whenever
`perronRoot P₀ < 1`. -/
theorem hasSum_pow_mulVec_expectedLifespanVec {n : ℕ} {q : PMF ℕ} {p : I} {b : ℕ → I}
    (hρ : Matrix.perronRoot (subTransMatrix n q p b) < 1) :
    HasSum (fun t : ℕ ↦ (subTransMatrix n q p b ^ t) *ᵥ stepDivExpect n q b)
      (expectedLifespanVec n q p b) := by
  have hmat := Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one hρ
  rw [Pi.hasSum]
  intro i
  have hrow : ∀ j : Fin n, HasSum (fun t : ℕ ↦ (subTransMatrix n q p b ^ t) i j *
      stepDivExpect n q b j) ((1 - subTransMatrix n q p b)⁻¹ i j * stepDivExpect n q b j) :=
    fun j ↦ ((Pi.hasSum.mp (Pi.hasSum.mp hmat i) j).mul_right (stepDivExpect n q b j))
  simpa only [Matrix.mulVec, dotProduct, expectedLifespanVec_def, Finset.sum_apply] using
    hasSum_sum fun j _ ↦ hrow j

/-- Componentwise Neumann series `∑' t, ((P₀ ^ t) *ᵥ β) i = expectedLifespanVec i` whenever
`perronRoot P₀ < 1`. -/
theorem hasSum_pow_mulVec_expectedLifespanVec_apply {n : ℕ} {q : PMF ℕ} {p : I} {b : ℕ → I}
    (hρ : Matrix.perronRoot (subTransMatrix n q p b) < 1) (i : Fin n) :
    HasSum (fun t : ℕ ↦ ((subTransMatrix n q p b ^ t) *ᵥ stepDivExpect n q b) i)
      (expectedLifespanVec n q p b i) :=
  Pi.hasSum.mp (hasSum_pow_mulVec_expectedLifespanVec hρ) i

private lemma stepKernel_absorbing_pow (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) (t : ℕ) :
    (stepKernel n q p b ^ t) (Fin.last n) = Measure.dirac (Fin.last n) := by
  induction t with
  | zero =>
    rw [pow_zero]
    exact Kernel.id_apply (Fin.last n)
  | succ t ih =>
    rw [add_comm t 1, Kernel.pow_add, pow_one, Kernel.comp_apply, ih,
      Measure.dirac_bind (Kernel.measurable _)]
    rw [stepKernel_def, Kernel.ofPMF_apply, stepJointPMF_absorbing, PMF.pure_map,
      PMF.toMeasure_pure]

private lemma stepKernel_pow_apply_castSucc (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I)
    (t : ℕ) (i j : Fin n) :
    (stepKernel n q p b ^ t) i.castSucc {j.castSucc} =
      ENNReal.ofReal ((subTransMatrix n q p b ^ t) i j) := by
  induction t generalizing i j with
  | zero =>
    rw [pow_zero, pow_zero]
    change (Kernel.id : Kernel (Fin (n + 1)) (Fin (n + 1))) i.castSucc {j.castSucc} =
      ENNReal.ofReal ((1 : Matrix (Fin n) (Fin n) ℝ) i j)
    rw [Kernel.id_apply, Measure.dirac_apply' _ (measurableSet_singleton _), Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  | succ t ih =>
    rw [Kernel.pow_add, pow_one, Kernel.comp_apply' _ _ _ (measurableSet_singleton _),
      lintegral_fintype, Fin.sum_univ_castSucc]
    have hlast : (stepKernel n q p b ^ t) (Fin.last n) {j.castSucc} *
        stepKernel n q p b i.castSucc {Fin.last n} = 0 := by
      rw [stepKernel_absorbing_pow, Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_notMem (by
          rw [Set.mem_singleton_iff]
          exact (Fin.castSucc_ne_last j).symm), zero_mul]
    rw [hlast, add_zero]
    have hstep : ∀ k : Fin n,
        (stepKernel n q p b ^ t) k.castSucc {j.castSucc} *
          stepKernel n q p b i.castSucc {k.castSucc} =
        ENNReal.ofReal (subTransMatrix n q p b i k * (subTransMatrix n q p b ^ t) k j) := by
      intro k
      have hk_trans : stepKernel n q p b i.castSucc {k.castSucc} =
          ENNReal.ofReal (subTransMatrix n q p b i k) := by
        rw [subTransMatrix_apply, transProb_eq_stepKernel_real, measureReal_def,
          ENNReal.ofReal_toReal (measure_ne_top _ _)]
      rw [ih k j, hk_trans, mul_comm,
        ← ENNReal.ofReal_mul (subTransMatrix_nonneg n q p b i k)]
    simp_rw [hstep]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ mul_nonneg
      (subTransMatrix_nonneg n q p b i k)
      (Matrix.pow_apply_nonneg (subTransMatrix_nonneg n q p b) t k j))]
    rw [pow_succ', Matrix.mul_apply]

private lemma lintegral_divisionInd_stepJointKernel (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I)
    (y : Fin (n + 1) × Fin (n + 2)) :
    (∫⁻ x, (if x.2.1 ≤ n then (1 : ℝ≥0∞) else 0) ∂stepJointKernel n q p b y) =
      ENNReal.ofReal (if hy : y.1.1 < n then stepDivExpect n q b ⟨y.1.1, hy⟩ else 0) := by
  have hind : (fun x : Fin (n + 1) × Fin (n + 2) ↦ if x.2.1 ≤ n then (1 : ℝ≥0∞) else 0) =
      Set.indicator {x : Fin (n + 1) × Fin (n + 2) | x.2.1 ≤ n} 1 := by
    ext x
    simp [Set.indicator_apply]
  rw [stepJointKernel_def, Kernel.ofPMF_apply, hind, lintegral_indicator_one
    (Set.toFinite _).measurableSet]
  have hreal : (stepJointPMF n q p b y.1).toMeasure {x | x.2.1 ≤ n} =
      ENNReal.ofReal ((stepJointPMF n q p b y.1).toMeasure.real {x | x.2.1 ≤ n}) := by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hreal]
  congr 1
  have hset : ({x : Fin (n + 1) × Fin (n + 2) | x.2.1 ≤ n} : Set _) =
      ⋃ k ∈ (Finset.univ : Finset (Fin (n + 1))), {x | x.1 = k ∧ x.2.1 ≤ n} := by
    ext x
    simp
  have hsum_div : (stepJointPMF n q p b y.1).toMeasure.real {x | x.2.1 ≤ n} =
      ∑ k : Fin (n + 1), divProb n q p b y.1 k := by
    rw [hset, measureReal_biUnion_finset (s := Finset.univ)
      (h := fun k _ ↦ measure_ne_top _ _)]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [divProb_def]
    · intro a _ b' _ hab
      exact Set.disjoint_left.mpr fun x ⟨hx1, _⟩ ⟨hx2, _⟩ ↦ hab (hx1.symm.trans hx2)
    · intro k _
      exact (Set.toFinite _).measurableSet
  rw [hsum_div]
  by_cases hy : y.1.1 < n
  · rw [dite_eq_left hy]
    exact (stepDivExpect_eq_sum_divProb n q p b ⟨y.1.1, hy⟩).symm
  · rw [dite_eq_right hy]
    have hlast : y.1 = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
    rw [hlast]
    exact Finset.sum_eq_zero fun k _ ↦ divProb_absorbing_row n q p b k

/-- Expected division indicator at time `t + 1` under `jointChainLaw`. -/
theorem lintegral_step_jointChainLaw (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I)
    (i : Fin (n + 1)) (t : ℕ) :
    (∫⁻ ω, (if (ω (t + 1)).2.1 ≤ n then (1 : ℝ≥0∞) else 0) ∂jointChainLaw n q p b i) =
      ENNReal.ofReal
        (if hi : i.1 < n then ((subTransMatrix n q p b ^ t) *ᵥ stepDivExpect n q b) ⟨i.1, hi⟩
          else 0) := by
  let g : Fin (n + 1) × Fin (n + 2) → ℝ≥0∞ := fun x ↦ if x.2.1 ≤ n then 1 else 0
  have hg_meas : Measurable g := measurable_of_countable g
  have hmap1 : (∫⁻ ω, g (ω (t + 1)) ∂jointChainLaw n q p b i) =
      ∫⁻ x, g x ∂((jointChainLaw n q p b i).map (fun ω ↦ ω (t + 1))) :=
    (lintegral_map hg_meas (measurable_pi_apply (t + 1))).symm
  have heval : (jointChainLaw n q p b i).map (fun ω ↦ ω (t + 1)) =
      (stepJointKernel n q p b) ∘ₘ ((jointChainLaw n q p b i).map (fun ω ↦ ω t)) := by
    rw [jointChainLaw_def]
    exact TauCeti.Probability.markovChainLaw_map_eval_succ _ _ t
  rw [hmap1, heval,
    Measure.lintegral_bind (stepJointKernel n q p b).aemeasurable hg_meas.aemeasurable]
  simp_rw [g, lintegral_divisionInd_stepJointKernel]
  let h : Fin (n + 1) → ℝ≥0∞ :=
    fun z ↦ ENNReal.ofReal (if hz : z.1 < n then stepDivExpect n q b ⟨z.1, hz⟩ else 0)
  have hh_meas : Measurable h := measurable_of_countable h
  change (∫⁻ y, h (Prod.fst y) ∂((jointChainLaw n q p b i).map (fun ω ↦ ω t))) = _
  rw [← lintegral_map hh_meas measurable_fst, Measure.map_map measurable_fst
    (measurable_pi_apply t)]
  have hmst : ((jointChainLaw n q p b i).map (Prod.fst ∘ fun ω ↦ ω t)) =
      (stepKernel n q p b ^ t) i := by
    have hfst := jointChainLaw_map_fst n q p b i
    have hcomp2 : (Prod.fst ∘ fun ω : ℕ → Fin (n + 1) × Fin (n + 2) ↦ ω t) =
        (fun ξ : ℕ → Fin (n + 1) ↦ ξ t) ∘ (fun ω s ↦ (ω s).1) := rfl
    rw [hcomp2, ← Measure.map_map (measurable_pi_apply t) (by fun_prop), hfst, motherChainLaw_def,
      Measure.markovChainLaw_map_eval, Measure.dirac_bind (Kernel.measurable _)]
  rw [hmst, lintegral_fintype, Fin.sum_univ_castSucc]
  have hlast_zero : h (Fin.last n) * (stepKernel n q p b ^ t) i {Fin.last n} = 0 := by
    simp [h]
  rw [hlast_zero, add_zero]
  by_cases hi : i.1 < n
  · rw [dite_eq_left hi]
    let i' : Fin n := ⟨i.1, hi⟩
    have hi'_cast : i'.castSucc = i := Fin.ext rfl
    have hterm : ∀ j : Fin n,
        h j.castSucc * (stepKernel n q p b ^ t) i {j.castSucc} =
          ENNReal.ofReal ((subTransMatrix n q p b ^ t) i' j * stepDivExpect n q b j) := by
      intro j
      rw [← hi'_cast, stepKernel_pow_apply_castSucc]
      simp only [h, Fin.val_castSucc, dite_eq_left j.2, Fin.eta]
      rw [mul_comm, ← ENNReal.ofReal_mul (Matrix.pow_apply_nonneg
        (subTransMatrix_nonneg n q p b) t i' j)]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg
      (Matrix.pow_apply_nonneg (subTransMatrix_nonneg n q p b) t i' j)
      (stepDivExpect_nonneg n q b j))]
    rfl
  · rw [dite_eq_right hi]
    have hlast_i : i = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
    rw [hlast_i]
    simp only [ENNReal.ofReal_zero]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [stepKernel_absorbing_pow, Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_notMem (by
        rw [Set.mem_singleton_iff]
        exact (Fin.castSucc_ne_last j).symm), mul_zero]

/-- Unconditional series representation of the expected path replicative lifespan
`E_i[L] = ∑' t, P_i(χ_{t+1} = 1)` in `ℝ≥0∞`. -/
theorem lintegral_pathLifespan_jointChainLaw_eq_tsum (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I)
    (i : Fin (n + 1)) :
    (∫⁻ ω, pathLifespan ω ∂jointChainLaw n q p b i) =
      ∑' t : ℕ, ENNReal.ofReal
        (if hi : i.1 < n then ((subTransMatrix n q p b ^ t) *ᵥ stepDivExpect n q b) ⟨i.1, hi⟩
          else 0) := by
  simp_rw [pathLifespan_def]
  have hmeas : ∀ t : ℕ,
      AEMeasurable (fun ω : ℕ → Fin (n + 1) × Fin (n + 2) ↦
        if (ω (t + 1)).2.1 ≤ n then (1 : ℝ≥0∞) else 0) (jointChainLaw n q p b i) := by
    intro t
    have hg : Measurable (fun x : Fin (n + 1) × Fin (n + 2) ↦
        if x.2.1 ≤ n then (1 : ℝ≥0∞) else 0) := measurable_of_countable _
    exact (hg.comp (measurable_pi_apply (t + 1))).aemeasurable
  rw [lintegral_tsum hmeas]
  exact tsum_congr (lintegral_step_jointChainLaw n q p b i)

/-- **Path-integral identity for expected replicative lifespan**: whenever
`perronRoot (subTransMatrix n q p b) < 1`, the `ℝ≥0∞`-integral of `pathLifespan` under
`jointChainLaw n q p b i` equals `ENNReal.ofReal (expectedLifespanVec n q p b i)` for `i < n` and
`0` for `i = n`. -/
theorem lintegral_pathLifespan_jointChainLaw {n : ℕ} {q : PMF ℕ} {p : I} {b : ℕ → I}
    (hρ : Matrix.perronRoot (subTransMatrix n q p b) < 1) (i : Fin (n + 1)) :
    (∫⁻ ω, pathLifespan ω ∂jointChainLaw n q p b i) =
      ENNReal.ofReal (if hi : i.1 < n then expectedLifespanVec n q p b ⟨i.1, hi⟩ else 0) := by
  rw [lintegral_pathLifespan_jointChainLaw_eq_tsum]
  by_cases hi : i.1 < n
  · simp only [dite_eq_left hi]
    let i' : Fin n := ⟨i.1, hi⟩
    have hsum := hasSum_pow_mulVec_expectedLifespanVec_apply hρ i'
    have hnn : ∀ t : ℕ, 0 ≤ ((subTransMatrix n q p b ^ t) *ᵥ stepDivExpect n q b) i' := fun t ↦ by
      rw [Matrix.mulVec]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg
        (Matrix.pow_apply_nonneg (subTransMatrix_nonneg n q p b) t i' j)
        (stepDivExpect_nonneg n q b j)
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum.summable, hsum.tsum_eq]
  · simp [dite_eq_right hi]

end GeneralFundamentalMatrix

/-! ### 3. The `(m, α)`-Case Specialization -/

section MACase

/-- Truncated one-step transition matrix `P₀(n, m, p, α)` on `Fin n` in the `(m, α)`-case. -/
noncomputable def subTransMatrixMA (n m : ℕ) (p : I) (α : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  subTransMatrix n (PMF.pure m) p (divProbMAUnit n α)

lemma subTransMatrixMA_def (n m : ℕ) (p : I) (α : ℝ) :
    subTransMatrixMA n m p α = subTransMatrix n (PMF.pure m) p (divProbMAUnit n α) :=
  rfl

@[simp, grind =]
lemma subTransMatrixMA_apply (n m : ℕ) (p : I) (α : ℝ) (i j : Fin n) :
    subTransMatrixMA n m p α i j = transProbMA n m p α i.castSucc j.castSucc :=
  rfl

/-- All entries of `subTransMatrixMA` are nonnegative. -/
theorem subTransMatrixMA_nonneg (n m : ℕ) (p : I) (α : ℝ) (i j : Fin n) :
    0 ≤ subTransMatrixMA n m p α i j :=
  subTransMatrix_nonneg n (PMF.pure m) p (divProbMAUnit n α) i j

/-- `subTransMatrixMA` is row-substochastic (`Matrix.IsRowSubstochastic`). -/
theorem subTransMatrixMA_isRowSubstochastic (n m : ℕ) (p : I) (α : ℝ) :
    (subTransMatrixMA n m p α).IsRowSubstochastic :=
  subTransMatrix_isRowSubstochastic n (PMF.pure m) p (divProbMAUnit n α)

/-- In the `(m, α)`-case with `0 ≤ α`, rows `i ≥ n - m` of `subTransMatrixMA` vanish
identically. -/
theorem subTransMatrixMA_eq_zero_of_ge {n m : ℕ} (p : I) {α : ℝ} (hα : 0 ≤ α)
    {i : Fin n} (hi : n - m ≤ i.1) (j : Fin n) :
    subTransMatrixMA n m p α i j = 0 := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.2
  rw [subTransMatrixMA_apply]
  exact transProbMA_eq_zero_of_ge_of_lt p hn hα hi j.2

/-- Explicit formula for `subTransMatrixMA n m p α i j` when `i < n - m` and `0 ≤ α`. -/
theorem subTransMatrixMA_of_lt {n m : ℕ} (p : I) {α : ℝ} (hα : 0 ≤ α)
    {i : Fin n} (hi : i.1 < n - m) (j : Fin n) :
    subTransMatrixMA n m p α i j =
      (if j.1 = i.1 + m then (((i.1 + m : ℕ) : ℝ) / (n : ℝ)) ^ α else 0) +
        (1 - (((i.1 + m : ℕ) : ℝ) / (n : ℝ)) ^ α) * binomWeight (i.1 + m) j.1 (p : ℝ) := by
  rw [subTransMatrixMA_apply, transProbMA_eq_add, noDivProbMA_of_lt p hα hi,
    divTransProbMA_of_lt p hα hi]
  simp only [Fin.val_castSucc]

/-- Expected one-step division indicator vector `β(n, m, α)` on `Fin n` in the `(m, α)`-case. -/
noncomputable def stepDivExpectMA (n m : ℕ) (α : ℝ) : Fin n → ℝ :=
  stepDivExpect n (PMF.pure m) (divProbMAUnit n α)

lemma stepDivExpectMA_def (n m : ℕ) (α : ℝ) :
    stepDivExpectMA n m α = stepDivExpect n (PMF.pure m) (divProbMAUnit n α) :=
  rfl

@[simp, grind =]
lemma stepDivExpectMA_apply (n m : ℕ) (α : ℝ) (i : Fin n) :
    stepDivExpectMA n m α i = (divProbMAUnit n α (i.1 + m) : ℝ) := by
  rw [stepDivExpectMA_def, stepDivExpect_apply, tsum_eq_single m]
  · simp
  · intro k hk
    rw [PMF.pure_apply_of_ne _ _ hk, ENNReal.toReal_zero, zero_mul]

/-- All entries of `stepDivExpectMA` are nonnegative. -/
theorem stepDivExpectMA_nonneg (n m : ℕ) (α : ℝ) (i : Fin n) :
    0 ≤ stepDivExpectMA n m α i :=
  stepDivExpect_nonneg n (PMF.pure m) (divProbMAUnit n α) i

/-- All entries of `stepDivExpectMA` are at most `1`. -/
theorem stepDivExpectMA_le_one (n m : ℕ) (α : ℝ) (i : Fin n) :
    stepDivExpectMA n m α i ≤ 1 :=
  stepDivExpect_le_one n (PMF.pure m) (divProbMAUnit n α) i

/-- For `0 ≤ α`, `stepDivExpectMA n m α i = divProbMA n α (i.1 + m)`. -/
theorem stepDivExpectMA_eq_divProbMA {n m : ℕ} {α : ℝ} (hα : 0 ≤ α) (i : Fin n) :
    stepDivExpectMA n m α i = divProbMA n α (i.1 + m) := by
  rw [stepDivExpectMA_apply, coe_divProbMAUnit_of_nonneg hα]

/-- For `0 ≤ α` and `n - m ≤ i`, `stepDivExpectMA n m α i = 0`. -/
theorem stepDivExpectMA_of_ge {n m : ℕ} {α : ℝ} (hα : 0 ≤ α) {i : Fin n} (hi : n - m ≤ i.1) :
    stepDivExpectMA n m α i = 0 := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.2
  rw [stepDivExpectMA_eq_divProbMA hα]
  exact divProbMA_eq_zero_of_ge hn α (by omega)

/-- For `0 ≤ α` and `i < n - m`, `stepDivExpectMA n m α i = 1 - ((i + m) / n) ^ α`. -/
theorem stepDivExpectMA_of_lt {n m : ℕ} {α : ℝ} (hα : 0 ≤ α) {i : Fin n} (hi : i.1 < n - m) :
    stepDivExpectMA n m α i = 1 - (((i.1 + m : ℕ) : ℝ) / (n : ℝ)) ^ α := by
  rw [stepDivExpectMA_eq_divProbMA hα, divProbMA_of_le (by omega)]

private lemma divProbMAUnit_lt_one_of_pos {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : 0 ≤ α)
    {r : ℕ} (hr : 0 < r) : (divProbMAUnit n α r : ℝ) < 1 := by
  rw [coe_divProbMAUnit_of_nonneg hα]
  by_cases hrn : r ≤ n
  · rw [divProbMA_of_le hrn, sub_lt_self_iff]
    exact Real.rpow_pos_of_pos (div_pos (Nat.cast_pos.mpr hr) (Nat.cast_pos.mpr hn)) α
  · rw [divProbMA_of_gt (not_le.mp hrn)]
    norm_num

/-- In the `(m, α)`-case with `0 < m` and `0 ≤ α`, the truncated transition matrix
`subTransMatrixMA n m p α` always has Perron root strictly less than `1`. -/
theorem perronRoot_subTransMatrixMA_lt_one {n m : ℕ} (hm : 0 < m) (p : I) {α : ℝ}
    (hα : 0 ≤ α) :
    Matrix.perronRoot (subTransMatrixMA n m p α) < 1 := by
  cases n with
  | zero =>
    rw [Matrix.perronRoot_eq_zero_of_isEmpty]
    exact zero_lt_one
  | succ n' =>
    rw [subTransMatrixMA_def]
    exact perronRoot_subTransMatrix_lt_one_of_exists_pos_inflow ⟨m, hm, by simp⟩
      fun r hr ↦ divProbMAUnit_lt_one_of_pos (Nat.succ_pos n') hα hr

/-- Expected replicative lifespan vector `λ(p, m, α) = (I - P₀)⁻¹ β` on `Fin n` in the
`(m, α)`-case. -/
noncomputable def expectedLifespanMA (n m : ℕ) (p : I) (α : ℝ) : Fin n → ℝ :=
  expectedLifespanVec n (PMF.pure m) p (divProbMAUnit n α)

lemma expectedLifespanMA_def (n m : ℕ) (p : I) (α : ℝ) :
    expectedLifespanMA n m p α = expectedLifespanVec n (PMF.pure m) p (divProbMAUnit n α) :=
  rfl

/-- All entries of `expectedLifespanMA` are nonnegative for `0 < m` and `0 ≤ α`. -/
theorem expectedLifespanMA_nonneg {n m : ℕ} (hm : 0 < m) (p : I) {α : ℝ} (hα : 0 ≤ α)
    (i : Fin n) :
    0 ≤ expectedLifespanMA n m p α i :=
  expectedLifespanVec_nonneg (perronRoot_subTransMatrixMA_lt_one hm p hα) i

/-- One-step recursion `λ = β + P₀ λ` in the `(m, α)`-case for `0 < m` and `0 ≤ α`. -/
theorem expectedLifespanMA_eq_add_mulVec {n m : ℕ} (hm : 0 < m) (p : I) {α : ℝ} (hα : 0 ≤ α) :
    expectedLifespanMA n m p α =
      stepDivExpectMA n m α + subTransMatrixMA n m p α *ᵥ expectedLifespanMA n m p α :=
  expectedLifespanVec_eq_add_mulVec (perronRoot_subTransMatrixMA_lt_one hm p hα)

/-- For `n - m ≤ i`, `0 < m`, and `0 ≤ α`, the expected replicative lifespan `λ_i` vanishes. -/
theorem expectedLifespanMA_eq_zero_of_ge {n m : ℕ} (hm : 0 < m) (p : I) {α : ℝ} (hα : 0 ≤ α)
    {i : Fin n} (hi : n - m ≤ i.1) :
    expectedLifespanMA n m p α i = 0 := by
  have h := congrFun (expectedLifespanMA_eq_add_mulVec hm p hα) i
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct] at h
  rw [stepDivExpectMA_of_ge hα hi, zero_add] at h
  have hsum : ∑ j : Fin n, subTransMatrixMA n m p α i j * expectedLifespanMA n m p α j = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [subTransMatrixMA_eq_zero_of_ge p hα hi j, zero_mul]
  rwa [hsum] at h

/-- Neumann series representation of `expectedLifespanMA` for `0 < m` and `0 ≤ α`. -/
theorem hasSum_pow_mulVec_expectedLifespanMA {n m : ℕ} (hm : 0 < m) (p : I) {α : ℝ}
    (hα : 0 ≤ α) :
    HasSum (fun t : ℕ ↦ (subTransMatrixMA n m p α ^ t) *ᵥ stepDivExpectMA n m α)
      (expectedLifespanMA n m p α) :=
  hasSum_pow_mulVec_expectedLifespanVec (perronRoot_subTransMatrixMA_lt_one hm p hα)

/-- Path-integral identity specialized to the `(m, α)`-case for `0 < m` and `0 ≤ α`. -/
theorem lintegral_pathLifespan_jointChainLaw_MA {n m : ℕ} (hm : 0 < m) (p : I) {α : ℝ}
    (hα : 0 ≤ α) (i : Fin (n + 1)) :
    (∫⁻ ω, pathLifespan ω ∂jointChainLaw n (PMF.pure m) p (divProbMAUnit n α) i) =
      ENNReal.ofReal (if hi : i.1 < n then expectedLifespanMA n m p α ⟨i.1, hi⟩ else 0) :=
  lintegral_pathLifespan_jointChainLaw (perronRoot_subTransMatrixMA_lt_one hm p hα) i

/-- Further truncated transition matrix `\hat P₀ = (p_{ij})_{i,j=0}^{n - m - 1}` on
`Fin (n - m)` in the `(m, α)`-case. -/
noncomputable def subTransMatrixMATrunc (n m : ℕ) (p : I) (α : ℝ) :
    Matrix (Fin (n - m)) (Fin (n - m)) ℝ :=
  fun i j ↦ transProbMA n m p α ⟨i.1, by omega⟩ ⟨j.1, by omega⟩

lemma subTransMatrixMATrunc_def (n m : ℕ) (p : I) (α : ℝ) :
    subTransMatrixMATrunc n m p α =
      fun i j ↦ transProbMA n m p α ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ :=
  rfl

@[simp, grind =]
lemma subTransMatrixMATrunc_apply (n m : ℕ) (p : I) (α : ℝ) (i j : Fin (n - m)) :
    subTransMatrixMATrunc n m p α i j = transProbMA n m p α ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ :=
  rfl

/-- All entries of `subTransMatrixMATrunc` are nonnegative. -/
theorem subTransMatrixMATrunc_nonneg (n m : ℕ) (p : I) (α : ℝ) (i j : Fin (n - m)) :
    0 ≤ subTransMatrixMATrunc n m p α i j := by
  rw [subTransMatrixMATrunc_apply, transProbMA_def]
  exact transProb_nonneg n (PMF.pure m) p (divProbMAUnit n α) _ _

/-- `subTransMatrixMATrunc` is row-substochastic (`Matrix.IsRowSubstochastic`). -/
theorem subTransMatrixMATrunc_isRowSubstochastic (n m : ℕ) (p : I) (α : ℝ) :
    (subTransMatrixMATrunc n m p α).IsRowSubstochastic := by
  rw [Matrix.isRowSubstochastic_iff]
  refine ⟨subTransMatrixMATrunc_nonneg n m p α, fun i ↦ ?_⟩
  let i' : Fin n := ⟨i.1, by omega⟩
  have hle : ∑ j : Fin (n - m), subTransMatrixMATrunc n m p α i j ≤
      ∑ j : Fin n, subTransMatrixMA n m p α i' j := by
    have hsplit : ∑ j : Fin n, subTransMatrixMA n m p α i' j =
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < n - m),
          subTransMatrixMA n m p α i' j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 < n - m),
          subTransMatrixMA n m p α i' j) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hsub : ∑ j : Fin (n - m), subTransMatrixMATrunc n m p α i j =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < n - m),
          subTransMatrixMA n m p α i' j := by
      refine Finset.sum_bij (fun j _ ↦ (⟨j.1, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
      · intro j _
        simp [j.2]
      · intro a _ b _ hab
        ext
        simpa using congrArg Fin.val hab
      · intro j hj
        have hjlt : j.1 < n - m := (Finset.mem_filter.mp hj).2
        exact ⟨⟨j.1, hjlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro j _
        rfl
    have hrest : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 < n - m),
        subTransMatrixMA n m p α i' j :=
      Finset.sum_nonneg fun j _ ↦ subTransMatrixMA_nonneg n m p α i' j
    linarith
  exact hle.trans ((subTransMatrixMA_isRowSubstochastic n m p α).rowSum_le_one i')

/-- Powers of `subTransMatrixMATrunc` agree with the top-left `(n - m) × (n - m)` block of powers
of `subTransMatrixMA` when `0 ≤ α`. -/
theorem pow_subTransMatrixMATrunc_eq {n m : ℕ} (p : I) {α : ℝ} (hα : 0 ≤ α)
    (t : ℕ) (i j : Fin (n - m)) :
    (subTransMatrixMATrunc n m p α ^ t) i j =
      (subTransMatrixMA n m p α ^ t) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ := by
  induction t generalizing i j with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.one_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (⟨i.1, by omega⟩ : Fin n) ≠ ⟨j.1, by omega⟩ := fun h ↦
        hij (Fin.ext (by simpa using congrArg Fin.val h))
      simp [hij, hne]
  | succ t ih =>
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
    have hsplit : ∑ k : Fin n,
        subTransMatrixMA n m p α ⟨i.1, by omega⟩ k *
          (subTransMatrixMA n m p α ^ t) k ⟨j.1, by omega⟩ =
        (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 < n - m),
          subTransMatrixMA n m p α ⟨i.1, by omega⟩ k *
            (subTransMatrixMA n m p α ^ t) k ⟨j.1, by omega⟩) +
        (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ k.1 < n - m),
          subTransMatrixMA n m p α ⟨i.1, by omega⟩ k *
            (subTransMatrixMA n m p α ^ t) k ⟨j.1, by omega⟩) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have htail : ∀ s : ℕ, ∀ k : Fin n, n - m ≤ k.1 →
        (subTransMatrixMA n m p α ^ s) k ⟨j.1, by omega⟩ = 0 := by
      intro s
      induction s with
      | zero =>
        intro k hk
        rw [pow_zero, Matrix.one_apply]
        refine ite_eq_right fun heq ↦ ?_
        have hkval := congrArg Fin.val heq
        simp only at hkval
        omega
      | succ s ihs =>
        intro k hk
        rw [pow_succ', Matrix.mul_apply]
        exact Finset.sum_eq_zero fun r _ ↦ by
          rw [subTransMatrixMA_eq_zero_of_ge p hα hk r, zero_mul]
    have hzero : (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ k.1 < n - m),
        subTransMatrixMA n m p α ⟨i.1, by omega⟩ k *
          (subTransMatrixMA n m p α ^ t) k ⟨j.1, by omega⟩) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hkge : n - m ≤ k.1 := not_lt.mp (Finset.mem_filter.mp hk).2
        rw [htail t k hkge, mul_zero]
    rw [hsplit, hzero, add_zero]
    refine Finset.sum_bij (fun k _ ↦ (⟨k.1, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
    · intro k _; simp [k.2]
    · intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
    · intro k hk
      exact ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro k _
      rw [ih k j]
      rfl

/-- For `0 < m` and `0 ≤ α`, `perronRoot (subTransMatrixMATrunc n m p α) < 1`. -/
theorem perronRoot_subTransMatrixMATrunc_lt_one {n m : ℕ} (hm : 0 < m) (p : I) {α : ℝ}
    (hα : 0 ≤ α) :
    Matrix.perronRoot (subTransMatrixMATrunc n m p α) < 1 := by
  refine Matrix.perronRoot_lt_one_of_forall_exists_pow_rowSum_lt_one
    (subTransMatrixMATrunc_isRowSubstochastic n m p α) fun i ↦ ?_
  have hi_lt : i.1 < n - m := i.2
  have hn : 0 < n := by omega
  obtain ⟨t, ht, hlt⟩ := exists_pow_rowSum_lt_one_of_exists_pos_inflow
    (n := n) (q := PMF.pure m) (p := p) (b := divProbMAUnit n α)
    ⟨m, hm, by simp⟩ (fun r hr ↦ divProbMAUnit_lt_one_of_pos hn hα hr) ⟨i.1, by omega⟩
  have hlt' : ∑ j : Fin n, (subTransMatrixMA n m p α ^ t) ⟨i.1, by omega⟩ j < 1 := by
    simpa [subTransMatrixMA_def, Matrix.mulVec, dotProduct] using hlt
  refine ⟨t, ht, ?_⟩
  have hle : ∑ j : Fin (n - m), (subTransMatrixMATrunc n m p α ^ t) i j ≤
      ∑ j : Fin n, (subTransMatrixMA n m p α ^ t) ⟨i.1, by omega⟩ j := by
    have h1 : ∑ j : Fin (n - m), (subTransMatrixMATrunc n m p α ^ t) i j =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < n - m),
          (subTransMatrixMA n m p α ^ t) ⟨i.1, by omega⟩ j := by
      refine Finset.sum_bij (fun j _ ↦ (⟨j.1, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
      · intro j _; simp [j.2]
      · intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
      · intro j hj; exact ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro j _; exact pow_subTransMatrixMATrunc_eq p hα t i j
    rw [h1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ ↦
      Matrix.pow_apply_nonneg (subTransMatrixMA_nonneg n m p α) t ⟨i.1, by omega⟩ j
  exact hle.trans_lt hlt'

/-- Truncated expected division vector `\hat β = (b_m, ..., b_{n-1})` on `Fin (n - m)` in the
`(m, α)`-case. -/
noncomputable def stepDivExpectMATrunc (n m : ℕ) (α : ℝ) : Fin (n - m) → ℝ :=
  fun i ↦ (divProbMAUnit n α (i.1 + m) : ℝ)

lemma stepDivExpectMATrunc_def (n m : ℕ) (α : ℝ) :
    stepDivExpectMATrunc n m α = fun i ↦ (divProbMAUnit n α (i.1 + m) : ℝ) :=
  rfl

@[simp, grind =]
lemma stepDivExpectMATrunc_apply (n m : ℕ) (α : ℝ) (i : Fin (n - m)) :
    stepDivExpectMATrunc n m α i = (divProbMAUnit n α (i.1 + m) : ℝ) :=
  rfl

/-- For `0 ≤ α`, `stepDivExpectMATrunc n m α i = divProbMA n α (i.1 + m)`. -/
theorem stepDivExpectMATrunc_eq_divProbMA {n m : ℕ} {α : ℝ} (hα : 0 ≤ α) (i : Fin (n - m)) :
    stepDivExpectMATrunc n m α i = divProbMA n α (i.1 + m) := by
  rw [stepDivExpectMATrunc_apply, coe_divProbMAUnit_of_nonneg hα]

/-- Truncated fundamental-matrix vector `(I - \hat P₀)⁻¹ \hat β` on `Fin (n - m)` in the
`(m, α)`-case. -/
noncomputable def expectedLifespanMATrunc (n m : ℕ) (p : I) (α : ℝ) : Fin (n - m) → ℝ :=
  (1 - subTransMatrixMATrunc n m p α)⁻¹ *ᵥ stepDivExpectMATrunc n m α

lemma expectedLifespanMATrunc_def (n m : ℕ) (p : I) (α : ℝ) :
    expectedLifespanMATrunc n m p α =
      (1 - subTransMatrixMATrunc n m p α)⁻¹ *ᵥ stepDivExpectMATrunc n m α :=
  rfl

/-- Truncated one-step recursion `λ_i = b_{i+m} + ∑_{j < n - m} p_{ij} λ_j` for `i < n - m`. -/
theorem expectedLifespanMA_eq_add_sum_trunc {n m : ℕ} (hm : 0 < m) (p : I) {α : ℝ} (hα : 0 ≤ α)
    {i : Fin n} (hi : i.1 < n - m) :
    expectedLifespanMA n m p α i =
      divProbMA n α (i.1 + m) +
        ∑ j : Fin (n - m),
          subTransMatrixMATrunc n m p α ⟨i.1, hi⟩ j *
            expectedLifespanMA n m p α ⟨j.1, by omega⟩ := by
  have h := congrFun (expectedLifespanMA_eq_add_mulVec hm p hα) i
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct] at h
  rw [stepDivExpectMA_eq_divProbMA hα] at h
  have hsplit : ∑ j : Fin n, subTransMatrixMA n m p α i j * expectedLifespanMA n m p α j =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < n - m),
        subTransMatrixMA n m p α i j * expectedLifespanMA n m p α j) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 < n - m),
        subTransMatrixMA n m p α i j * expectedLifespanMA n m p α j) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hzero : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 < n - m),
      subTransMatrixMA n m p α i j * expectedLifespanMA n m p α j) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hjge : n - m ≤ j.1 := not_lt.mp (Finset.mem_filter.mp hj).2
      rw [expectedLifespanMA_eq_zero_of_ge hm p hα hjge, mul_zero]
  have hbij : ∑ j : Fin (n - m),
      subTransMatrixMATrunc n m p α ⟨i.1, hi⟩ j * expectedLifespanMA n m p α ⟨j.1, by omega⟩ =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < n - m),
        subTransMatrixMA n m p α i j * expectedLifespanMA n m p α j := by
    refine Finset.sum_bij (fun j _ ↦ (⟨j.1, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
    · intro j _; simp [j.2]
    · intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
    · intro j hj; exact ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro j _; rfl
  rw [hsplit, hzero, add_zero, ← hbij] at h
  exact h

/-- **Truncated fundamental-matrix identity**: for `0 < m` and `0 ≤ α`, restricting
`expectedLifespanMA n m p α` to `Fin (n - m)` equals
`(I - \hat P₀)⁻¹ *ᵥ \hat β = expectedLifespanMATrunc n m p α`. -/
theorem expectedLifespanMA_eq_expectedLifespanMATrunc {n m : ℕ} (hm : 0 < m) (p : I)
    {α : ℝ} (hα : 0 ≤ α) (i : Fin (n - m)) :
    expectedLifespanMA n m p α ⟨i.1, by omega⟩ = expectedLifespanMATrunc n m p α i := by
  let v : Fin (n - m) → ℝ := fun k ↦ expectedLifespanMA n m p α ⟨k.1, by omega⟩
  have hv_eq : v = stepDivExpectMATrunc n m α + subTransMatrixMATrunc n m p α *ᵥ v := by
    ext k
    simp only [v, Pi.add_apply, Matrix.mulVec, dotProduct,
      stepDivExpectMATrunc_eq_divProbMA hα]
    exact expectedLifespanMA_eq_add_sum_trunc hm p hα k.2
  have hunit : IsUnit ((1 : Matrix (Fin (n - m)) (Fin (n - m)) ℝ) -
      subTransMatrixMATrunc n m p α) :=
    Matrix.isUnit_one_sub_of_perronRoot_lt_one (perronRoot_subTransMatrixMATrunc_lt_one hm p hα)
  have hdet : IsUnit ((1 : Matrix (Fin (n - m)) (Fin (n - m)) ℝ) -
      subTransMatrixMATrunc n m p α).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hsub : (1 - subTransMatrixMATrunc n m p α) *ᵥ v = stepDivExpectMATrunc n m α := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    ext k
    have hk := congrFun hv_eq k
    simp only [Pi.sub_apply, Pi.add_apply] at hk ⊢
    linarith
  have hres : v = expectedLifespanMATrunc n m p α := calc
    v = ((1 - subTransMatrixMATrunc n m p α)⁻¹ *
          (1 - subTransMatrixMATrunc n m p α)) *ᵥ v := by
      rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    _ = (1 - subTransMatrixMATrunc n m p α)⁻¹ *ᵥ
          ((1 - subTransMatrixMATrunc n m p α) *ᵥ v) := by
      rw [Matrix.mulVec_mulVec]
    _ = expectedLifespanMATrunc n m p α := by rw [hsub, expectedLifespanMATrunc_def]
  exact congrFun hres i

end MACase

/-! ### 4. Monotonicity of Expected Replicative Lifespan -/

section MonotonicityProp

/-- Zero-extension of a vector `f : Fin n → ℝ` to `ℕ → ℝ`. -/
def antitoneExtendMA (n : ℕ) (f : Fin n → ℝ) : ℕ → ℝ :=
  fun k ↦ if hk : k < n then f ⟨k, hk⟩ else 0

lemma antitoneExtendMA_def (n : ℕ) (f : Fin n → ℝ) :
    antitoneExtendMA n f = fun k ↦ if hk : k < n then f ⟨k, hk⟩ else 0 :=
  rfl

@[simp, grind =]
lemma antitoneExtendMA_of_lt {n : ℕ} (f : Fin n → ℝ) {k : ℕ} (hk : k < n) :
    antitoneExtendMA n f k = f ⟨k, hk⟩ :=
  dite_eq_left hk

@[simp, grind =]
lemma antitoneExtendMA_of_ge {n : ℕ} (f : Fin n → ℝ) {k : ℕ} (hk : n ≤ k) :
    antitoneExtendMA n f k = 0 :=
  dite_eq_right (not_lt.mpr hk)

private lemma antitoneExtendMA_nonneg {n : ℕ} {f : Fin n → ℝ} (hf : ∀ j : Fin n, 0 ≤ f j)
    (k : ℕ) : 0 ≤ antitoneExtendMA n f k := by
  by_cases hk : k < n
  · rw [antitoneExtendMA_of_lt f hk]; exact hf ⟨k, hk⟩
  · rw [antitoneExtendMA_of_ge f (not_lt.mp hk)]

private lemma antitoneExtendMA_antitone {n : ℕ} {f : Fin n → ℝ} (hf_nn : ∀ j : Fin n, 0 ≤ f j)
    (hf_anti : Antitone f) : Antitone (antitoneExtendMA n f) := by
  intro a b hab
  by_cases hb : b < n
  · have ha : a < n := lt_of_le_of_lt hab hb
    rw [antitoneExtendMA_of_lt f ha, antitoneExtendMA_of_lt f hb]
    exact hf_anti (Fin.mk_le_mk.mpr hab)
  · rw [antitoneExtendMA_of_ge f (not_lt.mp hb)]
    exact antitoneExtendMA_nonneg hf_nn a

private lemma subTransMatrixMA_mulVec_eq_binomExpect {n m : ℕ} (p : I) {α : ℝ} (hα : 0 ≤ α)
    (f : Fin n → ℝ) {i : Fin n} (hi : i.1 < n - m) :
    (subTransMatrixMA n m p α *ᵥ f) i =
      (1 - divProbMA n α (i.1 + m)) * antitoneExtendMA n f (i.1 + m) +
        divProbMA n α (i.1 + m) * binomExpect (i.1 + m) (p : ℝ) (antitoneExtendMA n f) := by
  have him_lt : i.1 + m < n := by omega
  have hb_eq : 1 - divProbMA n α (i.1 + m) = (((i.1 + m : ℕ) : ℝ) / (n : ℝ)) ^ α := by
    rw [divProbMA_of_le him_lt.le]
    ring
  rw [Matrix.mulVec, dotProduct]
  simp_rw [subTransMatrixMA_of_lt p hα hi, add_mul]
  rw [Finset.sum_add_distrib]
  have hQ : (∑ j : Fin n,
      (if j.1 = i.1 + m then (((i.1 + m : ℕ) : ℝ) / (n : ℝ)) ^ α else 0) * f j) =
      (1 - divProbMA n α (i.1 + m)) * antitoneExtendMA n f (i.1 + m) := by
    let j₀ : Fin n := ⟨i.1 + m, him_lt⟩
    rw [Finset.sum_eq_single j₀]
    · simp [j₀, hb_eq, antitoneExtendMA_of_lt f him_lt]
    · intro j _ hjne
      have hne : j.1 ≠ i.1 + m := fun h ↦ hjne (Fin.ext h)
      rw [ite_eq_right hne, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ j₀) hmem
  have hR : (∑ j : Fin n,
      (1 - (((i.1 + m : ℕ) : ℝ) / (n : ℝ)) ^ α) * binomWeight (i.1 + m) j.1 (p : ℝ) * f j) =
      divProbMA n α (i.1 + m) * binomExpect (i.1 + m) (p : ℝ) (antitoneExtendMA n f) := by
    rw [← divProbMA_of_le him_lt.le α]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    congr 1
    have hrange : ∑ j : Fin n, binomWeight (i.1 + m) j.1 (p : ℝ) * f j =
        ∑ B ∈ Finset.range n, binomWeight (i.1 + m) B (p : ℝ) * antitoneExtendMA n f B := by
      have hcongr : ∑ j : Fin n, binomWeight (i.1 + m) j.1 (p : ℝ) * f j =
          ∑ j : Fin n, binomWeight (i.1 + m) j.1 (p : ℝ) * antitoneExtendMA n f j.1 :=
        Finset.sum_congr rfl fun j _ ↦ by rw [antitoneExtendMA_of_lt f j.2]
      rw [hcongr]
      exact Fin.sum_univ_eq_sum_range
        (fun B ↦ binomWeight (i.1 + m) B (p : ℝ) * antitoneExtendMA n f B) n
    rw [hrange, ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt him_lt))]
    · rw [binomExpect_def]
      refine Finset.sum_congr rfl fun B hB ↦ ?_
      have hBle : B ≤ i.1 + m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hB)
      rw [binomWeight_of_le hBle]
    · intro B _ hB
      have hgt : i.1 + m < B := by simp only [Finset.mem_range, not_lt] at hB; omega
      rw [binomWeight_of_gt hgt, zero_mul]
  rw [hQ, hR]

private lemma stepDivExpectMA_nonneg_and_antitone (n m : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    (∀ i : Fin n, 0 ≤ stepDivExpectMA n m α i) ∧ Antitone (stepDivExpectMA n m α) := by
  refine ⟨stepDivExpectMA_nonneg n m α, fun a b hab ↦ ?_⟩
  rw [stepDivExpectMA_eq_divProbMA hα, stepDivExpectMA_eq_divProbMA hα]
  by_cases hbm : b.1 + m ≤ n
  · have ham : a.1 + m ≤ n := le_trans (Nat.add_le_add_right hab m) hbm
    have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) b.2
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [divProbMA_of_le ham, divProbMA_of_le hbm, sub_le_sub_iff_left]
    exact Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hab m) hn_pos.le) hα
  · rw [divProbMA_of_gt (not_le.mp hbm)]
    exact divProbMA_nonneg hα (a.1 + m)

private lemma convex_binom_antitone {n : ℕ} {p : I} {α : ℝ} (hα : 0 ≤ α) {g : ℕ → ℝ}
    (hg_anti : Antitone g) {k k' : ℕ} (hkk' : k ≤ k') (hk' : k' ≤ n) :
    (1 - divProbMA n α k') * g k' + divProbMA n α k' * binomExpect k' (p : ℝ) g ≤
      (1 - divProbMA n α k) * g k + divProbMA n α k * binomExpect k (p : ℝ) g := by
  have hk : k ≤ n := hkk'.trans hk'
  have hb_nn : 0 ≤ divProbMA n α k' := divProbMA_nonneg hα k'
  have hb_le1 : divProbMA n α k' ≤ 1 := divProbMA_le_one n α k'
  have hb_anti : divProbMA n α k' ≤ divProbMA n α k := by
    rw [divProbMA_of_le hk, divProbMA_of_le hk', sub_le_sub_iff_left]
    by_cases hn0 : n = 0
    · subst hn0
      have h0 : k = 0 := Nat.eq_zero_of_le_zero hk
      have h0' : k' = 0 := Nat.eq_zero_of_le_zero hk'
      subst h0; subst h0'; exact le_rfl
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      exact Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_right (by exact_mod_cast hkk') hn_pos.le) hα
  have hg_le : g k' ≤ g k := hg_anti hkk'
  have hE_le : binomExpect k' (p : ℝ) g ≤ binomExpect k (p : ℝ) g :=
    binomExpect_antitone_trials p.2.1 p.2.2 hkk' fun a b hab _ ↦ hg_anti hab
  have hE_ge : g k ≤ binomExpect k (p : ℝ) g :=
    binomExpect_ge_eval p.2.1 p.2.2 fun j hjk ↦ hg_anti hjk
  nlinarith [mul_le_mul_of_nonneg_left hg_le (sub_nonneg.mpr hb_le1),
    mul_le_mul_of_nonneg_left hE_le hb_nn,
    mul_le_mul_of_nonneg_right hb_anti (sub_nonneg.mpr hE_ge)]

private lemma subTransMatrixMA_mulVec_nonneg_and_antitone (n m : ℕ) (p : I) {α : ℝ} (hα : 0 ≤ α)
    {f : Fin n → ℝ} (hf_nn : ∀ j : Fin n, 0 ≤ f j) (hf_anti : Antitone f) :
    (∀ i : Fin n, 0 ≤ (subTransMatrixMA n m p α *ᵥ f) i) ∧
      Antitone (subTransMatrixMA n m p α *ᵥ f) := by
  have hnn : ∀ i : Fin n, 0 ≤ (subTransMatrixMA n m p α *ᵥ f) i := fun i ↦ by
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (subTransMatrixMA_nonneg n m p α i j) (hf_nn j)
  refine ⟨hnn, fun a b hab ↦ ?_⟩
  by_cases hb : b.1 < n - m
  · have ha : a.1 < n - m := lt_of_le_of_lt hab hb
    rw [subTransMatrixMA_mulVec_eq_binomExpect p hα f ha,
      subTransMatrixMA_mulVec_eq_binomExpect p hα f hb]
    exact convex_binom_antitone hα (antitoneExtendMA_antitone hf_nn hf_anti)
      (Nat.add_le_add_right hab m) (by omega)
  · have hbge : n - m ≤ b.1 := not_lt.mp hb
    have hb0 : (subTransMatrixMA n m p α *ᵥ f) b = 0 := by
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [subTransMatrixMA_eq_zero_of_ge p hα hbge j, zero_mul]
    rw [hb0]
    exact hnn a

private lemma pow_mulVec_stepDivExpectMA_nonneg_and_antitone (n m : ℕ) (p : I) {α : ℝ}
    (hα : 0 ≤ α) (t : ℕ) :
    (∀ i : Fin n, 0 ≤ ((subTransMatrixMA n m p α ^ t) *ᵥ stepDivExpectMA n m α) i) ∧
      Antitone ((subTransMatrixMA n m p α ^ t) *ᵥ stepDivExpectMA n m α) := by
  induction t with
  | zero =>
    simpa only [pow_zero, Matrix.one_mulVec] using stepDivExpectMA_nonneg_and_antitone n m hα
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    exact subTransMatrixMA_mulVec_nonneg_and_antitone n m p hα ih.1 ih.2

private lemma pow_mulVec_le_pow_mulVec_of_antitone_op {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℝ} {u v : Fin n → ℝ}
    (hA_nn : ∀ i j, 0 ≤ A i j)
    (hB_op : ∀ f : Fin n → ℝ, (∀ j, 0 ≤ f j) → Antitone f →
      (∀ i, 0 ≤ (B *ᵥ f) i) ∧ Antitone (B *ᵥ f))
    (hAB_op : ∀ f : Fin n → ℝ, (∀ j, 0 ≤ f j) → Antitone f → ∀ i, (A *ᵥ f) i ≤ (B *ᵥ f) i)
    (hv_nn : ∀ j, 0 ≤ v j) (hv_anti : Antitone v) (huv : ∀ j, u j ≤ v j) :
    ∀ (t : ℕ), ((∀ i, 0 ≤ ((B ^ t) *ᵥ v) i) ∧ Antitone ((B ^ t) *ᵥ v)) ∧
      (∀ i, ((A ^ t) *ᵥ u) i ≤ ((B ^ t) *ᵥ v) i)
  | 0 => by
    simpa only [pow_zero, Matrix.one_mulVec] using ⟨⟨hv_nn, hv_anti⟩, huv⟩
  | t + 1 => by
    have ih := pow_mulVec_le_pow_mulVec_of_antitone_op hA_nn hB_op hAB_op hv_nn hv_anti huv t
    rw [pow_succ', pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    refine ⟨hB_op _ ih.1.1 ih.1.2, fun i ↦ ?_⟩
    have hstep1 : (A *ᵥ ((A ^ t) *ᵥ u)) i ≤ (A *ᵥ ((B ^ t) *ᵥ v)) i := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (ih.2 j) (hA_nn i j)
    exact hstep1.trans (hAB_op _ ih.1.1 ih.1.2 i)

/-- **Strict age monotonicity** (`i ↦ λ_i` is strictly decreasing on `{0, ..., n - m - 1}`):
for `0 < m`, `0 < α`, and `i < n - m`, `λ_{i + 1}(p, m, α) < λ_i(p, m, α)`. -/
theorem expectedLifespanMA_strictAnti_age {n m : ℕ} (hm : 0 < m) (p : I) {α : ℝ} (hα : 0 < α)
    {i : Fin n} (hi : i.1 < n - m) :
    expectedLifespanMA n m p α ⟨i.1 + 1, by omega⟩ < expectedLifespanMA n m p α i := by
  let i1 : Fin n := ⟨i.1 + 1, by omega⟩
  have hsum_i := hasSum_pow_mulVec_expectedLifespanMA (n := n) hm p hα.le
  have hle : ∀ t : ℕ, ((subTransMatrixMA n m p α ^ t) *ᵥ stepDivExpectMA n m α) i1 ≤
      ((subTransMatrixMA n m p α ^ t) *ᵥ stepDivExpectMA n m α) i := fun t ↦
    (pow_mulVec_stepDivExpectMA_nonneg_and_antitone n m p hα.le t).2 (Fin.mk_le_mk.mpr (by omega))
  have h0_lt : ((subTransMatrixMA n m p α ^ 0) *ᵥ stepDivExpectMA n m α) i1 <
      ((subTransMatrixMA n m p α ^ 0) *ᵥ stepDivExpectMA n m α) i := by
    rw [pow_zero, Matrix.one_mulVec, stepDivExpectMA_eq_divProbMA hα.le,
      stepDivExpectMA_eq_divProbMA hα.le]
    have hn : 0 < n := by omega
    by_cases hi1 : i.1 + 1 < n - m
    · have hi1_val : i1.1 = i.1 + 1 := rfl
      exact divProbMA_strictAntiOn hn hα (by omega : i.1 + m ≤ n) (by omega : i1.1 + m ≤ n)
        (by simp [i1])
    · have hi1_ge : n ≤ i1.1 + m := by simp only [i1]; omega
      rw [divProbMA_eq_zero_of_ge hn α hi1_ge]
      exact divProbMA_pos_of_lt (by omega : i.1 + m < n) hα
  rw [← (Pi.hasSum.mp hsum_i i1).tsum_eq, ← (Pi.hasSum.mp hsum_i i).tsum_eq]
  exact (Pi.hasSum.mp hsum_i i1).summable.tsum_lt_tsum hle h0_lt (Pi.hasSum.mp hsum_i i).summable

/-- **Strict retention monotonicity** (`p ↦ λ_i(p, m, α)` is strictly decreasing):
for `0 < m`, `0 < α`, `p < p'` in `[0, 1]`, and `i < n - m`,
`λ_i(p', m, α) < λ_i(p, m, α)`. -/
theorem expectedLifespanMA_strictAnti_p {n m : ℕ} (hm : 0 < m) {p p' : I} (hpp' : p < p')
    {α : ℝ} (hα : 0 < α) {i : Fin n} (hi : i.1 < n - m) :
    expectedLifespanMA n m p' α i < expectedLifespanMA n m p α i := by
  let A := subTransMatrixMA n m p' α
  let B := subTransMatrixMA n m p α
  let β := stepDivExpectMA n m α
  have hβ := stepDivExpectMA_nonneg_and_antitone n m hα.le
  have hAB : ∀ f : Fin n → ℝ, (∀ j, 0 ≤ f j) → Antitone f → ∀ a, (A *ᵥ f) a ≤ (B *ᵥ f) a := by
    intro f hf_nn hf_anti a
    by_cases ha : a.1 < n - m
    · rw [subTransMatrixMA_mulVec_eq_binomExpect p' hα.le f ha,
        subTransMatrixMA_mulVec_eq_binomExpect p hα.le f ha]
      have hg_anti := antitoneExtendMA_antitone hf_nn hf_anti
      have hE : binomExpect (a.1 + m) (p' : ℝ) (antitoneExtendMA n f) ≤
          binomExpect (a.1 + m) (p : ℝ) (antitoneExtendMA n f) :=
        binomExpect_antitone_prob p.2.1 hpp'.le p'.2.2 fun x y hxy _ ↦ hg_anti hxy
      nlinarith [divProbMA_nonneg (n := n) hα.le (a.1 + m)]
    · have hage : n - m ≤ a.1 := not_lt.mp ha
      have hA0 : (A *ᵥ f) a = 0 := by
        rw [Matrix.mulVec, dotProduct]
        exact Finset.sum_eq_zero fun j _ ↦ by
          dsimp only [A]
          rw [subTransMatrixMA_eq_zero_of_ge p' hα.le hage j, zero_mul]
      rw [hA0]
      exact (subTransMatrixMA_mulVec_nonneg_and_antitone n m p hα.le hf_nn hf_anti).1 a
  have hcomp := pow_mulVec_le_pow_mulVec_of_antitone_op
    (subTransMatrixMA_nonneg n m p' α)
    (fun f hf1 hf2 ↦ subTransMatrixMA_mulVec_nonneg_and_antitone n m p hα.le hf1 hf2)
    hAB hβ.1 hβ.2 (fun _ ↦ le_rfl)
  have h1_lt : ((A ^ 1) *ᵥ β) i < ((B ^ 1) *ᵥ β) i := by
    rw [pow_one, pow_one, subTransMatrixMA_mulVec_eq_binomExpect p' hα.le β hi,
      subTransMatrixMA_mulVec_eq_binomExpect p hα.le β hi]
    have hb_pos : 0 < divProbMA n α (i.1 + m) := divProbMA_pos_of_lt (by omega) hα
    have hg_anti := antitoneExtendMA_antitone hβ.1 hβ.2
    have hstrict : antitoneExtendMA n β (i.1 + m) < antitoneExtendMA n β 0 := by
      have hn : 0 < n := by omega
      have h0_lt : (0 : ℕ) < n := hn
      have hg0 : antitoneExtendMA n β 0 = divProbMA n α m := by
        rw [antitoneExtendMA_of_lt β h0_lt]
        simpa [β] using stepDivExpectMA_eq_divProbMA hα.le ⟨0, h0_lt⟩
      rw [hg0]
      by_cases him_lt : i.1 + m < n
      · rw [antitoneExtendMA_of_lt β him_lt]
        change stepDivExpectMA n m α ⟨i.1 + m, him_lt⟩ < divProbMA n α m
        rw [stepDivExpectMA_eq_divProbMA hα.le]
        by_cases him2 : i.1 + m + m ≤ n
        · exact divProbMA_strictAntiOn hn hα (by omega : m ≤ n) him2
            (Nat.lt_add_of_pos_left (Nat.add_pos_right i.1 hm))
        · rw [divProbMA_of_gt (not_le.mp him2)]
          exact divProbMA_pos_of_lt (by omega : m < n) hα
      · rw [antitoneExtendMA_of_ge β (not_lt.mp him_lt)]
        exact divProbMA_pos_of_lt (by omega : m < n) hα
    have hE_lt : binomExpect (i.1 + m) (p' : ℝ) (antitoneExtendMA n β) <
        binomExpect (i.1 + m) (p : ℝ) (antitoneExtendMA n β) :=
      binomExpect_strictAnti_prob (by omega) p.2.1 hpp' p'.2.2
        (fun x y hxy _ ↦ hg_anti hxy) hstrict
    nlinarith
  have hsumA := Pi.hasSum.mp (hasSum_pow_mulVec_expectedLifespanMA (n := n) hm p' hα.le) i
  have hsumB := Pi.hasSum.mp (hasSum_pow_mulVec_expectedLifespanMA (n := n) hm p hα.le) i
  rw [← hsumA.tsum_eq, ← hsumB.tsum_eq]
  exact hsumA.summable.tsum_lt_tsum (fun t ↦ (hcomp t).2 i) h1_lt hsumB.summable

/-- **Strict inflow monotonicity** (`m ↦ λ_i(p, m, α)` is strictly decreasing):
for `0 < m`, `0 < α`, and `i < n - m`, `λ_i(p, m + 1, α) < λ_i(p, m, α)`. -/
theorem expectedLifespanMA_strictAnti_m {n m : ℕ} (hm : 0 < m) (p : I) {α : ℝ} (hα : 0 < α)
    {i : Fin n} (hi : i.1 < n - m) :
    expectedLifespanMA n (m + 1) p α i < expectedLifespanMA n m p α i := by
  let A := subTransMatrixMA n (m + 1) p α
  let B := subTransMatrixMA n m p α
  let u := stepDivExpectMA n (m + 1) α
  let v := stepDivExpectMA n m α
  have hv := stepDivExpectMA_nonneg_and_antitone n m hα.le
  have huv_le : ∀ a : Fin n, u a ≤ v a := fun a ↦ by
    simp only [u, v, stepDivExpectMA_eq_divProbMA hα.le]
    by_cases ham1 : a.1 + (m + 1) ≤ n
    · have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) a.2
      exact (divProbMA_strictAntiOn hn hα (by omega : a.1 + m ≤ n) ham1 (by omega)).le
    · rw [divProbMA_of_gt (not_le.mp ham1)]
      exact divProbMA_nonneg hα.le (a.1 + m)
  have hAB : ∀ f : Fin n → ℝ, (∀ j, 0 ≤ f j) → Antitone f → ∀ a, (A *ᵥ f) a ≤ (B *ᵥ f) a := by
    intro f hf_nn hf_anti a
    by_cases ha : a.1 < n - (m + 1)
    · have ha' : a.1 < n - m := by omega
      rw [subTransMatrixMA_mulVec_eq_binomExpect p hα.le f ha,
        subTransMatrixMA_mulVec_eq_binomExpect p hα.le f ha']
      exact convex_binom_antitone hα.le (antitoneExtendMA_antitone hf_nn hf_anti)
        (by omega : a.1 + m ≤ a.1 + (m + 1)) (by omega)
    · have hage : n - (m + 1) ≤ a.1 := not_lt.mp ha
      have hA0 : (A *ᵥ f) a = 0 := by
        rw [Matrix.mulVec, dotProduct]
        exact Finset.sum_eq_zero fun j _ ↦ by
          dsimp only [A]
          rw [subTransMatrixMA_eq_zero_of_ge p hα.le hage j, zero_mul]
      rw [hA0]
      exact (subTransMatrixMA_mulVec_nonneg_and_antitone n m p hα.le hf_nn hf_anti).1 a
  have hcomp := pow_mulVec_le_pow_mulVec_of_antitone_op
    (subTransMatrixMA_nonneg n (m + 1) p α)
    (fun f hf1 hf2 ↦ subTransMatrixMA_mulVec_nonneg_and_antitone n m p hα.le hf1 hf2)
    hAB hv.1 hv.2 huv_le
  have h0_lt : ((A ^ 0) *ᵥ u) i < ((B ^ 0) *ᵥ v) i := by
    rw [pow_zero, pow_zero, Matrix.one_mulVec, Matrix.one_mulVec]
    simp only [u, v, stepDivExpectMA_eq_divProbMA hα.le]
    have hn : 0 < n := by omega
    exact divProbMA_strictAntiOn hn hα (by omega : i.1 + m ≤ n) (by omega : i.1 + (m + 1) ≤ n)
      (by omega)
  have hsumA := Pi.hasSum.mp (hasSum_pow_mulVec_expectedLifespanMA (n := n) (Nat.succ_pos m) p
    hα.le) i
  have hsumB := Pi.hasSum.mp (hasSum_pow_mulVec_expectedLifespanMA (n := n) hm p hα.le) i
  rw [← hsumA.tsum_eq, ← hsumB.tsum_eq]
  exact hsumA.summable.tsum_lt_tsum (fun t ↦ (hcomp t).2 i) h0_lt hsumB.summable

/-- **Strict division-rate monotonicity** (`α ↦ λ_i(p, m, α)` is strictly increasing):
for `0 < m`, `0 < α < α'`, and `i < n - m`, `λ_i(p, m, α) < λ_i(p, m, α')`. -/
theorem expectedLifespanMA_strictMono_alpha {n m : ℕ} (hm : 0 < m) (p : I) {α α' : ℝ}
    (hα : 0 < α) (hαα' : α < α') {i : Fin n} (hi : i.1 < n - m) :
    expectedLifespanMA n m p α i < expectedLifespanMA n m p α' i := by
  have hα' : 0 < α' := hα.trans hαα'
  let A := subTransMatrixMA n m p α
  let B := subTransMatrixMA n m p α'
  let u := stepDivExpectMA n m α
  let v := stepDivExpectMA n m α'
  have hv := stepDivExpectMA_nonneg_and_antitone n m hα'.le
  have huv_le : ∀ a : Fin n, u a ≤ v a := fun a ↦ by
    simp only [u, v, stepDivExpectMA_eq_divProbMA hα.le, stepDivExpectMA_eq_divProbMA hα'.le]
    by_cases ham_lt : a.1 + m < n
    · exact (divProbMA_strictMono_alpha (by omega : 0 < a.1 + m) ham_lt hαα').le
    · have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) a.2
      rw [divProbMA_eq_zero_of_ge hn α (not_lt.mp ham_lt),
        divProbMA_eq_zero_of_ge hn α' (not_lt.mp ham_lt)]
  have hAB : ∀ f : Fin n → ℝ, (∀ j, 0 ≤ f j) → Antitone f → ∀ a, (A *ᵥ f) a ≤ (B *ᵥ f) a := by
    intro f hf_nn hf_anti a
    by_cases ha : a.1 < n - m
    · rw [subTransMatrixMA_mulVec_eq_binomExpect p hα.le f ha,
        subTransMatrixMA_mulVec_eq_binomExpect p hα'.le f ha]
      have hg_anti := antitoneExtendMA_antitone hf_nn hf_anti
      have hE_ge : antitoneExtendMA n f (a.1 + m) ≤
          binomExpect (a.1 + m) (p : ℝ) (antitoneExtendMA n f) :=
        binomExpect_ge_eval p.2.1 p.2.2 fun j hj ↦ hg_anti hj
      have hb_le : divProbMA n α (a.1 + m) ≤ divProbMA n α' (a.1 + m) :=
        (divProbMA_strictMono_alpha (by omega : 0 < a.1 + m) (by omega : a.1 + m < n) hαα').le
      nlinarith [mul_le_mul_of_nonneg_right hb_le (sub_nonneg.mpr hE_ge)]
    · have hage : n - m ≤ a.1 := not_lt.mp ha
      have hA0 : (A *ᵥ f) a = 0 := by
        rw [Matrix.mulVec, dotProduct]
        exact Finset.sum_eq_zero fun j _ ↦ by
          dsimp only [A]
          rw [subTransMatrixMA_eq_zero_of_ge p hα.le hage j, zero_mul]
      rw [hA0]
      exact (subTransMatrixMA_mulVec_nonneg_and_antitone n m p hα'.le hf_nn hf_anti).1 a
  have hcomp := pow_mulVec_le_pow_mulVec_of_antitone_op
    (subTransMatrixMA_nonneg n m p α)
    (fun f hf1 hf2 ↦ subTransMatrixMA_mulVec_nonneg_and_antitone n m p hα'.le hf1 hf2)
    hAB hv.1 hv.2 huv_le
  have h0_lt : ((A ^ 0) *ᵥ u) i < ((B ^ 0) *ᵥ v) i := by
    rw [pow_zero, pow_zero, Matrix.one_mulVec, Matrix.one_mulVec]
    simp only [u, v, stepDivExpectMA_eq_divProbMA hα.le, stepDivExpectMA_eq_divProbMA hα'.le]
    exact divProbMA_strictMono_alpha (by omega : 0 < i.1 + m) (by omega : i.1 + m < n) hαα'
  have hsumA := Pi.hasSum.mp (hasSum_pow_mulVec_expectedLifespanMA (n := n) hm p hα.le) i
  have hsumB := Pi.hasSum.mp (hasSum_pow_mulVec_expectedLifespanMA (n := n) hm p hα'.le) i
  rw [← hsumA.tsum_eq, ← hsumB.tsum_eq]
  exact hsumA.summable.tsum_lt_tsum (fun t ↦ (hcomp t).2 i) h0_lt hsumB.summable

/-- **Strict four-parameter monotonicity of expected replicative lifespan**:
for `0 < m`, `0 ≤ p < p' ≤ 1`, `0 < α < α'`, and `0 ≤ i < n - m`:
1. `λ_{i+1}(p, m, α) < λ_i(p, m, α)`
2. `λ_i(p', m, α) < λ_i(p, m, α)`
3. `λ_i(p, m + 1, α) < λ_i(p, m, α)`
4. `λ_i(p, m, α) < λ_i(p, m, α')`. -/
theorem prop_coup {n m : ℕ} (hm : 0 < m) {p p' : I} (hpp' : p < p') {α α' : ℝ}
    (hα : 0 < α) (hαα' : α < α') {i : Fin n} (hi : i.1 < n - m) :
    expectedLifespanMA n m p α ⟨i.1 + 1, by omega⟩ < expectedLifespanMA n m p α i ∧
      expectedLifespanMA n m p' α i < expectedLifespanMA n m p α i ∧
      expectedLifespanMA n (m + 1) p α i < expectedLifespanMA n m p α i ∧
      expectedLifespanMA n m p α i < expectedLifespanMA n m p α' i :=
  ⟨expectedLifespanMA_strictAnti_age hm p hα hi,
   expectedLifespanMA_strictAnti_p hm hpp' hα hi,
   expectedLifespanMA_strictAnti_m hm p hα hi,
   expectedLifespanMA_strictMono_alpha hm p hα hαα' hi⟩

end MonotonicityProp

/-! ### 5. Concrete Intended-Domain Witnesses -/

section Witnesses

/-- Exact evaluation witness for `(n, m, p, α) = (3, 1, 1/2, 1)`: computes `\hat P₀`, verifies
`expectedLifespanMA` values `(14/9, 5/9, 0)` satisfying both the truncated fundamental-matrix
formula and the exact `jointChainLaw` path integral `∫⁻ ω, pathLifespan ω = ENNReal.ofReal (14/9)`.
-/
theorem example_expectedLifespanMA_three_one :
    let pHalf : I := ⟨1 / 2, by constructor <;> norm_num⟩
    subTransMatrixMATrunc 3 1 pHalf 1 =
        Matrix.of ![![(1 / 3 : ℝ), 2 / 3], ![1 / 12, 1 / 6]] ∧
      expectedLifespanMA 3 1 pHalf 1 ⟨0, by decide⟩ = 14 / 9 ∧
      expectedLifespanMA 3 1 pHalf 1 ⟨1, by decide⟩ = 5 / 9 ∧
      expectedLifespanMA 3 1 pHalf 1 ⟨2, by decide⟩ = 0 ∧
      (∫⁻ ω, pathLifespan ω ∂jointChainLaw 3 (PMF.pure 1) pHalf (divProbMAUnit 3 1)
        ⟨0, by decide⟩) = ENNReal.ofReal (14 / 9) := by
  intro pHalf
  have hmat : subTransMatrixMATrunc 3 1 pHalf 1 =
      Matrix.of ![![(1 / 3 : ℝ), 2 / 3], ![1 / 12, 1 / 6]] := by
    ext a b
    have hlt : (⟨a.1, by omega⟩ : Fin 3).1 < 3 - 1 := a.2
    have hsub : subTransMatrixMATrunc 3 1 pHalf 1 a b =
        subTransMatrixMA 3 1 pHalf 1 ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ := rfl
    rw [hsub, subTransMatrixMA_of_lt pHalf (by norm_num) hlt]
    fin_cases a <;> fin_cases b <;>
      simp [pHalf, binomWeight_of_le] <;> norm_num
  have hinv : ((1 : Matrix (Fin 2) (Fin 2) ℝ) - subTransMatrixMATrunc 3 1 pHalf 1)⁻¹ =
      Matrix.of ![![(5 / 3 : ℝ), 4 / 3], ![1 / 6, 4 / 3]] := by
    rw [hmat]
    refine Matrix.inv_eq_right_inv ?_
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hbeta : stepDivExpectMATrunc 3 1 1 = ![(2 / 3 : ℝ), 1 / 3] := by
    ext a
    rw [stepDivExpectMATrunc_eq_divProbMA (by norm_num)]
    fin_cases a <;> simp [divProbMA_of_le] <;> norm_num
  have h0 : expectedLifespanMA 3 1 pHalf 1 ⟨0, by decide⟩ = 14 / 9 := by
    have htr := expectedLifespanMA_eq_expectedLifespanMATrunc (n := 3) (m := 1) (α := 1)
      (by decide) pHalf (by norm_num) ⟨0, by decide⟩
    change expectedLifespanMA 3 1 pHalf 1 ⟨0, by decide⟩ =
      expectedLifespanMATrunc 3 1 pHalf 1 ⟨0, by decide⟩ at htr
    rw [htr, expectedLifespanMATrunc_def, hinv, hbeta, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have h1 : expectedLifespanMA 3 1 pHalf 1 ⟨1, by decide⟩ = 5 / 9 := by
    have htr := expectedLifespanMA_eq_expectedLifespanMATrunc (n := 3) (m := 1) (α := 1)
      (by decide) pHalf (by norm_num) ⟨1, by decide⟩
    change expectedLifespanMA 3 1 pHalf 1 ⟨1, by decide⟩ =
      expectedLifespanMATrunc 3 1 pHalf 1 ⟨1, by decide⟩ at htr
    rw [htr, expectedLifespanMATrunc_def, hinv, hbeta, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have h2 : expectedLifespanMA 3 1 pHalf 1 ⟨2, by decide⟩ = 0 :=
    expectedLifespanMA_eq_zero_of_ge (by decide) pHalf (by norm_num) (by decide)
  have hint : (∫⁻ ω, pathLifespan ω ∂jointChainLaw 3 (PMF.pure 1) pHalf (divProbMAUnit 3 1)
      ⟨0, by decide⟩) = ENNReal.ofReal (14 / 9) := by
    rw [lintegral_pathLifespan_jointChainLaw_MA (by decide) pHalf (by norm_num)]
    have hlt : (⟨0, by decide⟩ : Fin 4).1 < 3 := by decide
    rw [dite_eq_left hlt]
    exact congrArg ENNReal.ofReal h0
  exact ⟨hmat, h0, h1, h2, hint⟩

/-- Intended-domain witness applying `prop_coup` to `(n, m, p, α) = (100, 15, 1/2, 2)` at
rejuvenation state `i = 19`, comparing against `p' = 3/5`, `m + 1 = 16`, and `α' = 3`. -/
theorem example_prop_coup_witness :
    let pHalf : I := ⟨1 / 2, by constructor <;> norm_num⟩
    let pSixty : I := ⟨3 / 5, by constructor <;> norm_num⟩
    expectedLifespanMA 100 15 pHalf 2 ⟨20, by decide⟩ <
        expectedLifespanMA 100 15 pHalf 2 ⟨19, by decide⟩ ∧
      expectedLifespanMA 100 15 pSixty 2 ⟨19, by decide⟩ <
        expectedLifespanMA 100 15 pHalf 2 ⟨19, by decide⟩ ∧
      expectedLifespanMA 100 16 pHalf 2 ⟨19, by decide⟩ <
        expectedLifespanMA 100 15 pHalf 2 ⟨19, by decide⟩ ∧
      expectedLifespanMA 100 15 pHalf 2 ⟨19, by decide⟩ <
        expectedLifespanMA 100 15 pHalf 3 ⟨19, by decide⟩ := by
  intro pHalf pSixty
  have hpp' : pHalf < pSixty := by
    change (1 / 2 : ℝ) < 3 / 5
    norm_num
  exact prop_coup (n := 100) (m := 15) (by decide) hpp' (by norm_num) (by norm_num)
    (i := ⟨19, by decide⟩) (by decide)

end Witnesses

end Papers.arxiv_2402_07111

end
