module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Guo, Zhongqiang Ren, Chen Wang,
   "iMTSP: Solving Min-Max Multiple Traveling Salesman Problem with Imperative Learning",
   arXiv:2405.00285, https://arxiv.org/abs/2405.00285. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.PredictionMarket.LMSR
public import CslibFrontier.GameTheory.PredictionMarket.ScoringRules
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
# Attention Embeddings and Softmax Allocation Network

Formalizes Section 4.2 (`Forward Propagation Details`, `main.tex:175-219`) of Guo, Ren, and Wang,
*iMTSP: Solving Min-Max Multiple Traveling Salesman Problem with Imperative Learning*
(`arXiv:2405.00285`).

## Main definitions

* `Papers.arxiv_2405_00285.scaledDotScore`: scaled dot-product attention score
  `u_{j,i} = ⟪q_j, k_{j,i}⟫ / √d_k` (`main.tex:196, 210`).
* `Papers.arxiv_2405_00285.attentionWeights`: softmax attention weights
  `w_{j,i} = exp(u_{j,i}) / ∑_k exp(u_{j,k})` (`main.tex:197`), defined via
  `Cslib.GameTheory.PredictionMarket.lmsrPrice 1`.
* `Papers.arxiv_2405_00285.agentEmbedding`: attention-weighted agent embedding
  `h_j = ∑_i w_{j,i} v_{j,i}` (`main.tex:198`).
* `Papers.arxiv_2405_00285.clippedImportance`: clipped importance score
  `β_{j,i} = α * tanh(u'_{j,i})` (`\label{imp}`, `main.tex:211`).
* `Papers.arxiv_2405_00285.allocationProb`: softmax row-wise city-to-agent allocation
  probability `p_{i,j} = exp(β_{i,j}) / ∑_{j'} exp(β_{i,j'})` (`main.tex:216`).
* `Papers.arxiv_2405_00285.allocationJointProb` and `allocationPMF`: product distribution over
  discrete city-to-agent allocations induced by independent row-wise sampling (`main.tex:177, 218`).

## Main results

* `Papers.arxiv_2405_00285.agentEmbedding_mem_convexHull`: the attention-weighted agent
  embedding lies in the convex hull of the city value vectors.
* `Papers.arxiv_2405_00285.abs_clippedImportance_lt`: strict clipping bound `|β_{i,j}| < α`.
* `Papers.arxiv_2405_00285.allocationProb_ratio_bounds` and `allocationProb_gt_lower_bound`:
  strict positivity, simplex normalization, bounded odds ratios `exp(-2α) < p_{i,j} / p_{i,j'} <
  exp(2α)`, and uniform positive lower bound `exp(-2α) / |A| < p_{i,j}` ensuring smooth
  log-probabilities across the discrete allocation space.
* `Papers.arxiv_2405_00285.sum_allocationJointProb` and `allocationJointProb_pos`: row-wise
  independent sampling defines a strictly positive `PMF (V → A)`.
* `Papers.arxiv_2405_00285.nonvacuity_allocationNetwork`: concrete witness at the paper's clip
  constant `α = 10` (`main.tex:409`).
-/

public section

namespace Papers.arxiv_2405_00285

open Cslib.GameTheory.PredictionMarket

/-- Scaled dot-product attention score `u = ⟪q, k⟫ / √d_k` (`main.tex:196, 210`). -/
noncomputable def scaledDotScore {d : ℕ} (dk : ℝ) (q k : EuclideanSpace ℝ (Fin d)) : ℝ :=
  inner ℝ q k / Real.sqrt dk

/-- Softmax attention weight `w_i = exp(u_i) / ∑_k exp(u_k)` (`main.tex:197`), defined via
`Cslib.GameTheory.PredictionMarket.lmsrPrice 1`. -/
noncomputable def attentionWeights {ι : Type*} [Fintype ι] (u : ι → ℝ) (i : ι) : ℝ :=
  lmsrPrice 1 u i

/-- Every attention weight is strictly positive. -/
theorem attentionWeights_pos {ι : Type*} [Fintype ι] [Nonempty ι] (u : ι → ℝ) (i : ι) :
    0 < attentionWeights u i :=
  lmsrPrice_pos 1 u i

/-- Attention weights sum to `1`. -/
theorem sum_attentionWeights {ι : Type*} [Fintype ι] [Nonempty ι] (u : ι → ℝ) :
    ∑ i, attentionWeights u i = 1 :=
  sum_lmsrPrice 1 u

/-- Attention weights lie in the open probability simplex `openProbSimplex ι`. -/
theorem attentionWeights_mem_openProbSimplex {ι : Type*} [Fintype ι] [Nonempty ι] (u : ι → ℝ) :
    attentionWeights u ∈ openProbSimplex ι :=
  lmsrPrice_mem_openProbSimplex 1 u

/-- Attention-weighted agent embedding `h_j = ∑_i w_{j,i} • v_{j,i}` (`main.tex:198`). -/
noncomputable def agentEmbedding {ι : Type*} [Fintype ι] {d : ℕ}
    (u : ι → ℝ) (v : ι → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ i, attentionWeights u i • v i

/-- The attention-weighted agent embedding lies in the convex hull of the city value vectors. -/
theorem agentEmbedding_mem_convexHull {ι : Type*} [Fintype ι] [Nonempty ι] {d : ℕ}
    (u : ι → ℝ) (v : ι → EuclideanSpace ℝ (Fin d)) :
    agentEmbedding u v ∈ convexHull ℝ (Set.range v) := by
  have hmem : Finset.univ.centerMass (attentionWeights u) v ∈ convexHull ℝ (Set.range v) :=
    Finset.centerMass_mem_convexHull Finset.univ
      (fun i _ ↦ (attentionWeights_pos u i).le)
      (by rw [sum_attentionWeights]; norm_num)
      (fun i _ ↦ Set.mem_range_self i)
  simpa only [Finset.centerMass, sum_attentionWeights, inv_one, one_smul, agentEmbedding] using hmem

/-- Clipped importance score `β = α * tanh(u')` (Equation `\label{imp}`, `main.tex:211`). -/
noncomputable def clippedImportance (α u : ℝ) : ℝ :=
  α * Real.tanh u

/-- Strict clipping bound `|α * tanh(u)| < α` for any positive clip constant `α > 0`. -/
theorem abs_clippedImportance_lt {α : ℝ} (hα : 0 < α) (u : ℝ) :
    |clippedImportance α u| < α := by
  rw [clippedImportance, abs_mul, abs_of_pos hα]
  have ht : |Real.tanh u| < 1 := by
    rw [abs_lt]
    refine ⟨?_, Real.tanh_lt_one u⟩
    have hneg : Real.tanh (-u) < 1 := Real.tanh_lt_one (-u)
    rw [Real.tanh_neg] at hneg
    linarith
  nlinarith

/-- Softmax city-to-agent allocation probability `p_{i,j} = exp(β_{i,j}) / ∑_{j'} exp(β_{i,j'})`
(`main.tex:216`), defined via `Cslib.GameTheory.PredictionMarket.lmsrPrice 1`. -/
noncomputable def allocationProb {V A : Type*} [Fintype A]
    (α : ℝ) (u : V → A → ℝ) (i : V) (j : A) : ℝ :=
  lmsrPrice 1 (fun j' ↦ clippedImportance α (u i j')) j

/-- Every city-to-agent allocation probability is strictly positive. -/
theorem allocationProb_pos {V A : Type*} [Fintype A] [Nonempty A]
    (α : ℝ) (u : V → A → ℝ) (i : V) (j : A) :
    0 < allocationProb α u i j :=
  lmsrPrice_pos 1 _ j

/-- For each city `i`, the allocation probabilities over all agents sum to `1`. -/
theorem sum_allocationProb {V A : Type*} [Fintype A] [Nonempty A]
    (α : ℝ) (u : V → A → ℝ) (i : V) :
    ∑ j, allocationProb α u i j = 1 :=
  sum_lmsrPrice 1 _

/-- Each row of the allocation probability matrix lies in the open probability simplex
`openProbSimplex A`. -/
theorem allocationProb_mem_openProbSimplex {V A : Type*} [Fintype A] [Nonempty A]
    (α : ℝ) (u : V → A → ℝ) (i : V) :
    allocationProb α u i ∈ openProbSimplex A :=
  lmsrPrice_mem_openProbSimplex 1 _

/-- Strict two-sided odds-ratio bound induced by tanh clipping: for `α > 0`,
`exp(-2α) < p_{i,j} / p_{i,j'} < exp(2α)`. -/
theorem allocationProb_ratio_bounds {V A : Type*} [Fintype A] [Nonempty A]
    {α : ℝ} (hα : 0 < α) (u : V → A → ℝ) (i : V) (j j' : A) :
    Real.exp (-2 * α) < allocationProb α u i j / allocationProb α u i j' ∧
      allocationProb α u i j / allocationProb α u i j' < Real.exp (2 * α) := by
  have hsum : 0 < ∑ k : A, Real.exp (clippedImportance α (u i k)) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hratio : allocationProb α u i j / allocationProb α u i j' =
      Real.exp (clippedImportance α (u i j) - clippedImportance α (u i j')) := by
    simp only [allocationProb, lmsrPrice_apply, div_one]
    rw [div_div_div_cancel_right₀ hsum.ne', Real.exp_sub]
  rw [hratio]
  have hj := abs_lt.1 (abs_clippedImportance_lt hα (u i j))
  have hj' := abs_lt.1 (abs_clippedImportance_lt hα (u i j'))
  exact ⟨Real.exp_lt_exp.2 (by linarith), Real.exp_lt_exp.2 (by linarith)⟩

/-- Strict uniform positive lower bound `exp(-2α) / |A| < p_{i,j}` on every entry of the
allocation probability matrix for `α > 0`. -/
theorem allocationProb_gt_lower_bound {V A : Type*} [Fintype A] [Nonempty A]
    {α : ℝ} (hα : 0 < α) (u : V → A → ℝ) (i : V) (j : A) :
    Real.exp (-2 * α) / (Fintype.card A : ℝ) < allocationProb α u i j := by
  have hcard : (0 : ℝ) < (Fintype.card A : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hnum : Real.exp (-α) < Real.exp (clippedImportance α (u i j)) :=
    Real.exp_lt_exp.2 (abs_lt.1 (abs_clippedImportance_lt hα (u i j))).1
  have hden : ∑ k : A, Real.exp (clippedImportance α (u i k)) <
      (Fintype.card A : ℝ) * Real.exp α := by
    have hlt : ∀ k ∈ (Finset.univ : Finset A),
        Real.exp (clippedImportance α (u i k)) < Real.exp α := fun k _ ↦
      Real.exp_lt_exp.2 (abs_lt.1 (abs_clippedImportance_lt hα (u i k))).2
    calc ∑ k : A, Real.exp (clippedImportance α (u i k))
        < ∑ _k : A, Real.exp α := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty hlt
      _ = (Fintype.card A : ℝ) * Real.exp α := by simp
  have hdenPos : 0 < ∑ k : A, Real.exp (clippedImportance α (u i k)) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hEq : Real.exp (-2 * α) / (Fintype.card A : ℝ) =
      Real.exp (-α) / ((Fintype.card A : ℝ) * Real.exp α) := by
    have h2 : Real.exp (-2 * α) = Real.exp (-α) / Real.exp α := by
      rw [← Real.exp_sub]
      ring_nf
    rw [h2, div_div, mul_comm]
  rw [hEq, allocationProb, lmsrPrice_apply]
  simp only [div_one]
  refine (div_lt_div_iff₀ (mul_pos hcard (Real.exp_pos α)) hdenPos).2 ?_
  have h1 : Real.exp (-α) * (∑ k : A, Real.exp (clippedImportance α (u i k))) <
      Real.exp (-α) * ((Fintype.card A : ℝ) * Real.exp α) :=
    mul_lt_mul_of_pos_left hden (Real.exp_pos (-α))
  have h2 : Real.exp (-α) * ((Fintype.card A : ℝ) * Real.exp α) <
      Real.exp (clippedImportance α (u i j)) * ((Fintype.card A : ℝ) * Real.exp α) :=
    mul_lt_mul_of_pos_right hnum (mul_pos hcard (Real.exp_pos α))
  linarith

/-- Joint probability `P(A) = ∏_i p_{i, A(i)}` of a discrete city-to-agent allocation under
independent row-wise sampling of the allocation probability matrix (`main.tex:177, 218`). -/
noncomputable def allocationJointProb {V A : Type*} [Fintype V] [Fintype A]
    (α : ℝ) (u : V → A → ℝ) (alloc : V → A) : ℝ :=
  ∏ i, allocationProb α u i (alloc i)

/-- Every discrete allocation has strictly positive sampling probability. -/
theorem allocationJointProb_pos {V A : Type*} [Fintype V] [Fintype A] [Nonempty A]
    (α : ℝ) (u : V → A → ℝ) (alloc : V → A) :
    0 < allocationJointProb α u alloc :=
  Finset.prod_pos fun i _ ↦ allocationProb_pos α u i (alloc i)

/-- The row-wise independent joint allocation probabilities sum to `1` over all `V → A`. -/
theorem sum_allocationJointProb {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [Nonempty A]
    (α : ℝ) (u : V → A → ℝ) :
    ∑ alloc : V → A, allocationJointProb α u alloc = 1 := by
  calc ∑ alloc : V → A, ∏ i, allocationProb α u i (alloc i)
      = ∏ i : V, ∑ j : A, allocationProb α u i j := (Fintype.prod_sum _).symm
    _ = ∏ _i : V, (1 : ℝ) := by simp_rw [sum_allocationProb]
    _ = 1 := Finset.prod_const_one

/-- The canonical `PMF (V → A)` induced by independent row-wise sampling of the softmax
allocation matrix (`main.tex:177, 218`). -/
noncomputable def allocationPMF {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [Nonempty A]
    (α : ℝ) (u : V → A → ℝ) : PMF (V → A) :=
  ⟨fun alloc ↦ ENNReal.ofReal (allocationJointProb α u alloc), by
    have hsum : ∑ alloc : V → A, ENNReal.ofReal (allocationJointProb α u alloc) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ (allocationJointProb_pos α u a).le),
        sum_allocationJointProb, ENNReal.ofReal_one]
    rw [← hsum]
    exact hasSum_fintype _⟩

/-- Pointwise mass of `allocationPMF`. -/
theorem allocationPMF_apply {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [Nonempty A]
    (α : ℝ) (u : V → A → ℝ) (alloc : V → A) :
    (allocationPMF α u alloc).toReal = allocationJointProb α u alloc := by
  exact ENNReal.toReal_ofReal (allocationJointProb_pos α u alloc).le

/-- Non-vacuity witness at the paper's clip constant `α = 10` (`main.tex:409`) with 3 cities
(`Fin 3`) and 2 agents (`Fin 2`), verifying strict positivity, normalization, and bounded odds
ratios on a non-constant score matrix. -/
theorem nonvacuity_allocationNetwork :
    ∃ (u : Fin 3 → Fin 2 → ℝ),
      (∀ i j, Real.exp (-20) / 2 < allocationProb 10 u i j) ∧
      (∀ i, ∑ j, allocationProb 10 u i j = 1) ∧
      (∑ alloc : Fin 3 → Fin 2, allocationJointProb 10 u alloc = 1) ∧
      allocationProb 10 u 0 0 ≠ allocationProb 10 u 0 1 := by
  let u : Fin 3 → Fin 2 → ℝ := ![ ![1, -1], ![0, 2], ![-2, 1] ]
  refine ⟨u, ?_, fun i ↦ sum_allocationProb 10 u i, sum_allocationJointProb 10 u, ?_⟩
  · intro i j
    have h := allocationProb_gt_lower_bound (α := 10) (by norm_num) u i j
    have h2 : (-2 : ℝ) * 10 = -20 := by norm_num
    rw [h2, Fintype.card_fin] at h
    simpa using h
  · intro heq
    have hsum : 0 < ∑ k : Fin 2, Real.exp (clippedImportance 10 (u 0 k)) :=
      Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
    simp only [allocationProb, lmsrPrice_apply, div_one] at heq
    have hexp : Real.exp (clippedImportance 10 (u 0 0)) =
        Real.exp (clippedImportance 10 (u 0 1)) :=
      (div_left_inj₀ hsum.ne').1 heq
    have hclip : clippedImportance 10 (u 0 0) = clippedImportance 10 (u 0 1) :=
      Real.exp_injective hexp
    have ht : Real.tanh 1 = Real.tanh (-1) := by
      simp only [clippedImportance, u, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hclip
      linarith
    rw [Real.tanh_neg] at ht
    have hpos : 0 < Real.tanh 1 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      refine div_pos ?_ (Real.cosh_pos 1)
      rw [Real.sinh_eq]
      have hlt : Real.exp (-1) < Real.exp 1 := Real.exp_lt_exp.2 (by norm_num)
      linarith
    linarith

end Papers.arxiv_2405_00285
