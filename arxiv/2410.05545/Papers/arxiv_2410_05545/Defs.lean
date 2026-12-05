module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuel Buttaci, Giuseppe Carlo Calafiore,
   "Aiding Global Convergence in Federated Learning via Local Perturbation and Mutual Similarity
   Information", arXiv:2410.05545 (v1), https://arxiv.org/abs/2410.05545. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Federated Learning Similarity Graph, Objectives, and Optimization Primitives

Core definitions and deterministic analytic lemmas for Emanuel Buttaci and Giuseppe Carlo
Calafiore, *"Aiding Global Convergence in Federated Learning via Local Perturbation and Mutual
Similarity Information"* (`arXiv:2410.05545v1`).

## Main declarations
- `clientMisalignment`: client misalignment `mis(i, n) = (1 - ⟪mᵢ, mₙ⟫) / 2` (Definition 1).
- `similarityAdjacency`, `similarityTotalWeight`, `similarityWeights`, `aggregationWeights`,
  `similarityGraphLaplacian`: similarity adjacency `A`, mutual similarity weights `pᵢₙ`,
  aggregation weights `pᵢ`, and Laplacian `(similarityAdjacency m).outLaplacian` (Def. 2, Alg. 1).
- `localVariabilityObj`, `isMinOn_localVariabilityObj_iff`: variational characterization of the
  perturbed iterate `w̃_{t,k}^i = β w_{t,k}^i + (1 - β) u_t^i` (Section 3.3).
- `globalObj`, `weightSqSum`, `uniqueMinimizer`, `statisticalHeterogeneity`: global federated
  objective, canonical `TauCeti.HasLipschitzGrad` smoothness bridges, unique minimizers under
  `μ`-strong convexity, and statistical heterogeneity `Γ` (Section 4, Assumptions 4–5, Def. 3).
- Algebraic, convexity, and exponential contraction inequalities used across the convergence proofs.
-/

public section

namespace Papers.arxiv_2410_05545

open scoped BigOperators RealInnerProductSpace
open Finset PaperLib.Optimization.FirstOrder

/-! ### 1. Similarity Graph Model (Section 3.1, Definitions 1–2, Algorithm 1) -/

section SimilarityGraph

variable {D C : ℕ}

/-- **Definition 1** (`main.tex`, `eq:client_misalignment`):
Client misalignment between unit message vectors `m₁, m₂ ∈ ℝ^D`, defined by
`mis(m₁, m₂) = (1 - ⟪m₁, m₂⟫) / 2`. -/
noncomputable def clientMisalignment (m₁ m₂ : EuclideanSpace ℝ (Fin D)) : ℝ :=
  (1 - ⟪m₁, m₂⟫) / 2

theorem clientMisalignment_def (m₁ m₂ : EuclideanSpace ℝ (Fin D)) :
    clientMisalignment m₁ m₂ = (1 - ⟪m₁, m₂⟫) / 2 := by rfl

@[simp]
theorem clientMisalignment_self_of_norm_eq_one {m : EuclideanSpace ℝ (Fin D)} (hm : ‖m‖ = 1) :
    clientMisalignment m m = 0 := by
  rw [clientMisalignment_def, real_inner_self_eq_norm_sq, hm]
  norm_num

theorem clientMisalignment_symm (m₁ m₂ : EuclideanSpace ℝ (Fin D)) :
    clientMisalignment m₁ m₂ = clientMisalignment m₂ m₁ := by
  rw [clientMisalignment_def, clientMisalignment_def, real_inner_comm]

/-- Prose remark after Definition 1 (`main.tex` L217): for unit vectors `m₁, m₂`,
`mis(m₁, m₂) = ‖m₁ - m₂‖ ^ 2 / 4`. -/
theorem clientMisalignment_eq_norm_sub_sq_div_four {m₁ m₂ : EuclideanSpace ℝ (Fin D)}
    (h₁ : ‖m₁‖ = 1) (h₂ : ‖m₂‖ = 1) :
    clientMisalignment m₁ m₂ = ‖m₁ - m₂‖ ^ 2 / 4 := by
  rw [clientMisalignment_def, norm_sub_sq_real, h₁, h₂]
  ring

theorem clientMisalignment_mem_Icc {m₁ m₂ : EuclideanSpace ℝ (Fin D)}
    (h₁ : ‖m₁‖ = 1) (h₂ : ‖m₂‖ = 1) :
    clientMisalignment m₁ m₂ ∈ Set.Icc (0 : ℝ) 1 := by
  have hcs : |⟪m₁, m₂⟫| ≤ 1 := by
    simpa [h₁, h₂] using abs_real_inner_le_norm m₁ m₂
  rcases abs_le.mp hcs with ⟨hlo, hhi⟩
  rw [Set.mem_Icc, clientMisalignment_def]
  constructor <;> linarith

theorem clientMisalignment_pos_of_ne {m₁ m₂ : EuclideanSpace ℝ (Fin D)}
    (h₁ : ‖m₁‖ = 1) (h₂ : ‖m₂‖ = 1) (hne : m₁ ≠ m₂) :
    0 < clientMisalignment m₁ m₂ := by
  rw [clientMisalignment_eq_norm_sub_sq_div_four h₁ h₂]
  have hsub : 0 < ‖m₁ - m₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  positivity

theorem clientMisalignment_lt_one_of_ne_neg {m₁ m₂ : EuclideanSpace ℝ (Fin D)}
    (h₁ : ‖m₁‖ = 1) (h₂ : ‖m₂‖ = 1) (hne : m₂ ≠ -m₁) :
    clientMisalignment m₁ m₂ < 1 := by
  have hne0 : m₁ + m₂ ≠ 0 := by
    intro h0
    exact hne (eq_neg_of_add_eq_zero_right h0)
  have hpos : 0 < ‖m₁ + m₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne0)
  rw [norm_add_sq_real, h₁, h₂] at hpos
  rw [clientMisalignment_def]
  linarith

/-- **Definition 2** (`main.tex`, `eq:federated_network_adjacency_matrix`):
Adjacency matrix `A ∈ ℝ^{C × C}` of the similarity graph with entries
`A_{i,n} = -ln(mis(m_i, m_n))` for `i ≠ n` and `0` on the diagonal. -/
noncomputable def similarityAdjacency (m : Fin C → EuclideanSpace ℝ (Fin D)) :
    Matrix (Fin C) (Fin C) ℝ :=
  Matrix.of fun i n ↦ if i ≠ n then -Real.log (clientMisalignment (m i) (m n)) else 0

theorem similarityAdjacency_apply (m : Fin C → EuclideanSpace ℝ (Fin D)) (i n : Fin C) :
    similarityAdjacency m i n =
      if i ≠ n then -Real.log (clientMisalignment (m i) (m n)) else 0 := by rfl

@[simp]
theorem similarityAdjacency_diag (m : Fin C → EuclideanSpace ℝ (Fin D)) (i : Fin C) :
    similarityAdjacency m i i = 0 := by
  simp [similarityAdjacency_apply]

theorem similarityAdjacency_symm (m : Fin C → EuclideanSpace ℝ (Fin D)) (i n : Fin C) :
    similarityAdjacency m i n = similarityAdjacency m n i := by
  simp only [similarityAdjacency_apply]
  by_cases h : i = n
  · simp [h]
  · simp [h, Ne.symm h, clientMisalignment_symm]

theorem similarityAdjacency_isSymm (m : Fin C → EuclideanSpace ℝ (Fin D)) :
    (similarityAdjacency m).IsSymm :=
  Matrix.ext fun i n ↦ similarityAdjacency_symm m n i

theorem similarityAdjacency_nonneg {m : Fin C → EuclideanSpace ℝ (Fin D)}
    (hnorm : ∀ i, ‖m i‖ = 1) (hdistinct : ∀ i n, i ≠ n → m i ≠ m n) (i n : Fin C) :
    0 ≤ similarityAdjacency m i n := by
  rw [similarityAdjacency_apply]
  split_ifs with hne
  · have hpos : 0 < clientMisalignment (m i) (m n) :=
      clientMisalignment_pos_of_ne (hnorm i) (hnorm n) (hdistinct i n hne)
    have hle : clientMisalignment (m i) (m n) ≤ 1 :=
      (clientMisalignment_mem_Icc (hnorm i) (hnorm n)).2
    have hlog : Real.log (clientMisalignment (m i) (m n)) ≤ 0 :=
      Real.log_nonpos hpos.le hle
    linarith
  · exact le_rfl

theorem similarityAdjacency_pos {m : Fin C → EuclideanSpace ℝ (Fin D)}
    (hnorm : ∀ i, ‖m i‖ = 1) {i n : Fin C} (hne : i ≠ n)
    (hm_ne : m i ≠ m n) (hm_opp : m n ≠ -m i) :
    0 < similarityAdjacency m i n := by
  rw [similarityAdjacency_apply]
  simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte]
  have hpos : 0 < clientMisalignment (m i) (m n) :=
    clientMisalignment_pos_of_ne (hnorm i) (hnorm n) hm_ne
  have hlt : clientMisalignment (m i) (m n) < 1 :=
    clientMisalignment_lt_one_of_ne_neg (hnorm i) (hnorm n) hm_opp
  have hlog : Real.log (clientMisalignment (m i) (m n)) < 0 := Real.log_neg hpos hlt
  linarith

/-- Total adjacency weight `1ᵀ A 1 = ∑ i, ∑ n, A_{i,n}` from Algorithm 1 (line 29). -/
noncomputable def similarityTotalWeight (m : Fin C → EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∑ i : Fin C, ∑ n : Fin C, similarityAdjacency m i n

theorem similarityTotalWeight_def (m : Fin C → EuclideanSpace ℝ (Fin D)) :
    similarityTotalWeight m = ∑ i : Fin C, ∑ n : Fin C, similarityAdjacency m i n := by rfl

/-- Mutual similarity weights `p_{i,n} = A_{i,n} / (1ᵀ A 1)` from Algorithm 1 (line 29). -/
noncomputable def similarityWeights (m : Fin C → EuclideanSpace ℝ (Fin D)) :
    Matrix (Fin C) (Fin C) ℝ :=
  Matrix.of fun i n ↦ similarityAdjacency m i n / similarityTotalWeight m

theorem similarityWeights_apply (m : Fin C → EuclideanSpace ℝ (Fin D)) (i n : Fin C) :
    similarityWeights m i n = similarityAdjacency m i n / similarityTotalWeight m := by rfl

/-- Client aggregation weights `p_i = ∑ n, p_{i,n}` from Algorithm 1 (line 30). -/
noncomputable def aggregationWeights (m : Fin C → EuclideanSpace ℝ (Fin D)) (i : Fin C) : ℝ :=
  ∑ n : Fin C, similarityWeights m i n

theorem aggregationWeights_def (m : Fin C → EuclideanSpace ℝ (Fin D)) (i : Fin C) :
    aggregationWeights m i = ∑ n : Fin C, similarityWeights m i n := by rfl

theorem similarityWeights_symm (m : Fin C → EuclideanSpace ℝ (Fin D)) (i n : Fin C) :
    similarityWeights m i n = similarityWeights m n i := by
  simp only [similarityWeights_apply, similarityAdjacency_symm]

theorem similarityWeights_nonneg {m : Fin C → EuclideanSpace ℝ (Fin D)}
    (hnorm : ∀ i, ‖m i‖ = 1) (hdistinct : ∀ i n, i ≠ n → m i ≠ m n)
    (htot : 0 ≤ similarityTotalWeight m) (i n : Fin C) :
    0 ≤ similarityWeights m i n :=
  div_nonneg (similarityAdjacency_nonneg hnorm hdistinct i n) htot

theorem sum_aggregationWeights_eq_one {m : Fin C → EuclideanSpace ℝ (Fin D)}
    (htot : similarityTotalWeight m ≠ 0) :
    ∑ i : Fin C, aggregationWeights m i = 1 := by
  simp only [aggregationWeights_def, similarityWeights_apply, ← sum_div]
  exact div_self htot

theorem similarityWeights_properties (hC : 0 < C) {m : Fin C → EuclideanSpace ℝ (Fin D)}
    (hnorm : ∀ i, ‖m i‖ = 1) (hdistinct : ∀ i n, i ≠ n → m i ≠ m n)
    (hnon_opp : ∀ i : Fin C, ∃ n : Fin C, n ≠ i ∧ m n ≠ -m i) :
    let P := similarityWeights m
    (∀ i j, P i j = P j i) ∧ (∀ i j, 0 ≤ P i j) ∧ (∀ i, 0 < ∑ j : Fin C, P i j) ∧
      (∑ i : Fin C, ∑ j : Fin C, P i j = 1) := by
  intro P
  have hrow_pos : ∀ i : Fin C, 0 < ∑ n : Fin C, similarityAdjacency m i n := fun i ↦ by
    rcases hnon_opp i with ⟨n, hni, hm_opp⟩
    have hin : i ≠ n := hni.symm
    have hpos := similarityAdjacency_pos hnorm hin (hdistinct i n hin) hm_opp
    exact Finset.sum_pos' (fun j _ ↦ similarityAdjacency_nonneg hnorm hdistinct i j)
      ⟨n, Finset.mem_univ n, hpos⟩
  have hne : (Finset.univ : Finset (Fin C)).Nonempty := ⟨⟨0, hC⟩, Finset.mem_univ _⟩
  have htot_pos : 0 < similarityTotalWeight m := by
    rw [similarityTotalWeight_def]
    exact Finset.sum_pos (fun i _ ↦ hrow_pos i) hne
  refine ⟨similarityWeights_symm m,
    similarityWeights_nonneg hnorm hdistinct htot_pos.le,
    fun i ↦ ?_,
    sum_aggregationWeights_eq_one htot_pos.ne'⟩
  simpa only [P, similarityWeights_apply, ← sum_div] using div_pos (hrow_pos i) htot_pos

theorem similarityWeights_properties_of_three_le (hC : 3 ≤ C)
    {m : Fin C → EuclideanSpace ℝ (Fin D)}
    (hnorm : ∀ i, ‖m i‖ = 1) (hdistinct : ∀ i n, i ≠ n → m i ≠ m n) :
    let P := similarityWeights m
    (∀ i j, P i j = P j i) ∧ (∀ i j, 0 ≤ P i j) ∧ (∀ i, 0 < ∑ j : Fin C, P i j) ∧
      (∑ i : Fin C, ∑ j : Fin C, P i j = 1) := by
  refine similarityWeights_properties (by omega) hnorm hdistinct fun i ↦ ?_
  have hcard : 2 ≤ (Finset.univ.erase i).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨n₁, hn₁, n₂, hn₂, hne⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by omega) hcard)
  by_cases h1 : m n₁ = -m i
  · refine ⟨n₂, (Finset.mem_erase.mp hn₂).1, fun h2 ↦ ?_⟩
    exact hdistinct n₁ n₂ hne (h1.trans h2.symm)
  · exact ⟨n₁, (Finset.mem_erase.mp hn₁).1, h1⟩

/-- Graph Laplacian `L = diag(A 1) - A = (similarityAdjacency m).outLaplacian` of the federated
similarity graph (`appendices/experiments.tex` L161). -/
noncomputable def similarityGraphLaplacian (m : Fin C → EuclideanSpace ℝ (Fin D)) :
    Matrix (Fin C) (Fin C) ℝ :=
  (similarityAdjacency m).outLaplacian

theorem similarityGraphLaplacian_def (m : Fin C → EuclideanSpace ℝ (Fin D)) :
    similarityGraphLaplacian m = (similarityAdjacency m).outLaplacian := by rfl

theorem similarityGraphLaplacian_apply (m : Fin C → EuclideanSpace ℝ (Fin D)) (i j : Fin C) :
    similarityGraphLaplacian m i j =
      (if i = j then ∑ n : Fin C, similarityAdjacency m i n else 0) -
        similarityAdjacency m i j := by
  rw [similarityGraphLaplacian_def, Matrix.outLaplacian_apply, Matrix.outWeight_def]

theorem similarityGraphLaplacian_isSymm (m : Fin C → EuclideanSpace ℝ (Fin D)) :
    (similarityGraphLaplacian m).IsSymm :=
  (Matrix.isSymm_outLaplacian_iff (similarityAdjacency m)).mpr (similarityAdjacency_isSymm m)

theorem similarityGraphLaplacian_posSemidef {m : Fin C → EuclideanSpace ℝ (Fin D)}
    (hnorm : ∀ i, ‖m i‖ = 1) (hdistinct : ∀ i n, i ≠ n → m i ≠ m n) :
    (similarityGraphLaplacian m).PosSemidef := by
  have hsymm := similarityAdjacency_isSymm m
  rw [similarityGraphLaplacian_def, ← Matrix.symOutLaplacian_eq_of_isSymm hsymm]
  exact Matrix.posSemidef_symOutLaplacian_of_isWeightBalanced
    (similarityAdjacency_nonneg hnorm hdistinct) hsymm.isWeightBalanced

theorem similarityGraphLaplacian_quadForm_nonneg {m : Fin C → EuclideanSpace ℝ (Fin D)}
    (hnorm : ∀ i, ‖m i‖ = 1) (hdistinct : ∀ i n, i ≠ n → m i ≠ m n) (x : Fin C → ℝ) :
    0 ≤ ∑ i : Fin C, ∑ j : Fin C, x i * similarityGraphLaplacian m i j * x j := by
  have hdot : dotProduct x (Matrix.mulVec (similarityGraphLaplacian m) x) =
      ∑ i : Fin C, ∑ j : Fin C, x i * similarityGraphLaplacian m i j * x j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
  rw [← hdot, similarityGraphLaplacian_def,
    Matrix.dotProduct_outLaplacian_mulVec_eq_dirichlet
      (similarityAdjacency_isSymm m).isWeightBalanced x]
  refine mul_nonneg (by positivity) (sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ ?_)
  exact mul_nonneg (similarityAdjacency_nonneg hnorm hdistinct i j) (sq_nonneg _)

end SimilarityGraph

/-! ### 2. Local Variability Objective & Perturbed Iterate (Section 3.3) -/

section LocalVariability

variable {D C : ℕ}

/-- Local variability minimization objective from `main.tex` Eq.
`sec:our_algorithm_w_tilde_minimization_problem` (L244):
`Φ(w) = (β / 2) ‖w - w_curr‖² + ((1 - β) / (2 pᵢ)) ∑ₙ p_{i,n} ‖w - w_prev n‖²`. -/
noncomputable def localVariabilityObj (β : ℝ) (w_curr : EuclideanSpace ℝ (Fin D)) (p_i : ℝ)
    (P_row : Fin C → ℝ) (w_prev : Fin C → EuclideanSpace ℝ (Fin D))
    (w : EuclideanSpace ℝ (Fin D)) : ℝ :=
  (β / 2) * ‖w - w_curr‖ ^ 2 +
    ((1 - β) / (2 * p_i)) * ∑ n : Fin C, P_row n * ‖w - w_prev n‖ ^ 2

theorem localVariabilityObj_def (β : ℝ) (w_curr : EuclideanSpace ℝ (Fin D)) (p_i : ℝ)
    (P_row : Fin C → ℝ) (w_prev : Fin C → EuclideanSpace ℝ (Fin D))
    (w : EuclideanSpace ℝ (Fin D)) :
    localVariabilityObj β w_curr p_i P_row w_prev w =
      (β / 2) * ‖w - w_curr‖ ^ 2 +
        ((1 - β) / (2 * p_i)) * ∑ n : Fin C, P_row n * ‖w - w_prev n‖ ^ 2 := by rfl

/-- Exact quadratic expansion around the perturbed iterate
`w̃ = β w_curr + (1 - β) (pᵢ⁻¹ ∑ₙ p_{i,n} w_prev n)` (`main.tex` L249), showing that `w̃` is the
unique global minimizer of `localVariabilityObj`. -/
theorem localVariabilityObj_eq_add_half_norm_sq {β p_i : ℝ} {P_row : Fin C → ℝ}
    (hp_i : p_i ≠ 0) (hrow : ∑ n : Fin C, P_row n = p_i)
    (w_curr : EuclideanSpace ℝ (Fin D)) (w_prev : Fin C → EuclideanSpace ℝ (Fin D))
    (w : EuclideanSpace ℝ (Fin D)) :
    let u := p_i⁻¹ • ∑ n : Fin C, P_row n • w_prev n
    let wtilde := β • w_curr + (1 - β) • u
    localVariabilityObj β w_curr p_i P_row w_prev w =
      localVariabilityObj β w_curr p_i P_row w_prev wtilde + (1 / 2) * ‖w - wtilde‖ ^ 2 := by
  intro u wtilde
  have hexpand : ∀ a b : EuclideanSpace ℝ (Fin D),
      ‖w - a‖ ^ 2 = ‖w - b‖ ^ 2 + 2 * ⟪w - b, b - a⟫ + ‖b - a‖ ^ 2 := fun a b ↦ by
    have hsub : w - a = (w - b) + (b - a) := by abel
    rw [hsub, norm_add_sq_real]
  rw [localVariabilityObj_def, localVariabilityObj_def, hexpand w_curr wtilde]
  have hsum_exp :
      ∑ n : Fin C, P_row n * ‖w - w_prev n‖ ^ 2 =
        p_i * ‖w - wtilde‖ ^ 2 +
          2 * ⟪w - wtilde, p_i • wtilde - ∑ n : Fin C, P_row n • w_prev n⟫ +
          ∑ n : Fin C, P_row n * ‖wtilde - w_prev n‖ ^ 2 := by
    have hterm : ∀ n : Fin C,
        P_row n * ‖w - w_prev n‖ ^ 2 =
          P_row n * ‖w - wtilde‖ ^ 2 +
            2 * ⟪w - wtilde, P_row n • wtilde - P_row n • w_prev n⟫ +
            P_row n * ‖wtilde - w_prev n‖ ^ 2 := fun n ↦ by
      rw [hexpand (w_prev n) wtilde, ← smul_sub, inner_smul_right]
      ring
    simp_rw [hterm, sum_add_distrib, ← sum_mul, hrow, ← mul_sum, ← inner_sum, sum_sub_distrib,
      ← sum_smul, hrow]
  rw [hsum_exp]
  have hcross :
      β * ⟪w - wtilde, wtilde - w_curr⟫ +
        ((1 - β) / p_i) * ⟪w - wtilde, p_i • wtilde - ∑ n : Fin C, P_row n • w_prev n⟫ = 0 := by
    have hpu : ∑ n : Fin C, P_row n • w_prev n = p_i • u := by
      simp [u, smul_smul, mul_inv_cancel₀ hp_i]
    rw [hpu, ← smul_sub, inner_smul_right]
    have hcomb :
        β * ⟪w - wtilde, wtilde - w_curr⟫ +
          ((1 - β) / p_i) * (p_i * ⟪w - wtilde, wtilde - u⟫) =
          ⟪w - wtilde, β • (wtilde - w_curr) + (1 - β) • (wtilde - u)⟫ := by
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      field_simp [hp_i]
    rw [hcomb]
    have hzero : β • (wtilde - w_curr) + (1 - β) • (wtilde - u) = 0 := by
      simp only [wtilde, smul_sub, sub_smul, one_smul]
      module
    rw [hzero, inner_zero_right]
  have halg :
      (β / 2) * (‖w - wtilde‖ ^ 2 + 2 * ⟪w - wtilde, wtilde - w_curr⟫ + ‖wtilde - w_curr‖ ^ 2) +
        ((1 - β) / (2 * p_i)) *
          (p_i * ‖w - wtilde‖ ^ 2 +
            2 * ⟪w - wtilde, p_i • wtilde - ∑ n : Fin C, P_row n • w_prev n⟫ +
            ∑ n : Fin C, P_row n * ‖wtilde - w_prev n‖ ^ 2) -
        ((β / 2) * ‖wtilde - w_curr‖ ^ 2 +
          ((1 - β) / (2 * p_i)) * ∑ n : Fin C, P_row n * ‖wtilde - w_prev n‖ ^ 2 +
          (1 / 2) * ‖w - wtilde‖ ^ 2) =
        β * ⟪w - wtilde, wtilde - w_curr⟫ +
          ((1 - β) / p_i) * ⟪w - wtilde, p_i • wtilde - ∑ n : Fin C, P_row n • w_prev n⟫ := by
    field_simp [hp_i]
    ring
  linarith

/-- **Section 3.3 minimizer characterization** (`main.tex` L244–251):
`w̃ = β w_curr + (1 - β) u` is the unique global minimizer of `localVariabilityObj`. -/
theorem isMinOn_localVariabilityObj_iff {β p_i : ℝ} {P_row : Fin C → ℝ}
    (hp_i : p_i ≠ 0) (hrow : ∑ n : Fin C, P_row n = p_i)
    (w_curr : EuclideanSpace ℝ (Fin D)) (w_prev : Fin C → EuclideanSpace ℝ (Fin D))
    (w : EuclideanSpace ℝ (Fin D)) :
    IsMinOn (localVariabilityObj β w_curr p_i P_row w_prev) Set.univ w ↔
      w = β • w_curr + (1 - β) • (p_i⁻¹ • ∑ n : Fin C, P_row n • w_prev n) := by
  set wtilde := β • w_curr + (1 - β) • (p_i⁻¹ • ∑ n : Fin C, P_row n • w_prev n)
  constructor
  · intro hmin
    have hle : localVariabilityObj β w_curr p_i P_row w_prev w ≤
        localVariabilityObj β w_curr p_i P_row w_prev wtilde := hmin (Set.mem_univ wtilde)
    have heq := localVariabilityObj_eq_add_half_norm_sq (β := β) hp_i hrow w_curr w_prev w
    have hnsq : ‖w - wtilde‖ ^ 2 ≤ 0 := by linarith
    have hn : ‖w - wtilde‖ = 0 := by nlinarith [norm_nonneg (w - wtilde)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hn)
  · rintro rfl y _
    have heq := localVariabilityObj_eq_add_half_norm_sq (β := β) hp_i hrow w_curr w_prev y
    dsimp only at heq
    change localVariabilityObj β w_curr p_i P_row w_prev
        (β • w_curr + (1 - β) • p_i⁻¹ • ∑ n : Fin C, P_row n • w_prev n) ≤
      localVariabilityObj β w_curr p_i P_row w_prev y
    rw [heq]
    linarith [sq_nonneg ‖y - (β • w_curr + (1 - β) • p_i⁻¹ • ∑ n : Fin C, P_row n • w_prev n)‖]

end LocalVariability

/-! ### 3. Global Objective, `TauCeti.HasLipschitzGrad`, Strong Convexity, and Heterogeneity -/

section Objectives

variable {D C : ℕ}

/-- Global aggregation objective `f(w) = ∑ i, p_i f_i(w)` (`main.tex` L148). -/
def globalObj (p : Fin C → ℝ) (f : Fin C → EuclideanSpace ℝ (Fin D) → ℝ)
    (w : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∑ i : Fin C, p i * f i w

theorem globalObj_def (p : Fin C → ℝ) (f : Fin C → EuclideanSpace ℝ (Fin D) → ℝ)
    (w : EuclideanSpace ℝ (Fin D)) :
    globalObj p f w = ∑ i : Fin C, p i * f i w := by rfl

/-- Sum of squared aggregation weights `S = ∑ i, p_i²` (`main.tex` L319). -/
def weightSqSum (p : Fin C → ℝ) : ℝ :=
  ∑ i : Fin C, p i ^ 2

theorem weightSqSum_def (p : Fin C → ℝ) : weightSqSum p = ∑ i : Fin C, p i ^ 2 := by rfl

theorem weightSqSum_nonneg (p : Fin C → ℝ) : 0 ≤ weightSqSum p :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Characterization of canonical `TauCeti.HasLipschitzGrad L f (gradient f)` as differentiability
together with `‖∇ f w - ∇ f v‖ ≤ L * ‖w - v‖` (Assumption 4, `main.tex` L289–292). -/
theorem hasLipschitzGrad_gradient_iff {L : ℝ} (hL : 0 ≤ L)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} :
    TauCeti.HasLipschitzGrad L f (gradient f) ↔
      Differentiable ℝ f ∧ ∀ v w, ‖gradient f w - gradient f v‖ ≤ L * ‖w - v‖ := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨fun ⟨_, hfd, hlip⟩ ↦ ⟨fun x ↦ (hfd x).differentiableAt, fun v w ↦ hlip w v⟩, ?_⟩
  intro ⟨hdiff, hlip⟩
  exact ⟨hL, fun x ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hdiff x).hasGradientAt,
    fun x y ↦ hlip y x⟩

theorem differentiable_of_hasLipschitzGrad {L : ℝ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) : Differentiable ℝ f :=
  fun x ↦ (hf.hasFDerivAt x).differentiableAt

theorem hasGradientAt_of_hasLipschitzGrad {L : ℝ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (x : EuclideanSpace ℝ (Fin D)) :
    HasGradientAt f (gradient f x) x :=
  hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hf.hasFDerivAt x)

/-- Gradient of `globalObj p f` equals `∑ i, p i • ∇ (f i) w`. -/
theorem hasGradientAt_globalObj {p : Fin C → ℝ} {f : Fin C → EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : ∀ i, Differentiable ℝ (f i)) (w : EuclideanSpace ℝ (Fin D)) :
    HasGradientAt (globalObj p f) (∑ i : Fin C, p i • gradient (f i) w) w := by
  have hfd : ∀ i : Fin C, HasFDerivAt (fun x ↦ p i * f i x)
      (p i • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin D)) (gradient (f i) w)) w :=
    fun i ↦ ((hf i w).hasGradientAt).hasFDerivAt.const_mul (p i)
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hfd i
  rw [hasGradientAt_iff_hasFDerivAt]
  have heq : (fun x ↦ ∑ i : Fin C, p i * f i x) = globalObj p f := by rfl
  rw [heq] at hsum
  simpa [map_sum, map_smul] using hsum

theorem gradient_globalObj {p : Fin C → ℝ} {f : Fin C → EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : ∀ i, Differentiable ℝ (f i)) (w : EuclideanSpace ℝ (Fin D)) :
    gradient (globalObj p f) w = ∑ i : Fin C, p i • gradient (f i) w :=
  (hasGradientAt_globalObj hf w).gradient

theorem hasLipschitzGrad_globalObj {p : Fin C → ℝ} {f : Fin C → EuclideanSpace ℝ (Fin D) → ℝ}
    {L : ℝ} (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i : Fin C, p i = 1)
    (hf : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradient (f i))) :
    TauCeti.HasLipschitzGrad L (globalObj p f) (gradient (globalObj p f)) := by
  have hne : Nonempty (Fin C) := by
    by_contra hempty
    have := not_nonempty_iff.mp hempty
    simp at hsum
  obtain ⟨i0⟩ := hne
  have hdiff : ∀ i, Differentiable ℝ (f i) := fun i ↦ differentiable_of_hasLipschitzGrad (hf i)
  refine (hasLipschitzGrad_gradient_iff (hf i0).nonneg).mpr
    ⟨fun w ↦ (hasGradientAt_globalObj hdiff w).differentiableAt, fun v w ↦ ?_⟩
  rw [gradient_globalObj hdiff w, gradient_globalObj hdiff v, ← sum_sub_distrib]
  calc
    ‖∑ i : Fin C, (p i • gradient (f i) w - p i • gradient (f i) v)‖
        ≤ ∑ i : Fin C, ‖p i • (gradient (f i) w - gradient (f i) v)‖ := by
          simpa [smul_sub] using norm_sum_le Finset.univ
            (fun i ↦ p i • (gradient (f i) w - gradient (f i) v))
    _ = ∑ i : Fin C, p i * ‖gradient (f i) w - gradient (f i) v‖ := by
          refine sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp i)]
    _ ≤ ∑ i : Fin C, p i * (L * ‖w - v‖) :=
          sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ((hf i).lipschitz w v) (hp i)
    _ = L * ‖w - v‖ := by rw [← sum_mul, hsum, one_mul]

/-- Weighted convex combination of `μ`-strongly convex functions is `μ`-strongly convex. -/
theorem strongConvexOn_globalObj {p : Fin C → ℝ} {f : Fin C → EuclideanSpace ℝ (Fin D) → ℝ}
    {μ : ℝ} (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i : Fin C, p i = 1)
    (hf : ∀ i, StrongConvexOn Set.univ μ (f i)) :
    StrongConvexOn Set.univ μ (globalObj p f) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [globalObj_def, smul_eq_mul]
  calc
    ∑ i : Fin C, p i * f i (a • x + b • y)
        ≤ ∑ i : Fin C,
            p i * (a * f i x + b * f i y - a * b * (μ / 2 * ‖x - y‖ ^ 2)) :=
          sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left
              (by simpa [smul_eq_mul] using (hf i).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab)
              (hp i)
    _ = a * (∑ i : Fin C, p i * f i x) + b * (∑ i : Fin C, p i * f i y) -
          a * b * (μ / 2 * ‖x - y‖ ^ 2) := by
          have hexp : ∀ i : Fin C,
              p i * (a * f i x + b * f i y - a * b * (μ / 2 * ‖x - y‖ ^ 2)) =
                a * (p i * f i x) + b * (p i * f i y) -
                  p i * (a * b * (μ / 2 * ‖x - y‖ ^ 2)) := fun i ↦ by ring
          simp_rw [hexp, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, hsum, one_mul]

/-- First-order tangent inequality for `μ`-strongly convex differentiable functions (`main.tex`
Assumption 5, Eq. `eq:convexity_differentiable_definition`). -/
theorem strongConvexOn_tangent_le {μ : ℝ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf_diff : Differentiable ℝ f) (hf_sc : StrongConvexOn Set.univ μ f)
    (v w : EuclideanSpace ℝ (Fin D)) :
    f v + ⟪gradient f v, w - v⟫ + (μ / 2) * ‖w - v‖ ^ 2 ≤ f w :=
  hf_sc.add_inner_add_half_le_of_hasFDerivAt
    (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf_diff v).hasGradientAt) w

/-- First-order convexity tangent inequality when `μ ≥ 0`. -/
theorem convex_tangent_le_of_strongConvexOn {μ : ℝ} (hμ : 0 ≤ μ)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf_diff : Differentiable ℝ f)
    (hf_sc : StrongConvexOn Set.univ μ f) (v w : EuclideanSpace ℝ (Fin D)) :
    f v + ⟪gradient f v, w - v⟫ ≤ f w := by
  have h := strongConvexOn_tangent_le hf_diff hf_sc v w
  have hnn : 0 ≤ (μ / 2) * ‖w - v‖ ^ 2 := by positivity
  linarith

/-- On nontrivial `ℝ^D` (`0 < D`), `L`-smoothness and `μ`-strong convexity imply `μ ≤ L`. -/
theorem mu_le_L_of_hasLipschitzGrad_of_strongConvexOn (hD : 0 < D) {L μ : ℝ}
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf_sm : TauCeti.HasLipschitzGrad L f (gradient f))
    (hf_sc : StrongConvexOn Set.univ μ f) : μ ≤ L := by
  have : Nontrivial (EuclideanSpace ℝ (Fin D)) :=
    ⟨⟨EuclideanSpace.single ⟨0, hD⟩ (1 : ℝ), 0, by simp⟩⟩
  exact hf_sc.le_of_hasLipschitzGrad hf_sm

/-- Unique global minimizer of a `μ`-strongly convex function (`μ > 0`) on `ℝ^D`. -/
noncomputable def uniqueMinimizer {μ : ℝ} (hμ : 0 < μ) {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : StrongConvexOn Set.univ μ f) : EuclideanSpace ℝ (Fin D) :=
  (existsUnique_isMinOn_of_strongConvexOn hμ hf).choose

theorem uniqueMinimizer_isMinOn {μ : ℝ} (hμ : 0 < μ) {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : StrongConvexOn Set.univ μ f) :
    IsMinOn f Set.univ (uniqueMinimizer hμ hf) :=
  (existsUnique_isMinOn_of_strongConvexOn hμ hf).choose_spec.1

/-- **Definition 3 (Statistical heterogeneity)** (`main.tex` L301–304,
`ass:statistical_heterogeneity`):
`Γ = f(w⋆) - ∑ i, p_i f_i(w⋆ⁱ)`. -/
def statisticalHeterogeneity (p : Fin C → ℝ) (f : Fin C → EuclideanSpace ℝ (Fin D) → ℝ)
    (wstar : EuclideanSpace ℝ (Fin D)) (wstar_i : Fin C → EuclideanSpace ℝ (Fin D)) : ℝ :=
  globalObj p f wstar - ∑ i : Fin C, p i * f i (wstar_i i)

theorem statisticalHeterogeneity_def (p : Fin C → ℝ) (f : Fin C → EuclideanSpace ℝ (Fin D) → ℝ)
    (wstar : EuclideanSpace ℝ (Fin D)) (wstar_i : Fin C → EuclideanSpace ℝ (Fin D)) :
    statisticalHeterogeneity p f wstar wstar_i =
      globalObj p f wstar - ∑ i : Fin C, p i * f i (wstar_i i) := by rfl

theorem statisticalHeterogeneity_nonneg {p : Fin C → ℝ}
    {f : Fin C → EuclideanSpace ℝ (Fin D) → ℝ}
    (hp : ∀ i, 0 ≤ p i) (wstar : EuclideanSpace ℝ (Fin D))
    {wstar_i : Fin C → EuclideanSpace ℝ (Fin D)}
    (hmin : ∀ i, IsMinOn (f i) Set.univ (wstar_i i)) :
    0 ≤ statisticalHeterogeneity p f wstar wstar_i := by
  rw [statisticalHeterogeneity_def, globalObj_def, ← sum_sub_distrib]
  refine sum_nonneg fun i _ ↦ ?_
  have hle : f i (wstar_i i) ≤ f i wstar := hmin i (Set.mem_univ wstar)
  have hsub : 0 ≤ f i wstar - f i (wstar_i i) := sub_nonneg.mpr hle
  nlinarith [hp i]

end Objectives

/-! ### 4. Shared Algebraic, Convexity, and Contraction Inequalities -/

section ElementaryInequalities

variable {D : ℕ}

/-- Weighted Cauchy–Schwarz / Jensen inequality for squared Euclidean norms:
`‖∑ i ∈ s, a i • v i‖² ≤ (∑ i ∈ s, a i) * (∑ i ∈ s, a i * ‖v i‖²)` for nonnegative `a`. -/
theorem norm_sq_weighted_sum_le_mul {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (v : ι → EuclideanSpace ℝ (Fin D)) (ha : ∀ i ∈ s, 0 ≤ a i) :
    ‖∑ i ∈ s, a i • v i‖ ^ 2 ≤ (∑ i ∈ s, a i) * ∑ i ∈ s, a i * ‖v i‖ ^ 2 := by
  have htri : ‖∑ i ∈ s, a i • v i‖ ≤ ∑ i ∈ s, a i * ‖v i‖ := by
    calc
      ‖∑ i ∈ s, a i • v i‖ ≤ ∑ i ∈ s, ‖a i • v i‖ := norm_sum_le s _
      _ = ∑ i ∈ s, a i * ‖v i‖ := by
        refine sum_congr rfl fun i hi ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ha i hi)]
  have hsq : ‖∑ i ∈ s, a i • v i‖ ^ 2 ≤ (∑ i ∈ s, a i * ‖v i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs : (∑ i ∈ s, Real.sqrt (a i) * (Real.sqrt (a i) * ‖v i‖)) ^ 2 ≤
      (∑ i ∈ s, Real.sqrt (a i) ^ 2) * ∑ i ∈ s, (Real.sqrt (a i) * ‖v i‖) ^ 2 :=
    sum_mul_sq_le_sq_mul_sq s (fun i ↦ Real.sqrt (a i)) (fun i ↦ Real.sqrt (a i) * ‖v i‖)
  have hL : ∑ i ∈ s, Real.sqrt (a i) * (Real.sqrt (a i) * ‖v i‖) = ∑ i ∈ s, a i * ‖v i‖ := by
    refine sum_congr rfl fun i hi ↦ ?_
    rw [← mul_assoc, Real.mul_self_sqrt (ha i hi)]
  have hR1 : ∑ i ∈ s, Real.sqrt (a i) ^ 2 = ∑ i ∈ s, a i :=
    sum_congr rfl fun i hi ↦ Real.sq_sqrt (ha i hi)
  have hR2 : ∑ i ∈ s, (Real.sqrt (a i) * ‖v i‖) ^ 2 = ∑ i ∈ s, a i * ‖v i‖ ^ 2 := by
    refine sum_congr rfl fun i hi ↦ ?_
    rw [mul_pow, Real.sq_sqrt (ha i hi)]
  rw [hL, hR1, hR2] at hcs
  exact hsq.trans hcs

/-- Jensen's inequality for convex combinations of squared norms (`∑ p_i = 1, p_i ≥ 0`). -/
theorem norm_sq_convex_sum_le {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (v : ι → EuclideanSpace ℝ (Fin D)) (hp : ∀ i ∈ s, 0 ≤ p i) (hsum : ∑ i ∈ s, p i = 1) :
    ‖∑ i ∈ s, p i • v i‖ ^ 2 ≤ ∑ i ∈ s, p i * ‖v i‖ ^ 2 := by
  have h := norm_sq_weighted_sum_le_mul s p v hp
  rwa [hsum, one_mul] at h

/-- Unweighted Cauchy–Schwarz for finite vector sums:
`‖∑ i ∈ s, v i‖² ≤ s.card * ∑ i ∈ s, ‖v i‖²`. -/
theorem norm_sq_sum_le_card_mul_sum {ι : Type*} (s : Finset ι)
    (v : ι → EuclideanSpace ℝ (Fin D)) :
    ‖∑ i ∈ s, v i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖v i‖ ^ 2 := by
  have h := norm_sq_weighted_sum_le_mul s (fun _ ↦ (1 : ℝ)) v (fun _ _ ↦ zero_le_one)
  simpa using h

/-- Peter–Paul inequality in Euclidean space: for `c > 0`,
`2 ⟪u, v⟫ ≤ c⁻¹ ‖u‖² + c ‖v‖²`. -/
theorem two_inner_le_inv_mul_norm_sq_add {c : ℝ} (hc : 0 < c)
    (u v : EuclideanSpace ℝ (Fin D)) :
    2 * ⟪u, v⟫ ≤ c⁻¹ * ‖u‖ ^ 2 + c * ‖v‖ ^ 2 := by
  have h : 0 ≤ ‖(Real.sqrt c)⁻¹ • u - Real.sqrt c • v‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right] at h
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  simp only [Real.norm_eq_abs, abs_inv, abs_of_pos hsc, conj_trivial] at h
  rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hc.le] at h
  have hcancel : 2 * (Real.sqrt c)⁻¹ * (Real.sqrt c * ⟪u, v⟫) = 2 * ⟪u, v⟫ := by
    field_simp [hsc.ne']
  linarith

/-- Young's inequality for two vectors: `‖u + v‖² ≤ 2 ‖u‖² + 2 ‖v‖²`. -/
theorem norm_add_sq_le_two_mul_add (u v : EuclideanSpace ℝ (Fin D)) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h : 0 ≤ ‖u - v‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real]
  rw [norm_sub_sq_real] at h
  linarith

/-- Young's inequality for vector difference: `‖u - v‖² ≤ 2 ‖u‖² + 2 ‖v‖²`. -/
theorem norm_sub_sq_le_two_mul_add (u v : EuclideanSpace ℝ (Fin D)) :
    ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h : 0 ≤ ‖u + v‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real]
  rw [norm_add_sq_real] at h
  linarith

/-- Convex-combination norm-squared identity:
`‖β u + (1 - β) v‖² = β ‖u‖² + (1 - β) ‖v‖² - β (1 - β) ‖u - v‖²`. -/
theorem norm_sq_convex_comb (β : ℝ) (u v : EuclideanSpace ℝ (Fin D)) :
    ‖β • u + (1 - β) • v‖ ^ 2 =
      β * ‖u‖ ^ 2 + (1 - β) * ‖v‖ ^ 2 - β * (1 - β) * ‖u - v‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
    inner_smul_left, inner_smul_right]
  simp only [Real.norm_eq_abs, conj_trivial, mul_pow, sq_abs]
  ring

/-- Exponential contraction helper used in Theorems 1 and 3:
for `0 < z`, `1 ≤ E`, and `z ≤ E`, `(1 - z / E)^E ≤ 1 / (1 + z)`. -/
theorem one_sub_div_pow_le_inv_add {z : ℝ} {E : ℕ} (hz : 0 < z) (hE : 1 ≤ E)
    (hzE : z ≤ E) : (1 - z / (E : ℝ)) ^ E ≤ 1 / (1 + z) := by
  have hEpos : (0 : ℝ) < (E : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hbase_nn : 0 ≤ 1 - z / (E : ℝ) := by
    have : z / (E : ℝ) ≤ 1 := (div_le_one hEpos).mpr hzE
    linarith
  have h1 : 1 - z / (E : ℝ) ≤ Real.exp (-(z / (E : ℝ))) := by
    have := Real.add_one_le_exp (-(z / (E : ℝ)))
    linarith
  have h2 : (1 - z / (E : ℝ)) ^ E ≤ (Real.exp (-(z / (E : ℝ)))) ^ E :=
    pow_le_pow_left₀ hbase_nn h1 E
  have h3 : (Real.exp (-(z / (E : ℝ)))) ^ E = Real.exp (-z) := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp [hEpos.ne']
  have h4 : Real.exp (-z) ≤ 1 / (1 + z) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp z])
  linarith

/-- Sum of squares bound `∑_{k=0}^{E-1} k² ≤ E³ / 3` (used in Lemma A.4's repaired proof). -/
theorem sum_sq_range_le_cube_div_three (E : ℕ) :
    ∑ k ∈ Finset.range E, (k : ℝ) ^ 2 ≤ (E : ℝ) ^ 3 / 3 := by
  induction E with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith

/-- Linear recurrence unrolling on `Fin E`: if `D (k + 1) ≤ a D k + b D 0 + c` for all `k < E`
with `0 ≤ a < 1`, `0 ≤ c`, then `D E ≤ (a^E + b (1 - a^E)/(1 - a)) D 0 + c E`. -/
theorem linear_recurrence_le_of_lt {a b c : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hc : 0 ≤ c)
    {E : ℕ} {D_seq : ℕ → ℝ} (hstep : ∀ k < E, D_seq (k + 1) ≤ a * D_seq k + b * D_seq 0 + c) :
    D_seq E ≤ (a ^ E + b * ((1 - a ^ E) / (1 - a))) * D_seq 0 + c * (E : ℝ) := by
  have hrec : ∀ m ≤ E, D_seq m ≤ (a ^ m + b * ∑ j ∈ Finset.range m, a ^ j) * D_seq 0 +
      c * ∑ j ∈ Finset.range m, a ^ j := fun m hm ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hss : ∑ j ∈ Finset.range (m + 1), a ^ j = 1 + a * ∑ j ∈ Finset.range m, a ^ j := by
        rw [Finset.sum_range_succ']
        simp [pow_succ', ← Finset.mul_sum, add_comm]
      have halg : a * ((a ^ m + b * ∑ j ∈ Finset.range m, a ^ j) * D_seq 0 +
            c * ∑ j ∈ Finset.range m, a ^ j) + b * D_seq 0 + c =
          (a ^ (m + 1) + b * (1 + a * ∑ j ∈ Finset.range m, a ^ j)) * D_seq 0 +
            c * (1 + a * ∑ j ∈ Finset.range m, a ^ j) := by
        rw [pow_succ']
        ring
      rw [hss, ← halg]
      linarith only [mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hm)) ha0,
        hstep m (Nat.lt_of_succ_le hm)]
  have hgeom : ∑ j ∈ Finset.range E, a ^ j = (1 - a ^ E) / (1 - a) := by
    rw [geom_sum_eq ha1.ne E]
    field_simp [sub_ne_zero.mpr ha1.ne, (sub_pos.mpr ha1).ne']
    ring
  have hsum_le : (1 - a ^ E) / (1 - a) ≤ (E : ℝ) := by
    rw [← hgeom]
    exact (sum_le_sum fun j _ ↦ pow_le_one₀ ha0 ha1.le).trans_eq (by simp)
  have hE := hrec E le_rfl
  rw [hgeom] at hE
  linarith only [hE, mul_le_mul_of_nonneg_left hsum_le hc]

end ElementaryInequalities

end Papers.arxiv_2410_05545
