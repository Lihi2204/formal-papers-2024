module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Katende, "Core-Conditioned
   Regularized Matrix Tri-Factorization for High-Dimensional Structured Systems",
   arXiv:2409.06321, https://arxiv.org/abs/2409.06321. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06321.Defs
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Analysis.Matrix.Frobenius

import Papers.arxiv_2409_06321.ScopeAndExistence
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Rank Benchmark, Oracle Inequality, and Perturbation Stability

This module formalizes the rank-`r` benchmark, regularized oracle inequality, product-level
perturbation bound, and gauge-fixed local factor stability for core-conditioned regularized matrix
tri-factorization (`arXiv:2409.06321`):

1. **Euclidean Frobenius Product Space (`FactorSpace`)**: packages tri-factor triples `(P, D, Q)`
   as `EuclideanSpace ℝ (Fin m × Fin r ⊕ Fin r × Fin r ⊕ Fin r × Fin n)` with canonical Hilbert
   space structure and an explicit linear equivalence `factorEquiv` matching Frobenius norms and
   inner products.
2. **Rank-`r` Benchmark & Oracle Inequality (Theorem 1)**: proves that the infimum of
   `‖A - P * D * Q‖_F^2` over all tri-factors equals `∑ j ≥ r, σ_j(A)^2` and is attained at
   `A.truncatedSVD r`, and establishes the variational oracle inequality for `weightedObjective`.
3. **Product-Level Perturbation Stability (Theorem 4)**: bounds `‖W ⊙ (A₀ - P_* * D_* * Q_*)‖_F`
   in terms of the perturbation size `ε`, reference residual `η₀`, and reference regularizer
   `ℛ(P₀, D₀, Q₀)`.
4. **Local Factor Stability Under Gauge Fixing (Corollary 1)**: defines the concrete anchor gauge
   `anchorGaugeBase + anchorGaugeSubmodule`, proves it eliminates `(S, T)` gauge ambiguity when
   `r ≤ min m n`, proves Lipschitz stability of local minimizers on any strongly convex smooth
   gauge-fixed neighborhood, exhibits why global factor stability fails without gauge fixing, and
   constructs a nontrivial `3 × 3` rank-`2` witness inhabiting all hypotheses of Corollary 1.

## Main declarations

* `Papers.arxiv_2409_06321.FactorSpace`, `factorEquiv`, `norm_sq_factorEquiv`,
  `frob_norm_D_sub_le`.
* `Papers.arxiv_2409_06321.isGLB_frobenius_sq_triFactor`, `sInf_frobenius_sq_triFactor`,
  `regularized_weighted_oracle_inequality`.
* `Papers.arxiv_2409_06321.product_stability_under_perturbation`,
  `exact_reference_product_stability`.
* `Papers.arxiv_2409_06321.anchorGaugeSubmodule`, `anchorGaugeBase`,
  `anchorGauge_removes_invariance`, `gaugeObjective`,
  `local_factor_stability_under_gauge_fixing`, `exists_nontrivial_local_factor_stability_witness`.

## Source correspondence

Corresponds to `preprint.tex`:
* Section 3.1: Theorem 1 (`\label{thm:rank_benchmark_oracle}`,
  `\label{eq:svd_benchmark}`–`\label{eq:oracle_inequality}`).
* Section 3.4: Theorem 4 and Corollary 1 (`\label{cor:local_factor_stability}`,
  `\label{eq:local_strong_growth}`–`\label{eq:D_local_stability}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_06321

open Filter Matrix Set Topology
open scoped Gradient InnerProductSpace

/-! ### Euclidean Frobenius Product Space -/

section FactorSpaceSection

open scoped Matrix.Norms.Frobenius

/-- Canonical Euclidean Frobenius product space for tri-factor triples `(P, D, Q)`. -/
abbrev FactorSpace (m r n : ℕ) : Type :=
  EuclideanSpace ℝ (Fin m × Fin r ⊕ Fin r × Fin r ⊕ Fin r × Fin n)

/-- Linear equivalence identifying `FactorSpace m r n` with triples of matrices `(P, D, Q)`. -/
noncomputable def factorEquiv (m r n : ℕ) :
    FactorSpace m r n ≃ₗ[ℝ]
      Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ where
  toFun z :=
    (Matrix.of fun i j ↦ z (Sum.inl (i, j)),
     Matrix.of fun i j ↦ z (Sum.inr (Sum.inl (i, j))),
     Matrix.of fun i j ↦ z (Sum.inr (Sum.inr (i, j))))
  invFun x :=
    WithLp.toLp 2 (Sum.elim (fun p ↦ x.1 p.1 p.2)
      (Sum.elim (fun p ↦ x.2.1 p.1 p.2) (fun p ↦ x.2.2 p.1 p.2)))
  left_inv z := by
    ext idx
    rcases idx with ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ <;> rfl
  right_inv x := by
    rcases x with ⟨P, D, Q⟩
    ext i j <;> rfl
  map_add' z₁ z₂ := by
    ext i j <;> rfl
  map_smul' c z := by
    ext i j <;> rfl

@[simp]
theorem factorEquiv_apply_fst {m r n : ℕ} (z : FactorSpace m r n) (i : Fin m) (j : Fin r) :
    (factorEquiv m r n z).1 i j = z (Sum.inl (i, j)) := by
  rfl

@[simp]
theorem factorEquiv_apply_snd_fst {m r n : ℕ} (z : FactorSpace m r n) (i j : Fin r) :
    (factorEquiv m r n z).2.1 i j = z (Sum.inr (Sum.inl (i, j))) := by
  rfl

@[simp]
theorem factorEquiv_apply_snd_snd {m r n : ℕ} (z : FactorSpace m r n) (i : Fin r) (j : Fin n) :
    (factorEquiv m r n z).2.2 i j = z (Sum.inr (Sum.inr (i, j))) := by
  rfl

@[simp]
theorem factorEquiv_symm_apply_inl {m r n : ℕ}
    (P : Matrix (Fin m) (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin n) ℝ) (i : Fin m) (j : Fin r) :
    (factorEquiv m r n).symm (P, D, Q) (Sum.inl (i, j)) = P i j := by
  rfl

@[simp]
theorem factorEquiv_symm_apply_inr_inl {m r n : ℕ}
    (P : Matrix (Fin m) (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin n) ℝ) (i j : Fin r) :
    (factorEquiv m r n).symm (P, D, Q) (Sum.inr (Sum.inl (i, j))) = D i j := by
  rfl

@[simp]
theorem factorEquiv_symm_apply_inr_inr {m r n : ℕ}
    (P : Matrix (Fin m) (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin n) ℝ) (i : Fin r) (j : Fin n) :
    (factorEquiv m r n).symm (P, D, Q) (Sum.inr (Sum.inr (i, j))) = Q i j := by
  rfl

/-- Squared Euclidean norm on `FactorSpace m r n` equals the sum of squared Frobenius norms of
`P`, `D`, and `Q`. -/
theorem norm_sq_factorEquiv {m r n : ℕ} (z : FactorSpace m r n) :
    ‖z‖ ^ 2 =
      ‖(factorEquiv m r n z).1‖ ^ 2 + ‖(factorEquiv m r n z).2.1‖ ^ 2 +
        ‖(factorEquiv m r n z).2.2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rw [frob_norm_sq_eq_sum_sq, frob_norm_sq_eq_sum_sq, frob_norm_sq_eq_sum_sq]
  simp only [factorEquiv_apply_fst, factorEquiv_apply_snd_fst, factorEquiv_apply_snd_snd]
  ring

/-- Squared Euclidean norm of `(factorEquiv m r n).symm (P, D, Q)` equals
`‖P‖_F^2 + ‖D‖_F^2 + ‖Q‖_F^2`. -/
theorem norm_sq_factorEquiv_symm {m r n : ℕ}
    (P : Matrix (Fin m) (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin n) ℝ) :
    ‖(factorEquiv m r n).symm (P, D, Q)‖ ^ 2 = ‖P‖ ^ 2 + ‖D‖ ^ 2 + ‖Q‖ ^ 2 := by
  rw [norm_sq_factorEquiv, (factorEquiv m r n).apply_symm_apply]

/-- Inner product on `FactorSpace m r n` equals the sum of Frobenius inner products on the three
factor blocks. -/
theorem inner_factorEquiv {m r n : ℕ} (z₁ z₂ : FactorSpace m r n) :
    ⟪z₁, z₂⟫_ℝ =
      ⟪(factorEquiv m r n z₁).1, (factorEquiv m r n z₂).1⟫_ℝ +
        ⟪(factorEquiv m r n z₁).2.1, (factorEquiv m r n z₂).2.1⟫_ℝ +
        ⟪(factorEquiv m r n z₁).2.2, (factorEquiv m r n z₂).2.2⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Matrix.frobenius_real_inner_eq_sum_mul, factorEquiv_apply_fst, factorEquiv_apply_snd_fst,
    factorEquiv_apply_snd_snd]
  ring_nf
  simp only [mul_comm]

/-- Frobenius norm of the `P`-component is bounded by the `FactorSpace` norm. -/
theorem frob_norm_P_le {m r n : ℕ} (z : FactorSpace m r n) :
    ‖(factorEquiv m r n z).1‖ ≤ ‖z‖ := by
  have hsq : ‖(factorEquiv m r n z).1‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [norm_sq_factorEquiv]
    have hD : 0 ≤ ‖(factorEquiv m r n z).2.1‖ ^ 2 := sq_nonneg _
    have hQ : 0 ≤ ‖(factorEquiv m r n z).2.2‖ ^ 2 := sq_nonneg _
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Frobenius norm of the `D`-component is bounded by the `FactorSpace` norm. -/
theorem frob_norm_D_le {m r n : ℕ} (z : FactorSpace m r n) :
    ‖(factorEquiv m r n z).2.1‖ ≤ ‖z‖ := by
  have hsq : ‖(factorEquiv m r n z).2.1‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [norm_sq_factorEquiv]
    have hP : 0 ≤ ‖(factorEquiv m r n z).1‖ ^ 2 := sq_nonneg _
    have hQ : 0 ≤ ‖(factorEquiv m r n z).2.2‖ ^ 2 := sq_nonneg _
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Frobenius norm of the `Q`-component is bounded by the `FactorSpace` norm. -/
theorem frob_norm_Q_le {m r n : ℕ} (z : FactorSpace m r n) :
    ‖(factorEquiv m r n z).2.2‖ ≤ ‖z‖ := by
  have hsq : ‖(factorEquiv m r n z).2.2‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [norm_sq_factorEquiv]
    have hP : 0 ≤ ‖(factorEquiv m r n z).1‖ ^ 2 := sq_nonneg _
    have hD : 0 ≤ ‖(factorEquiv m r n z).2.1‖ ^ 2 := sq_nonneg _
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Frobenius norm of the core difference `D₁ - D₂` is bounded by `‖z₁ - z₂‖`. -/
theorem frob_norm_D_sub_le {m r n : ℕ} (z₁ z₂ : FactorSpace m r n) :
    ‖(factorEquiv m r n z₁).2.1 - (factorEquiv m r n z₂).2.1‖ ≤ ‖z₁ - z₂‖ := by
  have hsub : (factorEquiv m r n z₁).2.1 - (factorEquiv m r n z₂).2.1 =
      (factorEquiv m r n (z₁ - z₂)).2.1 := by
    rw [map_sub]
    rfl
  rw [hsub]
  exact frob_norm_D_le (z₁ - z₂)

end FactorSpaceSection

/-! ### Theorem 1: Rank-r Benchmark and Regularized Oracle Inequality -/

section RankBenchmarkAndOracle

open scoped Matrix.Norms.Frobenius

/-- The rank-`r` truncated SVD `A.truncatedSVD r` belongs to `modelClass m n r`. -/
theorem truncatedSVD_mem_modelClass {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (r : ℕ) :
    A.truncatedSVD r ∈ modelClass m n r :=
  mem_modelClass_iff_rank_le.mpr (A.rank_truncatedSVD_le r)

private lemma sum_tail_singularValues_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (r : ℕ) :
    ∑ j ∈ Finset.univ.filter
        (fun j : Fin (min (Fintype.card (Fin n)) (Fintype.card (Fin m))) ↦ r ≤ (j : ℕ)),
      (A.toEuclideanLin.singularValues j) ^ 2 =
    ∑ j ∈ Finset.univ.filter (fun j : Fin (min n m) ↦ r ≤ (j : ℕ)),
      (A.toEuclideanLin.singularValues j) ^ 2 := by
  have hcard : min (Fintype.card (Fin n)) (Fintype.card (Fin m)) = min n m := by
    simp [Fintype.card_fin]
  refine Finset.sum_bij (fun j _ ↦ Fin.cast hcard j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨Finset.mem_univ _, by simpa using hj.2⟩
  · intro j₁ _ j₂ _ h
    exact Fin.cast_injective hcard h
  · intro j hj
    rw [Finset.mem_filter] at hj
    refine ⟨Fin.cast hcard.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hj.2⟩,
      ?_⟩
    ext
    simp
  · intro j _
    simp

/-- **Theorem 1(a) (Greatest lower bound)**: the set of squared Frobenius errors
`‖A - P * D * Q‖_F^2` over all tri-factor triples `(P, D, Q)` has greatest lower bound
`∑_{j ≥ r} σ_j(A)^2`. -/
theorem isGLB_frobenius_sq_triFactor {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (r : ℕ) :
    IsGLB
      { x : ℝ | ∃ (P : Matrix (Fin m) (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
          (Q : Matrix (Fin r) (Fin n) ℝ), x = ‖A - P * D * Q‖ ^ 2 }
      (∑ j ∈ Finset.univ.filter (fun j : Fin (min n m) ↦ r ≤ (j : ℕ)),
        (A.toEuclideanLin.singularValues j) ^ 2) := by
  refine ⟨?_, ?_⟩
  · rintro x ⟨P, D, Q, rfl⟩
    have hrank : (P * D * Q).rank ≤ r := rank_mul_three_le P D Q
    rw [← sum_tail_singularValues_eq A r]
    exact Matrix.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le A hrank
  · intro b hb
    obtain ⟨P, D, Q, hPQ⟩ := mem_modelClass_iff.mp (truncatedSVD_mem_modelClass A r)
    have hmem : ‖A - P * D * Q‖ ^ 2 ∈
        { x : ℝ | ∃ (P : Matrix (Fin m) (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
            (Q : Matrix (Fin r) (Fin n) ℝ), x = ‖A - P * D * Q‖ ^ 2 } :=
      ⟨P, D, Q, rfl⟩
    have hle := hb hmem
    rw [← hPQ] at hle
    have hsvd : ‖A - A.truncatedSVD r‖ ^ 2 =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (min n m) ↦ r ≤ (j : ℕ)),
          (A.toEuclideanLin.singularValues j) ^ 2 := by
      rw [← sum_tail_singularValues_eq A r]
      exact Matrix.frobenius_norm_sub_truncatedSVD_sq A r
    exact hle.trans_eq hsvd

/-- **Theorem 1(a) (Infimum benchmark)**: `sInf` of `‖A - P * D * Q‖_F^2` over all tri-factors
equals `∑_{j ≥ r} σ_j(A)^2`. -/
theorem sInf_frobenius_sq_triFactor {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (r : ℕ) :
    sInf
        { x : ℝ | ∃ (P : Matrix (Fin m) (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
            (Q : Matrix (Fin r) (Fin n) ℝ), x = ‖A - P * D * Q‖ ^ 2 } =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (min n m) ↦ r ≤ (j : ℕ)),
        (A.toEuclideanLin.singularValues j) ^ 2 := by
  refine (isGLB_frobenius_sq_triFactor A r).csInf_eq ?_
  exact ⟨‖A - (0 : Matrix (Fin m) (Fin r) ℝ) * 0 * 0‖ ^ 2, 0, 0, 0, rfl⟩

/-- **Theorem 1(a) (Truncated SVD optimality)**: no tri-factor product `P * D * Q` improves on
`A.truncatedSVD r` in the unregularized Frobenius norm. -/
theorem frobenius_sq_truncatedSVD_le_triFactor {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (r : ℕ) (P : Matrix (Fin m) (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin n) ℝ) :
    ‖A - A.truncatedSVD r‖ ^ 2 ≤ ‖A - P * D * Q‖ ^ 2 := by
  have hsvd : ‖A - A.truncatedSVD r‖ ^ 2 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (min n m) ↦ r ≤ (j : ℕ)),
        (A.toEuclideanLin.singularValues j) ^ 2 := by
    rw [← sum_tail_singularValues_eq A r]
    exact Matrix.frobenius_norm_sub_truncatedSVD_sq A r
  rw [hsvd]
  exact (isGLB_frobenius_sq_triFactor A r).1 ⟨P, D, Q, rfl⟩

/-- **Theorem 1(b) (Regularized weighted oracle inequality on a feasible set `S`)**: for any
global minimizer `(P_*, D_*, Q_*) ∈ S` of `weightedObjective A W R` on `S`, both the full
variational inequality and the residual oracle bound hold against every `(P, D, Q) ∈ S`. -/
theorem regularized_weighted_oracle_inequality {m r n : ℕ}
    (A W : Matrix (Fin m) (Fin n) ℝ)
    {R : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ → ℝ}
    {S : Set (Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ)}
    (hR : ∀ z ∈ S, 0 ≤ R z)
    {P_star : Matrix (Fin m) (Fin r) ℝ} {D_star : Matrix (Fin r) (Fin r) ℝ}
    {Q_star : Matrix (Fin r) (Fin n) ℝ}
    (hStar : (P_star, D_star, Q_star) ∈ S)
    (hMin : IsMinOn (fun z ↦ weightedObjective A W R z.1 z.2.1 z.2.2) S
      (P_star, D_star, Q_star))
    {P : Matrix (Fin m) (Fin r) ℝ} {D : Matrix (Fin r) (Fin r) ℝ}
    {Q : Matrix (Fin r) (Fin n) ℝ} (hPDQ : (P, D, Q) ∈ S) :
    weightedObjective A W R P_star D_star Q_star ≤ weightedObjective A W R P D Q ∧
      (1 / 2 : ℝ) * ‖W ⊙ (A - P_star * D_star * Q_star)‖ ^ 2 ≤
        (1 / 2 : ℝ) * ‖W ⊙ (A - P * D * Q)‖ ^ 2 + R (P, D, Q) := by
  have hvar : weightedObjective A W R P_star D_star Q_star ≤ weightedObjective A W R P D Q :=
    isMinOn_iff.mp hMin (P, D, Q) hPDQ
  refine ⟨hvar, ?_⟩
  have hR_nn : 0 ≤ R (P_star, D_star, Q_star) := hR (P_star, D_star, Q_star) hStar
  rw [weightedObjective_def, weightedObjective_def] at hvar
  linarith

/-- Unconstrained specialization of `regularized_weighted_oracle_inequality` (`S = Set.univ`). -/
theorem regularized_weighted_oracle_inequality_univ {m r n : ℕ}
    (A W : Matrix (Fin m) (Fin n) ℝ)
    {R : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ → ℝ}
    (hR : ∀ z, 0 ≤ R z)
    {P_star : Matrix (Fin m) (Fin r) ℝ} {D_star : Matrix (Fin r) (Fin r) ℝ}
    {Q_star : Matrix (Fin r) (Fin n) ℝ}
    (hMin : IsMinOn (fun z ↦ weightedObjective A W R z.1 z.2.1 z.2.2) Set.univ
      (P_star, D_star, Q_star))
    (P : Matrix (Fin m) (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin n) ℝ) :
    weightedObjective A W R P_star D_star Q_star ≤ weightedObjective A W R P D Q ∧
      (1 / 2 : ℝ) * ‖W ⊙ (A - P_star * D_star * Q_star)‖ ^ 2 ≤
        (1 / 2 : ℝ) * ‖W ⊙ (A - P * D * Q)‖ ^ 2 + R (P, D, Q) :=
  regularized_weighted_oracle_inequality A W (fun z _ ↦ hR z) (Set.mem_univ _) hMin
    (Set.mem_univ (P, D, Q))

end RankBenchmarkAndOracle

/-! ### Theorem 4: Product-Level Stability Under Perturbations -/

section ProductStability

open scoped Matrix.Norms.Frobenius

/-- **Theorem 4 (Product-level perturbation stability)**: if `A = A₀ + E` with `‖W ⊙ E‖_F ≤ ε`
and `(P_*, D_*, Q_*) ∈ S` minimizes `weightedObjective A W R` on `S`, then for every reference
triple `(P₀, D₀, Q₀) ∈ S`,
`‖W ⊙ (A₀ - P_* * D_* * Q_*)‖_F ≤ ε + √((‖W ⊙ (A₀ - P₀ * D₀ * Q₀)‖_F + ε)^2 + 2 R(P₀, D₀, Q₀))`
(for `η₀ = ‖W ⊙ (A₀ - P₀ * D₀ * Q₀)‖_F`). -/
theorem product_stability_under_perturbation {m r n : ℕ}
    (A A₀ E W : Matrix (Fin m) (Fin n) ℝ) (hA : A = A₀ + E) {ε : ℝ}
    (hE : ‖W ⊙ E‖ ≤ ε)
    {R : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ → ℝ}
    {S : Set (Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ)}
    (hR : ∀ z ∈ S, 0 ≤ R z)
    {P_star : Matrix (Fin m) (Fin r) ℝ} {D_star : Matrix (Fin r) (Fin r) ℝ}
    {Q_star : Matrix (Fin r) (Fin n) ℝ}
    (hStar : (P_star, D_star, Q_star) ∈ S)
    (hMin : IsMinOn (fun z ↦ weightedObjective A W R z.1 z.2.1 z.2.2) S
      (P_star, D_star, Q_star))
    {P₀ : Matrix (Fin m) (Fin r) ℝ} {D₀ : Matrix (Fin r) (Fin r) ℝ}
    {Q₀ : Matrix (Fin r) (Fin n) ℝ} (h₀ : (P₀, D₀, Q₀) ∈ S) :
    let X_star := P_star * D_star * Q_star
    let X₀ := P₀ * D₀ * Q₀
    let η₀ := ‖W ⊙ (A₀ - X₀)‖
    ‖W ⊙ (A₀ - X_star)‖ ≤ ε + Real.sqrt ((η₀ + ε) ^ 2 + 2 * R (P₀, D₀, Q₀)) := by
  intro X_star X₀ η₀
  have horacle :=
    (regularized_weighted_oracle_inequality A W hR hStar hMin h₀).2
  have hres_sq : ‖W ⊙ (A - X_star)‖ ^ 2 ≤ ‖W ⊙ (A - X₀)‖ ^ 2 + 2 * R (P₀, D₀, Q₀) := by
    linarith
  have hAX₀_norm : ‖W ⊙ (A - X₀)‖ ≤ η₀ + ε := by
    have hsplit : W ⊙ (A - X₀) = W ⊙ (A₀ - X₀) + W ⊙ E := by
      rw [hA, sub_eq_add_neg, add_right_comm, ← sub_eq_add_neg, Matrix.hadamard_add]
    calc ‖W ⊙ (A - X₀)‖
        = ‖W ⊙ (A₀ - X₀) + W ⊙ E‖ := by rw [hsplit]
      _ ≤ ‖W ⊙ (A₀ - X₀)‖ + ‖W ⊙ E‖ := norm_add_le _ _
      _ ≤ η₀ + ε := add_le_add_right hE η₀
  have hAX₀_sq : ‖W ⊙ (A - X₀)‖ ^ 2 ≤ (η₀ + ε) ^ 2 := by
    have hη_nn : 0 ≤ η₀ := norm_nonneg _
    have hε_nn : 0 ≤ ε := (norm_nonneg _).trans hE
    exact pow_le_pow_left₀ (norm_nonneg _) hAX₀_norm 2
  have hR₀_nn : 0 ≤ R (P₀, D₀, Q₀) := hR (P₀, D₀, Q₀) h₀
  have hAXstar_sq : ‖W ⊙ (A - X_star)‖ ^ 2 ≤ (η₀ + ε) ^ 2 + 2 * R (P₀, D₀, Q₀) :=
    hres_sq.trans (add_le_add_left hAX₀_sq _)
  have hAXstar : ‖W ⊙ (A - X_star)‖ ≤ Real.sqrt ((η₀ + ε) ^ 2 + 2 * R (P₀, D₀, Q₀)) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hAXstar_sq
  have hsplit_star : W ⊙ (A₀ - X_star) = W ⊙ (A - X_star) - W ⊙ E := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.hadamard_apply, hA, Matrix.add_apply]
    ring
  calc ‖W ⊙ (A₀ - X_star)‖
      = ‖W ⊙ (A - X_star) - W ⊙ E‖ := by rw [hsplit_star]
    _ ≤ ‖W ⊙ (A - X_star)‖ + ‖W ⊙ E‖ := norm_sub_le _ _
    _ ≤ Real.sqrt ((η₀ + ε) ^ 2 + 2 * R (P₀, D₀, Q₀)) + ε := add_le_add hAXstar hE
    _ = ε + Real.sqrt ((η₀ + ε) ^ 2 + 2 * R (P₀, D₀, Q₀)) := add_comm _ _

/-- **Theorem 4 (Exact observed reference specialization)**: when `W ⊙ (A₀ - P₀ * D₀ * Q₀) = 0`,
`‖W ⊙ (A₀ - P_* * D_* * Q_*)‖_F ≤ ε + √(ε^2 + 2 R(P₀, D₀, Q₀))`. -/
theorem exact_reference_product_stability {m r n : ℕ}
    (A A₀ E W : Matrix (Fin m) (Fin n) ℝ) (hA : A = A₀ + E) {ε : ℝ}
    (hE : ‖W ⊙ E‖ ≤ ε)
    {R : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ → ℝ}
    {S : Set (Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ)}
    (hR : ∀ z ∈ S, 0 ≤ R z)
    {P_star : Matrix (Fin m) (Fin r) ℝ} {D_star : Matrix (Fin r) (Fin r) ℝ}
    {Q_star : Matrix (Fin r) (Fin n) ℝ}
    (hStar : (P_star, D_star, Q_star) ∈ S)
    (hMin : IsMinOn (fun z ↦ weightedObjective A W R z.1 z.2.1 z.2.2) S
      (P_star, D_star, Q_star))
    {P₀ : Matrix (Fin m) (Fin r) ℝ} {D₀ : Matrix (Fin r) (Fin r) ℝ}
    {Q₀ : Matrix (Fin r) (Fin n) ℝ} (h₀ : (P₀, D₀, Q₀) ∈ S)
    (hexact : W ⊙ (A₀ - P₀ * D₀ * Q₀) = 0) :
    ‖W ⊙ (A₀ - P_star * D_star * Q_star)‖ ≤
      ε + Real.sqrt (ε ^ 2 + 2 * R (P₀, D₀, Q₀)) := by
  have hmain := product_stability_under_perturbation A A₀ E W hA hE hR hStar hMin h₀
  simpa only [hexact, norm_zero, zero_add] using hmain

end ProductStability

/-! ### Corollary 1: Gauge Fixing, Local Factor Stability, and Global Non-Identifiability -/

section GaugeFixingAndLocalStability

open scoped Matrix.Norms.Frobenius

/-- Linear subspace of `FactorSpace m r n` fixing the top `r × r` block of `ΔP` and the left
`r × r` block of `ΔQ` to `0`. -/
def anchorGaugeSubmodule (m r n : ℕ) : Submodule ℝ (FactorSpace m r n) where
  carrier :=
    { z | (∀ (i : Fin m) (j : Fin r), (i : ℕ) < r → (factorEquiv m r n z).1 i j = 0) ∧
          (∀ (i : Fin r) (j : Fin n), (j : ℕ) < r → (factorEquiv m r n z).2.2 i j = 0) }
  zero_mem' := ⟨fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩
  add_mem' := by
    rintro z₁ z₂ ⟨hz₁P, hz₁Q⟩ ⟨hz₂P, hz₂Q⟩
    refine ⟨fun i j hi ↦ ?_, fun i j hj ↦ ?_⟩
    · simp [hz₁P i j hi, hz₂P i j hi]
    · simp [hz₁Q i j hj, hz₂Q i j hj]
  smul_mem' := by
    rintro c z ⟨hzP, hzQ⟩
    refine ⟨fun i j hi ↦ ?_, fun i j hj ↦ ?_⟩
    · simp [hzP i j hi]
    · simp [hzQ i j hj]

@[simp]
theorem mem_anchorGaugeSubmodule_iff {m r n : ℕ} {z : FactorSpace m r n} :
    z ∈ anchorGaugeSubmodule m r n ↔
      (∀ (i : Fin m) (j : Fin r), (i : ℕ) < r → (factorEquiv m r n z).1 i j = 0) ∧
      (∀ (i : Fin r) (j : Fin n), (j : ℕ) < r → (factorEquiv m r n z).2.2 i j = 0) :=
  Iff.rfl

/-- Anchor base point in `FactorSpace m r n` whose top `r × r` block of `P` is `1`, left
`r × r` block of `Q` is `1`, and `D = 0` (with remaining entries `0`). -/
noncomputable def anchorGaugeBase (m r n : ℕ) : FactorSpace m r n :=
  (factorEquiv m r n).symm
    (Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0,
     0,
     Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0)

theorem anchorGaugeBase_def (m r n : ℕ) :
    anchorGaugeBase m r n =
      (factorEquiv m r n).symm
        (Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0,
         0,
         Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0) := by
  rfl

theorem factorEquiv_anchorGaugeBase_fst {m r n : ℕ} (i : Fin m) (j : Fin r) :
    (factorEquiv m r n (anchorGaugeBase m r n)).1 i j =
      if (i : ℕ) = (j : ℕ) then 1 else 0 := by
  rw [anchorGaugeBase_def, (factorEquiv m r n).apply_symm_apply]
  rfl

@[simp]
theorem factorEquiv_anchorGaugeBase_snd_fst {m r n : ℕ} :
    (factorEquiv m r n (anchorGaugeBase m r n)).2.1 = 0 := by
  rw [anchorGaugeBase_def, (factorEquiv m r n).apply_symm_apply]

theorem factorEquiv_anchorGaugeBase_snd_snd {m r n : ℕ} (i : Fin r) (j : Fin n) :
    (factorEquiv m r n (anchorGaugeBase m r n)).2.2 i j =
      if (i : ℕ) = (j : ℕ) then 1 else 0 := by
  rw [anchorGaugeBase_def, (factorEquiv m r n).apply_symm_apply]
  rfl

/-- **Anchor gauge eliminates `(S, T)` invariance**: whenever `r ≤ m` and `r ≤ n`, any two
points `z, z'` in the affine anchor slice `anchorGaugeBase + anchorGaugeSubmodule` related by a
`GL(r)` gauge transformation `(S, T)` satisfy `S = 1`, `T = 1`, and `z' = z`. -/
theorem anchorGauge_removes_invariance {m r n : ℕ} (hrm : r ≤ m) (hrn : r ≤ n)
    {u u' : anchorGaugeSubmodule m r n}
    {S T : Matrix.GeneralLinearGroup (Fin r) ℝ}
    (hgauge :
      factorEquiv m r n (anchorGaugeBase m r n + (u' : FactorSpace m r n)) =
        ((factorEquiv m r n (anchorGaugeBase m r n + (u : FactorSpace m r n))).1 *
            (S : Matrix (Fin r) (Fin r) ℝ),
          ((S⁻¹ : Matrix.GeneralLinearGroup (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) *
            (factorEquiv m r n (anchorGaugeBase m r n + (u : FactorSpace m r n))).2.1 *
            ((T⁻¹ : Matrix.GeneralLinearGroup (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ),
          (T : Matrix (Fin r) (Fin r) ℝ) *
            (factorEquiv m r n (anchorGaugeBase m r n + (u : FactorSpace m r n))).2.2)) :
    S = 1 ∧ T = 1 ∧ u' = u := by
  let z := anchorGaugeBase m r n + (u : FactorSpace m r n)
  let z' := anchorGaugeBase m r n + (u' : FactorSpace m r n)
  have hzP_top : ∀ k l : Fin r,
      (factorEquiv m r n z).1 ⟨k.1, k.isLt.trans_le hrm⟩ l =
        if k = l then 1 else 0 := by
    intro k l
    have huP := (mem_anchorGaugeSubmodule_iff.mp u.2).1 ⟨k.1, k.isLt.trans_le hrm⟩ l k.isLt
    simp only [z, map_add, Prod.fst_add, Matrix.add_apply, factorEquiv_anchorGaugeBase_fst,
      huP, add_zero, Fin.ext_iff]
  have hz'P_top : ∀ k l : Fin r,
      (factorEquiv m r n z').1 ⟨k.1, k.isLt.trans_le hrm⟩ l =
        if k = l then 1 else 0 := by
    intro k l
    have hu'P := (mem_anchorGaugeSubmodule_iff.mp u'.2).1 ⟨k.1, k.isLt.trans_le hrm⟩ l k.isLt
    simp only [z', map_add, Prod.fst_add, Matrix.add_apply, factorEquiv_anchorGaugeBase_fst,
      hu'P, add_zero, Fin.ext_iff]
  have hzQ_left : ∀ k l : Fin r,
      (factorEquiv m r n z).2.2 k ⟨l.1, l.isLt.trans_le hrn⟩ =
        if k = l then 1 else 0 := by
    intro k l
    have huQ := (mem_anchorGaugeSubmodule_iff.mp u.2).2 k ⟨l.1, l.isLt.trans_le hrn⟩ l.isLt
    simp only [z, map_add, Prod.snd_add, Matrix.add_apply, factorEquiv_anchorGaugeBase_snd_snd,
      huQ, add_zero, Fin.ext_iff]
  have hz'Q_left : ∀ k l : Fin r,
      (factorEquiv m r n z').2.2 k ⟨l.1, l.isLt.trans_le hrn⟩ =
        if k = l then 1 else 0 := by
    intro k l
    have hu'Q := (mem_anchorGaugeSubmodule_iff.mp u'.2).2 k ⟨l.1, l.isLt.trans_le hrn⟩ l.isLt
    simp only [z', map_add, Prod.snd_add, Matrix.add_apply, factorEquiv_anchorGaugeBase_snd_snd,
      hu'Q, add_zero, Fin.ext_iff]
  have hS_mat : (S : Matrix (Fin r) (Fin r) ℝ) = 1 := by
    ext k l
    have hP := congrArg (fun x ↦ x.1 ⟨k.1, k.isLt.trans_le hrm⟩ l) hgauge
    change (factorEquiv m r n z').1 ⟨k.1, k.isLt.trans_le hrm⟩ l =
      ((factorEquiv m r n z).1 * (S : Matrix (Fin r) (Fin r) ℝ))
        ⟨k.1, k.isLt.trans_le hrm⟩ l at hP
    rw [hz'P_top k l, Matrix.mul_apply] at hP
    have hsum : (∑ j : Fin r, (factorEquiv m r n z).1 ⟨k.1, k.isLt.trans_le hrm⟩ j *
        (S : Matrix (Fin r) (Fin r) ℝ) j l) = (S : Matrix (Fin r) (Fin r) ℝ) k l := by
      simp_rw [hzP_top k]
      simp
    rw [hsum] at hP
    simpa [Matrix.one_apply] using hP.symm
  have hT_mat : (T : Matrix (Fin r) (Fin r) ℝ) = 1 := by
    ext k l
    have hQ := congrArg (fun x ↦ x.2.2 k ⟨l.1, l.isLt.trans_le hrn⟩) hgauge
    change (factorEquiv m r n z').2.2 k ⟨l.1, l.isLt.trans_le hrn⟩ =
      ((T : Matrix (Fin r) (Fin r) ℝ) * (factorEquiv m r n z).2.2)
        k ⟨l.1, l.isLt.trans_le hrn⟩ at hQ
    rw [hz'Q_left k l, Matrix.mul_apply] at hQ
    have hsum : (∑ i : Fin r, (T : Matrix (Fin r) (Fin r) ℝ) k i *
        (factorEquiv m r n z).2.2 i ⟨l.1, l.isLt.trans_le hrn⟩) =
        (T : Matrix (Fin r) (Fin r) ℝ) k l := by
      simp_rw [fun i ↦ hzQ_left i l]
      simp
    rw [hsum] at hQ
    simpa [Matrix.one_apply] using hQ.symm
  have hS : S = 1 := Units.ext hS_mat
  have hT : T = 1 := Units.ext hT_mat
  refine ⟨hS, hT, ?_⟩
  subst hS hT
  simp only [inv_one, Units.val_one, Matrix.mul_one, Matrix.one_mul] at hgauge
  have hz_eq : z' = z := (factorEquiv m r n).injective hgauge
  exact Subtype.ext (add_left_cancel hz_eq)

/-- Weighted objective restricted to a gauge-fixed affine subspace `zBase + V`. -/
noncomputable def gaugeObjective {m r n : ℕ} (A W : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ → ℝ)
    (zBase : FactorSpace m r n) (V : Submodule ℝ (FactorSpace m r n)) (u : V) : ℝ :=
  let f := factorEquiv m r n (zBase + (u : FactorSpace m r n))
  weightedObjective A W R f.1 f.2.1 f.2.2

theorem gaugeObjective_def {m r n : ℕ} (A W : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ → ℝ)
    (zBase : FactorSpace m r n) (V : Submodule ℝ (FactorSpace m r n)) (u : V) :
    gaugeObjective A W R zBase V u =
      let f := factorEquiv m r n (zBase + (u : FactorSpace m r n))
      weightedObjective A W R f.1 f.2.1 f.2.2 := by
  rfl

@[simp]
theorem gaugeObjective_apply {m r n : ℕ} (A W : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ → ℝ)
    (zBase : FactorSpace m r n) (V : Submodule ℝ (FactorSpace m r n)) (u : V) :
    gaugeObjective A W R zBase V u =
      weightedObjective A W R
        (factorEquiv m r n (zBase + (u : FactorSpace m r n))).1
        (factorEquiv m r n (zBase + (u : FactorSpace m r n))).2.1
        (factorEquiv m r n (zBase + (u : FactorSpace m r n))).2.2 := by
  rfl

/-- **Corollary 1 (Local factor stability under gauge fixing)**: on an open convex neighborhood
`U ⊆ V` of a gauge-fixed affine subspace `zBase + V`, if `Ψ_{A₀}` is `C²` and `μ`-strongly convex
(`μ > 0`) on `U`, `‖∇Ψ_A - ∇Ψ_{A₀}‖ ≤ L ‖W ⊙ (A - A₀)‖_F` on `U`, and `u₀, u_A ∈ U` are local
minimizers of `Ψ_{A₀}` and `Ψ_A` respectively, then
`‖u_A - u₀‖ ≤ (L / μ) ‖W ⊙ (A - A₀)‖_F` and `‖D_A - D₀‖_F ≤ (L / μ) ‖W ⊙ (A - A₀)‖_F`. -/
theorem local_factor_stability_under_gauge_fixing {m r n : ℕ}
    (A A₀ W : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ → ℝ)
    (zBase : FactorSpace m r n) (V : Submodule ℝ (FactorSpace m r n))
    {U : Set V} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {u₀ uA : V} (hu₀ : u₀ ∈ U) (huA : uA ∈ U)
    (hg₀_c2 : ContDiffOn ℝ 2 (gaugeObjective A₀ W R zBase V) U)
    (hg_diff : DifferentiableAt ℝ (gaugeObjective A W R zBase V) uA)
    (hmin₀ : IsLocalMin (gaugeObjective A₀ W R zBase V) u₀)
    (hminA : IsLocalMin (gaugeObjective A W R zBase V) uA)
    {μ L : ℝ} (hμ_pos : 0 < μ)
    (hHess : ∀ u ∈ U, ∀ v : V,
      μ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient (gaugeObjective A₀ W R zBase V)) u v, v⟫_ℝ)
    (hL : ∀ u ∈ U,
      ‖gradient (gaugeObjective A W R zBase V) u -
          gradient (gaugeObjective A₀ W R zBase V) u‖ ≤ L * ‖W ⊙ (A - A₀)‖) :
    ‖(uA : FactorSpace m r n) - (u₀ : FactorSpace m r n)‖ ≤
        (L / μ) * ‖W ⊙ (A - A₀)‖ ∧
      ‖(factorEquiv m r n (zBase + (uA : FactorSpace m r n))).2.1 -
          (factorEquiv m r n (zBase + (u₀ : FactorSpace m r n))).2.1‖ ≤
        (L / μ) * ‖W ⊙ (A - A₀)‖ := by
  let g₀ := gaugeObjective A₀ W R zBase V
  let g := gaugeObjective A W R zBase V
  have hg₀_at₀ : ContDiffAt ℝ 2 g₀ u₀ := hg₀_c2.contDiffAt (hU_open.mem_nhds hu₀)
  have hg₀_diff₀ : DifferentiableAt ℝ g₀ u₀ := hg₀_at₀.differentiableAt (by norm_num)
  have hgrad₀ : gradient g₀ u₀ = 0 :=
    TauCeti.gradient_eq_zero_iff.mpr (hmin₀.hasFDerivAt_eq_zero hg₀_diff₀.hasFDerivAt)
  have hgradA : gradient g uA = 0 :=
    TauCeti.gradient_eq_zero_iff.mpr (hminA.hasFDerivAt_eq_zero hg_diff.hasFDerivAt)
  let v : V := uA - u₀
  let γ : ℝ → V := fun t ↦ u₀ + t • v
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ U := by
    intro t ht
    have hseg : (1 - t) • u₀ + t • uA ∈ U :=
      hU_conv hu₀ huA (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have hγ_eq : γ t = (1 - t) • u₀ + t • uA := by
      simp only [γ, v, smul_sub, sub_smul, one_smul]
      abel
    rwa [hγ_eq]
  let φ : ℝ → ℝ := fun t ↦ ⟪gradient g₀ (γ t), v⟫_ℝ
  let φ' : ℝ → ℝ := fun t ↦ ⟪fderiv ℝ (gradient g₀) (γ t) v, v⟫_ℝ
  have hφ_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := by
    intro t ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le (zero_le_one' ℝ)] using ht
    have hγ_c2 : ContDiffAt ℝ 2 g₀ (γ t) := hg₀_c2.contDiffAt (hU_open.mem_nhds (hγ_mem t ht_icc))
    have hgrad_c1 : ContDiffAt ℝ 1 (gradient g₀) (γ t) :=
      hγ_c2.gradient_right (by norm_num)
    have hgrad_diff : DifferentiableAt ℝ (gradient g₀) (γ t) :=
      hgrad_c1.differentiableAt one_ne_zero
    have hγ_deriv : HasDerivAt γ v t := by
      simpa [γ] using HasDerivAt.const_add u₀ (HasDerivAt.smul_const (hasDerivAt_id t) v)
    have hcomp : HasDerivAt (fun s ↦ gradient g₀ (γ s))
        ((fderiv ℝ (gradient g₀) (γ t)) v) t :=
      hgrad_diff.hasFDerivAt.comp_hasDerivAt t hγ_deriv
    simpa [φ, φ'] using HasDerivAt.inner ℝ hcomp (hasDerivAt_const t v)
  have hφ'_int : IntervalIntegrable φ' MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (zero_le_one' ℝ)]
    intro t ht
    have hγ_c2 : ContDiffAt ℝ 2 g₀ (γ t) := hg₀_c2.contDiffAt (hU_open.mem_nhds (hγ_mem t ht))
    have hhess_cont : ContinuousAt (fderiv ℝ (gradient g₀)) (γ t) :=
      hγ_c2.continuousAt_fderiv_gradient le_rfl
    have hγ_cont : ContinuousAt γ t :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have hcomp_cont : ContinuousAt (fun s ↦ fderiv ℝ (gradient g₀) (γ s)) t :=
      hhess_cont.comp hγ_cont
    have happly_cont : ContinuousAt (fun s ↦ (fderiv ℝ (gradient g₀) (γ s)) v) t :=
      (ContinuousLinearMap.apply ℝ V v).continuous.continuousAt.comp hcomp_cont
    exact (happly_cont.inner continuousAt_const).continuousWithinAt
  have hftc : ∫ t in (0 : ℝ)..1, φ' t = φ 1 - φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hφ_deriv hφ'_int
  have hmono : μ * ‖v‖ ^ 2 ≤ ∫ t in (0 : ℝ)..1, φ' t := by
    have hconst_eq : μ * ‖v‖ ^ 2 = ∫ _t in (0 : ℝ)..1, (μ * ‖v‖ ^ 2) := by
      simp
    rw [hconst_eq]
    refine intervalIntegral.integral_mono_on zero_le_one
      intervalIntegrable_const hφ'_int fun t ht ↦ ?_
    exact hHess (γ t) (hγ_mem t ht) v
  have hφ_sub : φ 1 - φ 0 = ⟪gradient g₀ uA - gradient g uA, v⟫_ℝ := by
    have hγ1 : γ 1 = uA := by simp [γ, v]
    have hγ0 : γ 0 = u₀ := by simp [γ]
    simp only [φ, hγ1, hγ0, hgrad₀, inner_zero_left, sub_zero, hgradA, sub_zero]
  have hquad : μ * ‖v‖ ^ 2 ≤ (L * ‖W ⊙ (A - A₀)‖) * ‖v‖ := by
    calc μ * ‖v‖ ^ 2 ≤ ∫ t in (0 : ℝ)..1, φ' t := hmono
      _ = ⟪gradient g₀ uA - gradient g uA, v⟫_ℝ := hftc.trans hφ_sub
      _ ≤ ‖gradient g₀ uA - gradient g uA‖ * ‖v‖ := real_inner_le_norm _ _
      _ = ‖gradient g uA - gradient g₀ uA‖ * ‖v‖ := by rw [norm_sub_rev]
      _ ≤ (L * ‖W ⊙ (A - A₀)‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (hL uA huA) (norm_nonneg v)
  have hL_nonneg : 0 ≤ L * ‖W ⊙ (A - A₀)‖ :=
    (norm_nonneg _).trans (hL uA huA)
  have hv_bound : ‖v‖ ≤ (L / μ) * ‖W ⊙ (A - A₀)‖ := by
    by_cases hv : v = 0
    · rw [hv, norm_zero]
      rw [div_mul_eq_mul_div]
      exact div_nonneg hL_nonneg hμ_pos.le
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hμv : μ * ‖v‖ ≤ L * ‖W ⊙ (A - A₀)‖ := by
        nlinarith [hquad]
      calc ‖v‖ = (μ * ‖v‖) / μ := by field_simp [hμ_pos.ne']
        _ ≤ (L * ‖W ⊙ (A - A₀)‖) / μ := div_le_div_of_nonneg_right hμv hμ_pos.le
        _ = (L / μ) * ‖W ⊙ (A - A₀)‖ := by ring
  have hv_coe : ‖(uA : FactorSpace m r n) - (u₀ : FactorSpace m r n)‖ = ‖v‖ := rfl
  have hD_diff :
      ‖(factorEquiv m r n (zBase + (uA : FactorSpace m r n))).2.1 -
          (factorEquiv m r n (zBase + (u₀ : FactorSpace m r n))).2.1‖ ≤ ‖v‖ := by
    have hle := frob_norm_D_sub_le (zBase + (uA : FactorSpace m r n))
      (zBase + (u₀ : FactorSpace m r n))
    have hsub : zBase + (uA : FactorSpace m r n) - (zBase + (u₀ : FactorSpace m r n)) =
        (uA : FactorSpace m r n) - (u₀ : FactorSpace m r n) := by
      abel
    rwa [hsub, hv_coe] at hle
  exact ⟨hv_coe.symm ▸ hv_bound, hD_diff.trans hv_bound⟩

/-- **Failure of global factor stability (unregularized gauge scaling)**: for `[NeZero r]`,
`A₀ = 0`, and zero regularization `R = 0`, even at zero data perturbation (`A = A₀`) there exist
global minimizers of `weightedObjective A₀ W 0` whose cores differ by more than any `C : ℝ`. -/
theorem exists_unbounded_core_diff_zero_reg {m r n : ℕ} [NeZero r]
    (W : Matrix (Fin m) (Fin n) ℝ) (C : ℝ) :
    ∃ (P₀ P₁ : Matrix (Fin m) (Fin r) ℝ) (D₀ D₁ : Matrix (Fin r) (Fin r) ℝ)
      (Q₀ Q₁ : Matrix (Fin r) (Fin n) ℝ),
      IsMinOn (fun z ↦ weightedObjective (0 : Matrix (Fin m) (Fin n) ℝ) W 0 z.1 z.2.1 z.2.2)
        Set.univ (P₀, D₀, Q₀) ∧
      IsMinOn (fun z ↦ weightedObjective (0 : Matrix (Fin m) (Fin n) ℝ) W 0 z.1 z.2.1 z.2.2)
        Set.univ (P₁, D₁, Q₁) ∧
      C < ‖D₁ - D₀‖ := by
  let s : ℝ := |C| + 1
  refine ⟨0, 0, 0, s • (1 : Matrix (Fin r) (Fin r) ℝ), 0, 0, ?_, ?_, ?_⟩
  · refine isMinOn_iff.mpr fun z _ ↦ ?_
    simp only [weightedObjective_def, Pi.zero_apply, add_zero, Matrix.mul_zero, sub_zero,
      Matrix.hadamard_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero]
    positivity
  · refine isMinOn_iff.mpr fun z _ ↦ ?_
    simp only [weightedObjective_def, Pi.zero_apply, add_zero, Matrix.mul_zero, Matrix.zero_mul,
      sub_zero, Matrix.hadamard_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero]
    positivity
  · rw [sub_zero]
    have hsq : ‖s • (1 : Matrix (Fin r) (Fin r) ℝ)‖ ^ 2 = (r : ℝ) * s ^ 2 :=
      frob_norm_smul_one_sq r s
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (NeZero.pos r)
    have hs_pos : 0 < s := by positivity
    have hs_le_sq : s ^ 2 ≤ ‖s • (1 : Matrix (Fin r) (Fin r) ℝ)‖ ^ 2 := by
      rw [hsq]
      exact le_mul_of_one_le_left (sq_nonneg s) hr1
    have hs_le : s ≤ ‖s • (1 : Matrix (Fin r) (Fin r) ℝ)‖ :=
      (sq_le_sq₀ hs_pos.le (norm_nonneg _)).mp hs_le_sq
    linarith [le_abs_self C]

/-- **Core-conditioning gauge ambiguity** (reusing the `2 × 2` example `diag(1, ε)`): for
`0 < ε < 1`, both `(1, diag(1, ε), 1)` and `(diag(1, √ε), 1, diag(1, √ε))` exactly factor
`A₀ = diag(1, ε)` (`weightedObjective A₀ W 0 = 0`), yet their cores differ by `1 - ε > 0`
even at zero perturbation (`A = A₀`). -/
theorem ex_core_conditioning_nonuniqueness (W : Matrix (Fin 2) (Fin 2) ℝ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun i ↦ if i = 0 then 1 else ε)
    let D₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun i ↦ if i = 0 then 1 else ε)
    let P₁ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.diagonal (fun i ↦ if i = 0 then 1 else Real.sqrt ε)
    let D₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    IsMinOn (fun z ↦ weightedObjective A₀ W 0 z.1 z.2.1 z.2.2) Set.univ (1, D₀, 1) ∧
      IsMinOn (fun z ↦ weightedObjective A₀ W 0 z.1 z.2.1 z.2.2) Set.univ (P₁, D₁, P₁) ∧
      1 - ε ≤ ‖D₁ - D₀‖ := by
  intro A₀ D₀ P₁ D₁
  have hprod₀ : (1 : Matrix (Fin 2) (Fin 2) ℝ) * D₀ * 1 = A₀ := by
    simp [A₀, D₀]
  have hprod₁ : P₁ * D₁ * P₁ = A₀ := by
    ext i j
    simp only [P₁, D₁, A₀, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij
      by_cases hi : i = 0
      · simp [hi]
      · simp [hi, Real.mul_self_sqrt hε0.le]
    · simp [hij]
  refine ⟨?_, ?_, ?_⟩
  · refine isMinOn_iff.mpr fun z _ ↦ ?_
    simp only [weightedObjective_def, Pi.zero_apply, add_zero, hprod₀, sub_self,
      Matrix.hadamard_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero]
    positivity
  · refine isMinOn_iff.mpr fun z _ ↦ ?_
    simp only [weightedObjective_def, Pi.zero_apply, add_zero, hprod₁, sub_self,
      Matrix.hadamard_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero]
    positivity
  · have hsq : (1 - ε) ^ 2 ≤ ‖D₁ - D₀‖ ^ 2 := by
      rw [frob_norm_sq_eq_sum_sq]
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [Fin.sum_univ_two, D₁, D₀, Matrix.sub_apply, Matrix.one_apply,
        Matrix.diagonal_apply, Fin.isValue, ↓reduceIte, h01, h10, sub_self]
      nlinarith [sq_nonneg (1 - ε)]
    exact (sq_le_sq₀ (by linarith) (norm_nonneg _)).mp hsq

/-- **Failure of global factor Lipschitz stability even under strictly positive ridge
regularization**: for `quadraticObjective` with `αP = αD = αQ = 1`, orthogonal sign symmetry
`(P, D, Q) ↦ (-P, -D, Q)` preserves the objective, so global minimizers of the same matrix `A₀`
need not have equal cores and no global bound `‖D_A - D₀‖_F ≤ C ‖A - A₀‖_F` can hold. -/
theorem not_global_factor_lipschitz_quadraticReg :
    ¬ ∃ C : ℝ, ∀ (A A₀ : Matrix (Fin 1) (Fin 1) ℝ)
      (P₀ : Matrix (Fin 1) (Fin 1) ℝ) (D₀ : Matrix (Fin 1) (Fin 1) ℝ)
      (Q₀ : Matrix (Fin 1) (Fin 1) ℝ)
      (PA : Matrix (Fin 1) (Fin 1) ℝ) (DA : Matrix (Fin 1) (Fin 1) ℝ)
      (QA : Matrix (Fin 1) (Fin 1) ℝ),
      IsMinOn (fun z ↦ quadraticObjective A₀ 1 1 1 z.1 z.2.1 z.2.2) Set.univ (P₀, D₀, Q₀) →
      IsMinOn (fun z ↦ quadraticObjective A 1 1 1 z.1 z.2.1 z.2.2) Set.univ (PA, DA, QA) →
      ‖DA - D₀‖ ≤ C * ‖A - A₀‖ := by
  rintro ⟨C, hC⟩
  let A₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 10
  obtain ⟨P₀, D₀, Q₀, hmin₀⟩ :=
    exists_global_minimizer_quadraticObjective (m := 1) (r := 1) (n := 1) A₀
      one_pos one_pos one_pos
  have hD₀_ne : D₀ ≠ 0 := by
    intro hD₀
    let M : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    have hle : quadraticObjective A₀ 1 1 1 P₀ D₀ Q₀ ≤
        quadraticObjective A₀ 1 1 1 M M M :=
      isMinOn_iff.mp hmin₀ (M, M, M) (Set.mem_univ _)
    have hval_test : quadraticObjective A₀ 1 1 1 M M M = 8 := by
      have hsub_sq : ‖A₀ - M * M * M‖ ^ 2 = 4 := by
        rw [frob_norm_sq_eq_sum_sq]
        simp [A₀, M]
        norm_num
      have hM_sq : ‖M‖ ^ 2 = 4 := by
        simpa [M] using (frob_norm_smul_one_sq 1 2).trans (by norm_num)
      rw [quadraticObjective_def, quadraticReg_def, hsub_sq, hM_sq]
      norm_num
    have hval_zero : 50 ≤ quadraticObjective A₀ 1 1 1 P₀ D₀ Q₀ := by
      rw [quadraticObjective_def, hD₀, Matrix.mul_zero, Matrix.zero_mul, sub_zero]
      have hA_sq : ‖A₀‖ ^ 2 = 100 := by
        rw [frob_norm_sq_eq_sum_sq]
        simp [A₀]
        norm_num
      have hreg := quadraticReg_nonneg (m := 1) (r := 1) (n := 1)
        (αP := 1) (αD := 1) (αQ := 1) zero_le_one zero_le_one zero_le_one P₀ 0 Q₀
      linarith
    linarith
  let U : Matrix.unitaryGroup (Fin 1) ℝ :=
    ⟨-1, by simp [Matrix.mem_unitaryGroup_iff]⟩
  let V : Matrix.unitaryGroup (Fin 1) ℝ := 1
  have hgauge : quadraticObjective A₀ 1 1 1 (-P₀) (-D₀) Q₀ =
      quadraticObjective A₀ 1 1 1 P₀ D₀ Q₀ := by
    have h := quadraticObjective_unitary_gauge A₀ 1 1 1 P₀ D₀ Q₀ U V
    simpa [U, V] using h
  have hmin_neg : IsMinOn (fun z ↦ quadraticObjective A₀ 1 1 1 z.1 z.2.1 z.2.2)
      Set.univ (-P₀, -D₀, Q₀) := by
    refine isMinOn_iff.mpr fun z hz ↦ ?_
    rw [hgauge]
    exact isMinOn_iff.mp hmin₀ z hz
  have hbound := hC A₀ A₀ P₀ D₀ Q₀ (-P₀) (-D₀) Q₀ hmin₀ hmin_neg
  rw [sub_self, norm_zero, mul_zero] at hbound
  have hD_pos : 0 < ‖-D₀ - D₀‖ := by
    have h2 : -D₀ - D₀ = (-2 : ℝ) • D₀ := by
      ext i j; simp; ring
    rw [h2, norm_smul]
    exact mul_pos (by norm_num) (norm_pos_iff.mpr hD₀_ne)
  linarith

private lemma hessian_nonneg_of_isLocalMin {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {h : E → ℝ} {u₀ : E}
    (hc2 : ContDiffAt ℝ 2 h u₀) (hmin : IsLocalMin h u₀) (v : E) :
    0 ≤ ⟪fderiv ℝ (gradient h) u₀ v, v⟫_ℝ := by
  by_contra hlt
  push Not at hlt
  let γ : ℝ → E := fun t ↦ u₀ + t • v
  have hγ0 : γ 0 = u₀ := by simp [γ]
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have htend : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 u₀) := hγ0 ▸ hγ_cont.continuousAt
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
    simpa [γ] using HasDerivAt.const_add u₀ (HasDerivAt.smul_const (hasDerivAt_id t) v)
  let φ : ℝ → ℝ := fun t ↦ ⟪gradient h (γ t), v⟫_ℝ
  let φ' : ℝ → ℝ := fun t ↦ ⟪fderiv ℝ (gradient h) (γ t) v, v⟫_ℝ
  have hgrad₀ : gradient h u₀ = 0 :=
    TauCeti.gradient_eq_zero_iff.mpr
      (hmin.hasFDerivAt_eq_zero (hc2.differentiableAt (by norm_num)).hasFDerivAt)
  have hφ0 : φ 0 = 0 := by
    dsimp [φ]
    rw [hγ0, hgrad₀, inner_zero_left]
  have hφ'0 : φ' 0 < 0 := by simpa [φ', hγ0] using hlt
  have hφ'_cont : ContinuousAt φ' 0 := by
    have hcomp : ContinuousAt (fun t ↦ fderiv ℝ (gradient h) (γ t)) 0 :=
      (hc2.continuousAt_fderiv_gradient le_rfl).comp_of_eq hγ_cont.continuousAt hγ0
    have happly : ContinuousAt (fun t ↦ (fderiv ℝ (gradient h) (γ t)) v) 0 :=
      (ContinuousLinearMap.apply ℝ E v).continuous.continuousAt.comp hcomp
    exact ContinuousAt.inner (𝕜 := ℝ) happly continuousAt_const
  have hev_all : ∀ᶠ t : ℝ in 𝓝 0,
      ContDiffAt ℝ 2 h (γ t) ∧ DifferentiableAt ℝ (gradient h) (γ t) ∧
      h u₀ ≤ h (γ t) ∧ φ' t < 0 :=
    (htend.eventually (hc2.eventually (by norm_num))).and
      ((htend.eventually (hc2.eventually_differentiableAt_gradient le_rfl)).and
        ((htend.eventually hmin).and (hφ'_cont.eventually (Iio_mem_nhds hφ'0))))
  rw [Metric.eventually_nhds_iff] at hev_all
  rcases hev_all with ⟨δ, hδ_pos, hδ⟩
  let t₀ : ℝ := δ / 2
  have ht₀_pos : 0 < t₀ := by positivity
  have hmem_ball : ∀ s ∈ Set.Icc (0 : ℝ) t₀, dist s 0 < δ := fun s hs ↦ by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact lt_of_le_of_lt hs.2 (half_lt_self hδ_pos)
  have hg_cont : ContinuousOn (fun s ↦ h (γ s)) (Set.Icc 0 t₀) := fun s hs ↦
    ((hδ (hmem_ball s hs)).1.continuousAt.comp
      hγ_cont.continuousAt).continuousWithinAt
  have hg_deriv : ∀ s ∈ Set.Ioo 0 t₀, HasDerivAt (fun τ ↦ h (γ τ)) (φ s) s := fun s hs ↦ by
    have hdiff := (hδ (hmem_ball s ⟨hs.1.le, hs.2.le⟩)).1.differentiableAt (by norm_num)
    have hcomp : HasDerivAt (fun τ ↦ h (γ τ)) ((fderiv ℝ h (γ s)) v) s :=
      hdiff.hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)
    rwa [show φ s = (fderiv ℝ h (γ s)) v by simp [φ, inner_gradient_left]]
  obtain ⟨c₁, hc₁_mem, hc₁_slope⟩ :=
    exists_hasDerivAt_eq_slope (fun s ↦ h (γ s)) φ ht₀_pos hg_cont hg_deriv
  have hφ_cont : ContinuousOn φ (Set.Icc 0 c₁) := fun s hs ↦ by
    have hdiff := (hδ (hmem_ball s ⟨hs.1, hs.2.trans hc₁_mem.2.le⟩)).2.1
    exact ((hdiff.continuousAt.comp hγ_cont.continuousAt).inner (𝕜 := ℝ)
      continuousAt_const).continuousWithinAt
  have hφ_deriv : ∀ s ∈ Set.Ioo 0 c₁, HasDerivAt φ (φ' s) s := fun s hs ↦ by
    have hdiff := (hδ (hmem_ball s ⟨hs.1.le, hs.2.le.trans hc₁_mem.2.le⟩)).2.1
    simpa [φ, φ'] using
      HasDerivAt.inner ℝ (hdiff.hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)) (hasDerivAt_const s v)
  obtain ⟨c₂, hc₂_mem, hc₂_slope⟩ := exists_hasDerivAt_eq_slope φ φ' hc₁_mem.1 hφ_cont hφ_deriv
  have hφ'c₂_neg : φ' c₂ < 0 :=
    (hδ (hmem_ball c₂ ⟨hc₂_mem.1.le, hc₂_mem.2.le.trans hc₁_mem.2.le⟩)).2.2.2
  have hφc₁_neg : φ c₁ < 0 := by
    simp only [hφ0, sub_zero] at hc₂_slope
    rw [eq_div_iff hc₁_mem.1.ne'] at hc₂_slope
    rw [← hc₂_slope]
    exact mul_neg_of_neg_of_pos hφ'c₂_neg hc₁_mem.1
  have hdiff_neg : h (γ t₀) - h u₀ < 0 := by
    simp only [hγ0, sub_zero] at hc₁_slope
    rw [eq_div_iff ht₀_pos.ne'] at hc₁_slope
    rw [← hc₁_slope]
    exact mul_neg_of_neg_of_pos hφc₁_neg ht₀_pos
  have hmin_t₀ : h u₀ ≤ h (γ t₀) := (hδ (hmem_ball t₀ ⟨ht₀_pos.le, le_rfl⟩)).2.2.1
  linarith

private lemma contDiff_anchor_entry {m r n : ℕ}
    (zBase : FactorSpace m r n) (V : Submodule ℝ (FactorSpace m r n)) :
    (∀ i j, ContDiff ℝ 2 (fun u : V ↦
      (factorEquiv m r n (zBase + (u : FactorSpace m r n))).1 i j)) ∧
    (∀ i j, ContDiff ℝ 2 (fun u : V ↦
      (factorEquiv m r n (zBase + (u : FactorSpace m r n))).2.1 i j)) ∧
    (∀ i j, ContDiff ℝ 2 (fun u : V ↦
      (factorEquiv m r n (zBase + (u : FactorSpace m r n))).2.2 i j)) := by
  have hcoe : ContDiff ℝ 2 (fun u : V ↦ zBase + (u : FactorSpace m r n)) :=
    contDiff_const.add V.subtypeL.contDiff
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · have hp : ContDiff ℝ 2
        (EuclideanSpace.proj (Sum.inl (i, j)) : FactorSpace m r n →L[ℝ] ℝ) :=
      ContinuousLinearMap.contDiff _
    simpa only [Function.comp_def, EuclideanSpace.coe_proj, factorEquiv_apply_fst] using
      hp.comp hcoe
  · have hp : ContDiff ℝ 2
        (EuclideanSpace.proj (Sum.inr (Sum.inl (i, j))) : FactorSpace m r n →L[ℝ] ℝ) :=
      ContinuousLinearMap.contDiff _
    simpa only [Function.comp_def, EuclideanSpace.coe_proj, factorEquiv_apply_snd_fst] using
      hp.comp hcoe
  · have hp : ContDiff ℝ 2
        (EuclideanSpace.proj (Sum.inr (Sum.inr (i, j))) : FactorSpace m r n →L[ℝ] ℝ) :=
      ContinuousLinearMap.contDiff _
    simpa only [Function.comp_def, EuclideanSpace.coe_proj, factorEquiv_apply_snd_snd] using
      hp.comp hcoe

private lemma contDiff_triProd_entry {m r n : ℕ}
    (zBase : FactorSpace m r n) (V : Submodule ℝ (FactorSpace m r n))
    (i : Fin m) (j : Fin n) :
    ContDiff ℝ 2 (fun u : V ↦
      ((factorEquiv m r n (zBase + (u : FactorSpace m r n))).1 *
        (factorEquiv m r n (zBase + (u : FactorSpace m r n))).2.1 *
        (factorEquiv m r n (zBase + (u : FactorSpace m r n))).2.2) i j) := by
  obtain ⟨hP, hD, hQ⟩ := contDiff_anchor_entry zBase V
  have hmul : ∀ u : V,
      ((factorEquiv m r n (zBase + (u : FactorSpace m r n))).1 *
        (factorEquiv m r n (zBase + (u : FactorSpace m r n))).2.1 *
        (factorEquiv m r n (zBase + (u : FactorSpace m r n))).2.2) i j =
      ∑ k : Fin r, ∑ l : Fin r,
        (factorEquiv m r n (zBase + (u : FactorSpace m r n))).1 i l *
          (factorEquiv m r n (zBase + (u : FactorSpace m r n))).2.1 l k *
          (factorEquiv m r n (zBase + (u : FactorSpace m r n))).2.2 k j := fun u ↦ by
    simp only [Matrix.mul_apply, Finset.sum_mul]
  simp_rw [hmul]
  refine ContDiff.sum fun k _ ↦ ContDiff.sum fun l _ ↦ ((hP i l).mul (hD l k)).mul (hQ k j)

private lemma contDiff_gaugeObjective_quad {m r n : ℕ}
    (A W : Matrix (Fin m) (Fin n) ℝ) (αP αD αQ : ℝ)
    (zBase : FactorSpace m r n) (V : Submodule ℝ (FactorSpace m r n)) :
    ContDiff ℝ 2 (gaugeObjective A W
      (fun z ↦ quadraticReg αP αD αQ z.1 z.2.1 z.2.2) zBase V) := by
  obtain ⟨hP, hD, hQ⟩ := contDiff_anchor_entry zBase V
  have hfun : gaugeObjective A W (fun z ↦ quadraticReg αP αD αQ z.1 z.2.1 z.2.2) zBase V =
      fun u : V ↦
        (1 / 2 : ℝ) * (∑ i : Fin m, ∑ j : Fin n,
          (W i j * (A i j -
            ((factorEquiv m r n (zBase + (u : FactorSpace m r n))).1 *
              (factorEquiv m r n (zBase + (u : FactorSpace m r n))).2.1 *
              (factorEquiv m r n (zBase + (u : FactorSpace m r n))).2.2) i j)) ^ 2) +
        ((αP / 2) * (∑ i : Fin m, ∑ j : Fin r,
            ((factorEquiv m r n (zBase + (u : FactorSpace m r n))).1 i j) ^ 2) +
          (αD / 2) * (∑ i : Fin r, ∑ j : Fin r,
            ((factorEquiv m r n (zBase + (u : FactorSpace m r n))).2.1 i j) ^ 2) +
          (αQ / 2) * (∑ i : Fin r, ∑ j : Fin n,
            ((factorEquiv m r n (zBase + (u : FactorSpace m r n))).2.2 i j) ^ 2)) := by
    ext u
    simp only [gaugeObjective_apply, weightedObjective_def, quadraticReg_def,
      frob_norm_sq_eq_sum_sq, Matrix.hadamard_apply, Matrix.sub_apply]
  rw [hfun]
  refine (contDiff_const.mul (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    (contDiff_const.mul (contDiff_const.sub (contDiff_triProd_entry zBase V i j))).pow 2)).add ?_
  exact ((contDiff_const.mul (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ (hP i j).pow 2)).add
    (contDiff_const.mul (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ (hD i j).pow 2))).add
    (contDiff_const.mul (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ (hQ i j).pow 2))

private def witnessDiagMatrix (c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal fun i ↦ if (i : ℕ) < 2 then c else 0

private lemma witnessDiagMatrix_rank_two {c : ℝ} (hc : c ≠ 0) :
    (witnessDiagMatrix c).rank = 2 := by
  rw [witnessDiagMatrix, Matrix.rank_diagonal, Fintype.card_subtype]
  have hfilter : Finset.univ.filter
      (fun i : Fin 3 ↦ (if (i : ℕ) < 2 then c else 0) ≠ 0) = {0, 1} := by
    ext i
    fin_cases i <;> simp [hc]
  rw [hfilter]
  decide

private noncomputable def witnessCenter (c : ℝ) : anchorGaugeSubmodule 3 2 3 :=
  ⟨(factorEquiv 3 2 3).symm (0, c • (1 : Matrix (Fin 2) (Fin 2) ℝ), 0), by
    rw [mem_anchorGaugeSubmodule_iff, (factorEquiv 3 2 3).apply_symm_apply]
    simp⟩

private noncomputable def witnessExtra (c : ℝ) (u : anchorGaugeSubmodule 3 2 3) : ℝ :=
  let f := factorEquiv 3 2 3 (anchorGaugeBase 3 2 3 + (u : FactorSpace 3 2 3))
  (1 / 2 : ℝ) * ‖f.2.1 - c • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ^ 2 +
    (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
      if (i : ℕ) = 2 ∨ (j : ℕ) = 2 then ((f.1 * f.2.1 * f.2.2) i j) ^ 2 else 0

private lemma witnessExtra_nonneg (c : ℝ) (u : anchorGaugeSubmodule 3 2 3) :
    0 ≤ witnessExtra c u := by
  dsimp only [witnessExtra]
  refine add_nonneg (by positivity) (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_))
  split_ifs <;> positivity

private lemma witnessExtra_at_center (c : ℝ) :
    witnessExtra c (witnessCenter c) = 0 := by
  dsimp only [witnessExtra, witnessCenter]
  have hf : factorEquiv 3 2 3 (anchorGaugeBase 3 2 3 +
      ((factorEquiv 3 2 3).symm (0, c • (1 : Matrix (Fin 2) (Fin 2) ℝ), 0))) =
      (Matrix.of (fun (i : Fin 3) (j : Fin 2) ↦ if (i : ℕ) = (j : ℕ) then 1 else 0),
       c • (1 : Matrix (Fin 2) (Fin 2) ℝ),
       Matrix.of (fun (i : Fin 2) (j : Fin 3) ↦ if (i : ℕ) = (j : ℕ) then 1 else 0)) := by
    rw [map_add, anchorGaugeBase_def, (factorEquiv 3 2 3).apply_symm_apply,
      (factorEquiv 3 2 3).apply_symm_apply]
    ext i j <;> simp
  rw [hf]
  dsimp only
  have hD : c • (1 : Matrix (Fin 2) (Fin 2) ℝ) - c • 1 = 0 := sub_self _
  rw [hD, norm_zero, zero_pow (by decide), mul_zero, zero_add]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_)
  split_ifs with hij
  · have hprod : ((Matrix.of fun (i : Fin 3) (j : Fin 2) ↦
        if (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0) *
      (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
      (Matrix.of fun (i : Fin 2) (j : Fin 3) ↦
        if (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0)) i j = 0 := by
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      rcases hij with hi2 | hj2
      · refine Finset.sum_eq_zero fun k _ ↦ mul_eq_zero_of_left
          (Finset.sum_eq_zero fun l _ ↦ mul_eq_zero_of_left ?_ _) _
        have hne : (i : ℕ) ≠ (l : ℕ) := by omega
        simp [hne]
      · refine Finset.sum_eq_zero fun k _ ↦ mul_eq_zero_of_right _ ?_
        have hne : (k : ℕ) ≠ (j : ℕ) := by omega
        simp [hne]
    rw [hprod, zero_pow (by decide)]
  · rfl

private lemma contDiff_witnessExtra (c : ℝ) : ContDiff ℝ 2 (witnessExtra c) := by
  obtain ⟨_, hD, _⟩ := contDiff_anchor_entry (anchorGaugeBase 3 2 3)
    (anchorGaugeSubmodule 3 2 3)
  have hfun : witnessExtra c = fun u : anchorGaugeSubmodule 3 2 3 ↦
      (1 / 2 : ℝ) * (∑ i : Fin 2, ∑ j : Fin 2,
        ((factorEquiv 3 2 3 (anchorGaugeBase 3 2 3 + (u : FactorSpace 3 2 3))).2.1 i j -
          (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j) ^ 2) +
      (1 / 2 : ℝ) * (∑ i : Fin 3, ∑ j : Fin 3,
        if (i : ℕ) = 2 ∨ (j : ℕ) = 2 then
          (((factorEquiv 3 2 3 (anchorGaugeBase 3 2 3 + (u : FactorSpace 3 2 3))).1 *
            (factorEquiv 3 2 3 (anchorGaugeBase 3 2 3 + (u : FactorSpace 3 2 3))).2.1 *
            (factorEquiv 3 2 3 (anchorGaugeBase 3 2 3 + (u : FactorSpace 3 2 3))).2.2) i j) ^ 2
        else 0) := by
    ext u
    dsimp only [witnessExtra]
    rw [frob_norm_sq_eq_sum_sq]
    simp only [Matrix.sub_apply]
  rw [hfun]
  refine (contDiff_const.mul (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    ((hD i j).sub contDiff_const).pow 2)).add
    (contDiff_const.mul (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_))
  by_cases hij : (i : ℕ) = 2 ∨ (j : ℕ) = 2
  · simp only [hij, ↓reduceIte]
    exact (contDiff_triProd_entry (anchorGaugeBase 3 2 3)
      (anchorGaugeSubmodule 3 2 3) i j).pow 2
  · simp only [hij, ↓reduceIte]
    exact contDiff_const

private lemma gaugeObjective_witnessDiagMatrix_eq (c : ℝ) (u : anchorGaugeSubmodule 3 2 3) :
    gaugeObjective (witnessDiagMatrix (2 * c)) (Matrix.of 1)
        (fun z ↦ quadraticReg 1 1 1 z.1 z.2.1 z.2.2)
        (anchorGaugeBase 3 2 3) (anchorGaugeSubmodule 3 2 3) u =
      2 + 2 * c ^ 2 + (1 / 2 : ℝ) * ‖u - witnessCenter c‖ ^ 2 + witnessExtra c u := by
  let zBase := anchorGaugeBase 3 2 3
  let f := factorEquiv 3 2 3 (zBase + (u : FactorSpace 3 2 3))
  let P := f.1
  let D := f.2.1
  let Q := f.2.2
  let du := factorEquiv 3 2 3 (u : FactorSpace 3 2 3)
  have huP := (mem_anchorGaugeSubmodule_iff.mp u.2).1
  have huQ := (mem_anchorGaugeSubmodule_iff.mp u.2).2
  have hduP : ∀ (i : Fin 3) (j : Fin 2), (i : ℕ) < 2 → du.1 i j = 0 := huP
  have hduQ : ∀ (i : Fin 2) (j : Fin 3), (j : ℕ) < 2 → du.2.2 i j = 0 := huQ
  have hP_e : ∀ i j, P i j = (if (i : ℕ) = (j : ℕ) then 1 else 0) + du.1 i j := fun i j ↦ by
    simp only [P, f, du, zBase, map_add, Prod.fst_add, Matrix.add_apply,
      factorEquiv_anchorGaugeBase_fst]
  have hD_eq : D = du.2.1 := by
    simp only [D, f, du, zBase, map_add, Prod.snd_add, Prod.fst_add,
      factorEquiv_anchorGaugeBase_snd_fst, zero_add]
  have hQ_e : ∀ i j, Q i j = (if (i : ℕ) = (j : ℕ) then 1 else 0) + du.2.2 i j := fun i j ↦ by
    simp only [Q, f, du, zBase, map_add, Prod.snd_add, Matrix.add_apply,
      factorEquiv_anchorGaugeBase_snd_snd]
  have hP_sq : ‖P‖ ^ 2 = 2 + ‖du.1‖ ^ 2 := by
    rw [frob_norm_sq_eq_sum_sq, frob_norm_sq_eq_sum_sq]
    simp only [Fin.sum_univ_three, Fin.sum_univ_two, Fin.isValue, hP_e,
      hduP 0 0 (by decide), hduP 0 1 (by decide), hduP 1 0 (by decide), hduP 1 1 (by decide)]
    norm_num
  have hQ_sq : ‖Q‖ ^ 2 = 2 + ‖du.2.2‖ ^ 2 := by
    rw [frob_norm_sq_eq_sum_sq, frob_norm_sq_eq_sum_sq]
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue, hQ_e,
      hduQ 0 0 (by decide), hduQ 0 1 (by decide), hduQ 1 0 (by decide), hduQ 1 1 (by decide)]
    norm_num
    ring
  have hPDQ_top : ∀ (i j : Fin 2),
      (P * D * Q) ⟨i.1, lt_trans i.isLt (by decide)⟩ ⟨j.1, lt_trans j.isLt (by decide)⟩ =
        D i j := by
    intro i j
    have hPi : ∀ l : Fin 2, P ⟨i.1, lt_trans i.isLt (by decide)⟩ l = if i = l then 1 else 0 :=
      fun l ↦ by
        rw [hP_e, huP ⟨i.1, lt_trans i.isLt (by decide)⟩ l i.isLt, add_zero]
        simp [Fin.ext_iff]
    have hQj : ∀ k : Fin 2, Q k ⟨j.1, lt_trans j.isLt (by decide)⟩ = if k = j then 1 else 0 :=
      fun k ↦ by
        rw [hQ_e, huQ k ⟨j.1, lt_trans j.isLt (by decide)⟩ j.isLt, add_zero]
        simp [Fin.ext_iff]
    simp only [Matrix.mul_apply, hQj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, hPi, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq]
  have hnorm_diff : ‖u - witnessCenter c‖ ^ 2 =
      ‖du.1‖ ^ 2 + ‖D - c • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ^ 2 + ‖du.2.2‖ ^ 2 := by
    change ‖(u : FactorSpace 3 2 3) - (witnessCenter c : FactorSpace 3 2 3)‖ ^ 2 = _
    rw [norm_sq_factorEquiv, map_sub]
    simp only [witnessCenter, (factorEquiv 3 2 3).apply_symm_apply]
    change ‖du.1 - 0‖ ^ 2 + ‖du.2.1 - c • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ^ 2 +
        ‖du.2.2 - 0‖ ^ 2 = _
    rw [sub_zero, sub_zero, hD_eq]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hres_eq :
      ‖witnessDiagMatrix (2 * c) - P * D * Q‖ ^ 2 =
        ‖(2 * c) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - D‖ ^ 2 +
        ∑ i : Fin 3, ∑ j : Fin 3,
          if (i : ℕ) = 2 ∨ (j : ℕ) = 2 then ((P * D * Q) i j) ^ 2 else 0 := by
    rw [frob_norm_sq_eq_sum_sq, frob_norm_sq_eq_sum_sq]
    have h00 : (P * D * Q) 0 0 = D 0 0 := hPDQ_top 0 0
    have h01' : (P * D * Q) 0 1 = D 0 1 := hPDQ_top 0 1
    have h10' : (P * D * Q) 1 0 = D 1 0 := hPDQ_top 1 0
    have h11 : (P * D * Q) 1 1 = D 1 1 := hPDQ_top 1 1
    simp only [Matrix.sub_apply, witnessDiagMatrix, Matrix.diagonal_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    simp only [Fin.sum_univ_three, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, h01, h10,
      Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceLT, mul_one, mul_zero, zero_sub,
      even_two, Even.neg_pow, or_true, or_false, Fin.reduceEq, Nat.reduceEqDiff,
      add_zero, zero_add]
    rw [h00, h01', h10', h11]
    ring
  have hD_comb :
      (1 / 2 : ℝ) * ‖(2 * c) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - D‖ ^ 2 + (1 / 2 : ℝ) * ‖D‖ ^ 2 =
        2 * c ^ 2 + ‖D - c • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ^ 2 := by
    rw [frob_norm_sq_eq_sum_sq, frob_norm_sq_eq_sum_sq, frob_norm_sq_eq_sum_sq]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Fin.sum_univ_two, Fin.isValue, ↓reduceIte, h01, h10, mul_one]
    ring
  simp only [gaugeObjective_apply, weightedObjective_of_ones, quadraticReg_def]
  dsimp only [witnessExtra]
  change (1 / 2 : ℝ) * ‖witnessDiagMatrix (2 * c) - P * D * Q‖ ^ 2 +
      ((1 / 2 : ℝ) * ‖P‖ ^ 2 + (1 / 2 : ℝ) * ‖D‖ ^ 2 + (1 / 2 : ℝ) * ‖Q‖ ^ 2) =
    2 + 2 * c ^ 2 + (1 / 2 : ℝ) * ‖u - witnessCenter c‖ ^ 2 +
      ((1 / 2 : ℝ) * ‖D - c • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ^ 2 +
        (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
          if (i : ℕ) = 2 ∨ (j : ℕ) = 2 then ((P * D * Q) i j) ^ 2 else 0)
  rw [hres_eq, hP_sq, hQ_sq, hnorm_diff]
  linarith [hD_comb]

/-- **Non-vacuity witness for Corollary 1**: with `m = 3`, `r = 2`, `n = 3`, rank-2 target `A₀`,
all-ones weight `W = Matrix.of 1`, quadratic regularizer `quadraticReg 1 1 1`, and anchor gauge
`anchorGaugeBase 3 2 3 + anchorGaugeSubmodule 3 2 3`, all hypotheses of
`local_factor_stability_under_gauge_fixing` are jointly inhabited by an explicit open convex ball
`U` around the local minimizer `u₀`, a perturbed rank-2 matrix `A ≠ A₀`, and a distinct local
minimizer `uA ∈ U` (`uA ≠ u₀`) with `μ > 0` and `L > 0`. -/
theorem exists_nontrivial_local_factor_stability_witness :
    ∃ (A A₀ W : Matrix (Fin 3) (Fin 3) ℝ)
      (R : Matrix (Fin 3) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ ×
        Matrix (Fin 2) (Fin 3) ℝ → ℝ)
      (U : Set (anchorGaugeSubmodule 3 2 3))
      (u₀ uA : anchorGaugeSubmodule 3 2 3) (μ L : ℝ),
      A₀.rank = 2 ∧ A ≠ A₀ ∧ W = Matrix.of 1 ∧
        R = (fun z ↦ quadraticReg 1 1 1 z.1 z.2.1 z.2.2) ∧
        IsOpen U ∧ Convex ℝ U ∧ u₀ ∈ U ∧ uA ∈ U ∧ uA ≠ u₀ ∧
        ContDiffOn ℝ 2 (gaugeObjective A₀ W R (anchorGaugeBase 3 2 3)
          (anchorGaugeSubmodule 3 2 3)) U ∧
        DifferentiableAt ℝ (gaugeObjective A W R (anchorGaugeBase 3 2 3)
          (anchorGaugeSubmodule 3 2 3)) uA ∧
        IsLocalMin (gaugeObjective A₀ W R (anchorGaugeBase 3 2 3)
          (anchorGaugeSubmodule 3 2 3)) u₀ ∧
        IsLocalMin (gaugeObjective A W R (anchorGaugeBase 3 2 3)
          (anchorGaugeSubmodule 3 2 3)) uA ∧
        0 < μ ∧ 0 < L ∧
        (∀ u ∈ U, ∀ v : anchorGaugeSubmodule 3 2 3,
          μ * ‖v‖ ^ 2 ≤
            ⟪fderiv ℝ (gradient (gaugeObjective A₀ W R (anchorGaugeBase 3 2 3)
              (anchorGaugeSubmodule 3 2 3))) u v, v⟫_ℝ) ∧
        (∀ u ∈ U,
          ‖gradient (gaugeObjective A W R (anchorGaugeBase 3 2 3)
              (anchorGaugeSubmodule 3 2 3)) u -
            gradient (gaugeObjective A₀ W R (anchorGaugeBase 3 2 3)
              (anchorGaugeSubmodule 3 2 3)) u‖ ≤ L * ‖W ⊙ (A - A₀)‖) ∧
        ‖(uA : FactorSpace 3 2 3) - (u₀ : FactorSpace 3 2 3)‖ ≤
          (L / μ) * ‖W ⊙ (A - A₀)‖ ∧
        ‖(factorEquiv 3 2 3 (anchorGaugeBase 3 2 3 + (uA : FactorSpace 3 2 3))).2.1 -
            (factorEquiv 3 2 3 (anchorGaugeBase 3 2 3 + (u₀ : FactorSpace 3 2 3))).2.1‖ ≤
          (L / μ) * ‖W ⊙ (A - A₀)‖ := by
  let V := anchorGaugeSubmodule 3 2 3
  let zBase := anchorGaugeBase 3 2 3
  let W : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of 1
  let R : Matrix (Fin 3) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ ×
      Matrix (Fin 2) (Fin 3) ℝ → ℝ :=
    fun z ↦ quadraticReg 1 1 1 z.1 z.2.1 z.2.2
  let A₀ := witnessDiagMatrix 4
  let u₀ := witnessCenter 2
  let g₀ := gaugeObjective A₀ W R zBase V
  have hg₀_eq : g₀ = fun u : V ↦ 10 + (1 / 2 : ℝ) * ‖u - u₀‖ ^ 2 + witnessExtra 2 u := by
    ext u
    simpa [g₀, A₀, u₀, W, R, zBase, V, show (2 : ℝ) * 2 = 4 by norm_num,
      show (2 : ℝ) + 2 * 2 ^ 2 = 10 by norm_num] using gaugeObjective_witnessDiagMatrix_eq 2 u
  have hg₀_c2 : ContDiff ℝ 2 g₀ := contDiff_gaugeObjective_quad A₀ W 1 1 1 zBase V
  have hmin₀ : IsLocalMin g₀ u₀ := Filter.Eventually.of_forall fun u ↦ by
    rw [hg₀_eq]; dsimp only
    rw [show 10 + (1 / 2 : ℝ) * ‖u₀ - u₀‖ ^ 2 + witnessExtra 2 u₀ = 10 by
      simp [u₀, witnessExtra_at_center 2]]
    linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) * ‖u - u₀‖ ^ 2 from by positivity,
      witnessExtra_nonneg 2 u]
  have hmin_ex : IsLocalMin (witnessExtra 2) u₀ := Filter.Eventually.of_forall fun u ↦ by
    rw [show witnessExtra 2 u₀ = 0 from witnessExtra_at_center 2]
    exact witnessExtra_nonneg 2 u
  have hhess₀ : ∀ v : V, ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient g₀) u₀ v, v⟫_ℝ := by
    intro v
    have hq_cd : ContDiff ℝ 2 (fun u : V ↦ 10 + (1 / 2 : ℝ) * ‖u - u₀‖ ^ 2) :=
      contDiff_const.add (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ))
    have hex_cd : ContDiff ℝ 2 (witnessExtra 2) := contDiff_witnessExtra 2
    have hgrad_eq : gradient g₀ = fun u : V ↦ (u - u₀) + gradient (witnessExtra 2) u := by
      ext u
      have hadd : g₀ = (fun w : V ↦ 10 + (1 / 2 : ℝ) * ‖w - u₀‖ ^ 2) + witnessExtra 2 := by
        ext w; exact congrFun hg₀_eq w
      rw [hadd, TauCeti.gradient_add (hq_cd.contDiffAt.differentiableAt (by norm_num))
        (hex_cd.contDiffAt.differentiableAt (by norm_num))]
      have hhas :
          HasGradientAt (fun w : V ↦ (1 / 2 : ℝ) * ‖w - u₀‖ ^ 2 + 10) (u - u₀) u := by
        rw [hasGradientAt_iff_hasFDerivAt]
        refine (((TauCeti.hasGradientAt_norm_sq_sub u₀ u).hasFDerivAt.const_mul
          (1 / 2 : ℝ)).add_const 10).congr_fderiv ?_
        rw [← (InnerProductSpace.toDual ℝ V).map_smul, smul_smul,
          show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
      have hfun : (fun w : V ↦ 10 + (1 / 2 : ℝ) * ‖w - u₀‖ ^ 2) =
          (fun w : V ↦ (1 / 2 : ℝ) * ‖w - u₀‖ ^ 2 + 10) := funext fun w ↦ by ring
      rw [hfun, hhas.gradient]
    have hfderiv_eq : fderiv ℝ (gradient g₀) u₀ =
        ContinuousLinearMap.id ℝ V + fderiv ℝ (gradient (witnessExtra 2)) u₀ := by
      rw [hgrad_eq]
      have hlin_diff : HasFDerivAt (fun u : V ↦ u - u₀) (ContinuousLinearMap.id ℝ V) u₀ := by
        have hd := (hasFDerivAt_id (𝕜 := ℝ) u₀).sub (hasFDerivAt_const u₀ u₀)
        rwa [sub_zero] at hd
      have hex_diff : DifferentiableAt ℝ (gradient (witnessExtra 2)) u₀ :=
        (hex_cd.contDiffAt.gradient_right (by norm_num) : ContDiffAt ℝ 1 _ u₀).differentiableAt
          one_ne_zero
      exact (hlin_diff.add hex_diff.hasFDerivAt).fderiv
    rw [hfderiv_eq]
    simp only [add_apply, ContinuousLinearMap.id_apply, inner_add_left,
      real_inner_self_eq_norm_sq]
    linarith [hessian_nonneg_of_isLocalMin hex_cd.contDiffAt hmin_ex v]
  have hcont_hess : ContinuousAt (fderiv ℝ (gradient g₀)) u₀ :=
    hg₀_c2.contDiffAt.continuousAt_fderiv_gradient le_rfl
  have hev_hess_ball : ∀ᶠ u in 𝓝 u₀,
      ‖fderiv ℝ (gradient g₀) u - fderiv ℝ (gradient g₀) u₀‖ < 1 / 2 := by
    simpa [dist_eq_norm] using Metric.tendsto_nhds.mp hcont_hess (1 / 2) (by norm_num)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp hev_hess_ball
  let Xij : Fin 3 → Fin 3 → V → ℝ := fun i j u ↦
    ((factorEquiv 3 2 3 (zBase + (u : FactorSpace 3 2 3))).1 *
      (factorEquiv 3 2 3 (zBase + (u : FactorSpace 3 2 3))).2.1 *
      (factorEquiv 3 2 3 (zBase + (u : FactorSpace 3 2 3))).2.2) i j
  have hXij_c2 : ∀ i j, ContDiff ℝ 2 (Xij i j) := fun i j ↦ contDiff_triProd_entry zBase V i j
  have hXij_grad_cont : ∀ i j, Continuous (fun u : V ↦ ‖fderiv ℝ (Xij i j) u‖) := fun i j ↦
    ((hXij_c2 i j).fderiv_right (m := 1) (by norm_num)).continuous.norm
  have hsum_cont : ContinuousAt
      (fun u : V ↦ ∑ i : Fin 3, ∑ j : Fin 3, ‖fderiv ℝ (Xij i j) u‖) u₀ :=
    (by fun_prop : Continuous _).continuousAt
  let L : ℝ := 1 + ∑ i : Fin 3, ∑ j : Fin 3, ‖fderiv ℝ (Xij i j) u₀‖
  have hL_pos : 0 < L := by
    have hnn : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖fderiv ℝ (Xij i j) u₀‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  have hev_grad_ball : ∀ᶠ u in 𝓝 u₀,
      ∑ i : Fin 3, ∑ j : Fin 3, ‖fderiv ℝ (Xij i j) u‖ < L :=
    hsum_cont.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp hev_grad_ball
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  let η : ℝ := δ / 2
  let A : Matrix (Fin 3) (Fin 3) ℝ := witnessDiagMatrix (4 + η)
  let uA : V := witnessCenter (2 + η / 2)
  let U : Set V := Metric.ball u₀ δ
  have huA_mem : uA ∈ U := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsq : ‖uA - u₀‖ ^ 2 = (η / 2) ^ 2 * 2 := by
      change ‖(uA : FactorSpace 3 2 3) - (u₀ : FactorSpace 3 2 3)‖ ^ 2 = _
      rw [norm_sq_factorEquiv, map_sub]
      simp only [uA, u₀, witnessCenter, (factorEquiv 3 2 3).apply_symm_apply]
      have hD : (2 + η / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
          (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
          (η / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        rw [← sub_smul]; congr 1; ring
      change ‖(0 : Matrix (Fin 3) (Fin 2) ℝ) - 0‖ ^ 2 +
          ‖(2 + η / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
            (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ^ 2 +
          ‖(0 : Matrix (Fin 2) (Fin 3) ℝ) - 0‖ ^ 2 = _
      simp only [sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_add, add_zero, hD, frob_norm_smul_one_sq]
      ring
    have hlt_sq : ‖uA - u₀‖ ^ 2 < δ ^ 2 := by
      rw [hsq, show η = δ / 2 from rfl]; nlinarith [sq_pos_of_pos hδ_pos]
    exact (sq_lt_sq₀ (norm_nonneg _) hδ_pos.le).mp hlt_sq
  have hA_ne : A ≠ A₀ := fun heq ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) heq
    simp [A, A₀, witnessDiagMatrix] at h00; dsimp only [η] at h00; linarith
  have huA_ne : uA ≠ u₀ := fun heq ↦ by
    have h00 := congrArg (fun u : V ↦
      (factorEquiv 3 2 3 (u : FactorSpace 3 2 3)).2.1 0 0) heq
    simp only [uA, u₀, witnessCenter, (factorEquiv 3 2 3).apply_symm_apply,
      Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one] at h00
    dsimp only [η] at h00; linarith
  have hgA_c2 : ContDiff ℝ 2 (gaugeObjective A W R zBase V) :=
    contDiff_gaugeObjective_quad A W 1 1 1 zBase V
  have hminA : IsLocalMin (gaugeObjective A W R zBase V) uA := by
    have hA_eq : A = witnessDiagMatrix (2 * (2 + η / 2)) := by simp only [A]; ring_nf
    have hgA_eq : gaugeObjective A W R zBase V =
        fun u : V ↦ 2 + 2 * (2 + η / 2) ^ 2 + (1 / 2 : ℝ) * ‖u - uA‖ ^ 2 +
          witnessExtra (2 + η / 2) u := by
      ext u; rw [hA_eq]; exact gaugeObjective_witnessDiagMatrix_eq (2 + η / 2) u
    refine Filter.Eventually.of_forall fun u ↦ ?_
    rw [hgA_eq]; dsimp only
    rw [show 2 + 2 * (2 + η / 2) ^ 2 + (1 / 2 : ℝ) * ‖uA - uA‖ ^ 2 +
        witnessExtra (2 + η / 2) uA = 2 + 2 * (2 + η / 2) ^ 2 by
      simp [uA, witnessExtra_at_center (2 + η / 2)]]
    linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) * ‖u - uA‖ ^ 2 from by positivity,
      witnessExtra_nonneg (2 + η / 2) u]
  have hHess : ∀ u ∈ U, ∀ v : V,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient g₀) u v, v⟫_ℝ := fun u hu v ↦ by
    have hdiff_op := hδ₁ (lt_of_lt_of_le (Metric.mem_ball.mp hu) (min_le_left _ _))
    have hcs : |⟪(fderiv ℝ (gradient g₀) u - fderiv ℝ (gradient g₀) u₀) v, v⟫_ℝ| ≤
        (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
      calc |⟪(fderiv ℝ (gradient g₀) u - fderiv ℝ (gradient g₀) u₀) v, v⟫_ℝ|
          ≤ ‖(fderiv ℝ (gradient g₀) u - fderiv ℝ (gradient g₀) u₀) v‖ * ‖v‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ (‖fderiv ℝ (gradient g₀) u - fderiv ℝ (gradient g₀) u₀‖ * ‖v‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ ((1 / 2 : ℝ) * ‖v‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hdiff_op.le (norm_nonneg _)) (norm_nonneg _)
        _ = (1 / 2 : ℝ) * ‖v‖ ^ 2 := by ring
    have hsplit : ⟪fderiv ℝ (gradient g₀) u v, v⟫_ℝ =
        ⟪fderiv ℝ (gradient g₀) u₀ v, v⟫_ℝ +
          ⟪(fderiv ℝ (gradient g₀) u - fderiv ℝ (gradient g₀) u₀) v, v⟫_ℝ := by
      simp only [sub_apply, inner_sub_left]; ring
    linarith [hhess₀ v, neg_le_of_abs_le hcs]
  have hL : ∀ u ∈ U,
      ‖gradient (gaugeObjective A W R zBase V) u - gradient g₀ u‖ ≤ L * ‖W ⊙ (A - A₀)‖ := by
    intro u hu
    have hsum_le : ∑ i : Fin 3, ∑ j : Fin 3, ‖fderiv ℝ (Xij i j) u‖ ≤ L :=
      (hδ₂ (lt_of_lt_of_le (Metric.mem_ball.mp hu) (min_le_right _ _))).le
    have hdiff_fn : gaugeObjective A W R zBase V - g₀ =
        fun w : V ↦ (1 / 2 : ℝ) * (‖A‖ ^ 2 - ‖A₀‖ ^ 2) -
          ∑ i : Fin 3, ∑ j : Fin 3, (A i j - A₀ i j) * Xij i j w := by
      ext w
      simp only [Pi.sub_apply, gaugeObjective_apply, g₀, W, weightedObjective_of_ones,
        frob_norm_sq_eq_sum_sq, Matrix.sub_apply]
      dsimp only [Xij]
      simp only [Finset.mul_sum, mul_sub]
      rw [show ∀ a b c : ℝ, a + c - (b + c) = a - b from fun _ _ _ ↦ by ring]
      simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hfderiv_diff : fderiv ℝ (gaugeObjective A W R zBase V - g₀) u =
        - ∑ i : Fin 3, ∑ j : Fin 3, (A i j - A₀ i j) • fderiv ℝ (Xij i j) u := by
      rw [hdiff_fn]
      have hterm : ∀ i j : Fin 3, HasFDerivAt (fun w : V ↦ (A i j - A₀ i j) * Xij i j w)
          ((A i j - A₀ i j) • fderiv ℝ (Xij i j) u) u := fun i j ↦
        (((hXij_c2 i j).contDiffAt.differentiableAt (by norm_num)).hasFDerivAt).const_mul _
      have hsum_d : HasFDerivAt
          (fun w : V ↦ ∑ i : Fin 3, ∑ j : Fin 3, (A i j - A₀ i j) * Xij i j w)
          (∑ i : Fin 3, ∑ j : Fin 3, (A i j - A₀ i j) • fderiv ℝ (Xij i j) u) u :=
        HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ hterm i j
      rw [show (fun w : V ↦ (1 / 2 : ℝ) * (‖A‖ ^ 2 - ‖A₀‖ ^ 2) -
          ∑ i : Fin 3, ∑ j : Fin 3, (A i j - A₀ i j) * Xij i j w) =
          (fun _ : V ↦ (1 / 2 : ℝ) * (‖A‖ ^ 2 - ‖A₀‖ ^ 2)) -
          (fun w : V ↦ ∑ i : Fin 3, ∑ j : Fin 3, (A i j - A₀ i j) * Xij i j w) from rfl]
      rw [((hasFDerivAt_const ((1 / 2 : ℝ) * (‖A‖ ^ 2 - ‖A₀‖ ^ 2)) u).sub hsum_d).fderiv,
        zero_sub]
    have hfderiv_eq : fderiv ℝ (gaugeObjective A W R zBase V) u - fderiv ℝ g₀ u =
        fderiv ℝ (gaugeObjective A W R zBase V - g₀) u :=
      (fderiv_sub (hgA_c2.contDiffAt.differentiableAt (by norm_num))
        (hg₀_c2.contDiffAt.differentiableAt (by norm_num))).symm
    rw [TauCeti.norm_gradient_sub_gradient_eq_norm_fderiv_sub,
      hfderiv_eq, hfderiv_diff, norm_neg]
    calc ‖∑ i : Fin 3, ∑ j : Fin 3, (A i j - A₀ i j) • fderiv ℝ (Xij i j) u‖
        ≤ ∑ i : Fin 3, ‖∑ j : Fin 3, (A i j - A₀ i j) • fderiv ℝ (Xij i j) u‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖(A i j - A₀ i j) • fderiv ℝ (Xij i j) u‖ :=
          Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _
      _ = ∑ i : Fin 3, ∑ j : Fin 3, ‖(A - A₀) i j‖ * ‖fderiv ℝ (Xij i j) u‖ :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [norm_smul, Matrix.sub_apply]
      _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖A - A₀‖ * ‖fderiv ℝ (Xij i j) u‖ :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (Matrix.norm_apply_le_frobenius_norm (A - A₀) i j)
              (norm_nonneg _)
      _ = (∑ i : Fin 3, ∑ j : Fin 3, ‖fderiv ℝ (Xij i j) u‖) * ‖A - A₀‖ := by
          simp_rw [← Finset.mul_sum]; rw [mul_comm]
      _ ≤ L * ‖A - A₀‖ := mul_le_mul_of_nonneg_right hsum_le (norm_nonneg _)
      _ = L * ‖W ⊙ (A - A₀)‖ := by simp [W]
  have hcor := local_factor_stability_under_gauge_fixing A A₀ W R zBase V
    Metric.isOpen_ball (convex_ball u₀ δ) (Metric.mem_ball_self hδ_pos) huA_mem
    hg₀_c2.contDiffOn (hgA_c2.contDiffAt.differentiableAt (by norm_num)) hmin₀ hminA
    (by norm_num : (0 : ℝ) < 1 / 2) hHess hL
  exact ⟨A, A₀, W, R, U, u₀, uA, 1 / 2, L,
    witnessDiagMatrix_rank_two (by norm_num), hA_ne, rfl, rfl,
    Metric.isOpen_ball, convex_ball u₀ δ, Metric.mem_ball_self hδ_pos, huA_mem, huA_ne,
    hg₀_c2.contDiffOn, hgA_c2.contDiffAt.differentiableAt (by norm_num), hmin₀, hminA,
    by norm_num, hL_pos, hHess, hL, hcor.1, hcor.2⟩

end GaugeFixingAndLocalStability

end Papers.arxiv_2409_06321
