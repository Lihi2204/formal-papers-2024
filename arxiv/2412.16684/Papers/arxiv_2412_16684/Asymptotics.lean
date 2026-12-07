module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zexi Cai, Wenbo Fei, Doudou Zhou, "MATES:
   Multi-view Aggregated Two-Sample Test", arXiv:2412.16684 (v1),
   https://arxiv.org/abs/2412.16684v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.TwoSampleTest.GraphPermutationCLT
public import Papers.arxiv_2412_16684.Counterexamples

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# MATES Section 4 & Section 5: Multi-View Permutation Asymptotics and Sparse Graph Conditions

Formalization of the asymptotic permutation distribution theory in Section 4, Section 5
(`arxiv.tex:950`), and Supplement
S.2.4–S.2.5 of *MATES: Multi-view Aggregated Two-Sample Test* by Zexi Cai, Wenbo Fei, and Doudou
Zhou (`arXiv:2412.16684v1`):
1. **Supplement S.2.4 Cramér–Wold reduction**: projection carriers `cramerWoldAlpha`,
   `cramerWoldGamma`, `cramerWoldWeightB0`, `cramerWoldLinearVec`, and `cramerWoldAggMatrix`,
   pointwise identification `inner_multiViewWhitenedVec_eq_hoeffding`, unit-scale variance
   `cramerWold_perm_variance_eq_norm_sq`, and correlation-eigenvalue bounds
   `cramerWoldWeightB0_sq_mul_doubleCentered_le` and `abs_cramerWoldLinearVec_le_hubFactor`.
2. **Theorem 4**: standard $2S$-variate Gaussian limit
   `theorem4_whitened_limit_normal` of `multiViewWhitenedVec` and $\chi^2_{2S}$ limit
   `theorem4_limit_distribution` of `matesTestStat` under `Equiv.Perm.uniformMeasure`.
3. **Section 5 single-view $\chi^2_2$ corollary**: `covToCorrMatrix_fin_one_eq_one` and
   `section5_singleViewTestStat_tendsto_chiSquared_two` for `singleViewTestStat`.
4. **Lemma 1 & $S = 2$ non-vacuity**: `lemma1_frobenius_ratio_tendsto_one`,
   `lemma1_sparse_graph_conditions`, `lemma1_sparse_graph_limit_distribution`,
   `lemma1_rankWeights_kNNG_frob_and_entry`, and `tendsto_matesTestStat_disjointMatchingViews`.

## Source correspondence

Corresponds to `arXiv:2412.16684v1`, Section 4,
Section 5 (`arxiv.tex:950`), and Supplement S.2.4–S.2.5; builds on
`ProbabilityTheory.zhu_chen_hoeffding_permutation_clt`, proved under standard Lean axioms
(Zhu and Chen 2024; Zhou and Chen 2023; Chen and Friedman 2017; de Jong 1987).

## Formalization Notes
See `README.md#formalization-notes` and `Papers/arxiv_2412_16684/Counterexamples.lean`
regarding uniform non-collinearity of view correlation matrices in Theorem 4.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability WithLp
open scoped BigOperators ENNReal Finset MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2412_16684

/-! ### 1. Supplement S.2.4: Multi-View Cramér–Wold Projection Identity and Variance Bounds -/
section CramerWoldReduction
variable {N S : ℕ}

/-- Whitened quadratic projection vector
$\boldsymbol{\alpha} = \boldsymbol{\Sigma}_w^{-1/2} \mathbf{t}_w \in \mathbb{R}^S$. -/
def cramerWoldAlpha (N m n : ℕ) (W : Fin S → Matrix (Fin N) (Fin N) ℝ)
    (t : EuclideanSpace ℝ (Fin S ⊕ Fin S)) : EuclideanSpace ℝ (Fin S) :=
  ((CFC.sqrt (multiViewCovW N m n W))⁻¹).toEuclideanLin (WithLp.toLp 2 fun s ↦ t (Sum.inl s))
/-- Definitional unfolding of `cramerWoldAlpha`. -/
theorem cramerWoldAlpha_def (N m n : ℕ) (W : Fin S → Matrix (Fin N) (Fin N) ℝ)
    (t : EuclideanSpace ℝ (Fin S ⊕ Fin S)) :
    cramerWoldAlpha N m n W t =
      ((CFC.sqrt (multiViewCovW N m n W))⁻¹).toEuclideanLin
        (WithLp.toLp 2 fun s ↦ t (Sum.inl s)) := by rfl

/-- Whitened linear projection vector
$\boldsymbol{\gamma} = \boldsymbol{\Sigma}_{\mathrm{diff}}^{-1/2} \mathbf{t}_{\mathrm{diff}} \in
\mathbb{R}^S$. -/
def cramerWoldGamma (N m n : ℕ) (W : Fin S → Matrix (Fin N) (Fin N) ℝ)
    (t : EuclideanSpace ℝ (Fin S ⊕ Fin S)) : EuclideanSpace ℝ (Fin S) :=
  ((CFC.sqrt (multiViewCovDiff N m n W))⁻¹).toEuclideanLin (WithLp.toLp 2 fun s ↦ t (Sum.inr s))
/-- Definitional unfolding of `cramerWoldGamma`. -/
theorem cramerWoldGamma_def (N m n : ℕ) (W : Fin S → Matrix (Fin N) (Fin N) ℝ)
    (t : EuclideanSpace ℝ (Fin S ⊕ Fin S)) :
    cramerWoldGamma N m n W t =
      ((CFC.sqrt (multiViewCovDiff N m n W))⁻¹).toEuclideanLin
        (WithLp.toLp 2 fun s ↦ t (Sum.inr s)) := by rfl

/-- Multi-view whitened quadratic aggregation coefficients
$b_0^{(s)} = \sqrt{\frac{2 m n (m - 1)(n - 1)}{N(N - 1)(N - 2)(N - 3)}} \, \alpha_s$. -/
def cramerWoldWeightB0 (N m n : ℕ) (W : Fin S → Matrix (Fin N) (Fin N) ℝ)
    (t : EuclideanSpace ℝ (Fin S ⊕ Fin S)) (s : Fin S) : ℝ :=
  √(2 * (m : ℝ) * (n : ℝ) * ((m : ℝ) - 1) * ((n : ℝ) - 1) /
      ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3))) *
    cramerWoldAlpha N m n W t s
/-- Definitional unfolding of `cramerWoldWeightB0`. -/
theorem cramerWoldWeightB0_def (N m n : ℕ) (W : Fin S → Matrix (Fin N) (Fin N) ℝ)
    (t : EuclideanSpace ℝ (Fin S ⊕ Fin S)) (s : Fin S) :
    cramerWoldWeightB0 N m n W t s =
      √(2 * (m : ℝ) * (n : ℝ) * ((m : ℝ) - 1) * ((n : ℝ) - 1) /
          ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3))) *
        cramerWoldAlpha N m n W t s := by rfl

/-- Multi-view whitened vertex linear weights
$g_i = 2 \sqrt{\frac{m n}{N(N - 1)}} \sum_{s=1}^S \gamma_s \widetilde{W}_{i\cdot}^{(s)}$. -/
def cramerWoldLinearVec (N m n : ℕ) (W : Fin S → Matrix (Fin N) (Fin N) ℝ)
    (t : EuclideanSpace ℝ (Fin S ⊕ Fin S)) (i : Fin N) : ℝ :=
  2 * √((m : ℝ) * (n : ℝ) / ((N : ℝ) * ((N : ℝ) - 1))) *
    ∑ s : Fin S, cramerWoldGamma N m n W t s * graphCenteredRowVec (W s) i
/-- Definitional unfolding of `cramerWoldLinearVec`. -/
theorem cramerWoldLinearVec_def (N m n : ℕ) (W : Fin S → Matrix (Fin N) (Fin N) ℝ)
    (t : EuclideanSpace ℝ (Fin S ⊕ Fin S)) (i : Fin N) :
    cramerWoldLinearVec N m n W t i =
      2 * √((m : ℝ) * (n : ℝ) / ((N : ℝ) * ((N : ℝ) - 1))) *
        ∑ s : Fin S, cramerWoldGamma N m n W t s * graphCenteredRowVec (W s) i := by rfl

/-- Multi-view Cramér–Wold aggregated weight matrix
$\mathbf{W} = \sum_{s=1}^S b_0^{(s)} \mathbf{W}^{(s)}$. -/
def cramerWoldAggMatrix (N m n : ℕ) (W : Fin S → Matrix (Fin N) (Fin N) ℝ)
    (t : EuclideanSpace ℝ (Fin S ⊕ Fin S)) : Matrix (Fin N) (Fin N) ℝ :=
  graphAggregatedMatrix (cramerWoldWeightB0 N m n W t) W
/-- Definitional unfolding of `cramerWoldAggMatrix`. -/
theorem cramerWoldAggMatrix_def (N m n : ℕ) (W : Fin S → Matrix (Fin N) (Fin N) ℝ)
    (t : EuclideanSpace ℝ (Fin S ⊕ Fin S)) :
    cramerWoldAggMatrix N m n W t =
      graphAggregatedMatrix (cramerWoldWeightB0 N m n W t) W := by rfl

private lemma scale_c1_pos {m n : ℕ} (hmn : m + n = N) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    0 < (m : ℝ) * (n : ℝ) / ((N : ℝ) * ((N : ℝ) - 1)) := by
  have hm_c : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hn_c : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hN_c : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
  exact div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))

private lemma scale_c2_pos {m n : ℕ} (hmn : m + n = N) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    0 < 2 * (m : ℝ) * (n : ℝ) * ((m : ℝ) - 1) * ((n : ℝ) - 1) /
      ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3)) := by
  have hm_c : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hn_c : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hN_c : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 4 ≤ N)
  exact div_pos
    (mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith))
    (mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith))

private lemma norm_sq_split_sum (t : EuclideanSpace ℝ (Fin S ⊕ Fin S)) :
    ‖(WithLp.toLp 2 fun s : Fin S ↦ t (Sum.inr s) : EuclideanSpace ℝ (Fin S))‖ ^ 2 +
      ‖(WithLp.toLp 2 fun s : Fin S ↦ t (Sum.inl s) : EuclideanSpace ℝ (Fin S))‖ ^ 2 =
      ‖t‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Fintype.sum_sum_type]; ring

private lemma inner_symm_toEuclideanLin {A : Matrix (Fin S) (Fin S) ℝ} (hA : A.IsSymm)
    (x y : EuclideanSpace ℝ (Fin S)) :
    ⟪A.toEuclideanLin x, y⟫ = ⟪x, A.toEuclideanLin y⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [show A s u = A u s from hA.apply u s]; ring

private lemma inner_inv_cfcSqrt_quad_eq_norm_sq {M : Matrix (Fin S) (Fin S) ℝ} (hM : M.PosDef)
    (y : EuclideanSpace ℝ (Fin S)) :
    ⟪((CFC.sqrt M)⁻¹).toEuclideanLin y,
      M.toEuclideanLin (((CFC.sqrt M)⁻¹).toEuclideanLin y)⟫ = ‖y‖ ^ 2 := by
  set B : Matrix (Fin S) (Fin S) ℝ := (CFC.sqrt M)⁻¹
  have hsq : CFC.sqrt M * CFC.sqrt M = M := CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
  have hu : IsUnit (CFC.sqrt M).det := isUnit_iff_ne_zero.mpr fun h ↦ by
    have hp := hM.det_pos; rw [← hsq, Matrix.det_mul, h, mul_zero] at hp; exact lt_irrefl 0 hp
  have hBM : B * CFC.sqrt M = 1 := Matrix.nonsing_inv_mul _ hu
  have hMB : CFC.sqrt M * B = 1 := Matrix.mul_nonsing_inv _ hu
  have hBMB : B * M * B = 1 := by
    calc
      B * M * B = B * (CFC.sqrt M * CFC.sqrt M) * B := congrArg (fun X ↦ B * X * B) hsq.symm
      _ = (B * CFC.sqrt M) * (CFC.sqrt M * B) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hBM, hMB, Matrix.mul_one]
  have hMBz : M.toEuclideanLin (B.toEuclideanLin y) = (M * B).toEuclideanLin y := by
    ext s; simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]
  rw [hMBz, inner_symm_toEuclideanLin (isSymm_inv_cfcSqrt hM)]
  have h1 : B.toEuclideanLin ((M * B).toEuclideanLin y) = y := by
    ext s
    have hmul : (B * (M * B)).mulVec y.ofLp = y.ofLp := by
      rw [← Matrix.mul_assoc, hBMB, Matrix.one_mulVec]
    simpa [Matrix.toEuclideanLin, Matrix.mulVec_mulVec] using congrFun hmul s
  rw [h1, real_inner_self_eq_norm_sq]

private lemma graphRowSum_graphAggregatedMatrix (b : Fin S → ℝ)
    (W : Fin S → Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    graphRowSum (graphAggregatedMatrix b W) i = ∑ s : Fin S, b s * graphRowSum (W s) i := by
  simp only [graphRowSum_apply, graphAggregatedMatrix_apply, Finset.mul_sum]
  exact Finset.sum_comm

private lemma graphWeightSum1_graphAggregatedMatrix (b : Fin S → ℝ)
    (W : Fin S → Matrix (Fin N) (Fin N) ℝ) :
    graphWeightSum1 (graphAggregatedMatrix b W) = ∑ s : Fin S, b s * graphWeightSum1 (W s) := by
  simp only [graphWeightSum1_eq_sum_graphRowSum, graphRowSum_graphAggregatedMatrix,
    Finset.mul_sum]
  exact Finset.sum_comm

private lemma graphCenteredRowVec_graphAggregatedMatrix (b : Fin S → ℝ)
    (W : Fin S → Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    graphCenteredRowVec (graphAggregatedMatrix b W) i =
      ∑ s : Fin S, b s * graphCenteredRowVec (W s) i := by
  simp only [graphCenteredRowVec_apply, graphRowSum_graphAggregatedMatrix,
    graphWeightSum1_graphAggregatedMatrix, mul_sub, ← mul_div_assoc, Finset.sum_sub_distrib,
    Finset.sum_div]

private lemma graphDoubleCenteredMatrix_graphAggregatedMatrix (b : Fin S → ℝ)
    (W : Fin S → Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    graphDoubleCenteredMatrix (graphAggregatedMatrix b W) i j =
      ∑ s : Fin S, b s * graphDoubleCenteredMatrix (W s) i j := by
  by_cases hij : i = j
  · subst hij; simp
  · rw [graphDoubleCenteredMatrix_apply_of_ne _ hij, graphAggregatedMatrix_apply,
      graphWeightSum1_graphAggregatedMatrix, graphCenteredRowVec_graphAggregatedMatrix,
      graphCenteredRowVec_graphAggregatedMatrix, ← Finset.sum_add_distrib, Finset.sum_div,
      Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [graphDoubleCenteredMatrix_apply_of_ne _ hij]; ring

private lemma graphWeightSum2_sum_linear (b : Fin S → ℝ)
    (M : Fin S → Matrix (Fin N) (Fin N) ℝ) (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : ∀ i j : Fin N, A i j = ∑ s : Fin S, b s * M s i j) :
    graphWeightSum2 A A = ∑ s : Fin S, ∑ u : Fin S, b s * b u * graphWeightSum2 (M s) (M u) := by
  have h1 (i : Fin N) : (∑ j : Fin N, A i j * A i j) =
      ∑ s : Fin S, ∑ u : Fin S, b s * b u * ∑ j : Fin N, M s i j * M u i j := by
    have hj (j : Fin N) : A i j * A i j =
        ∑ s : Fin S, ∑ u : Fin S, b s * b u * (M s i j * M u i j) := by
      rw [hA i j, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by ring
    simp_rw [hj]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum _ _ _).symm
  rw [graphWeightSum2_def]; simp_rw [h1]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [← Finset.mul_sum, ← graphWeightSum2_def]

private lemma isSymm_graphAggregatedMatrix (b : Fin S → ℝ)
    {W : Fin S → Matrix (Fin N) (Fin N) ℝ} (hW : ∀ s, (W s).IsSymm) :
    (graphAggregatedMatrix b W).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, graphAggregatedMatrix_apply]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [(hW s).apply i j]

private lemma isHollowMatrix_graphAggregatedMatrix (b : Fin S → ℝ)
    {W : Fin S → Matrix (Fin N) (Fin N) ℝ} (hW : ∀ s, IsHollowMatrix (W s)) :
    IsHollowMatrix (graphAggregatedMatrix b W) := fun i ↦ by
  simp [graphAggregatedMatrix_apply, (hW _).apply_self i]

/-- For $m + n = N$ with $m, n \ge 2$, symmetric hollow views, and positive definite
$\boldsymbol{\Sigma}_w$ and $\boldsymbol{\Sigma}_{\mathrm{diff}}$, the inner product
$\langle \mathbf{Z}_S(\sigma), \mathbf{t} \rangle$ equals `hoeffdingLinearQuadraticPermStat` with
`cramerWoldLinearVec` and `cramerWoldAggMatrix`. -/
theorem inner_multiViewWhitenedVec_eq_hoeffding {m n : ℕ} (hmn : m + n = N)
    (hm : 2 ≤ m) (hn : 2 ≤ n) {W : Fin S → Matrix (Fin N) (Fin N) ℝ}
    (hW_symm : ∀ s : Fin S, (W s).IsSymm) (hW_hollow : ∀ s : Fin S, IsHollowMatrix (W s))
    (hPosW : (multiViewCovW N m n W).PosDef) (hPosDiff : (multiViewCovDiff N m n W).PosDef)
    (t : EuclideanSpace ℝ (Fin S ⊕ Fin S)) (σ : Equiv.Perm (Fin N)) :
    ⟪multiViewWhitenedVec N m n W σ, t⟫ =
      hoeffdingLinearQuadraticPermStat N m n
        (cramerWoldLinearVec N m n W t) (cramerWoldAggMatrix N m n W t) σ := by
  have hc₁ : 0 < √((m : ℝ) * (n : ℝ) / ((N : ℝ) * ((N : ℝ) - 1))) :=
    Real.sqrt_pos.mpr (scale_c1_pos hmn (by omega) (by omega))
  have hc₂ : 0 < √(2 * (m : ℝ) * (n : ℝ) * ((m : ℝ) - 1) * ((n : ℝ) - 1) /
      ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3))) :=
    Real.sqrt_pos.mpr (scale_c2_pos hmn hm hn)
  let tW : EuclideanSpace ℝ (Fin S) := WithLp.toLp 2 fun s ↦ t (Sum.inl s)
  let tDiff : EuclideanSpace ℝ (Fin S) := WithLp.toLp 2 fun s ↦ t (Sum.inr s)
  have hsplit : ⟪multiViewWhitenedVec N m n W σ, t⟫ =
      ⟪multiViewWhitenedDiff N m n W σ, tDiff⟫ + ⟪multiViewWhitenedW N m n W σ, tW⟫ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type,
      multiViewWhitenedVec_def, Sum.elim_inl, Sum.elim_inr, tW, tDiff]; ring
  have hquad_agg (b : Fin S → ℝ) :
      graphStatX m (graphDoubleCenteredMatrix (graphAggregatedMatrix b W)) σ =
        ∑ s : Fin S, b s * graphStatX m (graphDoubleCenteredMatrix (W s)) σ := by
    have hrow (i : Fin N) :
        (∑ j ∈ graphSampleX N m,
            graphDoubleCenteredMatrix (graphAggregatedMatrix b W) (σ i) (σ j)) =
          ∑ s : Fin S, b s *
            ∑ j ∈ graphSampleX N m, graphDoubleCenteredMatrix (W s) (σ i) (σ j) := by
      simp_rw [graphDoubleCenteredMatrix_graphAggregatedMatrix, Finset.mul_sum]
      exact Finset.sum_comm
    rw [graphStatX_def]; simp_rw [hrow]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [← Finset.mul_sum, ← graphStatX_def]
  have hw : ⟪multiViewWhitenedW N m n W σ, tW⟫ =
      (√(2 * (m : ℝ) * (n : ℝ) * ((m : ℝ) - 1) * ((n : ℝ) - 1) /
        ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3))))⁻¹ *
        graphStatX m (graphDoubleCenteredMatrix (cramerWoldAggMatrix N m n W t)) σ := by
    rw [multiViewWhitenedW_def, inner_symm_toEuclideanLin (isSymm_inv_cfcSqrt hPosW),
      show ((CFC.sqrt (multiViewCovW N m n W))⁻¹).toEuclideanLin tW =
        cramerWoldAlpha N m n W t from (cramerWoldAlpha_def N m n W t).symm,
      cramerWoldAggMatrix_def, hquad_agg, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, multiViewCenteredW_apply,
      graphStatW_sub_graphMeanW_eq hmn (by omega) (hW_symm _) (hW_hollow _) σ,
      cramerWoldWeightB0_def]
    have hsum_w :
        (∑ s : Fin S, (√(2 * (m : ℝ) * (n : ℝ) * ((m : ℝ) - 1) * ((n : ℝ) - 1) /
            ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3))) *
            cramerWoldAlpha N m n W t s) *
          graphStatX m (graphDoubleCenteredMatrix (W s)) σ) =
        √(2 * (m : ℝ) * (n : ℝ) * ((m : ℝ) - 1) * ((n : ℝ) - 1) /
            ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3))) *
          ∑ s : Fin S, cramerWoldAlpha N m n W t s *
            graphStatX m (graphDoubleCenteredMatrix (W s)) σ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ mul_assoc _ _ _
    rw [hsum_w, inv_mul_cancel_left₀ hc₂.ne']
  have hd : ⟪multiViewWhitenedDiff N m n W σ, tDiff⟫ =
      (√((m : ℝ) * (n : ℝ) / ((N : ℝ) * ((N : ℝ) - 1))))⁻¹ *
        ∑ i ∈ graphSampleX N m, cramerWoldLinearVec N m n W t (σ i) := by
    rw [multiViewWhitenedDiff_def, inner_symm_toEuclideanLin (isSymm_inv_cfcSqrt hPosDiff),
      show ((CFC.sqrt (multiViewCovDiff N m n W))⁻¹).toEuclideanLin tDiff =
        cramerWoldGamma N m n W t from (cramerWoldGamma_def N m n W t).symm,
      PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, multiViewCenteredDiff_apply,
      graphStatDiff_sub_graphMeanDiff_eq hmn (by omega) (hW_symm _) (hW_hollow _) σ]
    have hsum_d :
        (∑ i ∈ graphSampleX N m, cramerWoldLinearVec N m n W t (σ i)) =
          √((m : ℝ) * (n : ℝ) / ((N : ℝ) * ((N : ℝ) - 1))) *
            ∑ s : Fin S, cramerWoldGamma N m n W t s *
              (2 * ∑ i ∈ graphSampleX N m, graphCenteredRowVec (W s) (σ i)) := by
      simp only [cramerWoldLinearVec_def, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum_d, inv_mul_cancel_left₀ hc₁.ne']
  rw [hsplit, hd, hw, hoeffdingLinearQuadraticPermStat_def]

/-- Exact vertex centering $\sum_{i=1}^N g_i = 0$ of `cramerWoldLinearVec`. -/
theorem sum_cramerWoldLinearVec_eq_zero (N m n : ℕ) (W : Fin S → Matrix (Fin N) (Fin N) ℝ)
    (t : EuclideanSpace ℝ (Fin S ⊕ Fin S)) :
    (∑ i : Fin N, cramerWoldLinearVec N m n W t i) = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · simp only [cramerWoldLinearVec_def, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_graphCenteredRowVec_eq_zero hN, mul_zero,
      Finset.sum_const_zero, mul_zero]

/-- For $m + n = N$ with $m, n \ge 2$, symmetric hollow views, and positive definite
$\boldsymbol{\Sigma}_w$ and $\boldsymbol{\Sigma}_{\mathrm{diff}}$, the standardized permutation
variance of `(cramerWoldLinearVec, cramerWoldAggMatrix)` equals $\|\mathbf{t}\|_2^2$. -/
theorem cramerWold_perm_variance_eq_norm_sq {m n : ℕ} (hmn : m + n = N)
    (hm : 2 ≤ m) (hn : 2 ≤ n) {W : Fin S → Matrix (Fin N) (Fin N) ℝ}
    (hW_symm : ∀ s : Fin S, (W s).IsSymm) (hW_hollow : ∀ s : Fin S, IsHollowMatrix (W s))
    (hPosW : (multiViewCovW N m n W).PosDef) (hPosDiff : (multiViewCovDiff N m n W).PosDef)
    (t : EuclideanSpace ℝ (Fin S ⊕ Fin S)) :
    (∑ i : Fin N, (cramerWoldLinearVec N m n W t i) ^ 2) +
      graphWeightSum2 (graphDoubleCenteredMatrix (cramerWoldAggMatrix N m n W t))
        (graphDoubleCenteredMatrix (cramerWoldAggMatrix N m n W t)) = ‖t‖ ^ 2 := by
  have hc₁_nn := (scale_c1_pos hmn (by omega) (by omega)).le
  have hc₂_nn := (scale_c2_pos hmn hm hn).le
  let tW : EuclideanSpace ℝ (Fin S) := WithLp.toLp 2 fun s ↦ t (Sum.inl s)
  let tDiff : EuclideanSpace ℝ (Fin S) := WithLp.toLp 2 fun s ↦ t (Sum.inr s)
  let γ := cramerWoldGamma N m n W t
  let α := cramerWoldAlpha N m n W t
  have hlin_var : (∑ i : Fin N, (cramerWoldLinearVec N m n W t i) ^ 2) = ‖tDiff‖ ^ 2 := by
    rw [← inner_inv_cfcSqrt_quad_eq_norm_sq hPosDiff tDiff]
    change (∑ i : Fin N, (cramerWoldLinearVec N m n W t i) ^ 2) =
      ⟪γ, (multiViewCovDiff N m n W).toEuclideanLin γ⟫
    have hterm (i : Fin N) : (cramerWoldLinearVec N m n W t i) ^ 2 =
        ∑ s : Fin S, ∑ u : Fin S, γ s * γ u *
          ((4 * (m : ℝ) * (n : ℝ)) / ((N : ℝ) * ((N : ℝ) - 1)) *
            (graphCenteredRowVec (W s) i * graphCenteredRowVec (W u) i)) := by
      rw [cramerWoldLinearVec_def]
      change (2 * √((m : ℝ) * (n : ℝ) / ((N : ℝ) * ((N : ℝ) - 1))) *
        ∑ s : Fin S, γ s * graphCenteredRowVec (W s) i) ^ 2 = _
      rw [mul_pow, mul_pow, Real.sq_sqrt hc₁_nn, pow_two (∑ s : Fin S, _)]
      simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun u _ ↦ by ring
    simp_rw [hterm]; rw [Finset.sum_comm]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum,
      sum_mul_graphCenteredRowVec_eq_graphCenteredWeight3 (by omega) (W s) (W u),
      multiViewCovDiff_apply, graphCovDiff_def]; ring
  have hquad_var :
      graphWeightSum2 (graphDoubleCenteredMatrix (cramerWoldAggMatrix N m n W t))
        (graphDoubleCenteredMatrix (cramerWoldAggMatrix N m n W t)) = ‖tW‖ ^ 2 := by
    rw [← inner_inv_cfcSqrt_quad_eq_norm_sq hPosW tW]
    change _ = ⟪α, (multiViewCovW N m n W).toEuclideanLin α⟫
    rw [cramerWoldAggMatrix_def,
      graphWeightSum2_sum_linear (cramerWoldWeightB0 N m n W t)
        (fun s ↦ graphDoubleCenteredMatrix (W s)) _
        (graphDoubleCenteredMatrix_graphAggregatedMatrix _ _)]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [cramerWoldWeightB0_def, cramerWoldWeightB0_def,
      graphWeightSum2_graphDoubleCenteredMatrix_eq (by omega) (hW_symm s) (hW_symm u)
        (hW_hollow s) (hW_hollow u), multiViewCovW_apply, graphCovWW_def]
    have hmul_sqrt : (√(2 * (m : ℝ) * (n : ℝ) * ((m : ℝ) - 1) * ((n : ℝ) - 1) /
          ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3))) *
          cramerWoldAlpha N m n W t s) *
        (√(2 * (m : ℝ) * (n : ℝ) * ((m : ℝ) - 1) * ((n : ℝ) - 1) /
          ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3))) *
          cramerWoldAlpha N m n W t u) =
        (2 * (m : ℝ) * (n : ℝ) * ((m : ℝ) - 1) * ((n : ℝ) - 1) /
          ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3))) *
          (cramerWoldAlpha N m n W t s * cramerWoldAlpha N m n W t u) := by
      rw [mul_mul_mul_comm, Real.mul_self_sqrt hc₂_nn]
    rw [hmul_sqrt]; dsimp only [α]; ring
  rw [hlin_var, hquad_var]; exact norm_sq_split_sum t

private lemma diag_mul_inv_cfcSqrt_sq_le_of_corr {M : Matrix (Fin S) (Fin S) ℝ}
    (hM : M.PosDef) {c_corr : ℝ} (hc : 0 < c_corr)
    (hCorr : ∀ x : Fin S → ℝ, c_corr * (x ⬝ᵥ x) ≤ x ⬝ᵥ (covToCorrMatrix M).mulVec x)
    (y : EuclideanSpace ℝ (Fin S)) (s : Fin S) :
    M s s * (((CFC.sqrt M)⁻¹).toEuclideanLin y s) ^ 2 ≤ ‖y‖ ^ 2 / c_corr := by
  have hcorr_quad (z : EuclideanSpace ℝ (Fin S)) :
      (fun r ↦ √(M r r) * z r) ⬝ᵥ (covToCorrMatrix M).mulVec (fun r ↦ √(M r r) * z r) =
        ⟪z, M.toEuclideanLin z⟫ := by
    simp only [dotProduct, Matrix.mulVec, covToCorrMatrix_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have ha : √(M a a) ≠ 0 := (Real.sqrt_pos.mpr hM.diag_pos).ne'
    have hb : √(M b b) ≠ 0 := (Real.sqrt_pos.mpr hM.diag_pos).ne'
    field_simp [ha, hb]
  set z : EuclideanSpace ℝ (Fin S) := ((CFC.sqrt M)⁻¹).toEuclideanLin y
  let u : Fin S → ℝ := fun r ↦ √(M r r) * z r
  have hquad : u ⬝ᵥ (covToCorrMatrix M).mulVec u = ‖y‖ ^ 2 :=
    (hcorr_quad z).trans (inner_inv_cfcSqrt_quad_eq_norm_sq hM y)
  have hus : (u s) ^ 2 ≤ u ⬝ᵥ u := by
    rw [show u ⬝ᵥ u = ∑ r : Fin S, (u r) ^ 2 from Finset.sum_congr rfl fun r _ ↦ (sq (u r)).symm]
    exact Finset.single_le_sum (fun r _ ↦ sq_nonneg (u r)) (Finset.mem_univ s)
  have hle : c_corr * (u s) ^ 2 ≤ ‖y‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left hus hc.le).trans ((hCorr u).trans (le_of_eq hquad))
  have hus_eq : (u s) ^ 2 = M s s * (z s) ^ 2 := by
    dsimp only [u]; rw [mul_pow, Real.sq_sqrt hM.diag_pos.le]
  rwa [hus_eq, mul_comm c_corr, ← le_div_iff₀ hc] at hle

/-- Under positive definiteness of $\boldsymbol{\Sigma}_w$ and correlation lower bound
$c_{\mathrm{corr}} > 0$, $(b_0^{(s)})^2 \|\widehat{\mathbf{W}}^{(s)}\|_{\mathrm{F}}^2 \le
\|\mathbf{t}\|_2^2 / c_{\mathrm{corr}}$. -/
theorem cramerWoldWeightB0_sq_mul_doubleCentered_le {m n : ℕ} (hmn : m + n = N)
    (hm : 2 ≤ m) (hn : 2 ≤ n) {W : Fin S → Matrix (Fin N) (Fin N) ℝ}
    (hW_symm : ∀ s : Fin S, (W s).IsSymm) (hW_hollow : ∀ s : Fin S, IsHollowMatrix (W s))
    (hPosW : (multiViewCovW N m n W).PosDef) {c_corr : ℝ} (hc_corr : 0 < c_corr)
    (hCorrW : ∀ x : Fin S → ℝ,
      c_corr * (x ⬝ᵥ x) ≤ x ⬝ᵥ (covToCorrMatrix (multiViewCovW N m n W)).mulVec x)
    (t : EuclideanSpace ℝ (Fin S ⊕ Fin S)) (s : Fin S) :
    (cramerWoldWeightB0 N m n W t s) ^ 2 *
      graphWeightSum2 (graphDoubleCenteredMatrix (W s)) (graphDoubleCenteredMatrix (W s)) ≤
      ‖t‖ ^ 2 / c_corr := by
  let tW : EuclideanSpace ℝ (Fin S) := WithLp.toLp 2 fun r ↦ t (Sum.inl r)
  have hdiag := diag_mul_inv_cfcSqrt_sq_le_of_corr hPosW hc_corr hCorrW tW s
  have hproj_le : ‖tW‖ ^ 2 ≤ ‖t‖ ^ 2 := by
    linarith [norm_sq_split_sum t,
      sq_nonneg ‖(WithLp.toLp 2 fun r : Fin S ↦ t (Sum.inr r) : EuclideanSpace ℝ (Fin S))‖]
  have hlhs : (multiViewCovW N m n W) s s * (((CFC.sqrt (multiViewCovW N m n W))⁻¹).toEuclideanLin
      tW s) ^ 2 = (cramerWoldWeightB0 N m n W t s) ^ 2 *
        graphWeightSum2 (graphDoubleCenteredMatrix (W s)) (graphDoubleCenteredMatrix (W s)) := by
    rw [show ((CFC.sqrt (multiViewCovW N m n W))⁻¹).toEuclideanLin tW =
      cramerWoldAlpha N m n W t from (cramerWoldAlpha_def N m n W t).symm,
      multiViewCovW_apply, graphCovWW_self_eq_mul_sum_sq (by omega) m n (hW_symm s) (hW_hollow s),
      cramerWoldWeightB0_def, mul_pow, Real.sq_sqrt (scale_c2_pos hmn hm hn).le,
      graphWeightSum2_def]
    simp only [sq]; ring
  rw [← hlhs]
  exact hdiag.trans (div_le_div_of_nonneg_right hproj_le hc_corr.le)

/-- Under positive definiteness of $\boldsymbol{\Sigma}_{\mathrm{diff}}$ and correlation lower
bound $c_{\mathrm{corr}} > 0$, $|g_i| \le (\|\mathbf{t}\|_2 / \sqrt{c_{\mathrm{corr}}}) \cdot
\mathrm{graphVertexHubFactor}(W, i)$. -/
theorem abs_cramerWoldLinearVec_le_hubFactor {m n : ℕ} (hmn : m + n = N)
    (hm : 1 ≤ m) (hn : 1 ≤ n) {W : Fin S → Matrix (Fin N) (Fin N) ℝ}
    (hPosDiff : (multiViewCovDiff N m n W).PosDef) {c_corr : ℝ} (hc_corr : 0 < c_corr)
    (hCorrDiff : ∀ x : Fin S → ℝ,
      c_corr * (x ⬝ᵥ x) ≤ x ⬝ᵥ (covToCorrMatrix (multiViewCovDiff N m n W)).mulVec x)
    (t : EuclideanSpace ℝ (Fin S ⊕ Fin S)) (i : Fin N) :
    |cramerWoldLinearVec N m n W t i| ≤ (‖t‖ / √c_corr) * graphVertexHubFactor W i := by
  have hc₁ := scale_c1_pos hmn hm hn
  let c₁ : ℝ := (m : ℝ) * (n : ℝ) / ((N : ℝ) * ((N : ℝ) - 1))
  have hcoeff_nn : 0 ≤ 2 * √c₁ := by positivity
  rw [cramerWoldLinearVec_def, abs_mul, abs_of_nonneg hcoeff_nn]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hcoeff_nn).trans ?_
  rw [Finset.mul_sum, graphVertexHubFactor_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  rw [abs_mul, ← mul_assoc]
  have hW3_pos : 0 < graphCenteredWeight3 (W s) (W s) := by
    have hd : 0 < multiViewCovDiff N m n W s s := hPosDiff.diag_pos
    rw [multiViewCovDiff_apply, graphCovDiff_def] at hd
    have h4c : 0 < (4 * (m : ℝ) * (n : ℝ)) / ((N : ℝ) * ((N : ℝ) - 1)) := by
      have : (4 * (m : ℝ) * (n : ℝ)) / ((N : ℝ) * ((N : ℝ) - 1)) = 4 * c₁ := by dsimp [c₁]; ring
      rw [this]; exact mul_pos (by norm_num) hc₁
    exact pos_of_mul_pos_right hd h4c.le
  let tDiff : EuclideanSpace ℝ (Fin S) := WithLp.toLp 2 fun r ↦ t (Sum.inr r)
  have hdiag := diag_mul_inv_cfcSqrt_sq_le_of_corr hPosDiff hc_corr hCorrDiff tDiff s
  have hproj_le : ‖tDiff‖ ^ 2 ≤ ‖t‖ ^ 2 := by
    linarith [norm_sq_split_sum t,
      sq_nonneg ‖(WithLp.toLp 2 fun r : Fin S ↦ t (Sum.inl r) : EuclideanSpace ℝ (Fin S))‖]
  have hsq_le : (2 * √c₁ * |cramerWoldGamma N m n W t s| *
      √(graphCenteredWeight3 (W s) (W s))) ^ 2 ≤ (‖t‖ / √c_corr) ^ 2 := by
    have hlhs : (2 * √c₁ * |cramerWoldGamma N m n W t s| *
        √(graphCenteredWeight3 (W s) (W s))) ^ 2 =
        multiViewCovDiff N m n W s s * (((CFC.sqrt (multiViewCovDiff N m n W))⁻¹).toEuclideanLin
          tDiff s) ^ 2 := by
      rw [show ((CFC.sqrt (multiViewCovDiff N m n W))⁻¹).toEuclideanLin tDiff =
        cramerWoldGamma N m n W t from (cramerWoldGamma_def N m n W t).symm,
        mul_pow, mul_pow, mul_pow, Real.sq_sqrt hc₁.le, sq_abs, Real.sq_sqrt hW3_pos.le,
        multiViewCovDiff_apply, graphCovDiff_def]
      dsimp [c₁]; ring
    rw [hlhs, div_pow, Real.sq_sqrt hc_corr.le]
    exact hdiag.trans (div_le_div_of_nonneg_right hproj_le hc_corr.le)
  have hgamma_le : 2 * √c₁ * |cramerWoldGamma N m n W t s| ≤
      (‖t‖ / √c_corr) / √(graphCenteredWeight3 (W s) (W s)) := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hW3_pos)]
    exact (abs_le_of_sq_le_sq' hsq_le (by positivity)).2
  exact (mul_le_mul_of_nonneg_right hgamma_le (abs_nonneg _)).trans (le_of_eq (by ring))

end CramerWoldReduction

/-! ### 2. Theorem 4: Multi-View Asymptotic Permutation Limit -/

section Theorem4

private lemma sq_sum_le_card_mul_sum_sq {S : ℕ} (x : Fin S → ℝ) :
    (∑ s : Fin S, x s) ^ 2 ≤ (S : ℝ) * ∑ s : Fin S, (x s) ^ 2 := by
  have hnn : 0 ≤ ∑ s : Fin S, ∑ u : Fin S, (x s - x u) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hid : (∑ s : Fin S, ∑ u : Fin S, (x s - x u) ^ 2) =
      2 * ((S : ℝ) * ∑ s : Fin S, (x s) ^ 2 - (∑ s : Fin S, x s) ^ 2) := by
    have hinner (s : Fin S) : (∑ u : Fin S, (x s - x u) ^ 2) =
        (S : ℝ) * (x s) ^ 2 - 2 * (x s * ∑ u : Fin S, x u) + ∑ u : Fin S, (x u) ^ 2 := by
      have hsub (u : Fin S) : (x s - x u) ^ 2 = (x s) ^ 2 - 2 * (x s * x u) + (x u) ^ 2 := by ring
      simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  linarith

private lemma cube_sum_le_sq_card_mul_sum_cube {S : ℕ} {a : Fin S → ℝ}
    (ha : ∀ s : Fin S, 0 ≤ a s) :
    (∑ s : Fin S, a s) ^ 3 ≤ (S : ℝ) ^ 2 * ∑ s : Fin S, (a s) ^ 3 := by
  have hamgm (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
      x * y * z ≤ (x ^ 3 + y ^ 3 + z ^ 3) / 3 := by
    have hid : x ^ 3 + y ^ 3 + z ^ 3 - 3 * (x * y * z) =
        (1 / 2 : ℝ) * (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) := by ring
    have hnn : 0 ≤ (1 / 2 : ℝ) * (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith))
        (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
    linarith
  have hexp : (∑ s : Fin S, a s) ^ 3 =
      ∑ s : Fin S, ∑ u : Fin S, ∑ v : Fin S, a s * a u * a v := by
    rw [pow_three]
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun u _ ↦
      Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hexp]
  refine (Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
    hamgm (a s) (a u) (a v) (ha s) (ha u) (ha v)).trans (le_of_eq ?_)
  have h1 : (∑ s : Fin S, ∑ _u : Fin S, ∑ _v : Fin S, (a s) ^ 3) =
      (S : ℝ) ^ 2 * ∑ s : Fin S, (a s) ^ 3 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]; ring
  have h2 : (∑ _s : Fin S, ∑ u : Fin S, ∑ _v : Fin S, (a u) ^ 3) =
      (S : ℝ) ^ 2 * ∑ s : Fin S, (a s) ^ 3 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]; ring
  have h3 : (∑ _s : Fin S, ∑ _u : Fin S, ∑ v : Fin S, (a v) ^ 3) =
      (S : ℝ) ^ 2 * ∑ s : Fin S, (a s) ^ 3 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  simp only [← Finset.sum_div, Finset.sum_add_distrib, h1, h2, h3]; ring

private lemma w2_pos_and_one_le_of_posDef_covW {N m n S : ℕ} (hS : 1 ≤ S)
    {W : Fin S → Matrix (Fin N) (Fin N) ℝ} (hPosW : (multiViewCovW N m n W).PosDef) :
    1 ≤ N ∧ ∀ s : Fin S, 0 < graphWeightSum2 (W s) (W s) := by
  have hw2 (s : Fin S) : 0 < graphWeightSum2 (W s) (W s) := by
    by_contra! hle
    have hsum : (∑ i : Fin N, ∑ j : Fin N, (W s i j) ^ 2) = 0 :=
      le_antisymm (by simpa only [graphWeightSum2_def, sq] using hle)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hsum
    have hW0 : W s = 0 := by
      ext i j
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ ↦ sq_nonneg _)).mp (h1 i (Finset.mem_univ i)) j (Finset.mem_univ j))
    have hd : 0 < multiViewCovW N m n W s s := hPosW.diag_pos
    simp [multiViewCovW_apply, graphCovWW_def, graphCenteredWeight2_def, graphCenteredWeight3_def,
      graphWeightSum1_def, graphWeightSum2_def, graphWeightSum3_def, hW0] at hd
  refine ⟨?_, hw2⟩
  by_contra! hN0
  have h0 : N = 0 := by omega
  subst h0
  have h := hw2 ⟨0, by omega⟩; simp [graphWeightSum2_def] at h

private lemma w3_pos_of_posDef_covDiff {N m n S : ℕ} (hN : 1 ≤ N)
    {W : Fin S → Matrix (Fin N) (Fin N) ℝ} (hPosDiff : (multiViewCovDiff N m n W).PosDef)
    (s : Fin S) : 0 < graphCenteredWeight3 (W s) (W s) := by
  have hd : 0 < multiViewCovDiff N m n W s s := hPosDiff.diag_pos
  rw [multiViewCovDiff_apply, graphCovDiff_def] at hd
  rcases eq_or_lt_of_le (graphCenteredWeight3_self_bounds hN (W s)).1 with h0 | hpos
  · rw [← h0, mul_zero] at hd; exact (lt_irrefl 0 hd).elim
  · exact hpos

private lemma eventually_two_le_samples_local {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {m n N : ℕ → ℕ} (hmn : ∀ k, m k + n k = N k) (hN_top : Tendsto N atTop atTop)
    (hp_lim : Tendsto (fun k ↦ (m k : ℝ) / (N k : ℝ)) atTop (𝓝 p)) :
    ∀ᶠ k in atTop, 2 ≤ m k ∧ 2 ≤ n k := by
  have hN_r : Tendsto (fun k ↦ (N k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN_top
  have hm_top := Tendsto.pos_mul_atTop hp0 hp_lim hN_r
  have hn_top := Tendsto.pos_mul_atTop (sub_pos.mpr hp1) (tendsto_const_nhds.sub hp_lim) hN_r
  filter_upwards [hN_top.eventually_ge_atTop 1, hm_top.eventually_ge_atTop 2,
    hn_top.eventually_ge_atTop 2] with k hNk hmk hnk
  have hN0 : (N k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : (m k : ℝ) + (n k : ℝ) = (N k : ℝ) := by exact_mod_cast hmn k
  rw [div_mul_cancel₀ _ hN0] at hmk
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hN0,
    show (N k : ℝ) - (m k : ℝ) = (n k : ℝ) by linarith] at hnk
  exact ⟨by exact_mod_cast hmk, by exact_mod_cast hnk⟩

/-- **Multi-view whitened Gaussian permutation limit**: under multi-view positive definiteness,
uniform view correlation non-collinearity (`0 < c_corr`), and fourth-moment, Lyapunov
third-moment, degree, two-path hub, and four-cycle regularity hypotheses, `multiViewWhitenedVec`
converges in distribution under `Equiv.Perm.uniformMeasure (Fin (N k))` to
$\mathcal{N}(\mathbf{0}_{2S}, \mathbf{I}_{2S})$. -/
theorem theorem4_whitened_limit_normal
    {S : ℕ} (hS : 1 ≤ S) {p c_corr : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hc_corr : 0 < c_corr)
    {m n N : ℕ → ℕ} (hmn : ∀ k, m k + n k = N k)
    [∀ k, MeasurableSpace (Equiv.Perm (Fin (N k)))]
    [∀ k, MeasurableSingletonClass (Equiv.Perm (Fin (N k)))]
    (hN_top : Tendsto N atTop atTop)
    (hp_lim : Tendsto (fun k ↦ (m k : ℝ) / (N k : ℝ)) atTop (𝓝 p))
    (W : (k : ℕ) → Fin S → Matrix (Fin (N k)) (Fin (N k)) ℝ)
    (hW_symm : ∀ k s, (W k s).IsSymm) (hW_hollow : ∀ k s, IsHollowMatrix (W k s))
    (hW_nonneg : ∀ k s i j, 0 ≤ W k s i j)
    (hPosW : ∀ k, (multiViewCovW (N k) (m k) (n k) (W k)).PosDef)
    (hPosDiff : ∀ k, (multiViewCovDiff (N k) (m k) (n k) (W k)).PosDef)
    (hCorrW : ∀ k (x : Fin S → ℝ),
      c_corr * (x ⬝ᵥ x) ≤
        x ⬝ᵥ (covToCorrMatrix (multiViewCovW (N k) (m k) (n k) (W k))).mulVec x)
    (hCorrDiff : ∀ k (x : Fin S → ℝ),
      c_corr * (x ⬝ᵥ x) ≤
        x ⬝ᵥ (covToCorrMatrix (multiViewCovDiff (N k) (m k) (n k) (W k))).mulVec x)
    (hCond1 : ∀ s : Fin S, ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ k,
      graphEdgeFourthMomentSum (W k s) ≤
        C₁ * (graphWeightSum2 (W k s) (W k s)) ^ 2 / (N k : ℝ))
    (hCond2 : ∀ s : Fin S,
      Tendsto (fun k ↦ graphLyapunovThirdMomentRatio (W k s)) atTop (𝓝 0))
    (hCond3 : ∀ s : Fin S,
      Tendsto (fun k ↦ graphMaxDegreeRatio (W k s)) atTop (𝓝 0))
    (hCond4 : ∀ b : ℕ → Fin S → ℝ,
      (∀ s : Fin S, ∃ C_b : ℝ, 0 < C_b ∧ ∀ k,
        |b k s| ≤ C_b / √(graphWeightSum2 (W k s) (W k s))) →
      Tendsto (fun k ↦ graphTwoPathHubSum (graphAggregatedMatrix (b k) (W k)) (W k))
        atTop (𝓝 0))
    (hCond5 : ∀ b : ℕ → Fin S → ℝ,
      (∀ s : Fin S, ∃ C_b : ℝ, 0 < C_b ∧ ∀ k,
        |b k s| ≤ C_b / √(graphWeightSum2 (W k s) (W k s))) →
      Tendsto (fun k ↦ graphFourCycleSum (graphAggregatedMatrix (b k) (W k)))
        atTop (𝓝 0)) :
    TendstoInDistribution
      (fun k ↦ multiViewWhitenedVec (N k) (m k) (n k) (W k))
      atTop
      (id : EuclideanSpace ℝ (Fin S ⊕ Fin S) → EuclideanSpace ℝ (Fin S ⊕ Fin S))
      (fun k ↦ Equiv.Perm.uniformMeasure (Fin (N k)))
      (multivariateGaussian 0 (1 : Matrix (Fin S ⊕ Fin S) (Fin S ⊕ Fin S) ℝ)) := by
  have hN1 : ∀ k, 1 ≤ N k := fun k ↦ (w2_pos_and_one_le_of_posDef_covW hS (hPosW k)).1
  have hW2_pos : ∀ k s, 0 < graphWeightSum2 (W k s) (W k s) :=
    fun k s ↦ (w2_pos_and_one_le_of_posDef_covW hS (hPosW k)).2 s
  have hW3_pos : ∀ k s, 0 < graphCenteredWeight3 (W k s) (W k s) :=
    fun k s ↦ w3_pos_of_posDef_covDiff (hN1 k) (hPosDiff k) s
  have hev_r : ∀ᶠ k in atTop, ∀ s : Fin S, (1 / 2 : ℝ) ≤
      graphWeightSum2 (graphDoubleCenteredMatrix (W k s)) (graphDoubleCenteredMatrix (W k s)) /
        graphWeightSum2 (W k s) (W k s) :=
    Filter.eventually_all.mpr fun s ↦
      (tendsto_graphWeightSum2_graphDoubleCenteredMatrix_div_of_tendsto_graphMaxDegreeRatio
        hN_top (fun k ↦ hW_symm k s) (fun k ↦ hW_hollow k s) (fun k ↦ hW2_pos k s)
        (hCond3 s)).eventually (Ici_mem_nhds (by norm_num))
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
    ((eventually_two_le_samples_local hp0 hp1 hmn hN_top hp_lim).and hev_r)
  refine tendstoInDistribution_multivariateGaussian_zero_one_of_inner
    (fun k ↦ Equiv.Perm.uniformMeasure (Fin (N k)))
    (fun _ ↦ Measurable.of_discrete.aemeasurable) fun t ↦ ?_
  let b0_aux : ℕ → Fin S → ℝ := fun k s ↦
    if k < K₀ then 0 else cramerWoldWeightB0 (N k) (m k) (n k) (W k) t s
  let g_aux : (k : ℕ) → Fin (N k) → ℝ := fun k ↦
    if k < K₀ then 0 else cramerWoldLinearVec (N k) (m k) (n k) (W k) t
  let W_aux : (k : ℕ) → Matrix (Fin (N k)) (Fin (N k)) ℝ := fun k ↦
    graphAggregatedMatrix (b0_aux k) (W k)
  let C_b : ℝ := √(2 * ‖t‖ ^ 2 / c_corr) + 1
  have hCb_pos : 0 < C_b := by positivity
  have hb0_bound : ∀ k (s : Fin S),
      |b0_aux k s| ≤ C_b / √(graphWeightSum2 (W k s) (W k s)) := fun k s ↦ by
    dsimp only [b0_aux]; split_ifs with hk
    · rw [abs_zero]; exact div_nonneg hCb_pos.le (Real.sqrt_nonneg _)
    · obtain ⟨⟨hmk, hnk⟩, hrk⟩ := hK₀ k (not_lt.mp hk)
      have hsq_dc := cramerWoldWeightB0_sq_mul_doubleCentered_le (hmn k) hmk hnk (hW_symm k)
        (hW_hollow k) (hPosW k) hc_corr (hCorrW k) t s
      have hr_s : (1 / 2 : ℝ) * graphWeightSum2 (W k s) (W k s) ≤
          graphWeightSum2 (graphDoubleCenteredMatrix (W k s))
            (graphDoubleCenteredMatrix (W k s)) := (le_div_iff₀ (hW2_pos k s)).mp (hrk s)
      have hsq_w2 : (cramerWoldWeightB0 (N k) (m k) (n k) (W k) t s) ^ 2 *
          graphWeightSum2 (W k s) (W k s) ≤ 2 * ‖t‖ ^ 2 / c_corr := by
        have hm := mul_le_mul_of_nonneg_left hr_s
          (sq_nonneg (cramerWoldWeightB0 (N k) (m k) (n k) (W k) t s))
        have h1 : (cramerWoldWeightB0 (N k) (m k) (n k) (W k) t s) ^ 2 *
            graphWeightSum2 (W k s) (W k s) ≤
          2 * ((cramerWoldWeightB0 (N k) (m k) (n k) (W k) t s) ^ 2 *
            graphWeightSum2 (graphDoubleCenteredMatrix (W k s))
              (graphDoubleCenteredMatrix (W k s))) := by
          linarith [show (cramerWoldWeightB0 (N k) (m k) (n k) (W k) t s) ^ 2 *
              (1 / 2 * graphWeightSum2 (W k s) (W k s)) =
            (1 / 2) * ((cramerWoldWeightB0 (N k) (m k) (n k) (W k) t s) ^ 2 *
              graphWeightSum2 (W k s) (W k s)) by ring]
        exact h1.trans ((mul_le_mul_of_nonneg_left hsq_dc zero_le_two).trans
          (le_of_eq (mul_div_assoc _ _ _).symm))
      have hsq_div : (cramerWoldWeightB0 (N k) (m k) (n k) (W k) t s) ^ 2 ≤
          (√(2 * ‖t‖ ^ 2 / c_corr) / √(graphWeightSum2 (W k s) (W k s))) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (hW2_pos k s).le]
        exact (le_div_iff₀ (hW2_pos k s)).mpr hsq_w2
      exact (abs_le.mpr (abs_le_of_sq_le_sq' hsq_div (by positivity))).trans
        (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.sqrt_nonneg _))
  have hb0_sq_w2 : ∀ k (s : Fin S),
      (b0_aux k s) ^ 2 * graphWeightSum2 (W k s) (W k s) ≤ C_b ^ 2 := fun k s ↦ by
    have hmul := (le_div_iff₀ (Real.sqrt_pos.mpr (hW2_pos k s))).mp (hb0_bound k s)
    calc
      (b0_aux k s) ^ 2 * graphWeightSum2 (W k s) (W k s) =
          (|b0_aux k s| * √(graphWeightSum2 (W k s) (W k s))) ^ 2 := by
        rw [mul_pow, sq_abs, Real.sq_sqrt (hW2_pos k s).le]
      _ ≤ C_b ^ 2 := pow_le_pow_left₀ (by positivity) hmul 2
  have hb_ex : ∀ s : Fin S, ∃ Cb : ℝ, 0 < Cb ∧ ∀ k,
      |b0_aux k s| ≤ Cb / √(graphWeightSum2 (W k s) (W k s)) :=
    fun s ↦ ⟨C_b, hCb_pos, fun k ↦ hb0_bound k s⟩
  let C_d : ℝ := ‖t‖ / √c_corr
  have hCd_nn : 0 ≤ C_d := by positivity
  have hg_bound : ∀ k, K₀ ≤ k → ∀ i : Fin (N k),
      |g_aux k i| ≤ C_d * graphVertexHubFactor (W k) i := fun k hk i ↦ by
    obtain ⟨⟨hmk, hnk⟩, _⟩ := hK₀ k hk
    simpa only [g_aux, not_lt.mpr hk, ↓reduceIte, C_d] using
      abs_cramerWoldLinearVec_le_hubFactor (hmn k) (by omega) (by omega) (hPosDiff k) hc_corr
        (hCorrDiff k) t i
  have hS_pos : 0 < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
  let c1 : Fin S → ℝ := fun s ↦ (hCond1 s).choose
  have hc1_pos : ∀ s : Fin S, 0 < c1 s := fun s ↦ (hCond1 s).choose_spec.1
  have hc1_le : ∀ (s : Fin S) k, graphEdgeFourthMomentSum (W k s) ≤
      c1 s * (graphWeightSum2 (W k s) (W k s)) ^ 2 / (N k : ℝ) :=
    fun s k ↦ (hCond1 s).choose_spec.2 k
  have hc1_sum_pos : 0 < ∑ s : Fin S, c1 s :=
    Finset.sum_pos (fun s _ ↦ hc1_pos s) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hclt := zhu_chen_hoeffding_permutation_clt hp0 hp1 (v := ‖t‖₊ ^ 2)
    hmn hN_top hp_lim g_aux W_aux
    (fun k ↦ by
      dsimp only [g_aux]; split_ifs
      · simp
      · exact sum_cramerWoldLinearVec_eq_zero (N k) (m k) (n k) (W k) t)
    (fun k ↦ isSymm_graphAggregatedMatrix (b0_aux k) (hW_symm k))
    (fun k ↦ isHollowMatrix_graphAggregatedMatrix (b0_aux k) (hW_hollow k))
    (by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop K₀] with k hk
      obtain ⟨⟨hmk, hnk⟩, _⟩ := hK₀ k hk
      have hnot : ¬ k < K₀ := not_lt.mpr hk
      have hb_eq : b0_aux k = cramerWoldWeightB0 (N k) (m k) (n k) (W k) t := by
        ext s; simp [b0_aux, hnot]
      have hg_eq : g_aux k = cramerWoldLinearVec (N k) (m k) (n k) (W k) t := by
        simp [g_aux, hnot]
      have hW_eq : W_aux k = cramerWoldAggMatrix (N k) (m k) (n k) (W k) t := by
        rw [cramerWoldAggMatrix_def, ← hb_eq]
      rw [hg_eq, hW_eq, cramerWold_perm_variance_eq_norm_sq (hmn k) hmk hnk (hW_symm k)
        (hW_hollow k) (hPosW k) (hPosDiff k) t]
      simp only [NNReal.coe_pow, coe_nnNorm])
    (⟨(S : ℝ) ^ 2 * C_b ^ 2, by positivity, fun k ↦ by
      have hcs (i j : Fin (N k)) : W_aux k i j * W_aux k i j ≤
          (S : ℝ) * ∑ s : Fin S, (b0_aux k s) ^ 2 * (W k s i j * W k s i j) := by
        rw [← sq, show W_aux k i j = ∑ s : Fin S, b0_aux k s * W k s i j from
          graphAggregatedMatrix_apply (b0_aux k) (W k) i j]
        exact (sq_sum_le_card_mul_sum_sq _).trans (le_of_eq (by
          congr 1; exact Finset.sum_congr rfl fun s _ ↦ by ring))
      have hrow (i : Fin (N k)) : (∑ j : Fin (N k), W_aux k i j * W_aux k i j) ≤
          (S : ℝ) * ∑ s : Fin S, (b0_aux k s) ^ 2 * ∑ j : Fin (N k), W k s i j * W k s i j := by
        refine (Finset.sum_le_sum fun j _ ↦ hcs i j).trans (le_of_eq ?_)
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1; exact Finset.sum_congr rfl fun s _ ↦ (Finset.mul_sum _ _ _).symm
      rw [graphWeightSum2_def]
      refine (Finset.sum_le_sum fun i _ ↦ hrow i).trans ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hsum_s : (∑ s : Fin S, ∑ i : Fin (N k),
            (b0_aux k s) ^ 2 * ∑ j : Fin (N k), W k s i j * W k s i j) ≤
          (S : ℝ) * C_b ^ 2 := by
        have hs (s : Fin S) : (∑ i : Fin (N k),
              (b0_aux k s) ^ 2 * ∑ j : Fin (N k), W k s i j * W k s i j) ≤ C_b ^ 2 := by
          rw [← Finset.mul_sum, ← graphWeightSum2_def]; exact hb0_sq_w2 k s
        simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
          Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) ↦ hs s
      exact (mul_le_mul_of_nonneg_left hsum_s hS_pos.le).trans (le_of_eq (by ring))⟩)
    (⟨(S : ℝ) ^ 3 * C_b ^ 4 * ∑ s : Fin S, c1 s, by positivity, fun k ↦ by
      have hrow_sq (i : Fin (N k)) : (∑ j : Fin (N k), (W_aux k i j) ^ 2) ^ 2 ≤
          (S : ℝ) ^ 3 * ∑ s : Fin S, (b0_aux k s) ^ 4 *
            (∑ j : Fin (N k), (W k s i j) ^ 2) ^ 2 := by
        have hj (j : Fin (N k)) : (W_aux k i j) ^ 2 ≤
            (S : ℝ) * ∑ s : Fin S, (b0_aux k s) ^ 2 * (W k s i j) ^ 2 := by
          rw [show W_aux k i j = ∑ s : Fin S, b0_aux k s * W k s i j from
            graphAggregatedMatrix_apply (b0_aux k) (W k) i j]
          exact (sq_sum_le_card_mul_sum_sq _).trans (le_of_eq (by
            congr 1; exact Finset.sum_congr rfl fun s _ ↦ mul_pow _ _ 2))
        have hsum_j : (∑ j : Fin (N k), (W_aux k i j) ^ 2) ≤
            (S : ℝ) * ∑ s : Fin S, (b0_aux k s) ^ 2 * ∑ j : Fin (N k), (W k s i j) ^ 2 := by
          refine (Finset.sum_le_sum fun j _ ↦ hj j).trans (le_of_eq ?_)
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1; exact Finset.sum_congr rfl fun s _ ↦ (Finset.mul_sum _ _ _).symm
        have hsq1 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum_j 2
        rw [mul_pow] at hsq1
        refine hsq1.trans ?_
        have hcs2 := sq_sum_le_card_mul_sum_sq
          (fun s : Fin S ↦ (b0_aux k s) ^ 2 * ∑ j : Fin (N k), (W k s i j) ^ 2)
        refine (mul_le_mul_of_nonneg_left hcs2 (sq_nonneg (S : ℝ))).trans (le_of_eq ?_)
        rw [← mul_assoc, ← pow_succ]; congr 1; exact Finset.sum_congr rfl fun s _ ↦ by ring
      rw [graphEdgeFourthMomentSum_def]
      refine (Finset.sum_le_sum fun i _ ↦ hrow_sq i).trans ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hterm_s (s : Fin S) : (∑ i : Fin (N k), (b0_aux k s) ^ 4 *
            (∑ j : Fin (N k), (W k s i j) ^ 2) ^ 2) ≤ C_b ^ 4 * c1 s / (N k : ℝ) := by
        rw [← Finset.mul_sum, ← graphEdgeFourthMomentSum_def]
        have hb4 : (b0_aux k s) ^ 4 * (graphWeightSum2 (W k s) (W k s)) ^ 2 ≤ C_b ^ 4 := by
          calc
            (b0_aux k s) ^ 4 * (graphWeightSum2 (W k s) (W k s)) ^ 2 =
                ((b0_aux k s) ^ 2 * graphWeightSum2 (W k s) (W k s)) ^ 2 := by ring
            _ ≤ (C_b ^ 2) ^ 2 := pow_le_pow_left₀
              (mul_nonneg (sq_nonneg _) (hW2_pos k s).le) (hb0_sq_w2 k s) 2
            _ = C_b ^ 4 := by ring
        calc
          (b0_aux k s) ^ 4 * graphEdgeFourthMomentSum (W k s) ≤
              (b0_aux k s) ^ 4 * (c1 s * (graphWeightSum2 (W k s) (W k s)) ^ 2 / (N k : ℝ)) :=
            mul_le_mul_of_nonneg_left (hc1_le s k) (by positivity)
          _ = ((b0_aux k s) ^ 4 * (graphWeightSum2 (W k s) (W k s)) ^ 2) * c1 s / (N k : ℝ) := by
            ring
          _ ≤ C_b ^ 4 * c1 s / (N k : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb4 (hc1_pos s).le)
              (Nat.cast_nonneg _)
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ hterm_s s)
        (by positivity)).trans (le_of_eq ?_)
      rw [← Finset.sum_div, ← Finset.mul_sum]; ring⟩)
    (by
      have hs : Tendsto (fun k ↦ ∑ s : Fin S, graphLyapunovThirdMomentRatio (W k s))
          atTop (𝓝 0) := by
        simpa using tendsto_finsetSum Finset.univ fun s _ ↦ hCond2 s
      have hsum_cond2 : Tendsto (fun k ↦ C_d ^ 3 * (S : ℝ) ^ 2 *
          ∑ s : Fin S, graphLyapunovThirdMomentRatio (W k s)) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds (x := C_d ^ 3 * (S : ℝ) ^ 2).mul hs
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_cond2
        (Eventually.of_forall fun k ↦ Finset.sum_nonneg fun i _ ↦ by positivity) ?_
      filter_upwards [eventually_ge_atTop K₀] with k hk
      have hpt (i : Fin (N k)) : |g_aux k i| ^ 3 ≤ C_d ^ 3 * (S : ℝ) ^ 2 *
          ∑ s : Fin S, (|graphCenteredRowVec (W k s) i| /
            √(graphCenteredWeight3 (W k s) (W k s))) ^ 3 := by
        have hgi := pow_le_pow_left₀ (abs_nonneg _) (hg_bound k hk i) 3
        rw [mul_pow, graphVertexHubFactor_def] at hgi
        exact hgi.trans ((mul_le_mul_of_nonneg_left
          (cube_sum_le_sq_card_mul_sum_cube fun _ ↦
            div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
          (by positivity)).trans (le_of_eq (by ring)))
      refine (Finset.sum_le_sum fun i _ ↦ hpt i).trans (le_of_eq ?_)
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hrpow : (√(graphCenteredWeight3 (W k s) (W k s))) ^ 3 =
          (graphCenteredWeight3 (W k s) (W k s)) ^ ((3 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (hW3_pos k s).le]; norm_num
      simp only [div_pow, hrpow, ← Finset.sum_div, ← graphLyapunovThirdMomentSum_def,
        graphLyapunovThirdMomentRatio_def])
    (by
      have hs : Tendsto (fun k ↦ ∑ s : Fin S, graphMaxDegreeRatio (W k s)) atTop (𝓝 0) := by
        simpa using tendsto_finsetSum Finset.univ fun s _ ↦ hCond3 s
      have hsum_cond3 : Tendsto (fun k ↦ C_b * ∑ s : Fin S, graphMaxDegreeRatio (W k s))
          atTop (𝓝 0) := by simpa using tendsto_const_nhds (x := C_b).mul hs
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_cond3
        (Eventually.of_forall fun k ↦ graphMaxAbsRowSum_nonneg (W_aux k))
        (Eventually.of_forall fun k ↦ ?_)
      rw [graphMaxAbsRowSum_le_iff _ (mul_nonneg hCb_pos.le
        (Finset.sum_nonneg fun s _ ↦ graphMaxDegreeRatio_nonneg (W k s)))]
      intro i
      rw [graphRowSum_graphAggregatedMatrix]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      rw [abs_mul, graphMaxDegreeRatio_def]
      calc
        |b0_aux k s| * |graphRowSum (W k s) i| ≤
            (C_b / √(graphWeightSum2 (W k s) (W k s))) * graphMaxAbsRowSum (W k s) :=
          mul_le_mul (hb0_bound k s) (abs_graphRowSum_le_graphMaxAbsRowSum (W k s) i)
            (abs_nonneg _) (div_nonneg hCb_pos.le (Real.sqrt_nonneg _))
        _ = C_b * (graphMaxAbsRowSum (W k s) / √(graphWeightSum2 (W k s) (W k s))) := by ring)
    (by
      let b_abs : ℕ → Fin S → ℝ := fun k s ↦ |b0_aux k s|
      have hb_abs : ∀ s : Fin S, ∃ Cb : ℝ, 0 < Cb ∧ ∀ k,
          |b_abs k s| ≤ Cb / √(graphWeightSum2 (W k s) (W k s)) :=
        fun s ↦ ⟨C_b, hCb_pos, fun k ↦ by simpa [b_abs] using hb0_bound k s⟩
      have hlim4 : Tendsto (fun k ↦ C_d ^ 2 *
          graphTwoPathHubSum (graphAggregatedMatrix (b_abs k) (W k)) (W k)) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds (x := C_d ^ 2).mul (hCond4 b_abs hb_abs)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim4
        (Eventually.of_forall fun k ↦ graphAbsTwoPathSum_nonneg (W_aux k) (g_aux k)) ?_
      filter_upwards [eventually_ge_atTop K₀] with k hk
      rw [graphAbsTwoPathSum_def, graphTwoPathHubSum_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      have hW_le (u : Fin (N k)) : |W_aux k u l| ≤
          graphAggregatedMatrix (b_abs k) (W k) u l := by
        rw [show W_aux k u l = ∑ s : Fin S, b0_aux k s * W k s u l from
          graphAggregatedMatrix_apply (b0_aux k) (W k) u l, graphAggregatedMatrix_apply]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (hW_nonneg k s u l)]
      have hprod_W : |W_aux k i l * W_aux k j l| ≤
          graphAggregatedMatrix (b_abs k) (W k) i l *
            graphAggregatedMatrix (b_abs k) (W k) j l := by
        rw [abs_mul]
        exact mul_le_mul (hW_le i) (hW_le j) (abs_nonneg _) ((abs_nonneg _).trans (hW_le i))
      have hprod_g : |g_aux k i| * |g_aux k j| ≤
          C_d ^ 2 * (graphVertexHubFactor (W k) i * graphVertexHubFactor (W k) j) :=
        (mul_le_mul (hg_bound k hk i) (hg_bound k hk j) (abs_nonneg _)
          (mul_nonneg hCd_nn (graphVertexHubFactor_nonneg (W k) i))).trans (le_of_eq (by ring))
      calc
        |W_aux k i l * W_aux k j l| * |g_aux k i| * |g_aux k j| =
            |W_aux k i l * W_aux k j l| * (|g_aux k i| * |g_aux k j|) := by ring
        _ ≤ (graphAggregatedMatrix (b_abs k) (W k) i l *
              graphAggregatedMatrix (b_abs k) (W k) j l) *
            (C_d ^ 2 * (graphVertexHubFactor (W k) i * graphVertexHubFactor (W k) j)) :=
          mul_le_mul hprod_W hprod_g (by positivity)
            (mul_nonneg ((abs_nonneg _).trans (hW_le i)) ((abs_nonneg _).trans (hW_le j)))
        _ = C_d ^ 2 * (graphAggregatedMatrix (b_abs k) (W k) i l *
              graphAggregatedMatrix (b_abs k) (W k) j l *
              graphVertexHubFactor (W k) i * graphVertexHubFactor (W k) j) := by ring)
    (hCond5 b0_aux hb_ex)
  refine ⟨fun _ ↦ Measurable.of_discrete.aemeasurable, aemeasurable_id, hclt.tendsto.congr' ?_⟩
  filter_upwards [eventually_ge_atTop K₀] with k hk
  obtain ⟨⟨hmk, hnk⟩, _⟩ := hK₀ k hk
  have hnot : ¬ k < K₀ := not_lt.mpr hk
  have hb_eq : b0_aux k = cramerWoldWeightB0 (N k) (m k) (n k) (W k) t := by
    ext s; simp [b0_aux, hnot]
  have hg_eq : g_aux k = cramerWoldLinearVec (N k) (m k) (n k) (W k) t := by simp [g_aux, hnot]
  have hW_eq : W_aux k = cramerWoldAggMatrix (N k) (m k) (n k) (W k) t := by
    rw [cramerWoldAggMatrix_def, ← hb_eq]
  refine Subtype.ext (Measure.map_congr (Eventually.of_forall fun σ ↦ ?_))
  rw [hg_eq, hW_eq, ← inner_multiViewWhitenedVec_eq_hoeffding (hmn k) hmk hnk (hW_symm k)
    (hW_hollow k) (hPosW k) (hPosDiff k) t σ]

/-- **Multi-view MATES $\chi^2_{2S}$ permutation limit**: under multi-view positive definiteness,
uniform view correlation non-collinearity (`0 < c_corr`), and fourth-moment, Lyapunov
third-moment, degree, two-path hub, and four-cycle regularity hypotheses, `matesTestStat`
converges in distribution under `Equiv.Perm.uniformMeasure (Fin (N k))` to
`chiSquaredMeasure (2 * S)`. -/
theorem theorem4_limit_distribution
    {S : ℕ} (hS : 1 ≤ S) {p c_corr : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hc_corr : 0 < c_corr)
    {m n N : ℕ → ℕ} (hmn : ∀ k, m k + n k = N k)
    [∀ k, MeasurableSpace (Equiv.Perm (Fin (N k)))]
    [∀ k, MeasurableSingletonClass (Equiv.Perm (Fin (N k)))]
    (hN_top : Tendsto N atTop atTop)
    (hp_lim : Tendsto (fun k ↦ (m k : ℝ) / (N k : ℝ)) atTop (𝓝 p))
    (W : (k : ℕ) → Fin S → Matrix (Fin (N k)) (Fin (N k)) ℝ)
    (hW_symm : ∀ k s, (W k s).IsSymm) (hW_hollow : ∀ k s, IsHollowMatrix (W k s))
    (hW_nonneg : ∀ k s i j, 0 ≤ W k s i j)
    (hPosW : ∀ k, (multiViewCovW (N k) (m k) (n k) (W k)).PosDef)
    (hPosDiff : ∀ k, (multiViewCovDiff (N k) (m k) (n k) (W k)).PosDef)
    (hCorrW : ∀ k (x : Fin S → ℝ),
      c_corr * (x ⬝ᵥ x) ≤
        x ⬝ᵥ (covToCorrMatrix (multiViewCovW (N k) (m k) (n k) (W k))).mulVec x)
    (hCorrDiff : ∀ k (x : Fin S → ℝ),
      c_corr * (x ⬝ᵥ x) ≤
        x ⬝ᵥ (covToCorrMatrix (multiViewCovDiff (N k) (m k) (n k) (W k))).mulVec x)
    (hCond1 : ∀ s : Fin S, ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ k,
      graphEdgeFourthMomentSum (W k s) ≤
        C₁ * (graphWeightSum2 (W k s) (W k s)) ^ 2 / (N k : ℝ))
    (hCond2 : ∀ s : Fin S,
      Tendsto (fun k ↦ graphLyapunovThirdMomentRatio (W k s)) atTop (𝓝 0))
    (hCond3 : ∀ s : Fin S,
      Tendsto (fun k ↦ graphMaxDegreeRatio (W k s)) atTop (𝓝 0))
    (hCond4 : ∀ b : ℕ → Fin S → ℝ,
      (∀ s : Fin S, ∃ C_b : ℝ, 0 < C_b ∧ ∀ k,
        |b k s| ≤ C_b / √(graphWeightSum2 (W k s) (W k s))) →
      Tendsto (fun k ↦ graphTwoPathHubSum (graphAggregatedMatrix (b k) (W k)) (W k))
        atTop (𝓝 0))
    (hCond5 : ∀ b : ℕ → Fin S → ℝ,
      (∀ s : Fin S, ∃ C_b : ℝ, 0 < C_b ∧ ∀ k,
        |b k s| ≤ C_b / √(graphWeightSum2 (W k s) (W k s))) →
      Tendsto (fun k ↦ graphFourCycleSum (graphAggregatedMatrix (b k) (W k)))
        atTop (𝓝 0)) :
    TendstoInDistribution
      (fun k ↦ matesTestStat (N k) (m k) (n k) (W k))
      atTop (id : ℝ → ℝ)
      (fun k ↦ Equiv.Perm.uniformMeasure (Fin (N k)))
      (chiSquaredMeasure (2 * (S : ℝ))) := by
  have hvec := theorem4_whitened_limit_normal hS hp0 hp1 hc_corr hmn hN_top hp_lim W hW_symm
    hW_hollow hW_nonneg hPosW hPosDiff hCorrW hCorrDiff hCond1 hCond2 hCond3 hCond4 hCond5
  have hnorm_sq := hvec.continuous_comp
    (g := fun z : EuclideanSpace ℝ (Fin S ⊕ Fin S) ↦ ‖z‖ ^ 2) (continuous_norm.pow 2)
  have hlaw : (multivariateGaussian 0
      (1 : Matrix (Fin S ⊕ Fin S) (Fin S ⊕ Fin S) ℝ)).map
      ((fun z : EuclideanSpace ℝ (Fin S ⊕ Fin S) ↦ ‖z‖ ^ 2) ∘ id) =
      (chiSquaredMeasure (2 * (S : ℝ))).map id := by
    simpa [Function.comp_id, Measure.map_id] using map_norm_sq_multivariateGaussian_one S
  have hchi := (tendstoInDistribution_congr_target_law
    ((continuous_norm.pow 2).measurable.aemeasurable) aemeasurable_id hlaw).mp hnorm_sq
  refine ⟨fun _ ↦ Measurable.of_discrete.aemeasurable, aemeasurable_id, hchi.tendsto.congr' ?_⟩
  filter_upwards [eventually_two_le_samples_local hp0 hp1 hmn hN_top hp_lim] with k ⟨hmk, hnk⟩
  have hmnk := hmn k
  refine Subtype.ext (Measure.map_congr (Eventually.of_forall fun σ ↦ ?_))
  rw [matesTestStat_def]
  exact norm_sq_multiViewWhitenedVec_eq_multiViewTestStat hmnk (by omega) (hPosW k) (hPosDiff k) σ

end Theorem4

/-! ### 3. Section 5 Single-View $\chi^2_2$ Corollary (`arxiv.tex:950`) -/

section Section5SingleView

/-- For $S = 1$ and any $1 \times 1$ positive definite matrix `M`, `covToCorrMatrix M = 1`. -/
theorem covToCorrMatrix_fin_one_eq_one {M : Matrix (Fin 1) (Fin 1) ℝ} (hM : M.PosDef) :
    covToCorrMatrix M = 1 := by
  ext i j; fin_cases i; fin_cases j
  have hpos : 0 < M 0 0 := hM.diag_pos
  simp [covToCorrMatrix_apply, Real.mul_self_sqrt hpos.le, div_self hpos.ne']

/-- **Single-view $\chi^2_2$ permutation limit**: for an individual view weight matrix sequence
`W_s` satisfying single-view nondegeneracy and fourth-moment, Lyapunov third-moment, degree,
two-path hub, and four-cycle regularity hypotheses, `singleViewTestStat` ($T'_s$) converges in
distribution under `Equiv.Perm.uniformMeasure` to `chiSquaredMeasure 2`. -/
theorem section5_singleViewTestStat_tendsto_chiSquared_two
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {m n N : ℕ → ℕ} (hmn : ∀ k, m k + n k = N k)
    [∀ k, MeasurableSpace (Equiv.Perm (Fin (N k)))]
    [∀ k, MeasurableSingletonClass (Equiv.Perm (Fin (N k)))]
    (hN_top : Tendsto N atTop atTop)
    (hp_lim : Tendsto (fun k ↦ (m k : ℝ) / (N k : ℝ)) atTop (𝓝 p))
    (W_s : (k : ℕ) → Matrix (Fin (N k)) (Fin (N k)) ℝ)
    (hW_symm : ∀ k, (W_s k).IsSymm) (hW_hollow : ∀ k, IsHollowMatrix (W_s k))
    (hW_nonneg : ∀ k i j, 0 ≤ W_s k i j)
    (hW_dc_ne : ∀ k, graphDoubleCenteredMatrix (W_s k) ≠ 0)
    (hW_row_ne : ∀ k, graphCenteredRowVec (W_s k) ≠ 0)
    (hCond1 : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ k,
      graphEdgeFourthMomentSum (W_s k) ≤
        C₁ * (graphWeightSum2 (W_s k) (W_s k)) ^ 2 / (N k : ℝ))
    (hCond2 : Tendsto (fun k ↦ graphLyapunovThirdMomentRatio (W_s k)) atTop (𝓝 0))
    (hCond3 : Tendsto (fun k ↦ graphMaxDegreeRatio (W_s k)) atTop (𝓝 0))
    (hCond4 : Tendsto (fun k ↦
      graphTwoPathHubSum (W_s k) (fun _ : Fin 1 ↦ W_s k) /
        graphWeightSum2 (W_s k) (W_s k)) atTop (𝓝 0))
    (hCond5 : Tendsto (fun k ↦
      graphFourCycleSum (W_s k) / (graphWeightSum2 (W_s k) (W_s k)) ^ 2) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun k ↦ singleViewTestStat (N k) (m k) (n k) (W_s k))
      atTop (id : ℝ → ℝ)
      (fun k ↦ Equiv.Perm.uniformMeasure (Fin (N k)))
      (chiSquaredMeasure 2) := by
  have hcond4_abs : Tendsto (fun k ↦
      graphAbsTwoPathSum (W_s k) (graphCenteredRowVec (W_s k)) /
        (graphWeightSum2 (W_s k) (W_s k) * graphCenteredWeight3 (W_s k) (W_s k)))
      atTop (𝓝 0) := by
    refine hCond4.congr fun k ↦ ?_
    have hN1 : 1 ≤ N k := by
      by_contra! h0
      have hN0 : N k = 0 := by omega
      exact hW_row_ne k (funext fun i ↦ Fin.elim0 (hN0 ▸ i))
    have hW3_pos : 0 < graphCenteredWeight3 (W_s k) (W_s k) := by
      rw [← sum_sq_graphCenteredRowVec_eq_graphCenteredWeight3 hN1 (W_s k)]
      by_contra! hle; apply hW_row_ne k
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp
        (le_antisymm hle (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      ext i; exact sq_eq_zero_iff.mp (h1 i (Finset.mem_univ i))
    have hpath_eq : graphTwoPathHubSum (W_s k) (fun _ : Fin 1 ↦ W_s k) =
        graphAbsTwoPathSum (W_s k) (graphCenteredRowVec (W_s k)) /
          graphCenteredWeight3 (W_s k) (W_s k) := by
      rw [graphTwoPathHubSum_def, graphAbsTwoPathSum_def, Finset.sum_div]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [graphVertexHubFactor_def, Fin.sum_univ_one]
      rw [abs_of_nonneg (mul_nonneg (hW_nonneg k i l) (hW_nonneg k j l))]
      have hsq := Real.mul_self_sqrt hW3_pos.le
      calc
        W_s k i l * W_s k j l *
            (|graphCenteredRowVec (W_s k) i| / √(graphCenteredWeight3 (W_s k) (W_s k))) *
            (|graphCenteredRowVec (W_s k) j| / √(graphCenteredWeight3 (W_s k) (W_s k))) =
          (W_s k i l * W_s k j l * |graphCenteredRowVec (W_s k) i| *
              |graphCenteredRowVec (W_s k) j|) /
            (√(graphCenteredWeight3 (W_s k) (W_s k)) *
              √(graphCenteredWeight3 (W_s k) (W_s k))) := by ring
        _ = _ := by rw [hsq]
    rw [hpath_eq, div_div, mul_comm (graphCenteredWeight3 (W_s k) (W_s k))]
  have heq : (fun k ↦ singleViewTestStat (N k) (m k) (n k) (W_s k)) =
      fun k ↦ multiViewTestStat (N k) (m k) (n k) (fun _ : Fin 1 ↦ W_s k) := by
    ext k σ; exact singleViewTestStat_def _ _ _ _ σ
  rw [heq]
  exact tendsto_singleView_testStat_chiSquared_two hp0 hp1 hmn hN_top hp_lim W_s hW_symm hW_hollow
    hW_dc_ne hW_row_ne hCond1 hCond2 hCond3 hcond4_abs hCond5

end Section5SingleView

/-! ### 4. Lemma 1: Bounded-Degree Sparse Similarity Graphs -/

section Lemma1SparseGraphs

private lemma tendsto_nat_rpow_neg_of_pos {N : ℕ → ℕ} (hN_top : Tendsto N atTop atTop)
    {α : ℝ} (hα : 0 < α) :
    Tendsto (fun k ↦ (N k : ℝ) ^ (-α)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hα).comp (tendsto_natCast_atTop_atTop.comp hN_top)

private lemma row_sum_and_sq_le_of_deg_and_weight {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    {D B : ℝ} (hM_nn : ∀ i j : Fin N, 0 ≤ M i j) (hB : 0 ≤ B)
    (hDeg : ∀ i : Fin N, (#{j : Fin N | M i j ≠ 0} : ℝ) ≤ D)
    (hWeight : ∀ i j : Fin N, M i j ≤ B) (i : Fin N) :
    graphRowSum M i ≤ D * B ∧ (∑ j : Fin N, (M i j) ^ 2) ≤ D * B ^ 2 := by
  let supp := Finset.univ.filter fun j : Fin N ↦ M i j ≠ 0
  have h1 : graphRowSum M i = ∑ j ∈ supp, M i j := by
    rw [graphRowSum_apply, ← Finset.sum_subset (Finset.subset_univ supp)]
    intro j _ hj; simpa [supp] using hj
  have h2 : (∑ j : Fin N, (M i j) ^ 2) = ∑ j ∈ supp, (M i j) ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ supp)]
    intro j _ hj; simp [show M i j = 0 by simpa [supp] using hj]
  refine ⟨?_, ?_⟩
  · rw [h1]; exact (Finset.sum_le_sum fun j _ ↦ hWeight i j).trans
      (by simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right (hDeg i) hB)
  · rw [h2]
    exact (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (hM_nn i j) (hWeight i j) 2).trans
      (by simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right (hDeg i) (sq_nonneg B))

private lemma abs_b_le_div_sqrt_frob {b cb c_2 N_r d_r w_r w2 : ℝ} (hcb : 0 < cb)
    (hc_2 : 0 < c_2) (hN : 0 < N_r) (hd : 0 < d_r) (hw : 0 < w_r)
    (hb : |b| ≤ cb / √w2) (hfrob : c_2 * N_r * d_r * w_r ^ 2 ≤ w2) :
    |b| ≤ cb / (√c_2 * √N_r * √d_r * w_r) := by
  have hsqrt : √c_2 * √N_r * √d_r * w_r ≤ √w2 := by
    have heq : √(c_2 * N_r * d_r * w_r ^ 2) = √c_2 * √N_r * √d_r * w_r := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_mul hc_2.le, Real.sqrt_sq hw.le]
    exact heq ▸ Real.sqrt_le_sqrt hfrob
  exact hb.trans (div_le_div_of_nonneg_left hcb.le
    (mul_pos (mul_pos (mul_pos (Real.sqrt_pos.mpr hc_2) (Real.sqrt_pos.mpr hN))
      (Real.sqrt_pos.mpr hd)) hw) hsqrt)

/-- **Double-centered Frobenius ratio equivalence**: under $\mathrm{graphMaxDegreeRatio}(W_k^{(s)})
\to 0$ and $W_2^{(s,s)} > 0$ for symmetric hollow views as $N_k \to \infty$,
$\|\widehat{\mathbf{W}}_k^{(s)}\|_{\mathrm{F}}^2 / W_2^{(s,s)} \to 1$ for every view $s$. -/
theorem lemma1_frobenius_ratio_tendsto_one
    {S : ℕ} {N : ℕ → ℕ} (hN_top : Tendsto N atTop atTop)
    (W : (k : ℕ) → Fin S → Matrix (Fin (N k)) (Fin (N k)) ℝ)
    (hW_symm : ∀ k s, (W k s).IsSymm) (hW_hollow : ∀ k s, IsHollowMatrix (W k s))
    (hW2_pos : ∀ k s, 0 < graphWeightSum2 (W k s) (W k s))
    (hCond3 : ∀ s : Fin S, Tendsto (fun k ↦ graphMaxDegreeRatio (W k s)) atTop (𝓝 0))
    (s : Fin S) :
    Tendsto (fun k ↦
      graphWeightSum2 (graphDoubleCenteredMatrix (W k s)) (graphDoubleCenteredMatrix (W k s)) /
        graphWeightSum2 (W k s) (W k s)) atTop (𝓝 1) :=
  tendsto_graphWeightSum2_graphDoubleCenteredMatrix_div_of_tendsto_graphMaxDegreeRatio
    hN_top (fun k ↦ hW_symm k s) (fun k ↦ hW_hollow k s) (fun k ↦ hW2_pos k s) (hCond3 s)

/-- **Bounded-degree sparse similarity-graph sufficient bounds**: for sparse similarity graphs
($d_k \asymp N_k^\beta$ with $0 \le \beta < 1$, edge-weight scale $w_k > 0$, maximum support
degree $\le C_{\mathrm{deg}} d_k$, edge weights $\in [0, C_w w_k]$, and Frobenius norm
$W_2^{(s,s)} \ge c_2 N_k d_k w_k^2$), polynomial hub decay $O(N_k^{-\gamma})$ ($\gamma > \beta / 2$)
and active four-cycle decay $N_{\mathrm{sq}} = o(N_k^{2\beta + 2})$ jointly imply all five
fourth-moment, Lyapunov third-moment, degree, two-path hub, and four-cycle regularity hypotheses. -/
theorem lemma1_sparse_graph_conditions
    {S : ℕ} {N : ℕ → ℕ} (hN_top : Tendsto N atTop atTop) (hN1 : ∀ k, 1 ≤ N k)
    {β γ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hγ : β / 2 < γ)
    {d w : ℕ → ℝ} {c_d C_d C_deg C_w c_2 C_hub : ℝ}
    (hc_d : 0 < c_d) (hC_d : 0 < C_d) (hC_deg : 0 < C_deg) (hC_w : 0 < C_w) (hc_2 : 0 < c_2)
    (hd_low : ∀ k, c_d * (N k : ℝ) ^ β ≤ d k)
    (hd_high : ∀ k, d k ≤ C_d * (N k : ℝ) ^ β)
    (hw_pos : ∀ k, 0 < w k)
    (W : (k : ℕ) → Fin S → Matrix (Fin (N k)) (Fin (N k)) ℝ)
    (hW_symm : ∀ k s, (W k s).IsSymm)
    (hW_nonneg : ∀ k s i j, 0 ≤ W k s i j)
    (hW3_pos : ∀ k s, 0 < graphCenteredWeight3 (W k s) (W k s))
    (hDeg : ∀ k s (i : Fin (N k)), (#{j : Fin (N k) | W k s i j ≠ 0} : ℝ) ≤ C_deg * d k)
    (hWeight : ∀ k s (i j : Fin (N k)), W k s i j ≤ C_w * w k)
    (hFrob : ∀ k s, c_2 * (N k : ℝ) * d k * (w k) ^ 2 ≤ graphWeightSum2 (W k s) (W k s))
    (hCond1' : ∀ k s, graphMaxHubRatio (W k s) ≤ C_hub * (N k : ℝ) ^ (-γ))
    (hCond2' : ∀ b : ℕ → Fin S → ℝ,
      (∀ s : Fin S, ∃ C_b : ℝ, 0 < C_b ∧ ∀ k,
        |b k s| ≤ C_b / √(graphWeightSum2 (W k s) (W k s))) →
      Tendsto (fun k ↦
        (graphFourCycleCount (graphAggregatedMatrix (b k) (W k)) : ℝ) /
          (N k : ℝ) ^ (2 * β + 2)) atTop (𝓝 0)) :
    (∀ s : Fin S, ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ k,
        graphEdgeFourthMomentSum (W k s) ≤
          C₁ * (graphWeightSum2 (W k s) (W k s)) ^ 2 / (N k : ℝ)) ∧
      (∀ s : Fin S,
        Tendsto (fun k ↦ graphLyapunovThirdMomentRatio (W k s)) atTop (𝓝 0)) ∧
      (∀ s : Fin S,
        Tendsto (fun k ↦ graphMaxDegreeRatio (W k s)) atTop (𝓝 0)) ∧
      (∀ b : ℕ → Fin S → ℝ,
        (∀ s : Fin S, ∃ C_b : ℝ, 0 < C_b ∧ ∀ k,
          |b k s| ≤ C_b / √(graphWeightSum2 (W k s) (W k s))) →
        Tendsto (fun k ↦ graphTwoPathHubSum (graphAggregatedMatrix (b k) (W k)) (W k))
          atTop (𝓝 0)) ∧
      (∀ b : ℕ → Fin S → ℝ,
        (∀ s : Fin S, ∃ C_b : ℝ, 0 < C_b ∧ ∀ k,
          |b k s| ≤ C_b / √(graphWeightSum2 (W k s) (W k s))) →
        Tendsto (fun k ↦ graphFourCycleSum (graphAggregatedMatrix (b k) (W k)))
          atTop (𝓝 0)) := by
  have hNk_pos : ∀ k, 0 < (N k : ℝ) := fun k ↦ Nat.cast_pos.mpr (hN1 k)
  have hd_pos : ∀ k, 0 < d k := fun k ↦
    lt_of_lt_of_le (mul_pos hc_d (Real.rpow_pos_of_pos (hNk_pos k) β)) (hd_low k)
  have hrow_info : ∀ k s (i : Fin (N k)),
      graphRowSum (W k s) i ≤ (C_deg * C_w) * d k * w k ∧
        (∑ j : Fin (N k), (W k s i j) ^ 2) ≤ (C_deg * C_w ^ 2) * d k * (w k) ^ 2 := fun k s i ↦ by
    obtain ⟨h1, h2⟩ := row_sum_and_sq_le_of_deg_and_weight (hW_nonneg k s)
      (mul_nonneg hC_w.le (hw_pos k).le) (hDeg k s) (hWeight k s) i
    exact ⟨by linarith, h2.trans (le_of_eq (by ring))⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s
    refine ⟨C_deg ^ 2 * C_w ^ 4 / c_2 ^ 2, by positivity, fun k ↦ ?_⟩
    have h4 := graphEdgeFourthMomentSum_le_of_row_sum_sq_le fun i ↦ (hrow_info k s i).2
    have hfrob_sq := pow_le_pow_left₀
      (by have := hNk_pos k; have := hd_pos k; have := hw_pos k; positivity) (hFrob k s) 2
    have hrew : (N k : ℝ) * ((C_deg * C_w ^ 2) * d k * (w k) ^ 2) ^ 2 =
        (C_deg ^ 2 * C_w ^ 4 / c_2 ^ 2) *
          (c_2 * (N k : ℝ) * d k * (w k) ^ 2) ^ 2 / (N k : ℝ) := by
      field_simp [(hNk_pos k).ne', hc_2.ne']
    exact h4.trans ((le_of_eq hrew).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hfrob_sq (by positivity)) (hNk_pos k).le))
  · intro s
    have hup : Tendsto (fun k ↦ C_hub * (N k : ℝ) ^ (-γ)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds (x := C_hub).mul
        (tendsto_nat_rpow_neg_of_pos hN_top (by linarith : 0 < γ))
    exact tendsto_graphLyapunovThirdMomentRatio_of_tendsto_graphMaxHubRatio hN_top
      (fun k ↦ hW3_pos k s) (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
        (Eventually.of_forall fun k ↦ graphMaxHubRatio_nonneg (W k s))
        (Eventually.of_forall fun k ↦ hCond1' k s))
  · intro s
    have hup : Tendsto (fun k ↦ C_d * (N k : ℝ) ^ (-(1 - β))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds (x := C_d).mul
        (tendsto_nat_rpow_neg_of_pos hN_top (sub_pos.mpr hβ1))
    have hdN_lim : Tendsto (fun k ↦ d k / (N k : ℝ)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
        (Eventually.of_forall fun k ↦ div_nonneg (hd_pos k).le (hNk_pos k).le)
        (Eventually.of_forall fun k ↦ ?_)
      refine (div_le_div_of_nonneg_right (hd_high k) (hNk_pos k).le).trans (le_of_eq ?_)
      rw [mul_div_assoc, div_eq_mul_inv, ← Real.rpow_neg_one (N k : ℝ),
        ← Real.rpow_add (hNk_pos k)]
      congr 2; ring
    refine tendsto_graphMaxDegreeRatio_of_sparse_bounds (C₁ := C_deg * C_w) (by positivity) hc_2
      hd_pos hw_pos (fun k ↦ by exact_mod_cast hN1 k) (fun k ↦ ?_) (fun k ↦ hFrob k s) hdN_lim
    rw [graphMaxAbsRowSum_le_iff _ (by have := hd_pos k; have := hw_pos k; positivity)]
    intro i
    have hrow_nn : 0 ≤ graphRowSum (W k s) i := by
      rw [graphRowSum_apply]; exact Finset.sum_nonneg fun j _ ↦ hW_nonneg k s i j
    rw [abs_of_nonneg hrow_nn]
    exact (hrow_info k s i).1
  · intro b hb
    let cb : Fin S → ℝ := fun s ↦ (hb s).choose
    have hcb_pos : ∀ s : Fin S, 0 < cb s := fun s ↦ (hb s).choose_spec.1
    have hcb_le : ∀ (s : Fin S) k, |b k s| ≤ cb s / √(graphWeightSum2 (W k s) (W k s)) :=
      fun s k ↦ (hb s).choose_spec.2 k
    let B_sum : ℝ := ∑ s : Fin S, cb s
    let K₄ : ℝ := (B_sum * C_deg * C_w / √c_2) ^ 2 * C_d * ((S : ℝ) * C_hub) ^ 2
    refine tendsto_graphTwoPathHubSum_of_sparse_bounds ?_
    have hup : Tendsto (fun k ↦ K₄ * (N k : ℝ) ^ (-(2 * γ - β))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds (x := K₄).mul
        (tendsto_nat_rpow_neg_of_pos hN_top (by linarith : 0 < 2 * γ - β))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun _ ↦ mul_nonneg
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (sq_nonneg _))
      (Eventually.of_forall fun k ↦ ?_)
    let W_agg := graphAggregatedMatrix (b k) (W k)
    have hcol_le (l : Fin (N k)) : (∑ i : Fin (N k), |W_agg i l|) ≤
        (B_sum * C_deg * C_w / √c_2) * √(d k) / √(N k : ℝ) := by
      have hpt (i : Fin (N k)) : |W_agg i l| ≤ ∑ s : Fin S, |b k s| * W k s l i := by
        rw [show W_agg i l = ∑ s : Fin S, b k s * W k s i l from
          graphAggregatedMatrix_apply (b k) (W k) i l]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (hW_nonneg k s i l), (hW_symm k s).apply l i]
      refine (Finset.sum_le_sum fun i _ ↦ hpt i).trans ?_
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      have hs_bound (s : Fin S) : |b k s| * ∑ i : Fin (N k), W k s l i ≤
          cb s * (C_deg * C_w / √c_2 * √(d k) / √(N k : ℝ)) := by
        have hdk := hd_pos k; have hwk := hw_pos k; have hNk := hNk_pos k
        have hb_le := abs_b_le_div_sqrt_frob (hcb_pos s) hc_2 hNk hdk hwk
          (hcb_le s k) (hFrob k s)
        have hrow := (hrow_info k s l).1; rw [graphRowSum_apply] at hrow
        have hm := mul_le_mul hb_le hrow (Finset.sum_nonneg fun i _ ↦ hW_nonneg k s l i)
          (div_nonneg (hcb_pos s).le (by positivity))
        refine hm.trans (le_of_eq ?_)
        have hsd : √(d k) * √(d k) = d k := Real.mul_self_sqrt hdk.le
        have hsc2 := (Real.sqrt_pos.mpr hc_2).ne'
        have hsN := (Real.sqrt_pos.mpr hNk).ne'
        have hsd0 := (Real.sqrt_pos.mpr hdk).ne'
        calc
          cb s / (√c_2 * √(N k : ℝ) * √(d k) * w k) * (C_deg * C_w * d k * w k) =
              cb s / (√c_2 * √(N k : ℝ) * √(d k) * w k) *
                (C_deg * C_w * (√(d k) * √(d k)) * w k) := by rw [hsd]
          _ = cb s * (C_deg * C_w / √c_2 * √(d k) / √(N k : ℝ)) := by
            field_simp [hsc2, hsN, hsd0, hwk.ne']
      refine (Finset.sum_le_sum fun s _ ↦ hs_bound s).trans (le_of_eq ?_)
      rw [← Finset.sum_mul]; dsimp [B_sum]; ring
    have hpath_le : (∑ l : Fin (N k), ∑ i : Fin (N k), ∑ j ∈ Finset.univ.erase i,
          |W_agg i l * W_agg j l|) ≤
        (B_sum * C_deg * C_w / √c_2) ^ 2 * C_d * (N k : ℝ) ^ β := by
      have hl_le (l : Fin (N k)) :
          (∑ i : Fin (N k), ∑ j ∈ Finset.univ.erase i, |W_agg i l * W_agg j l|) ≤
            (B_sum * C_deg * C_w / √c_2) ^ 2 * d k / (N k : ℝ) := by
        have herase (i : Fin (N k)) :
            (∑ j ∈ Finset.univ.erase i, |W_agg i l * W_agg j l|) ≤
              ∑ j : Fin (N k), |W_agg i l| * |W_agg j l| := by
          simp_rw [abs_mul]; exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
        have hsq_col : (∑ i : Fin (N k), ∑ j : Fin (N k), |W_agg i l| * |W_agg j l|) =
            (∑ i : Fin (N k), |W_agg i l|) ^ 2 := by
          rw [sq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
        refine ((Finset.sum_le_sum fun i _ ↦ herase i).trans (le_of_eq hsq_col)).trans ?_
        refine (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          (hcol_le l) 2).trans (le_of_eq ?_)
        rw [div_pow, mul_pow, Real.sq_sqrt (hd_pos k).le, Real.sq_sqrt (hNk_pos k).le]
      have hsum_l := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) ↦ hl_le l
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ (hNk_pos k).ne'] at hsum_l
      exact hsum_l.trans ((mul_le_mul_of_nonneg_left (hd_high k) (by positivity)).trans
        (le_of_eq (by ring)))
    have hhub_sq : (∑ s : Fin S, graphMaxHubRatio (W k s)) ^ 2 ≤
        ((S : ℝ) * C_hub) ^ 2 * (N k : ℝ) ^ (-2 * γ) := by
      have hsum_h : (∑ s : Fin S, graphMaxHubRatio (W k s)) ≤
          (S : ℝ) * C_hub * (N k : ℝ) ^ (-γ) := by
        simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_assoc] using Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) ↦ hCond1' k s
      refine (pow_le_pow_left₀ (Finset.sum_nonneg fun s _ ↦ graphMaxHubRatio_nonneg (W k s))
        hsum_h 2).trans (le_of_eq ?_)
      rw [mul_pow, ← Real.rpow_natCast ((N k : ℝ) ^ (-γ)) 2, ← Real.rpow_mul (hNk_pos k).le]
      congr 2; ring
    refine (mul_le_mul hpath_le hhub_sq (sq_nonneg _) (by positivity)).trans (le_of_eq ?_)
    have hrpow : (N k : ℝ) ^ β * (N k : ℝ) ^ (-2 * γ) = (N k : ℝ) ^ (-(2 * γ - β)) := by
      rw [← Real.rpow_add (hNk_pos k)]; congr 1; ring
    dsimp [K₄]
    calc
      (B_sum * C_deg * C_w / √c_2) ^ 2 * C_d * (N k : ℝ) ^ β *
          (((S : ℝ) * C_hub) ^ 2 * (N k : ℝ) ^ (-2 * γ)) =
        ((B_sum * C_deg * C_w / √c_2) ^ 2 * C_d * ((S : ℝ) * C_hub) ^ 2) *
          ((N k : ℝ) ^ β * (N k : ℝ) ^ (-2 * γ)) := by ring
      _ = _ := by rw [hrpow]
  · intro b hb
    let cb : Fin S → ℝ := fun s ↦ (hb s).choose
    have hcb_pos : ∀ s : Fin S, 0 < cb s := fun s ↦ (hb s).choose_spec.1
    have hcb_le : ∀ (s : Fin S) k, |b k s| ≤ cb s / √(graphWeightSum2 (W k s) (W k s)) :=
      fun s k ↦ (hb s).choose_spec.2 k
    let B_sum : ℝ := ∑ s : Fin S, cb s
    have hB_nn : 0 ≤ B_sum := Finset.sum_nonneg fun s _ ↦ (hcb_pos s).le
    let M_edge : ℕ → ℝ := fun k ↦ (B_sum * C_w / √c_2) / (√(N k : ℝ) * √(d k))
    have hM_nn : ∀ k, 0 ≤ M_edge k := fun k ↦ by
      have := hNk_pos k; have := hd_pos k; dsimp [M_edge]; positivity
    have hedge : ∀ k (i j : Fin (N k)),
        |graphAggregatedMatrix (b k) (W k) i j| ≤ M_edge k := fun k i j ↦ by
      rw [graphAggregatedMatrix_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hs (s : Fin S) : |b k s * W k s i j| ≤
          cb s * (C_w / √c_2 / (√(N k : ℝ) * √(d k))) := by
        have hdk := hd_pos k; have hwk := hw_pos k; have hNk := hNk_pos k
        have hb_le := abs_b_le_div_sqrt_frob (hcb_pos s) hc_2 hNk hdk hwk
          (hcb_le s k) (hFrob k s)
        rw [abs_mul, abs_of_nonneg (hW_nonneg k s i j)]
        refine (mul_le_mul hb_le (hWeight k s i j) (hW_nonneg k s i j)
          (div_nonneg (hcb_pos s).le (by positivity))).trans (le_of_eq ?_)
        have hsc2 := (Real.sqrt_pos.mpr hc_2).ne'
        have hsN := (Real.sqrt_pos.mpr hNk).ne'
        have hsd0 := (Real.sqrt_pos.mpr hdk).ne'
        field_simp [hsc2, hsN, hsd0, hwk.ne']
      refine (Finset.sum_le_sum fun s _ ↦ hs s).trans (le_of_eq ?_)
      rw [← Finset.sum_mul]; dsimp [B_sum, M_edge]; ring
    refine tendsto_graphFourCycleSum_of_sparse_bounds hM_nn hedge ?_
    let K₅ : ℝ := (B_sum * C_w / √c_2) ^ 4 / c_d ^ 2
    have hup : Tendsto (fun k ↦ K₅ *
        ((graphFourCycleCount (graphAggregatedMatrix (b k) (W k)) : ℝ) /
          (N k : ℝ) ^ (2 * β + 2))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds (x := K₅).mul (hCond2' b hb)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun k ↦ by positivity) (Eventually.of_forall fun k ↦ ?_)
    have hM4_le : (M_edge k) ^ 4 ≤ K₅ / (N k : ℝ) ^ (2 * β + 2) := by
      have hNk := hNk_pos k; have hdk := hd_pos k
      have hdenom_eq : (√(N k : ℝ) * √(d k)) ^ 4 = (N k : ℝ) ^ 2 * (d k) ^ 2 := by
        calc
          (√(N k : ℝ) * √(d k)) ^ 4 = ((√(N k : ℝ)) ^ 2 * (√(d k)) ^ 2) ^ 2 := by ring
          _ = ((N k : ℝ) * d k) ^ 2 := by rw [Real.sq_sqrt hNk.le, Real.sq_sqrt hdk.le]
          _ = (N k : ℝ) ^ 2 * (d k) ^ 2 := mul_pow _ _ 2
      have hdenom_ge : c_d ^ 2 * (N k : ℝ) ^ (2 * β + 2) ≤ (N k : ℝ) ^ 2 * (d k) ^ 2 := by
        have hd2 : c_d ^ 2 * ((N k : ℝ) ^ β) ^ 2 ≤ (d k) ^ 2 :=
          (mul_pow _ _ 2).symm.le.trans (pow_le_pow_left₀
            (mul_nonneg hc_d.le (Real.rpow_nonneg hNk.le β)) (hd_low k) 2)
        have hrpow : (N k : ℝ) ^ (2 * β + 2) = (N k : ℝ) ^ 2 * ((N k : ℝ) ^ β) ^ 2 := by
          rw [Real.rpow_add hNk, Real.rpow_ofNat, ← Real.rpow_natCast ((N k : ℝ) ^ β) 2,
            ← Real.rpow_mul hNk.le]; ring
        rw [hrpow]
        exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hd2 (sq_nonneg _))
      dsimp only [M_edge, K₅]
      rw [div_pow, hdenom_eq, div_div]
      exact div_le_div_of_nonneg_left (by positivity)
        (mul_pos (sq_pos_of_pos hc_d) (Real.rpow_pos_of_pos hNk _)) hdenom_ge
    exact (mul_le_mul_of_nonneg_left hM4_le (Nat.cast_nonneg _)).trans (le_of_eq (by ring))

/-- **End-to-end sparse similarity-graph $\chi^2_{2S}$ permutation limit**: under bounded-degree
sparse-graph assumptions, positive definiteness, uniform view correlation non-collinearity,
polynomial hub decay, and $o(N_k^{2\beta + 2})$ four-cycle decay, `matesTestStat` converges in
distribution to `chiSquaredMeasure (2 * S)`. -/
theorem lemma1_sparse_graph_limit_distribution
    {S : ℕ} (hS : 1 ≤ S) {p c_corr : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hc_corr : 0 < c_corr)
    {m n N : ℕ → ℕ} (hmn : ∀ k, m k + n k = N k)
    [∀ k, MeasurableSpace (Equiv.Perm (Fin (N k)))]
    [∀ k, MeasurableSingletonClass (Equiv.Perm (Fin (N k)))]
    (hN_top : Tendsto N atTop atTop)
    (hp_lim : Tendsto (fun k ↦ (m k : ℝ) / (N k : ℝ)) atTop (𝓝 p))
    {β γ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hγ : β / 2 < γ)
    {d w : ℕ → ℝ} {c_d C_d C_deg C_w c_2 C_hub : ℝ}
    (hc_d : 0 < c_d) (hC_d : 0 < C_d) (hC_deg : 0 < C_deg) (hC_w : 0 < C_w) (hc_2 : 0 < c_2)
    (hd_low : ∀ k, c_d * (N k : ℝ) ^ β ≤ d k)
    (hd_high : ∀ k, d k ≤ C_d * (N k : ℝ) ^ β)
    (hw_pos : ∀ k, 0 < w k)
    (W : (k : ℕ) → Fin S → Matrix (Fin (N k)) (Fin (N k)) ℝ)
    (hW_symm : ∀ k s, (W k s).IsSymm) (hW_hollow : ∀ k s, IsHollowMatrix (W k s))
    (hW_nonneg : ∀ k s i j, 0 ≤ W k s i j)
    (hPosW : ∀ k, (multiViewCovW (N k) (m k) (n k) (W k)).PosDef)
    (hPosDiff : ∀ k, (multiViewCovDiff (N k) (m k) (n k) (W k)).PosDef)
    (hCorrW : ∀ k (x : Fin S → ℝ),
      c_corr * (x ⬝ᵥ x) ≤
        x ⬝ᵥ (covToCorrMatrix (multiViewCovW (N k) (m k) (n k) (W k))).mulVec x)
    (hCorrDiff : ∀ k (x : Fin S → ℝ),
      c_corr * (x ⬝ᵥ x) ≤
        x ⬝ᵥ (covToCorrMatrix (multiViewCovDiff (N k) (m k) (n k) (W k))).mulVec x)
    (hDeg : ∀ k s (i : Fin (N k)), (#{j : Fin (N k) | W k s i j ≠ 0} : ℝ) ≤ C_deg * d k)
    (hWeight : ∀ k s (i j : Fin (N k)), W k s i j ≤ C_w * w k)
    (hFrob : ∀ k s, c_2 * (N k : ℝ) * d k * (w k) ^ 2 ≤ graphWeightSum2 (W k s) (W k s))
    (hCond1' : ∀ k s, graphMaxHubRatio (W k s) ≤ C_hub * (N k : ℝ) ^ (-γ))
    (hCond2' : ∀ b : ℕ → Fin S → ℝ,
      (∀ s : Fin S, ∃ C_b : ℝ, 0 < C_b ∧ ∀ k,
        |b k s| ≤ C_b / √(graphWeightSum2 (W k s) (W k s))) →
      Tendsto (fun k ↦
        (graphFourCycleCount (graphAggregatedMatrix (b k) (W k)) : ℝ) /
          (N k : ℝ) ^ (2 * β + 2)) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun k ↦ matesTestStat (N k) (m k) (n k) (W k))
      atTop (id : ℝ → ℝ)
      (fun k ↦ Equiv.Perm.uniformMeasure (Fin (N k)))
      (chiSquaredMeasure (2 * (S : ℝ))) := by
  have hN1 : ∀ k, 1 ≤ N k := fun k ↦ (w2_pos_and_one_le_of_posDef_covW hS (hPosW k)).1
  have hW3_pos : ∀ k s, 0 < graphCenteredWeight3 (W k s) (W k s) :=
    fun k s ↦ w3_pos_of_posDef_covDiff (hN1 k) (hPosDiff k) s
  obtain ⟨hC1, hC2, hC3, hC4, hC5⟩ := lemma1_sparse_graph_conditions hN_top hN1 hβ0 hβ1 hγ hc_d
    hC_d hC_deg hC_w hc_2 hd_low hd_high hw_pos W hW_symm hW_nonneg hW3_pos hDeg hWeight
    hFrob hCond1' hCond2'
  exact theorem4_limit_distribution hS hp0 hp1 hc_corr hmn hN_top hp_lim W hW_symm hW_hollow
    hW_nonneg hPosW hPosDiff hCorrW hCorrDiff hC1 hC2 hC3 hC4 hC5

/-- **Symmetrized $k$-NNG rank-weight Frobenius and entry bounds**: for $k \le N - 1$ and any
dissimilarity matrix `D : Matrix (Fin N) (Fin N) ℝ`, the symmetrized $k$-NNG rank-weight matrix
`rankWeights k (neighborRank D) (kNNGAdjacency k D)` is symmetric and hollow and satisfies
$0 \le W_{ij} \le k$ and $(1 / 12) N k^3 \le W_2(W, W)$. -/
theorem lemma1_rankWeights_kNNG_frob_and_entry {N k : ℕ} (hkN : k ≤ N - 1)
    (D : Matrix (Fin N) (Fin N) ℝ) :
    let W := rankWeights k (neighborRank D) (kNNGAdjacency k D)
    W.IsSymm ∧
      IsHollowMatrix W ∧
      (∀ i j : Fin N, 0 ≤ W i j ∧ W i j ≤ 1 * (k : ℝ)) ∧
      (1 / 12 : ℝ) * (N : ℝ) * (k : ℝ) * (k : ℝ) ^ 2 ≤ graphWeightSum2 W W := by
  intro W
  refine ⟨isSymm_rankWeights k (neighborRank D) (kNNGAdjacency k D),
    isHollowMatrix_rankWeights k (neighborRank D) (isHollowMatrix_kNNGAdjacency k D),
    fun i j ↦ ?_, ?_⟩
  · obtain ⟨h0, hk⟩ := rankWeights_bounds k (neighborRank D) (kNNGAdjacency k D) i j
    exact ⟨h0, by linarith⟩
  · refine (le_of_eq ?_).trans (graphWeightSum2_rankWeights_kNNGAdjacency_ge hkN D)
    ring

/-- End-to-end $\chi^2_4$ permutation convergence of `matesTestStat` on the concrete two-view
($S = 2$) sparse similarity-graph sequence `disjointMatchingViews`. -/
theorem tendsto_matesTestStat_disjointMatchingViews (m n N : ℕ → ℕ)
    (hm : ∀ k, m k = 4 * (k + 2)) (hn : ∀ k, n k = 4 * (k + 2)) (hmn : ∀ k, m k + n k = N k)
    [∀ k, MeasurableSpace (Equiv.Perm (Fin (N k)))]
    [∀ k, MeasurableSingletonClass (Equiv.Perm (Fin (N k)))] :
    TendstoInDistribution (fun k ↦ matesTestStat (N k) (m k) (n k) (disjointMatchingViews (N k) k))
      atTop (id : ℝ → ℝ) (fun k ↦ Equiv.Perm.uniformMeasure (Fin (N k)))
      (chiSquaredMeasure (2 * ((2 : ℕ) : ℝ))) := by
  obtain ⟨⟨_, _, hN, hp⟩, hW, hP, hR, _, h1, h2, h3, h4, h5⟩ :=
    disjointMatchingViews_satisfies_all_conditions m n N hm hn hmn
  exact theorem4_limit_distribution (by decide) (by norm_num) (by norm_num)
    (by norm_num : (0 : ℝ) < 1 / 4) hmn hN hp _ (fun k s ↦ (hW k s).1) (fun k s ↦ (hW k s).2.1)
    (fun k s i j ↦ ((hW k s).2.2.1 i j).1) (fun k ↦ (hP k).1) (fun k ↦ (hP k).2.1)
    (fun k x ↦ (hR k x).1) (fun k x ↦ (hR k x).2) h1 h2 h3 h4 h5

end Lemma1SparseGraphs

end Papers.arxiv_2412_16684

end
