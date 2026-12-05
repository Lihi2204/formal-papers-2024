module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renat Sergazinov, Armeen Taeb, Irina
   Gaynanova, "A spectral method for multi-view subspace learning using the product of
   projections", arXiv:2410.19125 (v1), https://arxiv.org/abs/2410.19125. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19125.Defs
public import Papers.arxiv_2410_19125.GaussianMatrixBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

/-!
# Formal Counterexamples to Literal Source Discrepancies (`arXiv:2410.19125v1`)

Formal standard-Lean-axiom counterexamples refuting the literal compiled statements in
`arXiv:2410.19125v1` that required repairable sign, threshold, variance, tail, or projection
repairs in the main formalization:

1. `theorem_main_literal_refuted` and `thm_subspace_est_literal_refuted_plus`: explicit `2 × 2`
   rational witness refuting the `+ Δ₁ Δ₂` perturbation expressions in `paper_arxiv_R1.tex:228`
   (`theorem:main`) and `paper_arxiv_R1.tex:257` (`thm:subspace_est`).
2. `estJointRank_strict_gt_refuted`: noiseless exact-recovery `2 × 2` witness refuting the
   strict inequality `> 1 - ε₁` in `paper_arxiv_R1.tex:244` (`estJointRankLiteral`).
3. `lemma_gaussian_concentration_var_refuted`: `1 × 1` Gaussian witness refuting variance `τ`
   (versus standard deviation `τ`) in `a:noise` (`paper_arxiv_R1.tex:267`) and
   `lemma:gaussian_concentration` (`supplement1_technical_details_v0_arxiv_R1.tex:147`).
4. `lemma_probab_exp_max_refuted`: `2 × p` rank-`1` witness showing the literal
   `1 - O(exp(-max n p))` tail probability bound in `lemma:probab`
   (`supplement1_technical_details_v0_arxiv_R1.tex:159`) and `thm:probabilistic`
   (`paper_arxiv_R1.tex:276`) fails for `p > n`.
5. `thm_subspace_est_multiview_indiv_literal_refuted` and
   `thm_subspace_est_multiview_joint_literal_refuted`: `K = 3` witnesses refuting the
   `P_𝒥` (vs `P_{𝒥ᗮ}`) typo and missing outer permutation sum in `thm:subspace_est_multiview`
   (`supplement1_technical_details_v0_arxiv_R1.tex:385-392`).

## Main declarations

* `Papers.«arxiv-2410.19125».theorem_main_literal_refuted`
* `Papers.«arxiv-2410.19125».thm_subspace_est_literal_refuted_plus`
* `Papers.«arxiv-2410.19125».estJointRank_strict_gt_refuted`
* `Papers.«arxiv-2410.19125».lemma_gaussian_concentration_var_refuted`
* `Papers.«arxiv-2410.19125».lemma_probab_exp_max_refuted`
* `Papers.«arxiv-2410.19125».thm_subspace_est_multiview_indiv_literal_refuted`
* `Papers.«arxiv-2410.19125».thm_subspace_est_multiview_joint_literal_refuted`

## Source correspondence

* `paper_arxiv_R1.tex` (lines 228, 230–239, 244, 255–260,
  267, 276–290).
* `supplement1_technical_details_v0_arxiv_R1.tex` (lines 147–168,
  385–392).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2410_19125

section PrivateHelpers

private lemma mul_toEuclideanLin_eq {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

private lemma toEuclideanLin_ofLp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (A.toEuclideanLin x).ofLp i = (A *ᵥ x.ofLp) i := rfl

private def colVecMatrix {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ u.ofLp i

private lemma colVecMatrix_isOrthonormalCols {n : ℕ} {u : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) : (colVecMatrix u).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
  have hsq : ∑ k : Fin n, u.ofLp k * u.ofLp k = 1 := by
    have hnorm := congrArg (· ^ 2) hu
    rw [one_pow, EuclideanSpace.norm_sq_eq] at hnorm
    simpa [Real.norm_eq_abs, sq] using hnorm
  simpa [colVecMatrix, Matrix.mul_apply] using hsq

private lemma range_colVecMatrix {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    LinearMap.range (colVecMatrix u).toEuclideanLin = Submodule.span ℝ {u} := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, rfl⟩
    have hy : (colVecMatrix u).toEuclideanLin y = y.ofLp 0 • u := by
      ext i; simp [colVecMatrix, toEuclideanLin_ofLp, Matrix.mulVec, dotProduct, mul_comm]
    rw [hy]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))
  · rw [Submodule.span_le]; rintro _ rfl
    refine ⟨EuclideanSpace.single 0 (1 : ℝ), ?_⟩
    ext i; simp [colVecMatrix, toEuclideanLin_ofLp, Matrix.mulVec, dotProduct]

private lemma orthProj_span_singleton {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) :
    orthProj (Submodule.span ℝ {u}) = colVecMatrix u * (colVecMatrix u)ᵀ :=
  orthProj_eq_mul_transpose_of_range (colVecMatrix_isOrthonormalCols hu)
    (range_colVecMatrix (fun h0 ↦ by simp [h0] at hu))

private lemma orthProj_span_singleton_apply {n : ℕ} {u : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) (i j : Fin n) :
    orthProj (Submodule.span ℝ {u}) i j = u.ofLp i * u.ofLp j := by
  rw [orthProj_span_singleton hu]; simp [colVecMatrix, Matrix.mul_apply]

private lemma isTwoViewDecomp_self_bot {n : ℕ}
    (C : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : IsTwoViewDecomp C C C ⊥ ⊥ ⊥ ⊥ := by
  rw [isTwoViewDecomp_def]
  refine ⟨by simp, by simp, by simp [Submodule.isOrtho_bot_right],
    by simp [Submodule.isOrtho_bot_right], by simp, by simp, by simp, by simp, by simp,
    by simp, by rw [Submodule.maxPrincipalAngle_self]; positivity⟩

private lemma spectralNorm_fin_one (A : Matrix (Fin 1) (Fin 1) ℝ) :
    Matrix.spectralNorm A = |A 0 0| := by
  have hdiag : A = Matrix.diagonal (fun _ : Fin 1 ↦ A 0 0) := by
    ext i j; fin_cases i; fin_cases j; simp
  open scoped Matrix.Norms.L2Operator in
  calc Matrix.spectralNorm A
      = ‖Matrix.diagonal (fun _ : Fin 1 ↦ A 0 0)‖ := by rw [← hdiag]; rfl
    _ = ‖(fun _ : Fin 1 ↦ A 0 0)‖ := Matrix.l2_opNorm_diagonal _
    _ = |A 0 0| := by simp [Pi.norm_def]

private lemma abs_entry_le_spectralNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) : |A i j| ≤ Matrix.spectralNorm A := by
  classical
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j (1 : ℝ)
  have hcoord : |A i j| = ‖(A.toEuclideanLin e).ofLp i‖ := by
    simp [e, toEuclideanLin_ofLp, Matrix.mulVec, dotProduct, Real.norm_eq_abs]
  calc |A i j| = ‖(A.toEuclideanLin e).ofLp i‖ := hcoord
    _ ≤ ‖A.toEuclideanLin e‖ := PiLp.norm_apply_le _ i
    _ ≤ Matrix.spectralNorm A * ‖e‖ := Matrix.norm_toEuclideanLin_le_spectralNorm A e
    _ = Matrix.spectralNorm A := by simp [e]

private lemma singularValue_rank_one_factor {m p : ℕ} {U : Matrix (Fin m) (Fin 1) ℝ}
    {V : Matrix (Fin p) (Fin 1) ℝ} (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols)
    (c : ℝ) :
    (U * (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * Vᵀ).singularValue 0 = |c| ∧
      (∀ k : ℕ, 1 ≤ k →
        (U * (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * Vᵀ).singularValue k = 0) ∧
      (c ≠ 0 → (U * (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * Vᵀ).rank = 1) := by
  let D : Matrix (Fin 1) (Fin 1) ℝ := c • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have h0 : (U * D * Vᵀ).singularValue 0 = |c| := by
    rw [hV.singularValue_mul_transpose_right, hU.singularValue_mul_left,
      Matrix.singularValue_zero_eq_spectralNorm, spectralNorm_fin_one]; simp [D]
  have hr_le : (U * D * Vᵀ).rank ≤ 1 :=
    (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_mul_le_right U D).trans (by simpa using Matrix.rank_le_width D))
  refine ⟨h0, fun k hk ↦ Matrix.singularValue_eq_zero_of_rank_le (hr_le.trans hk),
    fun hc ↦ le_antisymm hr_le (Nat.succ_le_of_lt <|
      (Matrix.singularValue_pos_iff (U * D * Vᵀ) 0).mp (by rw [h0]; exact abs_pos.mpr hc))⟩

private lemma norm_single_fin {n : ℕ} (i : Fin n) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp

private lemma single_ne_zero {n : ℕ} (i : Fin n) :
    EuclideanSpace.single i (1 : ℝ) ≠ 0 := by
  intro h; have hn := norm_single_fin i; rw [h, norm_zero] at hn; exact zero_ne_one hn

private lemma isOrtho_span_single {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Submodule.span ℝ {EuclideanSpace.single i (1 : ℝ)} ⟂
      Submodule.span ℝ {EuclideanSpace.single j (1 : ℝ)} := by
  rw [Submodule.isOrtho_iff_inner_eq]; intro x hx y hy
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
  simp [inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left, hij]

private lemma norm_vec_two (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    ‖WithLp.toLp 2 ![a, b]‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simpa [Real.norm_eq_abs, sq_abs] using h

private lemma continuous_spectralNorm (d₁ d₂ : ℕ) :
    Continuous (Matrix.spectralNorm : Matrix (Fin d₁) (Fin d₂) ℝ → ℝ) := by
  let φ : Matrix (Fin d₁) (Fin d₂) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin d₂) →L[ℝ] EuclideanSpace ℝ (Fin d₁)) :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
  change Continuous fun A : Matrix (Fin d₁) (Fin d₂) ℝ ↦ ‖φ A‖
  exact continuous_norm.comp (LinearMap.continuous_of_finiteDimensional φ)

private lemma list_ofFn_fin3_prod {n : ℕ} (f : Fin 3 → Matrix (Fin n) (Fin n) ℝ) :
    (List.ofFn f).prod = f 0 * f 1 * f 2 := by
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero,
    List.prod_cons, List.prod_cons, List.prod_cons, List.prod_nil, Matrix.mul_one,
    Matrix.mul_assoc]
  rfl

end PrivateHelpers

section TwoViewPerturbationErrata

private lemma twoView_witness_setup
    (X : Matrix (Fin 2) (Fin 1) ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin 2))
    (hX : X = Matrix.of fun i _ ↦ if i = 0 then 1 else 0)
    (hu₁ : u₁ = WithLp.toLp 2 ![24 / 25, 7 / 25])
    (hu₂ : u₂ = WithLp.toLp 2 ![24 / 25, -7 / 25]) :
    IsTwoViewDecomp (colSubspace X) (colSubspace X) (colSubspace X) ⊥ ⊥ ⊥ ⊥ ∧
      0 < X.rank ∧
      Module.finrank ℝ (colSubspace X) = 1 ∧
      (prodProj (orthProj (Submodule.span ℝ {u₁}))
        (orthProj (Submodule.span ℝ {u₂}))).singularValue 0 = 527 / 625 ∧
      (prodProj (orthProj (Submodule.span ℝ {u₁}))
        (orthProj (Submodule.span ℝ {u₂}))).singularValue 1 = 0 ∧
      epsOneLiteral (orthProj (colSubspace X)) (orthProj (colSubspace X))
        (orthProj (Submodule.span ℝ {u₁})) (orthProj (Submodule.span ℝ {u₂})) =
          35427 / 390625 ∧
      epsTwoLiteral (orthProj (colSubspace X)) (orthProj (colSubspace X))
        (orthProj (Submodule.span ℝ {u₁})) (orthProj (Submodule.span ℝ {u₂})) < 1 / 2 := by
  let C₁ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := colSubspace X
  let P₁ := orthProj C₁
  let P₁hat := orthProj (Submodule.span ℝ {u₁})
  let P₂hat := orthProj (Submodule.span ℝ {u₂})
  let Mhat := prodProj P₁hat P₂hat
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hX_eq : X = colVecMatrix e₀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hX, colVecMatrix, e₀]
  have he₀_norm : ‖e₀‖ = 1 := norm_single_fin 0
  have he₀_ne : e₀ ≠ 0 := single_ne_zero 0
  have hC₁_eq : C₁ = Submodule.span ℝ {e₀} := by
    rw [show C₁ = colSubspace X from rfl, colSubspace_def, hX_eq]; exact range_colVecMatrix he₀_ne
  let U₀ := colVecMatrix e₀; let U₁ := colVecMatrix u₁; let U₂ := colVecMatrix u₂
  have hU₀ : U₀.IsOrthonormalCols := colVecMatrix_isOrthonormalCols he₀_norm
  have hu₁_norm : ‖u₁‖ = 1 := hu₁ ▸ norm_vec_two (24 / 25) (7 / 25) (by norm_num)
  have hu₂_norm : ‖u₂‖ = 1 := hu₂ ▸ norm_vec_two (24 / 25) (-7 / 25) (by norm_num)
  have hU₁ : U₁.IsOrthonormalCols := colVecMatrix_isOrthonormalCols hu₁_norm
  have hU₂ : U₂.IsOrthonormalCols := colVecMatrix_isOrthonormalCols hu₂_norm
  have hX_rank : 0 < X.rank := by
    rw [hX_eq, hU₀.rank_eq_card, Fintype.card_fin]; exact Nat.zero_lt_one
  have hC₁_dim : Module.finrank ℝ C₁ = 1 := by rw [hC₁_eq, finrank_span_singleton he₀_ne]
  have hMhat_eq : Mhat = U₁ * ((527 / 625 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * U₂ᵀ := by
    have hU₁₂ : U₁ᵀ * U₂ = (527 / 625 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j
      simp [U₁, U₂, colVecMatrix, hu₁, hu₂, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
      norm_num
    rw [show Mhat = prodProj P₁hat P₂hat from rfl, prodProj_def,
      show P₁hat = orthProj (Submodule.span ℝ {u₁}) from rfl,
      show P₂hat = orthProj (Submodule.span ℝ {u₂}) from rfl,
      orthProj_span_singleton hu₁_norm, orthProj_span_singleton hu₂_norm, Matrix.mul_assoc,
      ← Matrix.mul_assoc U₁ᵀ U₂ U₂ᵀ, hU₁₂, ← Matrix.mul_assoc]
  obtain ⟨hMhat0, hMhat_rest, -⟩ := singularValue_rank_one_factor hU₁ hU₂ (527 / 625)
  rw [← hMhat_eq] at hMhat0 hMhat_rest
  have hP₁_entry : ∀ i j : Fin 2, P₁ i j = if i = 0 ∧ j = 0 then 1 else 0 := fun i j ↦ by
    rw [show P₁ = orthProj (Submodule.span ℝ {e₀}) by rw [← hC₁_eq],
      orthProj_span_singleton_apply he₀_norm]
    fin_cases i <;> fin_cases j <;> simp [e₀]
  have hP₁hat_entry : ∀ i j : Fin 2, P₁hat i j = u₁.ofLp i * u₁.ofLp j :=
    orthProj_span_singleton_apply hu₁_norm
  have hP₂hat_entry : ∀ i j : Fin 2, P₂hat i j = u₂.ofLp i * u₂.ofLp j :=
    orthProj_span_singleton_apply hu₂_norm
  have heps1 : epsOneLiteral P₁ P₁ P₁hat P₂hat = 35427 / 390625 := by
    let Δ₁ := deltaMat P₁ P₁hat; let Δ₂ := deltaMat P₁ P₂hat
    let A := P₁ * (Δ₁ + Δ₂ + Δ₁ * Δ₂) * P₁
    have hA_eq : A = U₀ * ((35427 / 390625 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * U₀ᵀ := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, Δ₁, Δ₂, deltaMat_def, U₀, colVecMatrix, e₀, hu₁, hu₂, Matrix.mul_apply,
          Fin.sum_univ_two, hP₁_entry, hP₁hat_entry, hP₂hat_entry]; norm_num
    rw [epsOneLiteral_def]; change Matrix.spectralNorm A = 35427 / 390625
    rw [hA_eq, ← Matrix.singularValue_zero_eq_spectralNorm]
    simpa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 35427 / 390625)] using
      (singularValue_rank_one_factor hU₀ hU₀ (35427 / 390625)).1
  have heps2 : epsTwoLiteral P₁ P₁ P₁hat P₂hat < 1 / 2 := by
    let Δ₁ := deltaMat P₁ P₁hat; let Δ₂ := deltaMat P₁ P₂hat
    let B := P₁ * Δ₂ + Δ₁ * P₁ + Δ₁ * Δ₂
    have hB_val : ∀ i j : Fin 2, B i j =
        if i = 0 then (if j = 0 then 35427 / 390625 else 121464 / 390625)
        else (if j = 0 then -121464 / 390625 else -25823 / 390625) := fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [B, Δ₁, Δ₂, deltaMat_def, hu₁, hu₂, Matrix.mul_apply, Fin.sum_univ_two,
          hP₁_entry, hP₁hat_entry, hP₂hat_entry] <;> norm_num
    open scoped Matrix.Norms.Frobenius in
    have hFrob_lt : ‖B‖ < 1 / 2 := by
      refine (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Fin.sum_univ_two]
      simp only [Fin.sum_univ_two, hB_val, Fin.isValue]; norm_num
    rw [epsTwoLiteral_def]; exact (Matrix.spectralNorm_le_frobenius_norm B).trans_lt hFrob_lt
  exact ⟨isTwoViewDecomp_self_bot C₁, hX_rank, hC₁_dim,
    by simpa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 527 / 625)] using hMhat0,
    hMhat_rest 1 le_rfl, heps1, heps2⟩

/-- Counterexample to the literal `+ Δ₁ Δ₂` statement of Theorem `theorem:main`
(`paper_arxiv_R1.tex:228,230-239`): for `n = 2`, rank-`1` signal `X = [1; 0]` with
`IsTwoViewDecomp C₁ C₁ C₁ ⊥ ⊥ ⊥ ⊥`, and unit-vector estimates `u₁ = (24/25, 7/25)`,
`u₂ = (24/25, -7/25)`, we have `Mhat.singularValue 0 = 527 / 625` and
`epsOneLiteral = 35427 / 390625`, so `Mhat.singularValue 0 < max (1 - epsOneLiteral) 0`. -/
theorem theorem_main_literal_refuted :
    let X : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let C₁ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := colSubspace X
    let u₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![24 / 25, 7 / 25]
    let u₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![24 / 25, -7 / 25]
    let C₁hat : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {u₁}
    let C₂hat : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {u₂}
    let P₁ := orthProj C₁
    let P₁hat := orthProj C₁hat
    let P₂hat := orthProj C₂hat
    let Mhat := prodProj P₁hat P₂hat
    let ε₁ := epsOneLiteral P₁ P₁ P₁hat P₂hat
    IsTwoViewDecomp C₁ C₁ C₁ ⊥ ⊥ ⊥ ⊥ ∧
      0 < X.rank ∧
      Module.finrank ℝ C₁ = 1 ∧
      Mhat.singularValue 0 = 527 / 625 ∧
      ε₁ = 35427 / 390625 ∧
      Mhat.singularValue 0 < 1 - ε₁ ∧
      ¬ (max (1 - ε₁) 0 ≤ Mhat.singularValue 0) := by
  obtain ⟨hdec, hrank, hdim, hm0, _, heps1, _⟩ := twoView_witness_setup _ _ _ rfl rfl rfl
  refine ⟨hdec, hrank, hdim, hm0, heps1, ?_, ?_⟩ <;> dsimp only <;> rw [hm0, heps1] <;> norm_num

/-- Counterexample to the literal `+ Δ₁ Δ₂` statement of Theorem `thm:subspace_est`
(`paper_arxiv_R1.tex:255-260`): on the same `2 × 2` witness, the literal separation condition
`epsOneLiteral < 1 - τ_max - epsTwoLiteral` holds (`35427 / 390625 < 1 - 0 - ε₂_lit`), yet
both `estJointRankLiteral Mhat ε₁_lit = 0` and `estJointRank Mhat ε₁_lit = 0`, contradicting
`dim Jhat = dim J = 1`. -/
theorem thm_subspace_est_literal_refuted_plus :
    let X : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let C₁ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := colSubspace X
    let u₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![24 / 25, 7 / 25]
    let u₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![24 / 25, -7 / 25]
    let C₁hat : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {u₁}
    let C₂hat : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {u₂}
    let P₁ := orthProj C₁
    let P₁hat := orthProj C₁hat
    let P₂hat := orthProj C₂hat
    let Mhat := prodProj P₁hat P₂hat
    let ε₁ := epsOneLiteral P₁ P₁ P₁hat P₂hat
    let ε₂ := epsTwoLiteral P₁ P₁ P₁hat P₂hat
    let τ_max := Matrix.spectralNorm
      (orthProj (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) * orthProj ⊥)
    IsTwoViewDecomp C₁ C₁ C₁ ⊥ ⊥ ⊥ ⊥ ∧
      0 < X.rank ∧
      ε₁ < 1 - τ_max - ε₂ ∧
      estJointRankLiteral Mhat ε₁ = 0 ∧
      estJointRank Mhat ε₁ = 0 ∧
      Module.finrank ℝ C₁ = 1 ∧
      estJointRankLiteral Mhat ε₁ ≠ Module.finrank ℝ C₁ := by
  obtain ⟨hdec, hrank, hdim, hm0, hm1, heps1, heps2⟩ := twoView_witness_setup _ _ _ rfl rfl rfl
  intro X C₁ u₁ u₂ C₁hat C₂hat P₁ P₁hat P₂hat Mhat ε₁ ε₂ τ_max
  have hτ : τ_max = 0 := by simp [τ_max]
  have h1 : ε₁ = 35427 / 390625 := heps1
  have h2 : ε₂ < 1 / 2 := heps2
  have hsep : ε₁ < 1 - τ_max - ε₂ := by rw [hτ]; linarith
  have hlt_all : ∀ i : Fin 2, Mhat.singularValue i < 1 - ε₁ := fun i ↦ by
    fin_cases i
    · rw [show Mhat.singularValue 0 = 527 / 625 from hm0, h1]; norm_num
    · rw [show Mhat.singularValue 1 = 0 from hm1, h1]; norm_num
  have hlit0 : estJointRankLiteral Mhat ε₁ = 0 := by
    rw [estJointRankLiteral_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun i _ ↦ not_lt.mpr (hlt_all i).le
  have hle0 : estJointRank Mhat ε₁ = 0 := by
    rw [estJointRank_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun i _ ↦ not_le.mpr (hlt_all i)
  refine ⟨hdec, hrank, hsep, hlit0, hle0, hdim, ?_⟩
  rw [hlit0, show Module.finrank ℝ C₁ = 1 from hdim]; exact Nat.zero_ne_one

/-- Counterexample to the strict inequality `> 1 - ε₁` in `estJointRankLiteral`
(`paper_arxiv_R1.tex:244`): under exact noiseless recovery `C₁hat = C₂hat = C₁ = span(e₀)`,
we have `ε₁ = ε₂ = τ_max = 0` (`ε₁ < 1 - τ_max - ε₂`), yet `estJointRankLiteral Mhat 0 = 0 ≠ 1`.
-/
theorem estJointRank_strict_gt_refuted :
    let X : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let C₁ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := colSubspace X
    let P₁ := orthProj C₁
    let Mhat := prodProj P₁ P₁
    let ε₁ := epsOne P₁ P₁ P₁ P₁
    let ε₂ := epsTwo P₁ P₁ P₁ P₁
    let τ_max := Matrix.spectralNorm
      (orthProj (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) * orthProj ⊥)
    IsTwoViewDecomp C₁ C₁ C₁ ⊥ ⊥ ⊥ ⊥ ∧
      0 < X.rank ∧
      ε₁ = 0 ∧
      ε₂ = 0 ∧
      ε₁ < 1 - τ_max - ε₂ ∧
      estJointRankLiteral Mhat ε₁ = 0 ∧
      Module.finrank ℝ C₁ = 1 ∧
      estJointRankLiteral Mhat ε₁ ≠ Module.finrank ℝ C₁ := by
  obtain ⟨hdec, hrank, hdim, -, -, -, -⟩ := twoView_witness_setup _ _ _ rfl rfl rfl
  intro X C₁ P₁ Mhat ε₁ ε₂ τ_max
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hX_eq : X = colVecMatrix e₀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, colVecMatrix, e₀]
  have he₀_norm : ‖e₀‖ = 1 := norm_single_fin 0
  have hU₀ : (colVecMatrix e₀).IsOrthonormalCols := colVecMatrix_isOrthonormalCols he₀_norm
  have hC₁_eq : C₁ = Submodule.span ℝ {e₀} := by
    rw [show C₁ = colSubspace X from rfl, colSubspace_def, hX_eq]
    exact range_colVecMatrix (single_ne_zero 0)
  have hε₁ : ε₁ = 0 := by simp [ε₁, epsOne_def, deltaMat_def]
  have hε₂ : ε₂ = 0 := by simp [ε₂, epsTwo_def, deltaMat_def]
  have hτ : τ_max = 0 := by simp [τ_max]
  have hMhat_eq : Mhat = colVecMatrix e₀ * ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
      (colVecMatrix e₀)ᵀ := by
    rw [show Mhat = prodProj P₁ P₁ from rfl, prodProj_def, show P₁ = orthProj C₁ from rfl,
      orthProj_mul_self, hC₁_eq, orthProj_span_singleton he₀_norm]; simp
  obtain ⟨hsv0, hsv_rest, -⟩ := singularValue_rank_one_factor hU₀ hU₀ 1
  rw [← hMhat_eq] at hsv0 hsv_rest
  have hlit0 : estJointRankLiteral Mhat ε₁ = 0 := by
    rw [estJointRankLiteral_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _; rw [hε₁, sub_zero]
    fin_cases i <;> [rw [hsv0]; rw [hsv_rest 1 le_rfl]] <;> norm_num
  refine ⟨hdec, hrank, hε₁, hε₂, by rw [hε₁, hε₂, hτ]; norm_num, hlit0, hdim, ?_⟩
  rw [hlit0, show Module.finrank ℝ C₁ = 1 from hdim]; exact Nat.zero_ne_one

end TwoViewPerturbationErrata

section GaussianVarianceAndTailErrata

private lemma hasIIDGaussianVarEntries_fin_one (τ : NNReal) :
    HasIIDGaussianVarEntries (gaussianReal 0 τ)
      (fun (x : ℝ) (_ _ : Fin 1) ↦ x) τ := by
  refine (hasIIDGaussianVarEntries_def (gaussianReal 0 τ)
    (fun (x : ℝ) (_ _ : Fin 1) ↦ x) τ).mpr ⟨?_, fun _ _ ↦ HasLaw.id⟩
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets _
  rcases Finset.eq_empty_or_nonempty S with rfl | ⟨p, hp⟩
  · simp
  · rw [Finset.eq_singleton_iff_unique_mem.mpr ⟨hp, fun q _ ↦ Subsingleton.elim q p⟩]; simp

private lemma gaussianReal_Icc_le {τ : NNReal} (hτ : 0 < τ) {a : ℝ} (ha : 0 ≤ a) :
    (gaussianReal 0 τ).real (Set.Icc (-a) a) ≤ 2 * a / Real.sqrt (2 * Real.pi * (τ : ℝ)) := by
  have hreal : (gaussianReal 0 τ).real (Set.Icc (-a) a) =
      ∫ x in Set.Icc (-a) a, gaussianPDFReal 0 τ x := by
    rw [Measure.real_def, gaussianReal_apply_eq_integral 0 hτ.ne' (Set.Icc (-a) a),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun x _ ↦
        gaussianPDFReal_nonneg 0 τ x)]
  have hpdf_le : ∀ x ∈ Set.Icc (-a) a,
      gaussianPDFReal 0 τ x ≤ (Real.sqrt (2 * Real.pi * (τ : ℝ)))⁻¹ := fun x _ ↦ by
    rw [gaussianPDFReal_def]
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  have hint_const : IntegrableOn (fun _ : ℝ ↦ (Real.sqrt (2 * Real.pi * (τ : ℝ)))⁻¹)
      (Set.Icc (-a) a) volume :=
    integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hmono := setIntegral_mono_on (integrable_gaussianPDFReal 0 τ).integrableOn hint_const
    measurableSet_Icc hpdf_le
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith)] at hmono
  calc (gaussianReal 0 τ).real (Set.Icc (-a) a)
      = ∫ x in Set.Icc (-a) a, gaussianPDFReal 0 τ x := hreal
    _ ≤ (a - -a) * (Real.sqrt (2 * Real.pi * (τ : ℝ)))⁻¹ := hmono
    _ = 2 * a / Real.sqrt (2 * Real.pi * (τ : ℝ)) := by ring

/-- Counterexample to the literal variance-`τ` scaling in Assumption `a:noise` and Lemma
`lemma:gaussian_concentration` (`paper_arxiv_R1.tex:267`,
`supplement1_technical_details_v0_arxiv_R1.tex:147`): for every constant `C : ℝ`, choosing a
sufficiently small variance `τ > 0` makes the `1 × 1` i.i.d. `N(0, τ)` matrix satisfy
`ℙ(‖Z‖₂ ≤ C * τ * (√1 + √1)) ≤ 1 - 2 * exp (-max 1 1)`. -/
theorem lemma_gaussian_concentration_var_refuted (C : ℝ) :
    ∃ (τ : ℝ≥0) (μ : Measure ℝ),
      0 < τ ∧
      IsProbabilityMeasure μ ∧
      let Z : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun x _ _ ↦ x
      HasIIDGaussianVarEntries μ Z τ ∧
      μ.real {ω | Matrix.spectralNorm (Z ω) ≤
          C * (τ : ℝ) * (Real.sqrt 1 + Real.sqrt 1)} ≤
        1 - 2 * Real.exp (-(max 1 1 : ℝ)) := by
  let M : ℝ := max C 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  let s : ℝ := 1 / (8 * M)
  have hs_pos : 0 < s := by positivity
  let τ : ℝ≥0 := ⟨s ^ 2, sq_nonneg s⟩
  have hτ_pos : 0 < τ := show (0 : ℝ) < s ^ 2 from sq_pos_of_pos hs_pos
  let μ : Measure ℝ := gaussianReal 0 τ
  let Z : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun x _ _ ↦ x
  refine ⟨τ, μ, hτ_pos, instIsProbabilityMeasureGaussianReal 0 τ,
    hasIIDGaussianVarEntries_fin_one τ, ?_⟩
  let a : ℝ := 2 * M * (τ : ℝ)
  have hsub : {ω : ℝ | Matrix.spectralNorm (Z ω) ≤ C * (τ : ℝ) * (Real.sqrt 1 + Real.sqrt 1)} ⊆
      Set.Icc (-a) a := fun x hx ↦ by
    have hnorm : Matrix.spectralNorm (Z x) = |x| := by simpa [Z] using spectralNorm_fin_one (Z x)
    change Matrix.spectralNorm (Z x) ≤ _ at hx; rw [hnorm] at hx
    have hbound : C * (τ : ℝ) * (Real.sqrt 1 + Real.sqrt 1) ≤ a := by
      rw [Real.sqrt_one]
      calc C * (τ : ℝ) * (1 + 1) = (2 * C) * (τ : ℝ) := by ring
        _ ≤ (2 * M) * (τ : ℝ) := mul_le_mul_of_nonneg_right (by linarith [le_max_left C 1]) τ.2
    exact abs_le.mp (hx.trans hbound)
  have hmeas_le := (measureReal_mono hsub (measure_ne_top μ _)).trans
    (gaussianReal_Icc_le hτ_pos (by positivity : 0 ≤ a))
  have hpi : 2 ≤ Real.sqrt (2 * Real.pi) := Real.le_sqrt_of_sq_le (by linarith [Real.two_le_pi])
  have hcalc : 2 * a / Real.sqrt (2 * Real.pi * (τ : ℝ)) ≤ 1 / 4 := by
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      show Real.sqrt (τ : ℝ) = s from Real.sqrt_sq hs_pos.le]
    have hMs : 4 * M * s = 1 / 2 := by dsimp only [s]; field_simp; norm_num
    have hsimp : 2 * a / (Real.sqrt (2 * Real.pi) * s) = (4 * M * s) / Real.sqrt (2 * Real.pi) := by
      dsimp only [a]; rw [show (τ : ℝ) = s ^ 2 from rfl]; field_simp; ring
    rw [hsimp, hMs, div_le_iff₀ (by positivity)]; linarith
  have hexp_bound : (1 / 4 : ℝ) ≤ 1 - 2 * Real.exp (-(max (1 : ℝ) 1)) := by
    rw [max_self, Real.exp_neg]
    have hinv : (Real.exp 1)⁻¹ < (2.7 : ℝ)⁻¹ :=
      inv_strictAnti₀ (by norm_num) (by linarith [Real.exp_one_gt_d9])
    linarith
  exact hmeas_le.trans (hcalc.trans hexp_bound)

private lemma gaussianPDFReal_Icc_lower {B : ℝ} (hB : 0 ≤ B) :
    0 < gaussianPDFReal 0 1 (B + 2) ∧
      gaussianPDFReal 0 1 (B + 2) ≤ (gaussianReal 0 1).real {x : ℝ | B < |x|} := by
  have hc_pos : 0 < gaussianPDFReal 0 1 (B + 2) :=
    gaussianPDFReal_pos 0 1 (B + 2) one_ne_zero
  have hsub : Set.Icc (B + 1) (B + 2) ⊆ {x : ℝ | B < |x|} := fun x hx ↦ by
    change B < |x|; rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.1]
  have hreal : (gaussianReal 0 1).real (Set.Icc (B + 1) (B + 2)) =
      ∫ x in Set.Icc (B + 1) (B + 2), gaussianPDFReal 0 1 x := by
    rw [Measure.real_def, gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Icc (B + 1) (B + 2)),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun x _ ↦
        gaussianPDFReal_nonneg 0 1 x)]
  have hlow : ∀ x ∈ Set.Icc (B + 1) (B + 2),
      gaussianPDFReal 0 1 (B + 2) ≤ gaussianPDFReal 0 1 x := fun x hx ↦ by
    simp only [gaussianPDFReal_def]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hsq : (x - 0) ^ 2 ≤ ((B + 2) - 0) ^ 2 :=
      pow_le_pow_left₀ (by linarith [hx.1]) (by linarith [hx.2]) 2
    push_cast; linarith
  have hint_const : IntegrableOn (fun _ : ℝ ↦ gaussianPDFReal 0 1 (B + 2))
      (Set.Icc (B + 1) (B + 2)) volume :=
    integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hmono := setIntegral_mono_on hint_const (integrable_gaussianPDFReal 0 1).integrableOn
    measurableSet_Icc hlow
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith), show B + 2 - (B + 1) = 1 by ring, one_mul] at hmono
  exact ⟨hc_pos, hmono.trans (hreal ▸ measureReal_mono hsub (measure_ne_top _ _))⟩

private lemma corner_matrix_props {p : ℕ} (hp : 1 ≤ p) {σ : ℝ} (hσ : 0 < σ) :
    let j0 : Fin p := ⟨0, hp⟩
    let X : Matrix (Fin 2) (Fin p) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = j0 then σ else 0
    let U : Matrix (Fin 2) (Fin 1) ℝ := colVecMatrix (EuclideanSpace.single 0 (1 : ℝ))
    let V : Matrix (Fin p) (Fin 1) ℝ := colVecMatrix (EuclideanSpace.single j0 (1 : ℝ))
    U.IsOrthonormalCols ∧
      V.IsOrthonormalCols ∧
      X.singularValue 0 = σ ∧
      (∀ k : ℕ, 1 ≤ k → X.singularValue k = 0) ∧
      X.rank = 1 ∧
      colProj X = U * Uᵀ ∧
      X * V = σ • U ∧
      Xᵀ * U = σ • V := by
  intro j0 X U V
  have hU : U.IsOrthonormalCols := colVecMatrix_isOrthonormalCols (norm_single_fin 0)
  have hV : V.IsOrthonormalCols := colVecMatrix_isOrthonormalCols (norm_single_fin j0)
  have hX_eq : X = U * (σ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * Vᵀ := by
    ext i j; by_cases hi : i = 0 <;> by_cases hj : j = j0 <;>
      simp [X, U, V, colVecMatrix, Matrix.mul_apply, hi, hj]
  obtain ⟨h0, hk, hr⟩ := singularValue_rank_one_factor hU hV σ
  rw [← hX_eq] at h0 hk hr
  have hrank : X.rank = 1 := hr hσ.ne'
  have hRange_U : LinearMap.range U.toEuclideanLin = colSubspace X := by
    rw [colSubspace_def]
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨y, rfl⟩
      refine ⟨(V * (σ⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ))).toEuclideanLin y, ?_⟩
      rw [← mul_toEuclideanLin_eq, ← Matrix.mul_assoc, hX_eq, Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.mul_assoc Vᵀ V _, Matrix.isOrthonormalCols_iff.mp hV, Matrix.one_mul,
        Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_smul,
        smul_smul, mul_inv_cancel₀ hσ.ne', one_smul, Matrix.mul_one]
    · rw [← Matrix.rank_eq_finrank_range_toEuclideanLin,
        ← Matrix.rank_eq_finrank_range_toEuclideanLin, hrank, hU.rank_eq_card, Fintype.card_fin]
  have hP : colProj X = U * Uᵀ := by
    rw [colProj_def]; exact orthProj_eq_mul_transpose_of_range hU hRange_U
  have hXV : X * V = σ • U := by
    rw [hX_eq, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.isOrthonormalCols_iff.mp hV,
      Matrix.mul_one, Matrix.mul_smul, Matrix.mul_one]
  have hXtU : Xᵀ * U = σ • V := by
    rw [hX_eq, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.isOrthonormalCols_iff.mp hU, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_one]
  exact ⟨hU, hV, by simpa [abs_of_pos hσ] using h0, hk, hrank, hP, hXV, hXtU⟩

private lemma probab_good_event_entry_bound {p : ℕ} {C : ℝ} (hC : 0 < C) (hp : 5000 ≤ p)
    (hpC : 200 * C ≤ (p : ℝ)) (Z : Matrix (Fin 2) (Fin p) ℝ)
    (hZ : Matrix.spectralNorm Z ≤ 24 * (Real.sqrt 2 + Real.sqrt p)) :
    let σ : ℝ := (p : ℝ) ^ 2
    let j0 : Fin p := ⟨0, by omega⟩
    let X : Matrix (Fin 2) (Fin p) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = j0 then σ else 0
    let rhs := C * ((Real.sqrt 2 + Real.sqrt 1) / X.singularValue 0 +
      (Real.sqrt 2 + Real.sqrt p) * (Real.sqrt p + Real.sqrt 1) / X.singularValue 0 ^ 2)
    Matrix.spectralNorm (colProj X - colProj (Matrix.truncatedSVD (X + Z) 1)) ≤ rhs →
      |Z 1 j0| ≤ 8 * C + 4 := by
  intro σ j0 X rhs hΔ
  have hp1 : 1 ≤ p := by omega
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp5000 : (5000 : ℝ) ≤ p := by exact_mod_cast hp
  have hσ_pos : 0 < σ := sq_pos_of_pos hp_pos
  obtain ⟨hU_orth, hV_orth, hX_sv0_eq, hX_sv_rest, hX_rank, hP_eq, hXV, hXtU⟩ :=
    corner_matrix_props hp1 hσ_pos
  let U : Matrix (Fin 2) (Fin 1) ℝ := colVecMatrix (EuclideanSpace.single 0 (1 : ℝ))
  let V : Matrix (Fin p) (Fin 1) ℝ := colVecMatrix (EuclideanSpace.single j0 (1 : ℝ))
  have hsqrt2_le : Real.sqrt 2 ≤ Real.sqrt p :=
    Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 2 ≤ p))
  have hsqrt1_le : (1 : ℝ) ≤ Real.sqrt p :=
    Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast hp1)
  have hsqrt_p_le : Real.sqrt p ≤ p :=
    Real.sqrt_le_iff.mpr ⟨hp_pos.le, by nlinarith only [hp5000]⟩
  have he_le : Matrix.spectralNorm Z ≤ 48 * Real.sqrt p := by linarith
  have he_nn : 0 ≤ Matrix.spectralNorm Z := Matrix.spectralNorm_nonneg Z
  have h2e_lt_σ : 2 * Matrix.spectralNorm Z < σ := by
    dsimp only [σ]; nlinarith only [he_le, hsqrt_p_le, hp5000]
  have hrhs_nn : 0 ≤ rhs := (Matrix.spectralNorm_nonneg _).trans hΔ
  have hrhs_le : rhs ≤ 4 * C / σ := by
    have hsqrt2_le2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hnum1 : Real.sqrt 2 + Real.sqrt 1 ≤ 3 := by rw [Real.sqrt_one]; linarith
    have hnum2 : (Real.sqrt 2 + Real.sqrt p) * (Real.sqrt p + Real.sqrt 1) ≤ σ := by
      rw [Real.sqrt_one]
      have hsq : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp_pos.le
      calc (Real.sqrt 2 + Real.sqrt p) * (Real.sqrt p + 1)
          ≤ (2 * Real.sqrt p) * (2 * Real.sqrt p) :=
            mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
        _ = 4 * (p : ℝ) := by linear_combination 4 * hsq
        _ ≤ σ := by dsimp only [σ]; nlinarith only [hp5000]
    have h1 : (Real.sqrt 2 + Real.sqrt 1) / σ ≤ 3 / σ :=
      div_le_div_of_nonneg_right hnum1 hσ_pos.le
    have h2 : (Real.sqrt 2 + Real.sqrt p) * (Real.sqrt p + Real.sqrt 1) / σ ^ 2 ≤ 1 / σ := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hσ_pos) hσ_pos]; nlinarith only [hnum2, hσ_pos]
    calc rhs = C * ((Real.sqrt 2 + Real.sqrt 1) / σ +
          (Real.sqrt 2 + Real.sqrt p) * (Real.sqrt p + Real.sqrt 1) / σ ^ 2) := by
          dsimp only [rhs]; rw [hX_sv0_eq]
      _ ≤ C * (3 / σ + 1 / σ) := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC.le
      _ = 4 * C / σ := by ring
  have hrhs_lt_half : rhs < 1 / 2 := by
    have h4C : 4 * C < σ / 2 := by dsimp only [σ]; nlinarith only [hp5000, hpC]
    exact hrhs_le.trans_lt ((div_lt_div_of_pos_right h4C hσ_pos).trans_eq (by field_simp))
  let Y := X + Z
  have hY_sv0 : σ / 2 < Y.singularValue 0 := by
    have hw := (abs_sub_le_iff.mp (Matrix.abs_singularValue_sub_le Y X 0)).2
    rw [show Y - X = Z by simp [Y], hX_sv0_eq] at hw; linarith
  have hY_rank : 1 ≤ Y.rank := by
    have hlt := (Matrix.singularValue_pos_iff Y 0).mp (by linarith); omega
  have hs1 : min 1 Y.rank = 1 := min_eq_left hY_rank
  have hY_sv_s : Y.singularValue (min 1 Y.rank) ≤ Matrix.spectralNorm Z := by
    rw [hs1]
    have hw := (abs_sub_le_iff.mp (Matrix.abs_singularValue_sub_le Y X 1)).1
    rwa [show Y - X = Z by simp [Y], hX_sv_rest 1 le_rfl, sub_zero] at hw
  let Uhat := truncatedSVDLeftBasis Y 1; let Vhat := truncatedSVDRightBasis Y 1
  obtain ⟨hUhat_orth, hVhat_orth, hRange_Uhat, hPhat_eq, hUhat_top, hYVhat, hYtUhat⟩ :=
    truncatedSVD_colSubspace_basis Y 1
  obtain ⟨Uhat_perp, hUhp_orth, hUhp_orth_rel, hUhp_sum⟩ :=
    Matrix.exists_isOrthonormalCols_compl hUhat_orth
  obtain ⟨Vhat_perp, hVhp_orth, hVhp_orth_rel, hVhp_sum⟩ :=
    Matrix.exists_isOrthonormalCols_compl hVhat_orth
  have hUhp_YVhat : Uhat_perpᵀ * Y * Vhat = 0 := by
    have h0 : Uhat_perpᵀ * Uhat = 0 := by
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
        congrArg Matrix.transpose hUhp_orth_rel
    rw [Matrix.mul_assoc, hYVhat, ← Matrix.mul_assoc, h0, Matrix.zero_mul]
  have hVhp_YtUhat : Vhat_perpᵀ * Yᵀ * Uhat = 0 := by
    have h0 : Vhat_perpᵀ * Vhat = 0 := by
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
        congrArg Matrix.transpose hVhp_orth_rel
    rw [Matrix.mul_assoc, hYtUhat, ← Matrix.mul_assoc, h0, Matrix.zero_mul]
  let M₂₂ := Uhat_perpᵀ * Y * Vhat_perp
  have hM₂₂_le : Matrix.spectralNorm M₂₂ ≤ Matrix.spectralNorm Z := by
    refine (Matrix.spectralNorm_mul_le _ _).trans <|
      (mul_le_of_le_one_right (Matrix.spectralNorm_nonneg _) hVhp_orth.spectralNorm_le_one).trans ?_
    rw [← Matrix.spectralNorm_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
    refine (Matrix.spectralNorm_le_iff he_nn).mpr fun v ↦ ?_
    rw [mul_toEuclideanLin_eq]
    have hmem : Uhat_perp.toEuclideanLin v ∈ (LinearMap.range Uhat.toEuclideanLin)ᗮ := by
      rintro _ ⟨w, rfl⟩
      have h0 : (Uhatᵀ * Uhat_perp).toEuclideanLin v = 0 := by
        rw [hUhp_orth_rel, map_zero, LinearMap.zero_apply]
      have hadj : ⟪Uhat.toEuclideanLin w, Uhat_perp.toEuclideanLin v⟫_ℝ =
          ⟪w, (Uhatᵀ * Uhat_perp).toEuclideanLin v⟫_ℝ := by
        rw [mul_toEuclideanLin_eq]
        have hconj : Uhatᵀ = Uhatᴴ := by ext a b; simp [Matrix.conjTranspose_apply]
        rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          ← hconj]
      rw [hadj, h0, inner_zero_right]
    exact ((hUhat_top.2.2.2 _ hmem).trans_eq (by rw [hUhp_orth.norm_toEuclideanLin])).trans
      (mul_le_mul_of_nonneg_right hY_sv_s (norm_nonneg v))
  have hVhpV_eq : Vhat_perpᵀ * V =
      σ⁻¹ • (M₂₂ᵀ * (Uhat_perpᵀ * U) - Vhat_perpᵀ * (Zᵀ * U)) := by
    have h1 : Vhat_perpᵀ * (Xᵀ * U) = M₂₂ᵀ * (Uhat_perpᵀ * U) - Vhat_perpᵀ * (Zᵀ * U) := by
      calc Vhat_perpᵀ * (Xᵀ * U)
          = Vhat_perpᵀ * ((Yᵀ - Zᵀ) * U) := by simp [Y]
        _ = Vhat_perpᵀ * Yᵀ * (Uhat * Uhatᵀ + Uhat_perp * Uhat_perpᵀ) * U -
              Vhat_perpᵀ * (Zᵀ * U) := by
            rw [hUhp_sum, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_sub]
            simp only [Matrix.mul_assoc]
        _ = M₂₂ᵀ * (Uhat_perpᵀ * U) - Vhat_perpᵀ * (Zᵀ * U) := by
            rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc (Vhat_perpᵀ * Yᵀ), hVhp_YtUhat,
              Matrix.zero_mul, Matrix.zero_mul, zero_add]
            simp only [M₂₂, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [hXtU, Matrix.mul_smul] at h1
    rw [← h1, smul_smul, inv_mul_cancel₀ hσ_pos.ne', one_smul]
  have hUhpZV_eq : Uhat_perpᵀ * (Z * V) = M₂₂ * (Vhat_perpᵀ * V) - σ • (Uhat_perpᵀ * U) := by
    calc Uhat_perpᵀ * (Z * V)
        = Uhat_perpᵀ * (Y * V) - Uhat_perpᵀ * (X * V) := by
          simp [Y, Matrix.add_mul, Matrix.mul_add]
      _ = Uhat_perpᵀ * Y * (Vhat * Vhatᵀ + Vhat_perp * Vhat_perpᵀ) * V -
            σ • (Uhat_perpᵀ * U) := by
          rw [hVhp_sum, Matrix.mul_one, hXV, Matrix.mul_smul]; simp only [Matrix.mul_assoc]; rfl
      _ = M₂₂ * (Vhat_perpᵀ * V) - σ • (Uhat_perpᵀ * U) := by
          rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc (Uhat_perpᵀ * Y), hUhp_YVhat,
            Matrix.zero_mul, Matrix.zero_mul, zero_add]
          simp only [M₂₂, Matrix.mul_assoc]
  have hfin_eq : Module.finrank ℝ (colSubspace X) =
      Module.finrank ℝ (colSubspace (Matrix.truncatedSVD Y 1)) := by
    rw [colSubspace_def, ← Matrix.rank_eq_finrank_range_toEuclideanLin, hX_rank,
      ← hRange_Uhat, ← Matrix.rank_eq_finrank_range_toEuclideanLin, hUhat_orth.rank_eq_card,
      Fintype.card_fin, hs1]
  have hgap_eq : Matrix.spectralNorm (colProj X - colProj (Matrix.truncatedSVD Y 1)) =
      Matrix.spectralNorm (Uhat_perpᵀ * U) := by
    rw [colProj_def, colProj_def, spectralNorm_orthProj_sub,
      Submodule.projectionGap_eq_directedProjectionGap_of_finrank_eq _ _ hfin_eq,
      Submodule.directedProjectionGap_def]
    have hcomp_eq :
        (colSubspace (Matrix.truncatedSVD Y 1))ᗮ.starProjection ∘L (colSubspace X).starProjection =
          LinearMap.toContinuousLinearMap
            ((Uhat_perp * Uhat_perpᵀ) * (U * Uᵀ)).toEuclideanLin := by
      refine ContinuousLinearMap.ext fun w ↦ ?_
      rw [← toEuclideanCLM_orthProj (colSubspace X),
        ← toEuclideanCLM_orthProj (colSubspace (Matrix.truncatedSVD Y 1))ᗮ]
      change (orthProj (colSubspace (Matrix.truncatedSVD Y 1))ᗮ).toEuclideanLin
          ((orthProj (colSubspace X)).toEuclideanLin w) =
        ((Uhat_perp * Uhat_perpᵀ) * (U * Uᵀ)).toEuclideanLin w
      rw [orthProj_orthogonal, ← colProj_def, ← colProj_def, hPhat_eq, hP_eq,
        (eq_sub_of_add_eq' hUhp_sum).symm, ← mul_toEuclideanLin_eq]
    rw [hcomp_eq, ← Matrix.spectralNorm_def,
      show (Uhat_perp * Uhat_perpᵀ) * (U * Uᵀ) = Uhat_perp * ((Uhat_perpᵀ * U) * Uᵀ) by
        simp only [Matrix.mul_assoc],
      hUhp_orth.spectralNorm_mul_left, hU_orth.spectralNorm_mul_transpose_right]
  have hUhpU_le : Matrix.spectralNorm (Uhat_perpᵀ * U) ≤ rhs := hgap_eq ▸ hΔ
  have hUhpU_le1 : Matrix.spectralNorm (Uhat_perpᵀ * U) ≤ 1 := by
    refine (Matrix.spectralNorm_mul_le _ _).trans ?_
    rw [Matrix.spectralNorm_transpose]
    exact (mul_le_mul hUhp_orth.spectralNorm_le_one hU_orth.spectralNorm_le_one
      (Matrix.spectralNorm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hVhpZtU_le : Matrix.spectralNorm (Vhat_perpᵀ * (Zᵀ * U)) ≤ Matrix.spectralNorm Z := by
    refine (Matrix.spectralNorm_mul_le _ _).trans ?_
    rw [Matrix.spectralNorm_transpose]
    refine (mul_le_of_le_one_left (Matrix.spectralNorm_nonneg _)
      hVhp_orth.spectralNorm_le_one).trans ((Matrix.spectralNorm_mul_le _ _).trans ?_)
    rw [Matrix.spectralNorm_transpose]
    exact mul_le_of_le_one_right he_nn hU_orth.spectralNorm_le_one
  have hVhpV_le : Matrix.spectralNorm (Vhat_perpᵀ * V) ≤ 2 * Matrix.spectralNorm Z / σ := by
    rw [hVhpV_eq, Matrix.spectralNorm_smul, abs_of_nonneg (inv_nonneg.mpr hσ_pos.le)]
    have hsub_le : Matrix.spectralNorm (M₂₂ᵀ * (Uhat_perpᵀ * U) - Vhat_perpᵀ * (Zᵀ * U)) ≤
        Matrix.spectralNorm Z + Matrix.spectralNorm Z := by
      refine (Matrix.spectralNorm_sub_le _ _).trans (add_le_add ?_ hVhpZtU_le)
      refine (Matrix.spectralNorm_mul_le _ _).trans ?_
      rw [Matrix.spectralNorm_transpose]
      exact (mul_le_mul hM₂₂_le hUhpU_le1 (Matrix.spectralNorm_nonneg _) he_nn).trans_eq (mul_one _)
    calc σ⁻¹ * Matrix.spectralNorm (M₂₂ᵀ * (Uhat_perpᵀ * U) - Vhat_perpᵀ * (Zᵀ * U))
        ≤ σ⁻¹ * (Matrix.spectralNorm Z + Matrix.spectralNorm Z) :=
          mul_le_mul_of_nonneg_left hsub_le (inv_nonneg.mpr hσ_pos.le)
      _ = 2 * Matrix.spectralNorm Z / σ := by ring
  have hUhpZV_le : Matrix.spectralNorm (Uhat_perpᵀ * (Z * V)) ≤
      2 * Matrix.spectralNorm Z ^ 2 / σ + σ * rhs := by
    rw [hUhpZV_eq]
    refine (Matrix.spectralNorm_sub_le _ _).trans (add_le_add ?_ ?_)
    · refine (Matrix.spectralNorm_mul_le _ _).trans ?_
      calc Matrix.spectralNorm M₂₂ * Matrix.spectralNorm (Vhat_perpᵀ * V)
          ≤ Matrix.spectralNorm Z * (2 * Matrix.spectralNorm Z / σ) :=
            mul_le_mul hM₂₂_le hVhpV_le (Matrix.spectralNorm_nonneg _) he_nn
        _ = 2 * Matrix.spectralNorm Z ^ 2 / σ := by ring
    · rw [Matrix.spectralNorm_smul, abs_of_pos hσ_pos]
      exact mul_le_mul_of_nonneg_left hUhpU_le hσ_pos.le
  let k₀ : Fin (2 - min 1 Y.rank) := ⟨0, by omega⟩
  let u₀ := Uhat_perp 0 k₀; let u₁ := Uhat_perp 1 k₀
  have hu_sq : u₀ ^ 2 + u₁ ^ 2 = 1 := by
    have h1 := congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hUhp_orth) k₀) k₀
    simpa [u₀, u₁, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, sq] using h1
  have hu₀_le : |u₀| ≤ rhs := by
    have hu₀_eq : u₀ = (Uhat_perpᵀ * U) k₀ 0 := by
      simp [u₀, U, colVecMatrix, Matrix.mul_apply, Matrix.transpose_apply]
    rw [hu₀_eq]; exact (abs_entry_le_spectralNorm (Uhat_perpᵀ * U) k₀ 0).trans hUhpU_le
  have hu₁_ge : (1 / 2 : ℝ) ≤ |u₁| := by
    have hu₀_sq : u₀ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
      sq_abs u₀ ▸ pow_le_pow_left₀ (abs_nonneg _) (hu₀_le.trans hrhs_lt_half.le) 2
    exact (sq_le_sq₀ (by norm_num) (abs_nonneg _)).mp (by rw [sq_abs]; linarith)
  have hZV_entry : (Uhat_perpᵀ * (Z * V)) k₀ 0 = u₀ * Z 0 j0 + u₁ * Z 1 j0 := by
    have hZV0 : ∀ i : Fin 2, (Z * V) i 0 = Z i j0 := fun i ↦ by
      simp [V, colVecMatrix, Matrix.mul_apply]
    simp [u₀, u₁, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hZV0]
  have hlin_comb : |u₀ * Z 0 j0 + u₁ * Z 1 j0| ≤ 2 * Matrix.spectralNorm Z ^ 2 / σ + σ * rhs :=
    hZV_entry ▸ (abs_entry_le_spectralNorm (Uhat_perpᵀ * (Z * V)) k₀ 0).trans hUhpZV_le
  have hZ10_half : (1 / 2 : ℝ) * |Z 1 j0| ≤
      2 * Matrix.spectralNorm Z ^ 2 / σ + σ * rhs + rhs * Matrix.spectralNorm Z := by
    have htri : |u₁ * Z 1 j0| ≤ |u₀ * Z 0 j0 + u₁ * Z 1 j0| + |u₀ * Z 0 j0| := by
      calc |u₁ * Z 1 j0| = |(u₀ * Z 0 j0 + u₁ * Z 1 j0) - u₀ * Z 0 j0| := by ring_nf
        _ ≤ _ := abs_sub _ _
    have h1 : (1 / 2 : ℝ) * |Z 1 j0| ≤ |u₁ * Z 1 j0| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hu₁_ge (abs_nonneg _)
    have h0 : |u₀ * Z 0 j0| ≤ rhs * Matrix.spectralNorm Z := by
      rw [abs_mul]
      exact mul_le_mul hu₀_le (abs_entry_le_spectralNorm Z 0 j0) (abs_nonneg _) hrhs_nn
    linarith
  have htermA : 4 * Matrix.spectralNorm Z ^ 2 / σ ≤ 2 := by
    have he_sq : Matrix.spectralNorm Z ^ 2 ≤ 2304 * p := by
      calc Matrix.spectralNorm Z ^ 2 ≤ (48 * Real.sqrt p) ^ 2 := pow_le_pow_left₀ he_nn he_le 2
        _ = 2304 * (Real.sqrt p ^ 2) := by ring
        _ = 2304 * p := by rw [Real.sq_sqrt hp_pos.le]
    rw [div_le_iff₀ hσ_pos]; dsimp only [σ]; nlinarith only [he_sq, hp5000]
  have htermB : 2 * σ * rhs ≤ 8 * C :=
    (mul_le_mul_of_nonneg_left hrhs_le (by positivity : (0 : ℝ) ≤ 2 * σ)).trans_eq
      (by field_simp; ring)
  have htermC : 2 * rhs * Matrix.spectralNorm Z ≤ 2 := by
    have h1 : 2 * rhs * Matrix.spectralNorm Z ≤ 2 * (4 * C / σ) * (48 * Real.sqrt p) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hrhs_le zero_le_two) he_le he_nn (by positivity)
    have h2 : 2 * (4 * C / σ) * (48 * Real.sqrt p) ≤ 384 * C / p := by
      rw [show 2 * (4 * C / σ) * (48 * Real.sqrt p) = 384 * C * Real.sqrt p / σ by ring,
        div_le_div_iff₀ hσ_pos hp_pos]
      have hmul : 384 * C * Real.sqrt p * p ≤ 384 * C * p * p :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_p_le (by positivity)) hp_pos.le
      calc 384 * C * Real.sqrt p * p ≤ 384 * C * p * p := hmul
        _ = 384 * C * σ := by dsimp only [σ]; ring
    exact h1.trans (h2.trans ((div_le_iff₀ hp_pos).mpr (by linarith)))
  have hmul2 : |Z 1 j0| ≤
      4 * Matrix.spectralNorm Z ^ 2 / σ + 2 * σ * rhs + 2 * rhs * Matrix.spectralNorm Z := by
    have h2 := mul_le_mul_of_nonneg_left hZ10_half zero_le_two
    linarith [show 2 * (1 / 2 * |Z 1 j0|) = |Z 1 j0| by ring,
      show 2 * (2 * Matrix.spectralNorm Z ^ 2 / σ + σ * rhs + rhs * Matrix.spectralNorm Z) =
        4 * Matrix.spectralNorm Z ^ 2 / σ + 2 * σ * rhs + 2 * rhs * Matrix.spectralNorm Z by ring]
  linarith

/-- Counterexample to the literal `1 - O(exp (-max n p))` tail bound in Lemma `lemma:probab`
(`supplement1_technical_details_v0_arxiv_R1.tex:159`) and Theorem `thm:probabilistic`
(`paper_arxiv_R1.tex:276`): for every constant `C > 0` and prefactor `K₀ : ℝ`, choosing
`n = 2`, sufficiently large `p`, and `X = p^2 • E₀₀` gives a rank-`1` signal satisfying
`SignalToNoiseCondition X 1 48` whose `1`-truncated-SVD failure probability strictly exceeds
`K₀ * exp (-max 2 p)`. -/
theorem lemma_probab_exp_max_refuted {C K₀ : ℝ} (hC : 0 < C) :
    ∃ (p : ℕ) (X : Matrix (Fin 2) (Fin p) ℝ),
      1 ≤ p ∧
      X.rank = 1 ∧
      SignalToNoiseCondition X 1 48 ∧
      let μ := TauCeti.Probability.stdGaussianMatrix 2 p
      let Z : Matrix (Fin 2) (Fin p) ℝ → Matrix (Fin 2) (Fin p) ℝ := id
      HasIIDGaussianEntries μ Z 1 ∧
      K₀ * Real.exp (-(max 2 p : ℝ)) <
        μ.real {ω |
          C * ((Real.sqrt 2 + Real.sqrt 1) / X.singularValue 0 +
            (Real.sqrt 2 + Real.sqrt p) * (Real.sqrt p + Real.sqrt 1) /
              X.singularValue 0 ^ 2) <
            Matrix.spectralNorm (colProj X - colProj (Matrix.truncatedSVD (X + Z ω) 1))} ∧
      ¬ (1 - K₀ * Real.exp (-(max 2 p : ℝ)) <
        μ.real {ω |
          Matrix.spectralNorm (colProj X - colProj (Matrix.truncatedSVD (X + Z ω) 1)) ≤
            C * ((Real.sqrt 2 + Real.sqrt 1) / X.singularValue 0 +
              (Real.sqrt 2 + Real.sqrt p) * (Real.sqrt p + Real.sqrt 1) /
                X.singularValue 0 ^ 2)}) := by
  let B : ℝ := 8 * C + 4
  obtain ⟨hc₁_pos, hc₁_le⟩ := gaussianPDFReal_Icc_lower (by positivity : 0 ≤ B)
  let c₁ : ℝ := gaussianPDFReal 0 1 (B + 2)
  let p : ℕ := max 5000 (max (Nat.ceil (200 * C)) (Nat.ceil ((2 + K₀) / c₁) + 1))
  have hp5000 : 5000 ≤ p := le_max_left _ _
  have hp1 : 1 ≤ p := by omega
  have hp2 : 2 ≤ p := by omega
  have hpC : 200 * C ≤ (p : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right _ _)))
  have hpc₁ : (2 + K₀) / c₁ < (p : ℝ) := by
    have h1 : (2 + K₀) / c₁ ≤ Nat.ceil ((2 + K₀) / c₁) := Nat.le_ceil _
    have h2 : (Nat.ceil ((2 + K₀) / c₁) : ℝ) + 1 ≤ (p : ℝ) := by
      exact_mod_cast (le_max_right _ _).trans (le_max_right _ _)
    linarith
  let σ : ℝ := (p : ℝ) ^ 2
  let j0 : Fin p := ⟨0, hp1⟩
  let X : Matrix (Fin 2) (Fin p) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = j0 then σ else 0
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp5000r : (5000 : ℝ) ≤ p := by exact_mod_cast hp5000
  have hσ_pos : 0 < σ := sq_pos_of_pos hp_pos
  obtain ⟨-, -, hX_sv0_eq, -, hX_rank, -, -, -⟩ := corner_matrix_props hp1 hσ_pos
  have hSNR : SignalToNoiseCondition X 1 48 := by
    rw [signalToNoiseCondition_def, hX_rank]
    refine ⟨le_rfl, ?_⟩
    simp only [Nat.sub_self, mul_one, Nat.cast_ofNat]
    rw [show X.singularValue 0 = σ from hX_sv0_eq]
    have hsqrt2 : Real.sqrt 2 ≤ Real.sqrt p := Real.sqrt_le_sqrt (by exact_mod_cast hp2)
    have hsqrtp : Real.sqrt p ≤ p := Real.sqrt_le_iff.mpr ⟨hp_pos.le, by nlinarith only [hp5000r]⟩
    dsimp only [σ]; nlinarith only [hsqrt2, hsqrtp, hp5000r]
  let μ := TauCeti.Probability.stdGaussianMatrix 2 p
  let Z : Matrix (Fin 2) (Fin p) ℝ → Matrix (Fin 2) (Fin p) ℝ := id
  have hZ : HasIIDGaussianEntries μ Z 1 := hasIIDGaussianEntries_of_hasLaw_scaledGaussianMatrix
    (by rw [TauCeti.Probability.scaledGaussianMatrix_one]; exact HasLaw.id)
  let rhs := C * ((Real.sqrt 2 + Real.sqrt 1) / X.singularValue 0 +
    (Real.sqrt 2 + Real.sqrt p) * (Real.sqrt p + Real.sqrt 1) / X.singularValue 0 ^ 2)
  let E₁ : Set (Matrix (Fin 2) (Fin p) ℝ) := {ω | B < |ω 1 j0|}
  let E₂ : Set (Matrix (Fin 2) (Fin p) ℝ) :=
    {ω | Matrix.spectralNorm ω ≤ 24 * (Real.sqrt 2 + Real.sqrt p)}
  let Efail : Set (Matrix (Fin 2) (Fin p) ℝ) :=
    {ω | rhs < Matrix.spectralNorm (colProj X - colProj (Matrix.truncatedSVD (X + Z ω) 1))}
  let Esucc : Set (Matrix (Fin 2) (Fin p) ℝ) :=
    {ω | Matrix.spectralNorm (colProj X - colProj (Matrix.truncatedSVD (X + Z ω) 1)) ≤ rhs}
  have hgood_sub : E₁ ∩ E₂ ⊆ Efail := fun ω ⟨h1, h2⟩ ↦ by
    change rhs < Matrix.spectralNorm (colProj X - colProj (Matrix.truncatedSVD (X + ω) 1))
    by_contra hle
    have hbad := probab_good_event_entry_bound hC hp5000 hpC ω h2 (not_lt.mp hle)
    change B < |ω 1 j0| at h1; linarith
  have hsucc_sub : Esucc ⊆ (E₁ ∩ E₂)ᶜ := fun ω hω h12 ↦ by
    have hfail : ω ∈ Efail := hgood_sub h12
    change rhs < _ at hfail; change _ ≤ rhs at hω; linarith
  have hE₁_prob : c₁ ≤ μ.real E₁ := by
    have hentry := ((hasIIDGaussianEntries_def μ Z 1).mp hZ).2 1 j0
    have hpow : (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : ℝ≥0) = 1 := by ext; norm_num
    rw [hpow] at hentry
    have hmap : (gaussianReal 0 1).real {x : ℝ | B < |x|} = μ.real E₁ := by
      have hmeas : MeasurableSet {x : ℝ | B < |x|} :=
        measurableSet_lt measurable_const continuous_abs.measurable
      rw [Measure.real_def, Measure.real_def,
        show gaussianReal 0 1 = μ.map (fun ω ↦ Z ω 1 j0) from hentry.map_eq.symm,
        Measure.map_apply_of_aemeasurable hentry.aemeasurable hmeas]
      rfl
    exact hmap ▸ hc₁_le
  have hmE₂ : MeasurableSet E₂ := (continuous_spectralNorm 2 p).measurable measurableSet_Iic
  have hmE₁ : MeasurableSet E₁ :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp Matrix.measurable_apply)
  have hE₂c_prob : μ.real E₂ᶜ < 2 * Real.exp (-(p : ℝ)) := by
    have hconc := lemma_gaussian_concentration hZ
    simp only [abs_one, mul_one] at hconc
    have hadd := measureReal_add_measureReal_compl₀ (μ := μ) hmE₂.nullMeasurableSet
    rw [probReal_univ, show (max (2 : ℕ) p : ℝ) = p from by exact_mod_cast max_eq_right hp2] at *
    change 1 - 2 * Real.exp (-(p : ℝ)) < μ.real E₂ at hconc; linarith
  have hE₁₂_prob : μ.real (E₁ ∩ E₂) > c₁ - 2 * Real.exp (-(p : ℝ)) := by
    have hu := (measureReal_mono (fun ω hω ↦ by
      by_cases h2 : ω ∈ E₂ <;> [exact Or.inl ⟨hω, h2⟩; exact Or.inr h2])
      (measure_ne_top μ _)).trans (measureReal_union_le (μ := μ) (E₁ ∩ E₂) E₂ᶜ)
    linarith
  have hexp_gap : (2 + K₀) * Real.exp (-(p : ℝ)) < c₁ := by
    have hp_exp : (p : ℝ) < Real.exp (p : ℝ) := by
      have h1 := Real.add_one_lt_exp (by positivity : (p : ℝ) ≠ 0); linarith
    have hdiv : (2 + K₀) < Real.exp (p : ℝ) * c₁ := (div_lt_iff₀ hc₁_pos).mp (hpc₁.trans hp_exp)
    rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos (p : ℝ))]; linarith
  have hmax_r : max (2 : ℝ) (p : ℝ) = p := max_eq_right (by exact_mod_cast hp2)
  have hfail_gt : K₀ * Real.exp (-(max 2 p : ℝ)) < μ.real Efail := by
    rw [hmax_r]; have hmono := measureReal_mono hgood_sub (measure_ne_top μ _); linarith
  have hsucc_le : μ.real Esucc ≤ 1 - μ.real (E₁ ∩ E₂) := by
    have hadd := measureReal_add_measureReal_compl₀ (μ := μ) (hmE₁.inter hmE₂).nullMeasurableSet
    rw [probReal_univ] at hadd
    have hmono := measureReal_mono hsucc_sub (measure_ne_top μ _); linarith
  refine ⟨p, X, hp1, hX_rank, hSNR, hZ, hfail_gt, ?_⟩
  change ¬ (1 - K₀ * Real.exp (-(max 2 p : ℝ)) < μ.real Esucc)
  rw [hmax_r]; linarith

end GaussianVarianceAndTailErrata

section MultiViewErrata

private lemma perm3_hits_two (π : Equiv.Perm (Fin 3)) :
    π 0 = 2 ∨ π 1 = 2 ∨ π 2 = 2 := by
  obtain ⟨j, hj⟩ := π.surjective 2
  fin_cases j
  · exact Or.inl hj
  · exact Or.inr (Or.inl hj)
  · exact Or.inr (Or.inr hj)

private lemma sum_perm3_ite_eq {M : Matrix (Fin 2) (Fin 2) ℝ} (j : Fin 3) :
    ∑ π : Equiv.Perm (Fin 3), (if π j = 2 then M else 0) = (2 : ℝ) • M := by
  have hcnt : ∀ k : Fin 3,
      (∑ π : Equiv.Perm (Fin 3), (if π k = 2 then (1 : ℝ) else 0)) =
        ∑ π : Equiv.Perm (Fin 3), (if π 0 = 2 then (1 : ℝ) else 0) := fun k ↦
    Fintype.sum_equiv (Equiv.mulRight (Equiv.swap k 0)) _ _ fun π ↦ by
      simp [Equiv.Perm.mul_apply]
  have htot : (∑ k : Fin 3, ∑ π : Equiv.Perm (Fin 3),
      (if π k = 2 then (1 : ℝ) else 0)) = 6 := by
    rw [Finset.sum_comm]
    have h1 : ∀ π : Equiv.Perm (Fin 3),
        ∑ k : Fin 3, (if π k = 2 then (1 : ℝ) else 0) = 1 := fun π ↦ by
      have hiff : ∀ k : Fin 3, (π k = 2) ↔ k = π.symm 2 := fun k ↦
        ⟨fun h ↦ by simpa using congrArg π.symm h, fun h ↦ by simp [h]⟩
      simp_rw [hiff]; simp
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    norm_num
  have h3 : 3 * ∑ π : Equiv.Perm (Fin 3), (if π 0 = 2 then (1 : ℝ) else 0) = 6 := by
    calc 3 * ∑ π : Equiv.Perm (Fin 3), (if π 0 = 2 then (1 : ℝ) else 0)
        = ∑ _k : Fin 3, ∑ π : Equiv.Perm (Fin 3), (if π 0 = 2 then (1 : ℝ) else 0) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
      _ = ∑ k : Fin 3, ∑ π : Equiv.Perm (Fin 3), (if π k = 2 then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun k _ ↦ (hcnt k).symm
      _ = 6 := htot
  have hj : ∑ π : Equiv.Perm (Fin 3), (if π j = 2 then (1 : ℝ) else 0) = 2 := by
    linarith [hcnt j]
  calc ∑ π : Equiv.Perm (Fin 3), (if π j = 2 then M else 0)
      = ∑ π : Equiv.Perm (Fin 3), (if π j = 2 then (1 : ℝ) else 0) • M :=
        Finset.sum_congr rfl fun π _ ↦ by split_ifs <;> simp
    _ = (∑ π : Equiv.Perm (Fin 3), if π j = 2 then (1 : ℝ) else 0) • M := by
        rw [← Finset.sum_smul]
    _ = (2 : ℝ) • M := by rw [hj]

/-- Counterexample to the literal individual residual `R_{ℐ_k}` in Theorem
`thm:subspace_est_multiview` (`supplement1_technical_details_v0_arxiv_R1.tex:387,391`):
for `n = 3, K = 3` with `J = span(e₀)`, `I = [span(e₁), span(e₂), ⊥]`, `C k = J ⊔ I k`,
`Chat = [span(e₀, e₂), span(e₀, e₂), span(e₀)]`, `Jhat = J`, and `Ihat₀ = span(e₂)`, all
model and rank/estimator hypotheses hold and `multiViewIndivResidualLiteral = 0`, while
`‖orthProj (I 0) - orthProj Ihat₀‖₂ = 1 > 0`. -/
theorem thm_subspace_est_multiview_indiv_literal_refuted :
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
    let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 (1 : ℝ)
    let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 (1 : ℝ)
    let J := Submodule.span ℝ {e₀}
    let I : Fin 3 → Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
      ![Submodule.span ℝ {e₁}, Submodule.span ℝ {e₂}, ⊥]
    let C : Fin 3 → Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := fun k ↦ J ⊔ I k
    let Chat : Fin 3 → Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
      ![J ⊔ Submodule.span ℝ {e₂}, J ⊔ Submodule.span ℝ {e₂}, J]
    let Jhat := J
    let Ihat₀ := Submodule.span ℝ {e₂}
    IsMultiViewDecomp C J I ∧
      Module.finrank ℝ Jhat = Module.finrank ℝ J ∧
      IsJointSubspaceEst (multiViewSymmProdProj (fun k ↦ orthProj (Chat k)))
        (Module.finrank ℝ J) Jhat ∧
      Module.finrank ℝ (Chat 0) = Module.finrank ℝ (C 0) ∧
      IsIndivSubspaceEst (orthProj (Chat 0)) (orthProj Jhat)
        (Module.finrank ℝ (Chat 0)) (Module.finrank ℝ J) Ihat₀ ∧
      multiViewIndivResidualLiteral (orthProj J) (orthProj (C 0))
        (orthProj Jhat) (orthProj (Chat 0)) = 0 ∧
      Matrix.spectralNorm (orthProj (I 0) - orthProj Ihat₀) = 1 ∧
      2 * Matrix.spectralNorm (multiViewIndivResidualLiteral (orthProj J) (orthProj (C 0))
        (orthProj Jhat) (orthProj (Chat 0))) <
        Matrix.spectralNorm (orthProj (I 0) - orthProj Ihat₀) := by
  intro e₀ e₁ e₂ J I C Chat Jhat Ihat₀
  have h01 : J ⟂ Submodule.span ℝ {e₁} := isOrtho_span_single (by decide)
  have h02 : J ⟂ Submodule.span ℝ {e₂} := isOrtho_span_single (by decide)
  have hdec : IsMultiViewDecomp C J I := by
    rw [isMultiViewDecomp_def]; refine ⟨fun _ ↦ rfl, fun k ↦ ?_, le_antisymm (iInf_le I 2) bot_le⟩
    fin_cases k <;> [exact h01; exact h02; exact Submodule.isOrtho_bot_right]
  have hJdim : Module.finrank ℝ J = 1 := finrank_span_singleton (single_ne_zero 0)
  have hI0_dim : Module.finrank ℝ (Submodule.span ℝ {e₁}) = 1 :=
    finrank_span_singleton (single_ne_zero 1)
  have hI2_dim : Module.finrank ℝ (Submodule.span ℝ {e₂}) = 1 :=
    finrank_span_singleton (single_ne_zero 2)
  have hC0_dim : Module.finrank ℝ (C 0) = 2 := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq J (Submodule.span ℝ {e₁})
    rw [h01.disjoint.eq_bot, finrank_bot, add_zero, hJdim, hI0_dim] at hsup
    change Module.finrank ℝ ↥(J ⊔ Submodule.span ℝ {e₁}) = 2; omega
  have hChat0_dim : Module.finrank ℝ (Chat 0) = 2 := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq J (Submodule.span ℝ {e₂})
    rw [h02.disjoint.eq_bot, finrank_bot, add_zero, hJdim, hI2_dim] at hsup
    change Module.finrank ℝ ↥(J ⊔ Submodule.span ℝ {e₂}) = 2; omega
  let P₀ := orthProj J; let P₁ := orthProj (Submodule.span ℝ {e₁})
  let P₂ := orthProj (Submodule.span ℝ {e₂})
  have hP02 : P₀ * P₂ = 0 := (orthProj_mul_eq_zero_iff J _).mpr h02
  have hP20 : P₂ * P₀ = 0 := (orthProj_mul_eq_zero_iff _ J).mpr h02.symm
  have hP00 : P₀ * P₀ = P₀ := orthProj_mul_self J
  have hP22 : P₂ * P₂ = P₂ := orthProj_mul_self _
  have hChat0 : orthProj (Chat 0) = P₀ + P₂ := orthProj_sup_of_isOrtho h02
  have hChat1 : orthProj (Chat 1) = P₀ + P₂ := orthProj_sup_of_isOrtho h02
  have hChat2 : orthProj (Chat 2) = P₀ := rfl
  have hmulL : ∀ k : Fin 3, orthProj (Chat k) * P₀ = P₀ := fun k ↦ by
    fin_cases k <;> simp [hChat0, hChat1, hChat2, Matrix.add_mul, hP00, hP20]
  have hmulR : ∀ k : Fin 3, P₀ * orthProj (Chat k) = P₀ := fun k ↦ by
    fin_cases k <;> simp [hChat0, hChat1, hChat2, Matrix.mul_add, hP00, hP02]
  have hPhat_prod : ∀ π : Equiv.Perm (Fin 3),
      (List.ofFn fun j : Fin 3 ↦ orthProj (Chat (π j))).prod = P₀ := fun π ↦ by
    rw [list_ofFn_fin3_prod]
    rcases perm3_hits_two π with h | h | h
    · rw [h, hChat2, hmulR, hmulR]
    · rw [h, hChat2, hmulL, hmulR]
    · rw [h, hChat2, Matrix.mul_assoc, hmulL, hmulL]
  have hShat_eq : multiViewSymmProdProj (fun k ↦ orthProj (Chat k)) = P₀ := by
    rw [multiViewSymmProdProj_def]
    simp_rw [hPhat_prod, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, show (Nat.factorial 3 : ℝ) = 6 by norm_num]
    norm_num
  have hJhat_est : IsJointSubspaceEst (multiViewSymmProdProj (fun k ↦ orthProj (Chat k)))
      (Module.finrank ℝ J) Jhat := by
    rw [hShat_eq, hJdim, isJointSubspaceEst_def]
    refine ⟨colVecMatrix e₀, ?_, range_colVecMatrix (single_ne_zero 0)⟩
    have hP₀_eq : P₀ = colVecMatrix e₀ * (colVecMatrix e₀)ᵀ :=
      orthProj_span_singleton (norm_single_fin 0)
    exact (Matrix.isTopLeftSingularBasis_iff_of_rank_eq (by rw [rank_orthProj, hJdim]) _).mpr
      ⟨colVecMatrix_isOrthonormalCols (norm_single_fin 0), by rw [← hP₀_eq, hP00]⟩
  have hIhat_est : IsIndivSubspaceEst (orthProj (Chat 0)) (orthProj Jhat)
      (Module.finrank ℝ (Chat 0)) (Module.finrank ℝ J) Ihat₀ := by
    rw [hChat0_dim, hJdim, isIndivSubspaceEst_def]
    have hprod_eq : orthProj (Chat 0) * (1 - orthProj Jhat) = P₂ := by
      change orthProj (Chat 0) * (1 - P₀) = P₂
      rw [hChat0, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_one, hP00, sub_self, zero_add,
        Matrix.mul_sub, Matrix.mul_one, hP20, sub_zero]
    rw [hprod_eq]
    refine ⟨colVecMatrix e₂, ?_, range_colVecMatrix (single_ne_zero 2)⟩
    have hP₂_eq : P₂ = colVecMatrix e₂ * (colVecMatrix e₂)ᵀ :=
      orthProj_span_singleton (norm_single_fin 2)
    exact (Matrix.isTopLeftSingularBasis_iff_of_rank_eq (by rw [rank_orthProj, hI2_dim]) _).mpr
      ⟨colVecMatrix_isOrthonormalCols (norm_single_fin 2), by rw [← hP₂_eq, hP22]⟩
  have hres0 : multiViewIndivResidualLiteral (orthProj J) (orthProj (C 0))
      (orthProj Jhat) (orthProj (Chat 0)) = 0 := by
    rw [multiViewIndivResidualLiteral_def, deltaMat_def, deltaMat_def, sub_self,
      Matrix.zero_mul, Matrix.zero_mul, sub_zero, add_zero]
    change P₀ * (orthProj (J ⊔ Submodule.span ℝ {e₁}) - orthProj (Chat 0)) = 0
    rw [orthProj_sup_of_isOrtho h01, hChat0, show P₀ + P₁ - (P₀ + P₂) = P₁ - P₂ by abel,
      Matrix.mul_sub, (orthProj_mul_eq_zero_iff J _).mpr h01, hP02, sub_zero]
  have hdiff_norm : Matrix.spectralNorm (orthProj (I 0) - orthProj Ihat₀) = 1 := by
    have hdiag : P₁ - P₂ = Matrix.diagonal ![0, 1, -1] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [P₁, P₂, e₁, e₂, orthProj_span_singleton_apply (norm_single_fin 1),
          orthProj_span_singleton_apply (norm_single_fin 2)]
    change Matrix.spectralNorm (P₁ - P₂) = 1
    open scoped Matrix.Norms.L2Operator in
    rw [hdiag, Matrix.spectralNorm_eq_l2OpNorm, Matrix.l2_opNorm_diagonal]
    simp [Pi.norm_def, Fin.univ_succ]
  refine ⟨hdec, rfl, hJhat_est, hChat0_dim.trans hC0_dim.symm, hIhat_est, hres0, hdiff_norm, ?_⟩
  rw [hres0, hdiff_norm, Matrix.spectralNorm_zero, mul_zero]; exact zero_lt_one

/-- Counterexample to the proper-subset (`S ≠ Finset.univ`) reading of the literal
single-permutation RHS of Theorem `thm:subspace_est_multiview`
(`supplement1_technical_details_v0_arxiv_R1.tex:385-390`), where the `S = Finset.univ` term
cancels with the population operator `S`: for `n = 2, K = 3` with `C₀ = C₁ = C₂ = J = span(e₀)`,
`Chat 0 = Chat 1 = J`, and `Chat 2 = span(3/5, 4/5)`, we have `Shat = (1/25) • !![9, 4; 4, 0]`,
`μ = 0`, and any top-1 singular basis `Jhat` of `Shat` satisfies `‖P_J - P_Jhat‖₂ > 1/3 > 4/15`,
whereas the literal single-permutation RHS equals `4/15`. -/
theorem thm_subspace_est_multiview_joint_literal_refuted :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let J := Submodule.span ℝ {e₀}
    let I : Fin 3 → Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ ⊥
    let C : Fin 3 → Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ J
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 5, 4 / 5]
    let Chat : Fin 3 → Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ![J, J, Submodule.span ℝ {v}]
    let P := fun k ↦ orthProj (C k)
    let Phat := fun k ↦ orthProj (Chat k)
    let Δ := fun k ↦ deltaMat (P k) (Phat k)
    let Shat := multiViewSymmProdProj Phat
    let μ := (Nat.factorial 3 : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin 3),
      Matrix.spectralNorm (List.ofFn fun j : Fin 3 ↦ orthProj (I (π j))).prod
    let rhs := (2 * Matrix.spectralNorm
      (∑ S ∈ (Finset.univ : Finset (Finset (Fin 3))).erase Finset.univ,
        (List.ofFn fun j : Fin 3 ↦ multiViewFactor P Δ S j).prod)) /
      ((Nat.factorial 3 : ℝ) * (1 - μ))
    IsMultiViewDecomp C J I ∧
      Shat = (1 / 25 : ℝ) • Matrix.of (fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 9 else 4) else (if j = 0 then 4 else 0)) ∧
      μ = 0 ∧
      rhs = 4 / 15 ∧
      (∃ Jhat, IsJointSubspaceEst Shat (Module.finrank ℝ J) Jhat) ∧
      (∀ Jhat, IsJointSubspaceEst Shat (Module.finrank ℝ J) Jhat →
        1 / 3 < Matrix.spectralNorm (orthProj J - orthProj Jhat) ∧
          rhs < Matrix.spectralNorm (orthProj J - orthProj Jhat)) := by
  intro e₀ J I C v Chat P Phat Δ Shat μ rhs
  have hdec : IsMultiViewDecomp C J I := by
    rw [isMultiViewDecomp_def]
    exact ⟨fun _ ↦ by simp [C, I], fun _ ↦ Submodule.isOrtho_bot_right, by simp [I]⟩
  have he₀_norm : ‖e₀‖ = 1 := norm_single_fin 0
  have hJdim : Module.finrank ℝ J = 1 := finrank_span_singleton (single_ne_zero 0)
  have hv_norm : ‖v‖ = 1 := norm_vec_two (3 / 5) (4 / 5) (by norm_num)
  let E₀₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  have hP0_eq : orthProj J = E₀₀ := by
    ext i j; rw [orthProj_span_singleton_apply he₀_norm]
    fin_cases i <;> fin_cases j <;> simp [e₀, E₀₀]
  have hP2_eq : orthProj (Submodule.span ℝ {v}) = (1 / 25 : ℝ) • Matrix.of (fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 9 else 12) else (if j = 0 then 12 else 16)) := by
    ext i j; rw [orthProj_span_singleton_apply hv_norm]
    fin_cases i <;> fin_cases j <;> simp [v] <;> norm_num
  have hPhat_ne : ∀ k : Fin 3, k ≠ 2 → Phat k = E₀₀ := fun k hk ↦ by
    fin_cases k <;> [exact hP0_eq; exact hP0_eq; exact absurd rfl hk]
  have hPhat2 : Phat 2 = orthProj (Submodule.span ℝ {v}) := rfl
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 9 else 12) else 0
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 9 else 0
  let A₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if j = 0 then (if i = 0 then 9 else 12) else 0
  have hE₀₀_mul : E₀₀ * E₀₀ = E₀₀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E₀₀, Matrix.mul_apply]
  have hE₀₀_P2 : E₀₀ * Phat 2 = (1 / 25 : ℝ) • A₀ := by
    ext i j; rw [hPhat2, hP2_eq]
    fin_cases i <;> fin_cases j <;> simp [E₀₀, A₀, Matrix.mul_apply, Fin.sum_univ_two]
  have hP2_E₀₀ : Phat 2 * E₀₀ = (1 / 25 : ℝ) • A₂ := by
    ext i j; rw [hPhat2, hP2_eq]
    fin_cases i <;> fin_cases j <;> simp [E₀₀, A₂, Matrix.mul_apply]
  have hE₀₀_P2_E₀₀ : E₀₀ * Phat 2 * E₀₀ = (1 / 25 : ℝ) • A₁ := by
    ext i j; rw [hE₀₀_P2]
    fin_cases i <;> fin_cases j <;> simp [E₀₀, A₀, A₁, Matrix.mul_apply]
  have hprod_perm : ∀ π : Equiv.Perm (Fin 3),
      (List.ofFn fun j : Fin 3 ↦ Phat (π j)).prod =
        (if π 0 = 2 then (1 / 25 : ℝ) • A₂ else 0) +
        (if π 1 = 2 then (1 / 25 : ℝ) • A₁ else 0) +
        (if π 2 = 2 then (1 / 25 : ℝ) • A₀ else 0) := fun π ↦ by
    rw [list_ofFn_fin3_prod]
    rcases perm3_hits_two π with h0 | h1 | h2
    · have hne1 : π 1 ≠ 2 := fun h ↦ absurd (π.injective (h.trans h0.symm)) (by decide)
      have hne2 : π 2 ≠ 2 := fun h ↦ absurd (π.injective (h.trans h0.symm)) (by decide)
      rw [h0, hPhat_ne _ hne1, hPhat_ne _ hne2, Matrix.mul_assoc, hE₀₀_mul, hP2_E₀₀]
      simp [hne1, hne2]
    · have hne0 : π 0 ≠ 2 := fun h ↦ absurd (π.injective (h.trans h1.symm)) (by decide)
      have hne2 : π 2 ≠ 2 := fun h ↦ absurd (π.injective (h.trans h1.symm)) (by decide)
      rw [h1, hPhat_ne _ hne0, hPhat_ne _ hne2, hE₀₀_P2_E₀₀]
      simp [hne0, hne2]
    · have hne0 : π 0 ≠ 2 := fun h ↦ absurd (π.injective (h.trans h2.symm)) (by decide)
      have hne1 : π 1 ≠ 2 := fun h ↦ absurd (π.injective (h.trans h2.symm)) (by decide)
      rw [h2, hPhat_ne _ hne0, hPhat_ne _ hne1, hE₀₀_mul, hE₀₀_P2]
      simp [hne0, hne1]
  have hShat_eq : Shat = (1 / 25 : ℝ) • Matrix.of (fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 9 else 4) else (if j = 0 then 4 else 0)) := by
    dsimp only [Shat]; rw [multiViewSymmProdProj_def]
    simp_rw [hprod_perm, Finset.sum_add_distrib, sum_perm3_ite_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A₀, A₁, A₂, show (Nat.factorial 3 : ℝ) = 6 by norm_num] <;> norm_num
  have hμ0 : μ = 0 := by
    dsimp only [μ]
    have hI : ∀ k : Fin 3, orthProj (I k) = 0 := fun k ↦ by simp [I]
    simp [hI]
  have hrhs_eq : rhs = 4 / 15 := by
    dsimp only [rhs]; rw [hμ0, sub_zero]
    have hfact0 : Δ 0 = 0 := by simp [Δ, deltaMat_def, P, C, hP0_eq, hPhat_ne 0 (by decide)]
    have hfact1 : Δ 1 = 0 := by simp [Δ, deltaMat_def, P, C, hP0_eq, hPhat_ne 1 (by decide)]
    have hterm_zero : ∀ S : Finset (Fin 3), S ∈ (Finset.univ : Finset (Finset (Fin 3))).erase
        Finset.univ → S ≠ ({0, 1} : Finset (Fin 3)) →
        (List.ofFn fun j : Fin 3 ↦ multiViewFactor P Δ S j).prod = 0 := fun S hS hne ↦ by
      rw [list_ofFn_fin3_prod, multiViewFactor_def, multiViewFactor_def, multiViewFactor_def]
      by_cases h0 : (0 : Fin 3) ∈ S
      · by_cases h1 : (1 : Fin 3) ∈ S
        · by_cases h2 : (2 : Fin 3) ∈ S
          · exfalso; apply (Finset.mem_erase.mp hS).1; ext k; fin_cases k <;> simp [h0, h1, h2]
          · exfalso; apply hne; ext k; fin_cases k <;> simp [h0, h1, h2]
        · simp [h1, hfact1]
      · simp [h0, hfact0]
    have h01_mem : ({0, 1} : Finset (Fin 3)) ∈
        (Finset.univ : Finset (Finset (Fin 3))).erase Finset.univ :=
      Finset.mem_erase.mpr ⟨fun h ↦ by
        have : (2 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := h ▸ Finset.mem_univ 2
        simp at this, Finset.mem_univ _⟩
    have hsum_single :
        (∑ S ∈ (Finset.univ : Finset (Finset (Fin 3))).erase Finset.univ,
          (List.ofFn fun j : Fin 3 ↦ multiViewFactor P Δ S j).prod) =
          (List.ofFn fun j : Fin 3 ↦ multiViewFactor P Δ {0, 1} j).prod :=
      Finset.sum_eq_single {0, 1} hterm_zero fun h ↦ absurd h01_mem h
    let M₁₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 16 else -12) else 0
    have hprod_01 :
        (List.ofFn fun j : Fin 3 ↦ multiViewFactor P Δ {0, 1} j).prod = (1 / 25 : ℝ) • M₁₂ := by
      rw [list_ofFn_fin3_prod, multiViewFactor_def, multiViewFactor_def, multiViewFactor_def]
      simp only [show (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) by decide,
        show (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) by decide,
        show (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)) by decide, ↓reduceIte]
      have hΔ2 : Δ 2 = P 2 - Phat 2 := deltaMat_def _ _
      have hP_all : ∀ k : Fin 3, P k = E₀₀ := fun _ ↦ hP0_eq
      rw [hΔ2, hP_all 0, hE₀₀_mul, hPhat2, hP2_eq]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [E₀₀, M₁₂, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    have hM₁₂_norm : Matrix.spectralNorm M₁₂ = 20 := by
      let u' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4 / 5, -3 / 5]
      have hM_fac : M₁₂ = colVecMatrix e₀ * ((20 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
          (colVecMatrix u')ᵀ := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [M₁₂, colVecMatrix, e₀, u', Matrix.mul_apply, Function.swap] <;> norm_num
      rw [← Matrix.singularValue_zero_eq_spectralNorm, hM_fac]
      simpa using (singularValue_rank_one_factor (colVecMatrix_isOrthonormalCols he₀_norm)
        (colVecMatrix_isOrthonormalCols (norm_vec_two (4 / 5) (-3 / 5) (by norm_num))) 20).1
    rw [hsum_single, hprod_01, Matrix.spectralNorm_smul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 25), hM₁₂_norm,
      show (Nat.factorial 3 : ℝ) = 6 by norm_num]
    norm_num
  have hexists_Jhat : ∃ Jhat, IsJointSubspaceEst Shat (Module.finrank ℝ J) Jhat := by
    rw [hJdim]
    obtain ⟨U, hU⟩ := Matrix.exists_isTopLeftSingularBasis Shat
      (by decide : 1 ≤ Fintype.card (Fin 2))
    exact ⟨LinearMap.range U.toEuclideanLin, (isJointSubspaceEst_def _ _ _).mpr ⟨U, hU, rfl⟩⟩
  refine ⟨hdec, hShat_eq, hμ0, hrhs_eq, hexists_Jhat, fun Jhat hJhat ↦ ?_⟩
  rw [hJdim, isJointSubspaceEst_def] at hJhat; obtain ⟨U, hU, hJhat_range⟩ := hJhat
  let U₀ := colVecMatrix e₀; let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let U₀p := colVecMatrix e₁
  have hsum_U₀ : U₀ * U₀ᵀ + U₀p * U₀pᵀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U₀, U₀p, colVecMatrix, e₀, e₁, Matrix.mul_apply]
  have hgap_eq : Matrix.spectralNorm (orthProj J - orthProj Jhat) = |U 1 0| := by
    rw [orthProj_span_singleton he₀_norm, orthProj_eq_mul_transpose_of_range hU.1 hJhat_range,
      Matrix.spectralNorm_sub_rev,
      Matrix.spectralNorm_proj_sub_eq_spectralNorm_compl_transpose_mul hU.1
        (colVecMatrix_isOrthonormalCols he₀_norm)
        (colVecMatrix_isOrthonormalCols (norm_single_fin 1)) hsum_U₀,
      spectralNorm_fin_one]
    simp [colVecMatrix, Matrix.mul_apply]
  have hgt : 1 / 3 < |U 1 0| := by
    by_contra hle
    have hu1_le : |U 1 0| ≤ 1 / 3 := not_lt.mp hle
    let u₀ : ℝ := U 0 0; let u₁ : ℝ := U 1 0
    have hu_sq : u₀ ^ 2 + u₁ ^ 2 = 1 := by
      have h1 := congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hU.1) 0) 0
      simpa [u₀, u₁, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, sq] using h1
    let x : EuclideanSpace ℝ (Fin 2) := U.toEuclideanLin (EuclideanSpace.single 0 (1 : ℝ))
    have hx_norm : ‖x‖ = 1 := by rw [hU.1.norm_toEuclideanLin]; exact norm_single_fin 0
    have hShat_symm : Shatᵀ = Shat := by
      rw [hShat_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp
    have hx_low : Shat.singularValue 0 ≤ ‖Shat.toEuclideanLin x‖ := by
      have hlow := hU.2.2.1 x ⟨EuclideanSpace.single 0 1, rfl⟩
      simpa only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, hx_norm, mul_one,
        hShat_symm] using hlow
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![21, 8]
    have hw_up : ‖Shat.toEuclideanLin w‖ ≤ Shat.singularValue 0 * ‖w‖ :=
      Matrix.singularValue_zero_eq_spectralNorm Shat ▸
        Matrix.norm_toEuclideanLin_le_spectralNorm Shat w
    have hsq_chain : ‖Shat.toEuclideanLin w‖ ^ 2 ≤ ‖Shat.toEuclideanLin x‖ ^ 2 * ‖w‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hw_up 2).trans <| by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Shat.singularValue_nonneg 0) hx_low 2)
          (sq_nonneg _)
    have hx_coord : x.ofLp 0 = u₀ ∧ x.ofLp 1 = u₁ := by
      simp [x, u₀, u₁, toEuclideanLin_ofLp, Matrix.mulVec, dotProduct]
    have hx_sq : ‖Shat.toEuclideanLin x‖ ^ 2 =
        (97 * u₀ ^ 2 + 72 * u₀ * u₁ + 16 * u₁ ^ 2) / 625 := by
      rw [hShat_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [toEuclideanLin_ofLp, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, hx_coord.1, hx_coord.2,
        Real.norm_eq_abs, sq_abs]
      norm_num; ring
    have hw_sq : ‖w‖ ^ 2 = 505 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [w]; norm_num
    have hSw_sq : ‖Shat.toEuclideanLin w‖ ^ 2 = 55897 / 625 := by
      rw [hShat_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [toEuclideanLin_ofLp, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Real.norm_eq_abs, sq_abs]
      have hw0 : w.ofLp 0 = 21 := rfl; have hw1 : w.ofLp 1 = 8 := rfl
      rw [hw0, hw1]; norm_num
    have hcross : 72 * u₀ * u₁ ≤ (63 / 5) * u₀ ^ 2 + (720 / 7) * u₁ ^ 2 := by
      have hsq : 0 ≤ (7 * |u₀| - 20 * |u₁|) ^ 2 := sq_nonneg _
      have hle_abs : u₀ * u₁ ≤ |u₀| * |u₁| := by simpa [abs_mul] using le_abs_self (u₀ * u₁)
      have h1 : 280 * (|u₀| * |u₁|) ≤ 49 * u₀ ^ 2 + 400 * u₁ ^ 2 := by
        rw [← sq_abs u₀, ← sq_abs u₁]; linarith
      linarith
    have hu1_sq : u₁ ^ 2 ≤ 1 / 9 :=
      (sq_abs u₁ ▸ pow_le_pow_left₀ (abs_nonneg _) hu1_le 2).trans_eq (by norm_num)
    have hnum_le : 97 * u₀ ^ 2 + 72 * u₀ * u₁ + 16 * u₁ ^ 2 ≤ 3872 / 35 := by
      nlinarith only [hu_sq, hcross, hu1_sq]
    rw [hSw_sq, hx_sq, hw_sq] at hsq_chain; linarith
  rw [hgap_eq]; exact ⟨hgt, by rw [hrhs_eq]; linarith⟩

end MultiViewErrata

end Papers.arxiv_2410_19125
