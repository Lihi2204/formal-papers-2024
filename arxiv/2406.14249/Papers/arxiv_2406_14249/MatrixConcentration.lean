module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monse Guedes-Ayala, Pierre-Louis Poirion,
   Lars Schewe, Akiko Takeda, "Sparse Sub-gaussian Random Projections for Semidefinite
   Programming Relaxations", arXiv:2406.14249v1, https://arxiv.org/abs/2406.14249v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.NuclearNorm
public import Papers.arxiv_2406_14249.Defs
public import Papers.arxiv_2406_14249.SparseSubgaussian

import Mathlib.Analysis.Matrix.PosDef

/-!
# Matrix Concentration and Positive-Map Lower Bounds for Sparse Projectors

Matrix-level concentration bounds and the Frobenius sketching impossibility theorem for Section 3
of `arXiv:2406.14249`, formalized in Lean with standard axioms:

1. **Quadratic-form concentration**: via compact SVD and Bessel's inequality,
   `xᵀ Pᵀ (P Q Pᵀ) P y` concentrates around `xᵀ Q y` with error `(2 ε + ε²) ‖x‖_2 ‖y‖_2 ‖Q‖_*`
   (sharp nuclear-norm bound) and `3 ε √(Q.rank) ‖x‖_2 ‖y‖_2 ‖Q‖_F` (rank-explicit Frobenius
   bound) at failure probability at most `8 * Q.rank * exp (-sparseSubgaussianConst * ε^2 * k *`
   `γ^2)`.
2. **Frobenius–nuclear matrix inner-product concentration**: via double compact SVD and Bessel's
   inequality, `⟨P A Pᵀ, P B Pᵀ⟩` concentrates around `⟨A, B⟩` with sharp error
   `(2 ε ‖A‖_F + ε² ‖A‖_*) ‖B‖_*` and `3 ε ‖A‖_F ‖B‖_*` when `ε * √(A.rank) ≤ 1` at failure
   probability at most `8 * A.rank * B.rank * exp (-sparseSubgaussianConst * ε^2 * k * γ^2)`.
3. **Frobenius sketching lower bound**: any positive linear map
   `Φ : ℝ^{n × n} →ₗ[ℝ] ℝ^{k × k}` (and hence any congruence `X ↦ P X Pᵀ`) preserving Frobenius
   norms up to relative error `ε < 1` on `{I_n} ∪ {e_i e_iᵀ}` forces `(1 - ε) * n ≤ (1 + ε) * k`.

## Main declarations

- `lemma_subgaussian_quadratic_form_sharp`, `lemma_subgaussian_quadratic_form`.
- `lemma_frobenius_and_nuclear_bound_sharp`, `lemma_frobenius_and_nuclear_bound`.
- `thm_negative_result_frobenius_norm_linear`, `thm_negative_result_frobenius_norm`.

## Source correspondence

Corresponds to `main.tex`, Section 3
(`\label{sec: properties sub-gaussian RPs}`, lines 514–585):
- `\label{lemma: sub-gaussian quadratic form}`: `lemma_subgaussian_quadratic_form_sharp`,
  `lemma_subgaussian_quadratic_form`.
- `\label{thm: negative result frobenious norm}`: `thm_negative_result_frobenius_norm_linear`,
  `thm_negative_result_frobenius_norm` (reading the `k = Ω(k)` typographical slip in the
  compiled statement as the intended linear-in-`n` lower bound `(3 / 5) * n ≤ k`).
- `\label{lemma: frobenious and nuclear bound}`: `lemma_frobenius_and_nuclear_bound_sharp`,
  `lemma_frobenius_and_nuclear_bound`.

## Formalization notes

See `README.md#formalization-notes` for the `√(Q.rank)` and `√(A.rank)` rank-scaling
conditions and the `k^5` exponent correction in Section 3.
-/

@[expose] public section

namespace Papers.arxiv_2406_14249

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix NNReal unitInterval

/-! ### 1. Quadratic-Form and Frobenius–Nuclear Matrix Inner-Product Concentration -/

section MatrixConcentration

private lemma l2Norm_sq_eq_sum_sq {p : ℕ} (v : Fin p → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = ∑ i : Fin p, v i ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

private lemma measureReal_compl_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : Set Ω} {δ : ℝ} (hs : NullMeasurableSet s μ)
    (hcompl : μ.real sᶜ ≤ δ) : 1 - δ ≤ μ.real s := by
  linarith [probReal_compl_eq_one_sub₀ hs]

private lemma l2Norm_toLp_sum_sq_le_sq_of_orthonormalCols {n r : ℕ}
    {U : Matrix (Fin n) (Fin r) ℝ} (hU : Uᵀ * U = 1) (x : Fin n → ℝ) :
    ∑ l : Fin r, (∑ i : Fin n, U i l * x i) ^ 2 ≤ ‖WithLp.toLp 2 x‖ ^ 2 := by
  have h1 : ∑ l : Fin r, (∑ i : Fin n, U i l * x i) ^ 2 =
      ‖WithLp.toLp 2 (Uᵀ *ᵥ x)‖ ^ 2 := by
    rw [l2Norm_sq_eq_sum_sq]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [h1]
  have h2 : ‖WithLp.toLp 2 (Uᵀ *ᵥ x)‖ ≤ ‖WithLp.toLp 2 x‖ := by
    open scoped Matrix.Norms.L2Operator in
    have hU_norm : ‖U‖ ≤ 1 := by
      have hUU : ‖Uᴴ * U‖ = ‖U‖ * ‖U‖ := Matrix.l2_opNorm_conjTranspose_mul_self U
      have h1_le : ‖Uᵀ * U‖ ≤ 1 := by
        rw [hU]
        by_cases hr : Nonempty (Fin r)
        · rw [show (1 : Matrix (Fin r) (Fin r) ℝ) = Matrix.diagonal (fun _ ↦ (1 : ℝ)) by
              ext a b; simp [Matrix.one_apply, Matrix.diagonal_apply],
            Matrix.l2_opNorm_diagonal]
          simp
        · rw [not_nonempty_iff] at hr
          have : (1 : Matrix (Fin r) (Fin r) ℝ) = 0 := Subsingleton.elim _ _
          simp [this]
      rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hUU
      rw [hUU] at h1_le
      nlinarith [norm_nonneg U]
    open scoped Matrix.Norms.L2Operator in
    have hUt_norm : ‖Uᵀ‖ ≤ 1 := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.l2_opNorm_conjTranspose U).trans_le hU_norm
    open scoped Matrix.Norms.L2Operator in
    have hmv := Matrix.l2_opNorm_mulVec Uᵀ (WithLp.toLp 2 x)
    exact hmv.trans (mul_le_of_le_one_left (norm_nonneg _) hUt_norm)
  exact pow_le_pow_left₀ (norm_nonneg _) h2 2

private lemma vecMulVec_mulVec_eq {n : ℕ} (u v y : Fin n → ℝ) :
    Matrix.vecMulVec u v *ᵥ y = (v ⬝ᵥ y) • u := by
  ext i
  simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma congruenceMap_vecMulVec {k n : ℕ} (P : Matrix (Fin k) (Fin n) ℝ)
    (u v : Fin n → ℝ) :
    congruenceMap P (Matrix.vecMulVec u v) = Matrix.vecMulVec (P *ᵥ u) (P *ᵥ v) := by
  ext a b
  simp only [congruenceMap_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]
  calc ∑ j : Fin n, (∑ i : Fin n, P a i * (u i * v j)) * P b j
      = ∑ j : Fin n, (∑ i : Fin n, P a i * u i) * (P b j * v j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hs : (∑ i : Fin n, P a i * (u i * v j)) = (∑ i : Fin n, P a i * u i) * v j := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hs, mul_assoc, mul_comm (v j) (P b j)]
    _ = (∑ i : Fin n, P a i * u i) * (∑ j : Fin n, P b j * v j) := by
        rw [← Finset.mul_sum]

/-- Sharp quadratic-form concentration via compact SVD and Bessel's inequality:
for `Q : Matrix (Fin n) (Fin n) ℝ`, `x y : Fin n → ℝ`, and `0 ≤ ε < 1`,
`|xᵀ Pᵀ (P Q Pᵀ) P y - xᵀ Q y| ≤ (2 ε + ε²) ‖x‖_2 ‖y‖_2 ‖Q‖_*`
with probability at least `1 - 8 * Q.rank * exp (-sparseSubgaussianConst * ε^2 * k * γ^2)`. -/
theorem lemma_subgaussian_quadratic_form_sharp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k n : ℕ} {γ : ℝ} {P : Ω → Matrix (Fin k) (Fin n) ℝ}
    (hP : IsSparseSubgaussianProjector μ k n γ P) (Q : Matrix (Fin n) (Fin n) ℝ)
    (x y : Fin n → ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    1 - 8 * (Q.rank : ℝ) * Real.exp (-sparseSubgaussianConst * ε ^ 2 * k * γ ^ 2) ≤
      μ.real {ω |
        |((P ω *ᵥ x) ⬝ᵥ ((P ω * Q * (P ω)ᵀ) *ᵥ (P ω *ᵥ y))) - (x ⬝ᵥ (Q *ᵥ y))| ≤
          (2 * ε + ε ^ 2) * ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ * Matrix.nuclearNorm Q} := by
  have := isProbabilityMeasure_of_isSparseSubgaussianProjector hP
  obtain ⟨U, V, sv, hU, hV, hsv, hQ⟩ := Matrix.exists_compactSVD_pos Q
  let u : Fin Q.rank → Fin n → ℝ := fun l i ↦ U i l
  let v : Fin Q.rank → Fin n → ℝ := fun l j ↦ V j l
  have hQ_norm : Matrix.nuclearNorm Q = ∑ l : Fin Q.rank, sv l := by
    conv_lhs => rw [hQ]
    exact Matrix.nuclearNorm_of_svd hU hV fun l ↦ (hsv l).le
  have hQsum : Q = ∑ l : Fin Q.rank, sv l • Matrix.vecMulVec (u l) (v l) := by
    ext i j
    conv_lhs => rw [hQ]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hs : (∑ a : Fin Q.rank, U i a * Matrix.diagonal sv a l) = U i l * sv l := by
      simp [Matrix.diagonal_apply]
    rw [hs]
    simp only [u, v]
    ring
  have h_decomp_orig (lx ly : Fin n → ℝ) :
      lx ⬝ᵥ (Q *ᵥ ly) = ∑ l : Fin Q.rank, sv l * (lx ⬝ᵥ u l) * (v l ⬝ᵥ ly) := by
    conv_lhs => rw [hQsum]
    rw [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, vecMulVec_mulVec_eq, dotProduct_smul,
      smul_eq_mul]
    ring
  have h_decomp_proj (ω : Ω) :
      (P ω *ᵥ x) ⬝ᵥ ((P ω * Q * (P ω)ᵀ) *ᵥ (P ω *ᵥ y)) =
        ∑ l : Fin Q.rank, sv l * ((P ω *ᵥ x) ⬝ᵥ (P ω *ᵥ u l)) *
          ((P ω *ᵥ v l) ⬝ᵥ (P ω *ᵥ y)) := by
    have hPQP : P ω * Q * (P ω)ᵀ =
        ∑ l : Fin Q.rank, sv l • Matrix.vecMulVec (P ω *ᵥ u l) (P ω *ᵥ v l) := by
      change congruenceMap (P ω) Q = _
      conv_lhs => rw [hQsum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_smul, congruenceMap_vecMulVec]
    rw [hPQP, Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, vecMulVec_mulVec_eq, dotProduct_smul,
      smul_eq_mul]
    ring
  let ev1 (l : Fin Q.rank) : Set Ω := {ω |
    (x ⬝ᵥ u l) - ε * ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 (u l)‖ ≤
      (P ω *ᵥ x) ⬝ᵥ (P ω *ᵥ u l) ∧
    (P ω *ᵥ x) ⬝ᵥ (P ω *ᵥ u l) ≤
      (x ⬝ᵥ u l) + ε * ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 (u l)‖}
  let ev2 (l : Fin Q.rank) : Set Ω := {ω |
    (v l ⬝ᵥ y) - ε * ‖WithLp.toLp 2 (v l)‖ * ‖WithLp.toLp 2 y‖ ≤
      (P ω *ᵥ v l) ⬝ᵥ (P ω *ᵥ y) ∧
    (P ω *ᵥ v l) ⬝ᵥ (P ω *ᵥ y) ≤
      (v l ⬝ᵥ y) + ε * ‖WithLp.toLp 2 (v l)‖ * ‖WithLp.toLp 2 y‖}
  have hmeas_dot (a b : Fin n → ℝ) :
      AEMeasurable (fun ω ↦ (P ω *ᵥ a) ⬝ᵥ (P ω *ᵥ b)) μ := by
    simp only [dotProduct]
    refine Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ ?_
    exact ((measurable_pi_apply i).comp_aemeasurable
      (aemeasurable_mulVec_of_isSparseSubgaussianProjector hP a)).mul
      ((measurable_pi_apply i).comp_aemeasurable
        (aemeasurable_mulVec_of_isSparseSubgaussianProjector hP b))
  have hm1 (l : Fin Q.rank) : NullMeasurableSet (ev1 l) μ :=
    ((hmeas_dot x (u l)).nullMeasurable measurableSet_Ici).inter
      ((hmeas_dot x (u l)).nullMeasurable measurableSet_Iic)
  have hm2 (l : Fin Q.rank) : NullMeasurableSet (ev2 l) μ :=
    ((hmeas_dot (v l) y).nullMeasurable measurableSet_Ici).inter
      ((hmeas_dot (v l) y).nullMeasurable measurableSet_Iic)
  let good : Set Ω := ⋂ l : Fin Q.rank, (ev1 l ∩ ev2 l)
  have hgood_meas : NullMeasurableSet good μ :=
    NullMeasurableSet.iInter fun l ↦ (hm1 l).inter (hm2 l)
  have hu_norm (l : Fin Q.rank) : ‖WithLp.toLp 2 (u l)‖ = 1 := by
    have hkk := congrFun (congrFun hU l) l
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hkk
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
      rw [l2Norm_sq_eq_sum_sq, one_pow]
      simp only [sq, u]; exact hkk)
  have hv_norm (l : Fin Q.rank) : ‖WithLp.toLp 2 (v l)‖ = 1 := by
    have hkk := congrFun (congrFun hV l) l
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hkk
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
      rw [l2Norm_sq_eq_sum_sq, one_pow]
      simp only [sq, v]; exact hkk)
  have hsub : good ⊆ {ω |
      |((P ω *ᵥ x) ⬝ᵥ ((P ω * Q * (P ω)ᵀ) *ᵥ (P ω *ᵥ y))) - (x ⬝ᵥ (Q *ᵥ y))| ≤
        (2 * ε + ε ^ 2) * ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ * Matrix.nuclearNorm Q} := by
    intro ω hω
    simp only [good, Set.mem_iInter, Set.mem_inter_iff, ev1, ev2, Set.mem_ofPred_eq] at hω
    change |((P ω *ᵥ x) ⬝ᵥ ((P ω * Q * (P ω)ᵀ) *ᵥ (P ω *ᵥ y))) - (x ⬝ᵥ (Q *ᵥ y))| ≤
      (2 * ε + ε ^ 2) * ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ * Matrix.nuclearNorm Q
    rw [h_decomp_proj ω, h_decomp_orig x y, ← Finset.sum_sub_distrib]
    have hcs_x (l : Fin Q.rank) : |x ⬝ᵥ u l| ≤ ‖WithLp.toLp 2 x‖ := by
      have h := abs_real_inner_le_norm (WithLp.toLp 2 x) (WithLp.toLp 2 (u l))
      have hin : @inner ℝ _ _ (WithLp.toLp 2 x) (WithLp.toLp 2 (u l)) = x ⬝ᵥ u l := by
        simp [PiLp.inner_apply, dotProduct, mul_comm]
      rwa [hin, hu_norm l, mul_one] at h
    have hcs_y (l : Fin Q.rank) : |v l ⬝ᵥ y| ≤ ‖WithLp.toLp 2 y‖ := by
      have h := abs_real_inner_le_norm (WithLp.toLp 2 (v l)) (WithLp.toLp 2 y)
      have hin : @inner ℝ _ _ (WithLp.toLp 2 (v l)) (WithLp.toLp 2 y) = v l ⬝ᵥ y := by
        simp [PiLp.inner_apply, dotProduct, mul_comm]
      rwa [hin, hv_norm l, one_mul] at h
    have hterm (l : Fin Q.rank) :
        |sv l * ((P ω *ᵥ x) ⬝ᵥ (P ω *ᵥ u l)) * ((P ω *ᵥ v l) ⬝ᵥ (P ω *ᵥ y)) -
            sv l * (x ⬝ᵥ u l) * (v l ⬝ᵥ y)| ≤
          sv l * (2 * ε + ε ^ 2) * ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ := by
      obtain ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩ := hω l
      rw [hu_norm l, mul_one] at h1a h1b
      rw [hv_norm l, mul_one] at h2a h2b
      let a := (P ω *ᵥ x) ⬝ᵥ (P ω *ᵥ u l) - x ⬝ᵥ u l
      let b := (P ω *ᵥ v l) ⬝ᵥ (P ω *ᵥ y) - v l ⬝ᵥ y
      have ha : |a| ≤ ε * ‖WithLp.toLp 2 x‖ := abs_le.mpr ⟨by linarith, by linarith⟩
      have hb : |b| ≤ ε * ‖WithLp.toLp 2 y‖ := abs_le.mpr ⟨by linarith, by linarith⟩
      have hid : sv l * ((P ω *ᵥ x) ⬝ᵥ (P ω *ᵥ u l)) * ((P ω *ᵥ v l) ⬝ᵥ (P ω *ᵥ y)) -
            sv l * (x ⬝ᵥ u l) * (v l ⬝ᵥ y) =
          sv l * (a * (v l ⬝ᵥ y) + (x ⬝ᵥ u l) * b + a * b) := by
        dsimp [a, b]; ring
      rw [hid, abs_mul, abs_of_pos (hsv l)]
      have htri : |a * (v l ⬝ᵥ y) + (x ⬝ᵥ u l) * b + a * b| ≤
          |a| * |v l ⬝ᵥ y| + |x ⬝ᵥ u l| * |b| + |a| * |b| := by
        calc |a * (v l ⬝ᵥ y) + (x ⬝ᵥ u l) * b + a * b|
            ≤ |a * (v l ⬝ᵥ y) + (x ⬝ᵥ u l) * b| + |a * b| := abs_add_le _ _
          _ ≤ |a * (v l ⬝ᵥ y)| + |(x ⬝ᵥ u l) * b| + |a * b| := by gcongr; exact abs_add_le _ _
          _ = |a| * |v l ⬝ᵥ y| + |x ⬝ᵥ u l| * |b| + |a| * |b| := by simp only [abs_mul]
      have hprod : |a| * |v l ⬝ᵥ y| + |x ⬝ᵥ u l| * |b| + |a| * |b| ≤
          (2 * ε + ε ^ 2) * ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ := by
        have h1 : |a| * |v l ⬝ᵥ y| ≤ (ε * ‖WithLp.toLp 2 x‖) * ‖WithLp.toLp 2 y‖ :=
          mul_le_mul ha (hcs_y l) (abs_nonneg _) (mul_nonneg hε0 (norm_nonneg _))
        have h2 : |x ⬝ᵥ u l| * |b| ≤ ‖WithLp.toLp 2 x‖ * (ε * ‖WithLp.toLp 2 y‖) :=
          mul_le_mul (hcs_x l) hb (abs_nonneg _) (norm_nonneg _)
        have h3 : |a| * |b| ≤ (ε * ‖WithLp.toLp 2 x‖) * (ε * ‖WithLp.toLp 2 y‖) :=
          mul_le_mul ha hb (abs_nonneg _) (mul_nonneg hε0 (norm_nonneg _))
        linarith
      calc sv l * |a * (v l ⬝ᵥ y) + (x ⬝ᵥ u l) * b + a * b|
          ≤ sv l * ((2 * ε + ε ^ 2) * ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖) :=
            mul_le_mul_of_nonneg_left (htri.trans hprod) (hsv l).le
        _ = sv l * (2 * ε + ε ^ 2) * ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ := by ring
    calc |∑ l : Fin Q.rank, (sv l * ((P ω *ᵥ x) ⬝ᵥ (P ω *ᵥ u l)) * ((P ω *ᵥ v l) ⬝ᵥ (P ω *ᵥ y)) -
          sv l * (x ⬝ᵥ u l) * (v l ⬝ᵥ y))|
        ≤ ∑ l : Fin Q.rank, |sv l * ((P ω *ᵥ x) ⬝ᵥ (P ω *ᵥ u l)) * ((P ω *ᵥ v l) ⬝ᵥ (P ω *ᵥ y)) -
            sv l * (x ⬝ᵥ u l) * (v l ⬝ᵥ y)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l : Fin Q.rank, sv l * (2 * ε + ε ^ 2) * ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ :=
          Finset.sum_le_sum fun l _ ↦ hterm l
      _ = (2 * ε + ε ^ 2) * ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ * Matrix.nuclearNorm Q := by
          rw [hQ_norm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ by ring
  have hgood_prob :
      1 - 8 * (Q.rank : ℝ) * Real.exp (-sparseSubgaussianConst * ε ^ 2 * k * γ ^ 2) ≤
        μ.real good := by
    refine measureReal_compl_le hgood_meas ?_
    have hcompl_eq : goodᶜ = ⋃ l ∈ (Finset.univ : Finset (Fin Q.rank)),
        ((ev1 l)ᶜ ∪ (ev2 l)ᶜ) := by
      ext ω
      simp only [good, Set.mem_compl_iff, Set.mem_iInter, Set.mem_inter_iff, Set.mem_iUnion,
        Set.mem_union, Finset.mem_univ, not_forall, not_and_or, exists_true_left]
    rw [hcompl_eq]
    have h1_le (l : Fin Q.rank) :
        μ.real (ev1 l)ᶜ ≤ 4 * Real.exp (-sparseSubgaussianConst * ε ^ 2 * k * γ ^ 2) := by
      have h := lemma_subgaussian_vector_inner_product hP x (u l) hε0 hε1
      have hc : μ.real (ev1 l) + μ.real (ev1 l)ᶜ = 1 := by
        have hm := measure_add_measure_compl₀ (hm1 l) (μ := μ)
        have h' := congrArg ENNReal.toReal hm
        rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h'
        simpa [Measure.real] using h'
      linarith
    have h2_le (l : Fin Q.rank) :
        μ.real (ev2 l)ᶜ ≤ 4 * Real.exp (-sparseSubgaussianConst * ε ^ 2 * k * γ ^ 2) := by
      have h := lemma_subgaussian_vector_inner_product hP (v l) y hε0 hε1
      have hc : μ.real (ev2 l) + μ.real (ev2 l)ᶜ = 1 := by
        have hm := measure_add_measure_compl₀ (hm2 l) (μ := μ)
        have h' := congrArg ENNReal.toReal hm
        rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h'
        simpa [Measure.real] using h'
      linarith
    refine (measureReal_biUnion_finset_le Finset.univ _).trans ?_
    calc ∑ l ∈ Finset.univ, μ.real ((ev1 l)ᶜ ∪ (ev2 l)ᶜ)
        ≤ ∑ l ∈ Finset.univ, (μ.real (ev1 l)ᶜ + μ.real (ev2 l)ᶜ) :=
          Finset.sum_le_sum fun l _ ↦ measureReal_union_le _ _
      _ ≤ ∑ _l ∈ Finset.univ, (8 * Real.exp (-sparseSubgaussianConst * ε ^ 2 * k * γ ^ 2)) :=
          Finset.sum_le_sum fun l _ ↦ by linarith [h1_le l, h2_le l]
      _ = 8 * (Q.rank : ℝ) * Real.exp (-sparseSubgaussianConst * ε ^ 2 * k * γ ^ 2) := by
          simp [mul_assoc, mul_comm, mul_left_comm]
  exact hgood_prob.trans (measureReal_mono hsub)

open scoped Matrix.Norms.Frobenius in
/-- Rank-explicit Frobenius version of quadratic-form concentration
(`\label{lemma: sub-gaussian quadratic form}`, repaired with the `√(Q.rank)` factor):
`|xᵀ Pᵀ (P Q Pᵀ) P y - xᵀ Q y| ≤ 3 ε √(Q.rank) ‖x‖_2 ‖y‖_2 ‖Q‖_F` with probability at least
`1 - 8 * Q.rank * exp (-sparseSubgaussianConst * ε^2 * k * γ^2)`. -/
theorem lemma_subgaussian_quadratic_form {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k n : ℕ} {γ : ℝ} {P : Ω → Matrix (Fin k) (Fin n) ℝ}
    (hP : IsSparseSubgaussianProjector μ k n γ P) (Q : Matrix (Fin n) (Fin n) ℝ)
    (x y : Fin n → ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    1 - 8 * (Q.rank : ℝ) * Real.exp (-sparseSubgaussianConst * ε ^ 2 * k * γ ^ 2) ≤
      μ.real {ω |
        |((P ω *ᵥ x) ⬝ᵥ ((P ω * Q * (P ω)ᵀ) *ᵥ (P ω *ᵥ y))) - (x ⬝ᵥ (Q *ᵥ y))| ≤
          3 * ε * √(Q.rank : ℝ) * ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ * ‖Q‖} := by
  have := isProbabilityMeasure_of_isSparseSubgaussianProjector hP
  refine (lemma_subgaussian_quadratic_form_sharp hP Q x y hε0 hε1).trans (measureReal_mono ?_)
  intro ω hω
  rw [Set.mem_ofPred_eq] at hω ⊢
  refine hω.trans ?_
  have h2e : 2 * ε + ε ^ 2 ≤ 3 * ε := by nlinarith
  have hqn : Matrix.nuclearNorm Q ≤ √(Q.rank : ℝ) * ‖Q‖ :=
    Matrix.nuclearNorm_le_sqrt_rank_mul_frobenius Q
  have hxy : 0 ≤ ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  calc (2 * ε + ε ^ 2) * ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ * Matrix.nuclearNorm Q
      ≤ (3 * ε) * ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ * (√(Q.rank : ℝ) * ‖Q‖) := by
        have h1 : (2 * ε + ε ^ 2) * (‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖) ≤
            (3 * ε) * (‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖) :=
          mul_le_mul_of_nonneg_right h2e hxy
        have h2 : (2 * ε + ε ^ 2) * ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ * Matrix.nuclearNorm Q ≤
            (3 * ε * ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖) * Matrix.nuclearNorm Q := by
          calc (2 * ε + ε ^ 2) * ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ * Matrix.nuclearNorm Q
              = ((2 * ε + ε ^ 2) * (‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖)) *
                  Matrix.nuclearNorm Q := by ring
            _ ≤ ((3 * ε) * (‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖)) * Matrix.nuclearNorm Q :=
                mul_le_mul_of_nonneg_right h1 (Matrix.nuclearNorm_nonneg Q)
            _ = (3 * ε * ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖) * Matrix.nuclearNorm Q := by ring
        have h3 : (3 * ε * ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖) * Matrix.nuclearNorm Q ≤
            (3 * ε * ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖) * (√(Q.rank : ℝ) * ‖Q‖) :=
          mul_le_mul_of_nonneg_left hqn (by positivity)
        exact h2.trans h3
    _ = 3 * ε * √(Q.rank : ℝ) * ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ * ‖Q‖ := by ring

open scoped Matrix.Norms.Frobenius in
/-- Sharp matrix inner-product concentration under congruence projection via double compact SVD
and Bessel's inequality: for `A B : Matrix (Fin n) (Fin n) ℝ` and `0 ≤ ε < 1`,
`|⟨P A Pᵀ, P B Pᵀ⟩ - ⟨A, B⟩| ≤ (2 ε ‖A‖_F + ε² ‖A‖_*) ‖B‖_*`
with probability at least
`1 - 8 * A.rank * B.rank * exp (-sparseSubgaussianConst * ε^2 * k * γ^2)`. -/
theorem lemma_frobenius_and_nuclear_bound_sharp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k n : ℕ} {γ : ℝ} {P : Ω → Matrix (Fin k) (Fin n) ℝ}
    (hP : IsSparseSubgaussianProjector μ k n γ P) (A B : Matrix (Fin n) (Fin n) ℝ)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    1 - 8 * (A.rank * B.rank : ℝ) * Real.exp (-sparseSubgaussianConst * ε ^ 2 * k * γ ^ 2) ≤
      μ.real {ω |
        |frobeniusInner (congruenceMap (P ω) A) (congruenceMap (P ω) B) - frobeniusInner A B| ≤
          (2 * ε * ‖A‖ + ε ^ 2 * Matrix.nuclearNorm A) * Matrix.nuclearNorm B} := by
  have := isProbabilityMeasure_of_isSparseSubgaussianProjector hP
  obtain ⟨UA, VA, svA, hUA, hVA, hsvA, hA⟩ := Matrix.exists_compactSVD_pos A
  obtain ⟨UB, VB, svB, hUB, hVB, hsvB, hB⟩ := Matrix.exists_compactSVD_pos B
  let uA : Fin A.rank → Fin n → ℝ := fun r i ↦ UA i r
  let vA : Fin A.rank → Fin n → ℝ := fun r j ↦ VA j r
  let uB : Fin B.rank → Fin n → ℝ := fun s i ↦ UB i s
  let vB : Fin B.rank → Fin n → ℝ := fun s j ↦ VB j s
  have hA_norm : Matrix.nuclearNorm A = ∑ r : Fin A.rank, svA r := by
    conv_lhs => rw [hA]
    exact Matrix.nuclearNorm_of_svd hUA hVA fun r ↦ (hsvA r).le
  have hB_norm : Matrix.nuclearNorm B = ∑ s : Fin B.rank, svB s := by
    conv_lhs => rw [hB]
    exact Matrix.nuclearNorm_of_svd hUB hVB fun s ↦ (hsvB s).le
  have hA_frob_sq : ‖A‖ ^ 2 = ∑ r : Fin A.rank, svA r ^ 2 := by
    rw [← frobeniusInner_self_eq_norm_sq, frobeniusInner_eq_sum]
    have htr : ∑ i : Fin n, ∑ j : Fin n, A i j * A i j = (Aᵀ * A).trace := by
      rw [Finset.sum_comm]
      simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    have hAA : (Aᵀ * A).trace = ∑ r : Fin A.rank, svA r ^ 2 := by
      conv_lhs => rw [hA]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
      calc (VA * ((Matrix.diagonal svA)ᵀ * UAᵀ) * (UA * Matrix.diagonal svA * VAᵀ)).trace
          = (VA * Matrix.diagonal svA * (UAᵀ * UA) * Matrix.diagonal svA * VAᵀ).trace := by
            simp [Matrix.diagonal_transpose, Matrix.mul_assoc]
        _ = (VAᵀ * (VA * Matrix.diagonal svA * Matrix.diagonal svA)).trace := by
            rw [hUA, Matrix.mul_one, Matrix.trace_mul_comm]
        _ = (VAᵀ * VA * Matrix.diagonal (fun r ↦ svA r ^ 2)).trace := by
            simp [Matrix.mul_assoc, sq]
        _ = ∑ r : Fin A.rank, svA r ^ 2 := by
            rw [hVA, Matrix.one_mul, Matrix.trace_diagonal]
    exact htr.trans hAA
  have h_orig : frobeniusInner A B =
      ∑ r : Fin A.rank, ∑ s : Fin B.rank, svA r * svB s * (uA r ⬝ᵥ uB s) * (vA r ⬝ᵥ vB s) := by
    have hAsum : A = ∑ r : Fin A.rank, svA r • Matrix.vecMulVec (uA r) (vA r) := by
      ext i j; conv_lhs => rw [hA]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hs : (∑ a : Fin A.rank, UA i a * Matrix.diagonal svA a r) = UA i r * svA r := by
        simp [Matrix.diagonal_apply]
      rw [hs]; simp only [uA, vA]; ring
    have hBsum : B = ∑ s : Fin B.rank, svB s • Matrix.vecMulVec (uB s) (vB s) := by
      ext i j; conv_lhs => rw [hB]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hs : (∑ b : Fin B.rank, UB i b * Matrix.diagonal svB b s) = UB i s * svB s := by
        simp [Matrix.diagonal_apply]
      rw [hs]; simp only [uB, vB]; ring
    conv_lhs => rw [hAsum, hBsum]
    rw [frobeniusInner_sum_left]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [frobeniusInner_smul_left, frobeniusInner_sum_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [frobeniusInner_smul_right, frobeniusInner_eq_sum]
    simp only [Matrix.vecMulVec_apply, dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have h_proj (ω : Ω) : frobeniusInner (congruenceMap (P ω) A) (congruenceMap (P ω) B) =
      ∑ r : Fin A.rank, ∑ s : Fin B.rank,
        svA r * svB s * ((P ω *ᵥ uA r) ⬝ᵥ (P ω *ᵥ uB s)) *
          ((P ω *ᵥ vA r) ⬝ᵥ (P ω *ᵥ vB s)) := by
    have hAsum : A = ∑ r : Fin A.rank, svA r • Matrix.vecMulVec (uA r) (vA r) := by
      ext i j; conv_lhs => rw [hA]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hs : (∑ a : Fin A.rank, UA i a * Matrix.diagonal svA a r) = UA i r * svA r := by
        simp [Matrix.diagonal_apply]
      rw [hs]; simp only [uA, vA]; ring
    have hBsum : B = ∑ s : Fin B.rank, svB s • Matrix.vecMulVec (uB s) (vB s) := by
      ext i j; conv_lhs => rw [hB]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hs : (∑ b : Fin B.rank, UB i b * Matrix.diagonal svB b s) = UB i s * svB s := by
        simp [Matrix.diagonal_apply]
      rw [hs]; simp only [uB, vB]; ring
    have hPA : congruenceMap (P ω) A =
        ∑ r : Fin A.rank, svA r • Matrix.vecMulVec (P ω *ᵥ uA r) (P ω *ᵥ vA r) := by
      conv_lhs => rw [hAsum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_smul, congruenceMap_vecMulVec]
    have hPB : congruenceMap (P ω) B =
        ∑ s : Fin B.rank, svB s • Matrix.vecMulVec (P ω *ᵥ uB s) (P ω *ᵥ vB s) := by
      conv_lhs => rw [hBsum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [map_smul, congruenceMap_vecMulVec]
    rw [hPA, hPB, frobeniusInner_sum_left]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [frobeniusInner_smul_left, frobeniusInner_sum_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [frobeniusInner_smul_right, frobeniusInner_eq_sum]
    simp only [Matrix.vecMulVec_apply, dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  let evU (r : Fin A.rank) (s : Fin B.rank) : Set Ω := {ω |
    (uA r ⬝ᵥ uB s) - ε * ‖WithLp.toLp 2 (uA r)‖ * ‖WithLp.toLp 2 (uB s)‖ ≤
      (P ω *ᵥ uA r) ⬝ᵥ (P ω *ᵥ uB s) ∧
    (P ω *ᵥ uA r) ⬝ᵥ (P ω *ᵥ uB s) ≤
      (uA r ⬝ᵥ uB s) + ε * ‖WithLp.toLp 2 (uA r)‖ * ‖WithLp.toLp 2 (uB s)‖}
  let evV (r : Fin A.rank) (s : Fin B.rank) : Set Ω := {ω |
    (vA r ⬝ᵥ vB s) - ε * ‖WithLp.toLp 2 (vA r)‖ * ‖WithLp.toLp 2 (vB s)‖ ≤
      (P ω *ᵥ vA r) ⬝ᵥ (P ω *ᵥ vB s) ∧
    (P ω *ᵥ vA r) ⬝ᵥ (P ω *ᵥ vB s) ≤
      (vA r ⬝ᵥ vB s) + ε * ‖WithLp.toLp 2 (vA r)‖ * ‖WithLp.toLp 2 (vB s)‖}
  have hmeas_dot (a b : Fin n → ℝ) :
      AEMeasurable (fun ω ↦ (P ω *ᵥ a) ⬝ᵥ (P ω *ᵥ b)) μ := by
    simp only [dotProduct]
    refine Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ ?_
    exact ((measurable_pi_apply i).comp_aemeasurable
      (aemeasurable_mulVec_of_isSparseSubgaussianProjector hP a)).mul
      ((measurable_pi_apply i).comp_aemeasurable
        (aemeasurable_mulVec_of_isSparseSubgaussianProjector hP b))
  have hmU (r : Fin A.rank) (s : Fin B.rank) : NullMeasurableSet (evU r s) μ :=
    ((hmeas_dot (uA r) (uB s)).nullMeasurable measurableSet_Ici).inter
      ((hmeas_dot (uA r) (uB s)).nullMeasurable measurableSet_Iic)
  have hmV (r : Fin A.rank) (s : Fin B.rank) : NullMeasurableSet (evV r s) μ :=
    ((hmeas_dot (vA r) (vB s)).nullMeasurable measurableSet_Ici).inter
      ((hmeas_dot (vA r) (vB s)).nullMeasurable measurableSet_Iic)
  let good : Set Ω := ⋂ r : Fin A.rank, ⋂ s : Fin B.rank, (evU r s ∩ evV r s)
  have hgood_meas : NullMeasurableSet good μ :=
    NullMeasurableSet.iInter fun r ↦ NullMeasurableSet.iInter fun s ↦ (hmU r s).inter (hmV r s)
  have huA_norm (r : Fin A.rank) : ‖WithLp.toLp 2 (uA r)‖ = 1 := by
    have hkk := congrFun (congrFun hUA r) r
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hkk
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
      rw [l2Norm_sq_eq_sum_sq, one_pow]; simp only [sq, uA]; exact hkk)
  have hvA_norm (r : Fin A.rank) : ‖WithLp.toLp 2 (vA r)‖ = 1 := by
    have hkk := congrFun (congrFun hVA r) r
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hkk
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
      rw [l2Norm_sq_eq_sum_sq, one_pow]; simp only [sq, vA]; exact hkk)
  have huB_norm (s : Fin B.rank) : ‖WithLp.toLp 2 (uB s)‖ = 1 := by
    have hkk := congrFun (congrFun hUB s) s
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hkk
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
      rw [l2Norm_sq_eq_sum_sq, one_pow]; simp only [sq, uB]; exact hkk)
  have hvB_norm (s : Fin B.rank) : ‖WithLp.toLp 2 (vB s)‖ = 1 := by
    have hkk := congrFun (congrFun hVB s) s
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hkk
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
      rw [l2Norm_sq_eq_sum_sq, one_pow]; simp only [sq, vB]; exact hkk)
  have hsub : good ⊆ {ω |
      |frobeniusInner (congruenceMap (P ω) A) (congruenceMap (P ω) B) - frobeniusInner A B| ≤
        (2 * ε * ‖A‖ + ε ^ 2 * Matrix.nuclearNorm A) * Matrix.nuclearNorm B} := by
    intro ω hω
    simp only [good, Set.mem_iInter, Set.mem_inter_iff, evU, evV, Set.mem_ofPred_eq] at hω
    change |frobeniusInner (congruenceMap (P ω) A) (congruenceMap (P ω) B) - frobeniusInner A B| ≤
      (2 * ε * ‖A‖ + ε ^ 2 * Matrix.nuclearNorm A) * Matrix.nuclearNorm B
    rw [h_proj ω, h_orig, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    have houter :
        |∑ s : Fin B.rank, ∑ r : Fin A.rank,
          (svA r * svB s * ((P ω *ᵥ uA r) ⬝ᵥ (P ω *ᵥ uB s)) *
            ((P ω *ᵥ vA r) ⬝ᵥ (P ω *ᵥ vB s)) -
          svA r * svB s * (uA r ⬝ᵥ uB s) * (vA r ⬝ᵥ vB s))| ≤
        ∑ s : Fin B.rank, svB s * (2 * ε * ‖A‖ + ε ^ 2 * Matrix.nuclearNorm A) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
      have hterm_s :
          |∑ r : Fin A.rank,
            (svA r * svB s * ((P ω *ᵥ uA r) ⬝ᵥ (P ω *ᵥ uB s)) *
              ((P ω *ᵥ vA r) ⬝ᵥ (P ω *ᵥ vB s)) -
            svA r * svB s * (uA r ⬝ᵥ uB s) * (vA r ⬝ᵥ vB s))| ≤
          svB s * ∑ r : Fin A.rank,
            svA r * (ε * |vA r ⬝ᵥ vB s| + ε * |uA r ⬝ᵥ uB s| + ε ^ 2) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun r _ ↦ ?_
        obtain ⟨⟨hU1, hU2⟩, ⟨hV1, hV2⟩⟩ := hω r s
        rw [huA_norm r, huB_norm s, mul_one, mul_one] at hU1 hU2
        rw [hvA_norm r, hvB_norm s, mul_one, mul_one] at hV1 hV2
        let a := (P ω *ᵥ uA r) ⬝ᵥ (P ω *ᵥ uB s) - uA r ⬝ᵥ uB s
        let b := (P ω *ᵥ vA r) ⬝ᵥ (P ω *ᵥ vB s) - vA r ⬝ᵥ vB s
        have ha : |a| ≤ ε := abs_le.mpr ⟨by linarith, by linarith⟩
        have hb : |b| ≤ ε := abs_le.mpr ⟨by linarith, by linarith⟩
        have hid : svA r * svB s * ((P ω *ᵥ uA r) ⬝ᵥ (P ω *ᵥ uB s)) *
              ((P ω *ᵥ vA r) ⬝ᵥ (P ω *ᵥ vB s)) -
              svA r * svB s * (uA r ⬝ᵥ uB s) * (vA r ⬝ᵥ vB s) =
            svB s * (svA r * (a * (vA r ⬝ᵥ vB s) + (uA r ⬝ᵥ uB s) * b + a * b)) := by
          dsimp [a, b]; ring
        rw [hid, abs_mul, abs_of_pos (hsvB s)]
        refine mul_le_mul_of_nonneg_left ?_ (hsvB s).le
        rw [abs_mul, abs_of_pos (hsvA r)]
        refine mul_le_mul_of_nonneg_left ?_ (hsvA r).le
        calc |a * (vA r ⬝ᵥ vB s) + (uA r ⬝ᵥ uB s) * b + a * b|
            ≤ |a * (vA r ⬝ᵥ vB s) + (uA r ⬝ᵥ uB s) * b| + |a * b| := abs_add_le _ _
          _ ≤ |a * (vA r ⬝ᵥ vB s)| + |(uA r ⬝ᵥ uB s) * b| + |a * b| := by
              gcongr; exact abs_add_le _ _
          _ = |a| * |vA r ⬝ᵥ vB s| + |uA r ⬝ᵥ uB s| * |b| + |a| * |b| := by
              simp only [abs_mul]
          _ ≤ ε * |vA r ⬝ᵥ vB s| + |uA r ⬝ᵥ uB s| * ε + ε * ε := by
              gcongr
          _ = ε * |vA r ⬝ᵥ vB s| + ε * |uA r ⬝ᵥ uB s| + ε ^ 2 := by ring
      refine hterm_s.trans (mul_le_mul_of_nonneg_left ?_ (hsvB s).le)
      have hbessel_u : ∑ r : Fin A.rank, (uA r ⬝ᵥ uB s) ^ 2 ≤ 1 := by
        have h := l2Norm_toLp_sum_sq_le_sq_of_orthonormalCols hUA (uB s)
        rwa [huB_norm s, one_pow] at h
      have hbessel_v : ∑ r : Fin A.rank, (vA r ⬝ᵥ vB s) ^ 2 ≤ 1 := by
        have h := l2Norm_toLp_sum_sq_le_sq_of_orthonormalCols hVA (vB s)
        rwa [hvB_norm s, one_pow] at h
      have hcs_u : ∑ r : Fin A.rank, svA r * |uA r ⬝ᵥ uB s| ≤ ‖A‖ := by
        have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ svA (fun r ↦ |uA r ⬝ᵥ uB s|)
        have h1 : √(∑ r : Fin A.rank, svA r ^ 2) = ‖A‖ := by
          rw [← hA_frob_sq, Real.sqrt_sq (norm_nonneg _)]
        have h2 : √(∑ r : Fin A.rank, |uA r ⬝ᵥ uB s| ^ 2) ≤ 1 := by
          simp_rw [sq_abs]
          exact (Real.sqrt_le_one).mpr hbessel_u
        calc ∑ r : Fin A.rank, svA r * |uA r ⬝ᵥ uB s|
            ≤ √(∑ r : Fin A.rank, svA r ^ 2) * √(∑ r : Fin A.rank, |uA r ⬝ᵥ uB s| ^ 2) := h
          _ ≤ ‖A‖ * 1 := by rw [h1]; exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
          _ = ‖A‖ := mul_one _
      have hcs_v : ∑ r : Fin A.rank, svA r * |vA r ⬝ᵥ vB s| ≤ ‖A‖ := by
        have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ svA (fun r ↦ |vA r ⬝ᵥ vB s|)
        have h1 : √(∑ r : Fin A.rank, svA r ^ 2) = ‖A‖ := by
          rw [← hA_frob_sq, Real.sqrt_sq (norm_nonneg _)]
        have h2 : √(∑ r : Fin A.rank, |vA r ⬝ᵥ vB s| ^ 2) ≤ 1 := by
          simp_rw [sq_abs]
          exact (Real.sqrt_le_one).mpr hbessel_v
        calc ∑ r : Fin A.rank, svA r * |vA r ⬝ᵥ vB s|
            ≤ √(∑ r : Fin A.rank, svA r ^ 2) * √(∑ r : Fin A.rank, |vA r ⬝ᵥ vB s| ^ 2) := h
          _ ≤ ‖A‖ * 1 := by rw [h1]; exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
          _ = ‖A‖ := mul_one _
      calc ∑ r : Fin A.rank, svA r * (ε * |vA r ⬝ᵥ vB s| + ε * |uA r ⬝ᵥ uB s| + ε ^ 2)
          = ε * (∑ r : Fin A.rank, svA r * |vA r ⬝ᵥ vB s|) +
              ε * (∑ r : Fin A.rank, svA r * |uA r ⬝ᵥ uB s|) +
              ε ^ 2 * ∑ r : Fin A.rank, svA r := by
            have hd : ∑ r : Fin A.rank,
                  svA r * (ε * |vA r ⬝ᵥ vB s| + ε * |uA r ⬝ᵥ uB s| + ε ^ 2) =
                (∑ r : Fin A.rank, ε * (svA r * |vA r ⬝ᵥ vB s|)) +
                  (∑ r : Fin A.rank, ε * (svA r * |uA r ⬝ᵥ uB s|)) +
                  (∑ r : Fin A.rank, ε ^ 2 * svA r) := by
              rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun r _ ↦ by ring
            rw [hd, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ ε * ‖A‖ + ε * ‖A‖ + ε ^ 2 * Matrix.nuclearNorm A := by
            rw [← hA_norm]
            gcongr
        _ = 2 * ε * ‖A‖ + ε ^ 2 * Matrix.nuclearNorm A := by ring
    refine houter.trans_eq ?_
    rw [← Finset.sum_mul, hB_norm, mul_comm]
  have hgood_prob :
      1 - 8 * (A.rank * B.rank : ℝ) * Real.exp (-sparseSubgaussianConst * ε ^ 2 * k * γ ^ 2) ≤
        μ.real good := by
    refine measureReal_compl_le hgood_meas ?_
    have hcompl_eq : goodᶜ = ⋃ r : Fin A.rank, ⋃ s : Fin B.rank, ((evU r s)ᶜ ∪ (evV r s)ᶜ) := by
      simp only [good, Set.compl_iInter, Set.compl_inter]
    rw [hcompl_eq]
    have hU_le (r : Fin A.rank) (s : Fin B.rank) :
        μ.real (evU r s)ᶜ ≤ 4 * Real.exp (-sparseSubgaussianConst * ε ^ 2 * k * γ ^ 2) := by
      have h := lemma_subgaussian_vector_inner_product hP (uA r) (uB s) hε0 hε1
      have hc : μ.real (evU r s) + μ.real (evU r s)ᶜ = 1 := by
        have hm := measure_add_measure_compl₀ (hmU r s) (μ := μ)
        have h' := congrArg ENNReal.toReal hm
        rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h'
        simpa [Measure.real] using h'
      linarith
    have hV_le (r : Fin A.rank) (s : Fin B.rank) :
        μ.real (evV r s)ᶜ ≤ 4 * Real.exp (-sparseSubgaussianConst * ε ^ 2 * k * γ ^ 2) := by
      have h := lemma_subgaussian_vector_inner_product hP (vA r) (vB s) hε0 hε1
      have hc : μ.real (evV r s) + μ.real (evV r s)ᶜ = 1 := by
        have hm := measure_add_measure_compl₀ (hmV r s) (μ := μ)
        have h' := congrArg ENNReal.toReal hm
        rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h'
        simpa [Measure.real] using h'
      linarith
    have hinner_le (r : Fin A.rank) :
        μ.real (⋃ s ∈ (Finset.univ : Finset (Fin B.rank)), ((evU r s)ᶜ ∪ (evV r s)ᶜ)) ≤
          ∑ _s ∈ (Finset.univ : Finset (Fin B.rank)),
            (8 * Real.exp (-sparseSubgaussianConst * ε ^ 2 * k * γ ^ 2)) := by
      refine (measureReal_biUnion_finset_le Finset.univ _).trans ?_
      refine Finset.sum_le_sum fun s _ ↦ ?_
      refine (measureReal_union_le _ _).trans ?_
      linarith [hU_le r s, hV_le r s]
    have houter_le :
        μ.real (⋃ r ∈ (Finset.univ : Finset (Fin A.rank)),
            ⋃ s ∈ (Finset.univ : Finset (Fin B.rank)), ((evU r s)ᶜ ∪ (evV r s)ᶜ)) ≤
          ∑ r ∈ (Finset.univ : Finset (Fin A.rank)),
            μ.real (⋃ s ∈ (Finset.univ : Finset (Fin B.rank)), ((evU r s)ᶜ ∪ (evV r s)ᶜ)) :=
      measureReal_biUnion_finset_le Finset.univ _
    have heq_set :
        (⋃ r : Fin A.rank, ⋃ s : Fin B.rank, ((evU r s)ᶜ ∪ (evV r s)ᶜ)) =
        (⋃ r ∈ (Finset.univ : Finset (Fin A.rank)),
          ⋃ s ∈ (Finset.univ : Finset (Fin B.rank)), ((evU r s)ᶜ ∪ (evV r s)ᶜ)) := by
      ext ω
      simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left]
    rw [heq_set]
    refine houter_le.trans ?_
    refine (Finset.sum_le_sum fun r _ ↦ hinner_le r).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  exact hgood_prob.trans (measureReal_mono hsub)

open scoped Matrix.Norms.Frobenius in
/-- Rank-scaled sparse sub-Gaussian matrix inner-product concentration
(`\label{lemma: frobenious and nuclear bound}`):
when `ε * √(A.rank) ≤ 1`,
`|⟨P A Pᵀ, P B Pᵀ⟩ - ⟨A, B⟩| ≤ 3 ε ‖A‖_F ‖B‖_*` holds with probability at least
`1 - 8 * A.rank * B.rank * exp (-sparseSubgaussianConst * ε^2 * k * γ^2)`. -/
theorem lemma_frobenius_and_nuclear_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k n : ℕ} {γ : ℝ} {P : Ω → Matrix (Fin k) (Fin n) ℝ}
    (hP : IsSparseSubgaussianProjector μ k n γ P) (A B : Matrix (Fin n) (Fin n) ℝ)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hεr : ε * √(A.rank : ℝ) ≤ 1) :
    1 - 8 * (A.rank * B.rank : ℝ) * Real.exp (-sparseSubgaussianConst * ε ^ 2 * k * γ ^ 2) ≤
      μ.real {ω |
        |frobeniusInner (congruenceMap (P ω) A) (congruenceMap (P ω) B) - frobeniusInner A B| ≤
          3 * ε * ‖A‖ * Matrix.nuclearNorm B} := by
  have := isProbabilityMeasure_of_isSparseSubgaussianProjector hP
  refine (lemma_frobenius_and_nuclear_bound_sharp hP A B hε0 hε1).trans (measureReal_mono ?_)
  intro ω hω
  rw [Set.mem_ofPred_eq] at hω ⊢
  refine hω.trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Matrix.nuclearNorm_nonneg B)
  have han : Matrix.nuclearNorm A ≤ √(A.rank : ℝ) * ‖A‖ :=
    Matrix.nuclearNorm_le_sqrt_rank_mul_frobenius A
  calc 2 * ε * ‖A‖ + ε ^ 2 * Matrix.nuclearNorm A
      ≤ 2 * ε * ‖A‖ + ε ^ 2 * (√(A.rank : ℝ) * ‖A‖) := by gcongr
    _ = 2 * ε * ‖A‖ + ε * (ε * √(A.rank : ℝ)) * ‖A‖ := by ring
    _ ≤ 2 * ε * ‖A‖ + ε * 1 * ‖A‖ := by
        have h1 : ε * (ε * √(A.rank : ℝ)) ≤ ε * 1 := mul_le_mul_of_nonneg_left hεr hε0
        have h2 : ε * (ε * √(A.rank : ℝ)) * ‖A‖ ≤ ε * 1 * ‖A‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        linarith
    _ = 3 * ε * ‖A‖ := by ring

end MatrixConcentration

/-! ### 2. Impossibility of Pure Frobenius Matrix Sketching via Positive Maps -/

section NegativeFrobeniusSketching

open scoped Matrix.Norms.Frobenius in
/-- Deterministic linear-algebraic impossibility core of Bluhm–Stilck França–Poirion
(`\label{thm: negative result frobenious norm}`): any positive linear map
`Φ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin k) (Fin k) ℝ` preserving Frobenius norms up to
relative error `ε < 1` on `{I_n} ∪ {e_i e_iᵀ}` forces `(1 - ε) * n ≤ (1 + ε) * k`. -/
theorem thm_negative_result_frobenius_norm_linear
    {k n : ℕ} (Φ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin k) (Fin k) ℝ)
    (hpos : ∀ X : Matrix (Fin n) (Fin n) ℝ, X.PosSemidef → (Φ X).PosSemidef)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (happrox : ∀ X ∈ ({(1 : Matrix (Fin n) (Fin n) ℝ)} ∪
        Finset.image (fun i : Fin n ↦ Matrix.single i i (1 : ℝ)) Finset.univ :
        Finset (Matrix (Fin n) (Fin n) ℝ)),
      |frobeniusInner (Φ X) (Φ X) - frobeniusInner X X| ≤ ε * ‖X‖ ^ 2) :
    (1 - ε) * (n : ℝ) ≤ (1 + ε) * (k : ℝ) := by
  by_cases hn : n = 0
  · subst hn; simp only [CharP.cast_eq_zero, mul_zero]; positivity
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    let E : Fin n → Matrix (Fin n) (Fin n) ℝ := fun i ↦ Matrix.single i i (1 : ℝ)
    have hE_psd (i : Fin n) : (E i).PosSemidef := by
      have heq : E i = Matrix.vecMulVec (Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) := by
        ext a b
        simp only [E, Matrix.single_apply, Matrix.vecMulVec_apply, Pi.single_apply]
        by_cases ha : a = i <;> by_cases hb : b = i
        · subst ha hb; simp only [and_self, ↓reduceIte, mul_one]
        · have hb' : ¬(i = b) := fun h ↦ hb h.symm
          simp only [ha, hb', and_false, ↓reduceIte, mul_ite, mul_one, mul_zero]
          exact (ite_eq_right_iff.mpr fun h ↦ absurd h hb).symm
        · have ha' : ¬(i = a) := fun h ↦ ha h.symm
          simp only [ha', false_and, ↓reduceIte]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha, zero_mul]
        · have ha' : ¬(i = a) := fun h ↦ ha h.symm
          simp only [ha', false_and, ↓reduceIte]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha, zero_mul]
      rw [heq]
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
      · rw [Matrix.isHermitian_iff_isSymm]; ext a b
        simp [Matrix.vecMulVec_apply, mul_comm]
      · simp only [star_trivial, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct]
        have hsum (a : Fin n) :
            (∑ b : Fin n, Pi.single (M := fun _ ↦ ℝ) i 1 a *
              Pi.single (M := fun _ ↦ ℝ) i 1 b * x b) =
            Pi.single (M := fun _ ↦ ℝ) i 1 a * x i := by
          simp_rw [mul_assoc, ← Finset.mul_sum]
          congr 1
          simp [Pi.single_apply]
        simp_rw [hsum]
        have htot :
            (∑ a : Fin n, x a * (Pi.single (M := fun _ ↦ ℝ) i 1 a * x i)) = x i * x i := by
          simp [Pi.single_apply]
        rw [htot]
        exact mul_self_nonneg _
    have hE_frob (i : Fin n) : ‖E i‖ = 1 := by
      have h1 : ‖E i‖ ^ 2 = 1 := by
        rw [← frobeniusInner_self_eq_norm_sq, frobeniusInner_eq_sum]
        have he1 (a : Fin n) :
            ∑ b : Fin n, E i a b * E i a b = if a = i then (1 : ℝ) else 0 := by
          by_cases ha : a = i
          · subst ha; simp [E, Matrix.single_apply]
          · simp only [E, Matrix.single_apply]
            have hzero : ∑ b : Fin n, (if i = a ∧ i = b then (1 : ℝ) else 0) *
                (if i = a ∧ i = b then (1 : ℝ) else 0) = 0 := by
              refine Finset.sum_eq_zero fun b _ ↦ ?_
              have hne : ¬(i = a ∧ i = b) := fun ⟨hia, _⟩ ↦ ha hia.symm
              simp [hne]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha]
            exact hzero
        simp_rw [he1]
        simp
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using h1)
    have hE_norm_sq (i : Fin n) : 1 - ε ≤ ‖Φ (E i)‖ ^ 2 := by
      have hmem : E i ∈ ({(1 : Matrix (Fin n) (Fin n) ℝ)} ∪
          Finset.image (fun j : Fin n ↦ Matrix.single j j (1 : ℝ)) Finset.univ :
          Finset (Matrix (Fin n) (Fin n) ℝ)) :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      have hap := happrox (E i) hmem
      rw [frobeniusInner_self_eq_norm_sq, frobeniusInner_self_eq_norm_sq, hE_frob i, one_pow,
        mul_one] at hap
      linarith [(abs_le.mp hap).1]
    have h_frob_le_trace {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosSemidef) :
        ‖M‖ ≤ M.trace := by
      have hM_symm : M.IsHermitian := hM.isHermitian
      let U : Matrix (Fin k) (Fin k) ℝ := hM_symm.eigenvectorUnitary
      let ev : Fin k → ℝ := hM_symm.eigenvalues
      have hev_nonneg : ∀ a : Fin k, 0 ≤ ev a := hM.eigenvalues_nonneg
      have hM_eq : M = U * Matrix.diagonal ev * Uᵀ := by
        have hU := hM_symm.spectral_theorem
        rw [Unitary.conjStarAlgAut_apply] at hU
        have hdiag : (RCLike.ofReal ∘ hM_symm.eigenvalues : Fin k → ℝ) = ev := rfl
        have hstar : (star (hM_symm.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)) = Uᵀ := rfl
        rw [hdiag] at hU
        exact hU.trans (by simp [U, hstar])
      have hU_orth : Uᵀ * U = 1 := by
        have hm : (Uᵀ * U : Matrix (Fin k) (Fin k) ℝ) = star (U : Matrix (Fin k) (Fin k) ℝ) * U :=
          rfl
        rw [hm]
        exact (Matrix.mem_unitaryGroup_iff'.mp hM_symm.eigenvectorUnitary.prop)
      have htr : M.trace = ∑ a : Fin k, ev a := by
        rw [hM_eq]
        calc (U * Matrix.diagonal ev * Uᵀ).trace
            = (Uᵀ * (U * Matrix.diagonal ev)).trace := Matrix.trace_mul_comm _ _
          _ = (Uᵀ * U * Matrix.diagonal ev).trace := by simp [Matrix.mul_assoc]
          _ = ∑ a : Fin k, ev a := by rw [hU_orth, Matrix.one_mul, Matrix.trace_diagonal]
      have hfn : ‖M‖ ^ 2 = ∑ a : Fin k, ev a ^ 2 := by
        rw [← frobeniusInner_self_eq_norm_sq, frobeniusInner_eq_sum]
        have htr2 : ∑ a : Fin k, ∑ b : Fin k, M a b * M a b = (Mᵀ * M).trace := by
          rw [Finset.sum_comm]
          simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
        have hMM : (Mᵀ * M).trace = ∑ a : Fin k, ev a ^ 2 := by
          conv_lhs => rw [hM_eq]
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
          calc (U * ((Matrix.diagonal ev)ᵀ * Uᵀ) * (U * Matrix.diagonal ev * Uᵀ)).trace
              = (U * Matrix.diagonal ev * (Uᵀ * U) * Matrix.diagonal ev * Uᵀ).trace := by
                simp [Matrix.diagonal_transpose, Matrix.mul_assoc]
            _ = (Uᵀ * (U * Matrix.diagonal ev * Matrix.diagonal ev)).trace := by
                rw [hU_orth, Matrix.mul_one, Matrix.trace_mul_comm]
            _ = (Uᵀ * U * Matrix.diagonal (fun a ↦ ev a ^ 2)).trace := by
                simp [Matrix.mul_assoc, sq]
            _ = ∑ a : Fin k, ev a ^ 2 := by
                rw [hU_orth, Matrix.one_mul, Matrix.trace_diagonal]
        exact htr2.trans hMM
      rw [htr]
      refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun a _ ↦ hev_nonneg a)
      rw [hfn]
      clear hM_eq hU_orth htr hfn
      induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
      | empty => simp
      | insert a s has ih =>
        rw [Finset.sum_insert has, Finset.sum_insert has, add_sq]
        have ha : 0 ≤ ev a := hev_nonneg a
        have hs : 0 ≤ ∑ b ∈ s, ev b := Finset.sum_nonneg fun b _ ↦ hev_nonneg b
        nlinarith
    have hsum_E : ∑ i : Fin n, E i = 1 := by
      ext a b
      simp only [E, Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; simp [eq_comm]
      · simp [hab]
    have h_lhs : (n : ℝ) * √(1 - ε) ≤ (Φ (1 : Matrix (Fin n) (Fin n) ℝ)).trace := by
      have htr_sum : (Φ (1 : Matrix (Fin n) (Fin n) ℝ)).trace = ∑ i : Fin n, (Φ (E i)).trace := by
        rw [← hsum_E, map_sum]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.sum_apply]
        exact Finset.sum_comm
      rw [htr_sum]
      calc (n : ℝ) * √(1 - ε)
          = ∑ _i : Fin n, √(1 - ε) := by simp
        _ ≤ ∑ i : Fin n, ‖Φ (E i)‖ := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hE_norm_sq i⟩
        _ ≤ ∑ i : Fin n, (Φ (E i)).trace :=
            Finset.sum_le_sum fun i _ ↦ h_frob_le_trace (hpos (E i) (hE_psd i))
    have h_trace_I : (Φ (1 : Matrix (Fin n) (Fin n) ℝ)).trace ≤
        √(k : ℝ) * ‖Φ (1 : Matrix (Fin n) (Fin n) ℝ)‖ := by
      have htr_inner : (Φ (1 : Matrix (Fin n) (Fin n) ℝ)).trace =
          frobeniusInner (1 : Matrix (Fin k) (Fin k) ℝ) (Φ (1 : Matrix (Fin n) (Fin n) ℝ)) := by
        rw [frobeniusInner_def, Matrix.transpose_one, Matrix.one_mul]
      rw [htr_inner, frobeniusInner_eq_inner]
      have hcs := abs_real_inner_le_norm (1 : Matrix (Fin k) (Fin k) ℝ)
        (Φ (1 : Matrix (Fin n) (Fin n) ℝ))
      have hIk : ‖(1 : Matrix (Fin k) (Fin k) ℝ)‖ = √(k : ℝ) := by
        have hsq : ‖(1 : Matrix (Fin k) (Fin k) ℝ)‖ ^ 2 = k := by
          rw [← frobeniusInner_self_eq_norm_sq, frobeniusInner_eq_sum]
          simp [Matrix.one_apply]
        rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
      exact (le_abs_self _).trans (hcs.trans_eq (by rw [hIk]))
    have hI_frob : ‖Φ (1 : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 ≤ (1 + ε) * (n : ℝ) := by
      have hmem : (1 : Matrix (Fin n) (Fin n) ℝ) ∈ ({(1 : Matrix (Fin n) (Fin n) ℝ)} ∪
          Finset.image (fun j : Fin n ↦ Matrix.single j j (1 : ℝ)) Finset.univ :
          Finset (Matrix (Fin n) (Fin n) ℝ)) :=
        Finset.mem_union_left _ (Finset.mem_singleton_self _)
      have hap := happrox 1 hmem
      have h1_sq : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 = n := by
        rw [← frobeniusInner_self_eq_norm_sq, frobeniusInner_eq_sum]
        simp [Matrix.one_apply]
      rw [frobeniusInner_self_eq_norm_sq, frobeniusInner_self_eq_norm_sq, h1_sq] at hap
      linarith [(abs_le.mp hap).2]
    have h_ineq : (n : ℝ) * √(1 - ε) ≤ √((1 + ε) * (n : ℝ) * (k : ℝ)) := by
      have h_norm : ‖Φ (1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ √((1 + ε) * (n : ℝ)) :=
        Real.le_sqrt_of_sq_le hI_frob
      calc (n : ℝ) * √(1 - ε)
          ≤ (Φ (1 : Matrix (Fin n) (Fin n) ℝ)).trace := h_lhs
        _ ≤ √(k : ℝ) * ‖Φ (1 : Matrix (Fin n) (Fin n) ℝ)‖ := h_trace_I
        _ ≤ √(k : ℝ) * √((1 + ε) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left h_norm (Real.sqrt_nonneg _)
        _ = √((1 + ε) * (n : ℝ) * (k : ℝ)) := by
            rw [← Real.sqrt_mul (Nat.cast_nonneg k)]; congr 1; ring
    have hsq_ineq : ((n : ℝ) * √(1 - ε)) ^ 2 ≤ (√((1 + ε) * (n : ℝ) * (k : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h_ineq 2
    rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by positivity)] at hsq_ineq
    have hcancel : (n : ℝ) * ((1 - ε) * (n : ℝ)) ≤ (n : ℝ) * ((1 + ε) * (k : ℝ)) := by
      linarith
    exact le_of_mul_le_mul_left hcancel hn_pos

open scoped Matrix.Norms.Frobenius in
/-- Positive-probability Frobenius sketching lower bound: if a random projection `P` preserves
Frobenius inner products within `0 ≤ ε < 1 / 4` on `{I_n} ∪ {e_i e_iᵀ}` with strictly positive
probability, then `(3 / 5) * n ≤ k` (`k = Ω(n)`). -/
theorem thm_negative_result_frobenius_norm
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {k n : ℕ}
    (P : Ω → Matrix (Fin k) (Fin n) ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 4)
    (hprob : 0 < μ {ω | ∀ X ∈ ({(1 : Matrix (Fin n) (Fin n) ℝ)} ∪
        Finset.image (fun i : Fin n ↦ Matrix.single i i (1 : ℝ)) Finset.univ :
        Finset (Matrix (Fin n) (Fin n) ℝ)),
      |frobeniusInner (congruenceMap (P ω) X) (congruenceMap (P ω) X) -
          frobeniusInner X X| ≤ ε * ‖X‖ ^ 2}) :
    (3 / 5 : ℝ) * (n : ℝ) ≤ (k : ℝ) := by
  have hne : ({ω | ∀ X ∈ ({(1 : Matrix (Fin n) (Fin n) ℝ)} ∪
      Finset.image (fun i : Fin n ↦ Matrix.single i i (1 : ℝ)) Finset.univ :
      Finset (Matrix (Fin n) (Fin n) ℝ)),
    |frobeniusInner (congruenceMap (P ω) X) (congruenceMap (P ω) X) -
        frobeniusInner X X| ≤ ε * ‖X‖ ^ 2} : Set Ω).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, measure_empty] at hprob
    exact lt_irrefl 0 hprob
  obtain ⟨ω, hω⟩ := hne
  have hlin := thm_negative_result_frobenius_norm_linear (congruenceMap (P ω))
    (fun _ hX ↦ PosSemidef.congruenceMap hX) hε0 (by linarith) hω
  have h1 : (3 / 5 : ℝ) * (n : ℝ) ≤ ((1 - ε) / (1 + ε)) * (n : ℝ) := by
    have hfrac : (3 / 5 : ℝ) ≤ (1 - ε) / (1 + ε) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    exact mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg n)
  have h2 : ((1 - ε) / (1 + ε)) * (n : ℝ) ≤ (k : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    linarith
  exact h1.trans h2

end NegativeFrobeniusSketching

end Papers.arxiv_2406_14249
