module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Galligo, Joseph Najnudel, Truong Vu,
   "Anti-concentration applied to roots of randomized derivatives of polynomials",
   arXiv:2404.12472, https://arxiv.org/abs/2404.12472, DOI: https://doi.org/10.1214/24-ejp1180.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.HaarMinor
public import Papers.arxiv_2404_12472.Models

import TauCeti.Probability.Distributions.Dirichlet.Factorization

/-!
# Structural Remarks: Random Matrix Minors, Limiting `β`, and Unit-Circle Interlacing

This module formalizes the structural remarks in Section 1 of Galligo--Najnudel--Vu
(*Anti-concentration applied to roots of randomized derivatives of polynomials*,
`arXiv:2404.12472`):

1. **Random matrix top-left minor interpretation (`rmk_evalue_minors_*`)**:
   for `β = 2` (`U(m + 1)`) and `β = 1` (`O(m + 1)`), the eigenvalues of the `(m × m)` top-left
   principal minor of `Uᴴ diag(λ) U` are the roots of `usualRandDerivPoly` with column squared
   moduli weights, and their empirical eigenvalue measure coincides in distribution with
   `usualDerivMeasure` under i.i.d. `Gamma(β / 2, 1)` weights (`rmk:e-value_minors`).
2. **Limiting cases `β = ∞` and `β = 0` (`usualRandDerivPoly_const_inv`,
   `circularRandDerivPoly_const_inv`, `rmk_beta_zero_point_removal_*`)**:
   at `γ_k = n⁻¹` (`β = ∞`), `usualRandDerivPoly` and `circularRandDerivPoly` reduce to `n⁻¹ P_n'`
   and `2 n⁻¹ (z P_n' - (n / 2) P_n)`; in the `β = 0` point-removal process removing `m(n) = o(n)`
   points preserves almost sure weak convergence.
3. **Circular unit-circle geometry and interlacing (`rmk_con_re_eq_zero`, `rmk_con_cot_identity`,
   `rmk_con_interlacing_roots`)**:
   for distinct points on the unit circle and positive weights, `∑ k, w_k (Z_k + z) / (Z_k - z)`
   is purely imaginary on the unit circle, admits the cotangent representation, and all `n` roots of
   `circularRandDerivPoly` lie on the unit circle and strictly interlace the initial points
   (`rmk:con`).

## Main declarations

* `Papers.arxiv_2404_12472.rmk_evalue_minors_charpoly_unitary`,
  `Papers.arxiv_2404_12472.rmk_evalue_minors_det_submatrix_unitary`,
  `Papers.arxiv_2404_12472.rmk_evalue_minors_law_unitary`,
  `Papers.arxiv_2404_12472.rmk_evalue_minors_law_orthogonal`.
* `Papers.arxiv_2404_12472.usualRandDerivPoly_const_inv`,
  `Papers.arxiv_2404_12472.circularRandDerivPoly_const_inv`,
  `Papers.arxiv_2404_12472.rmk_beta_zero_point_removal_bound`,
  `Papers.arxiv_2404_12472.rmk_beta_zero_point_removal_tendsto`.
* `Papers.arxiv_2404_12472.rmk_con_re_eq_zero`, `Papers.arxiv_2404_12472.rmk_con_cot_identity`,
  `Papers.arxiv_2404_12472.rmk_con_interlacing_roots`.

## Source correspondence

* `rmk:e-value_minors` (lines 121–142 of
  `anti-concentration_randomized_derivative_4.tex`):
  `rmk_evalue_minors_*`.
* Limiting cases `β = ∞` and `β = 0` (lines 143–145): `usualRandDerivPoly_const_inv`,
  `circularRandDerivPoly_const_inv`, `rmk_beta_zero_point_removal_*`.
* `rmk:con` (lines 192–217): `rmk_con_re_eq_zero`, `rmk_con_cot_identity`,
  `rmk_con_interlacing_roots`.

## Formalization Notes

None (benign overall `-1` sign convention between line 147 and line 152 noted in
`circularRandDerivPoly_eval_eq_neg_mul_sum` and `README.md`).
-/

@[expose] public section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Matrix NNReal Polynomial

namespace Papers.arxiv_2404_12472

/-! ### 1. Random Matrix Minor Remark (`rmk:e-value_minors`) -/

section RandomMatrixRemark

/-- **Characteristic polynomial of the top-left `m × m` minor of `Uᴴ diag(λ) U`**:
equals `usualRandDerivPoly λ (fun j ↦ ‖U_{j, m}‖ ^ 2)` over `ℂ`. -/
theorem rmk_evalue_minors_charpoly_unitary {m : ℕ} (U : Matrix.unitaryGroup (Fin (m + 1)) ℂ)
    (lam : Fin (m + 1) → ℂ) :
    (((U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)ᴴ * Matrix.diagonal lam *
        (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)).submatrix Fin.castSucc Fin.castSucc).charpoly =
      usualRandDerivPoly lam
        (fun j ↦ ‖(U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) j (Fin.last m)‖ ^ 2) := by
  rw [Matrix.charpoly_submatrix_conjTranspose_mul_diagonal_mul U lam, usualRandDerivPoly_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  push_cast
  rfl

/-- **Shifted `(m × m)` minor determinant formula**: equals
`∑ j, ‖U_{j, m}‖^2 ∏_{k ≠ j} (λ_k - z)`. -/
theorem rmk_evalue_minors_det_submatrix_unitary {m : ℕ}
    (U : Matrix.unitaryGroup (Fin (m + 1)) ℂ) (lam : Fin (m + 1) → ℂ) (z : ℂ) :
    Matrix.det (((U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)ᴴ *
        Matrix.diagonal (fun j ↦ lam j - z) *
        (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)).submatrix Fin.castSucc Fin.castSucc) =
      ∑ j : Fin (m + 1),
        (‖(U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) j (Fin.last m)‖ ^ 2 : ℂ) *
          ∏ k ∈ Finset.univ.erase j, (lam k - z) :=
  Matrix.det_submatrix_conjTranspose_mul_diagonal_sub U lam z

private lemma ae_sum_pos_pi_gammaMeasure {ι : Type*} [Fintype ι] [Nonempty ι]
    {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∀ᵐ γ : ι → ℝ ∂(Measure.pi fun _ : ι ↦ gammaMeasure a r), 0 < ∑ k, γ k := by
  have hall : ∀ᵐ γ : ι → ℝ ∂(Measure.pi fun _ : ι ↦ gammaMeasure a r), ∀ k, 0 < γ k := by
    rw [ae_iff]
    have hcomp : {γ : ι → ℝ | ¬ ∀ k, 0 < γ k} = ⋃ k : ι, {γ : ι → ℝ | ¬ 0 < γ k} := by
      ext γ; simp
    rw [hcomp, measure_iUnion_null_iff]
    intro k
    have hpre : {γ : ι → ℝ | ¬ 0 < γ k} = (fun γ : ι → ℝ ↦ γ k) ⁻¹' {x : ℝ | ¬ 0 < x} := rfl
    have _ : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
    have hmp : (Measure.pi fun _ : ι ↦ gammaMeasure a r).map (fun γ : ι → ℝ ↦ γ k) =
        gammaMeasure a r :=
      (measurePreserving_eval (fun _ : ι ↦ gammaMeasure a r) k).map_eq
    have hset : MeasurableSet {x : ℝ | ¬ 0 < x} :=
      (measurableSet_lt measurable_const measurable_id).compl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply k) hset, hmp]
    exact ae_iff.mp (TauCeti.Probability.ae_pos_gammaMeasure a r)
  filter_upwards [hall] with γ hγ
  exact Finset.sum_pos (fun k _ ↦ hγ k) Finset.univ_nonempty

/-- **Unitary (`β = 2`) random-matrix minor realization**:
for `U` Haar-distributed on `U(m + 1)` (`m ≥ 1`), the empirical measure of eigenvalues of the
`(m × m)` top-left minor of `Uᴴ diag(λ) U` has the same distribution as `usualDerivMeasure`
with i.i.d. `Gamma(1, 1)` weights (`β = 2`). -/
theorem rmk_evalue_minors_law_unitary {m : ℕ} (hm : 1 ≤ m) (lam : Fin (m + 1) → ℂ) :
    let minorEmp : Matrix.unitaryGroup (Fin (m + 1)) ℂ → ProbabilityMeasure ℂ := fun U ↦
      @Polynomial.polyEmpiricalMeasure m ⟨by omega⟩
        ((((U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)ᴴ * Matrix.diagonal lam *
          (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)).submatrix Fin.castSucc Fin.castSucc).charpoly)
    (TauCeti.haarProb (Matrix.unitaryGroup (Fin (m + 1)) ℂ)).map minorEmp =
      (Measure.pi fun _ : Fin (m + 1) ↦ gammaMeasure 1 1).map
        (fun γ ↦ usualDerivMeasure (by omega : 2 ≤ m + 1) lam γ) := by
  intro minorEmp
  let _ : NeZero m := ⟨by omega⟩
  let col : Matrix.unitaryGroup (Fin (m + 1)) ℂ → EuclideanSpace ℝ (Fin (m + 1)) := fun U ↦
    WithLp.toLp 2 fun j : Fin (m + 1) ↦
      ‖(U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) j (Fin.last m)‖ ^ 2
  let f : EuclideanSpace ℝ (Fin (m + 1)) → ProbabilityMeasure ℂ :=
    fun w ↦ usualDerivMeasure (by omega : 2 ≤ m + 1) lam (fun j ↦ w j)
  have hf : Measurable f := by
    have hcomp : f = (fun p : (Fin (m + 1) → ℂ) × (Fin (m + 1) → ℝ) ↦
        usualDerivMeasure (by omega : 2 ≤ m + 1) p.1 p.2) ∘
        fun w : EuclideanSpace ℝ (Fin (m + 1)) ↦ (lam, fun j ↦ w j) := rfl
    rw [hcomp]
    exact (measurable_usualDerivMeasure (by omega)).comp
      (measurable_const.prodMk (EuclideanSpace.equiv (Fin (m + 1)) ℝ).continuous.measurable)
  have hcol_meas : Measurable col := by
    refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun j ↦ ?_)
    have hcont : Continuous (fun U : Matrix.unitaryGroup (Fin (m + 1)) ℂ ↦
        (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) j (Fin.last m)) :=
      (continuous_subtype_val (X := Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)).matrix_elem j
        (Fin.last m)
    exact (hcont.norm.pow 2).measurable
  have hlhs : minorEmp = f ∘ col := by
    funext U
    dsimp only [minorEmp, Function.comp_apply, f, col]
    rw [usualDerivMeasure_def, rmk_evalue_minors_charpoly_unitary]
    have hpoly : usualRandDerivPoly lam (fun j ↦
          ‖(U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) j (Fin.last m)‖ ^ 2) =
        usualRandDerivPoly lam (fun j ↦
          (WithLp.toLp 2 fun i : Fin (m + 1) ↦
            ‖(U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) i (Fin.last m)‖ ^ 2) j) := rfl
    rw [hpoly]
    exact congrArg (fun inst : NeZero m ↦ @Polynomial.polyEmpiricalMeasure m inst
      (usualRandDerivPoly lam (fun j ↦
        (WithLp.toLp 2 fun i : Fin (m + 1) ↦
          ‖(U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) i (Fin.last m)‖ ^ 2) j)))
      (Subsingleton.elim _ _)
  have hmap1 : (TauCeti.haarProb (Matrix.unitaryGroup (Fin (m + 1)) ℂ)).map (f ∘ col) =
      (TauCeti.Probability.dirichletMeasure (fun _ : Fin (m + 1) ↦ 1)).map f := by
    rw [← Measure.map_map hf hcol_meas,
      ProbabilityTheory.map_sq_col_haarProb_unitaryGroup (by omega) (Fin.last m)]
  have hmap2 : (TauCeti.Probability.dirichletMeasure (fun _ : Fin (m + 1) ↦ 1)).map f =
      (Measure.pi fun _ : Fin (m + 1) ↦ gammaMeasure 1 1).map
        (f ∘ TauCeti.Probability.dirichletNormalize) := by
    rw [← TauCeti.Probability.map_dirichletNormalize_pi_gammaMeasure (ι := Fin (m + 1))
        (fun _ ↦ one_pos) one_pos,
      Measure.map_map hf TauCeti.Probability.measurable_dirichletNormalize]
  rw [hlhs, hmap1, hmap2]
  refine Measure.map_congr ?_
  filter_upwards [ae_sum_pos_pi_gammaMeasure (ι := Fin (m + 1)) one_pos one_pos] with γ hsum
  simp only [Function.comp_apply, f, TauCeti.Probability.dirichletNormalize_apply, div_eq_inv_mul]
  exact usualDerivMeasure_smul (by omega : 2 ≤ m + 1) lam γ (inv_ne_zero hsum.ne')

/-- **Orthogonal (`β = 1`) random-matrix minor realization**:
for `U` Haar-distributed on `O(m + 1)` (`m ≥ 1`), the empirical measure of eigenvalues of the
`(m × m)` top-left minor of `Uᵀ diag(λ) U` (`λ : Fin (m + 1) → ℝ`) has the same distribution
as `usualDerivMeasure` with i.i.d. `Gamma(1 / 2, 1)` weights (`β = 1`). -/
theorem rmk_evalue_minors_law_orthogonal {m : ℕ} (hm : 1 ≤ m) (lam : Fin (m + 1) → ℝ) :
    let minorEmp : Matrix.orthogonalGroup (Fin (m + 1)) ℝ → ProbabilityMeasure ℂ := fun U ↦
      @Polynomial.polyEmpiricalMeasure m ⟨by omega⟩
        (((((U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)ᴴ * Matrix.diagonal lam *
          (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)).submatrix Fin.castSucc
            Fin.castSucc).charpoly).map (algebraMap ℝ ℂ))
    (TauCeti.haarProb (Matrix.orthogonalGroup (Fin (m + 1)) ℝ)).map minorEmp =
      (Measure.pi fun _ : Fin (m + 1) ↦ gammaMeasure (1 / 2) 1).map
        (fun γ ↦ usualDerivMeasure (by omega : 2 ≤ m + 1) (fun j ↦ (lam j : ℂ)) γ) := by
  intro minorEmp
  let _ : NeZero m := ⟨by omega⟩
  let col : Matrix.orthogonalGroup (Fin (m + 1)) ℝ → EuclideanSpace ℝ (Fin (m + 1)) := fun U ↦
    WithLp.toLp 2 fun j : Fin (m + 1) ↦
      ((U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) j (Fin.last m)) ^ 2
  let f : EuclideanSpace ℝ (Fin (m + 1)) → ProbabilityMeasure ℂ :=
    fun w ↦ usualDerivMeasure (by omega : 2 ≤ m + 1) (fun j ↦ (lam j : ℂ)) (fun j ↦ w j)
  have hf : Measurable f := by
    have hcomp : f = (fun p : (Fin (m + 1) → ℂ) × (Fin (m + 1) → ℝ) ↦
        usualDerivMeasure (by omega : 2 ≤ m + 1) p.1 p.2) ∘
        fun w : EuclideanSpace ℝ (Fin (m + 1)) ↦ (fun j ↦ (lam j : ℂ), fun j ↦ w j) := rfl
    rw [hcomp]
    exact (measurable_usualDerivMeasure (by omega)).comp
      (measurable_const.prodMk (EuclideanSpace.equiv (Fin (m + 1)) ℝ).continuous.measurable)
  have hcol_meas : Measurable col := by
    refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun j ↦ ?_)
    have hcont : Continuous (fun U : Matrix.orthogonalGroup (Fin (m + 1)) ℝ ↦
        (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) j (Fin.last m)) :=
      (continuous_subtype_val (X := Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)).matrix_elem j
        (Fin.last m)
    exact (hcont.pow 2).measurable
  have hlhs : minorEmp = f ∘ col := by
    funext U
    let Uℂ : Matrix.unitaryGroup (Fin (m + 1)) ℂ :=
      ⟨(U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).map (algebraMap ℝ ℂ), by
        rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
        have hO : (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)ᴴ *
            (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
        have hct : ((U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).map (algebraMap ℝ ℂ))ᴴ =
            ((U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)ᴴ).map (algebraMap ℝ ℂ) := by
          ext i j; simp
        rw [hct, ← Matrix.map_mul, hO, Matrix.map_one _ (map_zero _) (map_one _)]⟩
    have hchar :
        ((((U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)ᴴ * Matrix.diagonal lam *
            (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)).submatrix Fin.castSucc
              Fin.castSucc).charpoly).map (algebraMap ℝ ℂ) =
          usualRandDerivPoly (fun j ↦ (lam j : ℂ))
            (fun j ↦ ((U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) j (Fin.last m)) ^ 2) := by
      have hsub_map :
          (((((U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)ᴴ * Matrix.diagonal lam *
              (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)).submatrix Fin.castSucc
              Fin.castSucc)).map (algebraMap ℝ ℂ)) =
            (((Uℂ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)ᴴ *
              Matrix.diagonal (fun j ↦ (lam j : ℂ)) *
              (Uℂ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)).submatrix
                Fin.castSucc Fin.castSucc) := by
        ext i j
        simp [Uℂ, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.diagonal_apply]
      rw [← Matrix.charpoly_map, hsub_map,
        Matrix.charpoly_submatrix_conjTranspose_mul_diagonal_mul Uℂ (fun j ↦ (lam j : ℂ)),
        usualRandDerivPoly_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hval : (Uℂ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) j (Fin.last m) =
          (((U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) j (Fin.last m) : ℝ) : ℂ) := rfl
      have hsqℂ : (‖(Uℂ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) j (Fin.last m)‖ ^ 2 : ℂ) =
          ((((U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) j (Fin.last m)) ^ 2 : ℝ) : ℂ) := by
        norm_cast
        rw [hval, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      exact congrArg (fun x : ℂ ↦ Polynomial.C x *
        ∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (lam k : ℂ))) hsqℂ
    dsimp only [minorEmp, Function.comp_apply, f, col]
    rw [usualDerivMeasure_def, hchar]
    have hpoly : usualRandDerivPoly (fun j ↦ (lam j : ℂ))
          (fun j ↦ ((U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) j (Fin.last m)) ^ 2) =
        usualRandDerivPoly (fun j ↦ (lam j : ℂ)) (fun j ↦
          (WithLp.toLp 2 fun i : Fin (m + 1) ↦
            ((U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i (Fin.last m)) ^ 2) j) := rfl
    rw [hpoly]
    exact congrArg (fun inst : NeZero m ↦ @Polynomial.polyEmpiricalMeasure m inst
      (usualRandDerivPoly (fun j ↦ (lam j : ℂ)) (fun j ↦
        (WithLp.toLp 2 fun i : Fin (m + 1) ↦
          ((U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i (Fin.last m)) ^ 2) j)))
      (Subsingleton.elim _ _)
  have hmap1 : (TauCeti.haarProb (Matrix.orthogonalGroup (Fin (m + 1)) ℝ)).map (f ∘ col) =
      (TauCeti.Probability.dirichletMeasure (fun _ : Fin (m + 1) ↦ 1 / 2)).map f := by
    rw [← Measure.map_map hf hcol_meas,
      ProbabilityTheory.map_sq_col_haarProb_orthogonalGroup (by omega) (Fin.last m)]
  have hmap2 : (TauCeti.Probability.dirichletMeasure (fun _ : Fin (m + 1) ↦ 1 / 2)).map f =
      (Measure.pi fun _ : Fin (m + 1) ↦ gammaMeasure (1 / 2) 1).map
        (f ∘ TauCeti.Probability.dirichletNormalize) := by
    rw [← TauCeti.Probability.map_dirichletNormalize_pi_gammaMeasure (ι := Fin (m + 1))
        (fun _ ↦ by norm_num) one_pos,
      Measure.map_map hf TauCeti.Probability.measurable_dirichletNormalize]
  rw [hlhs, hmap1, hmap2]
  refine Measure.map_congr ?_
  filter_upwards [ae_sum_pos_pi_gammaMeasure (ι := Fin (m + 1)) (by norm_num) one_pos] with γ hsum
  simp only [Function.comp_apply, f, TauCeti.Probability.dirichletNormalize_apply, div_eq_inv_mul]
  exact usualDerivMeasure_smul (by omega : 2 ≤ m + 1) (fun j ↦ (lam j : ℂ)) γ
    (inv_ne_zero hsum.ne')

/-- **Orthogonal (`β = 1`) random-matrix minor realization for complex eigenvalues**:
for `U` Haar-distributed on `O(m + 1)` (`m ≥ 1`) and `λ : Fin (m + 1) → ℂ`, viewing `U` in
`U(m + 1)`, the empirical measure of eigenvalues of the `(m × m)` top-left minor of `Uᵀ diag(λ) U`
has the same distribution as `usualDerivMeasure` with i.i.d. `Gamma(1 / 2, 1)` weights (`β = 1`). -/
theorem rmk_evalue_minors_law_orthogonal_complex {m : ℕ} (hm : 1 ≤ m) (lam : Fin (m + 1) → ℂ) :
    let minorEmp : Matrix.orthogonalGroup (Fin (m + 1)) ℝ → ProbabilityMeasure ℂ := fun U ↦
      @Polynomial.polyEmpiricalMeasure m ⟨by omega⟩
        (((((U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).map (algebraMap ℝ ℂ))ᴴ *
            Matrix.diagonal lam *
            ((U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).map (algebraMap ℝ ℂ))).submatrix
              Fin.castSucc Fin.castSucc).charpoly)
    (TauCeti.haarProb (Matrix.orthogonalGroup (Fin (m + 1)) ℝ)).map minorEmp =
      (Measure.pi fun _ : Fin (m + 1) ↦ gammaMeasure (1 / 2) 1).map
        (fun γ ↦ usualDerivMeasure (by omega : 2 ≤ m + 1) lam γ) := by
  intro minorEmp
  let _ : NeZero m := ⟨by omega⟩
  let col : Matrix.orthogonalGroup (Fin (m + 1)) ℝ → EuclideanSpace ℝ (Fin (m + 1)) := fun U ↦
    WithLp.toLp 2 fun j : Fin (m + 1) ↦
      ((U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) j (Fin.last m)) ^ 2
  let f : EuclideanSpace ℝ (Fin (m + 1)) → ProbabilityMeasure ℂ :=
    fun w ↦ usualDerivMeasure (by omega : 2 ≤ m + 1) lam (fun j ↦ w j)
  have hf : Measurable f := by
    have hcomp : f = (fun p : (Fin (m + 1) → ℂ) × (Fin (m + 1) → ℝ) ↦
        usualDerivMeasure (by omega : 2 ≤ m + 1) p.1 p.2) ∘
        fun w : EuclideanSpace ℝ (Fin (m + 1)) ↦ (lam, fun j ↦ w j) := rfl
    rw [hcomp]
    exact (measurable_usualDerivMeasure (by omega)).comp
      (measurable_const.prodMk (EuclideanSpace.equiv (Fin (m + 1)) ℝ).continuous.measurable)
  have hcol_meas : Measurable col := by
    refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun j ↦ ?_)
    have hcont : Continuous (fun U : Matrix.orthogonalGroup (Fin (m + 1)) ℝ ↦
        (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) j (Fin.last m)) :=
      (continuous_subtype_val (X := Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)).matrix_elem j
        (Fin.last m)
    exact (hcont.pow 2).measurable
  have hlhs : minorEmp = f ∘ col := by
    funext U
    let Uℂ : Matrix.unitaryGroup (Fin (m + 1)) ℂ :=
      ⟨(U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).map (algebraMap ℝ ℂ), by
        rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
        have hO : (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)ᴴ *
            (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
        have hct : ((U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).map (algebraMap ℝ ℂ))ᴴ =
            ((U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)ᴴ).map (algebraMap ℝ ℂ) := by
          ext i j; simp
        rw [hct, ← Matrix.map_mul, hO, Matrix.map_one _ (map_zero _) (map_one _)]⟩
    have hchar :
        ((((U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).map (algebraMap ℝ ℂ))ᴴ *
            Matrix.diagonal lam *
            ((U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).map (algebraMap ℝ ℂ))).submatrix
              Fin.castSucc Fin.castSucc).charpoly =
          usualRandDerivPoly lam
            (fun j ↦ ((U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) j (Fin.last m)) ^ 2) := by
      have hUℂ : (Uℂ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) =
          (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).map (algebraMap ℝ ℂ) := rfl
      rw [← hUℂ, Matrix.charpoly_submatrix_conjTranspose_mul_diagonal_mul Uℂ lam,
        usualRandDerivPoly_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hval : (Uℂ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) j (Fin.last m) =
          (((U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) j (Fin.last m) : ℝ) : ℂ) := rfl
      have hsqℂ : (‖(Uℂ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) j (Fin.last m)‖ ^ 2 : ℂ) =
          ((((U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) j (Fin.last m)) ^ 2 : ℝ) : ℂ) := by
        norm_cast
        rw [hval, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      exact congrArg (fun x : ℂ ↦ Polynomial.C x *
        ∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (lam k))) hsqℂ
    dsimp only [minorEmp, Function.comp_apply, f, col]
    rw [usualDerivMeasure_def, hchar]
    have hpoly : usualRandDerivPoly lam
          (fun j ↦ ((U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) j (Fin.last m)) ^ 2) =
        usualRandDerivPoly lam (fun j ↦
          (WithLp.toLp 2 fun i : Fin (m + 1) ↦
            ((U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i (Fin.last m)) ^ 2) j) := rfl
    rw [hpoly]
    exact congrArg (fun inst : NeZero m ↦ @Polynomial.polyEmpiricalMeasure m inst
      (usualRandDerivPoly lam (fun j ↦
        (WithLp.toLp 2 fun i : Fin (m + 1) ↦
          ((U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i (Fin.last m)) ^ 2) j)))
      (Subsingleton.elim _ _)
  have hmap1 : (TauCeti.haarProb (Matrix.orthogonalGroup (Fin (m + 1)) ℝ)).map (f ∘ col) =
      (TauCeti.Probability.dirichletMeasure (fun _ : Fin (m + 1) ↦ 1 / 2)).map f := by
    rw [← Measure.map_map hf hcol_meas,
      ProbabilityTheory.map_sq_col_haarProb_orthogonalGroup (by omega) (Fin.last m)]
  have hmap2 : (TauCeti.Probability.dirichletMeasure (fun _ : Fin (m + 1) ↦ 1 / 2)).map f =
      (Measure.pi fun _ : Fin (m + 1) ↦ gammaMeasure (1 / 2) 1).map
        (f ∘ TauCeti.Probability.dirichletNormalize) := by
    rw [← TauCeti.Probability.map_dirichletNormalize_pi_gammaMeasure (ι := Fin (m + 1))
        (fun _ ↦ by norm_num) one_pos,
      Measure.map_map hf TauCeti.Probability.measurable_dirichletNormalize]
  rw [hlhs, hmap1, hmap2]
  refine Measure.map_congr ?_
  filter_upwards [ae_sum_pos_pi_gammaMeasure (ι := Fin (m + 1)) (by norm_num) one_pos] with γ hsum
  simp only [Function.comp_apply, f, TauCeti.Probability.dirichletNormalize_apply, div_eq_inv_mul]
  exact usualDerivMeasure_smul (by omega : 2 ≤ m + 1) lam γ (inv_ne_zero hsum.ne')

end RandomMatrixRemark

/-! ### 2. Limiting Cases `β = ∞` and `β = 0` -/

section LimitingBeta

/-- At `γ_k = n⁻¹` (`β = ∞` limit), `usualRandDerivPoly Z (fun _ ↦ n⁻¹) = C (n⁻¹) * P_n'`. -/
theorem usualRandDerivPoly_const_inv {n : ℕ} (Z : Fin n → ℂ) :
    usualRandDerivPoly Z (fun _ ↦ (n : ℝ)⁻¹) =
      Polynomial.C ((n : ℂ)⁻¹) * Polynomial.derivative (usualBasePoly Z) := by
  rw [usualRandDerivPoly_def, usualBasePoly_def, Polynomial.derivative_prod_finset, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.derivative_X_sub_C, mul_one, Complex.ofReal_inv, Complex.ofReal_natCast]

/-- At `γ_k = n⁻¹` (`β = ∞` limit), `circularRandDerivPoly Z (fun _ ↦ n⁻¹)` equals
`C (2 / n) * (X * P_n' - C (n / 2) * P_n)` (matching paper's `-V_n` up to sign). -/
theorem circularRandDerivPoly_const_inv {n : ℕ} (hn : (n : ℝ) ≠ 0) (Z : Fin n → ℂ) :
    circularRandDerivPoly Z (fun _ ↦ (n : ℝ)⁻¹) =
      Polynomial.C ((2 : ℂ) / n) *
        (Polynomial.X * Polynomial.derivative (usualBasePoly Z) -
          Polynomial.C ((n : ℂ) / 2) * usualBasePoly Z) := by
  have hnℂ : (n : ℂ) ≠ 0 := by
    intro h0
    apply hn
    exact_mod_cast h0
  refine Polynomial.funext fun z ↦ ?_
  have h1 : (circularRandDerivPoly Z (fun _ ↦ (n : ℝ)⁻¹)).eval z =
      (n : ℂ)⁻¹ * ∑ k : Fin n, (Z k + z) * ∏ j ∈ Finset.univ.erase k, (z - Z j) := by
    rw [circularRandDerivPoly_eval, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [mul_assoc]
  have h2 : (Polynomial.C ((2 : ℂ) / n) *
        (Polynomial.X * Polynomial.derivative (usualBasePoly Z) -
          Polynomial.C ((n : ℂ) / 2) * usualBasePoly Z)).eval z =
      (n : ℂ)⁻¹ * (2 * z * (Polynomial.derivative (usualBasePoly Z)).eval z -
        n * (usualBasePoly Z).eval z) := by
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
    field_simp [hnℂ]
  rw [h1, h2]
  congr 1
  have hderiv : (Polynomial.derivative (usualBasePoly Z)).eval z =
      ∑ k : Fin n, ∏ j ∈ Finset.univ.erase k, (z - Z j) := by
    rw [usualBasePoly_def, Polynomial.derivative_prod_finset, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Polynomial.eval_prod]
  have hbase : (n : ℂ) * (usualBasePoly Z).eval z =
      ∑ k : Fin n, (z - Z k) * ∏ j ∈ Finset.univ.erase k, (z - Z j) := by
    have hterm : ∀ k : Fin n, (z - Z k) * ∏ j ∈ Finset.univ.erase k, (z - Z j) =
        (usualBasePoly Z).eval z := fun k ↦ by
      rw [usualBasePoly_eval, Finset.mul_prod_erase Finset.univ (fun j ↦ z - Z j)
        (Finset.mem_univ k)]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hderiv, hbase, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Pointwise bound for the `β = 0` point-removal process: removing `m < n` points from a
`Fin n → ℂ` configuration changes bounded test integrals by at most `2 * M * (m / n)`. -/
theorem rmk_beta_zero_point_removal_bound {n m : ℕ} [NeZero n] [NeZero (n - m)] (hm : m < n)
    {Z₀ : Fin n → ℂ} {Z₁ : Fin (n - m) → ℂ}
    (hsub : Multiset.ofList (List.ofFn Z₁) ≤ Multiset.ofList (List.ofFn Z₀))
    (φ : ℂ → ℝ) {M : ℝ} (hM : ∀ z, |φ z| ≤ M) :
    |∫ z, φ z ∂(usualBaseMeasure Z₁ : Measure ℂ) -
        ∫ z, φ z ∂(usualBaseMeasure Z₀ : Measure ℂ)| ≤
      2 * M * ((m : ℝ) / n) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnm0 : (0 : ℝ) < (n - m : ℕ) := Nat.cast_pos.mpr (by omega)
  let s₀ : Multiset ℂ := Multiset.ofList (List.ofFn Z₀)
  let s₁ : Multiset ℂ := Multiset.ofList (List.ofFn Z₁)
  let d : Multiset ℂ := s₀ - s₁
  have hs₀_card : Multiset.card s₀ = n := by simp [s₀]
  have hs₁_card : Multiset.card s₁ = n - m := by simp [s₁]
  have hd_card : Multiset.card d = m := by
    rw [Multiset.card_sub hsub, hs₀_card, hs₁_card]
    omega
  have hs₀_eq : s₁ + d = s₀ := add_tsub_cancel_of_le hsub
  have hint_fn : ∀ {k : ℕ} [NeZero k] (Z : Fin k → ℂ),
      ∫ z, φ z ∂(usualBaseMeasure Z : Measure ℂ) =
        (k : ℝ)⁻¹ * ((Multiset.ofList (List.ofFn Z)).map φ).sum := fun {k} _ Z ↦ by
    rw [integral_usualBaseMeasure]
    congr 1
    rw [Multiset.map_coe, List.map_ofFn, Multiset.sum_coe, Fin.sum_ofFn]
    rfl
  have hsum_eq : (s₀.map φ).sum = (s₁.map φ).sum + (d.map φ).sum := by
    rw [← hs₀_eq, Multiset.map_add, Multiset.sum_add]
  have hsum_bound (s : Multiset ℂ) : |(s.map φ).sum| ≤ (Multiset.card s : ℝ) * M := by
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
        Nat.cast_one]
      calc |φ a + (s.map φ).sum|
          ≤ |φ a| + |(s.map φ).sum| := abs_add_le _ _
        _ ≤ M + (Multiset.card s : ℝ) * M := add_le_add (hM a) ih
        _ = (↑(Multiset.card s) + 1) * M := by ring
  have hdiff : ((n - m : ℕ) : ℝ)⁻¹ * (s₁.map φ).sum - (n : ℝ)⁻¹ * (s₀.map φ).sum =
      ((m : ℝ) / ((n - m : ℕ) * n)) * (s₁.map φ).sum - (n : ℝ)⁻¹ * (d.map φ).sum := by
    rw [hsum_eq]
    have hcast : ((n - m : ℕ) : ℝ) = (n : ℝ) - m := Nat.cast_sub hm.le
    rw [hcast] at hnm0 ⊢
    field_simp [hn0.ne', hnm0.ne']
    ring
  rw [hint_fn Z₁, hint_fn Z₀, hdiff]
  have hpos_coeff : 0 ≤ (m : ℝ) / ((n - m : ℕ) * n) := by positivity
  have hpos_inv : 0 ≤ (n : ℝ)⁻¹ := by positivity
  calc |((m : ℝ) / ((n - m : ℕ) * n)) * (s₁.map φ).sum - (n : ℝ)⁻¹ * (d.map φ).sum|
      ≤ |((m : ℝ) / ((n - m : ℕ) * n)) * (s₁.map φ).sum| + |(n : ℝ)⁻¹ * (d.map φ).sum| :=
        abs_sub _ _
    _ = ((m : ℝ) / ((n - m : ℕ) * n)) * |(s₁.map φ).sum| + (n : ℝ)⁻¹ * |(d.map φ).sum| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hpos_coeff, abs_of_nonneg hpos_inv]
    _ ≤ ((m : ℝ) / ((n - m : ℕ) * n)) * ((n - m : ℕ) * M) + (n : ℝ)⁻¹ * (m * M) := by
        gcongr
        · simpa [hs₁_card] using hsum_bound s₁
        · simpa [hd_card] using hsum_bound d
    _ = 2 * M * ((m : ℝ) / n) := by
        field_simp [hn0.ne', hnm0.ne']
        ring

/-- **Limiting `β = 0` point-removal theorem**: if `m(n) < n` points are removed with
`m(n) / n → 0`, then almost sure weak convergence of `μ_{n, 0}` passes to the reduced measures. -/
theorem rmk_beta_zero_point_removal_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (m : ℕ → ℕ) (hm : ∀ᶠ n in atTop, m n < n)
    (hm_lim : Tendsto (fun n ↦ (m n : ℝ) / n) atTop (𝓝 0))
    (Z₀ : (n : ℕ) → Fin n → Ω → ℂ)
    (Z₁ : (n : ℕ) → Fin (n - m n) → Ω → ℂ)
    (hsub : ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      Multiset.ofList (List.ofFn (fun k ↦ Z₁ n k ω)) ≤
        Multiset.ofList (List.ofFn (fun k ↦ Z₀ n k ω)))
    (μ : ProbabilityMeasure ℂ)
    (hconv : ∀ᵐ ω ∂P, Tendsto (fun n ↦
      if hn : n = 0 then usualBaseMeasure (fun _ : Fin 1 ↦ 0) else
        @usualBaseMeasure n ⟨hn⟩ (fun k ↦ Z₀ n k ω)) atTop (𝓝 μ)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦
      if hnm : n - m n = 0 then usualBaseMeasure (fun _ : Fin 1 ↦ 0) else
        @usualBaseMeasure (n - m n) ⟨hnm⟩ (fun k ↦ Z₁ n k ω)) atTop (𝓝 μ) := by
  obtain ⟨Φ, _, hΦ_equiv⟩ :=
    MeasureTheory.exists_countable_smoothCompactSupport_tendsto_probabilityMeasure
  filter_upwards [hsub, hconv] with ω hω_sub hω_conv
  rw [hΦ_equiv] at hω_conv ⊢
  intro q
  let M : ℝ := ‖(Φ q).toBoundedContinuousFunction‖
  have hM_bound : ∀ z : ℂ, |(Φ q) z| ≤ M := fun z ↦
    (Φ q).toBoundedContinuousFunction.norm_coe_le_norm z
  have hdiff_zero : Tendsto (fun n ↦
      ∫ z, Φ q z ∂((if hnm : n - m n = 0 then usualBaseMeasure (fun _ : Fin 1 ↦ 0) else
          @usualBaseMeasure (n - m n) ⟨hnm⟩ (fun k ↦ Z₁ n k ω) : ProbabilityMeasure ℂ) :
          Measure ℂ) -
        ∫ z, Φ q z ∂((if hn : n = 0 then usualBaseMeasure (fun _ : Fin 1 ↦ 0) else
          @usualBaseMeasure n ⟨hn⟩ (fun k ↦ Z₀ n k ω) : ProbabilityMeasure ℂ) :
          Measure ℂ))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using (hm_lim.const_mul (2 * M)))
    filter_upwards [hm, hω_sub] with n hmn hsub_n
    have hn0 : n ≠ 0 := by omega
    have hnm0 : n - m n ≠ 0 := by omega
    rw [dite_eq_right hnm0, dite_eq_right hn0]
    let _ : NeZero n := ⟨hn0⟩
    let _ : NeZero (n - m n) := ⟨hnm0⟩
    exact rmk_beta_zero_point_removal_bound hmn hsub_n (Φ q) hM_bound
  simpa using (hω_conv q).add hdiff_zero

end LimitingBeta

/-! ### 3. Circular Unit-Circle Geometry, Cotangent Identity, and Interlacing (`rmk:con`) -/

section CircularUnitCircleRemark

/-- On the unit circle (`‖Z k‖ = 1` and `‖z‖ = 1`) away from poles,
`∑ k, w k * (Z k + z) / (Z k - z)` is purely imaginary (`Re = 0`). -/
theorem rmk_con_re_eq_zero {n : ℕ} {Z : Fin n → ℂ} (hZ : ∀ k, ‖Z k‖ = 1) (w : Fin n → ℝ)
    {z : ℂ} (hz_norm : ‖z‖ = 1) (hz : ∀ k, z ≠ Z k) :
    (∑ k : Fin n, (w k : ℂ) * ((Z k + z) / (Z k - z))).re = 0 := by
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [add_comm (Z k) z, ← neg_sub z (Z k), div_neg, Complex.neg_re,
    Polynomial.re_add_div_sub_complex z (Z k) (hz k), hz_norm, hZ k, sub_self, zero_div, neg_zero,
    mul_zero]

/-- **Cotangent identity on the unit circle**: for real angles `α, θ`, if
`exp (θ * I) ≠ exp (α * I)`, then
`(exp (α * I) + exp (θ * I)) / (exp (α * I) - exp (θ * I))` equals
`I * (cos ((θ - α) / 2) / sin ((θ - α) / 2))`. -/
theorem rmk_con_cot_identity (α θ : ℝ)
    (hne : Complex.exp ((θ : ℂ) * Complex.I) ≠ Complex.exp ((α : ℂ) * Complex.I)) :
    (Complex.exp ((α : ℂ) * Complex.I) + Complex.exp ((θ : ℂ) * Complex.I)) /
        (Complex.exp ((α : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I)) =
      Complex.I * ((Real.cos ((θ - α) / 2) / Real.sin ((θ - α) / 2) : ℝ) : ℂ) := by
  have hsin : Real.sin ((θ - α) / 2) ≠ 0 := by
    intro h0
    apply hne
    rw [Real.sin_eq_zero_iff] at h0
    obtain ⟨m, hm⟩ := h0
    have hdiff : θ - α = m * (2 * Real.pi) := by linarith
    have hθ_eq : θ = α + m * (2 * Real.pi) := by linarith
    have heq : (θ : ℂ) * Complex.I = (α : ℂ) * Complex.I + m * (2 * Real.pi * Complex.I) := by
      rw [hθ_eq]
      push_cast
      ring
    rw [heq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  set δ : ℂ := (((θ - α) / 2 : ℝ) : ℂ)
  set σ : ℂ := (((θ + α) / 2 : ℝ) : ℂ)
  have hα : (α : ℂ) * Complex.I = σ * Complex.I + (-(δ * Complex.I)) := by
    dsimp only [σ, δ]; push_cast; ring
  have hθ : (θ : ℂ) * Complex.I = σ * Complex.I + δ * Complex.I := by
    dsimp only [σ, δ]; push_cast; ring
  have hcos : Complex.exp (-(δ * Complex.I)) + Complex.exp (δ * Complex.I) =
      2 * Complex.cos δ := by
    rw [Complex.cos]
    ring_nf
  have hsinC : Complex.exp (-(δ * Complex.I)) - Complex.exp (δ * Complex.I) =
      -(2 * Complex.I * Complex.sin δ) := by
    rw [Complex.sin]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    field_simp [Complex.I_ne_zero]
    rw [hI]
    ring
  have hnum : Complex.exp ((α : ℂ) * Complex.I) + Complex.exp ((θ : ℂ) * Complex.I) =
      Complex.exp (σ * Complex.I) * (2 * Complex.cos δ) := by
    rw [hα, hθ, Complex.exp_add, Complex.exp_add, ← mul_add, hcos]
  have hden : Complex.exp ((α : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I) =
      Complex.exp (σ * Complex.I) * (-(2 * Complex.I * Complex.sin δ)) := by
    rw [hα, hθ, Complex.exp_add, Complex.exp_add, ← mul_sub, hsinC]
  rw [hnum, hden]
  have hexp_ne : Complex.exp (σ * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hcosC : Complex.cos δ = ((Real.cos ((θ - α) / 2) : ℝ) : ℂ) := by
    dsimp only [δ]; exact (Complex.ofReal_cos _).symm
  have hsinC' : Complex.sin δ = ((Real.sin ((θ - α) / 2) : ℝ) : ℂ) := by
    dsimp only [δ]; exact (Complex.ofReal_sin _).symm
  rw [hcosC, hsinC']
  push_cast
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  field_simp [hexp_ne, hsin, Complex.I_ne_zero]
  rw [hI]
  ring

private lemma strictAntiOn_cos_div_sin_Ioo :
    StrictAntiOn (fun α : ℝ ↦ Real.cos α / Real.sin α) (Set.Ioo 0 Real.pi) := by
  intro α₁ h₁ α₂ h₂ hlt
  have hs1 : 0 < Real.sin α₁ := Real.sin_pos_of_pos_of_lt_pi h₁.1 h₁.2
  have hs2 : 0 < Real.sin α₂ := Real.sin_pos_of_pos_of_lt_pi h₂.1 h₂.2
  have hdiff : 0 < Real.sin (α₂ - α₁) :=
    Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hlt) (by linarith [h₁.1, h₂.2])
  rw [← sub_pos]
  calc Real.cos α₁ / Real.sin α₁ - Real.cos α₂ / Real.sin α₂
      = (Real.sin α₂ * Real.cos α₁ - Real.cos α₂ * Real.sin α₁) / (Real.sin α₁ * Real.sin α₂) := by
        field_simp [hs1.ne', hs2.ne']
    _ = Real.sin (α₂ - α₁) / (Real.sin α₁ * Real.sin α₂) := by rw [Real.sin_sub]
    _ > 0 := div_pos hdiff (mul_pos hs1 hs2)

private lemma eq_endpoints_of_sin_half_sub_eq_zero {n : ℕ} [NeZero n] {θ : Fin n → ℝ}
    (hθ_mono : StrictMono θ) (hθ_span : ∀ k : Fin n, θ k < θ 0 + 2 * Real.pi)
    (j : Fin n) {ψ : ℝ}
    (hψ : ψ ∈ Set.Icc (θ j)
      (if h : (j : ℕ) + 1 < n then θ ⟨j + 1, h⟩ else θ 0 + 2 * Real.pi))
    {k : Fin n} (h0 : Real.sin ((ψ - θ k) / 2) = 0) :
    (ψ = θ j ∧ k = j) ∨
      (ψ = (if h : (j : ℕ) + 1 < n then θ ⟨j + 1, h⟩ else θ 0 + 2 * Real.pi) ∧
        k = (if h : (j : ℕ) + 1 < n then ⟨j + 1, h⟩ else 0)) := by
  let θ_next : ℝ := if h : (j : ℕ) + 1 < n then θ ⟨j + 1, h⟩ else θ 0 + 2 * Real.pi
  let k_next : Fin n := if h : (j : ℕ) + 1 < n then ⟨j + 1, h⟩ else 0
  have hnext_le : θ_next ≤ θ 0 + 2 * Real.pi := by
    dsimp only [θ_next]
    split_ifs with hj'
    · exact (hθ_span ⟨j + 1, hj'⟩).le
    · exact le_rfl
  rw [Real.sin_eq_zero_iff] at h0
  obtain ⟨m, hm⟩ := h0
  have hdiff : ψ = θ k + m * (2 * Real.pi) := by linarith
  have hk0 : θ 0 ≤ θ k := hθ_mono.monotone (Fin.zero_le k)
  have hj0 : θ 0 ≤ θ j := hθ_mono.monotone (Fin.zero_le j)
  have hlo : -(2 * Real.pi) < (m : ℝ) * (2 * Real.pi) := by linarith [hψ.1, hθ_span k]
  have hhi : (m : ℝ) * (2 * Real.pi) ≤ 2 * Real.pi := by linarith [hψ.2]
  have hm_ge0 : 0 ≤ m := by
    have h1 : (-1 : ℝ) < m := by nlinarith [Real.pi_pos]
    have h2 : (-1 : ℤ) < m := by exact_mod_cast h1
    omega
  have hm_le1 : m ≤ 1 := by
    have h1 : (m : ℝ) ≤ 1 := by nlinarith [Real.pi_pos]
    exact_mod_cast h1
  have hm01 : m = 0 ∨ m = 1 := by omega
  rcases hm01 with rfl | rfl
  · rw [Int.cast_zero, zero_mul, add_zero] at hdiff
    subst hdiff
    rcases eq_or_lt_of_le (hθ_mono.le_iff_le.mp hψ.1) with rfl | hjk
    · exact Or.inl ⟨rfl, rfl⟩
    · refine Or.inr ⟨?_, ?_⟩
      · by_cases hj' : (j : ℕ) + 1 < n
        · have hle_k : θ k ≤ θ ⟨j + 1, hj'⟩ := by simpa [θ_next, hj'] using hψ.2
          have hlt_k : (⟨j + 1, hj'⟩ : Fin n) ≤ k := by
            change (j : ℕ) + 1 ≤ k
            exact hjk
          have heq_k : θ k = θ ⟨j + 1, hj'⟩ := le_antisymm hle_k (hθ_mono.monotone hlt_k)
          change θ k = if h : (j : ℕ) + 1 < n then θ ⟨j + 1, h⟩ else θ 0 + 2 * Real.pi
          split_ifs
          exact heq_k
        · have hkj : (k : ℕ) < n := k.isLt
          omega
      · by_cases hj' : (j : ℕ) + 1 < n
        · have hle_k : θ k ≤ θ ⟨j + 1, hj'⟩ := by simpa [θ_next, hj'] using hψ.2
          have hle_fin : k ≤ ⟨j + 1, hj'⟩ := hθ_mono.le_iff_le.mp hle_k
          have hge_fin : ⟨j + 1, hj'⟩ ≤ k := by
            change (j : ℕ) + 1 ≤ k
            exact hjk
          simp [hj', le_antisymm hle_fin hge_fin]
        · have hkj : (k : ℕ) < n := k.isLt
          omega
  · rw [Int.cast_one, one_mul] at hdiff
    have hle_all : θ k + 2 * Real.pi ≤ θ_next := hdiff ▸ hψ.2
    have hk_eq0 : k = 0 := by
      by_contra hk_ne
      have h0k : (0 : Fin n) < k := Nat.pos_of_ne_zero fun h ↦ hk_ne (Fin.ext h)
      have hlt0 : θ 0 < θ k := hθ_mono h0k
      linarith
    have hnot : ¬ (j : ℕ) + 1 < n := by
      intro hj'
      have hnext' : θ ⟨j + 1, hj'⟩ < θ 0 + 2 * Real.pi := hθ_span ⟨j + 1, hj'⟩
      have hle' : θ k + 2 * Real.pi ≤ θ ⟨j + 1, hj'⟩ := by
        simpa [θ_next, hj'] using hle_all
      linarith
    refine Or.inr ⟨?_, by simp [hnot, hk_eq0]⟩
    split_ifs
    subst hk_eq0
    linarith

private lemma rmk_con_sin_ne_on {n : ℕ} [NeZero n] {θ : Fin n → ℝ}
    (hθ_mono : StrictMono θ) (hθ_span : ∀ k : Fin n, θ k < θ 0 + 2 * Real.pi)
    (j : Fin n) {ψ : ℝ}
    (hψ : ψ ∈ Set.Ioo (θ j)
      (if h : (j : ℕ) + 1 < n then θ ⟨j + 1, h⟩ else θ 0 + 2 * Real.pi))
    (k : Fin n) :
    Real.sin ((ψ - θ k) / 2) ≠ 0 := fun h0 ↦ by
  rcases eq_endpoints_of_sin_half_sub_eq_zero hθ_mono hθ_span j ⟨hψ.1.le, hψ.2.le⟩ h0 with
    ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact lt_irrefl _ hψ.1
  · exact lt_irrefl _ hψ.2

private lemma rmk_con_cot_sum_strictAntiOn {n : ℕ} [NeZero n] {θ : Fin n → ℝ}
    (hθ_mono : StrictMono θ) (hθ_span : ∀ k : Fin n, θ k < θ 0 + 2 * Real.pi)
    {w : Fin n → ℝ} (hw : ∀ k, 0 < w k) (j : Fin n) :
    StrictAntiOn
      (fun ψ : ℝ ↦ ∑ k : Fin n, w k * (Real.cos ((ψ - θ k) / 2) / Real.sin ((ψ - θ k) / 2)))
      (Set.Ioo (θ j) (if h : (j : ℕ) + 1 < n then θ ⟨j + 1, h⟩ else θ 0 + 2 * Real.pi)) := by
  let θ_next : ℝ := if h : (j : ℕ) + 1 < n then θ ⟨j + 1, h⟩ else θ 0 + 2 * Real.pi
  intro ψ₁ h₁ ψ₂ h₂ hlt
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ ?_
  refine mul_lt_mul_of_pos_left ?_ (hw k)
  have hk_mono : ∃ m : ℤ, ((ψ₁ - θ k) / 2 + m * Real.pi ∈ Set.Ioo 0 Real.pi) ∧
      ((ψ₂ - θ k) / 2 + m * Real.pi ∈ Set.Ioo 0 Real.pi) := by
    by_cases hkj : k ≤ j
    · have hk1 : θ k ≤ θ j := hθ_mono.monotone hkj
      have hnext_le : θ_next ≤ θ 0 + 2 * Real.pi := by
        dsimp only [θ_next]
        split_ifs with hj'
        · exact (hθ_span ⟨j + 1, hj'⟩).le
        · exact le_rfl
      have hk0 : θ 0 ≤ θ k := hθ_mono.monotone (Fin.zero_le k)
      refine ⟨0, ⟨by linarith [h₁.1], by linarith [h₁.2]⟩,
        ⟨by linarith [h₂.1], by linarith [h₂.2]⟩⟩
    · push Not at hkj
      have hj' : (j : ℕ) + 1 < n := by omega
      have h12 : ψ₁ < θ ⟨j + 1, hj'⟩ := by simpa [θ_next, hj'] using h₁.2
      have h22 : ψ₂ < θ ⟨j + 1, hj'⟩ := by simpa [θ_next, hj'] using h₂.2
      have h11 : θ j < ψ₁ := h₁.1
      have h21 : θ j < ψ₂ := h₂.1
      have hk1 : θ ⟨j + 1, hj'⟩ ≤ θ k := hθ_mono.monotone hkj
      refine ⟨1, ⟨by linarith [hθ_span k, hθ_mono.monotone (Fin.zero_le j)], by linarith⟩,
        ⟨by linarith [hθ_span k, hθ_mono.monotone (Fin.zero_le j)], by linarith⟩⟩
  obtain ⟨m, hm₁, hm₂⟩ := hk_mono
  have hper (ψ : ℝ) : Real.cos ((ψ - θ k) / 2) / Real.sin ((ψ - θ k) / 2) =
      Real.cos ((ψ - θ k) / 2 + m * Real.pi) / Real.sin ((ψ - θ k) / 2 + m * Real.pi) := by
    rw [Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi]
    have hpow : ((-1 : ℝ) ^ m) ≠ 0 := by positivity
    field_simp [hpow]
  rw [hper ψ₁, hper ψ₂]
  exact strictAntiOn_cos_div_sin_Ioo hm₁ hm₂ (by linarith)

private lemma rmk_con_cot_lb {t : ℝ} (ht0 : 0 < t) (ht_pi : t ≤ Real.pi / 2) :
    1 / t ≤ Real.cos (t / 2) / Real.sin (t / 2) := by
  have hsin_pos : 0 < Real.sin (t / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hsin_le : Real.sin (t / 2) ≤ t / 2 := Real.sin_le (by positivity)
  have hcos_ge : 1 / 2 ≤ Real.cos (t / 2) := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith)
  have hdiv := div_le_div₀ (by linarith : 0 ≤ Real.cos (t / 2)) hcos_ge hsin_pos hsin_le
  rw [show (1 / 2 : ℝ) / (t / 2) = 1 / t by ring] at hdiv
  exact hdiv

private lemma rmk_con_exists_pos_near_left {n : ℕ} [NeZero n] {θ : Fin n → ℝ}
    (hθ_mono : StrictMono θ) (hθ_span : ∀ k : Fin n, θ k < θ 0 + 2 * Real.pi)
    {w : Fin n → ℝ} (hw : ∀ k, 0 < w k) (j : Fin n) :
    let θ_next : ℝ := if h : (j : ℕ) + 1 < n then θ ⟨j + 1, h⟩ else θ 0 + 2 * Real.pi
    ∃ a ∈ Set.Ioo (θ j) ((θ j + θ_next) / 2),
      0 < ∑ k : Fin n, w k * (Real.cos ((a - θ k) / 2) / Real.sin ((a - θ k) / 2)) := by
  intro θ_next
  have hj_lt : θ j < θ_next := by
    dsimp only [θ_next]
    split_ifs with hj
    · exact hθ_mono (by simp [Fin.lt_def])
    · exact hθ_span j
  let mid : ℝ := (θ j + θ_next) / 2
  have hc_er : ContinuousOn
      (fun ψ : ℝ ↦ ∑ k ∈ Finset.univ.erase j,
        w k * (Real.cos ((ψ - θ k) / 2) / Real.sin ((ψ - θ k) / 2)))
      (Set.Icc (θ j) mid) := by
    refine continuousOn_finsetSum _ fun k hk ↦ continuousOn_const.mul (ContinuousOn.div ?_ ?_ ?_)
    · exact (Real.continuous_cos.comp
        ((continuous_id.sub continuous_const).div_const 2)).continuousOn
    · exact (Real.continuous_sin.comp
        ((continuous_id.sub continuous_const).div_const 2)).continuousOn
    · intro ψ hψ h0
      rcases eq_endpoints_of_sin_half_sub_eq_zero hθ_mono hθ_span j
          ⟨hψ.1, hψ.2.trans (by dsimp [mid]; linarith)⟩ h0 with ⟨_, hkj⟩ | ⟨hψ_eq, _⟩
      · rw [hkj] at hk
        exact Finset.notMem_erase j Finset.univ hk
      · have hlt : ψ < θ_next := hψ.2.trans_lt (by dsimp [mid]; linarith)
        exact hlt.ne hψ_eq
  obtain ⟨B, hB⟩ := (isCompact_Icc.image_of_continuousOn hc_er.norm).bddAbove
  let t : ℝ := min ((θ_next - θ j) / 4) (min (Real.pi / 2) (w j / (|B| + 1)))
  have ht0 : 0 < t := by
    have hwj := hw j
    have hgap : 0 < (θ_next - θ j) / 4 := by linarith
    positivity
  have ht_gap : t ≤ (θ_next - θ j) / 4 := min_le_left _ _
  have ht_pi : t ≤ Real.pi / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have ht_w : t ≤ w j / (|B| + 1) := (min_le_right _ _).trans (min_le_right _ _)
  let a : ℝ := θ j + t
  have ha_mem : a ∈ Set.Ioo (θ j) mid := ⟨by linarith, by dsimp [a, mid]; linarith⟩
  refine ⟨a, ha_mem, ?_⟩
  have hterm : |B| + 1 ≤ w j * (Real.cos ((a - θ j) / 2) / Real.sin ((a - θ j) / 2)) := by
    have hcot := rmk_con_cot_lb ht0 ht_pi
    have hprod : (|B| + 1) * t ≤ w j := by
      rw [mul_comm]
      exact (le_div_iff₀ (by positivity : 0 < |B| + 1)).mp ht_w
    have hw_div : |B| + 1 ≤ w j / t := (le_div_iff₀ ht0).mpr hprod
    have hmul : w j * (1 / t) ≤ w j * (Real.cos (t / 2) / Real.sin (t / 2)) :=
      mul_le_mul_of_nonneg_left hcot (hw j).le
    rw [show a - θ j = t by dsimp [a]; ring]
    linarith [show w j * (1 / t) = w j / t by ring]
  have hsplit : (∑ k : Fin n, w k * (Real.cos ((a - θ k) / 2) / Real.sin ((a - θ k) / 2))) =
      w j * (Real.cos ((a - θ j) / 2) / Real.sin ((a - θ j) / 2)) +
      ∑ k ∈ Finset.univ.erase j,
        w k * (Real.cos ((a - θ k) / 2) / Real.sin ((a - θ k) / 2)) :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)).symm
  have hbd := abs_le.mp (hB ⟨a, ⟨ha_mem.1.le, ha_mem.2.le⟩, rfl⟩)
  linarith [le_abs_self B, neg_abs_le B]

private lemma rmk_con_exists_neg_near_right {n : ℕ} [NeZero n] {θ : Fin n → ℝ}
    (hθ_mono : StrictMono θ) (hθ_span : ∀ k : Fin n, θ k < θ 0 + 2 * Real.pi)
    {w : Fin n → ℝ} (hw : ∀ k, 0 < w k) (j : Fin n) :
    let θ_next : ℝ := if h : (j : ℕ) + 1 < n then θ ⟨j + 1, h⟩ else θ 0 + 2 * Real.pi
    ∃ b ∈ Set.Ioo ((θ j + θ_next) / 2) θ_next,
      ∑ k : Fin n, w k * (Real.cos ((b - θ k) / 2) / Real.sin ((b - θ k) / 2)) < 0 := by
  intro θ_next
  have hj_lt : θ j < θ_next := by
    dsimp only [θ_next]
    split_ifs with hj
    · exact hθ_mono (by simp [Fin.lt_def])
    · exact hθ_span j
  let k_next : Fin n := if h : (j : ℕ) + 1 < n then ⟨j + 1, h⟩ else 0
  let mid : ℝ := (θ j + θ_next) / 2
  have hc_er : ContinuousOn
      (fun ψ : ℝ ↦ ∑ k ∈ Finset.univ.erase k_next,
        w k * (Real.cos ((ψ - θ k) / 2) / Real.sin ((ψ - θ k) / 2)))
      (Set.Icc mid θ_next) := by
    refine continuousOn_finsetSum _ fun k hk ↦ continuousOn_const.mul (ContinuousOn.div ?_ ?_ ?_)
    · exact (Real.continuous_cos.comp
        ((continuous_id.sub continuous_const).div_const 2)).continuousOn
    · exact (Real.continuous_sin.comp
        ((continuous_id.sub continuous_const).div_const 2)).continuousOn
    · intro ψ hψ h0
      have hmid_le : (θ j + θ_next) / 2 ≤ ψ := hψ.1
      rcases eq_endpoints_of_sin_half_sub_eq_zero hθ_mono hθ_span j
          ⟨by linarith, hψ.2⟩ h0 with ⟨hψ_eq, _⟩ | ⟨_, hkk⟩
      · have hlt : θ j < ψ := lt_of_lt_of_le (by dsimp [mid]; linarith) hψ.1
        exact hlt.ne' hψ_eq
      · rw [hkk] at hk
        exact Finset.notMem_erase k_next Finset.univ hk
  obtain ⟨B, hB⟩ := (isCompact_Icc.image_of_continuousOn hc_er.norm).bddAbove
  have hnext_cot (ψ : ℝ) :
      Real.cos ((ψ - θ k_next) / 2) / Real.sin ((ψ - θ k_next) / 2) =
        Real.cos ((ψ - θ_next) / 2) / Real.sin ((ψ - θ_next) / 2) := by
    dsimp only [k_next, θ_next]
    split_ifs
    · rfl
    · rw [show (ψ - θ 0) / 2 = (ψ - (θ 0 + 2 * Real.pi)) / 2 + Real.pi by ring,
        Real.cos_add_pi, Real.sin_add_pi, neg_div_neg_eq]
  let t : ℝ := min ((θ_next - θ j) / 4) (min (Real.pi / 2) (w k_next / (|B| + 1)))
  have ht0 : 0 < t := by
    have hwk := hw k_next
    have hgap : 0 < (θ_next - θ j) / 4 := by linarith
    positivity
  have ht_gap : t ≤ (θ_next - θ j) / 4 := min_le_left _ _
  have ht_pi : t ≤ Real.pi / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have ht_w : t ≤ w k_next / (|B| + 1) := (min_le_right _ _).trans (min_le_right _ _)
  let b : ℝ := θ_next - t
  have hb_mem : b ∈ Set.Ioo mid θ_next := ⟨by dsimp [b, mid]; linarith, by linarith⟩
  refine ⟨b, hb_mem, ?_⟩
  have hterm : w k_next * (Real.cos ((b - θ_next) / 2) / Real.sin ((b - θ_next) / 2)) ≤
      -(|B| + 1) := by
    have hcot := rmk_con_cot_lb ht0 ht_pi
    have hprod : (|B| + 1) * t ≤ w k_next := by
      rw [mul_comm]
      exact (le_div_iff₀ (by positivity : 0 < |B| + 1)).mp ht_w
    have hw_div : |B| + 1 ≤ w k_next / t := (le_div_iff₀ ht0).mpr hprod
    have hmul : w k_next * (1 / t) ≤ w k_next * (Real.cos (t / 2) / Real.sin (t / 2)) :=
      mul_le_mul_of_nonneg_left hcot (hw k_next).le
    have hneg_cot : Real.cos ((b - θ_next) / 2) / Real.sin ((b - θ_next) / 2) =
        -(Real.cos (t / 2) / Real.sin (t / 2)) := by
      rw [show (b - θ_next) / 2 = -(t / 2) by dsimp [b]; ring, Real.cos_neg, Real.sin_neg,
        div_neg]
    rw [hneg_cot, mul_neg]
    linarith [show w k_next * (1 / t) = w k_next / t by ring]
  have hsplit : (∑ k : Fin n, w k * (Real.cos ((b - θ k) / 2) / Real.sin ((b - θ k) / 2))) =
      w k_next * (Real.cos ((b - θ k_next) / 2) / Real.sin ((b - θ k_next) / 2)) +
      ∑ k ∈ Finset.univ.erase k_next,
        w k * (Real.cos ((b - θ k) / 2) / Real.sin ((b - θ k) / 2)) :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k_next)).symm
  have hbd := abs_le.mp (hB ⟨b, ⟨hb_mem.1.le, hb_mem.2.le⟩, rfl⟩)
  rw [hnext_cot] at hsplit
  linarith [le_abs_self B]

/-- **Unit-circle root localization and strict interlacing**:
given strictly increasing angles `θ 0 < θ 1 < ... < θ (n - 1) < θ 0 + 2π` with `Z k = exp (θ k * I)`
and strictly positive weights `w k > 0`, every root of `circularRandDerivPoly Z w` has modulus
`1`, and each open arc `(θ_j, θ_{j+1})` (with `θ_n := θ_0 + 2π`) contains a unique angle `ψ_j`
whose complex exponential `exp (ψ_j * I)` is a root of `circularRandDerivPoly Z w`. -/
theorem rmk_con_interlacing_roots {n : ℕ} [NeZero n] (θ : Fin n → ℝ)
    (hθ_mono : StrictMono θ) (hθ_span : ∀ k : Fin n, θ k < θ 0 + 2 * Real.pi)
    {w : Fin n → ℝ} (hw : ∀ k, 0 < w k) :
    let Z : Fin n → ℂ := fun k ↦ Complex.exp ((θ k : ℂ) * Complex.I)
    (∀ z, (circularRandDerivPoly Z w).IsRoot z → ‖z‖ = 1) ∧
    ∀ j : Fin n,
      let θ_next : ℝ := if h : (j : ℕ) + 1 < n then θ ⟨j + 1, h⟩ else θ 0 + 2 * Real.pi
      ∃! ψ ∈ Set.Ioo (θ j) θ_next,
        (circularRandDerivPoly Z w).IsRoot (Complex.exp ((ψ : ℂ) * Complex.I)) := by
  intro Z
  have hZ_norm : ∀ k, ‖Z k‖ = 1 := fun k ↦ by simp [Z, mul_comm]
  refine ⟨fun z hroot ↦ ?_, fun j ↦ ?_⟩
  · exact Polynomial.norm_eq_one_of_isRoot_circularWeightedLogDeriv hZ_norm
      (fun k ↦ (hw k).le) ⟨0, hw 0⟩ hroot
  · dsimp only
    let θ_next : ℝ := if h : (j : ℕ) + 1 < n then θ ⟨j + 1, h⟩ else θ 0 + 2 * Real.pi
    let f : ℝ → ℝ := fun ψ ↦
      ∑ k : Fin n, w k * (Real.cos ((ψ - θ k) / 2) / Real.sin ((ψ - θ k) / 2))
    have hsin_ne_on (ψ : ℝ) (hψ : ψ ∈ Set.Ioo (θ j) θ_next) (k : Fin n) :
        Real.sin ((ψ - θ k) / 2) ≠ 0 := rmk_con_sin_ne_on hθ_mono hθ_span j hψ k
    have hne_on (ψ : ℝ) (hψ : ψ ∈ Set.Ioo (θ j) θ_next) (k : Fin n) :
        Complex.exp ((ψ : ℂ) * Complex.I) ≠ Z k := by
      intro hEq
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hEq
      have hreal : ψ = θ k + m * (2 * Real.pi) := by
        rw [show (2 : ℂ) * (Real.pi : ℂ) * Complex.I =
            (((2 * Real.pi : ℝ) : ℂ) * Complex.I) by push_cast; rfl] at hm
        have him' := congrArg Complex.im hm
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im, mul_one, mul_zero, add_zero, zero_mul, Complex.add_im, Complex.intCast_im,
          Complex.intCast_re] at him'
        linarith
      exact hsin_ne_on ψ hψ k (by
        rw [show (ψ - θ k) / 2 = m * Real.pi by linarith]
        exact Real.sin_int_mul_pi m)
    have hroot_iff (ψ : ℝ) (hψ : ψ ∈ Set.Ioo (θ j) θ_next) :
        (circularRandDerivPoly Z w).IsRoot (Complex.exp ((ψ : ℂ) * Complex.I)) ↔ f ψ = 0 := by
      rw [Polynomial.IsRoot.def, circularRandDerivPoly_eval_eq_neg_mul_sum Z w (hne_on ψ hψ)]
      have hbase_ne : (usualBasePoly Z).eval (Complex.exp ((ψ : ℂ) * Complex.I)) ≠ 0 := by
        rw [usualBasePoly_eval, Finset.prod_ne_zero_iff]
        exact fun k _ ↦ sub_ne_zero.mpr (hne_on ψ hψ k)
      have hsum_eq : (∑ k : Fin n, ((Z k + Complex.exp ((ψ : ℂ) * Complex.I)) /
            (Z k - Complex.exp ((ψ : ℂ) * Complex.I))) * (w k : ℂ)) =
          Complex.I * (f ψ : ℂ) := by
        rw [Complex.ofReal_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [rmk_con_cot_identity (θ k) ψ (hne_on ψ hψ k)]
        push_cast
        ring
      rw [hsum_eq, neg_eq_zero, mul_eq_zero, or_iff_right hbase_ne, mul_eq_zero,
        or_iff_right Complex.I_ne_zero, Complex.ofReal_eq_zero]
    have hcont : ContinuousOn f (Set.Ioo (θ j) θ_next) := by
      refine continuousOn_finsetSum _ fun k _ ↦ continuousOn_const.mul (ContinuousOn.div ?_ ?_ ?_)
      · exact (Real.continuous_cos.comp
          ((continuous_id.sub continuous_const).div_const 2)).continuousOn
      · exact (Real.continuous_sin.comp
          ((continuous_id.sub continuous_const).div_const 2)).continuousOn
      · exact fun x hx ↦ hsin_ne_on x hx k
    have hanti : StrictAntiOn f (Set.Ioo (θ j) θ_next) :=
      rmk_con_cot_sum_strictAntiOn hθ_mono hθ_span hw j
    obtain ⟨a, ha_mem, ha_pos⟩ := rmk_con_exists_pos_near_left hθ_mono hθ_span hw j
    obtain ⟨b, hb_mem, hb_neg⟩ := rmk_con_exists_neg_near_right hθ_mono hθ_span hw j
    have hab : a ≤ b := (ha_mem.2.trans hb_mem.1).le
    have hsub : Set.Icc a b ⊆ Set.Ioo (θ j) θ_next := fun x hx ↦
      ⟨ha_mem.1.trans_le hx.1, hx.2.trans_lt hb_mem.2⟩
    have h0_mem : (0 : ℝ) ∈ Set.Icc (f b) (f a) := ⟨hb_neg.le, ha_pos.le⟩
    obtain ⟨ψ, hψ_ab, hψ_eq⟩ := intermediate_value_Icc' hab (hcont.mono hsub) h0_mem
    have hψ_oo : ψ ∈ Set.Ioo (θ j) θ_next := hsub hψ_ab
    refine ⟨ψ, ⟨hψ_oo, (hroot_iff ψ hψ_oo).mpr hψ_eq⟩, fun ψ' ⟨hψ'_oo, hψ'_root⟩ ↦ ?_⟩
    have hψ'_eq : f ψ' = 0 := (hroot_iff ψ' hψ'_oo).mp hψ'_root
    rcases lt_trichotomy ψ' ψ with hlt | rfl | hgt
    · exact absurd (hψ_eq ▸ hψ'_eq ▸ hanti hψ'_oo hψ_oo hlt) (lt_irrefl 0)
    · rfl
    · exact absurd (hψ_eq ▸ hψ'_eq ▸ hanti hψ_oo hψ'_oo hgt) (lt_irrefl 0)

end CircularUnitCircleRemark

end Papers.arxiv_2404_12472
