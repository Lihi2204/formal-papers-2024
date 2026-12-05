module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Fernandez, Francesco Manzo, Matteo
   Quattropani, Elisabetta Scoppola, "Quasi-stationary distributions of non-absorbing Markov
   chains", arXiv:2409.19246, https://arxiv.org/abs/2409.19246. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19246.YaglomLimit

/-!
# Mean-Field Examples of Non-Absorbing Quasi-Stationary Distributions

Exact spectral analysis and Yaglom limit formulas for the two mean-field models in Section 4 of
Roberto Fernandez, Francesco Manzo, Matteo Quattropani, and Elisabetta Scoppola,
*Quasi-stationary distributions of non-absorbing Markov chains* (`arXiv:2409.19246v1`,
<https://arxiv.org/abs/2409.19246>):

1. **The homogeneous triangle (`\label{suse:ex1}`)**: the $3$-state symmetric chain with
   transition matrix $P_{ij} = \frac{1}{2}\delta_{ij} + \frac{1}{4}(1 - \delta_{ij})$, uniform
   stationary distribution $\pi \equiv 1/3$, orthonormal mean-zero eigenvectors $\nu_2, \nu_3$,
   normalization $\ell^\alpha = 1 - 3\alpha_{\min}$, and explicit boundary-simplex Yaglom limit.
2. **The inhomogeneous two-block mean-field chain (`\label{suse:ex2}`, Proposition 4.1)**:
   the $2n$-state lazy two-block chain $P = (1 - \gamma) Q + \gamma I$ on $\mathcal{X}_1 \sqcup
   \mathcal{X}_2$ ($\varepsilon \in (0, 1/2)$, $\gamma \in (0, 1)$), its spectrum
   $\{1, (1 - \gamma)(1 - 2\varepsilon) + \gamma, \gamma\}$, left eigenvectors $v, w_i, z_i$ with
   orthogonality relations, and the full trichotomy (`meanField_yaglom_trichotomy`) according to
   whether $\alpha(\mathcal{X}_1) > \alpha(\mathcal{X}_2)$, $\alpha(\mathcal{X}_1) <
   \alpha(\mathcal{X}_2)$, or $\alpha(\mathcal{X}_1) = \alpha(\mathcal{X}_2)$.

## Main declarations

* `Papers.arxiv_2409_19246.triangleMatrix`, `Papers.arxiv_2409_19246.trianglePi`,
  `Papers.arxiv_2409_19246.triangle_alpha_decomp`,
  `Papers.arxiv_2409_19246.triangle_yaglomLimitVec_eq`.
* `Papers.arxiv_2409_19246.meanFieldQ`, `Papers.arxiv_2409_19246.meanFieldP`,
  `Papers.arxiv_2409_19246.meanFieldPi`,
  `Papers.arxiv_2409_19246.meanField_yaglom_trichotomy`.

## Source correspondence

`yaglom_arXiv_sep2024.tex` (`arXiv:2409.19246v1`):
* Section 4.1 (`\label{suse:ex1}`, `\label{eq:alpha-triangle}`, `\label{eq:c-triangle}`,
  `\label{eq:ell-triangle}`): `triangleMatrix`, `trianglePi`, `triangleNu2`, `triangleNu3`,
  `triangleCoeff2`, `triangleCoeff3`, `triangle_alpha_decomp`, `triangle_ellAlpha_eq`,
  `triangle_yaglomLimitVec_eq`, `tendsto_condPhi_triangleMatrix`.
* Section 4.2 (`\label{suse:ex2}`, `\label{eq:orthogonal_to_1}`, Proposition 4.1
  `\label{prop:meanfield}`, `\label{eq:limit-phi-equal-size}`, `\label{eq:ell-alpha-blocks}`):
  `meanFieldQ`, `meanFieldP`, `meanFieldPi`, `meanFieldV`, `meanFieldW`, `meanFieldZ`,
  `meanFieldW_dot_ind_left`, `meanFieldW_dot_ind_right`, `meanFieldZ_dot_ind_left`,
  `meanFieldZ_dot_ind_right`, `meanField_yaglom_trichotomy`.
-/

@[expose] public section

namespace Papers.arxiv_2409_19246

open ProbabilityTheory MeasureTheory Matrix Filter Finset
open scoped BigOperators Matrix ENNReal Topology

/-! ### 1. Section 4.1: The homogeneous triangle -/

section HomogeneousTriangle

/-- Transition matrix of the $3$-state homogeneous triangle:
$P = \frac{1}{4}\bigl(\begin{smallmatrix} 2 & 1 & 1 \\ 1 & 2 & 1 \\
1 & 1 & 2 \end{smallmatrix}\bigr)$. -/
noncomputable def triangleMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦ if i = j then (1 / 2 : ℝ) else (1 / 4 : ℝ)

/-- Unfolding formula for `triangleMatrix`. -/
lemma triangleMatrix_def :
    triangleMatrix = Matrix.of fun i j : Fin 3 ↦ if i = j then (1 / 2 : ℝ) else (1 / 4 : ℝ) :=
  rfl

/-- Pointwise evaluation of `triangleMatrix`. -/
@[simp, grind =]
lemma triangleMatrix_apply (i j : Fin 3) :
    triangleMatrix i j = if i = j then (1 / 2 : ℝ) else (1 / 4 : ℝ) :=
  rfl

/-- Uniform stationary distribution $\pi \equiv 1/3$ for `triangleMatrix`. -/
noncomputable def trianglePi (_ : Fin 3) : ℝ := 1 / 3

/-- Unfolding formula for `trianglePi`. -/
lemma trianglePi_def : trianglePi = fun _ : Fin 3 ↦ (1 / 3 : ℝ) :=
  rfl

/-- Pointwise evaluation of `trianglePi`. -/
@[simp, grind =]
lemma trianglePi_apply (i : Fin 3) : trianglePi i = 1 / 3 :=
  rfl

/-- `trianglePi` is a probability distribution on `Fin 3`. -/
lemma isProbDist_trianglePi : IsProbDist trianglePi :=
  ⟨fun _ ↦ by norm_num [trianglePi_apply],
    by norm_num [Fin.sum_univ_three, trianglePi_apply]⟩

/-- `triangleMatrix` is row-stochastic. -/
lemma isStochasticMatrix_triangleMatrix : IsStochasticMatrix triangleMatrix :=
  ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [triangleMatrix_apply],
    fun i ↦ by fin_cases i <;> norm_num [Fin.sum_univ_three, triangleMatrix_apply]⟩

/-- `triangleMatrix` is reversible with respect to `trianglePi`. -/
lemma isReversibleMeasure_triangleMatrix : IsReversibleMeasure triangleMatrix trianglePi :=
  fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [triangleMatrix_apply, trianglePi_apply]

/-- `triangleMatrix` is irreducible on `Fin 3`. -/
lemma isIrreducible_triangleMatrix : triangleMatrix.IsIrreducible := by
  rw [isIrreducible_iff_exists_pow_pos isStochasticMatrix_triangleMatrix.nonneg]
  intro i j
  refine ⟨1, by omega, ?_⟩
  rw [pow_one]
  fin_cases i <;> fin_cases j <;> norm_num [triangleMatrix_apply]

/-- Characteristic polynomial of `triangleMatrix`: $(X - 1)(X - 1/4)^2$. -/
lemma charpoly_triangleMatrix :
    triangleMatrix.charpoly =
      (Polynomial.X - Polynomial.C (1 : ℝ)) * (Polynomial.X - Polynomial.C (1 / 4 : ℝ)) ^ 2 := by
  open Polynomial in
  have h00 : triangleMatrix 0 0 = 1 / 2 := by norm_num
  have h01 : triangleMatrix 0 1 = 1 / 4 := by norm_num
  have h02 : triangleMatrix 0 2 = 1 / 4 := by norm_num
  have h10 : triangleMatrix 1 0 = 1 / 4 := by norm_num
  have h11 : triangleMatrix 1 1 = 1 / 2 := by norm_num
  have h12 : triangleMatrix 1 2 = 1 / 4 := by norm_num
  have h20 : triangleMatrix 2 0 = 1 / 4 := by norm_num
  have h21 : triangleMatrix 2 1 = 1 / 4 := by norm_num
  have h22 : triangleMatrix 2 2 = 1 / 2 := by norm_num
  rw [charpoly, det_fin_three]
  simp only [charmatrix_apply, h00, h01, h02, h10, h11, h12, h20, h21, h22, diagonal_apply_eq,
    diagonal_apply_ne _ (by decide : (0 : Fin 3) ≠ 1),
    diagonal_apply_ne _ (by decide : (0 : Fin 3) ≠ 2),
    diagonal_apply_ne _ (by decide : (1 : Fin 3) ≠ 0),
    diagonal_apply_ne _ (by decide : (1 : Fin 3) ≠ 2),
    diagonal_apply_ne _ (by decide : (2 : Fin 3) ≠ 0),
    diagonal_apply_ne _ (by decide : (2 : Fin 3) ≠ 1),
    zero_sub, map_one, neg_mul, mul_neg, neg_neg]
  have hC_mul (a b : ℝ) : C a * C b = C (a * b) := (map_mul C a b).symm
  have hC_pow (a : ℝ) (n : ℕ) : C a ^ n = C (a ^ n) := (map_pow C a n).symm
  have hC_two : (2 : ℝ[X]) = C (2 : ℝ) := (C_ofNat 2).symm
  have hC_three : (3 : ℝ[X]) = C (3 : ℝ) := (C_ofNat 3).symm
  ring_nf
  simp only [hC_two, hC_three, mul_assoc, hC_pow, hC_mul]
  have h1 : C ((1 / 2 : ℝ) ^ 2 * 3) = C (3 / 4 : ℝ) := by norm_num
  have h2 : C ((1 / 4 : ℝ) ^ 2 * 3) = C (3 / 16 : ℝ) := by norm_num
  have h3 : C (1 / 2 * (3 : ℝ)) = C (3 / 2 : ℝ) := by norm_num
  have h4 : C (1 / 2 * ((1 / 4 : ℝ) ^ 2 * 3)) = C (3 / 32 : ℝ) := by norm_num
  have h5 : C ((1 / 2 : ℝ) ^ 3) = C (1 / 8 : ℝ) := by norm_num
  have h6 : C ((1 / 4 : ℝ) ^ 3 * 2) = C (1 / 32 : ℝ) := by norm_num
  have h7 : C (1 / 4 * (2 : ℝ)) = C (1 / 2 : ℝ) := by norm_num
  have h8 : C ((1 / 4 : ℝ) ^ 2) = C (1 / 16 : ℝ) := by norm_num
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  have eX1 : C (3 / 4 : ℝ) - C (3 / 16 : ℝ) = C (1 / 2 : ℝ) + C (1 / 16 : ℝ) := by
    rw [← map_sub, ← map_add]; norm_num
  have eX2 : C (3 / 2 : ℝ) = 1 + C (1 / 2 : ℝ) := by
    rw [← map_one C, ← map_add]; norm_num
  have eX0 : C (3 / 32 : ℝ) - C (1 / 8 : ℝ) - C (1 / 32 : ℝ) = -C (1 / 16 : ℝ) := by
    rw [← map_sub, ← map_sub, ← map_neg]; norm_num
  linear_combination X * eX1 - X ^ 2 * eX2 + eX0

/-- The real spectrum of `triangleMatrix` is $\{1, 1/4\}$, hence strictly positive. -/
theorem pos_of_mem_spectrum_triangleMatrix :
    ∀ r ∈ spectrum ℝ triangleMatrix, 0 < r := by
  intro r hr
  rw [mem_spectrum_iff_exists_mulVec_eq_smul] at hr
  obtain ⟨x, hx0, hPx⟩ := hr
  have h0 : (1 / 2 : ℝ) * x 0 + (1 / 4 : ℝ) * x 1 + (1 / 4 : ℝ) * x 2 = r * x 0 := by
    simpa [mulVec, dotProduct, Fin.sum_univ_three, triangleMatrix_apply, add_assoc] using
      congrFun hPx 0
  have h1 : (1 / 4 : ℝ) * x 0 + (1 / 2 : ℝ) * x 1 + (1 / 4 : ℝ) * x 2 = r * x 1 := by
    simpa [mulVec, dotProduct, Fin.sum_univ_three, triangleMatrix_apply, add_assoc] using
      congrFun hPx 1
  have h2 : (1 / 4 : ℝ) * x 0 + (1 / 4 : ℝ) * x 1 + (1 / 2 : ℝ) * x 2 = r * x 2 := by
    simpa [mulVec, dotProduct, Fin.sum_univ_three, triangleMatrix_apply, add_assoc] using
      congrFun hPx 2
  set S : ℝ := x 0 + x 1 + x 2
  have hsum : (r - 1) * S = 0 := by dsimp [S]; linarith
  rcases mul_eq_zero.mp hsum with hr1 | hS0
  · linarith
  · have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
      by_contra hno
      push Not at hno
      apply hx0; ext i; fin_cases i <;> simp [hno]
    have e0 : (r - 1 / 4) * x 0 = 0 := by dsimp [S] at hS0; linarith
    have e1 : (r - 1 / 4) * x 1 = 0 := by dsimp [S] at hS0; linarith
    have e2 : (r - 1 / 4) * x 2 = 0 := by dsimp [S] at hS0; linarith
    rcases hne with h | h | h
    · have := (mul_eq_zero.mp e0).resolve_right h; linarith
    · have := (mul_eq_zero.mp e1).resolve_right h; linarith
    · have := (mul_eq_zero.mp e2).resolve_right h; linarith

/-- First orthonormal mean-zero eigenvector $\nu_2 = \frac{1}{2\sqrt{3}}(\sqrt{3}-1, 2,
-\sqrt{3}-1)$ of `triangleMatrix`. -/
noncomputable def triangleNu2 (i : Fin 3) : ℝ :=
  match i with
  | 0 => (√3 - 1) / (2 * √3)
  | 1 => 2 / (2 * √3)
  | 2 => (-√3 - 1) / (2 * √3)

/-- Second orthonormal mean-zero eigenvector $\nu_3 = \frac{1}{2\sqrt{3}}(-\sqrt{3}-1, 2,
\sqrt{3}-1)$ of `triangleMatrix`. -/
noncomputable def triangleNu3 (i : Fin 3) : ℝ :=
  match i with
  | 0 => (-√3 - 1) / (2 * √3)
  | 1 => 2 / (2 * √3)
  | 2 => (√3 - 1) / (2 * √3)

/-- `triangleNu2` is a left eigenvector of `triangleMatrix` with eigenvalue $1/4$. -/
lemma triangleNu2_vecMul : triangleNu2 ᵥ* triangleMatrix = (1 / 4 : ℝ) • triangleNu2 := by
  ext j
  fin_cases j <;>
    (dsimp [vecMul, dotProduct, triangleNu2]
     rw [Fin.sum_univ_three]
     simp only [Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, Fin.reduceEq]
     ring)

/-- `triangleNu3` is a left eigenvector of `triangleMatrix` with eigenvalue $1/4$. -/
lemma triangleNu3_vecMul : triangleNu3 ᵥ* triangleMatrix = (1 / 4 : ℝ) • triangleNu3 := by
  ext j
  fin_cases j <;>
    (dsimp [vecMul, dotProduct, triangleNu3]
     rw [Fin.sum_univ_three]
     simp only [Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, Fin.reduceEq]
     ring)

/-- Orthonormality of `triangleNu2` and `triangleNu3`. -/
lemma triangleNu_orthonormal :
    triangleNu2 ⬝ᵥ triangleNu2 = 1 ∧
      triangleNu3 ⬝ᵥ triangleNu3 = 1 ∧
      triangleNu2 ⬝ᵥ triangleNu3 = 0 := by
  have hs3 : (√3 : ℝ) ≠ 0 := by positivity
  have hsq : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · simp only [dotProduct, Fin.sum_univ_three, triangleNu2]
    field_simp [hs3]; ring_nf; rw [hsq]; norm_num
  · simp only [dotProduct, Fin.sum_univ_three, triangleNu3]
    field_simp [hs3]; ring_nf; rw [hsq]; norm_num
  · simp only [dotProduct, Fin.sum_univ_three, triangleNu2, triangleNu3]
    field_simp [hs3]; ring_nf; rw [hsq]; norm_num

/-- Coordinate $a_2 = \frac{1}{2}\alpha(0) + \frac{\sqrt{3}}{2}\alpha(1) - \frac{1}{2}\alpha(2)
- \frac{1}{2\sqrt{3}}$ along `triangleNu2`. -/
noncomputable def triangleCoeff2 (α : Fin 3 → ℝ) : ℝ :=
  (1 / 2) * α 0 + (√3 / 2) * α 1 - (1 / 2) * α 2 - 1 / (2 * √3)

/-- Coordinate $a_3 = -\frac{1}{2}\alpha(0) + \frac{\sqrt{3}}{2}\alpha(1) + \frac{1}{2}\alpha(2)
- \frac{1}{2\sqrt{3}}$ along `triangleNu3`. -/
noncomputable def triangleCoeff3 (α : Fin 3 → ℝ) : ℝ :=
  -(1 / 2) * α 0 + (√3 / 2) * α 1 + (1 / 2) * α 2 - 1 / (2 * √3)

/-- Exact eigenvector expansion $\alpha = \pi + a_2 \nu_2 + a_3 \nu_3$ for any probability
distribution $\alpha$ on `Fin 3`. -/
theorem triangle_alpha_decomp {α : Fin 3 → ℝ} (hα : IsProbDist α) :
    α = trianglePi + triangleCoeff2 α • triangleNu2 + triangleCoeff3 α • triangleNu3 := by
  have hsum : α 0 + α 1 + α 2 = 1 := by
    simpa [Fin.sum_univ_three, add_assoc] using hα.sum_eq_one
  have hs3 : (√3 : ℝ) ≠ 0 := by positivity
  have hsq : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      trianglePi_apply, triangleCoeff2, triangleCoeff3, triangleNu2, triangleNu3]
    field_simp [hs3]
    ring_nf
    rw [hsq]
    linarith
  · simp only [Fin.mk_one, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      trianglePi_apply, triangleCoeff2, triangleCoeff3, triangleNu2, triangleNu3]
    field_simp [hs3]
    ring_nf
    rw [hsq]
    linarith
  · simp only [Fin.reduceFinMk, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      trianglePi_apply, triangleCoeff2, triangleCoeff3, triangleNu2, triangleNu3]
    field_simp [hs3]
    ring_nf
    rw [hsq]
    linarith

/-- Minimum entry $\alpha_{\min} = \min_{i \in \mathrm{Fin}\,3} \alpha(i)$ on `Fin 3`. -/
def triangleMin (α : Fin 3 → ℝ) : ℝ :=
  min (α 0) (min (α 1) (α 2))

private lemma triangleMin_eq_inf' (α : Fin 3 → ℝ) :
    triangleMin α = Finset.univ.inf' Finset.univ_nonempty α := by
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' _ _ fun i _ ↦ ?_
    fin_cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  · refine le_min (Finset.inf'_le α (Finset.mem_univ 0))
      (le_min (Finset.inf'_le α (Finset.mem_univ 1)) (Finset.inf'_le α (Finset.mem_univ 2)))

/-- **Section 4.1 formula**: for any initial probability distribution $\alpha \ne \pi$ on the
homogeneous triangle, $\lambda^\alpha = 1/4$, $\ell^\alpha = 1 - 3\alpha_{\min}$, and
$\varphi_\star^\alpha = \frac{1}{1 - 3\alpha_{\min}}(\alpha - \alpha_{\min}\mathbf{1})$. -/
theorem triangle_yaglomLimitVec_eq {α : Fin 3 → ℝ} (hα : IsProbDist α) (hne : α ≠ trianglePi) :
    let hπ := isProbDist_trianglePi.pos_of_isIrreducible_of_isStationaryMeasure
      isIrreducible_triangleMatrix
      (isReversibleMeasure_triangleMatrix.isStationaryMeasure isStochasticMatrix_triangleMatrix)
    dominantLambda isStochasticMatrix_triangleMatrix isReversibleMeasure_triangleMatrix hπ α =
        1 / 4 ∧
      ellAlpha isStochasticMatrix_triangleMatrix isReversibleMeasure_triangleMatrix hπ α =
        1 - 3 * triangleMin α ∧
      yaglomLimitVec isStochasticMatrix_triangleMatrix isReversibleMeasure_triangleMatrix hπ α =
        (1 / (1 - 3 * triangleMin α)) • (α - fun _ ↦ triangleMin α) := by
  intro hπ
  have hw_eig : (α - trianglePi) ᵥ* triangleMatrix = (1 / 4 : ℝ) • (α - trianglePi) := by
    have hdec := triangle_alpha_decomp hα
    have hsub : α - trianglePi =
        triangleCoeff2 α • triangleNu2 + triangleCoeff3 α • triangleNu3 := by
      conv_lhs => rw [hdec]
      abel
    rw [hsub, Matrix.add_vecMul, Matrix.smul_vecMul, Matrix.smul_vecMul, triangleNu2_vecMul,
      triangleNu3_vecMul, smul_add, smul_comm (triangleCoeff2 α), smul_comm (triangleCoeff3 α)]
  have hw_pow (t : ℕ) : muTime triangleMatrix α t - trianglePi =
      (1 / 4 : ℝ) ^ t • (α - trianglePi) := by
    induction t with
    | zero => rw [muTime_zero, pow_zero, one_smul]
    | succ k ih =>
      have hstat_pi : trianglePi ᵥ* triangleMatrix = trianglePi :=
        isReversibleMeasure_triangleMatrix.isStationaryMeasure isStochasticMatrix_triangleMatrix
      calc muTime triangleMatrix α (k + 1) - trianglePi
          = (muTime triangleMatrix α k - trianglePi + trianglePi) ᵥ* triangleMatrix -
              trianglePi := by
            rw [muTime_succ, sub_add_cancel]
        _ = (muTime triangleMatrix α k - trianglePi) ᵥ* triangleMatrix := by
            rw [Matrix.add_vecMul, hstat_pi, add_sub_cancel_right]
        _ = ((1 / 4 : ℝ) ^ k • (α - trianglePi)) ᵥ* triangleMatrix := by rw [ih]
        _ = (1 / 4 : ℝ) ^ (k + 1) • (α - trianglePi) := by
            rw [Matrix.smul_vecMul, hw_eig, smul_smul, pow_succ]
  have htend : Tendsto
      (fun t : ℕ ↦ (1 / (1 / 4 : ℝ) ^ t) • (muTime triangleMatrix α t - trianglePi))
      atTop (nhds (α - trianglePi)) := by
    have hconst : (fun t : ℕ ↦ (1 / (1 / 4 : ℝ) ^ t) • (muTime triangleMatrix α t - trianglePi)) =
        fun _ ↦ α - trianglePi := by
      ext t
      rw [hw_pow t, smul_smul, one_div, inv_mul_cancel₀ (pow_ne_zero t (by norm_num)), one_smul]
    rw [hconst]
    exact tendsto_const_nhds
  obtain ⟨hlam, _, hell, hyag⟩ := yaglomLimitVec_eq_of_asymptotic
    isStochasticMatrix_triangleMatrix isIrreducible_triangleMatrix
    isReversibleMeasure_triangleMatrix isProbDist_trianglePi
    pos_of_mem_spectrum_triangleMatrix hα hne (by norm_num : (0 : ℝ) < 1 / 4)
    (sub_ne_zero.mpr hne) htend
  have hell_val :
      Finset.univ.sup' Finset.univ_nonempty (fun y : Fin 3 ↦ -((α - trianglePi) y / trianglePi y)) =
        1 - 3 * triangleMin α := by
    rw [triangleMin_eq_inf']
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun y _ ↦ ?_
      have hmin : Finset.univ.inf' Finset.univ_nonempty α ≤ α y :=
        Finset.inf'_le α (Finset.mem_univ y)
      simp only [Pi.sub_apply, trianglePi_apply]
      linarith
    · obtain ⟨y₀, -, hy₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty α
      have h1 : 1 - 3 * Finset.univ.inf' Finset.univ_nonempty α =
          -((α - trianglePi) y₀ / trianglePi y₀) := by
        rw [hy₀]; simp only [Pi.sub_apply, trianglePi_apply]; ring
      rw [h1]
      exact Finset.le_sup' (fun y : Fin 3 ↦ -((α - trianglePi) y / trianglePi y))
        (Finset.mem_univ y₀)
  refine ⟨hlam, hell.trans hell_val, ?_⟩
  rw [hyag, hell_val]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, trianglePi_apply]
  have h1m : 1 - 3 * triangleMin α ≠ 0 := by
    have hpos := ellAlpha_pos isStochasticMatrix_triangleMatrix isReversibleMeasure_triangleMatrix
      isProbDist_trianglePi hπ hα hne
    linarith [hell.trans hell_val]
  field_simp [h1m]
  ring

end HomogeneousTriangle

/-! ### 2. Section 4.2: Inhomogeneous two-block mean-field chain (Proposition 4.1) -/

section TwoBlockMeanField

/-- Auxiliary two-block transition matrix $Q$ on `Fin n ⊕ Fin n`: intra-block entries
$(1 - \varepsilon)/n$ and inter-block entries $\varepsilon/n$. -/
noncomputable def meanFieldQ (n : ℕ) (ε : ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.of fun x y ↦ match x, y with
    | .inl _, .inl _ => (1 - ε) / n
    | .inr _, .inr _ => (1 - ε) / n
    | _, _ => ε / n

/-- Lazy two-block mean-field transition matrix $P = (1 - \gamma) Q + \gamma I$ on `Fin n ⊕ Fin n`.
-/
noncomputable def meanFieldP (n : ℕ) (ε γ : ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  (1 - γ) • meanFieldQ n ε + γ • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)

/-- Uniform stationary distribution $\pi \equiv 1/(2n)$ on `Fin n ⊕ Fin n`. -/
noncomputable def meanFieldPi (n : ℕ) (_ : Fin n ⊕ Fin n) : ℝ :=
  1 / (2 * n : ℝ)

@[simp, grind =]
lemma meanFieldQ_apply (n : ℕ) (ε : ℝ) (x y : Fin n ⊕ Fin n) :
    meanFieldQ n ε x y = match x, y with
      | .inl _, .inl _ => (1 - ε) / n
      | .inr _, .inr _ => (1 - ε) / n
      | _, _ => ε / n :=
  rfl

@[simp, grind =]
lemma meanFieldP_apply (n : ℕ) (ε γ : ℝ) (x y : Fin n ⊕ Fin n) :
    meanFieldP n ε γ x y =
      (1 - γ) * meanFieldQ n ε x y + if x = y then γ else 0 := by
  simp [meanFieldP, Matrix.one_apply]

@[simp, grind =]
lemma meanFieldPi_apply (n : ℕ) (x : Fin n ⊕ Fin n) :
    meanFieldPi n x = 1 / (2 * n : ℝ) :=
  rfl

/-- `meanFieldPi n` is a probability distribution on `Fin n ⊕ Fin n` whenever $n > 0$. -/
lemma isProbDist_meanFieldPi {n : ℕ} (hn : 0 < n) : IsProbDist (meanFieldPi n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨fun _ ↦ div_nonneg zero_le_one (mul_nonneg (by norm_num) hn_pos.le), ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
    Nat.cast_add, nsmul_eq_mul, meanFieldPi_apply]
  field_simp [hn_pos.ne']
  ring

/-- `meanFieldP n ε γ` is row-stochastic when $n > 0$, $\varepsilon \in (0, 1/2)$, and $\gamma \in
(0, 1)$. -/
lemma isStochasticMatrix_meanFieldP {n : ℕ} (hn : 0 < n) {ε γ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    IsStochasticMatrix (meanFieldP n ε γ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [meanFieldP_apply]
    have hq_nn : 0 ≤ meanFieldQ n ε x y := by
      cases x <;> cases y <;> simp only [meanFieldQ_apply]
      · exact div_nonneg (by linarith) hn_pos.le
      · exact div_nonneg hε0.le hn_pos.le
      · exact div_nonneg hε0.le hn_pos.le
      · exact div_nonneg (by linarith) hn_pos.le
    split_ifs
    · linarith [mul_nonneg (sub_nonneg.mpr hγ1.le) hq_nn]
    · linarith [mul_nonneg (sub_nonneg.mpr hγ1.le) hq_nn]
  · cases x with
    | inl i =>
      simp only [Fintype.sum_sum_type, meanFieldP_apply, meanFieldQ_apply,
        Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Sum.inl.injEq, reduceCtorEq, ite_false]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      field_simp [hn_pos.ne']
      ring
    | inr i =>
      simp only [Fintype.sum_sum_type, meanFieldP_apply, meanFieldQ_apply,
        Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, reduceCtorEq, ite_false, Sum.inr.injEq]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      field_simp [hn_pos.ne']
      ring

/-- `meanFieldP n ε γ` is reversible with respect to `meanFieldPi n`. -/
lemma isReversibleMeasure_meanFieldP (n : ℕ) (ε γ : ℝ) :
    IsReversibleMeasure (meanFieldP n ε γ) (meanFieldPi n) := by
  intro x y
  simp only [meanFieldPi_apply]
  congr 1
  cases x <;> cases y <;> simp [meanFieldP_apply, meanFieldQ_apply, eq_comm]

/-- `meanFieldP n ε γ` is irreducible when $n > 0$, $\varepsilon \in (0, 1/2)$, and $\gamma \in
(0, 1)$. -/
lemma isIrreducible_meanFieldP {n : ℕ} (hn : 0 < n) {ε γ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (meanFieldP n ε γ).IsIrreducible := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [isIrreducible_iff_exists_pow_pos
    (isStochasticMatrix_meanFieldP hn hε0 hε1 hγ0 hγ1).nonneg]
  intro x y
  refine ⟨1, by omega, ?_⟩
  rw [pow_one, meanFieldP_apply]
  have hq_pos : 0 < meanFieldQ n ε x y := by
    cases x <;> cases y <;> simp only [meanFieldQ_apply]
    · exact div_pos (by linarith) hn_pos
    · exact div_pos hε0 hn_pos
    · exact div_pos hε0 hn_pos
    · exact div_pos (by linarith) hn_pos
  have h1 : 0 < (1 - γ) * meanFieldQ n ε x y := mul_pos (sub_pos.mpr hγ1) hq_pos
  split_ifs <;> linarith

/-- Every real eigenvalue of `meanFieldP n ε γ` lies in $\{1, (1 - \gamma)(1 - 2\varepsilon) +
\gamma, \gamma\}$ and is hence strictly positive. -/
theorem pos_of_mem_spectrum_meanFieldP {n : ℕ} (hn : 0 < n) {ε γ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∀ r ∈ spectrum ℝ (meanFieldP n ε γ), 0 < r := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  intro r hr
  rw [mem_spectrum_iff_exists_mulVec_eq_smul] at hr
  obtain ⟨x, hx0, hPx⟩ := hr
  by_cases hrγ : r = γ
  · rw [hrγ]; exact hγ0
  · have hrow (z : Fin n ⊕ Fin n) :
        (r - γ) * x z = (1 - γ) * (meanFieldQ n ε *ᵥ x) z := by
      have hz := congrFun hPx z
      simp only [mulVec, dotProduct, meanFieldP_apply, add_mul, ite_mul, zero_mul,
        Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.smul_apply,
        smul_eq_mul, mul_assoc, ← Finset.mul_sum] at hz
      change (r - γ) * x z = (1 - γ) * ∑ i, meanFieldQ n ε z i * x i
      linarith
    set S₁ : ℝ := ∑ j : Fin n, x (.inl j)
    set S₂ : ℝ := ∑ j : Fin n, x (.inr j)
    have hQ_inl (i : Fin n) : (meanFieldQ n ε *ᵥ x) (.inl i) =
        ((1 - ε) * S₁ + ε * S₂) / n := by
      simp only [mulVec, dotProduct, Fintype.sum_sum_type, meanFieldQ_apply,
        ← Finset.mul_sum, S₁, S₂]
      ring
    have hQ_inr (i : Fin n) : (meanFieldQ n ε *ᵥ x) (.inr i) =
        (ε * S₁ + (1 - ε) * S₂) / n := by
      simp only [mulVec, dotProduct, Fintype.sum_sum_type, meanFieldQ_apply,
        ← Finset.mul_sum, S₁, S₂]
      ring
    have hsum1 : (r - γ) * S₁ = (1 - γ) * ((1 - ε) * S₁ + ε * S₂) := by
      calc (r - γ) * S₁
          = ∑ i : Fin n, (r - γ) * x (.inl i) := Finset.mul_sum ..
        _ = ∑ i : Fin n, (1 - γ) * (((1 - ε) * S₁ + ε * S₂) / n) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hrow (.inl i), hQ_inl i]
        _ = n * ((1 - γ) * (((1 - ε) * S₁ + ε * S₂) / n)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = (1 - γ) * ((1 - ε) * S₁ + ε * S₂) := by field_simp [hn_pos.ne']
    have hsum2 : (r - γ) * S₂ = (1 - γ) * (ε * S₁ + (1 - ε) * S₂) := by
      calc (r - γ) * S₂
          = ∑ i : Fin n, (r - γ) * x (.inr i) := Finset.mul_sum ..
        _ = ∑ i : Fin n, (1 - γ) * ((ε * S₁ + (1 - ε) * S₂) / n) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hrow (.inr i), hQ_inr i]
        _ = n * ((1 - γ) * ((ε * S₁ + (1 - ε) * S₂) / n)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = (1 - γ) * (ε * S₁ + (1 - ε) * S₂) := by field_simp [hn_pos.ne']
    have hS_ne : S₁ ≠ 0 ∨ S₂ ≠ 0 := by
      by_contra hno
      push Not at hno
      obtain ⟨hS1, hS2⟩ := hno
      apply hx0; ext z
      have hz := hrow z
      cases z with
      | inl i =>
        rw [hQ_inl i, hS1, hS2] at hz; simp only [mul_zero, add_zero, zero_div] at hz
        exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hrγ)
      | inr i =>
        rw [hQ_inr i, hS1, hS2] at hz; simp only [mul_zero, add_zero, zero_div] at hz
        exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hrγ)
    have hadd : (r - 1) * (S₁ + S₂) = 0 := by linarith
    have hsub : (r - ((1 - γ) * (1 - 2 * ε) + γ)) * (S₁ - S₂) = 0 := by
      have hid : (r - γ) * (S₁ - S₂) = (1 - γ) * (1 - 2 * ε) * (S₁ - S₂) := by linarith
      linarith
    rcases mul_eq_zero.mp hadd with hr1 | hsum0
    · linarith
    · rcases mul_eq_zero.mp hsub with hr2 | hdiff0
      · have hlam2_pos : 0 < (1 - γ) * (1 - 2 * ε) + γ := by
          nlinarith [mul_pos (sub_pos.mpr hγ1) (by linarith : 0 < 1 - 2 * ε)]
        linarith
      · exfalso
        have h1 : S₁ = 0 := by linarith
        have h2 : S₂ = 0 := by linarith
        rcases hS_ne with h | h <;> exact h (by assumption)

/-- Block-difference left eigenvector $v(x) = \frac{1}{\sqrt{2n}} \mathbf{1}_{\mathcal{X}_1}(x)
- \frac{1}{\sqrt{2n}} \mathbf{1}_{\mathcal{X}_2}(x)$ associated to
$\lambda_2 = (1 - \gamma)(1 - 2\varepsilon) + \gamma$. -/
noncomputable def meanFieldV (n : ℕ) (x : Fin n ⊕ Fin n) : ℝ :=
  match x with
  | .inl _ => 1 / √(2 * n : ℝ)
  | .inr _ => -(1 / √(2 * n : ℝ))

private def blockZero {n : ℕ} (i : Fin (n - 1)) : Fin n :=
  ⟨0, by have := i.isLt; omega⟩

private def blockSucc {n : ℕ} (i : Fin (n - 1)) : Fin n :=
  ⟨i.val + 1, by have := i.isLt; omega⟩

private lemma blockZero_ne_blockSucc {n : ℕ} (i : Fin (n - 1)) :
    blockZero i ≠ blockSucc i := by
  intro h
  have := congrArg Fin.val h
  dsimp [blockZero, blockSucc] at this
  omega

/-- Intra-block left eigenvectors $w_i(x) = \mathbf{1}_{x = \mathrm{inl}\,0} -
\mathbf{1}_{x = \mathrm{inl}\,(i+1)}$ ($0 \le i < n - 1$) for $\lambda_3 = \gamma$. -/
noncomputable def meanFieldW (n : ℕ) (i : Fin (n - 1)) (x : Fin n ⊕ Fin n) : ℝ :=
  if x = .inl ⟨0, by have := i.isLt; omega⟩ then 1
  else if x = .inl ⟨i.val + 1, by have := i.isLt; omega⟩ then -1
  else 0

/-- Intra-block left eigenvectors $z_i(x) = \mathbf{1}_{x = \mathrm{inr}\,0} -
\mathbf{1}_{x = \mathrm{inr}\,(i+1)}$ ($0 \le i < n - 1$) for $\lambda_3 = \gamma$. -/
noncomputable def meanFieldZ (n : ℕ) (i : Fin (n - 1)) (x : Fin n ⊕ Fin n) : ℝ :=
  if x = .inr ⟨0, by have := i.isLt; omega⟩ then 1
  else if x = .inr ⟨i.val + 1, by have := i.isLt; omega⟩ then -1
  else 0

private lemma sum_meanFieldW_inl (n : ℕ) (i : Fin (n - 1)) :
    ∑ j : Fin n, meanFieldW n i (.inl j) = 0 := by
  let z₀ : Fin n := ⟨0, by have := i.isLt; omega⟩
  let z₁ : Fin n := ⟨i.val + 1, by have := i.isLt; omega⟩
  have hne : z₀ ≠ z₁ := blockZero_ne_blockSucc i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z₀)]
  have hz₀ : meanFieldW n i (.inl z₀) = 1 := by
    simp only [meanFieldW, Sum.inl.injEq, ite_true, z₀]
  have herase : ∑ j ∈ Finset.univ.erase z₀, meanFieldW n i (.inl j) = -1 := by
    have hcongr : ∀ j ∈ Finset.univ.erase z₀,
        meanFieldW n i (.inl j) = if j = z₁ then -1 else 0 := by
      intro j hj
      have hj0 : j ≠ z₀ := (Finset.mem_erase.mp hj).1
      simp only [meanFieldW, Sum.inl.injEq, hj0, ite_false, z₀, z₁]
    have hmem : z₁ ∈ Finset.univ.erase z₀ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ z₁⟩
    rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
    simp only [hmem, ite_true]
  rw [hz₀, herase, add_neg_cancel]

private lemma sum_meanFieldW_inr (n : ℕ) (i : Fin (n - 1)) :
    ∑ j : Fin n, meanFieldW n i (.inr j) = 0 := by
  simp only [meanFieldW, reduceCtorEq, ite_false, Finset.sum_const_zero]

private lemma sum_meanFieldZ_inl (n : ℕ) (i : Fin (n - 1)) :
    ∑ j : Fin n, meanFieldZ n i (.inl j) = 0 := by
  simp only [meanFieldZ, reduceCtorEq, ite_false, Finset.sum_const_zero]

private lemma sum_meanFieldZ_inr (n : ℕ) (i : Fin (n - 1)) :
    ∑ j : Fin n, meanFieldZ n i (.inr j) = 0 := by
  let z₀ : Fin n := ⟨0, by have := i.isLt; omega⟩
  let z₁ : Fin n := ⟨i.val + 1, by have := i.isLt; omega⟩
  have hne : z₀ ≠ z₁ := blockZero_ne_blockSucc i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z₀)]
  have hz₀ : meanFieldZ n i (.inr z₀) = 1 := by
    simp only [meanFieldZ, Sum.inr.injEq, ite_true, z₀]
  have herase : ∑ j ∈ Finset.univ.erase z₀, meanFieldZ n i (.inr j) = -1 := by
    have hcongr : ∀ j ∈ Finset.univ.erase z₀,
        meanFieldZ n i (.inr j) = if j = z₁ then -1 else 0 := by
      intro j hj
      have hj0 : j ≠ z₀ := (Finset.mem_erase.mp hj).1
      simp only [meanFieldZ, Sum.inr.injEq, hj0, ite_false, z₀, z₁]
    have hmem : z₁ ∈ Finset.univ.erase z₀ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ z₁⟩
    rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
    simp only [hmem, ite_true]
  rw [hz₀, herase, add_neg_cancel]

/-- Orthogonality relations `\eqref{eq:orthogonal_to_1}`: $w_i$ and $z_i$ are orthogonal to both
block indicators $\mathbf{1}_{\mathcal{X}_1}$ and $\mathbf{1}_{\mathcal{X}_2}$. -/
lemma meanFieldW_Z_orthogonal_indicators (n : ℕ) (i : Fin (n - 1)) :
    (∑ x : Fin n ⊕ Fin n,
        meanFieldW n i x * (match x with | .inl _ => (1 : ℝ) | .inr _ => 0)) = 0 ∧
      (∑ x : Fin n ⊕ Fin n,
        meanFieldW n i x * (match x with | .inl _ => 0 | .inr _ => (1 : ℝ))) = 0 ∧
      (∑ x : Fin n ⊕ Fin n,
        meanFieldZ n i x * (match x with | .inl _ => (1 : ℝ) | .inr _ => 0)) = 0 ∧
      (∑ x : Fin n ⊕ Fin n,
        meanFieldZ n i x * (match x with | .inl _ => 0 | .inr _ => (1 : ℝ))) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Fintype.sum_sum_type, sum_meanFieldW_inl]
  · simp [Fintype.sum_sum_type, sum_meanFieldW_inr]
  · simp [Fintype.sum_sum_type, sum_meanFieldZ_inl]
  · simp [Fintype.sum_sum_type, sum_meanFieldZ_inr]

/-- `meanFieldV` is a left eigenvector of `meanFieldP n ε γ` with eigenvalue
$\lambda_2 = (1 - \gamma)(1 - 2\varepsilon) + \gamma$. -/
lemma meanFieldV_vecMul {n : ℕ} (hn : 0 < n) (ε γ : ℝ) :
    meanFieldV n ᵥ* meanFieldP n ε γ = ((1 - γ) * (1 - 2 * ε) + γ) • meanFieldV n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  ext y
  cases y with
  | inl j =>
    simp only [vecMul, dotProduct, Fintype.sum_sum_type, meanFieldP_apply, meanFieldQ_apply,
      meanFieldV, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Sum.inl.injEq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, reduceCtorEq, ite_false, Pi.smul_apply, smul_eq_mul]
    field_simp [hn_pos.ne']
    ring
  | inr j =>
    simp only [vecMul, dotProduct, Fintype.sum_sum_type, meanFieldP_apply, meanFieldQ_apply,
      meanFieldV, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, reduceCtorEq, ite_false,
      Sum.inr.injEq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.smul_apply, smul_eq_mul]
    field_simp [hn_pos.ne']
    ring

/-- Each `meanFieldW n i` is a left eigenvector of `meanFieldP n ε γ` with eigenvalue $\gamma$. -/
lemma meanFieldW_vecMul (n : ℕ) (ε γ : ℝ) (i : Fin (n - 1)) :
    meanFieldW n i ᵥ* meanFieldP n ε γ = γ • meanFieldW n i := by
  ext y
  have hq : ∑ x : Fin n ⊕ Fin n, meanFieldW n i x * meanFieldQ n ε x y = 0 := by
    cases y with
    | inl j =>
      simp only [Fintype.sum_sum_type, meanFieldQ_apply, ← Finset.sum_mul, sum_meanFieldW_inl,
        sum_meanFieldW_inr, zero_mul, add_zero]
    | inr j =>
      simp only [Fintype.sum_sum_type, meanFieldQ_apply, ← Finset.sum_mul, sum_meanFieldW_inl,
        sum_meanFieldW_inr, zero_mul, add_zero]
  have h1 : ∑ x : Fin n ⊕ Fin n, meanFieldW n i x * ((1 - γ) * meanFieldQ n ε x y) = 0 := by
    have hcomm : (fun x ↦ meanFieldW n i x * ((1 - γ) * meanFieldQ n ε x y)) =
        fun x ↦ (1 - γ) * (meanFieldW n i x * meanFieldQ n ε x y) := by
      ext x; ring
    rw [hcomm, ← Finset.mul_sum, hq, mul_zero]
  simp only [vecMul, dotProduct, meanFieldP_apply, mul_add, Finset.sum_add_distrib]
  rw [h1, zero_add]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.smul_apply,
    smul_eq_mul]
  ring

/-- Each `meanFieldZ n i` is a left eigenvector of `meanFieldP n ε γ` with eigenvalue $\gamma$. -/
lemma meanFieldZ_vecMul (n : ℕ) (ε γ : ℝ) (i : Fin (n - 1)) :
    meanFieldZ n i ᵥ* meanFieldP n ε γ = γ • meanFieldZ n i := by
  ext y
  have hq : ∑ x : Fin n ⊕ Fin n, meanFieldZ n i x * meanFieldQ n ε x y = 0 := by
    cases y with
    | inl j =>
      simp only [Fintype.sum_sum_type, meanFieldQ_apply, ← Finset.sum_mul, sum_meanFieldZ_inl,
        sum_meanFieldZ_inr, zero_mul, add_zero]
    | inr j =>
      simp only [Fintype.sum_sum_type, meanFieldQ_apply, ← Finset.sum_mul, sum_meanFieldZ_inl,
        sum_meanFieldZ_inr, zero_mul, add_zero]
  have h1 : ∑ x : Fin n ⊕ Fin n, meanFieldZ n i x * ((1 - γ) * meanFieldQ n ε x y) = 0 := by
    have hcomm : (fun x ↦ meanFieldZ n i x * ((1 - γ) * meanFieldQ n ε x y)) =
        fun x ↦ (1 - γ) * (meanFieldZ n i x * meanFieldQ n ε x y) := by
      ext x; ring
    rw [hcomm, ← Finset.mul_sum, hq, mul_zero]
  simp only [vecMul, dotProduct, meanFieldP_apply, mul_add, Finset.sum_add_distrib]
  rw [h1, zero_add]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.smul_apply,
    smul_eq_mul]
  ring

private lemma meanField_alpha_decomp {n : ℕ} (hn : 0 < n) {α : Fin n ⊕ Fin n → ℝ}
    (hα : IsProbDist α) :
    let m₁ := ∑ j : Fin n, α (.inl j)
    let m₂ := ∑ j : Fin n, α (.inr j)
    α - meanFieldPi n =
      ((m₁ - m₂) / √(2 * n : ℝ)) • meanFieldV n +
        ∑ i : Fin (n - 1),
          ((m₁ / n - α (.inl (blockSucc i))) • meanFieldW n i +
           (m₂ / n - α (.inr (blockSucc i))) • meanFieldZ n i) := by
  intro m₁ m₂
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h2n_pos : (0 : ℝ) < 2 * n := by positivity
  have hm_sum : m₁ + m₂ = 1 := by
    simpa [Fintype.sum_sum_type, m₁, m₂] using hα.sum_eq_one
  have hv_inl (j : Fin n) :
      ((m₁ - m₂) / √(2 * n : ℝ)) * meanFieldV n (.inl j) = m₁ / n - 1 / (2 * n : ℝ) := by
    simp only [meanFieldV]
    rw [div_mul_div_comm, Real.mul_self_sqrt h2n_pos.le]
    have hdiff : m₁ - m₂ = 2 * m₁ - 1 := by linarith
    rw [hdiff]
    field_simp [hn_pos.ne']
  have hv_inr (j : Fin n) :
      ((m₁ - m₂) / √(2 * n : ℝ)) * meanFieldV n (.inr j) = m₂ / n - 1 / (2 * n : ℝ) := by
    simp only [meanFieldV]
    rw [mul_neg, div_mul_div_comm, Real.mul_self_sqrt h2n_pos.le]
    have hdiff : m₂ - m₁ = 2 * m₂ - 1 := by linarith
    field_simp [hn_pos.ne']
    linarith
  ext x
  cases x with
  | inl j =>
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      meanFieldPi_apply, hv_inl j, meanFieldZ, reduceCtorEq, ite_false, mul_zero, add_zero]
    by_cases hj : j.val = 0
    · have hj0 : j = ⟨0, hn⟩ := Fin.ext hj
      subst hj0
      have hw_sum : ∑ i : Fin (n - 1),
          (m₁ / n - α (.inl (blockSucc i))) * meanFieldW n i (.inl ⟨0, hn⟩) =
          ∑ i : Fin (n - 1), (m₁ / n - α (.inl (blockSucc i))) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [meanFieldW, Sum.inl.injEq, ite_true, mul_one]
      rw [hw_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hsplit : m₁ = α (.inl ⟨0, hn⟩) +
          ∑ i : Fin (n - 1), α (.inl (blockSucc i)) := by
        obtain ⟨k, hk⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
        subst hk
        simp only [m₁]
        rw [Fin.sum_univ_succ]
        rfl
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]
        norm_num
      rw [hcast]
      field_simp [hn_pos.ne']
      rw [hsplit]
      ring
    · have hj_lt : j.val - 1 < n - 1 := by omega
      let i₀ : Fin (n - 1) := ⟨j.val - 1, hj_lt⟩
      have hi₀_eq : (⟨i₀.val + 1, by have := i₀.isLt; omega⟩ : Fin n) = j :=
        Fin.ext (by dsimp [i₀]; omega)
      have hw_single : ∑ i : Fin (n - 1),
          (m₁ / n - α (.inl (blockSucc i))) * meanFieldW n i (.inl j) =
          -(m₁ / n - α (.inl j)) := by
        rw [Finset.sum_eq_single i₀]
        · have hne0 : j ≠ ⟨0, hn⟩ := fun h ↦ hj (congrArg Fin.val h)
          simp only [meanFieldW, Sum.inl.injEq, hne0, hi₀_eq, ite_false, ite_true, mul_neg,
            mul_one]
          rw [show blockSucc i₀ = j from hi₀_eq]
        · intro i _ hne_i
          have hne0 : j ≠ ⟨0, hn⟩ := fun h ↦ hj (congrArg Fin.val h)
          have hnei : j ≠ ⟨i.val + 1, by have := i.isLt; omega⟩ := fun h ↦
            hne_i (Fin.ext (by have := congrArg Fin.val h; dsimp [i₀] at *; omega))
          simp only [meanFieldW, Sum.inl.injEq, hne0, hnei, ite_false, mul_zero]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      rw [hw_single]
      ring
  | inr j =>
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      meanFieldPi_apply, hv_inr j, meanFieldW, reduceCtorEq, ite_false, mul_zero, zero_add]
    by_cases hj : j.val = 0
    · have hj0 : j = ⟨0, hn⟩ := Fin.ext hj
      subst hj0
      have hz_sum : ∑ i : Fin (n - 1),
          (m₂ / n - α (.inr (blockSucc i))) * meanFieldZ n i (.inr ⟨0, hn⟩) =
          ∑ i : Fin (n - 1), (m₂ / n - α (.inr (blockSucc i))) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [meanFieldZ, Sum.inr.injEq, ite_true, mul_one]
      rw [hz_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hsplit : m₂ = α (.inr ⟨0, hn⟩) +
          ∑ i : Fin (n - 1), α (.inr (blockSucc i)) := by
        obtain ⟨k, hk⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
        subst hk
        simp only [m₂]
        rw [Fin.sum_univ_succ]
        rfl
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]
        norm_num
      rw [hcast]
      field_simp [hn_pos.ne']
      rw [hsplit]
      ring
    · have hj_lt : j.val - 1 < n - 1 := by omega
      let i₀ : Fin (n - 1) := ⟨j.val - 1, hj_lt⟩
      have hi₀_eq : (⟨i₀.val + 1, by have := i₀.isLt; omega⟩ : Fin n) = j :=
        Fin.ext (by dsimp [i₀]; omega)
      have hz_single : ∑ i : Fin (n - 1),
          (m₂ / n - α (.inr (blockSucc i))) * meanFieldZ n i (.inr j) =
          -(m₂ / n - α (.inr j)) := by
        rw [Finset.sum_eq_single i₀]
        · have hne0 : j ≠ ⟨0, hn⟩ := fun h ↦ hj (congrArg Fin.val h)
          simp only [meanFieldZ, Sum.inr.injEq, hne0, hi₀_eq, ite_false, ite_true, mul_neg,
            mul_one]
          rw [show blockSucc i₀ = j from hi₀_eq]
        · intro i _ hne_i
          have hne0 : j ≠ ⟨0, hn⟩ := fun h ↦ hj (congrArg Fin.val h)
          have hnei : j ≠ ⟨i.val + 1, by have := i.isLt; omega⟩ := fun h ↦
            hne_i (Fin.ext (by have := congrArg Fin.val h; dsimp [i₀] at *; omega))
          simp only [meanFieldZ, Sum.inr.injEq, hne0, hnei, ite_false, mul_zero]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      rw [hz_single]
      ring

/-- **Proposition 4.1 (Trichotomy for the inhomogeneous two-block mean-field chain)**:
for $n > 0$, $\varepsilon \in (0, 1/2)$, $\gamma \in (0, 1)$, and any initial probability
distribution $\alpha \ne \pi$ on `Fin n ⊕ Fin n`:
1. If $\alpha(\mathcal{X}_1) > \alpha(\mathcal{X}_2)$, then $\varphi_\star^\alpha = \frac{1}{n}
   \mathbf{1}_{\mathcal{X}_1}$.
2. If $\alpha(\mathcal{X}_1) < \alpha(\mathcal{X}_2)$, then $\varphi_\star^\alpha = \frac{1}{n}
   \mathbf{1}_{\mathcal{X}_2}$.
3. If $\alpha(\mathcal{X}_1) = \alpha(\mathcal{X}_2)$, then $\ell^\alpha = n(\frac{1}{n} -
   2\alpha_{\min})$ and $\varphi_\star^\alpha$ equals the intra-block boundary projection
   `\eqref{eq:limit-phi-equal-size}`. -/
theorem meanField_yaglom_trichotomy {n : ℕ} (hn : 0 < n) {ε γ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {α : Fin n ⊕ Fin n → ℝ} (hα : IsProbDist α) (hne : α ≠ meanFieldPi n) :
    let _ : Nonempty (Fin n ⊕ Fin n) := ⟨.inl ⟨0, hn⟩⟩
    let hP := isStochasticMatrix_meanFieldP hn hε0 hε1 hγ0 hγ1
    let hIrr := isIrreducible_meanFieldP hn hε0 hε1 hγ0 hγ1
    let hrev := isReversibleMeasure_meanFieldP n ε γ
    let hπ_prob := isProbDist_meanFieldPi hn
    let hπ := hπ_prob.pos_of_isIrreducible_of_isStationaryMeasure hIrr (hrev.isStationaryMeasure hP)
    let m₁ := ∑ j : Fin n, α (.inl j)
    let m₂ := ∑ j : Fin n, α (.inr j)
    (m₂ < m₁ →
      yaglomLimitVec hP hrev hπ α =
        fun x : Fin n ⊕ Fin n ↦ match x with | .inl _ => 1 / (n : ℝ) | .inr _ => 0) ∧
    (m₁ < m₂ →
      yaglomLimitVec hP hrev hπ α =
        fun x : Fin n ⊕ Fin n ↦ match x with | .inl _ => 0 | .inr _ => 1 / (n : ℝ)) ∧
    (m₁ = m₂ →
      let α_min := Finset.univ.inf' Finset.univ_nonempty α
      ellAlpha hP hrev hπ α = n * (1 / (n : ℝ) - 2 * α_min) ∧
      yaglomLimitVec hP hrev hπ α =
        (1 / (2 * n : ℝ)) • ((fun _ ↦ 1) +
          (1 / (1 / (n : ℝ) - 2 * α_min)) •
            ∑ i : Fin (n - 1),
              ((1 / (n : ℝ) - 2 * α (.inl ⟨i.val + 1, by have := i.isLt; omega⟩)) •
                meanFieldW n i +
               (1 / (n : ℝ) - 2 * α (.inr ⟨i.val + 1, by have := i.isLt; omega⟩)) •
                meanFieldZ n i))) := by
  intro _ hP hIrr hrev hπ_prob hπ m₁ m₂
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h2n_pos : (0 : ℝ) < 2 * n := by positivity
  have hspec := pos_of_mem_spectrum_meanFieldP hn hε0 hε1 hγ0 hγ1
  have hstat := hrev.isStationaryMeasure hP
  set lam2 : ℝ := (1 - γ) * (1 - 2 * ε) + γ
  have hlam2_pos : 0 < lam2 := by
    nlinarith [mul_pos (sub_pos.mpr hγ1) (by linarith : 0 < 1 - 2 * ε)]
  have hγ_lt_lam2 : γ < lam2 := by
    have : 0 < (1 - γ) * (1 - 2 * ε) := mul_pos (sub_pos.mpr hγ1) (by linarith)
    dsimp [lam2]; linarith
  set a : ℝ := (m₁ - m₂) / √(2 * n : ℝ)
  set u_rest : Fin n ⊕ Fin n → ℝ := ∑ i : Fin (n - 1),
    ((m₁ / n - α (.inl (blockSucc i))) • meanFieldW n i +
     (m₂ / n - α (.inr (blockSucc i))) • meanFieldZ n i)
  have hu_eig : u_rest ᵥ* meanFieldP n ε γ = γ • u_rest := by
    dsimp [u_rest]
    rw [Matrix.sum_vecMul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.add_vecMul, Matrix.smul_vecMul, Matrix.smul_vecMul, meanFieldW_vecMul,
      meanFieldZ_vecMul, smul_add, smul_comm (m₁ / n - α (.inl (blockSucc i))),
      smul_comm (m₂ / n - α (.inr (blockSucc i)))]
  have hpow (t : ℕ) : muTime (meanFieldP n ε γ) α t - meanFieldPi n =
      lam2 ^ t • (a • meanFieldV n) + γ ^ t • u_rest := by
    induction t with
    | zero =>
      rw [muTime_zero, pow_zero, pow_zero, one_smul, one_smul]
      exact meanField_alpha_decomp hn hα
    | succ k ih =>
      calc muTime (meanFieldP n ε γ) α (k + 1) - meanFieldPi n
          = (muTime (meanFieldP n ε γ) α k - meanFieldPi n + meanFieldPi n) ᵥ*
              meanFieldP n ε γ - meanFieldPi n := by
            rw [muTime_succ, sub_add_cancel]
        _ = (muTime (meanFieldP n ε γ) α k - meanFieldPi n) ᵥ* meanFieldP n ε γ := by
            rw [Matrix.add_vecMul, hstat, add_sub_cancel_right]
        _ = (lam2 ^ k • (a • meanFieldV n) + γ ^ k • u_rest) ᵥ* meanFieldP n ε γ := by
            rw [ih]
        _ = lam2 ^ (k + 1) • (a • meanFieldV n) + γ ^ (k + 1) • u_rest := by
            rw [Matrix.add_vecMul, Matrix.smul_vecMul, Matrix.smul_vecMul, Matrix.smul_vecMul,
              meanFieldV_vecMul hn ε γ, hu_eig]
            ext x
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_succ]
            ring
  refine ⟨fun hm12 ↦ ?_, fun hm21 ↦ ?_, fun hmeq ↦ ?_⟩
  · have ha_pos : 0 < a := div_pos (sub_pos.mpr hm12) (Real.sqrt_pos.mpr h2n_pos)
    have hav_ne : a • meanFieldV n ≠ 0 := by
      intro h0
      have hx := congrFun h0 (.inl ⟨0, hn⟩)
      simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, meanFieldV] at hx
      exact absurd hx (mul_ne_zero ha_pos.ne' (one_div_ne_zero (Real.sqrt_pos.mpr h2n_pos).ne'))
    have htend : Tendsto
        (fun t : ℕ ↦ (1 / lam2 ^ t) • (muTime (meanFieldP n ε γ) α t - meanFieldPi n))
        atTop (nhds (a • meanFieldV n)) := by
      have hr : Tendsto (fun t : ℕ ↦ (γ / lam2) ^ t) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hγ0.le hlam2_pos.le)
          ((div_lt_one hlam2_pos).mpr hγ_lt_lam2)
      have h0 : Tendsto (fun t : ℕ ↦ (γ / lam2) ^ t • u_rest) atTop (nhds 0) := by
        simpa using hr.smul_const u_rest
      have hadd := (tendsto_const_nhds (x := a • meanFieldV n)).add h0
      rw [add_zero] at hadd
      refine hadd.congr fun t ↦ ?_
      rw [hpow t, smul_add, smul_smul, smul_smul, one_div,
        inv_mul_cancel₀ (pow_ne_zero t hlam2_pos.ne'), one_mul, div_pow, div_eq_inv_mul, mul_smul]
    obtain ⟨_, _, _, hyag⟩ := yaglomLimitVec_eq_of_asymptotic
      hP hIrr hrev hπ_prob hspec hα hne hlam2_pos hav_ne htend
    have hsup : Finset.univ.sup' Finset.univ_nonempty
        (fun y : Fin n ⊕ Fin n ↦ -((a • meanFieldV n) y / meanFieldPi n y)) =
        m₁ - m₂ := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le _ _ fun y _ ↦ ?_
        cases y with
        | inl j =>
          have hle0 : -((a • meanFieldV n) (.inl j) / meanFieldPi n (.inl j)) ≤ 0 := by
            simp only [Pi.smul_apply, smul_eq_mul, meanFieldV, meanFieldPi_apply]
            exact neg_nonpos.mpr (div_nonneg (mul_nonneg ha_pos.le (by positivity)) (by positivity))
          linarith
        | inr j =>
          simp only [Pi.smul_apply, smul_eq_mul, meanFieldV, meanFieldPi_apply, a]
          rw [mul_neg, neg_div, neg_neg, div_mul_div_comm, Real.mul_self_sqrt h2n_pos.le]
          field_simp [h2n_pos.ne']
          linarith
      · have hval : m₁ - m₂ =
            -((a • meanFieldV n) (.inr ⟨0, hn⟩) / meanFieldPi n (.inr ⟨0, hn⟩)) := by
          simp only [Pi.smul_apply, smul_eq_mul, meanFieldV, meanFieldPi_apply, a]
          rw [mul_neg, neg_div, neg_neg, div_mul_div_comm, Real.mul_self_sqrt h2n_pos.le]
          field_simp [h2n_pos.ne']
        rw [hval]
        exact Finset.le_sup' (fun y ↦ -((a • meanFieldV n) y / meanFieldPi n y))
          (Finset.mem_univ (.inr ⟨0, hn⟩))
    rw [hyag, hsup]
    have hdiff_ne : m₁ - m₂ ≠ 0 := (sub_pos.mpr hm12).ne'
    ext x
    cases x with
    | inl j =>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, meanFieldV, meanFieldPi_apply, a]
      rw [div_mul_div_comm, Real.mul_self_sqrt h2n_pos.le]
      field_simp [hn_pos.ne', hdiff_ne]
      ring
    | inr j =>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, meanFieldV, meanFieldPi_apply, a]
      rw [mul_neg, div_mul_div_comm, Real.mul_self_sqrt h2n_pos.le]
      field_simp [hn_pos.ne', hdiff_ne]
      ring
  · have ha_neg : a < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hm21) (Real.sqrt_pos.mpr h2n_pos)
    have hav_ne : a • meanFieldV n ≠ 0 := by
      intro h0
      have hx := congrFun h0 (.inl ⟨0, hn⟩)
      simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, meanFieldV] at hx
      exact absurd hx (mul_ne_zero ha_neg.ne (one_div_ne_zero (Real.sqrt_pos.mpr h2n_pos).ne'))
    have htend : Tendsto
        (fun t : ℕ ↦ (1 / lam2 ^ t) • (muTime (meanFieldP n ε γ) α t - meanFieldPi n))
        atTop (nhds (a • meanFieldV n)) := by
      have hr : Tendsto (fun t : ℕ ↦ (γ / lam2) ^ t) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hγ0.le hlam2_pos.le)
          ((div_lt_one hlam2_pos).mpr hγ_lt_lam2)
      have h0 : Tendsto (fun t : ℕ ↦ (γ / lam2) ^ t • u_rest) atTop (nhds 0) := by
        simpa using hr.smul_const u_rest
      have hadd := (tendsto_const_nhds (x := a • meanFieldV n)).add h0
      rw [add_zero] at hadd
      refine hadd.congr fun t ↦ ?_
      rw [hpow t, smul_add, smul_smul, smul_smul, one_div,
        inv_mul_cancel₀ (pow_ne_zero t hlam2_pos.ne'), one_mul, div_pow, div_eq_inv_mul, mul_smul]
    obtain ⟨_, _, _, hyag⟩ := yaglomLimitVec_eq_of_asymptotic
      hP hIrr hrev hπ_prob hspec hα hne hlam2_pos hav_ne htend
    have hsup : Finset.univ.sup' Finset.univ_nonempty
        (fun y : Fin n ⊕ Fin n ↦ -((a • meanFieldV n) y / meanFieldPi n y)) =
        m₂ - m₁ := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le _ _ fun y _ ↦ ?_
        cases y with
        | inl j =>
          simp only [Pi.smul_apply, smul_eq_mul, meanFieldV, meanFieldPi_apply, a]
          rw [div_mul_div_comm, Real.mul_self_sqrt h2n_pos.le]
          field_simp [h2n_pos.ne']
          linarith
        | inr j =>
          have hle0 : -((a • meanFieldV n) (.inr j) / meanFieldPi n (.inr j)) ≤ 0 := by
            simp only [Pi.smul_apply, smul_eq_mul, meanFieldV, meanFieldPi_apply]
            rw [mul_neg, neg_div, neg_neg]
            exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ha_neg.le
              (by positivity)) (by positivity)
          linarith
      · have hval : m₂ - m₁ =
            -((a • meanFieldV n) (.inl ⟨0, hn⟩) / meanFieldPi n (.inl ⟨0, hn⟩)) := by
          simp only [Pi.smul_apply, smul_eq_mul, meanFieldV, meanFieldPi_apply, a]
          rw [div_mul_div_comm, Real.mul_self_sqrt h2n_pos.le]
          field_simp [h2n_pos.ne']
          ring
        rw [hval]
        exact Finset.le_sup' (fun y ↦ -((a • meanFieldV n) y / meanFieldPi n y))
          (Finset.mem_univ (.inl ⟨0, hn⟩))
    rw [hyag, hsup]
    have hdiff_ne : m₂ - m₁ ≠ 0 := (sub_pos.mpr hm21).ne'
    ext x
    cases x with
    | inl j =>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, meanFieldV, meanFieldPi_apply, a]
      rw [div_mul_div_comm, Real.mul_self_sqrt h2n_pos.le]
      field_simp [hn_pos.ne', hdiff_ne]
      ring
    | inr j =>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, meanFieldV, meanFieldPi_apply, a]
      rw [mul_neg, div_mul_div_comm, Real.mul_self_sqrt h2n_pos.le]
      field_simp [hn_pos.ne', hdiff_ne]
      ring
  · intro α_min
    have hm_sum : m₁ + m₂ = 1 := by
      simpa [Fintype.sum_sum_type, m₁, m₂] using hα.sum_eq_one
    have hm1_half : m₁ = 1 / 2 := by linarith
    have hm2_half : m₂ = 1 / 2 := by linarith
    have ha0 : a = 0 := by simp [a, hmeq]
    have hu_eq : u_rest = α - meanFieldPi n := by
      have hd := meanField_alpha_decomp hn hα
      dsimp [u_rest]
      rw [hd, show (m₁ - m₂) / √(2 * n : ℝ) = a from rfl, ha0, zero_smul, zero_add]
    have hu_ne : u_rest ≠ 0 := hu_eq.symm ▸ sub_ne_zero.mpr hne
    have htend : Tendsto
        (fun t : ℕ ↦ (1 / γ ^ t) • (muTime (meanFieldP n ε γ) α t - meanFieldPi n))
        atTop (nhds u_rest) := by
      have hconst : (fun t : ℕ ↦ (1 / γ ^ t) • (muTime (meanFieldP n ε γ) α t - meanFieldPi n)) =
          fun _ ↦ u_rest := by
        ext t
        rw [hpow t, ha0, zero_smul, smul_zero, zero_add, smul_smul, one_div,
          inv_mul_cancel₀ (pow_ne_zero t hγ0.ne'), one_smul]
      rw [hconst]
      exact tendsto_const_nhds
    obtain ⟨_, _, hell, hyag⟩ := yaglomLimitVec_eq_of_asymptotic
      hP hIrr hrev hπ_prob hspec hα hne hγ0 hu_ne htend
    have hsup : Finset.univ.sup' Finset.univ_nonempty
        (fun y : Fin n ⊕ Fin n ↦ -(u_rest y / meanFieldPi n y)) =
        n * (1 / (n : ℝ) - 2 * α_min) := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le _ _ fun y _ ↦ ?_
        have hle_min : α_min ≤ α y := Finset.inf'_le α (Finset.mem_univ y)
        rw [hu_eq, Pi.sub_apply, meanFieldPi_apply]
        have hrew : -((α y - 1 / (2 * n : ℝ)) / (1 / (2 * n : ℝ))) =
            n * (1 / (n : ℝ) - 2 * α y) := by field_simp [hn_pos.ne']; ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_left (by linarith) hn_pos.le
      · obtain ⟨y₀, -, hy₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty α
        have hval : n * (1 / (n : ℝ) - 2 * α_min) = -(u_rest y₀ / meanFieldPi n y₀) := by
          rw [hu_eq, Pi.sub_apply, meanFieldPi_apply, show α_min = α y₀ from hy₀]
          field_simp [hn_pos.ne']; ring
        rw [hval]
        exact Finset.le_sup' (fun y ↦ -(u_rest y / meanFieldPi n y)) (Finset.mem_univ y₀)
    have hell_pos : 0 < n * (1 / (n : ℝ) - 2 * α_min) := by
      rw [← hsup, ← hell]
      exact ellAlpha_pos hP hrev hπ_prob hπ hα hne
    have hden_ne : 1 / (n : ℝ) - 2 * α_min ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hell_pos; exact lt_irrefl 0 hell_pos
    have hu_formula : u_rest =
        (1 / 2 : ℝ) • ∑ i : Fin (n - 1),
          ((1 / (n : ℝ) - 2 * α (.inl ⟨i.val + 1, by have := i.isLt; omega⟩)) •
            meanFieldW n i +
           (1 / (n : ℝ) - 2 * α (.inr ⟨i.val + 1, by have := i.isLt; omega⟩)) •
            meanFieldZ n i) := by
      dsimp [u_rest]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsucc : blockSucc i = ⟨i.val + 1, by have := i.isLt; omega⟩ := rfl
      rw [hm1_half, hm2_half, hsucc, smul_add, smul_smul, smul_smul]
      congr 2 <;> ring
    refine ⟨hell.trans hsup, ?_⟩
    rw [hyag, hsup, hu_formula]
    ext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, meanFieldPi_apply]
    field_simp [hn_pos.ne', hden_ne]
    ring

end TwoBlockMeanField

end Papers.arxiv_2409_19246
