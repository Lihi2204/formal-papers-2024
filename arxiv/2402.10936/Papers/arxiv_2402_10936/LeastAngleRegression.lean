module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Calos García-Marino, Carmen
   Calvo-Jurado, Enrique García-Macías, "Sparse Polynomial Chaos Expansion for Universal
   Stochastic Kriging", arXiv:2402.10936 (v1), https://arxiv.org/abs/2402.10936, DOI:
   https://doi.org/10.1016/j.cam.2024.115794. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Papers.arxiv_2402_10936.LassoOptimality

/-!
# Least Angle Regression Geometry, Step Size, and Sign-Crossing Witness (`arXiv:2402.10936v1`)

Formalizes Least Angle Regression (LAR) equiangular geometry, exact join step size, standardized
rank cap, complexity comparisons, sign-crossing counterexample (Erratum 2), and positive concrete
LAR witness from Section 3.2 (`\label{sec_LAR}`, lines 251–262) of J. C. García-Merino,
C. Calvo-Jurado, and E. García-Macías, *Sparse Polynomial Chaos Expansion for Universal Stochastic
Kriging* (`arXiv:2402.10936v1`, `aa_R_manuscript_clean.tex`).

## Main declarations (`namespace Papers.arxiv_2402_10936`)

* **LAR geometry**: `signedActiveMatrix`, `larActiveGram`, `larEquiangularScale`, `larWeightVec`,
  `larEquiangularDir`, `larActiveCoeffDir`, `mulVec_larActiveCoeffDir`, `posDef_larActiveGram`,
  `isUnit_det_larActiveGram`, `zero_lt_sum_inv_larActiveGram`, `larEquiangularScale_pos`,
  `larEquiangularScale_ne_zero`, `sum_sq_larEquiangularDir_eq_one`,
  `mul_transpose_mulVec_larEquiangularDir`, `abs_transpose_mulVec_larEquiangularDir_of_mem`,
  `mem_range_signedActiveMatrix_larUnitCorr`, `sum_sq_eq_add_sum_sq_sub_of_corr_eq_one`,
  `sum_sq_larUnitCorr_le`, `sum_sq_eq_sum_sq_larUnitCorr_iff`, `eq_larUnitCorr_of_mem_range`,
  `le_larEquiangularScale_of_unit_corr`, `mul_transpose_mulVec_sub_smul_larEquiangularDir`,
  `multipleOlsEstimate_signedActiveMatrix_eq`, `larEquiangularDir_singleton`.
* **Step size, rank cap & complexity**: `larStepSize`, `larStepSize_def`, `isLeast_larStepSize`,
  `larStepSize_pos_and_le`, `abs_corr_lt_of_lt_larStepSize`,
  `card_le_min_sub_one_of_isStandardizedDesign`, `lar_complexity_lt_two_mul_quad`,
  `lar_complexity_lt_two_mul_cube`.
* **Witnesses**: `signCrossDesign`, `signCrossResponse`, `not_isMinOn_lassoSqObj_signCross_step3`,
  `posLarDesign`, `posLarResponse`, `posLar_witness`.

## Source correspondence

From `aa_R_manuscript_clean.tex`, Section 3.2 (`\label{sec_LAR}`,
lines 251–262):
* LAR Steps 1–5, $u_{\mathcal{A}_i}$, $\zeta_i$, rank cap, and complexity: `signedActiveMatrix`,
  `larActiveGram`, `larEquiangularScale`, `larWeightVec`, `larEquiangularDir`,
  `larActiveCoeffDir`, `larStepSize`, `sum_sq_larEquiangularDir_eq_one`,
  `mul_transpose_mulVec_larEquiangularDir`, `sum_sq_larUnitCorr_le`,
  `le_larEquiangularScale_of_unit_corr`, `multipleOlsEstimate_signedActiveMatrix_eq`,
  `isLeast_larStepSize`, `larEquiangularDir_singleton`,
  `card_le_min_sub_one_of_isStandardizedDesign`, `lar_complexity_lt_two_mul_quad`,
  `lar_complexity_lt_two_mul_cube`, `not_isMinOn_lassoSqObj_signCross_step3`, `posLar_witness`.

## Formalization Notes

Statement discrepancy in Section 3.2:
2. Lines 251 and 253–259 state that LASSO is solved by unmodified LAR Steps 1–5 without the
   sign-crossing drop rule of Efron et al. (2004); unmodified LAR diverges from LASSO KKT solutions
   whenever an active coordinate crosses zero (`not_isMinOn_lassoSqObj_signCross_step3`).
-/

@[expose] public section

open ProbabilityTheory Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2402_10936

private lemma dotProduct_mulVec_eq_transpose {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (r : ι → ℝ) (v : κ → ℝ) : r ⬝ᵥ (A *ᵥ v) = (Aᵀ *ᵥ r) ⬝ᵥ v := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma inv_mulVec_ones_of_eq {n : Type*} [Fintype n] [DecidableEq n] {G : Matrix n n ℝ}
    (hDet : IsUnit G.det) {w : n → ℝ} (hGw : G *ᵥ w = fun _ ↦ 1) :
    G⁻¹ *ᵥ (fun _ ↦ (1 : ℝ)) = w := by
  have h := congrArg (G⁻¹ *ᵥ ·) hGw.symm
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hDet, Matrix.one_mulVec] at h

/-! ### 1. LAR Equiangular Geometry, Step Size, Rank Cap, and Complexity Bounds -/

section LARGeometry
variable {k P : ℕ}

section LARDefs
variable (Ψ : Matrix (Fin k) (Fin P) ℝ) (A : Finset (Fin P)) (s : Fin P → ℝ)

/-- Signed active submatrix $\Psi_{A, s} \in \mathbb{R}^{k \times |A|}$. -/
def signedActiveMatrix : Matrix (Fin k) {j : Fin P // j ∈ A} ℝ :=
  Matrix.of fun i j ↦ s j.1 * Ψ i j.1
lemma signedActiveMatrix_def :
    signedActiveMatrix Ψ A s = Matrix.of fun i j ↦ s j.1 * Ψ i j.1 := rfl
@[simp, grind =] lemma signedActiveMatrix_apply (i : Fin k) (j : {j : Fin P // j ∈ A}) :
    signedActiveMatrix Ψ A s i j = s j.1 * Ψ i j.1 := rfl
@[simp, grind =] lemma transpose_signedActiveMatrix_mulVec_apply (v : Fin k → ℝ)
    (j : {j : Fin P // j ∈ A}) : ((signedActiveMatrix Ψ A s)ᵀ *ᵥ v) j = s j.1 * (Ψᵀ *ᵥ v) j.1 :=
  by simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- Active LAR Gram matrix $\mathcal{G}_A = \Psi_{A, s}^\top \Psi_{A, s}$. -/
def larActiveGram : Matrix {j : Fin P // j ∈ A} {j : Fin P // j ∈ A} ℝ :=
  gramMatrix (signedActiveMatrix Ψ A s)
lemma larActiveGram_eq_gramMatrix : larActiveGram Ψ A s = gramMatrix (signedActiveMatrix Ψ A s) :=
  rfl
lemma larActiveGram_def :
    larActiveGram Ψ A s = (signedActiveMatrix Ψ A s)ᵀ * (signedActiveMatrix Ψ A s) :=
  gramMatrix_def (signedActiveMatrix Ψ A s)
@[simp, grind =] lemma larActiveGram_apply (j m : {j : Fin P // j ∈ A}) :
    larActiveGram Ψ A s j m = ∑ i : Fin k, (s j.1 * Ψ i j.1) * (s m.1 * Ψ i m.1) := by
  rw [larActiveGram_eq_gramMatrix, gramMatrix_apply]; rfl

/-- Equiangular normalization factor $A_A = (\mathbf{1}^\top \mathcal{G}_A^{-1} \mathbf{1})^{-1/2}$.
-/
noncomputable def larEquiangularScale : ℝ :=
  (Real.sqrt ((fun _ ↦ (1 : ℝ)) ⬝ᵥ ((larActiveGram Ψ A s)⁻¹ *ᵥ (fun _ ↦ (1 : ℝ)))))⁻¹
lemma larEquiangularScale_def : larEquiangularScale Ψ A s =
    (Real.sqrt ((fun _ ↦ (1 : ℝ)) ⬝ᵥ ((larActiveGram Ψ A s)⁻¹ *ᵥ (fun _ ↦ (1 : ℝ)))))⁻¹ := rfl

/-- Equiangular active weight vector $w_A = A_A \mathcal{G}_A^{-1} \mathbf{1}$. -/
noncomputable def larWeightVec : {j : Fin P // j ∈ A} → ℝ :=
  larEquiangularScale Ψ A s • ((larActiveGram Ψ A s)⁻¹ *ᵥ (fun _ ↦ (1 : ℝ)))
lemma larWeightVec_def : larWeightVec Ψ A s =
    larEquiangularScale Ψ A s • ((larActiveGram Ψ A s)⁻¹ *ᵥ (fun _ ↦ (1 : ℝ))) := rfl
@[simp, grind =] lemma larWeightVec_apply (j : {j : Fin P // j ∈ A}) : larWeightVec Ψ A s j =
    larEquiangularScale Ψ A s * ((larActiveGram Ψ A s)⁻¹ *ᵥ (fun _ ↦ (1 : ℝ))) j := rfl

/-- Unit equiangular descent vector $u_A = \Psi_{A, s} w_A \in \mathbb{R}^k$. -/
noncomputable def larEquiangularDir : Fin k → ℝ := signedActiveMatrix Ψ A s *ᵥ larWeightVec Ψ A s
lemma larEquiangularDir_def :
    larEquiangularDir Ψ A s = signedActiveMatrix Ψ A s *ᵥ larWeightVec Ψ A s := rfl

/-- Full coefficient-space LAR step direction supported on $A$. -/
noncomputable def larActiveCoeffDir : Fin P → ℝ :=
  fun j ↦ if h : j ∈ A then s j * larWeightVec Ψ A s ⟨j, h⟩ else 0
lemma larActiveCoeffDir_def : larActiveCoeffDir Ψ A s =
    fun j ↦ if h : j ∈ A then s j * larWeightVec Ψ A s ⟨j, h⟩ else 0 := rfl
@[simp, grind =] lemma larActiveCoeffDir_apply_mem {j : Fin P} (hj : j ∈ A) :
    larActiveCoeffDir Ψ A s j = s j * larWeightVec Ψ A s ⟨j, hj⟩ := by
  simp [larActiveCoeffDir_def, hj]
@[simp, grind =] lemma larActiveCoeffDir_apply_not_mem {j : Fin P} (hj : j ∉ A) :
    larActiveCoeffDir Ψ A s j = 0 := by
  simp [larActiveCoeffDir_def, hj]

/-- Multiplying $\Psi$ by the active coefficient direction reproduces $u_A$. -/
theorem mulVec_larActiveCoeffDir : Ψ *ᵥ larActiveCoeffDir Ψ A s = larEquiangularDir Ψ A s := by
  ext i; rw [larEquiangularDir_def, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  let g : Fin P → ℝ := fun j ↦ if h : j ∈ A then (s j * Ψ i j) * larWeightVec Ψ A s ⟨j, h⟩ else 0
  rw [show (∑ j : Fin P, Ψ i j * larActiveCoeffDir Ψ A s j) = ∑ j : Fin P, g j from
    Finset.sum_congr rfl fun j _ ↦ by
      by_cases hj : j ∈ A
      · simp only [g, hj, ↓reduceDIte, larActiveCoeffDir_apply_mem Ψ A s hj]; ring
      · simp [g, hj],
    ← Finset.sum_subset (Finset.subset_univ A) fun j _ hj ↦ by simp [g, hj],
    ← Finset.sum_coe_sort A g]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [g, j.2]
end LARDefs

section ActiveSetProperties
variable {Ψ : Matrix (Fin k) (Fin P) ℝ} {A : Finset (Fin P)} {s : Fin P → ℝ}

/-- Positive definiteness of `larActiveGram Ψ A s` under full column rank. -/
theorem posDef_larActiveGram (hInj : Function.Injective (signedActiveMatrix Ψ A s).mulVec) :
    (larActiveGram Ψ A s).PosDef :=
  (posDef_gramMatrix_iff_injective (signedActiveMatrix Ψ A s)).mpr hInj

/-- Invertibility of `larActiveGram Ψ A s` under full column rank. -/
theorem isUnit_det_larActiveGram (hInj : Function.Injective (signedActiveMatrix Ψ A s).mulVec) :
    IsUnit (larActiveGram Ψ A s).det :=
  (isUnit_det_gramMatrix_iff_injective (signedActiveMatrix Ψ A s)).mpr hInj

private lemma larActiveGram_mulVec_inv_ones
    (hInj : Function.Injective (signedActiveMatrix Ψ A s).mulVec) :
    larActiveGram Ψ A s *ᵥ ((larActiveGram Ψ A s)⁻¹ *ᵥ (fun _ ↦ (1 : ℝ))) = fun _ ↦ 1 := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det_larActiveGram hInj),
    Matrix.one_mulVec]

/-- Strict positivity of $\mathbf{1}^\top \mathcal{G}_A^{-1} \mathbf{1}$ for nonempty full-rank
active sets. -/
theorem zero_lt_sum_inv_larActiveGram (hA : A.Nonempty)
    (hInj : Function.Injective (signedActiveMatrix Ψ A s).mulVec) :
    0 < (fun _ ↦ (1 : ℝ)) ⬝ᵥ ((larActiveGram Ψ A s)⁻¹ *ᵥ (fun _ ↦ (1 : ℝ))) := by
  set G := larActiveGram Ψ A s; set ones : {j : Fin P // j ∈ A} → ℝ := fun _ ↦ 1
  have hGv : G *ᵥ (G⁻¹ *ᵥ ones) = ones := larActiveGram_mulVec_inv_ones hInj
  have hv_ne : G⁻¹ *ᵥ ones ≠ 0 := fun hv0 ↦ by
    obtain ⟨j₀, hj₀⟩ := hA
    have h1 := congrFun (by rw [← hGv, hv0, Matrix.mulVec_zero] : ones = 0) ⟨j₀, hj₀⟩
    norm_num [ones] at h1
  rw [show ones ⬝ᵥ (G⁻¹ *ᵥ ones) = (G⁻¹ *ᵥ ones) ⬝ᵥ (G *ᵥ (G⁻¹ *ᵥ ones)) by
    rw [hGv, dotProduct_comm]]
  simpa using (posDef_larActiveGram hInj).dotProduct_mulVec_pos hv_ne

/-- Strict positivity of the equiangular normalization factor $A_A > 0$. -/
theorem larEquiangularScale_pos (hA : A.Nonempty)
    (hInj : Function.Injective (signedActiveMatrix Ψ A s).mulVec) :
    0 < larEquiangularScale Ψ A s :=
  inv_pos.mpr (Real.sqrt_pos.mpr (zero_lt_sum_inv_larActiveGram hA hInj))

lemma larEquiangularScale_ne_zero (hA : A.Nonempty)
    (hInj : Function.Injective (signedActiveMatrix Ψ A s).mulVec) :
    larEquiangularScale Ψ A s ≠ 0 := (larEquiangularScale_pos hA hInj).ne'

/-- Unit Euclidean norm of the LAR equiangular direction: $\sum_i (u_A)_i^2 = 1$. -/
theorem sum_sq_larEquiangularDir_eq_one (hA : A.Nonempty)
    (hInj : Function.Injective (signedActiveMatrix Ψ A s).mulVec) :
    ∑ i, (larEquiangularDir Ψ A s i) ^ 2 = 1 := by
  let ones : {j : Fin P // j ∈ A} → ℝ := fun _ ↦ 1; set a := larEquiangularScale Ψ A s
  have hq : 0 < ones ⬝ᵥ ((larActiveGram Ψ A s)⁻¹ *ᵥ ones) := zero_lt_sum_inv_larActiveGram hA hInj
  rw [larEquiangularDir_def, show ∑ i, (signedActiveMatrix Ψ A s *ᵥ larWeightVec Ψ A s) i ^ 2 =
      larWeightVec Ψ A s ⬝ᵥ (larActiveGram Ψ A s *ᵥ larWeightVec Ψ A s) by
    rw [larActiveGram_eq_gramMatrix, dotProduct_gramMatrix_mulVec], larWeightVec_def,
    Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    larActiveGram_mulVec_inv_ones hInj, dotProduct_comm _ ones,
    show a * (a * (ones ⬝ᵥ ((larActiveGram Ψ A s)⁻¹ *ᵥ ones))) =
      a ^ 2 * (ones ⬝ᵥ ((larActiveGram Ψ A s)⁻¹ *ᵥ ones)) by ring,
    show a ^ 2 = (ones ⬝ᵥ ((larActiveGram Ψ A s)⁻¹ *ᵥ ones))⁻¹ by
      rw [show a = (Real.sqrt _)⁻¹ from rfl, inv_pow, Real.sq_sqrt hq.le], inv_mul_cancel₀ hq.ne']

/-- **Equiangular correlation property**: for every $j \in A$, $s_j (\Psi^\top u_A)_j = A_A$. -/
theorem mul_transpose_mulVec_larEquiangularDir
    (hInj : Function.Injective (signedActiveMatrix Ψ A s).mulVec) {j : Fin P} (hj : j ∈ A) :
    s j * ((Ψᵀ *ᵥ larEquiangularDir Ψ A s) j) = larEquiangularScale Ψ A s := by
  simpa only [transpose_signedActiveMatrix_mulVec_apply] using (by
    rw [larEquiangularDir_def, Matrix.mulVec_mulVec, ← gramMatrix_def,
      ← larActiveGram_eq_gramMatrix, larWeightVec_def, Matrix.mulVec_smul,
      larActiveGram_mulVec_inv_ones hInj]; simp :
    ((signedActiveMatrix Ψ A s)ᵀ *ᵥ larEquiangularDir Ψ A s) ⟨j, hj⟩ =
      larEquiangularScale Ψ A s)

/-- For $s_j \in \{1, -1\}$ and nonempty full-rank $A$, $|(\Psi^\top u_A)_j| = A_A$. -/
theorem abs_transpose_mulVec_larEquiangularDir_of_mem (hA : A.Nonempty)
    (hInj : Function.Injective (signedActiveMatrix Ψ A s).mulVec)
    (hs : ∀ j ∈ A, s j = 1 ∨ s j = -1) {j : Fin P} (hj : j ∈ A) :
    |(Ψᵀ *ᵥ larEquiangularDir Ψ A s) j| = larEquiangularScale Ψ A s := by
  have hsabs : |s j| = 1 := by rcases hs j hj with h1 | h1 <;> simp [h1]
  rw [← one_mul |(Ψᵀ *ᵥ _) j|, ← hsabs, ← abs_mul, mul_transpose_mulVec_larEquiangularDir hInj hj,
    abs_of_pos (larEquiangularScale_pos hA hInj)]

private lemma larUnitCorrVec_eq_mulVec (hA : A.Nonempty)
    (hInj : Function.Injective (signedActiveMatrix Ψ A s).mulVec) :
    (larEquiangularScale Ψ A s)⁻¹ • larEquiangularDir Ψ A s =
      signedActiveMatrix Ψ A s *ᵥ ((larActiveGram Ψ A s)⁻¹ *ᵥ (fun _ ↦ 1)) := by
  rw [larEquiangularDir_def, larWeightVec_def, Matrix.mulVec_smul, smul_smul,
    inv_mul_cancel₀ (larEquiangularScale_ne_zero hA hInj), one_smul]

/-- $z_0 = A_A^{-1} u_A$ lies in the column span of `signedActiveMatrix Ψ A s`. -/
theorem mem_range_signedActiveMatrix_larUnitCorr (hA : A.Nonempty)
    (hInj : Function.Injective (signedActiveMatrix Ψ A s).mulVec) :
    (larEquiangularScale Ψ A s)⁻¹ • larEquiangularDir Ψ A s ∈
      Set.range (signedActiveMatrix Ψ A s).mulVec :=
  ⟨(larActiveGram Ψ A s)⁻¹ *ᵥ (fun _ ↦ 1), (larUnitCorrVec_eq_mulVec hA hInj).symm⟩

/-- Pythagorean identity around $z_0 = A_A^{-1} u_A$ for unit active correlations. -/
theorem sum_sq_eq_add_sum_sq_sub_of_corr_eq_one (hA : A.Nonempty)
    (hInj : Function.Injective (signedActiveMatrix Ψ A s).mulVec) {z : Fin k → ℝ}
    (hz : ∀ j ∈ A, s j * ((Ψᵀ *ᵥ z) j) = 1) :
    let z₀ := (larEquiangularScale Ψ A s)⁻¹ • larEquiangularDir Ψ A s
    (∑ i, z i ^ 2) = (∑ i, z₀ i ^ 2) + ∑ i, (z i - z₀ i) ^ 2 := by
  intro z₀
  have horth_sub : (signedActiveMatrix Ψ A s)ᵀ *ᵥ (z - z₀) = 0 := by
    ext j; rw [transpose_signedActiveMatrix_mulVec_apply, Matrix.mulVec_sub, Pi.sub_apply, mul_sub,
      hz j.1 j.2, show s j.1 * (Ψᵀ *ᵥ z₀) j.1 = 1 by
        simp only [z₀, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        rw [mul_left_comm, mul_transpose_mulVec_larEquiangularDir hInj j.2,
          inv_mul_cancel₀ (larEquiangularScale_ne_zero hA hInj)], sub_self, Pi.zero_apply]
  have horth : z₀ ⬝ᵥ (z - z₀) = 0 := by
    rw [show z₀ = signedActiveMatrix Ψ A s *ᵥ ((larActiveGram Ψ A s)⁻¹ *ᵥ (fun _ ↦ 1)) from
      larUnitCorrVec_eq_mulVec hA hInj, dotProduct_comm, dotProduct_mulVec_eq_transpose,
      show (signedActiveMatrix Ψ A s)ᵀ *ᵥ (z - signedActiveMatrix Ψ A s *ᵥ
        ((larActiveGram Ψ A s)⁻¹ *ᵥ (fun _ ↦ 1))) = 0 by
          rw [← larUnitCorrVec_eq_mulVec hA hInj]; exact horth_sub, zero_dotProduct]
  simp_rw [show ∀ i, z i ^ 2 = z₀ i ^ 2 + (z i - z₀ i) ^ 2 + 2 * (z₀ i * (z i - z₀ i)) from
    fun _ ↦ by ring, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [show (∑ i, z₀ i * (z i - z₀ i)) = 0 from horth, mul_zero, add_zero]

/-- **Minimum-norm optimality**: $z_0 = A_A^{-1} u_A$ minimizes $\sum_i z_i^2$ among all $z$
with $\forall j \in A,\; s_j (\Psi^\top z)_j = 1$. -/
theorem sum_sq_larUnitCorr_le (hA : A.Nonempty)
    (hInj : Function.Injective (signedActiveMatrix Ψ A s).mulVec) {z : Fin k → ℝ}
    (hz : ∀ j ∈ A, s j * ((Ψᵀ *ᵥ z) j) = 1) :
    (∑ i, ((larEquiangularScale Ψ A s)⁻¹ • larEquiangularDir Ψ A s) i ^ 2) ≤ ∑ i, z i ^ 2 := by
  rw [sum_sq_eq_add_sum_sq_sub_of_corr_eq_one hA hInj hz]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Equality characterization for `sum_sq_larUnitCorr_le`: $\|z\|_2^2 = \|z_0\|_2^2$ iff
$z = z_0$. -/
theorem sum_sq_eq_sum_sq_larUnitCorr_iff (hA : A.Nonempty)
    (hInj : Function.Injective (signedActiveMatrix Ψ A s).mulVec) {z : Fin k → ℝ}
    (hz : ∀ j ∈ A, s j * ((Ψᵀ *ᵥ z) j) = 1) :
    (∑ i, z i ^ 2) = (∑ i, ((larEquiangularScale Ψ A s)⁻¹ • larEquiangularDir Ψ A s) i ^ 2) ↔
      z = (larEquiangularScale Ψ A s)⁻¹ • larEquiangularDir Ψ A s := by
  rw [sum_sq_eq_add_sum_sq_sub_of_corr_eq_one hA hInj hz, add_eq_left]
  exact ⟨fun h ↦ funext fun i ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h i (Finset.mem_univ i))),
    fun h ↦ by simp [h]⟩

/-- Uniqueness of $z_0 = A_A^{-1} u_A$ inside the column span of `signedActiveMatrix Ψ A s`. -/
theorem eq_larUnitCorr_of_mem_range (hA : A.Nonempty)
    (hInj : Function.Injective (signedActiveMatrix Ψ A s).mulVec) {z : Fin k → ℝ}
    (hmem : z ∈ Set.range (signedActiveMatrix Ψ A s).mulVec)
    (hz : ∀ j ∈ A, s j * ((Ψᵀ *ᵥ z) j) = 1) :
    z = (larEquiangularScale Ψ A s)⁻¹ • larEquiangularDir Ψ A s := by
  obtain ⟨w, hw⟩ := hmem
  have hGw : larActiveGram Ψ A s *ᵥ w = fun _ ↦ 1 := by
    ext j; rw [larActiveGram_eq_gramMatrix, gramMatrix_def, ← Matrix.mulVec_mulVec, hw,
      transpose_signedActiveMatrix_mulVec_apply, hz j.1 j.2]
  rw [← hw, ← inv_mulVec_ones_of_eq (isUnit_det_larActiveGram hInj) hGw,
    ← larUnitCorrVec_eq_mulVec hA hInj]

/-- **Least-angle optimality**: among unit vectors $z$ with equal positive active correlation
$c > 0$, $c \le A_A$, with equality iff $z = u_A$. -/
theorem le_larEquiangularScale_of_unit_corr (hA : A.Nonempty)
    (hInj : Function.Injective (signedActiveMatrix Ψ A s).mulVec) {z : Fin k → ℝ}
    (hz_norm : ∑ i, z i ^ 2 = 1) {c : ℝ} (hc : 0 < c)
    (hz_corr : ∀ j ∈ A, s j * ((Ψᵀ *ᵥ z) j) = c) :
    c ≤ larEquiangularScale Ψ A s ∧
      (c = larEquiangularScale Ψ A s ↔ z = larEquiangularDir Ψ A s) := by
  set a := larEquiangularScale Ψ A s; have ha_pos := larEquiangularScale_pos hA hInj
  have hz'_corr : ∀ j ∈ A, s j * ((Ψᵀ *ᵥ (c⁻¹ • z)) j) = 1 := fun j hj ↦ by
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm, hz_corr j hj,
      inv_mul_cancel₀ hc.ne']
  have hz0_norm : ∑ i, ((a⁻¹ • larEquiangularDir Ψ A s) i) ^ 2 = a⁻¹ ^ 2 := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum,
      sum_sq_larEquiangularDir_eq_one hA hInj, mul_one]
  have hz'_norm : ∑ i, ((c⁻¹ • z) i) ^ 2 = c⁻¹ ^ 2 := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hz_norm, mul_one]
  have hle : c ≤ a := by
    have hinv := (sum_sq_larUnitCorr_le hA hInj hz'_corr).trans_eq hz'_norm
    rw [hz0_norm, inv_pow, inv_pow, inv_le_inv₀ (sq_pos_of_pos ha_pos) (sq_pos_of_pos hc)] at hinv
    exact le_of_sq_le_sq hinv ha_pos.le
  refine ⟨hle, ⟨fun hca ↦ ?_, fun hzu ↦ ?_⟩⟩
  · have hscaled := congrArg (c • ·) ((sum_sq_eq_sum_sq_larUnitCorr_iff hA hInj hz'_corr).mp
      (by rw [hz'_norm, hz0_norm, hca]))
    rwa [smul_smul, mul_inv_cancel₀ hc.ne', one_smul, hca, smul_smul,
      mul_inv_cancel₀ ha_pos.ne', one_smul] at hscaled
  · have h1 := hz_corr hA.choose hA.choose_spec
    rw [hzu, mul_transpose_mulVec_larEquiangularDir hInj hA.choose_spec] at h1; exact h1.symm

/-- **Ray correlation decrease**: along $r(\gamma) = r - \gamma u_A$, active signed correlations
decrease linearly at rate $A_A$. -/
theorem mul_transpose_mulVec_sub_smul_larEquiangularDir
    (hInj : Function.Injective (signedActiveMatrix Ψ A s).mulVec)
    {r : Fin k → ℝ} {C : ℝ} {j : Fin P} (hj : j ∈ A)
    (hr : s j * ((Ψᵀ *ᵥ r) j) = C) (γ : ℝ) :
    s j * ((Ψᵀ *ᵥ (r - γ • larEquiangularDir Ψ A s)) j) = C - γ * larEquiangularScale Ψ A s := by
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    mul_sub, hr, mul_left_comm, mul_transpose_mulVec_larEquiangularDir hInj hj]

/-- **Active OLS alignment**: when $s_j (\Psi^\top r)_j = C$ on $A$, the active OLS estimate
`ProbabilityTheory.multipleOlsEstimate (signedActiveMatrix Ψ A s) r` equals $(C / A_A) w_A$ and
its fitted vector equals $(C / A_A) u_A$. -/
theorem multipleOlsEstimate_signedActiveMatrix_eq (hA : A.Nonempty)
    (hInj : Function.Injective (signedActiveMatrix Ψ A s).mulVec) {r : Fin k → ℝ} {C : ℝ}
    (hr : ∀ j ∈ A, s j * ((Ψᵀ *ᵥ r) j) = C) :
    multipleOlsEstimate (signedActiveMatrix Ψ A s) r =
        (C / larEquiangularScale Ψ A s) • larWeightVec Ψ A s ∧
      signedActiveMatrix Ψ A s *ᵥ multipleOlsEstimate (signedActiveMatrix Ψ A s) r =
        (C / larEquiangularScale Ψ A s) • larEquiangularDir Ψ A s := by
  have hest : multipleOlsEstimate (signedActiveMatrix Ψ A s) r =
      (C / larEquiangularScale Ψ A s) • larWeightVec Ψ A s := by
    rw [multipleOlsEstimate_def, ← larActiveGram_eq_gramMatrix,
      show (signedActiveMatrix Ψ A s)ᵀ *ᵥ r = C • (fun _ ↦ (1 : ℝ)) from funext fun j ↦ by
        rw [transpose_signedActiveMatrix_mulVec_apply, hr j.1 j.2]; simp,
      Matrix.mulVec_smul, larWeightVec_def, smul_smul,
      div_mul_cancel₀ C (larEquiangularScale_ne_zero hA hInj)]
  exact ⟨hest, by rw [hest, Matrix.mulVec_smul, larEquiangularDir_def]⟩
end ActiveSetProperties

/-- Single-predictor LAR specialization for standardized $\Psi$ and singleton $\{j_0\}$. -/
theorem larEquiangularDir_singleton {Ψ : Matrix (Fin k) (Fin P) ℝ} (hΨ : IsStandardizedDesign Ψ)
    (j₀ : Fin P) {s : Fin P → ℝ} (hs : s j₀ = 1 ∨ s j₀ = -1) :
    Function.Injective (signedActiveMatrix Ψ {j₀} s).mulVec ∧
      larEquiangularScale Ψ {j₀} s = 1 ∧ larEquiangularDir Ψ {j₀} s = fun i ↦ s j₀ * Ψ i j₀ := by
  have hs2 : s j₀ ^ 2 = 1 := by rcases hs with h1 | h1 <;> norm_num [h1]
  have hsum : ∀ f : {j : Fin P // j ∈ ({j₀} : Finset (Fin P))} → ℝ,
      ∑ j, f j = f ⟨j₀, Finset.mem_singleton_self j₀⟩ := fun f ↦ Finset.sum_eq_single
    ⟨j₀, Finset.mem_singleton_self j₀⟩ (fun b _ hb ↦ absurd (Subtype.ext (Finset.mem_singleton.mp
      b.2)) hb) (fun hm ↦ absurd (Finset.mem_univ _) hm)
  have hgram_one : larActiveGram Ψ {j₀} s = 1 := by
    ext ⟨a, ha⟩ ⟨b, hb⟩
    rw [show (⟨a, ha⟩ : {j : Fin P // j ∈ ({j₀} : Finset (Fin P))}) =
        ⟨j₀, Finset.mem_singleton_self j₀⟩ from Subtype.ext (Finset.mem_singleton.mp ha),
      show (⟨b, hb⟩ : {j : Fin P // j ∈ ({j₀} : Finset (Fin P))}) =
        ⟨j₀, Finset.mem_singleton_self j₀⟩ from Subtype.ext (Finset.mem_singleton.mp hb)]
    simp only [larActiveGram_apply, Matrix.one_apply_eq]
    rw [show (∑ i : Fin k, (s j₀ * Ψ i j₀) * (s j₀ * Ψ i j₀)) = s j₀ ^ 2 * ∑ i, Ψ i j₀ ^ 2 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hs2, hΨ.2 j₀, mul_one]
  have hInj : Function.Injective (signedActiveMatrix Ψ {j₀} s).mulVec := by
    rw [← isUnit_det_gramMatrix_iff_injective, ← larActiveGram_eq_gramMatrix, hgram_one,
      Matrix.det_one]; exact isUnit_one
  have hgram_inv : (larActiveGram Ψ {j₀} s)⁻¹ *ᵥ (fun _ ↦ (1 : ℝ)) = fun _ ↦ 1 :=
    inv_mulVec_ones_of_eq (isUnit_det_larActiveGram hInj) (by rw [hgram_one, Matrix.one_mulVec])
  have hscale : larEquiangularScale Ψ {j₀} s = 1 := by
    rw [larEquiangularScale_def, hgram_inv, dotProduct, hsum]; norm_num
  refine ⟨hInj, hscale, funext fun i ↦ ?_⟩
  rw [larEquiangularDir_def, Matrix.mulVec, dotProduct, hsum, larWeightVec_apply, hgram_inv,
    hscale]; simp

/-- Exact LAR step size $\zeta_i$: infimum of positive $\gamma$ where an inactive predictor joins
at correlation magnitude $C - \gamma A_A$. -/
noncomputable def larStepSize (Ψ : Matrix (Fin k) (Fin P) ℝ) (A : Finset (Fin P)) (s : Fin P → ℝ)
    (r : Fin k → ℝ) (C : ℝ) : ℝ :=
  sInf {γ : ℝ | 0 < γ ∧ ∃ j ∉ A,
    |(Ψᵀ *ᵥ (r - γ • larEquiangularDir Ψ A s)) j| = C - γ * larEquiangularScale Ψ A s}
lemma larStepSize_def (Ψ : Matrix (Fin k) (Fin P) ℝ) (A : Finset (Fin P)) (s : Fin P → ℝ)
    (r : Fin k → ℝ) (C : ℝ) :
    larStepSize Ψ A s r C = sInf {γ : ℝ | 0 < γ ∧ ∃ j ∉ A,
      |(Ψᵀ *ᵥ (r - γ • larEquiangularDir Ψ A s)) j| = C - γ * larEquiangularScale Ψ A s} := rfl

private noncomputable def larJoinCand (A_A c a C : ℝ) : ℝ :=
  min (if a < A_A then (C - c) / (A_A - a) else C / A_A)
    (if -a < A_A then (C + c) / (A_A + a) else C / A_A)

private lemma step_half_dir {A_A u d C : ℝ} (hA : 0 < A_A) (hC : 0 < C) (hu : u < C)
    (hdir : (C / A_A) * d ≤ u) : d < A_A ∧ (C - u) / (A_A - d) ≤ C / A_A ∧
    (C - u) / (A_A - d) ≤ (if -d < A_A then (C + u) / (A_A + d) else C / A_A) ∧
    u - ((C - u) / (A_A - d)) * d = C - ((C - u) / (A_A - d)) * A_A ∧
    0 ≤ u - ((C - u) / (A_A - d)) * d := by
  have hd : d < A_A := by
    by_contra hge
    have h1 : C ≤ (C / A_A) * d := by
      conv_lhs => rw [show C = (C / A_A) * A_A by field_simp]
      exact mul_le_mul_of_nonneg_left (not_lt.mp hge) (div_pos hC hA).le
    linarith
  have hCd : C * d ≤ A_A * u := by
    have := mul_le_mul_of_nonneg_left hdir hA.le; field_simp at this; linarith
  have hle : (C - u) / (A_A - d) ≤ C / A_A := by rw [div_le_div_iff₀ (by linarith) hA]; nlinarith
  have heq : u - ((C - u) / (A_A - d)) * d = C - ((C - u) / (A_A - d)) * A_A := by
    field_simp [show A_A - d ≠ 0 by linarith]; ring
  refine ⟨hd, hle, ?_, heq, ?_⟩
  · split_ifs <;>
      [exact (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by nlinarith); exact hle]
  · have := mul_le_mul_of_nonneg_right hle hA.le; rw [div_mul_cancel₀ _ hA.ne'] at this; linarith

private lemma larJoinStep_props {A_A c a C : ℝ} (hA_pos : 0 < A_A) (hc : |c| < C) :
    0 < larJoinCand A_A c a C ∧ larJoinCand A_A c a C ≤ C / A_A ∧
      |c - larJoinCand A_A c a C * a| = C - larJoinCand A_A c a C * A_A ∧
      (∀ γ, 0 ≤ γ → γ < larJoinCand A_A c a C → |c - γ * a| < C - γ * A_A) ∧
      (∀ γ, 0 < γ → |c - γ * a| = C - γ * A_A → larJoinCand A_A c a C ≤ γ) := by
  have hc_lt : c < C := (abs_lt.mp hc).2; have hC_pos : 0 < C := lt_of_le_of_lt (abs_nonneg c) hc
  have hlt_b : ∀ {u d γ : ℝ}, u < C → 0 ≤ γ →
      γ < (if d < A_A then (C - u) / (A_A - d) else C / A_A) → u - γ * d < C - γ * A_A := by
    intro u d γ hu hγ0 hγ; split_ifs at hγ with h
    · have := (lt_div_iff₀ (by linarith)).mp hγ; linarith
    · have := not_lt.mp h; nlinarith
  have ht_pos : 0 < larJoinCand A_A c a C := lt_min
    (by split_ifs <;> exact div_pos (by linarith) (by linarith))
    (by split_ifs <;> exact div_pos (by linarith [(abs_lt.mp hc).1]) (by linarith))
  have hlt_all : ∀ γ, 0 ≤ γ → γ < larJoinCand A_A c a C → |c - γ * a| < C - γ * A_A :=
    fun γ hγ0 hγt ↦ abs_lt.mpr ⟨by
      have hγ' : γ < if -a < A_A then (C - (-c)) / (A_A - (-a)) else C / A_A := by
        simpa [larJoinCand, sub_neg_eq_add] using lt_of_lt_of_le hγt (min_le_right _ _)
      linarith [hlt_b (by linarith [(abs_lt.mp hc).1] : -c < C) hγ0 hγ'],
      hlt_b hc_lt hγ0 (lt_of_lt_of_le hγt (min_le_left _ _))⟩
  have hle_eq : larJoinCand A_A c a C ≤ C / A_A ∧
      |c - larJoinCand A_A c a C * a| = C - larJoinCand A_A c a C * A_A := by
    rcases le_total ((C / A_A) * a) c with hdir | hdir
    · obtain ⟨ha, hle, hle2, heq, hnn⟩ := step_half_dir hA_pos hC_pos hc_lt hdir
      have hmin : larJoinCand A_A c a C = (C - c) / (A_A - a) := by
        simp only [larJoinCand, ha, ↓reduceIte]; exact min_eq_left hle2
      exact ⟨hmin ▸ hle, by rw [hmin, abs_of_nonneg hnn, heq]⟩
    · obtain ⟨hna, hle, hle2, heq, hnn⟩ := step_half_dir hA_pos hC_pos
        (by linarith [(abs_lt.mp hc).1]) (by linarith : (C / A_A) * (-a) ≤ -c)
      have hmin : larJoinCand A_A c a C = (C + c) / (A_A + a) := by
        simp only [larJoinCand, hna, ↓reduceIte]
        exact min_eq_right (by simpa [sub_neg_eq_add, neg_neg, sub_eq_add_neg] using hle2)
      rw [sub_neg_eq_add, sub_neg_eq_add] at hle heq hnn
      exact ⟨hmin ▸ hle, by rw [hmin, abs_of_nonpos (by linarith)]; linarith⟩
  refine ⟨ht_pos, hle_eq.1, hle_eq.2, hlt_all, fun γ hγ_pos hγ_eq ↦ ?_⟩
  by_contra hlt; have := hlt_all γ hγ_pos.le (not_le.mp hlt); linarith

section LARStepSize
variable {Ψ : Matrix (Fin k) (Fin P) ℝ} {A : Finset (Fin P)} {s : Fin P → ℝ}
  {r : Fin k → ℝ} {C : ℝ}

/-- Characterization of `larStepSize`: least positive scalar where an inactive predictor reaches
correlation magnitude $C - \gamma A_A$. -/
theorem isLeast_larStepSize (hA : A.Nonempty) (hAc : Aᶜ.Nonempty)
    (hInj : Function.Injective (signedActiveMatrix Ψ A s).mulVec)
    (hC : ∀ j ∉ A, |(Ψᵀ *ᵥ r) j| < C) :
    IsLeast {γ : ℝ | 0 < γ ∧ ∃ j ∉ A,
      |(Ψᵀ *ᵥ (r - γ • larEquiangularDir Ψ A s)) j| = C - γ * larEquiangularScale Ψ A s}
      (larStepSize Ψ A s r C) := by
  let t (j : Fin P) : ℝ :=
    larJoinCand (larEquiangularScale Ψ A s) ((Ψᵀ *ᵥ r) j) ((Ψᵀ *ᵥ larEquiangularDir Ψ A s) j) C
  have hleast : IsLeast {γ : ℝ | 0 < γ ∧ ∃ j ∉ A,
      |(Ψᵀ *ᵥ (r - γ • larEquiangularDir Ψ A s)) j| =
        C - γ * larEquiangularScale Ψ A s} (Aᶜ.inf' hAc t) := by
    refine ⟨?_, fun γ ⟨hγ_pos, j, hj, hγ_eq⟩ ↦ ?_⟩
    · obtain ⟨j₀, hj₀, hγ₀⟩ := Finset.exists_mem_eq_inf' hAc t
      obtain ⟨ht_pos, _, heq, _, _⟩ := larJoinStep_props (a := (Ψᵀ *ᵥ larEquiangularDir Ψ A s) j₀)
        (larEquiangularScale_pos hA hInj) (hC j₀ (Finset.mem_compl.mp hj₀))
      refine ⟨hγ₀.symm ▸ ht_pos, j₀, Finset.mem_compl.mp hj₀, ?_⟩
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hγ₀]
      exact heq
    · obtain ⟨_, _, _, _, hmin⟩ := larJoinStep_props (a := (Ψᵀ *ᵥ larEquiangularDir Ψ A s) j)
        (larEquiangularScale_pos hA hInj) (hC j hj)
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hγ_eq
      exact (Finset.inf'_le t (Finset.mem_compl.mpr hj)).trans (hmin γ hγ_pos hγ_eq)
  rwa [larStepSize_def, hleast.csInf_eq]

/-- Positivity and active-OLS upper bound $0 < \zeta_i \le C / A_A$ for `larStepSize`. -/
theorem larStepSize_pos_and_le (hA : A.Nonempty) (hAc : Aᶜ.Nonempty)
    (hInj : Function.Injective (signedActiveMatrix Ψ A s).mulVec)
    (hC : ∀ j ∉ A, |(Ψᵀ *ᵥ r) j| < C) :
    0 < larStepSize Ψ A s r C ∧ larStepSize Ψ A s r C ≤ C / larEquiangularScale Ψ A s := by
  have hleast := isLeast_larStepSize hA hAc hInj hC; obtain ⟨j₀, hj₀⟩ := hAc
  obtain ⟨ht_pos, ht_le, heq, _, _⟩ := larJoinStep_props (a := (Ψᵀ *ᵥ larEquiangularDir Ψ A s) j₀)
    (larEquiangularScale_pos hA hInj) (hC j₀ (Finset.mem_compl.mp hj₀))
  refine ⟨hleast.1.1, (hleast.2 ⟨ht_pos, j₀, Finset.mem_compl.mp hj₀, ?_⟩).trans ht_le⟩
  rwa [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

/-- Strictly prior to `larStepSize`, every inactive correlation stays below $C - \gamma A_A$. -/
theorem abs_corr_lt_of_lt_larStepSize (hA : A.Nonempty) (hAc : Aᶜ.Nonempty)
    (hInj : Function.Injective (signedActiveMatrix Ψ A s).mulVec)
    (hC : ∀ j ∉ A, |(Ψᵀ *ᵥ r) j| < C) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ_lt : γ < larStepSize Ψ A s r C) {j : Fin P} (hj : j ∉ A) :
    |(Ψᵀ *ᵥ (r - γ • larEquiangularDir Ψ A s)) j| < C - γ * larEquiangularScale Ψ A s := by
  have hleast := isLeast_larStepSize hA hAc hInj hC
  obtain ⟨ht_pos, _, heq, hlt, _⟩ := larJoinStep_props (a := (Ψᵀ *ᵥ larEquiangularDir Ψ A s) j)
    (larEquiangularScale_pos hA hInj) (hC j hj)
  have hm : larJoinCand (larEquiangularScale Ψ A s) ((Ψᵀ *ᵥ r) j)
      ((Ψᵀ *ᵥ larEquiangularDir Ψ A s) j) C ∈ {γ : ℝ | 0 < γ ∧ ∃ j' ∉ A,
      |(Ψᵀ *ᵥ (r - γ • larEquiangularDir Ψ A s)) j'| = C - γ * larEquiangularScale Ψ A s} :=
    ⟨ht_pos, j, hj, by rwa [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]⟩
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  exact hlt γ hγ0 (lt_of_lt_of_le hγ_lt (hleast.2 hm))
end LARStepSize

/-- **Standardized rank cap**: for standardized $\Psi \in \mathbb{R}^{k \times P}$ and
full-column-rank `signedActiveMatrix Ψ A s`, $|A| \le \min(P, k - 1)$. -/
theorem card_le_min_sub_one_of_isStandardizedDesign {Ψ : Matrix (Fin k) (Fin P) ℝ}
    (hΨ : IsStandardizedDesign Ψ) {A : Finset (Fin P)} {s : Fin P → ℝ}
    (hInj : Function.Injective (signedActiveMatrix Ψ A s).mulVec) : A.card ≤ min P (k - 1) := by
  refine le_min (by simpa only [Fintype.card_fin] using Finset.card_le_univ A) ?_
  by_cases hA : A.Nonempty
  · obtain ⟨j₀, _⟩ := hA
    have hk_ne : k ≠ 0 := fun hk0 ↦ by subst hk0; have hsq := hΨ.2 j₀; simp at hsq
    let v : Option {j : Fin P // j ∈ A} → (Fin k → ℝ) :=
      Option.elim' (fun _ ↦ 1) (fun j i ↦ signedActiveMatrix Ψ A s i j)
    have hv_indep : LinearIndependent ℝ v := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hsum_one : (∑ i : Fin k, (c none • v none) i) +
          ∑ j : {j : Fin P // j ∈ A}, ∑ i : Fin k, (c (some j) • v (some j)) i = 0 := by
        have h0 : ∑ i : Fin k, (∑ x, c x • v x) i = 0 := by rw [hc]; simp
        simp_rw [Finset.sum_apply, Fintype.sum_option, Finset.sum_add_distrib] at h0
        rwa [Finset.sum_comm] at h0
      have h_each : ∀ j : {j : Fin P // j ∈ A}, ∑ i : Fin k, (c (some j) • v (some j)) i = 0 :=
        fun j ↦ by rw [show ∑ i : Fin k, (c (some j) • v (some j)) i =
            c (some j) * s j.1 * ∑ i : Fin k, Ψ i j.1 by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
                simp [v, signedActiveMatrix_apply]; ring, hΨ.1 j.1, mul_zero]
      simp_rw [h_each, Finset.sum_const_zero, add_zero,
        show ∑ i : Fin k, (c none • v none) i = c none * (k : ℝ) by simp [v, mul_comm]] at hsum_one
      have hc_none : c none = 0 :=
        (mul_eq_zero.mp hsum_one).resolve_right (Nat.cast_ne_zero.mpr hk_ne)
      have hsub : signedActiveMatrix Ψ A s *ᵥ (fun j ↦ c (some j)) = 0 := by
        ext i; have hci := congrFun hc i; rw [Finset.sum_apply, Fintype.sum_option, hc_none] at hci
        simpa [Matrix.mulVec, dotProduct, v, mul_comm] using hci
      rintro (_ | j) <;>
        [exact hc_none; exact congrFun (hInj (hsub.trans (Matrix.mulVec_zero _).symm)) j]
    have hcard := hv_indep.fintype_card_le_finrank
    rw [Module.finrank_fin_fun, Fintype.card_option, Fintype.card_coe] at hcard
    exact Nat.le_sub_one_of_lt hcard
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA, Finset.card_empty]; exact Nat.zero_le _

/-- Complexity comparison for LAR versus OLS: for $0 < P < k$, $P^3 + k P^2 < 2 k P^2$. -/
theorem lar_complexity_lt_two_mul_quad (hP : 0 < P) (hPk : P < k) :
    P ^ 3 + k * P ^ 2 < 2 * (k * P ^ 2) := by
  have := (show P ^ 3 = P * P ^ 2 by ring) ▸ Nat.mul_lt_mul_of_pos_right hPk (sq_pos_of_pos hP)
  omega

/-- Cubic complexity comparison for LAR: for $0 < P < k$, $P^3 + k P^2 < 2 k^3$. -/
theorem lar_complexity_lt_two_mul_cube (hP : 0 < P) (hPk : P < k) :
    P ^ 3 + k * P ^ 2 < 2 * k ^ 3 := by
  have h1 : P ^ 3 < k ^ 3 := Nat.pow_lt_pow_left hPk (by norm_num)
  have h2 : k * P ^ 2 < k ^ 3 := (Nat.mul_lt_mul_of_pos_left
    (Nat.pow_lt_pow_left hPk (by norm_num)) (lt_trans hP hPk)).trans_eq (by ring)
  omega

end LARGeometry

/-! ### 2. Sign-Crossing Counterexample and Concrete Positive LAR Witness -/

section ConcreteWitnesses

private lemma sum_subtype_univ {P : ℕ} (f : Fin P → ℝ) :
    ∑ j : {j : Fin P // j ∈ (Finset.univ : Finset (Fin P))}, f j.1 = ∑ j : Fin P, f j :=
  Fintype.sum_equiv (Equiv.subtypeUnivEquiv Finset.mem_univ) _ f fun _ ↦ rfl
private lemma mulVec_fin2 {m : ℕ} (M : Matrix (Fin m) (Fin 2) ℝ) (x : Fin 2 → ℝ) (i : Fin m) :
    (M *ᵥ x) i = M i 0 * x 0 + M i 1 * x 1 := by rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
private lemma mulVec_fin3 {m : ℕ} (M : Matrix (Fin m) (Fin 3) ℝ) (x : Fin 3 → ℝ) (i : Fin m) :
    (M *ᵥ x) i = M i 0 * x 0 + M i 1 * x 1 + M i 2 * x 2 := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
private lemma mulVec_fin4 {m : ℕ} (M : Matrix (Fin m) (Fin 4) ℝ) (x : Fin 4 → ℝ) (i : Fin m) :
    (M *ᵥ x) i = M i 0 * x 0 + M i 1 * x 1 + M i 2 * x 2 + M i 3 * x 3 := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
private lemma signedActive_univ_mulVec_apply {k P : ℕ} (Ψ : Matrix (Fin k) (Fin P) ℝ)
    (w : {j : Fin P // j ∈ (Finset.univ : Finset (Fin P))} → ℝ) (i : Fin k) :
    (signedActiveMatrix Ψ Finset.univ (fun _ ↦ 1) *ᵥ w) i =
      ∑ j : Fin P, Ψ i j * w ⟨j, Finset.mem_univ j⟩ := by
  rw [Matrix.mulVec, dotProduct, sum_subtype_univ (fun j ↦
    signedActiveMatrix Ψ Finset.univ (fun _ ↦ 1) i ⟨j, Finset.mem_univ j⟩ *
      w ⟨j, Finset.mem_univ j⟩)]; simp

/-- Explicit $4 \times 3$ standardized design matrix for the LAR sign-crossing counterexample. -/
noncomputable def signCrossDesign : Matrix (Fin 4) (Fin 3) ℝ := Matrix.of fun i j ↦
  if i = 0 then (if j = 0 then 5 / 6 else if j = 1 then 1 / 2 else 1 / 6)
  else if i = 1 then (if j = 0 then -1 / 6 else if j = 1 then 1 / 2 else 1 / 2)
  else if i = 2 then (if j = 0 then -1 / 6 else if j = 1 then -1 / 2 else -5 / 6)
  else (if j = 0 then -1 / 2 else if j = 1 then -1 / 2 else 1 / 6)
/-- Explicit response vector $y = (25, 1, -17, -9)^\top$ for the sign-crossing counterexample. -/
noncomputable def signCrossResponse : Fin 4 → ℝ := ![25, 1, -17, -9]

/-- Negative weight entry and full-step sign crossing on `signCrossDesign`: on this full-column-rank
standardized $4 \times 3$ design, starting from $\beta_2 = (12, 6, 0)^\top$ ($\eta = 24$), the
unmodified LAR step along $u_{A_3}$ has $w_{A_3, 1} < 0$ and crosses zero to
$\beta_3 = (51/2, -3, 27/2)^\top$, violating KKT for every $\eta \ge 0$. -/
theorem not_isMinOn_lassoSqObj_signCross_step3 :
    let A : Finset (Fin 3) := Finset.univ; let s : Fin 3 → ℝ := fun _ ↦ 1
    let β₂ : Fin 3 → ℝ := ![12, 6, 0]; let ζ : ℝ := 9 * (larEquiangularScale signCrossDesign A s)⁻¹
    let β₃ : Fin 3 → ℝ := β₂ + ζ • larActiveCoeffDir signCrossDesign A s
    IsStandardizedDesign signCrossDesign ∧ Function.Injective signCrossDesign.mulVec ∧
      IsMinOn (lassoSqObj signCrossDesign signCrossResponse 24) Set.univ β₂ ∧
      larWeightVec signCrossDesign A s ⟨1, Finset.mem_univ 1⟩ < 0 ∧ β₃ = ![51 / 2, -3, 27 / 2] ∧
      (∀ η : ℝ, 0 ≤ η → ¬ IsMinOn (lassoSqObj signCrossDesign signCrossResponse η) Set.univ β₃) :=
  by
  intro A s β₂ ζ β₃
  have hstd : IsStandardizedDesign signCrossDesign := ⟨fun j ↦ by
    fin_cases j <;> simp [signCrossDesign, Fin.sum_univ_four] <;> norm_num, fun j ↦ by
    fin_cases j <;> simp [signCrossDesign, Fin.sum_univ_four] <;> norm_num⟩
  have hDesignInj : Function.Injective signCrossDesign.mulVec := by
    intro u v huv; have hrow (i : Fin 4) := congrFun (by rw [Matrix.mulVec_sub, huv, sub_self] :
      signCrossDesign *ᵥ (u - v) = 0) i
    simp only [mulVec_fin3, Pi.sub_apply, Pi.zero_apply, signCrossDesign, Matrix.of_apply] at hrow
    have h0 := hrow 0; have h1 := hrow 1; have h2 := hrow 2; have h3 := hrow 3
    norm_num at h0 h1 h2 h3
    ext j; fin_cases j <;> dsimp <;> exact sub_eq_zero.mp (by linarith)
  have hInj : Function.Injective (signedActiveMatrix signCrossDesign A s).mulVec := by
    intro u v huv
    have huv' : signCrossDesign *ᵥ (fun j ↦ u ⟨j, Finset.mem_univ j⟩) =
        signCrossDesign *ᵥ (fun j ↦ v ⟨j, Finset.mem_univ j⟩) := by
      ext i
      have hi := congrFun huv i
      dsimp only [A, s] at hi
      rw [signedActive_univ_mulVec_apply, signedActive_univ_mulVec_apply] at hi
      simpa only [Matrix.mulVec, dotProduct] using hi
    ext ⟨j, hj⟩; exact congrFun (hDesignInj huv') j
  have ha_pos := larEquiangularScale_pos Finset.univ_nonempty hInj
  let w0 : {j : Fin 3 // j ∈ A} → ℝ := fun j ↦
    if j.1 = 0 then 3 / 2 else if j.1 = 1 then -1 else 3 / 2
  have hGinv := inv_mulVec_ones_of_eq (isUnit_det_larActiveGram hInj) (by
    ext ⟨j, hj⟩; rw [Matrix.mulVec, dotProduct, sum_subtype_univ (fun m ↦
      larActiveGram signCrossDesign A s ⟨j, hj⟩ ⟨m, Finset.mem_univ m⟩ *
        (if m = 0 then (3 / 2 : ℝ) else if m = 1 then -1 else 3 / 2))]
    fin_cases j <;>
      simp [larActiveGram_apply, signCrossDesign, Fin.sum_univ_four, Fin.sum_univ_three] <;>
      norm_num : larActiveGram signCrossDesign A s *ᵥ w0 = fun _ ↦ 1)
  have hβ₂_min : IsMinOn (lassoSqObj signCrossDesign signCrossResponse 24) Set.univ β₂ := by
    rw [isMinOn_lassoSqObj_iff_kkt signCrossDesign signCrossResponse (by norm_num),
      show signCrossDesignᵀ *ᵥ (signCrossResponse - signCrossDesign *ᵥ β₂) = ![12, 12, 12] by
        ext j; rw [mulVec_fin4]; simp only [Matrix.transpose_apply, Pi.sub_apply, mulVec_fin3]
        fin_cases j <;> norm_num [signCrossDesign, signCrossResponse, β₂]]
    refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩ <;> [fin_cases j; fin_cases j] <;> norm_num [β₂] at *
  have hw1_neg : larWeightVec signCrossDesign A s ⟨1, Finset.mem_univ 1⟩ < 0 := by
    rw [larWeightVec_apply, hGinv]; simp only [w0]; norm_num; exact ha_pos
  have hβ₃_eq : β₃ = ![51 / 2, -3, 27 / 2] := by
    ext j; dsimp only [β₃, β₂, ζ]
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, larActiveCoeffDir_apply_mem _ _ _
      (Finset.mem_univ j), larWeightVec_apply, hGinv]
    dsimp only [s, w0]; rw [one_mul, ← mul_assoc, mul_assoc 9, inv_mul_cancel₀ ha_pos.ne', mul_one]
    fin_cases j <;> norm_num
  refine ⟨hstd, hDesignInj, hβ₂_min, hw1_neg, hβ₃_eq, fun η hη hmin ↦ ?_⟩
  rw [hβ₃_eq, isMinOn_lassoSqObj_iff_kkt signCrossDesign signCrossResponse hη] at hmin
  have hcorr3 : signCrossDesignᵀ *ᵥ (signCrossResponse - signCrossDesign *ᵥ ![51 / 2, -3, 27 / 2]) =
      ![3, 3, 3] := by
    ext j; rw [mulVec_fin4]; simp only [Matrix.transpose_apply, Pi.sub_apply, mulVec_fin3]
    fin_cases j <;> norm_num [signCrossDesign, signCrossResponse]
  have h0 := hmin.2 0 (by norm_num); have h1 := hmin.2 1 (by norm_num)
  rw [hcorr3] at h0 h1; norm_num at h0 h1; linarith

/-- Explicit $4 \times 2$ standardized design matrix with column inner product $7 / 25$. -/
noncomputable def posLarDesign : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun i j ↦
  if i = 0 then (if j = 0 then 1 / 2 else 31 / 50)
  else if i = 1 then (if j = 0 then 1 / 2 else -17 / 50)
  else if i = 2 then (if j = 0 then -1 / 2 else 17 / 50)
  else (if j = 0 then -1 / 2 else -31 / 50)
/-- Explicit response vector for the positive $4 \times 2$ LAR witness. -/
noncomputable def posLarResponse : Fin 4 → ℝ := ![337 / 100, 91 / 100, -91 / 100, -337 / 100]

/-- **Positive concrete LAR witness**: on `posLarDesign` and `posLarResponse`, $A = \{0, 1\}$ has
scale $A_A = 4/5$, unit-norm direction $u_A = (7/10, 1/10, -1/10, -7/10)^\top$, active correlations
$4/5$, first join step $\zeta_1 = 1$, and exact KKT optimality of $\beta_2 = (2, 1)^\top$ at
$\eta = 4$. -/
theorem posLar_witness :
    let A : Finset (Fin 2) := Finset.univ; let s : Fin 2 → ℝ := fun _ ↦ 1
    IsStandardizedDesign posLarDesign ∧ larEquiangularScale posLarDesign A s = 4 / 5 ∧
      larEquiangularDir posLarDesign A s = ![7 / 10, 1 / 10, -1 / 10, -7 / 10] ∧
      (∑ i, (larEquiangularDir posLarDesign A s i) ^ 2 = 1) ∧
      (∀ j ∈ A, s j * ((posLarDesignᵀ *ᵥ larEquiangularDir posLarDesign A s) j) = 4 / 5) ∧
      larStepSize posLarDesign {0} s posLarResponse (107 / 25) = 1 ∧
      IsMinOn (lassoSqObj posLarDesign posLarResponse 4) Set.univ ![2, 1] := by
  intro A s
  have hstd : IsStandardizedDesign posLarDesign := ⟨fun j ↦ by
    fin_cases j <;> simp [posLarDesign, Fin.sum_univ_four] <;> norm_num, fun j ↦ by
    fin_cases j <;> simp [posLarDesign, Fin.sum_univ_four] <;> norm_num⟩
  have hInj : Function.Injective (signedActiveMatrix posLarDesign A s).mulVec := by
    intro u v huv; have hrow (i : Fin 4) := congrFun (by rw [Matrix.mulVec_sub, huv, sub_self] :
      signedActiveMatrix posLarDesign A s *ᵥ (u - v) = 0) i
    dsimp only [A, s] at hrow; simp only [signedActive_univ_mulVec_apply, Pi.zero_apply,
      Fin.sum_univ_two, posLarDesign, Matrix.of_apply] at hrow
    have h0 := hrow 0; have h1 := hrow 1; norm_num at h0 h1
    ext ⟨j, hj⟩; fin_cases j <;> dsimp <;> exact sub_eq_zero.mp (by linarith)
  have hGinv := inv_mulVec_ones_of_eq (isUnit_det_larActiveGram hInj) (by
    ext ⟨j, hj⟩; rw [Matrix.mulVec, dotProduct, sum_subtype_univ (fun m ↦
      larActiveGram posLarDesign A s ⟨j, hj⟩ ⟨m, Finset.mem_univ m⟩ * (25 / 32))]
    fin_cases j <;>
      simp [larActiveGram_apply, posLarDesign, Fin.sum_univ_four, Fin.sum_univ_two] <;> norm_num :
    larActiveGram posLarDesign A s *ᵥ (fun _ : {j : Fin 2 // j ∈ A} ↦ (25 / 32 : ℝ)) =
      fun _ ↦ 1)
  have hscale : larEquiangularScale posLarDesign A s = 4 / 5 := by
    rw [larEquiangularScale_def, hGinv, dotProduct,
      sum_subtype_univ (fun _ : Fin 2 ↦ (1 : ℝ) * (25 / 32)), Fin.sum_univ_two,
      show (1 : ℝ) * (25 / 32) + 1 * (25 / 32) = (5 / 4) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; norm_num
  have hdir : larEquiangularDir posLarDesign A s = ![7 / 10, 1 / 10, -1 / 10, -7 / 10] := by
    ext i; rw [larEquiangularDir_def, Matrix.mulVec, dotProduct, sum_subtype_univ (fun j ↦
      signedActiveMatrix posLarDesign A s i ⟨j, Finset.mem_univ j⟩ *
        larWeightVec posLarDesign A s ⟨j, Finset.mem_univ j⟩)]
    simp only [larWeightVec_apply, hGinv, hscale, signedActiveMatrix_apply, s, one_mul]
    fin_cases i <;> simp [posLarDesign, Fin.sum_univ_two] <;> norm_num
  obtain ⟨hInj0, hscale0, hdir0⟩ :=
    larEquiangularDir_singleton hstd 0 (Or.inl (show s 0 = 1 from rfl))
  have hstep : larStepSize posLarDesign {0} s posLarResponse (107 / 25) = 1 := by
    have hC : ∀ j ∉ ({0} : Finset (Fin 2)), |(posLarDesignᵀ *ᵥ posLarResponse) j| < 107 / 25 := by
      intro j hj; fin_cases j <;> [exact False.elim (hj (Finset.mem_singleton_self 0));
        (rw [mulVec_fin4]; norm_num [posLarDesign, posLarResponse])]
    have hleast := isLeast_larStepSize ⟨0, Finset.mem_singleton_self 0⟩ ⟨1, by simp⟩ hInj0 hC
    refine le_antisymm (hleast.2 ⟨zero_lt_one, 1, by simp, by
      rw [hscale0, hdir0, mulVec_fin4]; norm_num [posLarDesign, posLarResponse, s]⟩) ?_
    obtain ⟨_, j, hj, hγ_eq⟩ := hleast.1
    set γ₀ := larStepSize posLarDesign {0} s posLarResponse (107 / 25)
    have hj1 : j = 1 := by
      fin_cases j <;> [exact False.elim (hj (Finset.mem_singleton_self 0)); rfl]
    change |(posLarDesignᵀ *ᵥ (posLarResponse - γ₀ • larEquiangularDir posLarDesign {0} s)) j| =
      107 / 25 - γ₀ * larEquiangularScale posLarDesign {0} s at hγ_eq
    rw [hj1, hscale0, hdir0, mulVec_fin4] at hγ_eq
    simp only [Matrix.transpose_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, s,
      one_mul] at hγ_eq
    rw [show posLarDesign 0 1 * (posLarResponse 0 - γ₀ * posLarDesign 0 0) +
        posLarDesign 1 1 * (posLarResponse 1 - γ₀ * posLarDesign 1 0) +
        posLarDesign 2 1 * (posLarResponse 2 - γ₀ * posLarDesign 2 0) +
        posLarDesign 3 1 * (posLarResponse 3 - γ₀ * posLarDesign 3 0) =
        89 / 25 - γ₀ * (7 / 25) by norm_num [posLarDesign, posLarResponse]; ring] at hγ_eq
    rcases abs_cases (89 / 25 - γ₀ * (7 / 25)) with ⟨habs, _⟩ | ⟨habs, _⟩ <;> linarith
  have hkkt : IsMinOn (lassoSqObj posLarDesign posLarResponse 4) Set.univ ![2, 1] := by
    rw [isMinOn_lassoSqObj_iff_kkt posLarDesign posLarResponse (by norm_num),
      show posLarDesignᵀ *ᵥ (posLarResponse - posLarDesign *ᵥ ![2, 1]) = ![2, 2] by
        ext j; rw [mulVec_fin4]; simp only [Matrix.transpose_apply, Pi.sub_apply, mulVec_fin2]
        fin_cases j <;> norm_num [posLarDesign, posLarResponse]]
    refine ⟨fun j ↦ ?_, fun j _ ↦ ?_⟩ <;> fin_cases j <;> norm_num
  exact ⟨hstd, hscale, hdir, sum_sq_larEquiangularDir_eq_one Finset.univ_nonempty hInj,
    fun j hj ↦ by rw [mul_transpose_mulVec_larEquiangularDir hInj hj, hscale], hstep, hkkt⟩

end ConcreteWitnesses

end Papers.arxiv_2402_10936
