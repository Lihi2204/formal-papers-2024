module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Bryan E. Cain,
"Characteristics of Distance Matrices, A Second Look",
arXiv:2411.12082 (v1, 2024-11-18), https://arxiv.org/abs/2411.12082.
Original paper copyright (c) 2024 Bryan E. Cain, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, statements, and proofs translated
and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2411_12082.Defs
public import Papers.arxiv_2411_12082.DistanceMatrixLimits
public import Papers.arxiv_2411_12082.NearestNeighborsAndRobustness
public import Papers.arxiv_2411_12082.ConcordanceAndCorrelation
public import Papers.arxiv_2411_12082.WorkedExamples
public import Papers.arxiv_2411_12082.RobustnessExamples

/-!
# Correlation Examples (`Ex8`–`Ex9`), Invariance Remarks, and Appendix Sign (`arXiv:2411.12082v1`)

This module formalizes worked examples `Ex8`–`Ex9`, constant-column augmentation invariance remarks
for concordance, robustness, and correlation with $L(v) = (N_2(v))^2$, and the Appendix
negative-sign integral check (`main.tex`, lines 367, 437–560).

## Main declarations

* `Papers.«arxiv-2411.12082».ex8X`, `Papers.«arxiv-2411.12082».ex8Y`,
  `Papers.«arxiv-2411.12082».ex8X_corr`, `Papers.«arxiv-2411.12082».ex8Y_corr_one`,
  `Papers.«arxiv-2411.12082».ex8Y_corr_top`, `Papers.«arxiv-2411.12082».ex8_corr_one_ne`:
  `Ex8` correlation computations with $L(v) = (N_2(v))^2$.
* `Papers.«arxiv-2411.12082».ex9_moments`, `Papers.«arxiv-2411.12082».ex9_correlations`:
  `Ex9` exact moments, exact radical correlations, and decimal approximations.
* `Papers.«arxiv-2411.12082».not_isRowNorm_sqEuclideanCoeff`,
  `Papers.«arxiv-2411.12082».cord_appendCols_constColMatrix`,
  `Papers.«arxiv-2411.12082».robPlus_appendCols_constColMatrix`,
  `Papers.«arxiv-2411.12082».distMatrixCorr_sqEuclideanCoeff_appendCols_constColMatrix`:
  non-norm verification for $L$ and constant-column augmentation invariance remarks.
* `Papers.«arxiv-2411.12082».appendix_printed_integral_eq`,
  `Papers.«arxiv-2411.12082».appendix_printed_integral_neg`: Appendix negative-sign integral check.

## Source correspondence

Corresponds to `arXiv:2411.12082v1` (`main.tex`, lines 367,
437–560).

## Formalization notes

See `README.md` (`## Formalization Notes`).
-/

public section

open scoped ENNReal Matrix

namespace Papers.arxiv_2411_12082

/-! ### Private norm and `3 × 3` expectation helpers -/

private lemma lpRowNorm_top_vec2'' (a b : ℝ) :
    lpRowNorm ⊤ ![a, b] = max |a| |b| := by
  rw [lpRowNorm_top_eq_max' (by decide : 0 < 2)]
  have himg : (Finset.univ.image (fun i : Fin 2 ↦ |(![a, b] : Fin 2 → ℝ) i|)) = {|a|, |b|} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, rfl⟩
      fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  simp_rw [himg]
  exact Finset.max'_pair |a| |b|

private lemma upper_sum_fin3 (D : Matrix (Fin 3) (Fin 3) ℝ) :
    (∑ p ∈ Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦ p.1 < p.2), D p.1 p.2) =
      D 0 1 + D 0 2 + D 1 2 := by
  have hf :
      (Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦ p.1 < p.2)) =
        {(0, 1), (0, 2), (1, 2)} := by
    decide
  rw [hf]
  have h01 : ((0 : Fin 3), (1 : Fin 3)) ∉ ({((0 : Fin 3), (2 : Fin 3)), (1, 2)} :
      Finset (Fin 3 × Fin 3)) := by decide
  have h02 : ((0 : Fin 3), (2 : Fin 3)) ∉ ({((1 : Fin 3), (2 : Fin 3))} :
      Finset (Fin 3 × Fin 3)) := by decide
  rw [Finset.sum_insert h01, Finset.sum_insert h02, Finset.sum_singleton]
  ring

private lemma distMatrixExp_fin3_symm {D : Matrix (Fin 3) (Fin 3) ℝ} (hS : D.IsSymm)
    (hD : ∀ i, D i i = 0) :
    distMatrixExp D = (2 / 9 : ℝ) * (D 0 1 + D 0 2 + D 1 2) := by
  rw [distMatrixExp_eq_upper_sum hS hD, upper_sum_fin3]
  ring

private lemma distMatrixHad_exp_fin3 {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.IsSymm) (hAd : ∀ i, A i i = 0) (hB : B.IsSymm) (_hBd : ∀ i, B i i = 0) :
    distMatrixExp (A ⊙ B) =
      (2 / 9 : ℝ) * (A 0 1 * B 0 1 + A 0 2 * B 0 2 + A 1 2 * B 1 2) := by
  have hS : (A ⊙ B).IsSymm := Matrix.IsSymm.ext fun i j ↦ by
    simp only [Matrix.hadamard_apply]
    rw [hA.apply i j, hB.apply i j]
  have hDd : ∀ i, (A ⊙ B) i i = 0 := fun i ↦ by
    simp [Matrix.hadamard_apply, hAd i]
  rw [distMatrixExp_fin3_symm hS hDd]
  simp only [Matrix.hadamard_apply]

/-! ### `Ex8`: Correlation with Squared Euclidean Functional $L(v) = (N_2(v))^2$ -/

/-- The $3 \times 2$ matrix $Y = \begin{bmatrix} 1 & 1 \\ 2 & 0 \\ 3 & 0 \end{bmatrix}$ in
`Ex8` (`main.tex`, line 439). -/
def ex8Y : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![![1, 1], ![2, 0], ![3, 0]]

/-- The $3 \times 1$ matrix $X$ formed by the first column of `ex8Y`. -/
def ex8X : Matrix (Fin 3) (Fin 1) ℝ :=
  removeCol ex8Y 1

private lemma ex8Y_apply (i : Fin 3) (l : Fin 2) :
    ex8Y i l = (![![1, 1], ![2, 0], ![3, 0]] : Fin 3 → Fin 2 → ℝ) i l :=
  rfl

private lemma ex8X_distanceMatrix_p {p : ℝ≥0∞} (hp : 1 ≤ p) (i j : Fin 3) :
    distanceMatrix (lpRowNorm p) ex8X i j =
      if i = j then 0
      else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 2
      else 1 := by
  have : IsRowNorm (lpRowNorm p) := isRowNorm_lpRowNorm hp
  have : IsUnitNormalized (lpRowNorm p) := isUnitNormalized_lpRowNorm hp
  rw [ex2_distanceMatrix_apply (lpRowNorm p) ex8X]
  fin_cases i <;> fin_cases j <;> simp [ex8X, removeCol_apply, ex8Y_apply] <;> norm_num

private lemma ex8X_distanceMatrix_L (i j : Fin 3) :
    distanceMatrix sqEuclideanCoeff ex8X i j =
      if i = j then 0
      else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 4
      else 1 := by
  rw [distanceMatrix_apply, sqEuclideanCoeff_apply]
  simp only [Fin.sum_univ_one, Pi.sub_apply]
  fin_cases i <;> fin_cases j <;> simp [ex8X, removeCol_apply, ex8Y_apply] <;> norm_num

private lemma ex8Y_distanceMatrix_one (i j : Fin 3) :
    distanceMatrix (lpRowNorm 1) ex8Y i j =
      if i = j then 0
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 2
      else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 3
      else 1 := by
  rw [distanceMatrix_apply]
  have hr : ∀ a b : Fin 3,
      lpRowNorm 1 (ex8Y b - ex8Y a) = |ex8Y b 0 - ex8Y a 0| + |ex8Y b 1 - ex8Y a 1| := by
    intro a b; rw [lpRowNorm_one_apply, Fin.sum_univ_two]; rfl
  rw [hr]
  fin_cases i <;> fin_cases j <;> simp [ex8Y_apply] <;> norm_num

private lemma ex8Y_distanceMatrix_top (i j : Fin 3) :
    distanceMatrix (lpRowNorm ⊤) ex8Y i j =
      if i = j then 0
      else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 2
      else 1 := by
  rw [distanceMatrix_apply]
  have hr : ∀ a b : Fin 3,
      lpRowNorm ⊤ (ex8Y b - ex8Y a) = max |ex8Y b 0 - ex8Y a 0| |ex8Y b 1 - ex8Y a 1| := by
    intro a b
    have hsub : (ex8Y b - ex8Y a) = ![ex8Y b 0 - ex8Y a 0, ex8Y b 1 - ex8Y a 1] := by
      ext k; fin_cases k <;> simp
    rw [hsub, lpRowNorm_top_vec2'']
  rw [hr]
  fin_cases i <;> fin_cases j <;> simp [ex8Y_apply] <;> norm_num

private lemma ex8Y_distanceMatrix_L (i j : Fin 3) :
    distanceMatrix sqEuclideanCoeff ex8Y i j =
      if i = j then 0
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 2
      else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 5
      else 1 := by
  rw [distanceMatrix_apply, sqEuclideanCoeff_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [ex8Y_apply] <;> norm_num

private lemma sqEuclidean_isSymm {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) :
    (distanceMatrix sqEuclideanCoeff X).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by
    simp only [distanceMatrix_apply, sqEuclideanCoeff_apply, Pi.sub_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring

private lemma sqEuclidean_diag {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (i : Fin n) :
    distanceMatrix sqEuclideanCoeff X i i = 0 := by
  simp [distanceMatrix_apply]

/-- `Ex8` (part 1): for $X = \begin{bmatrix} 1 \\ 2 \\ 3 \end{bmatrix}$ and all $p \in [1, \infty]$,
`IsCorrDefined (lpRowNorm p) sqEuclideanCoeff ex8X` holds and
$\rho(N_p, L, X) = 7 / \sqrt{55}$. -/
theorem ex8X_corr {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsCorrDefined (lpRowNorm p) sqEuclideanCoeff ex8X ∧
      distMatrixCorr (lpRowNorm p) sqEuclideanCoeff ex8X = 7 / Real.sqrt 55 := by
  have : IsRowNorm (lpRowNorm p) := isRowNorm_lpRowNorm hp
  let A := distanceMatrix (lpRowNorm p) ex8X
  let B := distanceMatrix sqEuclideanCoeff ex8X
  have hAs : A.IsSymm := distanceMatrix_isSymm (lpRowNorm p) ex8X
  have hAd : ∀ i, A i i = 0 := distanceMatrix_diag (lpRowNorm p) ex8X
  have hBs : B.IsSymm := sqEuclidean_isSymm ex8X
  have hBd : ∀ i, B i i = 0 := sqEuclidean_diag ex8X
  have hEA : distMatrixExp A = 8 / 9 := by
    rw [distMatrixExp_fin3_symm hAs hAd]
    simp_rw [A, ex8X_distanceMatrix_p hp]; norm_num
  have hEB : distMatrixExp B = 4 / 3 := by
    rw [distMatrixExp_fin3_symm hBs hBd]
    simp_rw [B, ex8X_distanceMatrix_L]; norm_num
  have hEAA : distMatrixExp (A ⊙ A) = 4 / 3 := by
    rw [distMatrixHad_exp_fin3 hAs hAd hAs hAd]
    simp_rw [A, ex8X_distanceMatrix_p hp]; norm_num
  have hEBB : distMatrixExp (B ⊙ B) = 4 := by
    rw [distMatrixHad_exp_fin3 hBs hBd hBs hBd]
    simp_rw [B, ex8X_distanceMatrix_L]; norm_num
  have hEAB : distMatrixExp (A ⊙ B) = 20 / 9 := by
    rw [distMatrixHad_exp_fin3 hAs hAd hBs hBd]
    simp_rw [A, B, ex8X_distanceMatrix_p hp, ex8X_distanceMatrix_L]; norm_num
  have hvA : distMatrixVar A = 44 / 81 := by
    rw [distMatrixVar_eq_exp_hadamard_sub, hEAA, hEA]; norm_num
  have hvB : distMatrixVar B = 20 / 9 := by
    rw [distMatrixVar_eq_exp_hadamard_sub, hEBB, hEB]; norm_num
  have hcAB : distMatrixCov A B = 28 / 27 := by
    rw [distMatrixCov_eq_exp_hadamard_sub, hEAB, hEA, hEB]; norm_num
  refine ⟨isCorrDefined_iff.mpr ⟨by rw [hvA]; norm_num, by rw [hvB]; norm_num⟩, ?_⟩
  rw [distMatrixCorr_def]
  change distMatrixCov A B / Real.sqrt (distMatrixVar A * distMatrixVar B) = 7 / Real.sqrt 55
  rw [hcAB, hvA, hvB]
  have hsq : (44 / 81 : ℝ) * (20 / 9) = (4 / 27 : ℝ) ^ 2 * 55 := by norm_num
  rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
  have hs55 : Real.sqrt 55 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp
  norm_num

/-- `Ex8` (part 2): for $Y$ and $p = 1$, `IsCorrDefined (lpRowNorm 1) sqEuclideanCoeff ex8Y` holds
and $\rho(N_1, L, Y) = 14 / \sqrt{213}$. -/
theorem ex8Y_corr_one :
    IsCorrDefined (lpRowNorm 1) sqEuclideanCoeff ex8Y ∧
      distMatrixCorr (lpRowNorm 1) sqEuclideanCoeff ex8Y = 14 / Real.sqrt 213 := by
  have : IsRowNorm (lpRowNorm 1) := isRowNorm_lpRowNorm le_rfl
  let A := distanceMatrix (lpRowNorm 1) ex8Y
  let B := distanceMatrix sqEuclideanCoeff ex8Y
  have hAs : A.IsSymm := distanceMatrix_isSymm (lpRowNorm 1) ex8Y
  have hAd : ∀ i, A i i = 0 := distanceMatrix_diag (lpRowNorm 1) ex8Y
  have hBs : B.IsSymm := sqEuclidean_isSymm ex8Y
  have hBd : ∀ i, B i i = 0 := sqEuclidean_diag ex8Y
  have hEA : distMatrixExp A = 4 / 3 := by
    rw [distMatrixExp_fin3_symm hAs hAd]
    simp_rw [A, ex8Y_distanceMatrix_one]; norm_num
  have hEB : distMatrixExp B = 16 / 9 := by
    rw [distMatrixExp_fin3_symm hBs hBd]
    simp_rw [B, ex8Y_distanceMatrix_L]; norm_num
  have hEAA : distMatrixExp (A ⊙ A) = 28 / 9 := by
    rw [distMatrixHad_exp_fin3 hAs hAd hAs hAd]
    simp_rw [A, ex8Y_distanceMatrix_one]; norm_num
  have hEBB : distMatrixExp (B ⊙ B) = 20 / 3 := by
    rw [distMatrixHad_exp_fin3 hBs hBd hBs hBd]
    simp_rw [B, ex8Y_distanceMatrix_L]; norm_num
  have hEAB : distMatrixExp (A ⊙ B) = 40 / 9 := by
    rw [distMatrixHad_exp_fin3 hAs hAd hBs hBd]
    simp_rw [A, B, ex8Y_distanceMatrix_one, ex8Y_distanceMatrix_L]; norm_num
  have hvA : distMatrixVar A = 4 / 3 := by
    rw [distMatrixVar_eq_exp_hadamard_sub, hEAA, hEA]; norm_num
  have hvB : distMatrixVar B = 284 / 81 := by
    rw [distMatrixVar_eq_exp_hadamard_sub, hEBB, hEB]; norm_num
  have hcAB : distMatrixCov A B = 56 / 27 := by
    rw [distMatrixCov_eq_exp_hadamard_sub, hEAB, hEA, hEB]; norm_num
  refine ⟨isCorrDefined_iff.mpr ⟨by rw [hvA]; norm_num, by rw [hvB]; norm_num⟩, ?_⟩
  rw [distMatrixCorr_def]
  change distMatrixCov A B / Real.sqrt (distMatrixVar A * distMatrixVar B) = 14 / Real.sqrt 213
  rw [hcAB, hvA, hvB]
  have hsq : (4 / 3 : ℝ) * (284 / 81) = (4 / 27 : ℝ) ^ 2 * 213 := by norm_num
  rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
  have hs213 : Real.sqrt 213 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp
  norm_num

/-- `Ex8` (part 3): for $Y$ and $p = \infty$, `IsCorrDefined (lpRowNorm ⊤) sqEuclideanCoeff ex8Y`
holds and $\rho(N_\infty, L, Y) = 53 / (2\sqrt{781})$. -/
theorem ex8Y_corr_top :
    IsCorrDefined (lpRowNorm ⊤) sqEuclideanCoeff ex8Y ∧
      distMatrixCorr (lpRowNorm ⊤) sqEuclideanCoeff ex8Y = 53 / (2 * Real.sqrt 781) := by
  have : IsRowNorm (lpRowNorm ⊤) := isRowNorm_lpRowNorm le_top
  let A := distanceMatrix (lpRowNorm ⊤) ex8Y
  let B := distanceMatrix sqEuclideanCoeff ex8Y
  have hAs : A.IsSymm := distanceMatrix_isSymm (lpRowNorm ⊤) ex8Y
  have hAd : ∀ i, A i i = 0 := distanceMatrix_diag (lpRowNorm ⊤) ex8Y
  have hBs : B.IsSymm := sqEuclidean_isSymm ex8Y
  have hBd : ∀ i, B i i = 0 := sqEuclidean_diag ex8Y
  have hEA : distMatrixExp A = 8 / 9 := by
    rw [distMatrixExp_fin3_symm hAs hAd]
    simp_rw [A, ex8Y_distanceMatrix_top]; norm_num
  have hEB : distMatrixExp B = 16 / 9 := by
    rw [distMatrixExp_fin3_symm hBs hBd]
    simp_rw [B, ex8Y_distanceMatrix_L]; norm_num
  have hEAA : distMatrixExp (A ⊙ A) = 4 / 3 := by
    rw [distMatrixHad_exp_fin3 hAs hAd hAs hAd]
    simp_rw [A, ex8Y_distanceMatrix_top]; norm_num
  have hEBB : distMatrixExp (B ⊙ B) = 20 / 3 := by
    rw [distMatrixHad_exp_fin3 hBs hBd hBs hBd]
    simp_rw [B, ex8Y_distanceMatrix_L]; norm_num
  have hEAB : distMatrixExp (A ⊙ B) = 26 / 9 := by
    rw [distMatrixHad_exp_fin3 hAs hAd hBs hBd]
    simp_rw [A, B, ex8Y_distanceMatrix_top, ex8Y_distanceMatrix_L]; norm_num
  have hvA : distMatrixVar A = 44 / 81 := by
    rw [distMatrixVar_eq_exp_hadamard_sub, hEAA, hEA]; norm_num
  have hvB : distMatrixVar B = 284 / 81 := by
    rw [distMatrixVar_eq_exp_hadamard_sub, hEBB, hEB]; norm_num
  have hcAB : distMatrixCov A B = 106 / 81 := by
    rw [distMatrixCov_eq_exp_hadamard_sub, hEAB, hEA, hEB]; norm_num
  refine ⟨isCorrDefined_iff.mpr ⟨by rw [hvA]; norm_num, by rw [hvB]; norm_num⟩, ?_⟩
  rw [distMatrixCorr_def]
  change distMatrixCov A B / Real.sqrt (distMatrixVar A * distMatrixVar B) =
    53 / (2 * Real.sqrt 781)
  rw [hcAB, hvA, hvB]
  have hsq : (44 / 81 : ℝ) * (284 / 81) = (4 / 81 : ℝ) ^ 2 * 781 := by norm_num
  rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
  have hs781 : Real.sqrt 781 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp
  norm_num

/-- `Ex8` Remark: $\rho(N_1, L, Y) \neq \rho(N_1, L, X)$, disproving naive $k$-independence of
$\rho(N_1, L, -)$. -/
theorem ex8_corr_one_ne :
    distMatrixCorr (lpRowNorm 1) sqEuclideanCoeff ex8Y ≠
      distMatrixCorr (lpRowNorm 1) sqEuclideanCoeff ex8X := by
  rw [ex8Y_corr_one.2, (ex8X_corr le_rfl).2]
  intro heq
  have hsq : (14 / Real.sqrt 213) ^ 2 = (7 / Real.sqrt 55) ^ 2 := congrArg (· ^ 2) heq
  rw [div_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-! ### `Ex9`: Exact Correlation Formulas and Decimal Bounds for `ex4SubMatrix` -/

private lemma ex9_exp_var_one :
    distMatrixExp (distanceMatrix (lpRowNorm 1) ex4SubMatrix) =
        (2 / 9 : ℝ) * (6 + 4 * Real.sqrt 3) ∧
      distMatrixVar (distanceMatrix (lpRowNorm 1) ex4SubMatrix) =
        (8 / 27 : ℝ) * (13 + Real.sqrt 3) := by
  have : IsRowNorm (lpRowNorm 1) := isRowNorm_lpRowNorm le_rfl
  let A := distanceMatrix (lpRowNorm 1) ex4SubMatrix
  have hAs : A.IsSymm := distanceMatrix_isSymm (lpRowNorm 1) ex4SubMatrix
  have hAd : ∀ i, A i i = 0 := distanceMatrix_diag (lpRowNorm 1) ex4SubMatrix
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hE : distMatrixExp A = (2 / 9 : ℝ) * (6 + 4 * Real.sqrt 3) := by
    rw [distMatrixExp_fin3_symm hAs hAd]
    simp_rw [A, ex4SubMatrix_distanceMatrix_one]
    simp only [Fin.reduceEq, ↓reduceIte, or_self, true_or, Fin.isValue]
    ring
  have hEE : distMatrixExp (A ⊙ A) = (2 / 9 : ℝ) * (36 + 12 * Real.sqrt 3) := by
    rw [distMatrixHad_exp_fin3 hAs hAd hAs hAd]
    simp_rw [A, ex4SubMatrix_distanceMatrix_one]
    simp only [Fin.reduceEq, ↓reduceIte, or_self, Fin.isValue]
    calc
      (2 / 9 : ℝ) * ((3 + Real.sqrt 3) * (3 + Real.sqrt 3) +
          (3 + Real.sqrt 3) * (3 + Real.sqrt 3) + 2 * Real.sqrt 3 * (2 * Real.sqrt 3))
          = (2 / 9 : ℝ) * (18 + 12 * Real.sqrt 3 + 6 * Real.sqrt 3 ^ 2) := by ring
      _ = (2 / 9 : ℝ) * (36 + 12 * Real.sqrt 3) := by rw [hsq3]; ring
  have hV : distMatrixVar A = (8 / 27 : ℝ) * (13 + Real.sqrt 3) := by
    rw [distMatrixVar_eq_exp_hadamard_sub, hEE, hE]
    calc
      (2 / 9 : ℝ) * (36 + 12 * Real.sqrt 3) -
          ((2 / 9 : ℝ) * (6 + 4 * Real.sqrt 3)) ^ 2
          = 8 - 16 / 9 + (8 / 3 - 64 / 27) * Real.sqrt 3 - 64 / 81 * Real.sqrt 3 ^ 2 := by ring
      _ = (8 / 27 : ℝ) * (13 + Real.sqrt 3) := by rw [hsq3]; ring
  exact ⟨hE, hV⟩

private lemma ex9_exp_var_two :
    distMatrixExp (distanceMatrix (lpRowNorm 2) ex4SubMatrix) = (2 / 9 : ℝ) * (6 * Real.sqrt 3) ∧
      distMatrixVar (distanceMatrix (lpRowNorm 2) ex4SubMatrix) = 8 / 3 := by
  have : IsRowNorm (lpRowNorm 2) := isRowNorm_lpRowNorm (by norm_num)
  let B := distanceMatrix (lpRowNorm 2) ex4SubMatrix
  have hBs : B.IsSymm := distanceMatrix_isSymm (lpRowNorm 2) ex4SubMatrix
  have hBd : ∀ i, B i i = 0 := distanceMatrix_diag (lpRowNorm 2) ex4SubMatrix
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hE : distMatrixExp B = (2 / 9 : ℝ) * (6 * Real.sqrt 3) := by
    rw [distMatrixExp_fin3_symm hBs hBd]
    simp_rw [B, ex4SubMatrix_distanceMatrix_two]
    simp only [Fin.reduceEq, ↓reduceIte]
    ring
  have hEE : distMatrixExp (B ⊙ B) = 8 := by
    rw [distMatrixHad_exp_fin3 hBs hBd hBs hBd]
    simp_rw [B, ex4SubMatrix_distanceMatrix_two]
    simp only [Fin.reduceEq, ↓reduceIte]
    calc
      (2 / 9 : ℝ) * (2 * Real.sqrt 3 * (2 * Real.sqrt 3) +
          2 * Real.sqrt 3 * (2 * Real.sqrt 3) + 2 * Real.sqrt 3 * (2 * Real.sqrt 3))
          = (8 / 3 : ℝ) * Real.sqrt 3 ^ 2 := by ring
      _ = 8 := by rw [hsq3]; norm_num
  have hV : distMatrixVar B = 8 / 3 := by
    rw [distMatrixVar_eq_exp_hadamard_sub, hEE, hE]
    calc
      (8 : ℝ) - ((2 / 9 : ℝ) * (6 * Real.sqrt 3)) ^ 2 = 8 - (16 / 9 : ℝ) * Real.sqrt 3 ^ 2 := by
        ring
      _ = 8 / 3 := by rw [hsq3]; norm_num
  exact ⟨hE, hV⟩

private lemma ex9_exp_var_top :
    distMatrixExp (distanceMatrix (lpRowNorm ⊤) ex4SubMatrix) = (4 / 9 : ℝ) * (3 + Real.sqrt 3) ∧
      distMatrixVar (distanceMatrix (lpRowNorm ⊤) ex4SubMatrix) =
        (4 / 27 : ℝ) * (29 - 8 * Real.sqrt 3) := by
  have : IsRowNorm (lpRowNorm ⊤) := isRowNorm_lpRowNorm le_top
  let C := distanceMatrix (lpRowNorm ⊤) ex4SubMatrix
  have hCs : C.IsSymm := distanceMatrix_isSymm (lpRowNorm ⊤) ex4SubMatrix
  have hCd : ∀ i, C i i = 0 := distanceMatrix_diag (lpRowNorm ⊤) ex4SubMatrix
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hE : distMatrixExp C = (4 / 9 : ℝ) * (3 + Real.sqrt 3) := by
    rw [distMatrixExp_fin3_symm hCs hCd]
    simp_rw [C, ex4SubMatrix_distanceMatrix_top]
    simp only [Fin.reduceEq, ↓reduceIte, or_self, true_or, Fin.isValue]
    ring
  have hEE : distMatrixExp (C ⊙ C) = (2 / 9 : ℝ) * 30 := by
    rw [distMatrixHad_exp_fin3 hCs hCd hCs hCd]
    simp_rw [C, ex4SubMatrix_distanceMatrix_top]
    simp only [Fin.reduceEq, ↓reduceIte, or_self, Fin.isValue]
    calc
      (2 / 9 : ℝ) * (3 * 3 + 3 * 3 + 2 * Real.sqrt 3 * (2 * Real.sqrt 3))
          = (2 / 9 : ℝ) * (18 + 4 * Real.sqrt 3 ^ 2) := by ring
      _ = (2 / 9 : ℝ) * 30 := by rw [hsq3]; norm_num
  have hV : distMatrixVar C = (4 / 27 : ℝ) * (29 - 8 * Real.sqrt 3) := by
    rw [distMatrixVar_eq_exp_hadamard_sub, hEE, hE]
    calc
      (2 / 9 : ℝ) * 30 - ((4 / 9 : ℝ) * (3 + Real.sqrt 3)) ^ 2
          = 20 / 3 - 16 / 9 - 32 / 27 * Real.sqrt 3 - 16 / 81 * Real.sqrt 3 ^ 2 := by ring
      _ = (4 / 27 : ℝ) * (29 - 8 * Real.sqrt 3) := by rw [hsq3]; ring
  exact ⟨hE, hV⟩

private lemma ex9_covs :
    distMatrixCov (distanceMatrix (lpRowNorm 1) ex4SubMatrix)
        (distanceMatrix (lpRowNorm 2) ex4SubMatrix) = (8 / 9 : ℝ) * (2 + Real.sqrt 3) ∧
      distMatrixCov (distanceMatrix (lpRowNorm 1) ex4SubMatrix)
        (distanceMatrix (lpRowNorm ⊤) ex4SubMatrix) = (4 / 27 : ℝ) * (25 - 3 * Real.sqrt 3) ∧
      distMatrixCov (distanceMatrix (lpRowNorm 2) ex4SubMatrix)
        (distanceMatrix (lpRowNorm ⊤) ex4SubMatrix) = (8 / 9 : ℝ) * (1 + Real.sqrt 3) := by
  have : IsRowNorm (lpRowNorm 1) := isRowNorm_lpRowNorm le_rfl
  have : IsRowNorm (lpRowNorm 2) := isRowNorm_lpRowNorm (by norm_num)
  have : IsRowNorm (lpRowNorm ⊤) := isRowNorm_lpRowNorm le_top
  let A := distanceMatrix (lpRowNorm 1) ex4SubMatrix
  let B := distanceMatrix (lpRowNorm 2) ex4SubMatrix
  let C := distanceMatrix (lpRowNorm ⊤) ex4SubMatrix
  have hAs : A.IsSymm := distanceMatrix_isSymm (lpRowNorm 1) ex4SubMatrix
  have hAd : ∀ i, A i i = 0 := distanceMatrix_diag (lpRowNorm 1) ex4SubMatrix
  have hBs : B.IsSymm := distanceMatrix_isSymm (lpRowNorm 2) ex4SubMatrix
  have hBd : ∀ i, B i i = 0 := distanceMatrix_diag (lpRowNorm 2) ex4SubMatrix
  have hCs : C.IsSymm := distanceMatrix_isSymm (lpRowNorm ⊤) ex4SubMatrix
  have hCd : ∀ i, C i i = 0 := distanceMatrix_diag (lpRowNorm ⊤) ex4SubMatrix
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨hEA, _⟩ := ex9_exp_var_one
  obtain ⟨hEB, _⟩ := ex9_exp_var_two
  obtain ⟨hEC, _⟩ := ex9_exp_var_top
  refine ⟨?_, ?_, ?_⟩
  · have hAB : distMatrixExp (A ⊙ B) = (8 / 3 : ℝ) * Real.sqrt 3 + 16 / 3 := by
      rw [distMatrixHad_exp_fin3 hAs hAd hBs hBd]
      simp_rw [A, B, ex4SubMatrix_distanceMatrix_one, ex4SubMatrix_distanceMatrix_two]
      simp only [Fin.reduceEq, ↓reduceIte, or_self, Fin.isValue]
      calc
        (2 / 9 : ℝ) * ((3 + Real.sqrt 3) * (2 * Real.sqrt 3) +
            (3 + Real.sqrt 3) * (2 * Real.sqrt 3) + 2 * Real.sqrt 3 * (2 * Real.sqrt 3))
            = (8 / 3 : ℝ) * Real.sqrt 3 + (16 / 9 : ℝ) * Real.sqrt 3 ^ 2 := by ring
        _ = (8 / 3 : ℝ) * Real.sqrt 3 + 16 / 3 := by rw [hsq3]; ring
    rw [distMatrixCov_eq_exp_hadamard_sub, hAB, hEA, hEB]
    calc
      (8 / 3 : ℝ) * Real.sqrt 3 + 16 / 3 -
          (2 / 9 : ℝ) * (6 + 4 * Real.sqrt 3) * ((2 / 9 : ℝ) * (6 * Real.sqrt 3))
          = 16 / 3 + 8 / 9 * Real.sqrt 3 - 32 / 27 * Real.sqrt 3 ^ 2 := by ring
      _ = (8 / 9 : ℝ) * (2 + Real.sqrt 3) := by rw [hsq3]; ring
  · have hAC : distMatrixExp (A ⊙ C) = (4 / 3 : ℝ) * Real.sqrt 3 + 20 / 3 := by
      rw [distMatrixHad_exp_fin3 hAs hAd hCs hCd]
      simp_rw [A, C, ex4SubMatrix_distanceMatrix_one, ex4SubMatrix_distanceMatrix_top]
      simp only [Fin.reduceEq, ↓reduceIte, or_self, Fin.isValue]
      calc
        (2 / 9 : ℝ) * ((3 + Real.sqrt 3) * 3 + (3 + Real.sqrt 3) * 3 +
            2 * Real.sqrt 3 * (2 * Real.sqrt 3))
            = 4 + (4 / 3 : ℝ) * Real.sqrt 3 + (8 / 9 : ℝ) * Real.sqrt 3 ^ 2 := by ring
        _ = (4 / 3 : ℝ) * Real.sqrt 3 + 20 / 3 := by rw [hsq3]; ring
    rw [distMatrixCov_eq_exp_hadamard_sub, hAC, hEA, hEC]
    calc
      (4 / 3 : ℝ) * Real.sqrt 3 + 20 / 3 -
          (2 / 9 : ℝ) * (6 + 4 * Real.sqrt 3) * ((4 / 9 : ℝ) * (3 + Real.sqrt 3))
          = 20 / 3 - 16 / 9 - 4 / 9 * Real.sqrt 3 - 32 / 81 * Real.sqrt 3 ^ 2 := by ring
      _ = (4 / 27 : ℝ) * (25 - 3 * Real.sqrt 3) := by rw [hsq3]; ring
  · have hBC : distMatrixExp (B ⊙ C) = (8 / 3 : ℝ) * Real.sqrt 3 + 8 / 3 := by
      rw [distMatrixHad_exp_fin3 hBs hBd hCs hCd]
      simp_rw [B, C, ex4SubMatrix_distanceMatrix_two, ex4SubMatrix_distanceMatrix_top]
      simp only [Fin.reduceEq, ↓reduceIte, or_self, Fin.isValue]
      calc
        (2 / 9 : ℝ) * (2 * Real.sqrt 3 * 3 + 2 * Real.sqrt 3 * 3 +
            2 * Real.sqrt 3 * (2 * Real.sqrt 3))
            = (8 / 3 : ℝ) * Real.sqrt 3 + (8 / 9 : ℝ) * Real.sqrt 3 ^ 2 := by ring
        _ = (8 / 3 : ℝ) * Real.sqrt 3 + 8 / 3 := by rw [hsq3]; ring
    rw [distMatrixCov_eq_exp_hadamard_sub, hBC, hEB, hEC]
    calc
      (8 / 3 : ℝ) * Real.sqrt 3 + 8 / 3 -
          (2 / 9 : ℝ) * (6 * Real.sqrt 3) * ((4 / 9 : ℝ) * (3 + Real.sqrt 3))
          = 8 / 3 + 8 / 9 * Real.sqrt 3 - 16 / 27 * Real.sqrt 3 ^ 2 := by ring
      _ = (8 / 9 : ℝ) * (1 + Real.sqrt 3) := by rw [hsq3]; ring

/-- `Ex9` moments: exact expectations, variances, and covariances for $p \in \{1, 2, \infty\}$ on
`ex4SubMatrix`, matching `main.tex` lines 512–526. -/
theorem ex9_moments :
    distMatrixExp (distanceMatrix (lpRowNorm 1) ex4SubMatrix) =
        (2 / 9 : ℝ) * (6 + 4 * Real.sqrt 3) ∧
      distMatrixVar (distanceMatrix (lpRowNorm 1) ex4SubMatrix) =
        (8 / 27 : ℝ) * (13 + Real.sqrt 3) ∧
      distMatrixExp (distanceMatrix (lpRowNorm 2) ex4SubMatrix) =
        (2 / 9 : ℝ) * (6 * Real.sqrt 3) ∧
      distMatrixVar (distanceMatrix (lpRowNorm 2) ex4SubMatrix) = 8 / 3 ∧
      distMatrixExp (distanceMatrix (lpRowNorm ⊤) ex4SubMatrix) =
        (4 / 9 : ℝ) * (3 + Real.sqrt 3) ∧
      distMatrixVar (distanceMatrix (lpRowNorm ⊤) ex4SubMatrix) =
        (4 / 27 : ℝ) * (29 - 8 * Real.sqrt 3) ∧
      distMatrixCov (distanceMatrix (lpRowNorm 1) ex4SubMatrix)
        (distanceMatrix (lpRowNorm 2) ex4SubMatrix) = (8 / 9 : ℝ) * (2 + Real.sqrt 3) ∧
      distMatrixCov (distanceMatrix (lpRowNorm 1) ex4SubMatrix)
        (distanceMatrix (lpRowNorm ⊤) ex4SubMatrix) = (4 / 27 : ℝ) * (25 - 3 * Real.sqrt 3) ∧
      distMatrixCov (distanceMatrix (lpRowNorm 2) ex4SubMatrix)
        (distanceMatrix (lpRowNorm ⊤) ex4SubMatrix) = (8 / 9 : ℝ) * (1 + Real.sqrt 3) :=
  ⟨ex9_exp_var_one.1, ex9_exp_var_one.2, ex9_exp_var_two.1, ex9_exp_var_two.2,
    ex9_exp_var_top.1, ex9_exp_var_top.2, ex9_covs.1, ex9_covs.2.1, ex9_covs.2.2⟩

private lemma sqrt3_tight_bounds : (1.7320508 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 1.7320509 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor <;> nlinarith [Real.sqrt_nonneg 3]

/-- `Ex9` correlations: well-definedness, exact closed-form expressions, and tight decimal bounds
matching `0.972335`, `0.9375373`, and `0.9928629` (`main.tex`, lines 528–532). -/
theorem ex9_correlations :
    IsCorrDefined (lpRowNorm 1) (lpRowNorm 2) ex4SubMatrix ∧
      IsCorrDefined (lpRowNorm 1) (lpRowNorm ⊤) ex4SubMatrix ∧
      IsCorrDefined (lpRowNorm 2) (lpRowNorm ⊤) ex4SubMatrix ∧
      distMatrixCorr (lpRowNorm 1) (lpRowNorm 2) ex4SubMatrix =
        (2 + Real.sqrt 3) / Real.sqrt (13 + Real.sqrt 3) ∧
      distMatrixCorr (lpRowNorm 1) (lpRowNorm ⊤) ex4SubMatrix =
        (25 - 3 * Real.sqrt 3) / Real.sqrt (2 * (13 + Real.sqrt 3) * (29 - 8 * Real.sqrt 3)) ∧
      distMatrixCorr (lpRowNorm 2) (lpRowNorm ⊤) ex4SubMatrix =
        (2 * (1 + Real.sqrt 3)) / Real.sqrt (2 * (29 - 8 * Real.sqrt 3)) ∧
      |(distMatrixCorr (lpRowNorm 1) (lpRowNorm 2) ex4SubMatrix) - 0.972335| < 1e-6 ∧
      |(distMatrixCorr (lpRowNorm 1) (lpRowNorm ⊤) ex4SubMatrix) - 0.9375373| < 1e-6 ∧
      |(distMatrixCorr (lpRowNorm 2) (lpRowNorm ⊤) ex4SubMatrix) - 0.9928629| < 1e-6 := by
  obtain ⟨hs3_lo, hs3_hi⟩ := sqrt3_tight_bounds
  have hv1 : 0 < distMatrixVar (distanceMatrix (lpRowNorm 1) ex4SubMatrix) := by
    rw [ex9_exp_var_one.2]; positivity
  have hv2 : 0 < distMatrixVar (distanceMatrix (lpRowNorm 2) ex4SubMatrix) := by
    rw [ex9_exp_var_two.2]; norm_num
  have hvi : 0 < distMatrixVar (distanceMatrix (lpRowNorm ⊤) ex4SubMatrix) := by
    rw [ex9_exp_var_top.2]; nlinarith
  have hd12 : distMatrixCorr (lpRowNorm 1) (lpRowNorm 2) ex4SubMatrix =
      (2 + Real.sqrt 3) / Real.sqrt (13 + Real.sqrt 3) := by
    rw [distMatrixCorr_def, ex9_covs.1, ex9_exp_var_one.2, ex9_exp_var_two.2]
    have hmul : (8 / 27 : ℝ) * (13 + Real.sqrt 3) * (8 / 3) =
        (8 / 9 : ℝ) ^ 2 * (13 + Real.sqrt 3) := by ring
    rw [hmul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
    have hpos : Real.sqrt (13 + Real.sqrt 3) ≠ 0 :=
      (Real.sqrt_pos.mpr (by linarith)).ne'
    field_simp
  have hd1i : distMatrixCorr (lpRowNorm 1) (lpRowNorm ⊤) ex4SubMatrix =
      (25 - 3 * Real.sqrt 3) / Real.sqrt (2 * (13 + Real.sqrt 3) * (29 - 8 * Real.sqrt 3)) := by
    rw [distMatrixCorr_def, ex9_covs.2.1, ex9_exp_var_one.2, ex9_exp_var_top.2]
    have hmul : (8 / 27 : ℝ) * (13 + Real.sqrt 3) * ((4 / 27 : ℝ) * (29 - 8 * Real.sqrt 3)) =
        (4 / 27 : ℝ) ^ 2 * (2 * (13 + Real.sqrt 3) * (29 - 8 * Real.sqrt 3)) := by ring
    rw [hmul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
    have hpos : Real.sqrt (2 * (13 + Real.sqrt 3) * (29 - 8 * Real.sqrt 3)) ≠ 0 :=
      (Real.sqrt_pos.mpr (by nlinarith)).ne'
    field_simp
  have hd2i : distMatrixCorr (lpRowNorm 2) (lpRowNorm ⊤) ex4SubMatrix =
      (2 * (1 + Real.sqrt 3)) / Real.sqrt (2 * (29 - 8 * Real.sqrt 3)) := by
    rw [distMatrixCorr_def, ex9_covs.2.2, ex9_exp_var_two.2, ex9_exp_var_top.2]
    have hmul : (8 / 3 : ℝ) * ((4 / 27 : ℝ) * (29 - 8 * Real.sqrt 3)) =
        (4 / 9 : ℝ) ^ 2 * (2 * (29 - 8 * Real.sqrt 3)) := by ring
    rw [hmul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
    have hpos : Real.sqrt (2 * (29 - 8 * Real.sqrt 3)) ≠ 0 :=
      (Real.sqrt_pos.mpr (by nlinarith)).ne'
    field_simp
    ring
  have hb12 : |(2 + Real.sqrt 3) / Real.sqrt (13 + Real.sqrt 3) - 0.972335| < 1e-6 := by
    set d := Real.sqrt (13 + Real.sqrt 3)
    have hd_pos : 0 < d := Real.sqrt_pos.mpr (by linarith)
    have hdsq : d ^ 2 = 13 + Real.sqrt 3 := Real.sq_sqrt (by linarith)
    have hd_lo : 3.838235 < d := by nlinarith
    have hd_hi : d < 3.838236 := by nlinarith
    have hlo : 0.9723345 < (2 + Real.sqrt 3) / d := by
      rw [lt_div_iff₀ hd_pos]; nlinarith
    have hhi : (2 + Real.sqrt 3) / d < 0.9723355 := by
      rw [div_lt_iff₀ hd_pos]; nlinarith
    rw [abs_sub_lt_iff]
    constructor <;> linarith
  have hb1i : |(25 - 3 * Real.sqrt 3) /
      Real.sqrt (2 * (13 + Real.sqrt 3) * (29 - 8 * Real.sqrt 3)) - 0.9375373| < 1e-6 := by
    set d := Real.sqrt (2 * (13 + Real.sqrt 3) * (29 - 8 * Real.sqrt 3))
    have harg : 0 < 2 * (13 + Real.sqrt 3) * (29 - 8 * Real.sqrt 3) := by nlinarith
    have hd_pos : 0 < d := Real.sqrt_pos.mpr harg
    have hdsq : d ^ 2 = 2 * (13 + Real.sqrt 3) * (29 - 8 * Real.sqrt 3) := Real.sq_sqrt harg.le
    have h1 : 14.7320508 < 13 + Real.sqrt 3 := by linarith
    have h2 : 13 + Real.sqrt 3 < 14.7320509 := by linarith
    have h3 : 15.1435928 < 29 - 8 * Real.sqrt 3 := by linarith
    have h4 : 29 - 8 * Real.sqrt 3 < 15.1435936 := by linarith
    have harg_lo : 446.1923 < 2 * (13 + Real.sqrt 3) * (29 - 8 * Real.sqrt 3) := by nlinarith
    have harg_hi : 2 * (13 + Real.sqrt 3) * (29 - 8 * Real.sqrt 3) < 446.1924 := by nlinarith
    have hd_lo : 21.12326 < d := by nlinarith
    have hd_hi : d < 21.12327 := by nlinarith
    have hlo : 0.9375365 < (25 - 3 * Real.sqrt 3) / d := by
      rw [lt_div_iff₀ hd_pos]; nlinarith
    have hhi : (25 - 3 * Real.sqrt 3) / d < 0.9375380 := by
      rw [div_lt_iff₀ hd_pos]; nlinarith
    rw [abs_sub_lt_iff]
    constructor <;> linarith
  have hb2i : |(2 * (1 + Real.sqrt 3)) / Real.sqrt (2 * (29 - 8 * Real.sqrt 3)) -
      0.9928629| < 1e-6 := by
    set d := Real.sqrt (2 * (29 - 8 * Real.sqrt 3))
    have harg : 0 < 2 * (29 - 8 * Real.sqrt 3) := by nlinarith
    have hd_pos : 0 < d := Real.sqrt_pos.mpr harg
    have hdsq : d ^ 2 = 2 * (29 - 8 * Real.sqrt 3) := Real.sq_sqrt harg.le
    have hd_lo : 5.50337 < d := by nlinarith
    have hd_hi : d < 5.50339 := by nlinarith
    have hlo : 0.9928620 < (2 * (1 + Real.sqrt 3)) / d := by
      rw [lt_div_iff₀ hd_pos]; nlinarith
    have hhi : (2 * (1 + Real.sqrt 3)) / d < 0.9928638 := by
      rw [div_lt_iff₀ hd_pos]; nlinarith
    rw [abs_sub_lt_iff]
    constructor <;> linarith
  exact ⟨isCorrDefined_iff.mpr ⟨hv1, hv2⟩, isCorrDefined_iff.mpr ⟨hv1, hvi⟩,
    isCorrDefined_iff.mpr ⟨hv2, hvi⟩, hd12, hd1i, hd2i,
    hd12 ▸ hb12, hd1i ▸ hb1i, hd2i ▸ hb2i⟩

/-! ### Constant-Column Invariance Remarks & Appendix Negative-Sign Integral (Erratum 5) -/

/-- Augmenting `X` with arbitrary constant columns `constColMatrix d` leaves concordance
$\mathrm{CORD}(F_1, F_2, X)$ invariant whenever `F₁, F₂` are zero-drop invariant and vanish on
zero vectors (`main.tex`, lines 367, 543). -/
theorem cord_appendCols_constColMatrix (F₁ F₂ : RowFunctional) [IsZeroDropInvariant F₁]
    [IsZeroDropInvariant F₂] (h₁ : ∀ k, F₁ (0 : Fin k → ℝ) = 0)
    (h₂ : ∀ k, F₂ (0 : Fin k → ℝ) = 0) {n k m : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (d : Fin m → ℝ) :
    cord F₁ F₂ (appendCols X (constColMatrix d)) = cord F₁ F₂ X :=
  cord_congr_distanceMatrix (distanceMatrix_appendCols_constColMatrix F₁ h₁ X d)
    (distanceMatrix_appendCols_constColMatrix F₂ h₂ X d)

/-- Augmenting `X` with arbitrary constant columns `constColMatrix d` before adjoining a final
column `y` leaves robustness $\mathrm{ROB}^+$ invariant whenever `F` is zero-drop invariant and
vanishes on zero vectors (`main.tex`, line 543). Both pairs satisfy `IsOneColExt`. -/
theorem robPlus_appendCols_constColMatrix (F : RowFunctional) [IsZeroDropInvariant F]
    (h0 : ∀ k, F (0 : Fin k → ℝ) = 0) {n k m : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (d : Fin m → ℝ) (y : Fin n → ℝ) :
    robPlus F (appendCols X (constColMatrix d))
        (appendSingleCol (appendCols X (constColMatrix d)) y) =
      robPlus F X (appendSingleCol X y) := by
  have hd_ext :
      distanceMatrix F (appendSingleCol (appendCols X (constColMatrix d)) y) =
        distanceMatrix F (appendSingleCol X y) := by
    ext i j
    simp only [distanceMatrix_apply]
    refine apply_eq_of_nonzeroEntries_eq F h0 ?_
    let Xc := appendCols X (constColMatrix d)
    have h1 :
        nonzeroEntries (appendSingleCol Xc y j - appendSingleCol Xc y i) =
          nonzeroEntries (Xc j - Xc i) ++ nonzeroEntries ![y j - y i] := by
      have hvec :
          appendSingleCol Xc y j - appendSingleCol Xc y i =
            Fin.addCases (Xc j - Xc i) (![y j - y i] : Fin 1 → ℝ) := by
        ext l
        refine Fin.lastCases ?_ (fun r ↦ ?_) l
        · change appendSingleCol Xc y j (Fin.last (k + m)) -
              appendSingleCol Xc y i (Fin.last (k + m)) =
            Fin.addCases (Xc j - Xc i) (![y j - y i] : Fin 1 → ℝ)
              (Fin.natAdd (k + m) 0)
          simp
        · change appendSingleCol Xc y j r.castSucc - appendSingleCol Xc y i r.castSucc =
            Fin.addCases (Xc j - Xc i) (![y j - y i] : Fin 1 → ℝ)
              (Fin.castAdd 1 r)
          simp
      rw [hvec, nonzeroEntries_def, nonzeroEntries_def, nonzeroEntries_def]
      have hof :
          List.ofFn (Fin.addCases (Xc j - Xc i) (![y j - y i] : Fin 1 → ℝ)) =
            List.ofFn (Xc j - Xc i) ++ List.ofFn (![y j - y i] : Fin 1 → ℝ) := by
        refine List.ext_getElem (by simp) fun idx hlt _ ↦ ?_
        have hidx : idx < k + m + 1 := by simpa using hlt
        simp only [List.getElem_ofFn]
        by_cases hkm : idx < k + m
        · have hcast : (⟨idx, hidx⟩ : Fin (k + m + 1)) = Fin.castAdd 1 ⟨idx, hkm⟩ :=
            Fin.ext rfl
          rw [hcast, Fin.addCases_left, List.getElem_append_left (by simpa using hkm),
            List.getElem_ofFn]
        · have hnat : (⟨idx, hidx⟩ : Fin (k + m + 1)) =
              Fin.natAdd (k + m) ⟨idx - (k + m), by omega⟩ := Fin.ext (by simp; omega)
          rw [hnat, Fin.addCases_right,
            List.getElem_append_right (by simpa using Nat.le_of_not_lt hkm), List.getElem_ofFn]
          simp
      rw [hof, List.filter_append]
    have h2 :
        nonzeroEntries (appendSingleCol X y j - appendSingleCol X y i) =
          nonzeroEntries (X j - X i) ++ nonzeroEntries ![y j - y i] := by
      have hvec :
          appendSingleCol X y j - appendSingleCol X y i =
            Fin.addCases (X j - X i) (![y j - y i] : Fin 1 → ℝ) := by
        ext l
        refine Fin.lastCases ?_ (fun r ↦ ?_) l
        · change appendSingleCol X y j (Fin.last k) - appendSingleCol X y i (Fin.last k) =
            Fin.addCases (X j - X i) (![y j - y i] : Fin 1 → ℝ) (Fin.natAdd k 0)
          simp
        · change appendSingleCol X y j r.castSucc - appendSingleCol X y i r.castSucc =
            Fin.addCases (X j - X i) (![y j - y i] : Fin 1 → ℝ) (Fin.castAdd 1 r)
          simp
      rw [hvec, nonzeroEntries_def, nonzeroEntries_def, nonzeroEntries_def]
      have hof :
          List.ofFn (Fin.addCases (X j - X i) (![y j - y i] : Fin 1 → ℝ)) =
            List.ofFn (X j - X i) ++ List.ofFn (![y j - y i] : Fin 1 → ℝ) := by
        refine List.ext_getElem (by simp) fun idx hlt _ ↦ ?_
        have hidx : idx < k + 1 := by simpa using hlt
        simp only [List.getElem_ofFn]
        by_cases hk : idx < k
        · have hcast : (⟨idx, hidx⟩ : Fin (k + 1)) = Fin.castAdd 1 ⟨idx, hk⟩ := Fin.ext rfl
          rw [hcast, Fin.addCases_left, List.getElem_append_left (by simpa using hk),
            List.getElem_ofFn]
        · have hnat : (⟨idx, hidx⟩ : Fin (k + 1)) =
              Fin.natAdd k ⟨idx - k, by omega⟩ := Fin.ext (by simp; omega)
          rw [hnat, Fin.addCases_right,
            List.getElem_append_right (by simpa using Nat.le_of_not_lt hk), List.getElem_ofFn]
          simp
      rw [hof, List.filter_append]
    rw [h1, h2, nonzeroEntries_appendCols_constColMatrix X d i j]
  exact robPlus_congr_distanceMatrix (distanceMatrix_appendCols_constColMatrix F h0 X d) hd_ext

/-- `sqEuclideanCoeff` violates norm axioms (ii) homogeneity and (iii) subadditivity, and
therefore is not a row norm (`main.tex`, line 442). -/
theorem not_isRowNorm_sqEuclideanCoeff :
    sqEuclideanCoeff ((2 : ℝ) • (![1] : Fin 1 → ℝ)) ≠
        |(2 : ℝ)| * sqEuclideanCoeff (![1] : Fin 1 → ℝ) ∧
      ¬ sqEuclideanCoeff ((![1] : Fin 1 → ℝ) + ![1]) ≤
        sqEuclideanCoeff (![1] : Fin 1 → ℝ) + sqEuclideanCoeff (![1] : Fin 1 → ℝ) ∧
      ¬ IsRowNorm sqEuclideanCoeff := by
  have hhom :
      sqEuclideanCoeff ((2 : ℝ) • (![1] : Fin 1 → ℝ)) ≠
        |(2 : ℝ)| * sqEuclideanCoeff (![1] : Fin 1 → ℝ) := by
    simp [sqEuclideanCoeff_apply]
    norm_num
  have htri :
      ¬ sqEuclideanCoeff ((![1] : Fin 1 → ℝ) + ![1]) ≤
        sqEuclideanCoeff (![1] : Fin 1 → ℝ) + sqEuclideanCoeff (![1] : Fin 1 → ℝ) := by
    simp [sqEuclideanCoeff_apply]
    norm_num
  refine ⟨hhom, htri, fun h ↦ ?_⟩
  exact hhom (h.map_smul 2 (![1] : Fin 1 → ℝ))

/-- Constant-column augmentation invariance also applies to correlations involving
`sqEuclideanCoeff` (`main.tex`, lines 496–502). -/
theorem distMatrixCorr_sqEuclideanCoeff_appendCols_constColMatrix (N : RowFunctional) [IsRowNorm N]
    [IsZeroDropInvariant N] {n k m : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (d : Fin m → ℝ) :
    distMatrixCorr N sqEuclideanCoeff (appendCols X (constColMatrix d)) =
      distMatrixCorr N sqEuclideanCoeff X :=
  distMatrixCorr_congr_distanceMatrix (IsRowNorm.distanceMatrix_appendCols_constColMatrix N X d)
    (sqEuclideanCoeff_distanceMatrix_appendCols_constColMatrix X d)

/-- **Erratum 5 evaluation**: the integral obtained from the negative-sign derivative
$d/dr(\exp(-\lambda V_0 r^k)) = -f(r)$ evaluates to $-\Gamma(1 + 1/k) / (\lambda V_0)^{1/k}$. -/
theorem appendix_printed_integral_eq {k : ℕ} (hk : 1 ≤ k) {lam V₀ : ℝ}
    (hlam : 0 < lam) (hV₀ : 0 < V₀) :
    ∫ r in Set.Ioi (0 : ℝ), r * (-appendixPdf k lam V₀ r) =
      -(Real.Gamma (1 + 1 / (k : ℝ)) / (lam * V₀) ^ (1 / (k : ℝ))) := by
  have hfn : (fun r : ℝ ↦ r * (-appendixPdf k lam V₀ r)) =
      fun r : ℝ ↦ -(r * appendixPdf k lam V₀ r) := by
    ext r
    ring
  rw [hfn, MeasureTheory.integral_neg, integral_appendix_expected_radius hk hlam hV₀]

/-- **Erratum 5 counterexample**: the printed negative-sign integral in the Appendix
(`main.tex`, line 558) is strictly negative for all `1 ≤ k`, `0 < lam`, and `0 < V₀`. -/
theorem appendix_printed_integral_neg {k : ℕ} (hk : 1 ≤ k) {lam V₀ : ℝ}
    (hlam : 0 < lam) (hV₀ : 0 < V₀) :
    ∫ r in Set.Ioi (0 : ℝ), r * (-appendixPdf k lam V₀ r) < 0 := by
  rw [appendix_printed_integral_eq hk hlam hV₀]
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hGamma : 0 < Real.Gamma (1 + 1 / (k : ℝ)) := Real.Gamma_pos_of_pos (by positivity)
  have hden : 0 < (lam * V₀) ^ (1 / (k : ℝ)) := Real.rpow_pos_of_pos (mul_pos hlam hV₀) _
  exact neg_neg_of_pos (div_pos hGamma hden)

end Papers.arxiv_2411_12082
