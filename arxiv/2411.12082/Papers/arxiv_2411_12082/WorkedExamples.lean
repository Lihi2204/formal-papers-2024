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

/-!
# Worked Examples (`Ex0`–`Ex6`) (`arXiv:2411.12082v1`)

This module formalizes worked examples `Ex0`–`Ex6` (distance matrices, nearest-neighbor sets,
concordance, correlation, and the zero-robustness example `Ex6`) from Bryan E. Cain,
*Characteristics of Distance Matrices, A Second Look* (`arXiv:2411.12082v1`,
`main.tex`), together with the counterexample and repair for the
`Ex5` row-5 typographical discrepancy recorded in `README.md#formalization-notes`.

## Main declarations

* `Papers.«arxiv-2411.12082».ex0_distanceMatrix`, `Papers.«arxiv-2411.12082».ex0_cord`,
  `Papers.«arxiv-2411.12082».ex0_not_isCorrDefined`: `Ex0` ($n = 1$).
* `Papers.«arxiv-2411.12082».ex1_distanceMatrix_apply`,
  `Papers.«arxiv-2411.12082».ex1_nearSet_zero`,
  `Papers.«arxiv-2411.12082».ex1_nearSet_one`, `Papers.«arxiv-2411.12082».ex1_cord`,
  `Papers.«arxiv-2411.12082».ex1_corr_of_rows_eq`,
  `Papers.«arxiv-2411.12082».ex1_corr_of_rows_ne`: `Ex1` ($n = 2$).
* `Papers.«arxiv-2411.12082».ex2_distanceMatrix_apply`, `Papers.«arxiv-2411.12082».ex2_cord`,
  `Papers.«arxiv-2411.12082».ex2_corr`,
  `Papers.«arxiv-2411.12082».ex2_corr_const_nonzero_counterexample`: `Ex2` ($k = 1$).
* `Papers.«arxiv-2411.12082».rankOneMatrix`,
  `Papers.«arxiv-2411.12082».ex3_distanceMatrix_apply`,
  `Papers.«arxiv-2411.12082».ex3_three_nearSet`, `Papers.«arxiv-2411.12082».ex3'_corr`,
  `Papers.«arxiv-2411.12082».ex3'_corr_const_a_counterexample`:
  `Ex3` and `Ex3'` ($X = a w$).
* `Papers.«arxiv-2411.12082».ex4Matrix`, `Papers.«arxiv-2411.12082».ex4_distanceMatrix_two`,
  `Papers.«arxiv-2411.12082».ex4_nearSet`, `Papers.«arxiv-2411.12082».ex4SubMatrix`,
  `Papers.«arxiv-2411.12082».ex4SubMatrix_cord`: `Ex4` and $\mathrm{CORD}(N_1, N_2, Y) = 1/3$.
* `Papers.«arxiv-2411.12082».ex5LiteralMatrix`, `Papers.«arxiv-2411.12082».ex5RepairedMatrix`,
  `Papers.«arxiv-2411.12082».ex5Literal_counterexample`,
  `Papers.«arxiv-2411.12082».ex5Repaired_distanceMatrix_apply`,
  `Papers.«arxiv-2411.12082».ex5Repaired_nearSet`: `Ex5` typo disproof, repair, and NNs.
* `Papers.«arxiv-2411.12082».ex6X`, `Papers.«arxiv-2411.12082».ex6X'`,
  `Papers.«arxiv-2411.12082».ex6_robPlus_eq_zero`: `Ex6` ($\mathrm{ROB}^+(N_p, X, X') = 0$).

## Source correspondence

Corresponds to `arXiv:2411.12082v1` (`main.tex`, lines 109–130,
164–172, 217–245, 349–366, 429–436).

## Formalization notes

See `README.md` (`## Formalization Notes`, including `Ex5` row-5 coordinates and `Ex2`/`Ex3'`
non-constancy conditions).
-/

public section

open scoped ENNReal Matrix

namespace Papers.arxiv_2411_12082

/-! ### Private vector, matrix, and nearest-neighbor helpers -/

private def vec2 (a b : ℝ) : Fin 2 → ℝ := ![a, b]

private lemma vec2_sub (a₁ b₁ a₂ b₂ : ℝ) :
    vec2 a₁ b₁ - vec2 a₂ b₂ = vec2 (a₁ - a₂) (b₁ - b₂) := by
  ext j
  fin_cases j <;> rfl

private lemma lpRowNorm_two_vec2 (a b : ℝ) :
    lpRowNorm 2 (vec2 a b) = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [lpRowNorm_two_apply, Fin.sum_univ_two]
  rfl

private lemma lpRowNorm_one_vec2 (a b : ℝ) :
    lpRowNorm 1 (vec2 a b) = |a| + |b| := by
  rw [lpRowNorm_one_apply, Fin.sum_univ_two]
  rfl

private lemma lpRowNorm_top_vec2 (a b : ℝ) :
    lpRowNorm ⊤ (vec2 a b) = max |a| |b| := by
  rw [lpRowNorm_top_eq_max' (by decide : 0 < 2)]
  have himg :
      (Finset.univ.image (fun i : Fin 2 ↦ |vec2 a b i|)) = {|a|, |b|} := by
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

private def matFromRows3 {m : ℕ} (r0 r1 r2 : Fin m → ℝ) : Matrix (Fin 3) (Fin m) ℝ :=
  Matrix.of ![r0, r1, r2]

private def matFromRows4 {m : ℕ} (r0 r1 r2 r3 : Fin m → ℝ) : Matrix (Fin 4) (Fin m) ℝ :=
  Matrix.of ![r0, r1, r2, r3]

private def matFromRows5 {m : ℕ} (r0 r1 r2 r3 r4 : Fin m → ℝ) : Matrix (Fin 5) (Fin m) ℝ :=
  Matrix.of ![r0, r1, r2, r3, r4]

private lemma nearSet_eq_singleton {F : RowFunctional} {n k : ℕ}
    {X : Matrix (Fin n) (Fin k) ℝ} {i j₀ : Fin n} (hij₀ : j₀ ≠ i)
    (hmin : ∀ m : Fin n, m ≠ i → distanceMatrix F X i j₀ ≤ distanceMatrix F X i m)
    (huniq : ∀ j : Fin n, j ≠ i → j ≠ j₀ → distanceMatrix F X i j₀ < distanceMatrix F X i j) :
    nearSet F X i = {j₀} := by
  ext j
  rw [Finset.mem_singleton, mem_nearSet_iff]
  refine ⟨fun ⟨hji, hj⟩ ↦ by_contra fun hne ↦ (huniq j hji hne).not_ge (hj j₀ hij₀), ?_⟩
  rintro rfl
  exact ⟨hij₀, hmin⟩

private lemma nearSet_fin3_eq_pair {F : RowFunctional} {k : ℕ}
    {X : Matrix (Fin 3) (Fin k) ℝ} {i j₁ j₂ : Fin 3}
    (hj₁ : j₁ ≠ i) (hj₂ : j₂ ≠ i) (_h12 : j₁ ≠ j₂)
    (heq : distanceMatrix F X i j₁ = distanceMatrix F X i j₂) :
    nearSet F X i = {j₁, j₂} := by
  have hall : ∀ m : Fin 3, m ≠ i → m = j₁ ∨ m = j₂ := by
    intro m hm
    fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;> fin_cases m <;> simp_all
  ext j
  rw [Finset.mem_insert, Finset.mem_singleton, mem_nearSet_iff]
  refine ⟨fun ⟨hji, _⟩ ↦ hall j hji, ?_⟩
  rintro (rfl | rfl)
  · refine ⟨hj₁, fun m hm ↦ ?_⟩
    rcases hall m hm with rfl | rfl
    · exact le_rfl
    · exact heq.le
  · refine ⟨hj₂, fun m hm ↦ ?_⟩
    rcases hall m hm with rfl | rfl
    · exact heq.ge
    · exact le_rfl

private lemma sqrt3_bounds : (1.7 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 1.8 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor <;> nlinarith [Real.sqrt_nonneg 3]

/-! ### `Ex0`, `Ex1`, `Ex2`, `Ex3`, and `Ex3'` -/

/-- `Ex0` ($n = 1$): for any row functional vanishing at `0`, `distanceMatrix F X = 0`. -/
theorem ex0_distanceMatrix (F : RowFunctional) (h0 : ∀ k, F (0 : Fin k → ℝ) = 0) {k : ℕ}
    (X : Matrix (Fin 1) (Fin k) ℝ) :
    distanceMatrix F X = 0 := by
  ext i j
  fin_cases i
  fin_cases j
  simp [distanceMatrix_apply, h0]

/-- `Ex0` ($n = 1$): concordance between any two row functionals on a `1 × k` matrix is `1`. -/
theorem ex0_cord (F₁ F₂ : RowFunctional) {k : ℕ} (X : Matrix (Fin 1) (Fin k) ℝ) :
    cord F₁ F₂ X = 1 := by
  rw [cord_def]
  have hall :
      (Finset.univ.filter fun i : Fin 1 ↦ nearSet F₁ X i = nearSet F₂ X i) = Finset.univ := by
    ext i
    fin_cases i
    simp [nearSet_eq_empty_of_le_one F₁ le_rfl X 0, nearSet_eq_empty_of_le_one F₂ le_rfl X 0]
  rw [hall]
  simp

/-- `Ex0` ($n = 1$): for any row norm `N`, `distanceMatrix N X` has variance `0` and correlation
`distMatrixCorr F₁ N X` is undefined. -/
theorem ex0_not_isCorrDefined (F₁ N : RowFunctional) [IsRowNorm N] {k : ℕ}
    (X : Matrix (Fin 1) (Fin k) ℝ) :
    distMatrixVar (distanceMatrix N X) = 0 ∧ ¬ IsCorrDefined F₁ N X := by
  have hvar : distMatrixVar (distanceMatrix N X) = 0 := by
    rw [distMatrixVar_def, distMatrixCov_eq_exp_hadamard_sub]
    have hd : distanceMatrix N X = 0 := ex0_distanceMatrix N IsRowNorm.apply_zero X
    simp [hd, distMatrixExp_def]
  exact ⟨hvar, fun h ↦ (isCorrDefined_iff.mp h).2.ne' hvar⟩

/-- `Ex1` ($n = 2$): for any row norm `N`, `distanceMatrix N X` has diagonal `0` and off-diagonal
entries `N (X 1 - X 0)`. -/
theorem ex1_distanceMatrix_apply (N : RowFunctional) [IsRowNorm N] {k : ℕ}
    (X : Matrix (Fin 2) (Fin k) ℝ) (i j : Fin 2) :
    distanceMatrix N X i j = if i = j then 0 else N (X 1 - X 0) := by
  fin_cases i <;> fin_cases j <;>
    simp [distanceMatrix_apply, apply_sub_comm N (X 0) (X 1)]

/-- `Ex1` ($n = 2$): row `1` is the unique nearest neighbor of row `0`. -/
theorem ex1_nearSet_zero (F : RowFunctional) {k : ℕ} (X : Matrix (Fin 2) (Fin k) ℝ) :
    nearSet F X 0 = {1} := by
  refine nearSet_eq_singleton (by decide) (fun m hm ↦ ?_) (fun j hj h1 ↦ ?_)
  · fin_cases m
    · exact absurd rfl hm
    · exact le_rfl
  · fin_cases j
    · exact absurd rfl hj
    · exact absurd rfl h1

/-- `Ex1` ($n = 2$): row `0` is the unique nearest neighbor of row `1`. -/
theorem ex1_nearSet_one (F : RowFunctional) {k : ℕ} (X : Matrix (Fin 2) (Fin k) ℝ) :
    nearSet F X 1 = {0} := by
  refine nearSet_eq_singleton (by decide) (fun m hm ↦ ?_) (fun j hj h0 ↦ ?_)
  · fin_cases m
    · exact le_rfl
    · exact absurd rfl hm
  · fin_cases j
    · exact absurd rfl h0
    · exact absurd rfl hj

/-- `Ex1` ($n = 2$): concordance between any two row functionals on a `2 × k` matrix is `1`. -/
theorem ex1_cord (F₁ F₂ : RowFunctional) {k : ℕ} (X : Matrix (Fin 2) (Fin k) ℝ) :
    cord F₁ F₂ X = 1 := by
  rw [cord_def]
  have hall :
      (Finset.univ.filter fun i : Fin 2 ↦ nearSet F₁ X i = nearSet F₂ X i) = Finset.univ := by
    ext i
    fin_cases i <;> simp [ex1_nearSet_zero, ex1_nearSet_one]
  rw [hall]
  simp

/-- `Ex1` ($n = 2$, equal rows): when `X 0 = X 1`, `distanceMatrix N X` has variance `0` and
correlation is undefined. -/
theorem ex1_corr_of_rows_eq (F₁ N : RowFunctional) [IsRowNorm N] {k : ℕ}
    {X : Matrix (Fin 2) (Fin k) ℝ} (hrow : X 0 = X 1) :
    distMatrixVar (distanceMatrix N X) = 0 ∧ ¬ IsCorrDefined F₁ N X := by
  have hd : distanceMatrix N X = 0 := by
    ext i j
    rw [ex1_distanceMatrix_apply N X i j, Matrix.zero_apply]
    split_ifs
    · rfl
    · rw [hrow, sub_self, apply_zero' N]
  have hvar : distMatrixVar (distanceMatrix N X) = 0 := by
    rw [distMatrixVar_def, distMatrixCov_eq_exp_hadamard_sub]
    simp [hd, distMatrixExp_def]
  exact ⟨hvar, fun h ↦ (isCorrDefined_iff.mp h).2.ne' hvar⟩

/-- `Ex1` ($n = 2$, distinct rows): when `X 0 ≠ X 1`, `IsCorrDefined M N X` holds and
`distMatrixCorr M N X = 1` for any two row norms `M, N`. -/
theorem ex1_corr_of_rows_ne (M N : RowFunctional) [IsRowNorm M] [IsRowNorm N] {k : ℕ}
    {X : Matrix (Fin 2) (Fin k) ℝ} (hrow : X 0 ≠ X 1) :
    IsCorrDefined M N X ∧ distMatrixCorr M N X = 1 := by
  have hw : X 1 - X 0 ≠ 0 := sub_ne_zero.mpr hrow.symm
  have ha : 0 < M (X 1 - X 0) := IsRowNorm.pos_of_ne_zero (N := M) hw
  have hb : 0 < N (X 1 - X 0) := IsRowNorm.pos_of_ne_zero (N := N) hw
  have hsmul : distanceMatrix N X = (N (X 1 - X 0) / M (X 1 - X 0)) • distanceMatrix M X := by
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul, ex1_distanceMatrix_apply N X i j,
      ex1_distanceMatrix_apply M X i j]
    split_ifs
    · simp
    · field_simp [ha.ne']
  have hvar : 0 < distMatrixVar (distanceMatrix M X) := by
    refine (distMatrixVar_pos_iff (by decide) (distanceMatrix M X)).mpr ⟨0, 0, ?_⟩
    rw [ex1_distanceMatrix_apply M X 0 0]
    simp only [↓reduceIte]
    have hexp : distMatrixExp (distanceMatrix M X) = M (X 1 - X 0) / 2 := by
      rw [distMatrixExp_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [ex1_distanceMatrix_apply M X, ↓reduceIte, Fin.zero_ne_one,
        (by decide : (1 : Fin 2) ≠ 0)]
      ring
    rw [hexp]
    linarith
  exact distMatrixCorr_eq_one_of_smul (div_pos hb ha) hsmul hvar

/-- `Ex2` ($k = 1$): for any unit-normalized row norm `N` and `X : Matrix (Fin n) (Fin 1) ℝ`,
`distanceMatrix N X i j = |X j 0 - X i 0|`. -/
theorem ex2_distanceMatrix_apply (N : RowFunctional) [IsRowNorm N] [IsUnitNormalized N] {n : ℕ}
    (X : Matrix (Fin n) (Fin 1) ℝ) (i j : Fin n) :
    distanceMatrix N X i j = |X j 0 - X i 0| := by
  rw [distanceMatrix_apply, apply_fin_one N (X j - X i), Pi.sub_apply]

/-- `Ex2` ($k = 1$): concordance between any two unit-normalized row norms on an `n × 1` matrix
(`1 ≤ n`) is `1`. -/
theorem ex2_cord (M N : RowFunctional) [IsRowNorm M] [IsUnitNormalized M] [IsRowNorm N]
    [IsUnitNormalized N] {n : ℕ} (hn : 1 ≤ n) (X : Matrix (Fin n) (Fin 1) ℝ) :
    cord M N X = 1 := by
  have hd : distanceMatrix M X = distanceMatrix N X := by
    ext i j
    rw [ex2_distanceMatrix_apply M X i j, ex2_distanceMatrix_apply N X i j]
  rw [cord_def]
  have hall :
      (Finset.univ.filter fun i : Fin n ↦ nearSet M X i = nearSet N X i) = Finset.univ := by
    ext i
    simp [nearSet_congr_distanceMatrix hd i]
  rw [hall, Finset.card_univ, Fintype.card_fin]
  exact div_self (Nat.cast_ne_zero.mpr (by omega))

/-- `Ex2` ($k = 1$): for any `X : Matrix (Fin n) (Fin 1) ℝ` with at least two distinct entries
and any two unit-normalized row norms `M, N`, `IsCorrDefined M N X` holds and
`distMatrixCorr M N X = 1`. -/
theorem ex2_corr (M N : RowFunctional) [IsRowNorm M] [IsUnitNormalized M] [IsRowNorm N]
    [IsUnitNormalized N] {n : ℕ} (X : Matrix (Fin n) (Fin 1) ℝ)
    (hne : ∃ i j : Fin n, X i 0 ≠ X j 0) :
    IsCorrDefined M N X ∧ distMatrixCorr M N X = 1 := by
  obtain ⟨i₀, j₀, hij⟩ := hne
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt (Fin.pos i₀)
  have hd : distanceMatrix N X = (1 : ℝ) • distanceMatrix M X := by
    rw [one_smul]
    ext i j
    rw [ex2_distanceMatrix_apply N X i j, ex2_distanceMatrix_apply M X i j]
  have hvar : 0 < distMatrixVar (distanceMatrix M X) := by
    refine (distMatrixVar_pos_iff hn1 (distanceMatrix M X)).mpr ?_
    by_cases h0 : distMatrixExp (distanceMatrix M X) = 0
    · refine ⟨i₀, j₀, ?_⟩
      rw [h0, ex2_distanceMatrix_apply M X i₀ j₀]
      exact abs_ne_zero.mpr (sub_ne_zero.mpr hij.symm)
    · refine ⟨i₀, i₀, ?_⟩
      rw [distanceMatrix_diag M X i₀]
      exact Ne.symm h0
  exact distMatrixCorr_eq_one_of_smul zero_lt_one hd hvar

/-- **Erratum counterexample** for `Ex2` correlation (`main.tex`, line 433): assuming only
`X ≠ 0` is insufficient for `IsCorrDefined`, as witnessed by the nonzero constant $2 \times 1$
column `X = ![![1], ![1]]`, for which `distanceMatrix M X = 0` and `¬ IsCorrDefined M N X`. -/
theorem ex2_corr_const_nonzero_counterexample (M N : RowFunctional) [IsRowNorm M] :
    let X : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![1]]
    X ≠ 0 ∧ distMatrixVar (distanceMatrix M X) = 0 ∧ ¬ IsCorrDefined M N X := by
  intro X
  have hne : X ≠ 0 := fun h ↦ by
    have : X 0 0 = (0 : Matrix (Fin 2) (Fin 1) ℝ) 0 0 := congrFun (congrFun h 0) 0
    norm_num [X] at this
  have hd : distanceMatrix M X = 0 := by
    ext i j
    rw [distanceMatrix_apply, Matrix.zero_apply]
    have hrow : X j - X i = 0 := by
      ext l
      fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [X]
    rw [hrow, apply_zero' M]
  have hvar : distMatrixVar (distanceMatrix M X) = 0 := by
    rw [distMatrixVar_def, distMatrixCov_eq_exp_hadamard_sub]
    simp [hd, distMatrixExp_def]
  exact ⟨hne, hvar, fun h ↦ (isCorrDefined_iff.mp h).1.ne' hvar⟩

/-- Rank-one outer-product matrix $X = a w$ with $(i, l)$-entry $a_i w_l$. -/
def rankOneMatrix {n k : ℕ} (a : Fin n → ℝ) (w : Fin k → ℝ) : Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun i l ↦ a i * w l

/-- Unfolding lemma for `rankOneMatrix`. -/
theorem rankOneMatrix_def {n k : ℕ} (a : Fin n → ℝ) (w : Fin k → ℝ) :
    rankOneMatrix a w = Matrix.of fun i l ↦ a i * w l := by
  rfl

/-- Entrywise evaluation of `rankOneMatrix a w`. -/
@[simp, grind =]
theorem rankOneMatrix_apply {n k : ℕ} (a : Fin n → ℝ) (w : Fin k → ℝ) (i : Fin n) (l : Fin k) :
    rankOneMatrix a w i l = a i * w l := by
  rfl

/-- `Ex3`: for `X = rankOneMatrix a w`, `distanceMatrix N X i j = N w * |a j - a i|`. -/
theorem ex3_distanceMatrix_apply (N : RowFunctional) [IsRowNorm N] {n k : ℕ} (a : Fin n → ℝ)
    (w : Fin k → ℝ) (i j : Fin n) :
    distanceMatrix N (rankOneMatrix a w) i j = N w * |a j - a i| := by
  rw [distanceMatrix_apply]
  have hrow : rankOneMatrix a w j - rankOneMatrix a w i = (a j - a i) • w := by
    ext l
    simp [sub_mul]
  rw [hrow, IsRowNorm.map_smul (N := N), mul_comm]

/-- `Ex3` ($n = 3$, $a = [1, 3, 4]$): when `0 < N w`, row `1` is the unique nearest neighbor of
row `0`, while rows `1` and `2` are each other's unique nearest neighbors. -/
theorem ex3_three_nearSet (N : RowFunctional) [IsRowNorm N] {k : ℕ} {w : Fin k → ℝ}
    (hw : 0 < N w) :
    let a : Fin 3 → ℝ := ![1, 3, 4]
    nearSet N (rankOneMatrix a w) 0 = {1} ∧
      nearSet N (rankOneMatrix a w) 1 = {2} ∧
      nearSet N (rankOneMatrix a w) 2 = {1} := by
  intro a
  have hd : ∀ i j : Fin 3,
      distanceMatrix N (rankOneMatrix a w) i j = N w * |a j - a i| :=
    ex3_distanceMatrix_apply N a w
  have ha01 : |a 1 - a 0| = 2 := by simp [a]; norm_num
  have ha02 : |a 2 - a 0| = 3 := by simp [a]; norm_num
  have ha12 : |a 2 - a 1| = 1 := by simp [a]; norm_num
  have ha10 : |a 0 - a 1| = 2 := by simp [a]; norm_num
  have ha21 : |a 1 - a 2| = 1 := by simp [a]; norm_num
  have ha20 : |a 0 - a 2| = 3 := by simp [a]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · refine nearSet_eq_singleton (by decide) (fun m hm ↦ ?_) (fun j hj h1 ↦ ?_)
    · fin_cases m
      · exact absurd rfl hm
      · exact le_rfl
      · change distanceMatrix N (rankOneMatrix a w) 0 1 ≤
            distanceMatrix N (rankOneMatrix a w) 0 2
        rw [hd 0 1, hd 0 2, ha01, ha02]; nlinarith
    · fin_cases j
      · exact absurd rfl hj
      · exact absurd rfl h1
      · change distanceMatrix N (rankOneMatrix a w) 0 1 <
            distanceMatrix N (rankOneMatrix a w) 0 2
        rw [hd 0 1, hd 0 2, ha01, ha02]; nlinarith
  · refine nearSet_eq_singleton (by decide) (fun m hm ↦ ?_) (fun j hj h2 ↦ ?_)
    · fin_cases m
      · change distanceMatrix N (rankOneMatrix a w) 1 2 ≤
            distanceMatrix N (rankOneMatrix a w) 1 0
        rw [hd 1 2, hd 1 0, ha12, ha10]; nlinarith
      · exact absurd rfl hm
      · exact le_rfl
    · fin_cases j
      · change distanceMatrix N (rankOneMatrix a w) 1 2 <
            distanceMatrix N (rankOneMatrix a w) 1 0
        rw [hd 1 2, hd 1 0, ha12, ha10]; nlinarith
      · exact absurd rfl hj
      · exact absurd rfl h2
  · refine nearSet_eq_singleton (by decide) (fun m hm ↦ ?_) (fun j hj h1 ↦ ?_)
    · fin_cases m
      · change distanceMatrix N (rankOneMatrix a w) 2 1 ≤
            distanceMatrix N (rankOneMatrix a w) 2 0
        rw [hd 2 1, hd 2 0, ha21, ha20]; nlinarith
      · exact le_rfl
      · exact absurd rfl hm
    · fin_cases j
      · change distanceMatrix N (rankOneMatrix a w) 2 1 <
            distanceMatrix N (rankOneMatrix a w) 2 0
        rw [hd 2 1, hd 2 0, ha21, ha20]; nlinarith
      · exact absurd rfl h1
      · exact absurd rfl hj

/-- `Ex3'`: for `X = rankOneMatrix a w` with `w ≠ 0` and non-constant `a`,
`IsCorrDefined M N X` holds and `distMatrixCorr M N X = 1` for any row norms `M, N`. -/
theorem ex3'_corr (M N : RowFunctional) [IsRowNorm M] [IsRowNorm N] {n k : ℕ}
    (a : Fin n → ℝ) {w : Fin k → ℝ} (hw : w ≠ 0) (ha : ∃ i j : Fin n, a i ≠ a j) :
    IsCorrDefined M N (rankOneMatrix a w) ∧ distMatrixCorr M N (rankOneMatrix a w) = 1 := by
  obtain ⟨i₀, j₀, hij⟩ := ha
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt (Fin.pos i₀)
  have hMw : 0 < M w := IsRowNorm.pos_of_ne_zero (N := M) hw
  have hNw : 0 < N w := IsRowNorm.pos_of_ne_zero (N := N) hw
  have hsmul :
      distanceMatrix N (rankOneMatrix a w) =
        (N w / M w) • distanceMatrix M (rankOneMatrix a w) := by
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul, ex3_distanceMatrix_apply N a w i j,
      ex3_distanceMatrix_apply M a w i j]
    field_simp [hMw.ne']
  have hvar : 0 < distMatrixVar (distanceMatrix M (rankOneMatrix a w)) := by
    refine (distMatrixVar_pos_iff hn1 (distanceMatrix M (rankOneMatrix a w))).mpr ?_
    by_cases h0 : distMatrixExp (distanceMatrix M (rankOneMatrix a w)) = 0
    · refine ⟨i₀, j₀, ?_⟩
      rw [h0, ex3_distanceMatrix_apply M a w i₀ j₀]
      exact mul_ne_zero hMw.ne' (abs_ne_zero.mpr (sub_ne_zero.mpr hij.symm))
    · refine ⟨i₀, i₀, ?_⟩
      rw [distanceMatrix_diag M (rankOneMatrix a w) i₀]
      exact Ne.symm h0
  exact distMatrixCorr_eq_one_of_smul (div_pos hNw hMw) hsmul hvar

/-- **Erratum counterexample** for `Ex3'` correlation (`main.tex`, line 435): assuming only
`w ≠ 0` is insufficient for `IsCorrDefined`, as witnessed by `a = ![1, 1]` and `w = ![1]`, where
`w ≠ 0` yet `distanceMatrix M (rankOneMatrix a w) = 0` and
`¬ IsCorrDefined M N (rankOneMatrix a w)`. -/
theorem ex3'_corr_const_a_counterexample (M N : RowFunctional) [IsRowNorm M] :
    let a : Fin 2 → ℝ := ![1, 1]
    let w : Fin 1 → ℝ := ![1]
    w ≠ 0 ∧ distMatrixVar (distanceMatrix M (rankOneMatrix a w)) = 0 ∧
      ¬ IsCorrDefined M N (rankOneMatrix a w) := by
  intro a w
  have hw : w ≠ 0 := fun h ↦ by
    have : w 0 = 0 := congrFun h 0
    norm_num [w] at this
  have hd : distanceMatrix M (rankOneMatrix a w) = 0 := by
    ext i j
    rw [ex3_distanceMatrix_apply M a w i j, Matrix.zero_apply]
    have haeq : a j - a i = 0 := by fin_cases i <;> fin_cases j <;> simp [a]
    rw [haeq, abs_zero, mul_zero]
  have hvar : distMatrixVar (distanceMatrix M (rankOneMatrix a w)) = 0 := by
    rw [distMatrixVar_def, distMatrixCov_eq_exp_hadamard_sub]
    simp [hd, distMatrixExp_def]
  exact ⟨hw, hvar, fun h ↦ (isCorrDefined_iff.mp h).1.ne' hvar⟩

/-! ### `Ex4`, `Ex5` (Erratum 1), and `Ex6` -/

/-- The $4 \times 2$ matrix in `Ex4` whose rows are the origin and the vertices of an equilateral
triangle of radius `2`. -/
noncomputable def ex4Matrix : Matrix (Fin 4) (Fin 2) ℝ :=
  matFromRows4 (vec2 0 0) (vec2 2 0) (vec2 (-1) (Real.sqrt 3)) (vec2 (-1) (-Real.sqrt 3))

private lemma ex4Matrix_row (i : Fin 4) :
    ex4Matrix i =
      ![vec2 0 0, vec2 2 0, vec2 (-1) (Real.sqrt 3), vec2 (-1) (-Real.sqrt 3)] i :=
  rfl

private lemma dist2_ex4_01 : distanceMatrix (lpRowNorm 2) ex4Matrix 0 1 = 2 := by
  rw [distanceMatrix_apply, ex4Matrix_row, ex4Matrix_row]
  dsimp
  rw [vec2_sub, lpRowNorm_two_vec2]
  rw [show (2 - 0 : ℝ) ^ 2 + (0 - 0) ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma dist2_ex4_02 : distanceMatrix (lpRowNorm 2) ex4Matrix 0 2 = 2 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [distanceMatrix_apply, ex4Matrix_row, ex4Matrix_row]
  dsimp
  rw [vec2_sub, lpRowNorm_two_vec2]
  rw [show (-1 - 0 : ℝ) ^ 2 + (Real.sqrt 3 - 0) ^ 2 = 1 + Real.sqrt 3 ^ 2 by ring, hsq3,
    show (1 : ℝ) + 3 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma dist2_ex4_03 : distanceMatrix (lpRowNorm 2) ex4Matrix 0 3 = 2 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [distanceMatrix_apply, ex4Matrix_row, ex4Matrix_row]
  dsimp
  rw [vec2_sub, lpRowNorm_two_vec2]
  rw [show (-1 - 0 : ℝ) ^ 2 + (-Real.sqrt 3 - 0) ^ 2 = 1 + Real.sqrt 3 ^ 2 by ring, hsq3,
    show (1 : ℝ) + 3 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma sqrt_twelve_eq : Real.sqrt 12 = 2 * Real.sqrt 3 := by
  rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]

private lemma dist2_ex4_12 : distanceMatrix (lpRowNorm 2) ex4Matrix 1 2 = 2 * Real.sqrt 3 := by
  rw [distanceMatrix_apply, ex4Matrix_row, ex4Matrix_row]
  dsimp
  rw [vec2_sub, lpRowNorm_two_vec2]
  rw [show (-1 - 2 : ℝ) ^ 2 + (Real.sqrt 3 - 0) ^ 2 = 9 + Real.sqrt 3 ^ 2 by ring,
    Real.sq_sqrt (by norm_num), show (9 : ℝ) + 3 = 12 by norm_num, sqrt_twelve_eq]

private lemma dist2_ex4_13 : distanceMatrix (lpRowNorm 2) ex4Matrix 1 3 = 2 * Real.sqrt 3 := by
  rw [distanceMatrix_apply, ex4Matrix_row, ex4Matrix_row]
  dsimp
  rw [vec2_sub, lpRowNorm_two_vec2]
  rw [show (-1 - 2 : ℝ) ^ 2 + (-Real.sqrt 3 - 0) ^ 2 = 9 + Real.sqrt 3 ^ 2 by ring,
    Real.sq_sqrt (by norm_num), show (9 : ℝ) + 3 = 12 by norm_num, sqrt_twelve_eq]

private lemma dist2_ex4_23 : distanceMatrix (lpRowNorm 2) ex4Matrix 2 3 = 2 * Real.sqrt 3 := by
  rw [distanceMatrix_apply, ex4Matrix_row, ex4Matrix_row]
  dsimp
  rw [vec2_sub, lpRowNorm_two_vec2]
  rw [show (-1 - -1 : ℝ) ^ 2 + (-Real.sqrt 3 - Real.sqrt 3) ^ 2 = 4 * Real.sqrt 3 ^ 2 by ring,
    Real.sq_sqrt (by norm_num), show (4 : ℝ) * 3 = 12 by norm_num, sqrt_twelve_eq]

/-- Entrywise evaluation of `distanceMatrix (lpRowNorm 2) ex4Matrix`. -/
theorem ex4_distanceMatrix_two (i j : Fin 4) :
    distanceMatrix (lpRowNorm 2) ex4Matrix i j =
      if i = j then 0 else if i = 0 ∨ j = 0 then 2 else 2 * Real.sqrt 3 := by
  have hc : ∀ a b : Fin 4,
      distanceMatrix (lpRowNorm 2) ex4Matrix a b =
        distanceMatrix (lpRowNorm 2) ex4Matrix b a :=
    distanceMatrix_comm (lpRowNorm 2) ex4Matrix
  fin_cases i <;> fin_cases j
  · exact distanceMatrix_diag (lpRowNorm 2) ex4Matrix 0
  · exact dist2_ex4_01
  · exact dist2_ex4_02
  · exact dist2_ex4_03
  · exact (hc 1 0).trans dist2_ex4_01
  · exact distanceMatrix_diag (lpRowNorm 2) ex4Matrix 1
  · exact dist2_ex4_12
  · exact dist2_ex4_13
  · exact (hc 2 0).trans dist2_ex4_02
  · exact (hc 2 1).trans dist2_ex4_12
  · exact distanceMatrix_diag (lpRowNorm 2) ex4Matrix 2
  · exact dist2_ex4_23
  · exact (hc 3 0).trans dist2_ex4_03
  · exact (hc 3 1).trans dist2_ex4_13
  · exact (hc 3 2).trans dist2_ex4_23
  · exact distanceMatrix_diag (lpRowNorm 2) ex4Matrix 3

/-- Nearest-neighbor sets for `Ex4` under the Euclidean norm `lpRowNorm 2`. -/
theorem ex4_nearSet :
    nearSet (lpRowNorm 2) ex4Matrix 0 = {1, 2, 3} ∧
      nearSet (lpRowNorm 2) ex4Matrix 1 = {0} ∧
      nearSet (lpRowNorm 2) ex4Matrix 2 = {0} ∧
      nearSet (lpRowNorm 2) ex4Matrix 3 = {0} := by
  obtain ⟨hs3, _⟩ := sqrt3_bounds
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext j
    rw [mem_nearSet_iff]
    fin_cases j
    · simp
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨by decide, fun m hm ↦ ?_⟩⟩
      fin_cases m
      · exact absurd rfl hm
      · exact le_rfl
      · change distanceMatrix (lpRowNorm 2) ex4Matrix 0 1 ≤
            distanceMatrix (lpRowNorm 2) ex4Matrix 0 2
        rw [ex4_distanceMatrix_two 0 1, ex4_distanceMatrix_two 0 2]; simp
      · change distanceMatrix (lpRowNorm 2) ex4Matrix 0 1 ≤
            distanceMatrix (lpRowNorm 2) ex4Matrix 0 3
        rw [ex4_distanceMatrix_two 0 1, ex4_distanceMatrix_two 0 3]; simp
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦ ⟨by decide, fun m hm ↦ ?_⟩⟩
      fin_cases m
      · exact absurd rfl hm
      · change distanceMatrix (lpRowNorm 2) ex4Matrix 0 2 ≤
            distanceMatrix (lpRowNorm 2) ex4Matrix 0 1
        rw [ex4_distanceMatrix_two 0 2, ex4_distanceMatrix_two 0 1]; simp
      · exact le_rfl
      · change distanceMatrix (lpRowNorm 2) ex4Matrix 0 2 ≤
            distanceMatrix (lpRowNorm 2) ex4Matrix 0 3
        rw [ex4_distanceMatrix_two 0 2, ex4_distanceMatrix_two 0 3]; simp
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun _ ↦ Or.inr (Or.inr rfl), fun _ ↦ ⟨by decide, fun m hm ↦ ?_⟩⟩
      fin_cases m
      · exact absurd rfl hm
      · change distanceMatrix (lpRowNorm 2) ex4Matrix 0 3 ≤
            distanceMatrix (lpRowNorm 2) ex4Matrix 0 1
        rw [ex4_distanceMatrix_two 0 3, ex4_distanceMatrix_two 0 1]; simp
      · change distanceMatrix (lpRowNorm 2) ex4Matrix 0 3 ≤
            distanceMatrix (lpRowNorm 2) ex4Matrix 0 2
        rw [ex4_distanceMatrix_two 0 3, ex4_distanceMatrix_two 0 2]; simp
      · exact le_rfl
  · refine nearSet_eq_singleton (by decide) (fun m hm ↦ ?_) (fun j hj h0 ↦ ?_)
    · fin_cases m
      · exact le_rfl
      · exact absurd rfl hm
      · change distanceMatrix (lpRowNorm 2) ex4Matrix 1 0 ≤
            distanceMatrix (lpRowNorm 2) ex4Matrix 1 2
        rw [ex4_distanceMatrix_two 1 0, ex4_distanceMatrix_two 1 2]; norm_num
      · change distanceMatrix (lpRowNorm 2) ex4Matrix 1 0 ≤
            distanceMatrix (lpRowNorm 2) ex4Matrix 1 3
        rw [ex4_distanceMatrix_two 1 0, ex4_distanceMatrix_two 1 3]; norm_num
    · fin_cases j
      · exact absurd rfl h0
      · exact absurd rfl hj
      · change distanceMatrix (lpRowNorm 2) ex4Matrix 1 0 <
            distanceMatrix (lpRowNorm 2) ex4Matrix 1 2
        rw [ex4_distanceMatrix_two 1 0, ex4_distanceMatrix_two 1 2]; norm_num; linarith
      · change distanceMatrix (lpRowNorm 2) ex4Matrix 1 0 <
            distanceMatrix (lpRowNorm 2) ex4Matrix 1 3
        rw [ex4_distanceMatrix_two 1 0, ex4_distanceMatrix_two 1 3]; norm_num; linarith
  · refine nearSet_eq_singleton (by decide) (fun m hm ↦ ?_) (fun j hj h0 ↦ ?_)
    · fin_cases m
      · exact le_rfl
      · change distanceMatrix (lpRowNorm 2) ex4Matrix 2 0 ≤
            distanceMatrix (lpRowNorm 2) ex4Matrix 2 1
        rw [ex4_distanceMatrix_two 2 0, ex4_distanceMatrix_two 2 1]; norm_num
      · exact absurd rfl hm
      · change distanceMatrix (lpRowNorm 2) ex4Matrix 2 0 ≤
            distanceMatrix (lpRowNorm 2) ex4Matrix 2 3
        rw [ex4_distanceMatrix_two 2 0, ex4_distanceMatrix_two 2 3]; norm_num
    · fin_cases j
      · exact absurd rfl h0
      · change distanceMatrix (lpRowNorm 2) ex4Matrix 2 0 <
            distanceMatrix (lpRowNorm 2) ex4Matrix 2 1
        rw [ex4_distanceMatrix_two 2 0, ex4_distanceMatrix_two 2 1]; norm_num; linarith
      · exact absurd rfl hj
      · change distanceMatrix (lpRowNorm 2) ex4Matrix 2 0 <
            distanceMatrix (lpRowNorm 2) ex4Matrix 2 3
        rw [ex4_distanceMatrix_two 2 0, ex4_distanceMatrix_two 2 3]; norm_num; linarith
  · refine nearSet_eq_singleton (by decide) (fun m hm ↦ ?_) (fun j hj h0 ↦ ?_)
    · fin_cases m
      · exact le_rfl
      · change distanceMatrix (lpRowNorm 2) ex4Matrix 3 0 ≤
            distanceMatrix (lpRowNorm 2) ex4Matrix 3 1
        rw [ex4_distanceMatrix_two 3 0, ex4_distanceMatrix_two 3 1]; norm_num
      · change distanceMatrix (lpRowNorm 2) ex4Matrix 3 0 ≤
            distanceMatrix (lpRowNorm 2) ex4Matrix 3 2
        rw [ex4_distanceMatrix_two 3 0, ex4_distanceMatrix_two 3 2]; norm_num
      · exact absurd rfl hm
    · fin_cases j
      · exact absurd rfl h0
      · change distanceMatrix (lpRowNorm 2) ex4Matrix 3 0 <
            distanceMatrix (lpRowNorm 2) ex4Matrix 3 1
        rw [ex4_distanceMatrix_two 3 0, ex4_distanceMatrix_two 3 1]; norm_num; linarith
      · change distanceMatrix (lpRowNorm 2) ex4Matrix 3 0 <
            distanceMatrix (lpRowNorm 2) ex4Matrix 3 2
        rw [ex4_distanceMatrix_two 3 0, ex4_distanceMatrix_two 3 2]; norm_num; linarith
      · exact absurd rfl hj

/-- The $3 \times 2$ submatrix $Y$ obtained by removing the zero first row of `ex4Matrix`
(used in Concordance `Ex4`, the Exercise example, and Correlation `Ex9`). -/
noncomputable def ex4SubMatrix : Matrix (Fin 3) (Fin 2) ℝ :=
  removeRow ex4Matrix 0

/-- Entrywise evaluation of `ex4SubMatrix`. -/
@[simp, grind =]
theorem ex4SubMatrix_apply (i : Fin 3) (l : Fin 2) :
    ex4SubMatrix i l =
      (![![2, 0], ![-1, Real.sqrt 3], ![-1, -Real.sqrt 3]] : Fin 3 → Fin 2 → ℝ) i l := by
  fin_cases i <;> fin_cases l <;>
    simp [ex4SubMatrix, removeRow_apply, ex4Matrix, matFromRows4, vec2]

private lemma ex4SubMatrix_row (i : Fin 3) :
    ex4SubMatrix i =
      ![vec2 2 0, vec2 (-1) (Real.sqrt 3), vec2 (-1) (-Real.sqrt 3)] i := by
  ext l
  fin_cases i <;> fin_cases l <;> simp [vec2]

/-- Entrywise evaluation of `distanceMatrix (lpRowNorm 1) ex4SubMatrix`. -/
theorem ex4SubMatrix_distanceMatrix_one (i j : Fin 3) :
    distanceMatrix (lpRowNorm 1) ex4SubMatrix i j =
      if i = j then 0 else if i = 0 ∨ j = 0 then 3 + Real.sqrt 3 else 2 * Real.sqrt 3 := by
  have hs3_pos : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hd01 : distanceMatrix (lpRowNorm 1) ex4SubMatrix 0 1 = 3 + Real.sqrt 3 := by
    rw [distanceMatrix_apply, ex4SubMatrix_row, ex4SubMatrix_row]
    dsimp
    rw [vec2_sub, lpRowNorm_one_vec2, show (-1 - 2 : ℝ) = -3 by norm_num,
      show (Real.sqrt 3 - 0 : ℝ) = Real.sqrt 3 by ring, abs_of_neg (by norm_num),
      abs_of_nonneg hs3_pos]
    norm_num
  have hd02 : distanceMatrix (lpRowNorm 1) ex4SubMatrix 0 2 = 3 + Real.sqrt 3 := by
    rw [distanceMatrix_apply, ex4SubMatrix_row, ex4SubMatrix_row]
    dsimp
    rw [vec2_sub, lpRowNorm_one_vec2, show (-1 - 2 : ℝ) = -3 by norm_num,
      show (-Real.sqrt 3 - 0 : ℝ) = -Real.sqrt 3 by ring, abs_of_neg (by norm_num),
      abs_neg, abs_of_nonneg hs3_pos]
    norm_num
  have hd12 : distanceMatrix (lpRowNorm 1) ex4SubMatrix 1 2 = 2 * Real.sqrt 3 := by
    rw [distanceMatrix_apply, ex4SubMatrix_row, ex4SubMatrix_row]
    dsimp
    rw [vec2_sub, lpRowNorm_one_vec2, show (-1 - -1 : ℝ) = 0 by ring,
      show (-Real.sqrt 3 - Real.sqrt 3 : ℝ) = -(2 * Real.sqrt 3) by ring, abs_zero, zero_add,
      abs_neg, abs_of_nonneg (mul_nonneg (by norm_num) hs3_pos)]
  have hc := distanceMatrix_comm (lpRowNorm 1) ex4SubMatrix
  fin_cases i <;> fin_cases j
  · exact distanceMatrix_diag (lpRowNorm 1) ex4SubMatrix 0
  · exact hd01
  · exact hd02
  · exact (hc 1 0).trans hd01
  · exact distanceMatrix_diag (lpRowNorm 1) ex4SubMatrix 1
  · exact hd12
  · exact (hc 2 0).trans hd02
  · exact (hc 2 1).trans hd12
  · exact distanceMatrix_diag (lpRowNorm 1) ex4SubMatrix 2

/-- Entrywise evaluation of `distanceMatrix (lpRowNorm 2) ex4SubMatrix`. -/
theorem ex4SubMatrix_distanceMatrix_two (i j : Fin 3) :
    distanceMatrix (lpRowNorm 2) ex4SubMatrix i j =
      if i = j then 0 else 2 * Real.sqrt 3 := by
  have heq : distanceMatrix (lpRowNorm 2) ex4SubMatrix =
      removeRowCol (distanceMatrix (lpRowNorm 2) ex4Matrix) 0 :=
    distanceMatrix_removeRow (lpRowNorm 2) ex4Matrix 0
  rw [heq, removeRowCol_apply, ex4_distanceMatrix_two]
  fin_cases i <;> fin_cases j <;> simp

/-- Concordance `Ex4`: $\mathrm{CORD}(N_1, N_2, Y) = 1/3$ for `Y = ex4SubMatrix`. -/
theorem ex4SubMatrix_cord :
    cord (lpRowNorm 1) (lpRowNorm 2) ex4SubMatrix = 1 / 3 := by
  obtain ⟨_, hs3_lt⟩ := sqrt3_bounds
  have hn1_0 : nearSet (lpRowNorm 1) ex4SubMatrix 0 = {1, 2} :=
    nearSet_fin3_eq_pair (by decide) (by decide) (by decide) (by
      rw [ex4SubMatrix_distanceMatrix_one 0 1, ex4SubMatrix_distanceMatrix_one 0 2]; simp)
  have hn1_1 : nearSet (lpRowNorm 1) ex4SubMatrix 1 = {2} := by
    refine nearSet_eq_singleton (by decide) (fun m hm ↦ ?_) (fun j hj h2 ↦ ?_)
    · fin_cases m
      · change distanceMatrix (lpRowNorm 1) ex4SubMatrix 1 2 ≤
            distanceMatrix (lpRowNorm 1) ex4SubMatrix 1 0
        rw [ex4SubMatrix_distanceMatrix_one 1 2, ex4SubMatrix_distanceMatrix_one 1 0]
        simp; linarith
      · exact absurd rfl hm
      · exact le_rfl
    · fin_cases j
      · change distanceMatrix (lpRowNorm 1) ex4SubMatrix 1 2 <
            distanceMatrix (lpRowNorm 1) ex4SubMatrix 1 0
        rw [ex4SubMatrix_distanceMatrix_one 1 2, ex4SubMatrix_distanceMatrix_one 1 0]
        simp; linarith
      · exact absurd rfl hj
      · exact absurd rfl h2
  have hn1_2 : nearSet (lpRowNorm 1) ex4SubMatrix 2 = {1} := by
    refine nearSet_eq_singleton (by decide) (fun m hm ↦ ?_) (fun j hj h1 ↦ ?_)
    · fin_cases m
      · change distanceMatrix (lpRowNorm 1) ex4SubMatrix 2 1 ≤
            distanceMatrix (lpRowNorm 1) ex4SubMatrix 2 0
        rw [ex4SubMatrix_distanceMatrix_one 2 1, ex4SubMatrix_distanceMatrix_one 2 0]
        simp; linarith
      · exact le_rfl
      · exact absurd rfl hm
    · fin_cases j
      · change distanceMatrix (lpRowNorm 1) ex4SubMatrix 2 1 <
            distanceMatrix (lpRowNorm 1) ex4SubMatrix 2 0
        rw [ex4SubMatrix_distanceMatrix_one 2 1, ex4SubMatrix_distanceMatrix_one 2 0]
        simp; linarith
      · exact absurd rfl h1
      · exact absurd rfl hj
  have hn2_0 : nearSet (lpRowNorm 2) ex4SubMatrix 0 = {1, 2} :=
    nearSet_fin3_eq_pair (by decide) (by decide) (by decide) (by
      rw [ex4SubMatrix_distanceMatrix_two 0 1, ex4SubMatrix_distanceMatrix_two 0 2]; simp)
  have hn2_1 : nearSet (lpRowNorm 2) ex4SubMatrix 1 = {0, 2} :=
    nearSet_fin3_eq_pair (by decide) (by decide) (by decide) (by
      rw [ex4SubMatrix_distanceMatrix_two 1 0, ex4SubMatrix_distanceMatrix_two 1 2]; simp)
  have hn2_2 : nearSet (lpRowNorm 2) ex4SubMatrix 2 = {0, 1} :=
    nearSet_fin3_eq_pair (by decide) (by decide) (by decide) (by
      rw [ex4SubMatrix_distanceMatrix_two 2 0, ex4SubMatrix_distanceMatrix_two 2 1]; simp)
  have hne1 : ({2} : Finset (Fin 3)) ≠ {0, 2} := fun h ↦ by
    have : (0 : Fin 3) ∈ ({2} : Finset (Fin 3)) := h ▸ by simp
    simp at this
  have hne2 : ({1} : Finset (Fin 3)) ≠ {0, 1} := fun h ↦ by
    have : (0 : Fin 3) ∈ ({1} : Finset (Fin 3)) := h ▸ by simp
    simp at this
  rw [cord_def]
  have hfilt :
      (Finset.univ.filter fun i : Fin 3 ↦
        nearSet (lpRowNorm 1) ex4SubMatrix i = nearSet (lpRowNorm 2) ex4SubMatrix i) = {0} := by
    ext i
    fin_cases i <;> simp [hn1_0, hn1_1, hn1_2, hn2_0, hn2_1, hn2_2, hne1, hne2]
  rw [hfilt, Finset.card_singleton]
  norm_num

/-- The literally printed $5 \times 2$ matrix in `Ex5` (`main.tex`, line 125), where row 5 is
printed as `[-1, 1]` instead of `[1, -1]`. -/
def ex5LiteralMatrix : Matrix (Fin 5) (Fin 2) ℝ :=
  matFromRows5 (vec2 0 0) (vec2 1 1) (vec2 (-1) 1) (vec2 (-1) (-1)) (vec2 (-1) 1)

private lemma ex5LiteralMatrix_row (i : Fin 5) :
    ex5LiteralMatrix i =
      ![vec2 0 0, vec2 1 1, vec2 (-1) 1, vec2 (-1) (-1), vec2 (-1) 1] i :=
  rfl

/-- The repaired $5 \times 2$ matrix in `Ex5` whose rows are the origin and the four vertices of
the origin-centered square of side length `2`. -/
def ex5RepairedMatrix : Matrix (Fin 5) (Fin 2) ℝ :=
  matFromRows5 (vec2 0 0) (vec2 1 1) (vec2 (-1) 1) (vec2 (-1) (-1)) (vec2 1 (-1))

private lemma ex5RepairedMatrix_row (i : Fin 5) :
    ex5RepairedMatrix i =
      ![vec2 0 0, vec2 1 1, vec2 (-1) 1, vec2 (-1) (-1), vec2 1 (-1)] i :=
  rfl

/-- **Erratum 1 counterexample**: in the literally printed matrix `ex5LiteralMatrix`, row 5
duplicates row 3 (`[-1, 1]`), so the Euclidean distance `(3, 5)` (0-based `(2, 4)`) is `0`, rather
than `2 * √2` as printed in `Ex5`. -/
theorem ex5Literal_counterexample :
    ex5LiteralMatrix 4 = ex5LiteralMatrix 2 ∧
      distanceMatrix (lpRowNorm 2) ex5LiteralMatrix 2 4 = 0 ∧
      distanceMatrix (lpRowNorm 2) ex5LiteralMatrix 2 4 ≠ 2 * Real.sqrt 2 := by
  have hrow : ex5LiteralMatrix 4 = ex5LiteralMatrix 2 := rfl
  have hd : distanceMatrix (lpRowNorm 2) ex5LiteralMatrix 2 4 = 0 := by
    rw [distanceMatrix_apply, hrow, sub_self, apply_zero' (lpRowNorm 2)]
  have hne : distanceMatrix (lpRowNorm 2) ex5LiteralMatrix 2 4 ≠ 2 * Real.sqrt 2 := by
    rw [hd]
    exact ne_of_lt (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num)))
  exact ⟨hrow, hd, hne⟩

private lemma ex5Rep_upper {i j : Fin 5} (hij : i < j) :
    distanceMatrix (lpRowNorm 2) ex5RepairedMatrix i j =
      if i = 0 then Real.sqrt 2
      else if i.val + j.val = 4 ∨ i.val + j.val = 6 then 2 * Real.sqrt 2
      else 2 := by
  have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [distanceMatrix_apply, ex5RepairedMatrix_row, ex5RepairedMatrix_row]
  fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
  all_goals
    dsimp
    rw [vec2_sub, lpRowNorm_two_vec2]
  · rw [show (1 - 0 : ℝ) ^ 2 + (1 - 0) ^ 2 = 2 by norm_num]
  · rw [show (-1 - 0 : ℝ) ^ 2 + (1 - 0) ^ 2 = 2 by norm_num]
  · rw [show (-1 - 0 : ℝ) ^ 2 + (-1 - 0) ^ 2 = 2 by norm_num]
  · rw [show (1 - 0 : ℝ) ^ 2 + (-1 - 0) ^ 2 = 2 by norm_num]
  · rw [show (-1 - 1 : ℝ) ^ 2 + (1 - 1) ^ 2 = 4 by norm_num, h4]
  · rw [show (-1 - 1 : ℝ) ^ 2 + (-1 - 1) ^ 2 = 8 by norm_num, h8]
  · rw [show (1 - 1 : ℝ) ^ 2 + (-1 - 1) ^ 2 = 4 by norm_num, h4]
  · rw [show (-1 - -1 : ℝ) ^ 2 + (-1 - 1) ^ 2 = 4 by norm_num, h4]
  · rw [show (1 - -1 : ℝ) ^ 2 + (-1 - 1) ^ 2 = 8 by norm_num, h8]
  · rw [show (1 - -1 : ℝ) ^ 2 + (-1 - -1) ^ 2 = 4 by norm_num, h4]

/-- **Erratum 1 repair**: replacing row 5 of `Ex5` with `[1, -1]` produces the exact displayed
$5 \times 5$ Euclidean distance matrix with $r = \sqrt{2}$. -/
theorem ex5Repaired_distanceMatrix_apply (i j : Fin 5) :
    distanceMatrix (lpRowNorm 2) ex5RepairedMatrix i j =
      if i = j then 0
      else if i = 0 ∨ j = 0 then Real.sqrt 2
      else if i.val + j.val = 4 ∨ i.val + j.val = 6 then 2 * Real.sqrt 2
      else 2 := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [ex5Rep_upper hij]
    have hne : i ≠ j := hij.ne
    by_cases hi0 : i = 0
    · subst hi0; simp [hne]
    · have hj0 : j ≠ 0 := fun h ↦ by subst h; exact (Fin.zero_le i).not_gt hij
      simp [hne, hi0, hj0]
  · simp
  · rw [distanceMatrix_comm, ex5Rep_upper hji]
    have hne : i ≠ j := hji.ne'
    by_cases hj0 : j = 0
    · subst hj0; simp [hne]
    · have hi0 : i ≠ 0 := fun h ↦ by subst h; exact (Fin.zero_le j).not_gt hji
      simp [hne, hi0, hj0, add_comm]

/-- Nearest-neighbor sets for the repaired `Ex5` square matrix (`main.tex`, line 172): the origin
has nearest neighbors `{1, 2, 3, 4}`, and each square vertex has unique nearest neighbor `{0}`. -/
theorem ex5Repaired_nearSet :
    nearSet (lpRowNorm 2) ex5RepairedMatrix 0 = {1, 2, 3, 4} ∧
      nearSet (lpRowNorm 2) ex5RepairedMatrix 1 = {0} ∧
      nearSet (lpRowNorm 2) ex5RepairedMatrix 2 = {0} ∧
      nearSet (lpRowNorm 2) ex5RepairedMatrix 3 = {0} ∧
      nearSet (lpRowNorm 2) ex5RepairedMatrix 4 = {0} := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr2 : Real.sqrt 2 < 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hr22 : Real.sqrt 2 < 2 * Real.sqrt 2 := by
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have h0 : nearSet (lpRowNorm 2) ex5RepairedMatrix 0 = {1, 2, 3, 4} := by
    ext j
    simp only [mem_nearSet_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hj0, _⟩ ↦ ?_, fun hj ↦ ⟨?_, fun m hm ↦ ?_⟩⟩
    · fin_cases j <;> simp_all
    · rcases hj with rfl | rfl | rfl | rfl <;> decide
    · have hj0 : j ≠ 0 := by rcases hj with rfl | rfl | rfl | rfl <;> decide
      rw [ex5Repaired_distanceMatrix_apply 0 j, ex5Repaired_distanceMatrix_apply 0 m]
      simp [hj0.symm, hm.symm]
  have hv : ∀ i : Fin 5, i ≠ 0 → nearSet (lpRowNorm 2) ex5RepairedMatrix i = {0} := by
    intro i hi0
    refine nearSet_eq_singleton hi0.symm (fun m hm ↦ ?_) (fun j hj hj0 ↦ ?_)
    · have h0i : distanceMatrix (lpRowNorm 2) ex5RepairedMatrix i 0 = Real.sqrt 2 := by
        rw [ex5Repaired_distanceMatrix_apply]
        simp [hi0]
      rw [h0i, ex5Repaired_distanceMatrix_apply i m]
      split_ifs with h1 h2 h3
      · exact absurd h1.symm hm
      · exact le_rfl
      · exact hr22.le
      · exact hr2.le
    · have h0i : distanceMatrix (lpRowNorm 2) ex5RepairedMatrix i 0 = Real.sqrt 2 := by
        rw [ex5Repaired_distanceMatrix_apply]
        simp [hi0]
      rw [h0i, ex5Repaired_distanceMatrix_apply i j]
      split_ifs with h1 h2 h3
      · exact absurd h1.symm hj
      · exfalso
        rcases h2 with rfl | rfl <;> contradiction
      · exact hr22
      · exact hr2
  exact ⟨h0, hv 1 (by decide), hv 2 (by decide), hv 3 (by decide), hv 4 (by decide)⟩

/-- The $3 \times 2$ matrix $X'$ in `Ex6`. -/
def ex6X' : Matrix (Fin 3) (Fin 2) ℝ :=
  matFromRows3 (vec2 2 50) (vec2 5 20) (vec2 1 10)

private lemma ex6X'_row (i : Fin 3) :
    ex6X' i = ![vec2 2 50, vec2 5 20, vec2 1 10] i :=
  rfl

/-- The $3 \times 1$ matrix $X$ formed by the first column of `ex6X'`. -/
def ex6X : Matrix (Fin 3) (Fin 1) ℝ :=
  removeCol ex6X' 1

/-- `ex6X'` is a one-column extension of `ex6X`. -/
theorem isOneColExt_ex6 : IsOneColExt ex6X ex6X' := by
  rw [isOneColExt_iff]
  intro i l
  fin_cases i <;> fin_cases l <;> simp [ex6X, removeCol_apply, ex6X', matFromRows3, vec2]

/-- Elementary $p$-power inequality $4^p + 10^p < 3^p + 30^p < 1 + 40^p$ for all real $p \ge 1$
used in `Ex6`. -/
theorem ex6_p_ineq {p : ℝ} (hp : 1 ≤ p) :
    (4 : ℝ) ^ p + (10 : ℝ) ^ p < (3 : ℝ) ^ p + (30 : ℝ) ^ p ∧
      (3 : ℝ) ^ p + (30 : ℝ) ^ p < 1 + (40 : ℝ) ^ p := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  constructor
  · have h4 : (4 : ℝ) ^ p ≤ (10 : ℝ) ^ p := Real.rpow_le_rpow (by norm_num) (by norm_num) hp0
    have h2 : (2 : ℝ) ≤ (3 : ℝ) ^ p :=
      (by norm_num : (2 : ℝ) ≤ (3 : ℝ) ^ (1 : ℝ)).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp)
    have hmul : 2 * (10 : ℝ) ^ p ≤ (30 : ℝ) ^ p := by
      calc
        2 * (10 : ℝ) ^ p ≤ (3 : ℝ) ^ p * (10 : ℝ) ^ p :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (by norm_num) p)
        _ = (3 * 10 : ℝ) ^ p := (Real.mul_rpow (by norm_num) (by norm_num)).symm
        _ = (30 : ℝ) ^ p := by norm_num
    linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) p]
  · have h40_pos : 0 < (40 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
    have h3 : (3 : ℝ) ^ p ≤ (3 / 40 : ℝ) * (40 : ℝ) ^ p := by
      have hle : (3 / 40 : ℝ) ^ p ≤ (3 / 40 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp
      rw [Real.rpow_one, Real.div_rpow (by norm_num) (by norm_num), div_le_iff₀ h40_pos] at hle
      exact hle
    have h30 : (30 : ℝ) ^ p ≤ (30 / 40 : ℝ) * (40 : ℝ) ^ p := by
      have hle : (30 / 40 : ℝ) ^ p ≤ (30 / 40 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp
      rw [Real.rpow_one, Real.div_rpow (by norm_num) (by norm_num), div_le_iff₀ h40_pos] at hle
      exact hle
    have h1 : (1 : ℝ) < (7 / 40 : ℝ) * (40 : ℝ) ^ p := by
      have h40 : (40 : ℝ) ≤ (40 : ℝ) ^ p :=
        (by norm_num : (40 : ℝ) ≤ (40 : ℝ) ^ (1 : ℝ)).trans
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp)
      linarith
    linarith

private lemma ex6_nearSet_X :
    nearSet (lpRowNorm 1) ex6X 0 = {2} ∧
      nearSet (lpRowNorm 1) ex6X 1 = {0} ∧
      nearSet (lpRowNorm 1) ex6X 2 = {0} := by
  have hd : ∀ i j : Fin 3,
      distanceMatrix (lpRowNorm 1) ex6X i j =
        if i = j then 0
        else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 3
        else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1
        else 4 := by
    intro i j
    rw [ex2_distanceMatrix_apply (lpRowNorm 1) ex6X]
    fin_cases i <;> fin_cases j <;> simp [ex6X, removeCol_apply, ex6X', matFromRows3, vec2] <;>
      norm_num
  refine ⟨?_, ?_, ?_⟩
  · refine nearSet_eq_singleton (by decide) (fun m hm ↦ ?_) (fun j hj h2 ↦ ?_)
    · fin_cases m
      · exact absurd rfl hm
      · change distanceMatrix (lpRowNorm 1) ex6X 0 2 ≤ distanceMatrix (lpRowNorm 1) ex6X 0 1
        rw [hd 0 2, hd 0 1]; norm_num
      · exact le_rfl
    · fin_cases j
      · exact absurd rfl hj
      · change distanceMatrix (lpRowNorm 1) ex6X 0 2 < distanceMatrix (lpRowNorm 1) ex6X 0 1
        rw [hd 0 2, hd 0 1]; norm_num
      · exact absurd rfl h2
  · refine nearSet_eq_singleton (by decide) (fun m hm ↦ ?_) (fun j hj h0 ↦ ?_)
    · fin_cases m
      · exact le_rfl
      · exact absurd rfl hm
      · change distanceMatrix (lpRowNorm 1) ex6X 1 0 ≤ distanceMatrix (lpRowNorm 1) ex6X 1 2
        rw [hd 1 0, hd 1 2]; norm_num
    · fin_cases j
      · exact absurd rfl h0
      · exact absurd rfl hj
      · change distanceMatrix (lpRowNorm 1) ex6X 1 0 < distanceMatrix (lpRowNorm 1) ex6X 1 2
        rw [hd 1 0, hd 1 2]; norm_num
  · refine nearSet_eq_singleton (by decide) (fun m hm ↦ ?_) (fun j hj h0 ↦ ?_)
    · fin_cases m
      · exact le_rfl
      · change distanceMatrix (lpRowNorm 1) ex6X 2 0 ≤ distanceMatrix (lpRowNorm 1) ex6X 2 1
        rw [hd 2 0, hd 2 1]; norm_num
      · exact absurd rfl hm
    · fin_cases j
      · exact absurd rfl h0
      · change distanceMatrix (lpRowNorm 1) ex6X 2 0 < distanceMatrix (lpRowNorm 1) ex6X 2 1
        rw [hd 2 0, hd 2 1]; norm_num
      · exact absurd rfl hj

/-- `Ex6`: $\mathrm{ROB}^+(N_p, X, X') = 0$ for every $p \in [1, \infty]$. -/
theorem ex6_robPlus_eq_zero {p : ℝ≥0∞} (hp : 1 ≤ p) :
    robPlus (lpRowNorm p) ex6X ex6X' = 0 := by
  have : IsRowNorm (lpRowNorm p) := isRowNorm_lpRowNorm hp
  have : IsUnitNormalized (lpRowNorm p) := isUnitNormalized_lpRowNorm hp
  have hdX : distanceMatrix (lpRowNorm p) ex6X = distanceMatrix (lpRowNorm 1) ex6X := by
    ext i j
    rw [ex2_distanceMatrix_apply (lpRowNorm p) ex6X i j,
      ex2_distanceMatrix_apply (lpRowNorm 1) ex6X i j]
  have h12 :
      distanceMatrix (lpRowNorm p) ex6X' 0 1 < distanceMatrix (lpRowNorm p) ex6X' 0 2 := by
    rcases eq_or_ne p ⊤ with rfl | hpt
    · have d01 : distanceMatrix (lpRowNorm ⊤) ex6X' 0 1 = 30 := by
        rw [distanceMatrix_apply, ex6X'_row, ex6X'_row]; dsimp
        rw [vec2_sub, lpRowNorm_top_vec2]; norm_num
      have d02 : distanceMatrix (lpRowNorm ⊤) ex6X' 0 2 = 40 := by
        rw [distanceMatrix_apply, ex6X'_row, ex6X'_row]; dsimp
        rw [vec2_sub, lpRowNorm_top_vec2]; norm_num
      linarith
    · have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hpt
      have hp1 : 1 ≤ p.toReal := by
        simpa [ENNReal.toReal_one] using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hpt).mpr hp
      rw [distanceMatrix_apply, distanceMatrix_apply, lpRowNorm_of_ne_top_apply hp0,
        lpRowNorm_of_ne_top_apply hp0]
      refine Real.rpow_lt_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        ?_ (one_div_pos.mpr hp0)
      rw [Fin.sum_univ_two, Fin.sum_univ_two, ex6X'_row, ex6X'_row, ex6X'_row]
      dsimp [vec2]
      have habs : |(5 - 2 : ℝ)| = 3 ∧ |(20 - 50 : ℝ)| = 30 ∧ |(1 - 2 : ℝ)| = 1 ∧
          |(10 - 50 : ℝ)| = 40 := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num
      rw [habs.1, habs.2.1, habs.2.2.1, habs.2.2.2, Real.one_rpow]
      exact (ex6_p_ineq hp1).2
  have h23 :
      distanceMatrix (lpRowNorm p) ex6X' 1 2 < distanceMatrix (lpRowNorm p) ex6X' 1 0 := by
    rcases eq_or_ne p ⊤ with rfl | hpt
    · have d12 : distanceMatrix (lpRowNorm ⊤) ex6X' 1 2 = 10 := by
        rw [distanceMatrix_apply, ex6X'_row, ex6X'_row]; dsimp
        rw [vec2_sub, lpRowNorm_top_vec2]; norm_num
      have d10 : distanceMatrix (lpRowNorm ⊤) ex6X' 1 0 = 30 := by
        rw [distanceMatrix_apply, ex6X'_row, ex6X'_row]; dsimp
        rw [vec2_sub, lpRowNorm_top_vec2]; norm_num
      linarith
    · have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hpt
      have hp1 : 1 ≤ p.toReal := by
        simpa [ENNReal.toReal_one] using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hpt).mpr hp
      rw [distanceMatrix_apply, distanceMatrix_apply, lpRowNorm_of_ne_top_apply hp0,
        lpRowNorm_of_ne_top_apply hp0]
      refine Real.rpow_lt_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        ?_ (one_div_pos.mpr hp0)
      rw [Fin.sum_univ_two, Fin.sum_univ_two, ex6X'_row, ex6X'_row, ex6X'_row]
      dsimp [vec2]
      have habs : |(1 - 5 : ℝ)| = 4 ∧ |(10 - 20 : ℝ)| = 10 ∧ |(2 - 5 : ℝ)| = 3 ∧
          |(50 - 20 : ℝ)| = 30 := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num
      rw [habs.1, habs.2.1, habs.2.2.1, habs.2.2.2]
      exact (ex6_p_ineq hp1).1
  have h13 : distanceMatrix (lpRowNorm p) ex6X' 1 2 < distanceMatrix (lpRowNorm p) ex6X' 0 2 :=
    h23.trans ((distanceMatrix_comm (lpRowNorm p) ex6X' 1 0).symm ▸ h12)
  have h0' : nearSet (lpRowNorm p) ex6X' 0 = {1} := by
    refine nearSet_eq_singleton (by decide) (fun m hm ↦ ?_) (fun j hj h1 ↦ ?_)
    · fin_cases m
      · exact absurd rfl hm
      · exact le_rfl
      · exact h12.le
    · fin_cases j
      · exact absurd rfl hj
      · exact absurd rfl h1
      · exact h12
  have h1' : nearSet (lpRowNorm p) ex6X' 1 = {2} := by
    refine nearSet_eq_singleton (by decide) (fun m hm ↦ ?_) (fun j hj h2 ↦ ?_)
    · fin_cases m
      · exact h23.le
      · exact absurd rfl hm
      · exact le_rfl
    · fin_cases j
      · exact h23
      · exact absurd rfl hj
      · exact absurd rfl h2
  have h2' : nearSet (lpRowNorm p) ex6X' 2 = {1} := by
    refine nearSet_eq_singleton (by decide) (fun m hm ↦ ?_) (fun j hj h1 ↦ ?_)
    · fin_cases m
      · change distanceMatrix (lpRowNorm p) ex6X' 2 1 ≤ distanceMatrix (lpRowNorm p) ex6X' 2 0
        rw [distanceMatrix_comm (lpRowNorm p) ex6X' 2 1,
          distanceMatrix_comm (lpRowNorm p) ex6X' 2 0]
        exact h13.le
      · exact le_rfl
      · exact absurd rfl hm
    · fin_cases j
      · change distanceMatrix (lpRowNorm p) ex6X' 2 1 < distanceMatrix (lpRowNorm p) ex6X' 2 0
        rw [distanceMatrix_comm (lpRowNorm p) ex6X' 2 1,
          distanceMatrix_comm (lpRowNorm p) ex6X' 2 0]
        exact h13
      · exact absurd rfl h1
      · exact absurd rfl hj
  obtain ⟨h0, h1, h2⟩ := ex6_nearSet_X
  rw [robPlus_def, Fin.sum_univ_three, nearSet_congr_distanceMatrix hdX 0,
    nearSet_congr_distanceMatrix hdX 1, nearSet_congr_distanceMatrix hdX 2,
    h0, h1, h2, h0', h1', h2']
  simp

end Papers.arxiv_2411_12082
