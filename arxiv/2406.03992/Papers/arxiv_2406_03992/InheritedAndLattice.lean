module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oskar Kędzierski, "Generalized Wedderburn
   Rank Reduction", arXiv:2406.03992, https://arxiv.org/abs/2406.03992. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03992.ProjectionFormula
public import Papers.arxiv_2406_03992.GeneralizedWedderburn
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.GramFactorization
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Inherited Properties and the Lattice of Commuting Projections

This module formalizes Section 8 (`misc.tex`) of Oskar Kędzierski, *Generalized Wedderburn Rank
Reduction* (`arXiv:2406.03992v1`) under standard Lean axioms:

1. **Equality and non-uniqueness of projection representations (`misc.tex:3-28`)**:
   - **Lemma 8.1**: `obliqueProj_eq_tfae` — four equivalent characterizations of
     $A(B^*A)^+B^* = C(D^*C)^+D^*$ in terms of $S = AA^*BB^*$ and $T = CC^*DD^*$.
   - **Remark 8.2**: `obliqueProj_mul_unitary` — invariance of $A(B^*A)^+B^*$ under right
     multiplication of $A$ and $B$ by unitary/orthogonal matrices.
2. **Properties inherited or not inherited under $X = Y$ reduction (Remark 8.3, `misc.tex:30-58`)**:
   - **(i) Positive semidefiniteness**: `posSemidef_genWedderburn`.
   - **(ii) Skew-Hermiticity**: `genWedderburn_skewHermitian`.
   - **(iii) Normality and non-diagonalizability over $\mathbb{R}$**: the $3 \times 3$ orthogonal
     counterexample `normalCounterexampleA`, `normalCounterexampleX`, `normalCounterexampleB`
     showing that a normal (and non-$\mathbb{R}$-diagonalizable) matrix can reduce to a
     non-normal (and $\mathbb{R}$-diagonalizable) matrix (`normalCounterexampleA_orthogonal`,
     `normalCounterexampleA_normal`, `genWedderburn_normalCounterexample`,
     `normalCounterexampleB_not_normal`, `normalCounterexampleA_not_realDiagonalizable`,
     `normalCounterexampleB_realDiagonalizable`, `exists_normal_genWedderburn_not_normal`,
     `exists_not_realDiagonalizable_genWedderburn_realDiagonalizable`).
   - **(iv) Diagonalizability over $\mathbb{R}$**: `realDiagCounterexampleA`,
     `realDiagCounterexampleX`, `realDiagCounterexampleA_realDiagonalizable`,
     `genWedderburn_realDiagCounterexample_not_realDiagonalizable`,
     `exists_realDiagonalizable_genWedderburn_not_realDiagonalizable`.
   - **(v) Nilpotency**: the $4 \times 4$ nilpotent counterexample `nilpotentCounterexampleA`,
     `nilpotentCounterexampleX`, `nilpotentCounterexampleB` (`isNilpotent_nilpotentCounterexampleA`,
     `genWedderburn_nilpotentCounterexample`,
     `not_isNilpotent_genWedderburn_nilpotentCounterexample`,
     `exists_isNilpotent_genWedderburn_not_isNilpotent`).
   - (Item (vi) of Remark 8.3 is a bibliographic remark noting Deng's pseudoinverse
     Sherman–Morrison–Woodbury formula and commenting on iterated reductions.)
3. **Lattice of commuting projections (`misc.tex:61-93`)**:
   - **Lemma 8.4**: `isIdempotentElem_mul_of_commute`, `isIdempotentElem_join_of_commute`,
     `range_join_of_commute`, `ker_join_of_commute`, `range_meet_of_commute`,
     `ker_meet_of_commute`.
   - **Theorem 8.5**: `join_eq_obliqueProj_pinv`,
     `meet_eq_obliqueProj_pinv`, `orthProj_meet_and_join`.
4. **Complementary projection products (`misc.tex:96-108`)**:
   - **Lemma 8.6**: `mul_eq_zero_of_obliqueProj_add_eq_one`.
   - **Converse remark**: `obliqueProj_add_eq_one_of_mul_eq_zero_of_rank_add`.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_03992

open Matrix

/-! ### Equality and Non-Uniqueness of Projection Representations -/

section ProjectionEquality

variable {R m p q s t : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype p] [Fintype q] [Fintype s] [Fintype t]

private lemma range_obliqueProj_eq_range_quad (A : Matrix m p R) (B : Matrix m q R) :
    LinearMap.range (obliqueProj A B).mulVecLin =
      LinearMap.range (A * Aᴴ * B * Bᴴ).mulVecLin := by
  rw [range_obliqueProj, range_mulVecLin_mul_mul_conjTranspose]

private lemma ker_obliqueProj_eq_ker_quad (A : Matrix m p R) (B : Matrix m q R) :
    LinearMap.ker (obliqueProj A B).mulVecLin =
      LinearMap.ker (A * Aᴴ * B * Bᴴ).mulVecLin := by
  rw [ker_obliqueProj]
  have h := ker_mulVecLin_conjTranspose_mul_mul Aᴴ (B * Bᴴ)
  simpa only [conjTranspose_conjTranspose, Matrix.mul_assoc] using h.symm

/-- Four equivalent characterizations of equality of oblique projections
$A(B^*A)^+B^* = C(D^*C)^+D^*$ in terms of the matrices $S = AA^*BB^*$ and $T = CC^*DD^*$. -/
theorem obliqueProj_eq_tfae (A : Matrix m p R) (B : Matrix m q R)
    (C : Matrix m s R) (D : Matrix m t R) :
    let S := A * Aᴴ * B * Bᴴ
    let T := C * Cᴴ * D * Dᴴ
    [ obliqueProj A B = obliqueProj C D,
      LinearMap.range S.mulVecLin = LinearMap.range T.mulVecLin ∧
        LinearMap.ker S.mulVecLin = LinearMap.ker T.mulVecLin,
      LinearMap.range S.mulVecLin = LinearMap.range T.mulVecLin ∧
        LinearMap.range Sᴴ.mulVecLin = LinearMap.range Tᴴ.mulVecLin,
      S * S.pinv = T * T.pinv ∧ S.pinv * S = T.pinv * T ].TFAE := by
  intro S T
  have h12 : obliqueProj A B = obliqueProj C D ↔
      LinearMap.range S.mulVecLin = LinearMap.range T.mulVecLin ∧
        LinearMap.ker S.mulVecLin = LinearMap.ker T.mulVecLin := by
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · rw [← range_obliqueProj_eq_range_quad A B, ← range_obliqueProj_eq_range_quad C D, h]
      · rw [← ker_obliqueProj_eq_ker_quad A B, ← ker_obliqueProj_eq_ker_quad C D, h]
    · rintro ⟨hr, hk⟩
      exact eq_of_isIdempotentElem_of_range_eq_of_ker_eq
        (isIdempotentElem_obliqueProj A B) (isIdempotentElem_obliqueProj C D)
        (by rw [range_obliqueProj_eq_range_quad, range_obliqueProj_eq_range_quad, hr])
        (by rw [ker_obliqueProj_eq_ker_quad, ker_obliqueProj_eq_ker_quad, hk])
  have h23 :
      (LinearMap.range S.mulVecLin = LinearMap.range T.mulVecLin ∧
        LinearMap.ker S.mulVecLin = LinearMap.ker T.mulVecLin) ↔
      (LinearMap.range S.mulVecLin = LinearMap.range T.mulVecLin ∧
        LinearMap.range Sᴴ.mulVecLin = LinearMap.range Tᴴ.mulVecLin) := by
    have hker : LinearMap.range Sᴴ.mulVecLin = LinearMap.range Tᴴ.mulVecLin ↔
        LinearMap.ker S.mulVecLin = LinearMap.ker T.mulVecLin := by
      simpa only [conjTranspose_conjTranspose] using
        range_mulVecLin_eq_iff_ker_conjTranspose_eq Sᴴ Tᴴ
    exact and_congr_right fun _ ↦ hker.symm
  have h34 :
      (LinearMap.range S.mulVecLin = LinearMap.range T.mulVecLin ∧
        LinearMap.range Sᴴ.mulVecLin = LinearMap.range Tᴴ.mulVecLin) ↔
      (S * S.pinv = T * T.pinv ∧ S.pinv * S = T.pinv * T) :=
    and_congr (range_mulVecLin_eq_iff_mul_pinv_eq S T)
      (range_conjTranspose_eq_iff_pinv_mul_eq S T)
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 := h23
  tfae_have 3 ↔ 4 := h34
  tfae_finish

/-- Right multiplication of the factors $A$ and $B$ by matrices $U, V$ satisfying $UU^* = I$ and
$VV^* = I$ leaves the oblique projection $A(B^*A)^+B^*$ unchanged. -/
theorem obliqueProj_mul_unitary [DecidableEq p] [DecidableEq q]
    (A : Matrix m p R) (B : Matrix m q R) (U : Matrix p s R) (V : Matrix q t R)
    (hU : U * Uᴴ = 1) (hV : V * Vᴴ = 1) :
    obliqueProj (A * U) (B * V) = obliqueProj A B := by
  have hST : (A * U) * (A * U)ᴴ * (B * V) * (B * V)ᴴ = A * Aᴴ * B * Bᴴ := by
    calc (A * U) * (A * U)ᴴ * (B * V) * (B * V)ᴴ
        = A * (U * Uᴴ) * Aᴴ * B * (V * Vᴴ) * Bᴴ := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = A * Aᴴ * B * Bᴴ := by rw [hU, hV, Matrix.mul_one, Matrix.mul_one]
  exact eq_of_isIdempotentElem_of_range_eq_of_ker_eq
    (isIdempotentElem_obliqueProj (A * U) (B * V)) (isIdempotentElem_obliqueProj A B)
    (by rw [range_obliqueProj_eq_range_quad, range_obliqueProj_eq_range_quad, hST])
    (by rw [ker_obliqueProj_eq_ker_quad, ker_obliqueProj_eq_ker_quad, hST])

end ProjectionEquality

/-! ### Properties Inherited Under Generalized Wedderburn Rank Reduction -/

section InheritedProperties

section PosSemidefReduction

open scoped ComplexOrder

/-- The generalized Wedderburn rank reduction of a Hermitian positive semidefinite matrix by
$X = Y$ is Hermitian positive semidefinite. -/
theorem posSemidef_genWedderburn {𝕜 : Type*} [RCLike 𝕜] {m p : Type*}
    [Fintype m] [Fintype p] {A : Matrix m m 𝕜} (hA : A.PosSemidef) (X : Matrix m p 𝕜) :
    (genWedderburn A X X).PosSemidef := by
  classical
  obtain ⟨S, rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hA
  let B : Matrix m p 𝕜 := S * X
  let E : Matrix m m 𝕜 := 1 - B * B.pinv
  have hE_herm : Eᴴ = E := by
    simp only [E, conjTranspose_sub, conjTranspose_one, (isHermitian_mul_pinv B).eq]
  have hE_idem : E * E = E := by
    simp only [E, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    have hBB : B * B.pinv * (B * B.pinv) = B * B.pinv := (isIdempotentElem_mul_pinv B).eq
    rw [hBB, sub_self, sub_zero]
  have hrew : genWedderburn (Sᴴ * S) X X = (E * S)ᴴ * (E * S) := by
    have hproj : B * (Bᴴ * B).pinv * Bᴴ = B * B.pinv := by
      rw [← obliqueProj_def, obliqueProj_self]
    calc genWedderburn (Sᴴ * S) X X
        = Sᴴ * S - (Sᴴ * S * X) * (Xᴴ * (Sᴴ * S) * X).pinv * (Xᴴ * (Sᴴ * S)) :=
          genWedderburn_def _ _ _
      _ = Sᴴ * S - Sᴴ * (B * (Bᴴ * B).pinv * Bᴴ) * S := by
          simp only [B, conjTranspose_mul, Matrix.mul_assoc]
      _ = Sᴴ * S - Sᴴ * (B * B.pinv) * S := by rw [hproj]
      _ = Sᴴ * E * S := by
          simp only [E, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      _ = Sᴴ * (Eᴴ * E) * S := by rw [hE_herm, hE_idem]
      _ = (E * S)ᴴ * (E * S) := by simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [hrew]
  exact Matrix.posSemidef_conjTranspose_mul_self (E * S)

end PosSemidefReduction

section SkewHermitianReduction

variable {R m n p : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype n] [Fintype p]

private lemma pinv_neg (M : Matrix m n R) : (-M).pinv = -M.pinv := by
  symm
  rw [eq_pinv_iff_isMoorePenroseInverse, isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, mul_pinv_mul_self]
  · simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, pinv_mul_self_mul_pinv]
  · simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    exact isHermitian_mul_pinv M
  · simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    exact isHermitian_pinv_mul M

/-- The generalized Wedderburn rank reduction of a skew-Hermitian matrix by $X = Y$ is
skew-Hermitian. -/
theorem genWedderburn_skewHermitian {A : Matrix m m R} (hA : Aᴴ = -A) (X : Matrix m p R) :
    (genWedderburn A X X)ᴴ = -genWedderburn A X X := by
  rw [genWedderburn_conjTranspose, hA, genWedderburn_def, genWedderburn_def]
  have hneg : Xᴴ * (-A) * X = -(Xᴴ * A * X) := by
    simp only [Matrix.mul_neg, Matrix.neg_mul]
  rw [hneg, pinv_neg]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  abel

end SkewHermitianReduction

/-! ### Counterexamples for Non-Inherited Properties -/

section Counterexamples

private lemma pinv_fin_one_real {a : ℝ} (ha : a ≠ 0) :
    (!![a] : Matrix (Fin 1) (Fin 1) ℝ).pinv = !![a⁻¹] := by
  symm
  rw [eq_pinv_iff_isMoorePenroseInverse, isMoorePenroseInverse_iff]
  have h1 : (!![a] : Matrix (Fin 1) (Fin 1) ℝ) * !![a⁻¹] = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [mul_inv_cancel₀ ha]
  have h2 : (!![a⁻¹] : Matrix (Fin 1) (Fin 1) ℝ) * !![a] = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [inv_mul_cancel₀ ha]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1, Matrix.one_mul]
  · rw [h2, Matrix.one_mul]
  · rw [h1]; exact isHermitian_one
  · rw [h2]; exact isHermitian_one

private lemma trace_eq_sum_diag_of_similar {n : Type*} [Fintype n] [DecidableEq n]
    {M P : Matrix n n ℝ} {d : n → ℝ} (hP : IsUnit P) (hdiag : P⁻¹ * M * P = diagonal d) :
    M.trace = ∑ i, d i := by
  have hPP : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P (isUnit_iff_isUnit_det P |>.mp hP)
  calc M.trace
      = (M * (P * P⁻¹)).trace := by rw [hPP, Matrix.mul_one]
    _ = (P⁻¹ * M * P).trace := by rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    _ = (diagonal d).trace := by rw [hdiag]
    _ = ∑ i, d i := trace_diagonal d

private lemma trace_sq_nonneg_of_realDiagonalizable {n : Type*} [Fintype n] [DecidableEq n]
    {M P : Matrix n n ℝ} {d : n → ℝ} (hP : IsUnit P) (hdiag : P⁻¹ * M * P = diagonal d) :
    0 ≤ (M * M).trace := by
  have hPP : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P (isUnit_iff_isUnit_det P |>.mp hP)
  have hsq : P⁻¹ * (M * M) * P = diagonal (fun i ↦ d i * d i) := by
    calc P⁻¹ * (M * M) * P
        = P⁻¹ * M * (P * P⁻¹) * M * P := by simp only [hPP, Matrix.mul_one, Matrix.mul_assoc]
      _ = (P⁻¹ * M * P) * (P⁻¹ * M * P) := by simp only [Matrix.mul_assoc]
      _ = diagonal d * diagonal d := by rw [hdiag]
      _ = diagonal (fun i ↦ d i * d i) := by rw [diagonal_mul_diagonal]
  rw [trace_eq_sum_diag_of_similar hP hsq]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (d i)

/-! #### Normal and Non-$\mathbb{R}$-Diagonalizable Counterexample -/

/-- The $3 \times 3$ real orthogonal matrix
$A = \frac{1}{\sqrt{6}} \begin{bmatrix} \sqrt{3} & 0 & \sqrt{3} \\
-\sqrt{2} & \sqrt{2} & \sqrt{2} \\ 1 & 2 & -1 \end{bmatrix}$. -/
def normalCounterexampleA : Matrix (Fin 3) (Fin 3) ℝ :=
  (Real.sqrt 6)⁻¹ • !![Real.sqrt 3, 0, Real.sqrt 3;
    -Real.sqrt 2, Real.sqrt 2, Real.sqrt 2;
    1, 2, -1]

/-- Definitional expansion of `normalCounterexampleA`. -/
theorem normalCounterexampleA_def :
    normalCounterexampleA = (Real.sqrt 6)⁻¹ • !![Real.sqrt 3, 0, Real.sqrt 3;
      -Real.sqrt 2, Real.sqrt 2, Real.sqrt 2;
      1, 2, -1] := by rfl

/-- The reduction vector $X = [1, 0, 1]^T$ paired with `normalCounterexampleA`. -/
def normalCounterexampleX : Matrix (Fin 3) (Fin 1) ℝ := !![1; 0; 1]

/-- Definitional expansion of `normalCounterexampleX`. -/
theorem normalCounterexampleX_def :
    normalCounterexampleX = !![(1 : ℝ); 0; 1] := by rfl

/-- The reduced matrix
$B = \frac{1}{\sqrt{6}} \begin{bmatrix} -1 & -2 & 1 \\
-\sqrt{2} & \sqrt{2} & \sqrt{2} \\ 1 & 2 & -1 \end{bmatrix}$. -/
def normalCounterexampleB : Matrix (Fin 3) (Fin 3) ℝ :=
  (Real.sqrt 6)⁻¹ • !![-1, -2, 1;
    -Real.sqrt 2, Real.sqrt 2, Real.sqrt 2;
    1, 2, -1]

/-- Definitional expansion of `normalCounterexampleB`. -/
theorem normalCounterexampleB_def :
    normalCounterexampleB = (Real.sqrt 6)⁻¹ • !![-1, -2, 1;
      -Real.sqrt 2, Real.sqrt 2, Real.sqrt 2;
      1, 2, -1] := by rfl

/-- The matrix `normalCounterexampleA` is orthogonal: $A^*A = I$ and $AA^* = I$. -/
theorem normalCounterexampleA_orthogonal :
    normalCounterexampleAᴴ * normalCounterexampleA = 1 ∧
      normalCounterexampleA * normalCounterexampleAᴴ = 1 := by
  have hAAt : normalCounterexampleA * normalCounterexampleAᴴ = 1 := by
    rw [normalCounterexampleA_def]
    have h6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h6ne : Real.sqrt 6 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp <;>
      field_simp [h6ne] <;> nlinarith [h6, h3, h2]
  exact ⟨mul_eq_one_comm.mp hAAt, hAAt⟩

/-- The matrix `normalCounterexampleA` is normal ($AA^* = A^*A$). -/
theorem normalCounterexampleA_normal :
    normalCounterexampleA * normalCounterexampleAᴴ =
      normalCounterexampleAᴴ * normalCounterexampleA := by
  rw [normalCounterexampleA_orthogonal.1, normalCounterexampleA_orthogonal.2]

/-- The generalized Wedderburn rank reduction of `normalCounterexampleA` by
`normalCounterexampleX` equals `normalCounterexampleB`. -/
theorem genWedderburn_normalCounterexample :
    genWedderburn normalCounterexampleA normalCounterexampleX normalCounterexampleX =
      normalCounterexampleB := by
  rw [genWedderburn_def, normalCounterexampleA_def, normalCounterexampleX_def,
    normalCounterexampleB_def]
  have h6ne : Real.sqrt 6 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have h3ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  let A₀ : Matrix (Fin 3) (Fin 3) ℝ := (Real.sqrt 6)⁻¹ • !![Real.sqrt 3, 0, Real.sqrt 3;
    -Real.sqrt 2, Real.sqrt 2, Real.sqrt 2; 1, 2, -1]
  let X₀ : Matrix (Fin 3) (Fin 1) ℝ := !![1; 0; 1]
  change A₀ - A₀ * X₀ * (X₀ᴴ * A₀ * X₀).pinv * (X₀ᴴ * A₀) = _
  have hAX : A₀ * X₀ = !![(Real.sqrt 6)⁻¹ * (2 * Real.sqrt 3); 0; 0] := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases j
    fin_cases i <;> simp [A₀, X₀]
    ring
  have hXA : X₀ᴴ * A₀ =
      !![(Real.sqrt 6)⁻¹ * (Real.sqrt 3 + 1), (Real.sqrt 6)⁻¹ * 2,
        (Real.sqrt 6)⁻¹ * (Real.sqrt 3 - 1)] := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i
    fin_cases j <;> simp [A₀, X₀] <;> ring
  have hXAX : X₀ᴴ * A₀ * X₀ = !![(Real.sqrt 6)⁻¹ * (2 * Real.sqrt 3)] := by
    rw [Matrix.mul_assoc, hAX]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i; fin_cases j
    simp [X₀]
  have ha : (Real.sqrt 6)⁻¹ * (2 * Real.sqrt 3) ≠ 0 := by positivity
  rw [hXAX, pinv_fin_one_real ha, hAX, hXA]
  ext i j
  rw [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.mul_apply, Fin.sum_univ_one]
  fin_cases i <;> fin_cases j <;> simp [A₀] <;> field_simp [h6ne, h3ne] <;> ring

/-- The reduced matrix `normalCounterexampleB` is not normal ($BB^* \neq B^*B$). -/
theorem normalCounterexampleB_not_normal :
    normalCounterexampleB * normalCounterexampleBᴴ ≠
      normalCounterexampleBᴴ * normalCounterexampleB := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  rw [normalCounterexampleB_def, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_three, Fin.sum_univ_three] at h00
  have h6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h6ne : Real.sqrt 6 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  simp at h00
  field_simp [h6ne] at h00
  nlinarith [h6, h2]

/-- The orthogonal matrix `normalCounterexampleA` is not diagonalizable over $\mathbb{R}$. -/
theorem normalCounterexampleA_not_realDiagonalizable :
    ¬ ∃ (P : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ),
      IsUnit P ∧ P⁻¹ * normalCounterexampleA * P = diagonal d := by
  rintro ⟨P, d, hP, hdiag⟩
  have hPP : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P (isUnit_iff_isUnit_det P |>.mp hP)
  have hAP : normalCounterexampleA * P = P * diagonal d := by
    calc normalCounterexampleA * P
        = P * (P⁻¹ * normalCounterexampleA * P) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPP, Matrix.one_mul]
      _ = P * diagonal d := by rw [hdiag]
  have hd_sq : ∀ i : Fin 3, d i = 1 ∨ d i = -1 := by
    intro i
    let e : Fin 3 → ℝ := Pi.single (M := fun _ ↦ ℝ) i (1 : ℝ)
    let v : Fin 3 → ℝ := P *ᵥ e
    have hv_ne : v ≠ 0 := by
      intro hv0
      have h1 : e = 0 := by
        calc e = (P⁻¹ * P) *ᵥ e := by
              rw [Matrix.nonsing_inv_mul P (isUnit_iff_isUnit_det P |>.mp hP), one_mulVec]
          _ = P⁻¹ *ᵥ v := by rw [mulVec_mulVec]
          _ = 0 := by rw [hv0, mulVec_zero]
      have h0 := congr_fun h1 i
      simp [e] at h0
    have hAv : normalCounterexampleA *ᵥ v = d i • v := by
      calc normalCounterexampleA *ᵥ v
          = (normalCounterexampleA * P) *ᵥ e := by rw [mulVec_mulVec]
        _ = (P * diagonal d) *ᵥ e := by rw [hAP]
        _ = P *ᵥ (diagonal d *ᵥ e) := by rw [← mulVec_mulVec]
        _ = P *ᵥ (d i • e) := by
            congr 1
            ext j
            by_cases hj : j = i
            · subst hj; simp [e]
            · simp [e, hj]
        _ = d i • v := by rw [mulVec_smul]
    have hvv_pos : 0 < v ⬝ᵥ v := by
      have hne : ∃ j : Fin 3, v j ≠ 0 := Function.ne_iff.mp hv_ne
      obtain ⟨j, hj⟩ := hne
      have hsum : ∑ k : Fin 3, v k * v k =
          v j * v j + ∑ k ∈ Finset.univ.erase j, v k * v k :=
        (Finset.add_sum_erase Finset.univ (fun k ↦ v k * v k) (Finset.mem_univ j)).symm
      rw [dotProduct, hsum]
      have h1 : 0 < v j * v j := mul_self_pos.mpr hj
      have h2 : 0 ≤ ∑ k ∈ Finset.univ.erase j, v k * v k :=
        Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (v k)
      linarith
    have hnorm : (d i * d i) * (v ⬝ᵥ v) = v ⬝ᵥ v := by
      calc (d i * d i) * (v ⬝ᵥ v)
          = (d i • v) ⬝ᵥ (d i • v) := by
            simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, mul_assoc]
        _ = (normalCounterexampleA *ᵥ v) ⬝ᵥ (normalCounterexampleA *ᵥ v) := by rw [hAv]
        _ = (v ᵥ* normalCounterexampleAᵀ) ⬝ᵥ (normalCounterexampleA *ᵥ v) := by
            nth_rw 1 [← vecMul_transpose]
        _ = v ⬝ᵥ (normalCounterexampleAᵀ *ᵥ (normalCounterexampleA *ᵥ v)) := by
            rw [← dotProduct_mulVec]
        _ = v ⬝ᵥ ((normalCounterexampleAᴴ * normalCounterexampleA) *ᵥ v) := by
            rw [mulVec_mulVec, conjTranspose_eq_transpose_of_trivial]
        _ = v ⬝ᵥ v := by rw [normalCounterexampleA_orthogonal.1, one_mulVec]
    have hsq1 : d i * d i = 1 := by nlinarith
    have hfac : (d i - 1) * (d i + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; linarith
    · right; linarith
  have htr_eq : normalCounterexampleA.trace = d 0 + d 1 + d 2 := by
    rw [trace_eq_sum_diag_of_similar hP hdiag, Fin.sum_univ_three]
  have htr_val : normalCounterexampleA.trace =
      (Real.sqrt 6)⁻¹ * (Real.sqrt 3 + Real.sqrt 2 - 1) := by
    rw [normalCounterexampleA_def]
    simp [Matrix.trace, Fin.sum_univ_three]
    ring
  have h6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have h3_gt : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have htr_pos : 0 < normalCounterexampleA.trace := by
    rw [htr_val]
    exact mul_pos (inv_pos.mpr h6_pos) (by linarith)
  have htr_lt : normalCounterexampleA.trace < 1 := by
    rw [htr_val, inv_mul_lt_iff₀ h6_pos, mul_one]
    have hsq : (Real.sqrt 3 + Real.sqrt 2) ^ 2 < (Real.sqrt 6 + 1) ^ 2 := by
      have h32 : Real.sqrt 3 * Real.sqrt 2 = Real.sqrt 6 := by
        rw [← Real.sqrt_mul (by norm_num)]; norm_num
      have h3sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have h2sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h6sq : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hlt : Real.sqrt 3 + Real.sqrt 2 < Real.sqrt 6 + 1 := by nlinarith
    linarith
  rcases hd_sq 0 with h0 | h0 <;> rcases hd_sq 1 with h1 | h1 <;> rcases hd_sq 2 with h2 | h2 <;>
    linarith

/-- The reduced matrix `normalCounterexampleB` is diagonalizable over $\mathbb{R}$. -/
theorem normalCounterexampleB_realDiagonalizable :
    ∃ (P : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ),
      IsUnit P ∧ P⁻¹ * normalCounterexampleB * P = diagonal d := by
  let δ : ℝ := Real.sqrt (6 + 20 * Real.sqrt 2)
  let μ₁ : ℝ := (Real.sqrt 2 - 2 + δ) / 2
  let μ₂ : ℝ := (Real.sqrt 2 - 2 - δ) / 2
  let P : Matrix (Fin 3) (Fin 3) ℝ := !![1, -2, -2; 0, μ₁ + 2, μ₂ + 2; 1, 2, 2]
  let d : Fin 3 → ℝ := ![0, (Real.sqrt 6)⁻¹ * μ₁, (Real.sqrt 6)⁻¹ * μ₂]
  have h2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by linarith)
  have hδ_sq : δ ^ 2 = 6 + 20 * Real.sqrt 2 := Real.sq_sqrt (by linarith)
  have h2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hμ₁ : μ₁ * (μ₁ + 2) = Real.sqrt 2 * (μ₁ + 6) := by
    have : μ₁ = (Real.sqrt 2 - 2 + δ) / 2 := rfl
    rw [this]; nlinarith [hδ_sq, h2_sq]
  have hμ₂ : μ₂ * (μ₂ + 2) = Real.sqrt 2 * (μ₂ + 6) := by
    have : μ₂ = (Real.sqrt 2 - 2 - δ) / 2 := rfl
    rw [this]; nlinarith [hδ_sq, h2_sq]
  have hdet : P.det = 4 * δ := by
    simp [P, det_fin_three, μ₁, μ₂]
    ring
  have hP : IsUnit P := by
    rw [isUnit_iff_isUnit_det, hdet]
    exact isUnit_iff_ne_zero.mpr (by linarith)
  have hBP : normalCounterexampleB * P = P * diagonal d := by
    rw [normalCounterexampleB_def]
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_diagonal, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [P, d]
    · ring
    · ring
    · linear_combination -(Real.sqrt 6)⁻¹ * hμ₁
    · linear_combination -(Real.sqrt 6)⁻¹ * hμ₂
    · ring
    · ring
  refine ⟨P, d, hP, ?_⟩
  calc P⁻¹ * normalCounterexampleB * P
      = P⁻¹ * (normalCounterexampleB * P) := by rw [Matrix.mul_assoc]
    _ = P⁻¹ * (P * diagonal d) := by rw [hBP]
    _ = (P⁻¹ * P) * diagonal d := by rw [Matrix.mul_assoc]
    _ = diagonal d := by
        rw [Matrix.nonsing_inv_mul P (isUnit_iff_isUnit_det P |>.mp hP), Matrix.one_mul]

/-- The generalized Wedderburn rank reduction of a normal matrix by $X = Y$ need not be normal. -/
theorem exists_normal_genWedderburn_not_normal :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (X : Matrix (Fin 3) (Fin 1) ℝ),
      A * Aᴴ = Aᴴ * A ∧
      genWedderburn A X X * (genWedderburn A X X)ᴴ ≠
        (genWedderburn A X X)ᴴ * genWedderburn A X X :=
  ⟨normalCounterexampleA, normalCounterexampleX, normalCounterexampleA_normal, by
    rw [genWedderburn_normalCounterexample]
    exact normalCounterexampleB_not_normal⟩

/-- The generalized Wedderburn rank reduction of a real matrix that is not diagonalizable over
$\mathbb{R}$ by $X = Y$ can be diagonalizable over $\mathbb{R}$. -/
theorem exists_not_realDiagonalizable_genWedderburn_realDiagonalizable :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (X : Matrix (Fin 3) (Fin 1) ℝ),
      (¬ ∃ (P : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ),
        IsUnit P ∧ P⁻¹ * A * P = diagonal d) ∧
      (∃ (P : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ),
        IsUnit P ∧ P⁻¹ * genWedderburn A X X * P = diagonal d) :=
  ⟨normalCounterexampleA, normalCounterexampleX, normalCounterexampleA_not_realDiagonalizable, by
    rw [genWedderburn_normalCounterexample]
    exact normalCounterexampleB_realDiagonalizable⟩

/-! #### $\mathbb{R}$-Diagonalizable Counterexample -/

/-- The upper triangular $3 \times 3$ matrix $A = \begin{bmatrix} 1 & 4 & 0 \\ 0 & 2 & 4 \\
0 & 0 & 3 \end{bmatrix}$, diagonalizable over $\mathbb{R}$. -/
def realDiagCounterexampleA : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 4, 0; 0, 2, 4; 0, 0, 3]

/-- Definitional expansion of `realDiagCounterexampleA`. -/
theorem realDiagCounterexampleA_def :
    realDiagCounterexampleA = !![(1 : ℝ), 4, 0; 0, 2, 4; 0, 0, 3] := by rfl

/-- The reduction vector $X = [1, 0, 1]^T$ paired with `realDiagCounterexampleA`. -/
def realDiagCounterexampleX : Matrix (Fin 3) (Fin 1) ℝ := !![1; 0; 1]

/-- Definitional expansion of `realDiagCounterexampleX`. -/
theorem realDiagCounterexampleX_def :
    realDiagCounterexampleX = !![(1 : ℝ); 0; 1] := by rfl

/-- The matrix `realDiagCounterexampleA` is diagonalizable over $\mathbb{R}$. -/
theorem realDiagCounterexampleA_realDiagonalizable :
    ∃ (P : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ),
      IsUnit P ∧ P⁻¹ * realDiagCounterexampleA * P = diagonal d := by
  let P : Matrix (Fin 3) (Fin 3) ℝ := !![1, 4, 8; 0, 1, 4; 0, 0, 1]
  let d : Fin 3 → ℝ := ![1, 2, 3]
  have hdet : P.det = 1 := by
    simp [P, det_fin_three]
  have hP : IsUnit P := by
    rw [isUnit_iff_isUnit_det, hdet]
    exact isUnit_one
  have hAP : realDiagCounterexampleA * P = P * diagonal d := by
    rw [realDiagCounterexampleA_def]
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_diagonal, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [P, d] <;> norm_num
  refine ⟨P, d, hP, ?_⟩
  calc P⁻¹ * realDiagCounterexampleA * P
      = P⁻¹ * (realDiagCounterexampleA * P) := by rw [Matrix.mul_assoc]
    _ = P⁻¹ * (P * diagonal d) := by rw [hAP]
    _ = (P⁻¹ * P) * diagonal d := by rw [Matrix.mul_assoc]
    _ = diagonal d := by
        rw [Matrix.nonsing_inv_mul P (isUnit_iff_isUnit_det P |>.mp hP), Matrix.one_mul]

/-- The generalized Wedderburn rank reduction of `realDiagCounterexampleA` by
`realDiagCounterexampleX` is not diagonalizable over $\mathbb{R}$. -/
theorem genWedderburn_realDiagCounterexample_not_realDiagonalizable :
    ¬ ∃ (P : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ),
      IsUnit P ∧
        P⁻¹ * genWedderburn realDiagCounterexampleA realDiagCounterexampleX
          realDiagCounterexampleX * P = diagonal d := by
  have hB : genWedderburn realDiagCounterexampleA realDiagCounterexampleX
      realDiagCounterexampleX =
      (4⁻¹ : ℝ) • !![3, 12, -3; -4, -8, 4; -3, -12, 3] := by
    rw [genWedderburn_def, realDiagCounterexampleA_def, realDiagCounterexampleX_def]
    let A₀ : Matrix (Fin 3) (Fin 3) ℝ := !![1, 4, 0; 0, 2, 4; 0, 0, 3]
    let X₀ : Matrix (Fin 3) (Fin 1) ℝ := !![1; 0; 1]
    change A₀ - A₀ * X₀ * (X₀ᴴ * A₀ * X₀).pinv * (X₀ᴴ * A₀) = _
    have hAX : A₀ * X₀ = !![1; 4; 3] := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases j
      fin_cases i <;> simp [A₀, X₀]
    have hXA : X₀ᴴ * A₀ = !![1, 4, 3] := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i
      fin_cases j <;> simp [A₀, X₀]
    have hXAX : X₀ᴴ * A₀ * X₀ = !![(4 : ℝ)] := by
      rw [Matrix.mul_assoc, hAX]
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i; fin_cases j
      simp [X₀]; norm_num
    rw [hXAX, pinv_fin_one_real (by norm_num : (4 : ℝ) ≠ 0), hAX, hXA]
    ext i j
    rw [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.mul_apply, Fin.sum_univ_one]
    fin_cases i <;> fin_cases j <;> simp [A₀] <;> norm_num
  rintro ⟨P, d, hP, hdiag⟩
  rw [hB] at hdiag
  have hnn := trace_sq_nonneg_of_realDiagonalizable hP hdiag
  have htr : (((4⁻¹ : ℝ) • !![(3 : ℝ), 12, -3; -4, -8, 4; -3, -12, 3]) *
      ((4⁻¹ : ℝ) • !![(3 : ℝ), 12, -3; -4, -8, 4; -3, -12, 3])).trace = -23 / 4 := by
    rw [Matrix.trace, Fin.sum_univ_three]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three]
    simp
    norm_num
  linarith

/-- The generalized Wedderburn rank reduction of a matrix diagonalizable over $\mathbb{R}$ by
$X = Y$ need not be diagonalizable over $\mathbb{R}$. -/
theorem exists_realDiagonalizable_genWedderburn_not_realDiagonalizable :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (X : Matrix (Fin 3) (Fin 1) ℝ),
      (∃ (P : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ),
        IsUnit P ∧ P⁻¹ * A * P = diagonal d) ∧
      (¬ ∃ (P : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ),
        IsUnit P ∧ P⁻¹ * genWedderburn A X X * P = diagonal d) :=
  ⟨realDiagCounterexampleA, realDiagCounterexampleX,
    realDiagCounterexampleA_realDiagonalizable,
    genWedderburn_realDiagCounterexample_not_realDiagonalizable⟩

/-! #### Nilpotent Counterexample -/

/-- The $4 \times 4$ nilpotent Jordan block. -/
def nilpotentCounterexampleA : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0]

/-- Definitional expansion of `nilpotentCounterexampleA`. -/
theorem nilpotentCounterexampleA_def :
    nilpotentCounterexampleA = !![(0 : ℝ), 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0] := by rfl

/-- The reduction vector $X = [1, 1, 1, 0]^T$ paired with `nilpotentCounterexampleA`. -/
def nilpotentCounterexampleX : Matrix (Fin 4) (Fin 1) ℝ := !![1; 1; 1; 0]

/-- Definitional expansion of `nilpotentCounterexampleX`. -/
theorem nilpotentCounterexampleX_def :
    nilpotentCounterexampleX = !![(1 : ℝ); 1; 1; 0] := by rfl

/-- The reduced matrix
$\frac{1}{2} \begin{bmatrix} 0 & 1 & -1 & -1 \\ 0 & -1 & 1 & -1 \\
0 & 0 & 0 & 2 \\ 0 & 0 & 0 & 0 \end{bmatrix}$. -/
def nilpotentCounterexampleB : Matrix (Fin 4) (Fin 4) ℝ :=
  (2⁻¹ : ℝ) • !![0, 1, -1, -1; 0, -1, 1, -1; 0, 0, 0, 2; 0, 0, 0, 0]

/-- Definitional expansion of `nilpotentCounterexampleB`. -/
theorem nilpotentCounterexampleB_def :
    nilpotentCounterexampleB =
      (2⁻¹ : ℝ) • !![(0 : ℝ), 1, -1, -1; 0, -1, 1, -1; 0, 0, 0, 2; 0, 0, 0, 0] := by rfl

/-- The matrix `nilpotentCounterexampleA` is nilpotent ($A^4 = 0$). -/
theorem isNilpotent_nilpotentCounterexampleA : IsNilpotent nilpotentCounterexampleA := by
  refine ⟨4, ?_⟩
  rw [nilpotentCounterexampleA_def]
  let A₀ : Matrix (Fin 4) (Fin 4) ℝ := !![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0]
  change A₀ ^ 4 = 0
  have h2 : A₀ ^ 2 = !![0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0] := by
    rw [sq]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [A₀]
  have h4 : A₀ ^ 4 = (A₀ ^ 2) ^ 2 := by rw [← pow_mul]
  rw [h4, h2, sq]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp

/-- The generalized Wedderburn rank reduction of `nilpotentCounterexampleA` by
`nilpotentCounterexampleX` equals `nilpotentCounterexampleB`. -/
theorem genWedderburn_nilpotentCounterexample :
    genWedderburn nilpotentCounterexampleA nilpotentCounterexampleX nilpotentCounterexampleX =
      nilpotentCounterexampleB := by
  rw [genWedderburn_def, nilpotentCounterexampleA_def, nilpotentCounterexampleX_def,
    nilpotentCounterexampleB_def]
  let A₀ : Matrix (Fin 4) (Fin 4) ℝ := !![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0]
  let X₀ : Matrix (Fin 4) (Fin 1) ℝ := !![1; 1; 1; 0]
  change A₀ - A₀ * X₀ * (X₀ᴴ * A₀ * X₀).pinv * (X₀ᴴ * A₀) = _
  have hAX : A₀ * X₀ = !![1; 1; 0; 0] := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases j
    fin_cases i <;> simp [A₀, X₀]
  have hXA : X₀ᴴ * A₀ = !![0, 1, 1, 1] := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i
    fin_cases j <;> simp [A₀, X₀]
  have hXAX : X₀ᴴ * A₀ * X₀ = !![(2 : ℝ)] := by
    rw [Matrix.mul_assoc, hAX]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i; fin_cases j
    simp [X₀]; norm_num
  rw [hXAX, pinv_fin_one_real (by norm_num : (2 : ℝ) ≠ 0), hAX, hXA]
  ext i j
  rw [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.mul_apply, Fin.sum_univ_one]
  fin_cases i <;> fin_cases j <;> simp [A₀] <;> norm_num

/-- The reduced matrix `nilpotentCounterexampleB` is not nilpotent (it has eigenvalue $-1/2$). -/
theorem not_isNilpotent_genWedderburn_nilpotentCounterexample :
    ¬ IsNilpotent (genWedderburn nilpotentCounterexampleA
      nilpotentCounterexampleX nilpotentCounterexampleX) := by
  rw [genWedderburn_nilpotentCounterexample]
  let v : Fin 4 → ℝ := ![1, -1, 0, 0]
  have heig : nilpotentCounterexampleB *ᵥ v = (-2⁻¹ : ℝ) • v := by
    rw [nilpotentCounterexampleB_def]
    ext i
    fin_cases i <;> simp [v, mulVec, dotProduct, Fin.sum_univ_four]
  have hpow : ∀ n : ℕ, (nilpotentCounterexampleB ^ n) *ᵥ v = (-2⁻¹ : ℝ) ^ n • v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, heig, smul_smul, ← pow_succ]
  rintro ⟨n, hn⟩
  have h0 : (-2⁻¹ : ℝ) ^ n • v = 0 := by
    rw [← hpow n, hn, zero_mulVec]
  have h00 := congr_fun h0 0
  simp [v] at h00

/-- The generalized Wedderburn rank reduction of a nilpotent matrix by $X = Y$ need not be
nilpotent. -/
theorem exists_isNilpotent_genWedderburn_not_isNilpotent :
    ∃ (A : Matrix (Fin 4) (Fin 4) ℝ) (X : Matrix (Fin 4) (Fin 1) ℝ),
      IsNilpotent A ∧ ¬ IsNilpotent (genWedderburn A X X) :=
  ⟨nilpotentCounterexampleA, nilpotentCounterexampleX,
    isNilpotent_nilpotentCounterexampleA,
    not_isNilpotent_genWedderburn_nilpotentCounterexample⟩

end Counterexamples

end InheritedProperties

/-! ### Lattice of Commuting Projections -/

section CommutingProjections

section AlgebraicLattice

variable {R m : Type*} [CommRing R] [Fintype m]

private lemma mulVec_eq_self_of_mem_range_idem {P : Matrix m m R} (hP : IsIdempotentElem P)
    {v : m → R} (hv : v ∈ LinearMap.range P.mulVecLin) : P *ᵥ v = v := by
  rcases hv with ⟨u, rfl⟩
  rw [mulVecLin_apply, mulVec_mulVec, hP.eq]

/-- The product $PQ$ of two commuting projections $P$ and $Q$ is a projection. -/
theorem isIdempotentElem_mul_of_commute {P Q : Matrix m m R}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQ : P * Q = Q * P) :
    IsIdempotentElem (P * Q) := by
  rw [IsIdempotentElem]
  calc (P * Q) * (P * Q)
      = P * (Q * P) * Q := by simp only [Matrix.mul_assoc]
    _ = P * (P * Q) * Q := by rw [← hPQ]
    _ = (P * P) * (Q * Q) := by simp only [Matrix.mul_assoc]
    _ = P * Q := by rw [hP.eq, hQ.eq]

/-- For commuting projections $P$ and $Q$, the join $P + Q - PQ$ is a projection. -/
theorem isIdempotentElem_join_of_commute {P Q : Matrix m m R}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQ : P * Q = Q * P) :
    IsIdempotentElem (P + Q - P * Q) := by
  have hPPQ : P * (P * Q) = P * Q := by rw [← Matrix.mul_assoc, hP.eq]
  have hQPQ : Q * (P * Q) = P * Q := by rw [← Matrix.mul_assoc, ← hPQ, Matrix.mul_assoc, hQ.eq]
  have hPQP : P * Q * P = P * Q := by rw [Matrix.mul_assoc, ← hPQ, ← Matrix.mul_assoc, hP.eq]
  have hPQQ : P * Q * Q = P * Q := by rw [Matrix.mul_assoc, hQ.eq]
  have hPQPQ : P * Q * (P * Q) = P * Q := (isIdempotentElem_mul_of_commute hP hQ hPQ).eq
  rw [IsIdempotentElem]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, hP.eq, hQ.eq,
    ← hPQ, hPPQ, hQPQ, hPQP, hPQQ, hPQPQ]
  abel

/-- For commuting projections $P$ and $Q$, $\mathcal{C}(P + Q - PQ) = \mathcal{C}(P) +
\mathcal{C}(Q)$. -/
theorem range_join_of_commute {P Q : Matrix m m R}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQ : P * Q = Q * P) :
    LinearMap.range (P + Q - P * Q).mulVecLin =
      LinearMap.range P.mulVecLin ⊔ LinearMap.range Q.mulVecLin := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rintro _ ⟨x, rfl⟩
    have hsplit : (P + Q - P * Q) *ᵥ x = P *ᵥ x + Q *ᵥ (x - P *ᵥ x) := by
      simp only [sub_mulVec, add_mulVec, mulVec_sub, mulVec_mulVec, hPQ]
      abel
    rw [mulVecLin_apply, hsplit]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x - P *ᵥ x, rfl⟩
  · intro v hv
    have hPv : P *ᵥ v = v := mulVec_eq_self_of_mem_range_idem hP hv
    refine ⟨v, ?_⟩
    rw [mulVecLin_apply, sub_mulVec, add_mulVec, hPQ, ← mulVec_mulVec, hPv]
    abel
  · intro v hv
    have hQv : Q *ᵥ v = v := mulVec_eq_self_of_mem_range_idem hQ hv
    refine ⟨v, ?_⟩
    rw [mulVecLin_apply, sub_mulVec, add_mulVec, ← mulVec_mulVec, hQv]
    abel

/-- For commuting projections $P$ and $Q$, $\mathcal{N}(P + Q - PQ) = \mathcal{N}(P) \cap
\mathcal{N}(Q)$. -/
theorem ker_join_of_commute {P Q : Matrix m m R}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQ : P * Q = Q * P) :
    LinearMap.ker (P + Q - P * Q).mulVecLin =
      LinearMap.ker P.mulVecLin ⊓ LinearMap.ker Q.mulVecLin := by
  ext v
  simp only [Submodule.mem_inf, LinearMap.mem_ker, mulVecLin_apply]
  constructor
  · intro hv
    have h1 : P * (P + Q - P * Q) = P := by
      rw [Matrix.mul_sub, Matrix.mul_add, hP.eq, ← Matrix.mul_assoc, hP.eq, add_sub_cancel_right]
    have h2 : Q * (P + Q - P * Q) = Q := by
      rw [Matrix.mul_sub, Matrix.mul_add, hQ.eq, ← Matrix.mul_assoc, ← hPQ, Matrix.mul_assoc,
        hQ.eq, add_sub_cancel_left]
    exact ⟨by rw [← h1, ← mulVec_mulVec, hv, mulVec_zero],
      by rw [← h2, ← mulVec_mulVec, hv, mulVec_zero]⟩
  · rintro ⟨hPv, hQv⟩
    rw [sub_mulVec, add_mulVec, hPv, hQv, ← mulVec_mulVec, hQv, mulVec_zero, add_zero, sub_zero]

/-- For commuting projections $P$ and $Q$, $\mathcal{C}(PQ) = \mathcal{C}(P) \cap
\mathcal{C}(Q)$. -/
theorem range_meet_of_commute {P Q : Matrix m m R}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQ : P * Q = Q * P) :
    LinearMap.range (P * Q).mulVecLin =
      LinearMap.range P.mulVecLin ⊓ LinearMap.range Q.mulVecLin := by
  ext v
  simp only [Submodule.mem_inf]
  constructor
  · rintro ⟨x, rfl⟩
    rw [mulVecLin_apply]
    refine ⟨⟨Q *ᵥ x, by rw [mulVecLin_apply, mulVec_mulVec]⟩,
      ⟨P *ᵥ x, by rw [mulVecLin_apply, mulVec_mulVec, ← hPQ]⟩⟩
  · rintro ⟨hvP, hvQ⟩
    refine ⟨v, ?_⟩
    rw [mulVecLin_apply, ← mulVec_mulVec, mulVec_eq_self_of_mem_range_idem hQ hvQ,
      mulVec_eq_self_of_mem_range_idem hP hvP]

/-- For matrices $P$ and $Q$ with $Q$ idempotent and $PQ = QP$,
$\mathcal{N}(PQ) = \mathcal{N}(P) + \mathcal{N}(Q)$. -/
theorem ker_meet_of_commute {P Q : Matrix m m R}
    (hQ : IsIdempotentElem Q) (hPQ : P * Q = Q * P) :
    LinearMap.ker (P * Q).mulVecLin =
      LinearMap.ker P.mulVecLin ⊔ LinearMap.ker Q.mulVecLin := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · intro v hv
    rw [LinearMap.mem_ker, mulVecLin_apply] at hv
    have hQv : Q *ᵥ v ∈ LinearMap.ker P.mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, hv]
    have hsub : v - Q *ᵥ v ∈ LinearMap.ker Q.mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, mulVec_mulVec, hQ.eq, sub_self]
    simpa only [add_sub_cancel] using Submodule.add_mem_sup hQv hsub
  · intro v hv
    rw [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
    rw [hPQ, ← mulVec_mulVec, hv, mulVec_zero]
  · intro v hv
    rw [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
    rw [← mulVec_mulVec, hv, mulVec_zero]

end AlgebraicLattice

section PinvLattice

variable {R m : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R] [Fintype m]

private lemma eq_obliqueProj_pinv_of_range_ker {E M : Matrix m m R}
    (hE : IsIdempotentElem E)
    (hr : LinearMap.range M.mulVecLin = LinearMap.range E.mulVecLin)
    (hk : LinearMap.ker M.mulVecLin = LinearMap.ker E.mulVecLin) :
    E = (M * M.pinv) * ((M.pinv * M) * (M * M.pinv)).pinv * (M.pinv * M) := by
  let S := M * M.pinv
  let T := M.pinv * M
  have hTh : Tᴴ = T := (isHermitian_pinv_mul M).eq
  have hcompl : IsCompl (LinearMap.range S.mulVecLin) (LinearMap.ker Tᴴ.mulVecLin) := by
    rw [hTh, range_mul_pinv M, ker_pinv_mul M, hr, hk]
    exact isIdempotentElem_isCompl_range_ker hE
  obtain ⟨hId, hrP, hkP⟩ := obliqueProj_of_isCompl hcompl
  have heq : E = obliqueProj S T :=
    eq_of_isIdempotentElem_of_range_eq_of_ker_eq hE hId
      (by rw [hrP, range_mul_pinv M, hr])
      (by rw [hkP, hTh, ker_pinv_mul M, hk])
  rw [heq, obliqueProj_def, hTh]

private lemma two_ne_zero_of_starOrderedRing : (2 : R) ≠ 0 := by
  have h1 : (0 : R) ≤ 1 := by
    rw [StarOrderedRing.nonneg_iff]
    exact AddSubmonoid.subset_closure ⟨1, by simp⟩
  have h1pos : (0 : R) < 1 := lt_of_le_of_ne h1 zero_ne_one
  have h2pos : (0 : R) < (2 : R) := by
    rw [show (2 : R) = 1 + 1 by norm_num]
    exact add_pos h1pos h1pos
  exact ne_of_gt h2pos

private lemma range_and_ker_add_eq_join {P Q : Matrix m m R}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQ : P * Q = Q * P) :
    LinearMap.range (P + Q).mulVecLin = LinearMap.range (P + Q - P * Q).mulVecLin ∧
      LinearMap.ker (P + Q).mulVecLin = LinearMap.ker (P + Q - P * Q).mulVecLin := by
  classical
  have h2ne : (2 : R) ≠ 0 := two_ne_zero_of_starOrderedRing
  let J := P + Q - P * Q
  let K : Matrix m m R := 1 - (2 : R)⁻¹ • (P * Q)
  have hadd_mul_PQ : (P + Q) * (P * Q) = (2 : R) • (P * Q) := by
    rw [Matrix.add_mul, ← Matrix.mul_assoc, hP.eq, ← Matrix.mul_assoc, ← hPQ, Matrix.mul_assoc,
      hQ.eq, two_smul]
  have hPQ_mul_add : (P * Q) * (P + Q) = (2 : R) • (P * Q) := by
    rw [Matrix.mul_add, Matrix.mul_assoc, ← hPQ, ← Matrix.mul_assoc, hP.eq, Matrix.mul_assoc,
      hQ.eq, two_smul]
  have h1 : (P + Q) * K = J := by
    simp only [K, J, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hadd_mul_PQ, smul_smul,
      inv_mul_cancel₀ h2ne, one_smul]
  have h2 : K * (P + Q) = J := by
    simp only [K, J, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hPQ_mul_add, smul_smul,
      inv_mul_cancel₀ h2ne, one_smul]
  have h3 : (P + Q) * J = P + Q := by
    simp only [J, Matrix.mul_sub, Matrix.mul_add, Matrix.add_mul, hP.eq, hQ.eq, ← hPQ]
    rw [show P * (P * Q) = P * Q by rw [← Matrix.mul_assoc, hP.eq],
      show Q * (P * Q) = P * Q by rw [← Matrix.mul_assoc, ← hPQ, Matrix.mul_assoc, hQ.eq]]
    abel
  have h4 : J * (P + Q) = P + Q := by
    simp only [J, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, hP.eq, hQ.eq, ← hPQ]
    rw [show P * Q * P = P * Q by rw [Matrix.mul_assoc, ← hPQ, ← Matrix.mul_assoc, hP.eq],
      show P * Q * Q = P * Q by rw [Matrix.mul_assoc, hQ.eq]]
    abel
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨(P + Q) *ᵥ x, by rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, h4]⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨K *ᵥ x, by rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, h1]⟩
  · intro v hv
    rw [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
    change J *ᵥ v = 0
    rw [← h2, ← mulVec_mulVec, hv, mulVec_zero]
  · intro v hv
    rw [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
    change J *ᵥ v = 0 at hv
    rw [← h3, ← mulVec_mulVec, hv, mulVec_zero]

/-- For commuting projections $P$ and $Q$, the join $P + Q - PQ$ equals $S(TS)^+T$ where
$S = (P + Q)(P + Q)^+$ and $T = (P + Q)^+(P + Q)$. -/
theorem join_eq_obliqueProj_pinv {P Q : Matrix m m R}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQ : P * Q = Q * P) :
    let S := (P + Q) * (P + Q).pinv
    let T := (P + Q).pinv * (P + Q)
    P + Q - P * Q = S * (T * S).pinv * T := by
  obtain ⟨hr, hk⟩ := range_and_ker_add_eq_join hP hQ hPQ
  exact eq_obliqueProj_pinv_of_range_ker (isIdempotentElem_join_of_commute hP hQ hPQ) hr hk

/-- For commuting projections $P$ and $Q$, the meet $PQ$ equals $S(TS)^+T$ where
$S = (PQ)(PQ)^+$ and $T = (PQ)^+(PQ)$. -/
theorem meet_eq_obliqueProj_pinv {P Q : Matrix m m R}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQ : P * Q = Q * P) :
    let S := (P * Q) * (P * Q).pinv
    let T := (P * Q).pinv * (P * Q)
    P * Q = S * (T * S).pinv * T :=
  eq_obliqueProj_pinv_of_range_ker (isIdempotentElem_mul_of_commute hP hQ hPQ) rfl rfl

private lemma mul_pinv_eq_pinv_mul_of_isHermitian {M : Matrix m m R} (hM : M.IsHermitian) :
    M * M.pinv = M.pinv * M := by
  refine eq_of_isIdempotentElem_of_range_eq_of_ker_eq
    (isIdempotentElem_mul_pinv M) (isIdempotentElem_pinv_mul M) ?_ ?_
  · rw [range_mul_pinv, range_pinv_mul, hM.eq]
  · rw [ker_mul_pinv, ker_pinv_mul, hM.eq]

/-- For commuting orthogonal projections $P$ and $Q$, both $P + Q$ and $PQ$ satisfy
$M M^+ = M^+ M$, and the join and meet simplify to $P + Q - PQ = (P + Q)(P + Q)^+$ and
$PQ = (PQ)(PQ)^+$. -/
theorem orthProj_meet_and_join {P Q : Matrix m m R}
    (hP : IsOrthProjection P) (hQ : IsOrthProjection Q) (hPQ : P * Q = Q * P) :
    (P + Q) * (P + Q).pinv = (P + Q).pinv * (P + Q) ∧
      P + Q - P * Q = (P + Q) * (P + Q).pinv ∧
      (P * Q) * (P * Q).pinv = (P * Q).pinv * (P * Q) ∧
      P * Q = (P * Q) * (P * Q).pinv := by
  have hadd_herm : (P + Q).IsHermitian := by
    rw [IsHermitian, conjTranspose_add, hP.isHermitian.eq, hQ.isHermitian.eq]
  have hmul_herm : (P * Q).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, hQ.isHermitian.eq, hP.isHermitian.eq, hPQ]
  have hadd_comm : (P + Q) * (P + Q).pinv = (P + Q).pinv * (P + Q) :=
    mul_pinv_eq_pinv_mul_of_isHermitian hadd_herm
  have hmul_comm : (P * Q) * (P * Q).pinv = (P * Q).pinv * (P * Q) :=
    mul_pinv_eq_pinv_mul_of_isHermitian hmul_herm
  have hjoin : P + Q - P * Q = (P + Q) * (P + Q).pinv := by
    have hj := join_eq_obliqueProj_pinv hP.isIdempotentElem hQ.isIdempotentElem hPQ
    dsimp only at hj
    rw [hj, ← hadd_comm]
    have hSorth : IsOrthProjection ((P + Q) * (P + Q).pinv) := isOrthProjection_mul_pinv (P + Q)
    rw [hSorth.mul_self, hSorth.pinv_eq_self, hSorth.mul_self, hSorth.mul_self]
  have hmeet : P * Q = (P * Q) * (P * Q).pinv := by
    have hPQorth : IsOrthProjection (P * Q) := by
      rw [isOrthProjection_def]
      exact ⟨isIdempotentElem_mul_of_commute hP.isIdempotentElem hQ.isIdempotentElem hPQ,
        hmul_herm⟩
    rw [hPQorth.pinv_eq_self, hPQorth.mul_self]
  exact ⟨hadd_comm, hjoin, hmul_comm, hmeet⟩

end PinvLattice

end CommutingProjections

/-! ### Complementary Projection Products -/

section ComplementaryProjections

variable {R m p q s t : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype p] [Fintype q] [Fintype s] [Fintype t]

/-- If two oblique projections are complementary ($A(B^*A)^+B^* + C(D^*C)^+D^* = I$), then the
associated products $AA^*BB^*$ and $CC^*DD^*$ annihilate each other in both orders. -/
theorem mul_eq_zero_of_obliqueProj_add_eq_one [DecidableEq m]
    {A : Matrix m p R} {B : Matrix m q R} {C : Matrix m s R} {D : Matrix m t R}
    (h : obliqueProj A B + obliqueProj C D = 1) :
    (A * Aᴴ * B * Bᴴ) * (C * Cᴴ * D * Dᴴ) = 0 ∧
      (C * Cᴴ * D * Dᴴ) * (A * Aᴴ * B * Bᴴ) = 0 := by
  let P := obliqueProj A B
  let Q := obliqueProj C D
  let S := A * Aᴴ * B * Bᴴ
  let T := C * Cᴴ * D * Dᴴ
  have hP : IsIdempotentElem P := isIdempotentElem_obliqueProj A B
  have hPQ0 : P * Q = 0 := by
    have hQeq : Q = 1 - P := eq_sub_of_add_eq' h
    rw [hQeq, Matrix.mul_sub, Matrix.mul_one, hP.eq, sub_self]
  have hQP0 : Q * P = 0 := by
    have hQeq : Q = 1 - P := eq_sub_of_add_eq' h
    rw [hQeq, Matrix.sub_mul, Matrix.one_mul, hP.eq, sub_self]
  refine ⟨Matrix.toLin'.injective (LinearMap.ext fun v ↦ ?_),
    Matrix.toLin'.injective (LinearMap.ext fun v ↦ ?_)⟩
  · rw [toLin'_apply, toLin'_apply, zero_mulVec, ← mulVec_mulVec]
    have hTv : T *ᵥ v ∈ LinearMap.range Q.mulVecLin := by
      rw [range_obliqueProj_eq_range_quad]; exact ⟨v, rfl⟩
    rcases hTv with ⟨w, hw⟩
    have hker : T *ᵥ v ∈ LinearMap.ker S.mulVecLin := by
      rw [← ker_obliqueProj_eq_ker_quad, LinearMap.mem_ker, mulVecLin_apply, ← hw,
        mulVecLin_apply, mulVec_mulVec, hPQ0, zero_mulVec]
    exact hker
  · rw [toLin'_apply, toLin'_apply, zero_mulVec, ← mulVec_mulVec]
    have hSv : S *ᵥ v ∈ LinearMap.range P.mulVecLin := by
      rw [range_obliqueProj_eq_range_quad]; exact ⟨v, rfl⟩
    rcases hSv with ⟨w, hw⟩
    have hker : S *ᵥ v ∈ LinearMap.ker T.mulVecLin := by
      rw [← ker_obliqueProj_eq_ker_quad, LinearMap.mem_ker, mulVecLin_apply, ← hw,
        mulVecLin_apply, mulVec_mulVec, hQP0, zero_mulVec]
    exact hker

/-- Conversely, if $AA^*BB^*$ and $CC^*DD^*$ annihilate each other in both orders and the ranks
of $B^*A$ and $D^*C$ are complementary, then $A(B^*A)^+B^* + C(D^*C)^+D^* = I$. -/
theorem obliqueProj_add_eq_one_of_mul_eq_zero_of_rank_add [DecidableEq m]
    {A : Matrix m p R} {B : Matrix m q R} {C : Matrix m s R} {D : Matrix m t R}
    (hST : (A * Aᴴ * B * Bᴴ) * (C * Cᴴ * D * Dᴴ) = 0)
    (hTS : (C * Cᴴ * D * Dᴴ) * (A * Aᴴ * B * Bᴴ) = 0)
    (hrank : (Bᴴ * A).rank + (Dᴴ * C).rank = Fintype.card m) :
    obliqueProj A B + obliqueProj C D = 1 := by
  let P := obliqueProj A B
  let Q := obliqueProj C D
  let S := A * Aᴴ * B * Bᴴ
  let T := C * Cᴴ * D * Dᴴ
  have hP : IsIdempotentElem P := isIdempotentElem_obliqueProj A B
  have hQ : IsIdempotentElem Q := isIdempotentElem_obliqueProj C D
  have hPQ0 : P * Q = 0 := by
    refine Matrix.toLin'.injective (LinearMap.ext fun v ↦ ?_)
    rw [toLin'_apply, toLin'_apply, zero_mulVec, ← mulVec_mulVec]
    have hQv : Q *ᵥ v ∈ LinearMap.range T.mulVecLin := by
      rw [← range_obliqueProj_eq_range_quad]; exact ⟨v, rfl⟩
    rcases hQv with ⟨w, hw⟩
    have hker : Q *ᵥ v ∈ LinearMap.ker P.mulVecLin := by
      rw [ker_obliqueProj_eq_ker_quad, LinearMap.mem_ker, mulVecLin_apply, ← hw,
        mulVecLin_apply, mulVec_mulVec, hST, zero_mulVec]
    exact hker
  have hQP0 : Q * P = 0 := by
    refine Matrix.toLin'.injective (LinearMap.ext fun v ↦ ?_)
    rw [toLin'_apply, toLin'_apply, zero_mulVec, ← mulVec_mulVec]
    have hPv : P *ᵥ v ∈ LinearMap.range S.mulVecLin := by
      rw [← range_obliqueProj_eq_range_quad]; exact ⟨v, rfl⟩
    rcases hPv with ⟨w, hw⟩
    have hker : P *ᵥ v ∈ LinearMap.ker Q.mulVecLin := by
      rw [ker_obliqueProj_eq_ker_quad, LinearMap.mem_ker, mulVecLin_apply, ← hw,
        mulVecLin_apply, mulVec_mulVec, hTS, zero_mulVec]
    exact hker
  have hcomm : P * Q = Q * P := hPQ0.trans hQP0.symm
  have hId : IsIdempotentElem (P + Q) := by
    simpa only [hPQ0, sub_zero] using isIdempotentElem_join_of_commute hP hQ hcomm
  have hrange : LinearMap.range (P + Q).mulVecLin =
      LinearMap.range P.mulVecLin ⊔ LinearMap.range Q.mulVecLin := by
    simpa only [hPQ0, sub_zero] using range_join_of_commute hP hQ hcomm
  have hdisj : Disjoint (LinearMap.range P.mulVecLin) (LinearMap.range Q.mulVecLin) := by
    rw [Submodule.disjoint_def]
    intro v hvP hvQ
    have hPv : P *ᵥ v = v := mulVec_eq_self_of_mem_range_idem hP hvP
    have hQv : Q *ᵥ v = v := mulVec_eq_self_of_mem_range_idem hQ hvQ
    calc v = P *ᵥ v := hPv.symm
      _ = P *ᵥ (Q *ᵥ v) := by rw [hQv]
      _ = (P * Q) *ᵥ v := by rw [mulVec_mulVec]
      _ = 0 := by rw [hPQ0, zero_mulVec]
  have hfin : Module.finrank R (LinearMap.range (P + Q).mulVecLin) =
      Module.finrank R (m → R) := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range P.mulVecLin) (LinearMap.range Q.mulVecLin)
    rw [hdisj.eq_bot, finrank_bot, add_zero, ← hrange] at hsum
    change Module.finrank R (LinearMap.range (P + Q).mulVecLin) = P.rank + Q.rank at hsum
    rw [hsum, rank_obliqueProj, rank_obliqueProj, hrank, Module.finrank_pi]
  have htop : LinearMap.range (P + Q).mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq hfin
  refine Matrix.toLin'.injective (LinearMap.ext fun v ↦ ?_)
  rw [toLin'_apply, toLin'_apply, one_mulVec]
  exact mulVec_eq_self_of_mem_range_idem hId (htop ▸ Submodule.mem_top)

end ComplementaryProjections

end Papers.arxiv_2406_03992
