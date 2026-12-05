module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oskar Kędzierski, "The Reverse Order Law and the Riccati Equation", arXiv:2409.09035 (v1),
https://arxiv.org/abs/2409.09035. Original paper copyright (c) 2024 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv-2409.09035/README.md. -/

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Papers.arxiv_2409_09035.Uniqueness

/-!
# Stability, Maximality Predicates, and Hermitian Riccati Solutions

Formalizes the definitions, Hermitian solution characterization (`solutions.tex:3-15`, repaired),
and the invertible-pseudoinverse identity from Section 8 (*Stabilizing and Maximal Solutions*) of
Oskar Kędzierski, *The Reverse Order Law and the Riccati Equation* (`arXiv:2409.09035v1`,
<https://arxiv.org/abs/2409.09035>):

1. **Canonical complex embedding and stability / Loewner-maximality predicates
   (`solutions.tex:17-20`)**: `rclikeToComplex`, `IsAsymptoticallyStable`,
   `IsMaximalHermitianRiccati`, and `IsStabilizingHermitianRiccati`.
2. **Hermitian solution characterization (`solutions.tex:3-15`, repaired)**:
   `isHermitian_riccati_iff_of_eq_U` and `solutions_hermitian_decomp_erratum_counterexample`.
3. **Invertible square pseudoinverse identity**: `pinv_eq_inv_of_isUnit`.

## Source correspondence

- `solutions.tex` (`arXiv:2409.09035v1`, Section *Stabilizing and
  Maximal Solutions*):
  - Lemma (`solutions.tex:3-15`, repaired): `isHermitian_riccati_iff_of_eq_U`,
    `solutions_hermitian_decomp_erratum_counterexample`.
  - Definition (`solutions.tex:18-20`): `IsAsymptoticallyStable`,
    `IsMaximalHermitianRiccati`, `IsStabilizingHermitianRiccati`.
  - Invertible square specialization (`solutions.tex:22`): `pinv_eq_inv_of_isUnit`.

## Formalization notes

- Statement discrepancy in `solutions.tex:1-15` (`arXiv:2409.09035v1`): an indefinite Hermitian
  matrix `W = Wᴴ` has spectral decomposition `W = U * Λ * Uᴴ` with real eigenvalues of mixed signs,
  whereas its singular-value decomposition `W = U * Σ * Vᴴ` (`Σ ≥ 0`) has `V = U * diag(sgn Λ) ≠ U`.
  When `W` has both `+s` and `-s` (`s > 0`) as eigenvalues, a non-Hermitian involution `M` mixing
  the `+s` and `-s` eigenspaces can satisfy `Λ⁻¹ * M = Mᴴ * Λ⁻¹`, making `X` Hermitian even though
  `M ≠ Mᴴ` (`solutions_hermitian_decomp_erratum_counterexample`). Under positive-semidefinite
  `W` (`D.V = D.U`), the equivalence holds cleanly (`isHermitian_riccati_iff_of_eq_U`).
-/

@[expose] public section

open scoped ComplexOrder Matrix MatrixOrder
open Matrix

namespace Papers.arxiv_2409_09035

/-! ### 1. Canonical Complex Embedding and Stability / Maximality Definitions -/

section Definitions

/-- Canonical ring homomorphism embedding an `RCLike` scalar field `𝕜` into `ℂ` via real and
imaginary parts. -/
noncomputable def rclikeToComplex {𝕜 : Type*} [RCLike 𝕜] : 𝕜 →+* ℂ where
  toFun z := ⟨RCLike.re z, RCLike.im z⟩
  map_one' := by apply Complex.ext <;> simp
  map_mul' x y := by apply Complex.ext <;> simp
  map_zero' := by apply Complex.ext <;> simp
  map_add' x y := by apply Complex.ext <;> simp

/-- Real part of `rclikeToComplex z` equals `RCLike.re z`. -/
@[simp]
theorem rclikeToComplex_re {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    (rclikeToComplex z).re = RCLike.re z := rfl

/-- Imaginary part of `rclikeToComplex z` equals `RCLike.im z`. -/
@[simp]
theorem rclikeToComplex_im {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    (rclikeToComplex z).im = RCLike.im z := rfl

/-- Embedding of a real scalar via `rclikeToComplex` agrees with real-to-complex coercion. -/
@[simp]
theorem rclikeToComplex_ofReal {𝕜 : Type*} [RCLike 𝕜] (r : ℝ) :
    rclikeToComplex (r : 𝕜) = (r : ℂ) := by
  apply Complex.ext <;> simp

/-- `rclikeToComplex` preserves `star` (complex conjugation). -/
theorem map_star_rclikeToComplex {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    rclikeToComplex (star z) = star (rclikeToComplex z) := by
  apply Complex.ext <;> simp [Complex.conj_re, Complex.conj_im]

/-- `rclikeToComplex` commutes with `starRingEnd`. -/
@[simp]
theorem map_conj_rclikeToComplex {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    rclikeToComplex ((starRingEnd 𝕜) z) = (starRingEnd ℂ) (rclikeToComplex z) :=
  map_star_rclikeToComplex z

/-- `rclikeToComplex` is injective. -/
@[simp]
theorem rclikeToComplex_injective {𝕜 : Type*} [RCLike 𝕜] :
    Function.Injective (rclikeToComplex (𝕜 := 𝕜)) := by
  intro x y h
  have hre : RCLike.re x = RCLike.re y := congrArg Complex.re h
  have him : RCLike.im x = RCLike.im y := congrArg Complex.im h
  exact RCLike.ext hre him

/-- Evaluation of `rclikeToComplex` on `ℂ` is the identity function. -/
@[simp]
theorem rclikeToComplex_complex_apply (z : ℂ) : rclikeToComplex z = z := by
  apply Complex.ext <;> rfl

/-- Over `ℂ`, `rclikeToComplex` is the identity ring homomorphism. -/
theorem rclikeToComplex_complex_eq_id : rclikeToComplex (𝕜 := ℂ) = RingHom.id ℂ := by
  ext z; exact rclikeToComplex_complex_apply z

/-- A square matrix `A : Matrix n n 𝕜` is **asymptotically stable** (Hurwitz stable,
`solutions.tex:19-20`) if every complex eigenvalue `μ : ℂ` of `A.map rclikeToComplex` has strictly
negative real part `μ.re < 0`. -/
def IsAsymptoticallyStable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    (A : Matrix n n 𝕜) : Prop :=
  ∀ μ : ℂ, Module.End.HasEigenvalue (A.map rclikeToComplex).mulVecLin μ → μ.re < 0

/-- Definitional characterization of `IsAsymptoticallyStable`. -/
theorem isAsymptoticallyStable_def {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    (A : Matrix n n 𝕜) :
    IsAsymptoticallyStable A ↔
      ∀ μ : ℂ, Module.End.HasEigenvalue (A.map rclikeToComplex).mulVecLin μ → μ.re < 0 :=
  Iff.rfl

/-- Over `ℂ`, `IsAsymptoticallyStable A` is directly equivalent to `μ.re < 0` for every eigenvalue
`μ` of `A.mulVecLin`. -/
theorem isAsymptoticallyStable_complex_iff {n : Type*} [Fintype n]
    (A : Matrix n n ℂ) :
    IsAsymptoticallyStable A ↔ ∀ μ : ℂ, Module.End.HasEigenvalue A.mulVecLin μ → μ.re < 0 := by
  have hmap : A.map rclikeToComplex = A := by
    ext i j; simp
  rw [IsAsymptoticallyStable, hmap]

/-- `Xmax` is the **maximal Hermitian solution** of the Riccati equation `X * W * Wᴴ * W * X = Wᴴ`
(`solutions.tex:18-19`) if `Xmax` is a Hermitian Riccati solution and `X ≤ Xmax` in the Loewner
order for every Hermitian Riccati solution `X`. -/
def IsMaximalHermitianRiccati {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    (W Xmax : Matrix n n 𝕜) : Prop :=
  Xmax.IsHermitian ∧
    Xmax * W * Wᴴ * W * Xmax = Wᴴ ∧
    ∀ X : Matrix n n 𝕜, X.IsHermitian → X * W * Wᴴ * W * X = Wᴴ → X ≤ Xmax

/-- Definitional characterization of `IsMaximalHermitianRiccati`. -/
theorem isMaximalHermitianRiccati_def {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    (W Xmax : Matrix n n 𝕜) :
    IsMaximalHermitianRiccati W Xmax ↔
      Xmax.IsHermitian ∧
        Xmax * W * Wᴴ * W * Xmax = Wᴴ ∧
        ∀ X : Matrix n n 𝕜, X.IsHermitian → X * W * Wᴴ * W * X = Wᴴ → X ≤ Xmax :=
  Iff.rfl

/-- `X` is a **stabilizing Hermitian solution** of the Riccati equation `X * W * Wᴴ * W * X = Wᴴ`
(`solutions.tex:19-20`) if `X` is a Hermitian Riccati solution and `-(W ^ 3 * X)` is asymptotically
stable. -/
def IsStabilizingHermitianRiccati {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (W X : Matrix n n 𝕜) : Prop :=
  X.IsHermitian ∧ X * W * Wᴴ * W * X = Wᴴ ∧ IsAsymptoticallyStable (-(W ^ 3 * X))

/-- Definitional characterization of `IsStabilizingHermitianRiccati`. -/
theorem isStabilizingHermitianRiccati_def {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (W X : Matrix n n 𝕜) :
    IsStabilizingHermitianRiccati W X ↔
      X.IsHermitian ∧ X * W * Wᴴ * W * X = Wᴴ ∧ IsAsymptoticallyStable (-(W ^ 3 * X)) :=
  Iff.rfl

end Definitions

/-! ### 2. Hermitian Riccati Solutions (`solutions.tex:3-15`, Repaired) -/

section HermitianCharacterization

variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}

/-- **Hermitian Riccati solution characterization (`solutions.tex:3-15`, repaired)**: when `W` has
a unitary SVD `D` with `D.V = D.U` and `IsRiccatiBlockDiag D W M`, the Riccati solution
`X = D.U * D.pinvSigmaMatrix * M * D.Uᴴ + (1 - W.pinv * W) * Y * (1 - W.pinv * W)` is Hermitian if
and only if `M` is Hermitian and `(1 - W.pinv * W) * (Y - Yᴴ) * (1 - W.pinv * W) = 0`. -/
theorem isHermitian_riccati_iff_of_eq_U
    {D : UnitarySVD 𝕜 m m} {W : Matrix (Fin m) (Fin m) 𝕜} (hD : D.IsUnitarySVD W)
    (hVU : D.V = D.U) {M Y : Matrix (Fin m) (Fin m) 𝕜}
    (hM : IsRiccatiBlockDiag D W M) :
    (D.U * D.pinvSigmaMatrix * M * D.Uᴴ + (1 - W.pinv * W) * Y * (1 - W.pinv * W)).IsHermitian ↔
      M.IsHermitian ∧ (1 - W.pinv * W) * (Y - Yᴴ) * (1 - W.pinv * W) = 0 := by
  have hPW : W * W.pinv = W.pinv * W := by
    rw [hD.pinv_mul_eq, hD.mul_pinv_eq, hVU, hD.pinvSigmaMatrix_mul_sigmaMatrix_eq,
      hD.sigmaMatrix_mul_pinvSigmaMatrix_eq]
  let P := 1 - W.pinv * W
  have hPH : P.IsHermitian := isHermitian_one_sub_pinv_mul W
  have hS_eq :
      D.pinvSigmaMatrix = diagonal fun k : Fin m ↦ (((D.σ ⟨k.1, by omega⟩)⁻¹ : ℝ) : 𝕜) := by
    ext a b
    rw [UnitarySVD.pinvSigmaMatrix_apply, diagonal_apply]
    by_cases hab : a = b
    · subst hab
      rw [dite_eq_left rfl, ite_eq_left rfl, RCLike.ofReal_inv]
    · have hval : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
      rw [dite_eq_right hval, ite_eq_right hab]
  have hS_herm : D.pinvSigmaMatrix.IsHermitian := by
    rw [hS_eq]
    exact isHermitian_diagonal_iff.mpr fun k ↦ RCLike.conj_ofReal _
  have hMH_block : IsRiccatiBlockDiag D W Mᴴ := by
    rw [isRiccatiBlockDiag_iff]
    refine ⟨fun i j hij ↦ ?_, fun i j hne ↦ ?_, ?_⟩
    · rw [conjTranspose_apply]; exact star_eq_zero.mpr (hM.1 j i hij.symm)
    · rw [conjTranspose_apply]; exact star_eq_zero.mpr (hM.2.1 j i hne.symm)
    · have hct := congrArg Matrix.conjTranspose hM.2.2
      rw [conjTranspose_mul, isHermitian_diagonal_iff.mpr (fun i ↦ by
        by_cases hi : i.1 < W.rank <;> simp [hi])] at hct
      exact hct
  have hcomm_MH : D.pinvSigmaMatrix * Mᴴ = Mᴴ * D.pinvSigmaMatrix := by
    rw [hS_eq]
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hi : i.1 < W.rank <;> by_cases hj : j.1 < W.rank
    · by_cases hs : D.σ ⟨i.1, by omega⟩ = D.σ ⟨j.1, by omega⟩
      · rw [hs, mul_comm]
      · have h0 := hMH_block.2.1 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ hs
        have h0' : Mᴴ i j = 0 := by
          simpa only [show Fin.castLE (min_le_left m m) ⟨i.1, by omega⟩ = i from Fin.ext rfl,
            show Fin.castLE (min_le_left m m) ⟨j.1, by omega⟩ = j from Fin.ext rfl] using h0
        rw [h0', mul_zero, zero_mul]
    · rw [hMH_block.1 i j (Or.inr (not_lt.mp hj)), mul_zero, zero_mul]
    · rw [hMH_block.1 i j (Or.inl (not_lt.mp hi)), mul_zero, zero_mul]
    · rw [hMH_block.1 i j (Or.inl (not_lt.mp hi)), mul_zero, zero_mul]
  have hct_term1 :
      (D.U * D.pinvSigmaMatrix * M * D.Uᴴ)ᴴ = D.U * D.pinvSigmaMatrix * Mᴴ * D.Uᴴ := by
    calc (D.U * D.pinvSigmaMatrix * M * D.Uᴴ)ᴴ
        = D.U * (Mᴴ * D.pinvSigmaMatrixᴴ) * D.Uᴴ := by
            rw [conjTranspose_mul, Matrix.conjTranspose_conjTranspose, conjTranspose_mul,
              conjTranspose_mul]
            simp only [Matrix.mul_assoc]
      _ = D.U * D.pinvSigmaMatrix * Mᴴ * D.Uᴴ := by
            rw [hS_herm.eq, ← hcomm_MH]
            simp only [Matrix.mul_assoc]
  have hct_term2 : (P * Y * P)ᴴ = P * Yᴴ * P := by
    rw [conjTranspose_mul, conjTranspose_mul, hPH.eq, Matrix.mul_assoc]
  have hP_sub : P * (Y - Yᴴ) * P = P * Y * P - P * Yᴴ * P := by
    rw [Matrix.mul_sub P Y Yᴴ, Matrix.sub_mul (P * Y) (P * Yᴴ) P]
  constructor
  · intro hXH
    have heq :
        D.V * D.pinvSigmaMatrix * Mᴴ * D.Uᴴ + (1 - W.pinv * W) * Yᴴ * (1 - W * W.pinv) =
          D.V * D.pinvSigmaMatrix * M * D.Uᴴ + (1 - W.pinv * W) * Y * (1 - W * W.pinv) := by
      rw [hVU, hPW]
      change D.U * D.pinvSigmaMatrix * Mᴴ * D.Uᴴ + P * Yᴴ * P =
        D.U * D.pinvSigmaMatrix * M * D.Uᴴ + P * Y * P
      rw [← hct_term1, ← hct_term2, ← conjTranspose_add]
      exact hXH.eq
    obtain ⟨hMeq, hZeq⟩ := riccati_soln_unique hD hMH_block hM heq
    refine ⟨hMeq, ?_⟩
    rw [hPW] at hZeq
    change P * (Y - Yᴴ) * P = 0
    rw [hP_sub]
    exact sub_eq_zero.mpr hZeq.symm
  · rintro ⟨hMH, hYdiff⟩
    have hPYP : P * Y * P = P * Yᴴ * P := by
      have hsub : P * Y * P - P * Yᴴ * P = 0 := hP_sub ▸ hYdiff
      exact sub_eq_zero.mp hsub
    change (D.U * D.pinvSigmaMatrix * M * D.Uᴴ + P * Y * P)ᴴ =
      D.U * D.pinvSigmaMatrix * M * D.Uᴴ + P * Y * P
    rw [conjTranspose_add, hct_term1, hMH.eq, hct_term2, ← hPYP]

end HermitianCharacterization

/-! ### 3. Invertible Pseudoinverse and Hermitian Erratum Counterexample -/

section PinvEqInvAndCounterexample

/-- For any invertible square matrix `W`, its Moore–Penrose pseudoinverse equals its ordinary
inverse `W⁻¹`. -/
theorem pinv_eq_inv_of_isUnit {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {W : Matrix n n 𝕜} (hW : IsUnit W) : W.pinv = W⁻¹ := by
  have hdet : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hW
  have hWM : W * W⁻¹ = 1 := Matrix.mul_nonsing_inv W hdet
  have hMW : W⁻¹ * W = 1 := Matrix.nonsing_inv_mul W hdet
  refine (IsMoorePenroseInverse.eq_pinv ?_).symm
  rw [isMoorePenroseInverse_iff]
  refine ⟨by rw [hWM, Matrix.one_mul], by rw [hMW, Matrix.one_mul], ?_, ?_⟩
  · rw [hWM]; exact isHermitian_one
  · rw [hMW]; exact isHermitian_one

/-- Counterexample to the general Hermitian decomposition claim in `solutions.tex:3-15`
(`arXiv:2409.09035v1`): on the indefinite invertible Hermitian matrix
`W = diagonal ![(2 : ℝ), -2]` (`W = U * W * Uᴴ` with `U = 1`), the non-Hermitian involution
`M = !![√2, 1; -1, -√2]` (`M * M = 1`, `¬ M.IsHermitian`) gives a Hermitian matrix
`X = W⁻¹ * M` solving `X * W * Wᴴ * W * X = Wᴴ`. -/
theorem solutions_hermitian_decomp_erratum_counterexample :
    let W : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, -2]
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then Real.sqrt 2
        else if i = 0 ∧ j = 1 then 1
        else if i = 1 ∧ j = 0 then -1
        else -Real.sqrt 2
    let S_inv : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1 / 2, -(1 / 2)]
    let X : Matrix (Fin 2) (Fin 2) ℝ := S_inv * M
    W.IsHermitian ∧ IsUnit W ∧ M * M = 1 ∧ ¬ M.IsHermitian ∧
      X.IsHermitian ∧ X * W * Wᴴ * W * X = Wᴴ := by
  intro W M S_inv X
  have hWH : W.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [W]
  have hWU : IsUnit W := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : W.det = -4 := by norm_num [W, Matrix.det_fin_two]
    rw [hdet]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hM_sq : M * M = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two] <;>
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hM_nherm : ¬ M.IsHermitian := by
    intro hh
    have h01 := congrFun (congrFun hh 0) 1
    norm_num [M, conjTranspose_apply] at h01
  have hXH : X.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [X, S_inv, M, conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two]
  have hric : X * W * Wᴴ * W * X = Wᴴ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, S_inv, M, W, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply] <;>
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  exact ⟨hWH, hWU, hM_sq, hM_nherm, hXH, hric⟩

end PinvEqInvAndCounterexample

end Papers.arxiv_2409_09035
