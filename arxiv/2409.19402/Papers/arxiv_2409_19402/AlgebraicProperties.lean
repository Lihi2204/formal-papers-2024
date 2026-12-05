module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katherine Keegan, Elizabeth Newman,
   "Projected tensor-tensor products for efficient computation of optimal multiway data
   representations", arXiv:2409.19402v1 (2024), https://arxiv.org/abs/2409.19402, DOI:
   https://doi.org/10.1016/j.laa.2025.09.018. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19402.ProjectedProducts

/-!
# Special Considerations, Equivalent Presentations, and Algebraic Properties

Formalization of Sections 3.1–3.3 of Keegan–Newman (`arXiv:2409.19402v1`), proved under standard
Lean axioms:
1. **Special considerations (Section 3.1)**: left and right nullspace perturbations of the
   `⋆_{Q^H}'`-identity tensor (`projProd_add_mode3Prod_orth_left`,
   `projProd_projIdentity_add_orth_right`, `projProd_projIdentity_add_orth_left`), mode-`3`
   orthogonal tensor splitting (`eq_mode3Prod_proj_add_orth`), exact involution characterization
   and non-injectivity witnesses for `projConjTranspose`
   (`projConjTranspose_projConjTranspose_eq_self_iff`,
   `projConjTranspose_projConjTranspose_ne_self`,
   `projConjTranspose_projConjTranspose_add_orth_ne`, `exists_projConjTranspose_eq_and_invol_ne`),
   and the unitary `4 × 4` DFT contrast between real-preserving `starMProd dft4Mat` and
   complex-valued `projProd (firstRowsMat dft4Mat hp)ᴴ` (`dft4Mat`, `dft4Mat_mem_stiefelSet`,
   `starMProd_dft4Mat_im_eq_zero`, `exists_real_tensors_dft4Mat_projProd_nonreal`,
   `exists_real_tensors_projProd_nonreal`).
2. **Equivalent presentations (Section 3.2)**: coincidence `⋆_{Q^H} = ⋆_{Q^H}'` for square unitary
   `Q` (`starMProd_conjTranspose_eq_projProd`), column-space projection presentations via `⋆_M`
   (`projProd_firstRowsMat_eq_starMProd`, `projProd_lastRowsMat_eq_starMProd`), spatial additive
   splitting `A ⋆_M B = A ⋆_{Q^H}' B + A ⋆_{Q_⊥^H}' B` and nullspace error form
   (`starMProd_eq_projProd_add_projProd_perp`, `starMProd_eq_projProd_add_orth`), transform-domain
   slice partitioning (`mode3Prod_starMProd_firstRowsMat`, `mode3Prod_starMProd_lastRowsMat`),
   cross-block annihilation (`mode3Prod_projProd_first_lastRowsMat_eq_zero`), and the Section 3.2
   Eq. (3.7b) repair and complex counterexample (`mode3Prod_projProd_perp_firstRowsMat_eq_zero`,
   `not_mode3Prod_projProd_perp_full_eq_zero`).
3. **Algebraic properties (Section 3.3)**: tube commutativity (`projProd_tube_comm`), tensor and
   tube associativity (`projProd_assoc`, `projProd_tube_assoc`), reverse-order conjugate
   transposition (`projConjTranspose_projProd`), and the `⋆_{Q^H}'`-inverse reverse-order law
   (`IsProjInverse`, `isProjInverse_projProd`).

## Main declarations

- `Papers.arxiv_2409_19402.projProd_add_mode3Prod_orth_left`,
  `Papers.arxiv_2409_19402.projProd_projIdentity_add_orth_right`,
  `Papers.arxiv_2409_19402.projProd_projIdentity_add_orth_left`,
  `Papers.arxiv_2409_19402.eq_mode3Prod_proj_add_orth`.
- `Papers.arxiv_2409_19402.projConjTranspose_projConjTranspose_eq_self_iff`,
  `Papers.arxiv_2409_19402.projConjTranspose_projConjTranspose_ne_self`,
  `Papers.arxiv_2409_19402.projConjTranspose_projConjTranspose_add_orth_ne`,
  `Papers.arxiv_2409_19402.exists_projConjTranspose_eq_and_invol_ne`.
- `Papers.arxiv_2409_19402.dft4Mat`, `Papers.arxiv_2409_19402.dft4Mat_mem_stiefelSet`,
  `Papers.arxiv_2409_19402.starMProd_dft4Mat_im_eq_zero`,
  `Papers.arxiv_2409_19402.exists_real_tensors_dft4Mat_projProd_nonreal`,
  `Papers.arxiv_2409_19402.exists_real_tensors_projProd_nonreal`.
- `Papers.arxiv_2409_19402.starMProd_conjTranspose_eq_projProd`,
  `Papers.arxiv_2409_19402.projProd_firstRowsMat_eq_starMProd`,
  `Papers.arxiv_2409_19402.projProd_lastRowsMat_eq_starMProd`,
  `Papers.arxiv_2409_19402.starMProd_eq_projProd_add_projProd_perp`,
  `Papers.arxiv_2409_19402.starMProd_eq_projProd_add_orth`,
  `Papers.arxiv_2409_19402.mode3Prod_starMProd_firstRowsMat`,
  `Papers.arxiv_2409_19402.mode3Prod_starMProd_lastRowsMat`,
  `Papers.arxiv_2409_19402.mode3Prod_projProd_first_lastRowsMat_eq_zero`,
  `Papers.arxiv_2409_19402.mode3Prod_projProd_perp_firstRowsMat_eq_zero`,
  `Papers.arxiv_2409_19402.not_mode3Prod_projProd_perp_full_eq_zero`.
- `Papers.arxiv_2409_19402.projProd_tube_comm`, `Papers.arxiv_2409_19402.projProd_assoc`,
  `Papers.arxiv_2409_19402.projProd_tube_assoc`,
  `Papers.arxiv_2409_19402.projConjTranspose_projProd`,
  `Papers.arxiv_2409_19402.IsProjInverse`, `Papers.arxiv_2409_19402.isProjInverse_projProd`.

## Source correspondence

- Section 3.1 (Special considerations):
  - Eq. (3.1): `projProd_add_mode3Prod_orth_right` (in `ProjectedProducts.lean`),
    `projProd_add_mode3Prod_orth_left`, `projProd_projIdentity_add_orth_right`,
    `projProd_projIdentity_add_orth_left`.
  - Non-injectivity and non-involution of `⋆_{Q^H}'`-conjugate transpose:
    `projConjTranspose_add_mode3Prod_orth` (in `ProjectedProducts.lean`),
    `projConjTranspose_projConjTranspose_eq_self_iff`,
    `projConjTranspose_projConjTranspose_ne_self`,
    `projConjTranspose_projConjTranspose_add_orth_ne`, `exists_projConjTranspose_eq_and_invol_ne`.
  - DFT real-preservation under `⋆_F` vs complex-valued `⋆_{Q^H}'`-product of real
    tensors: `dft4Mat`, `dft4Mat_mem_stiefelSet`, `starMProd_dft4Mat_im_eq_zero`,
    `exists_real_tensors_dft4Mat_projProd_nonreal`, `exists_real_tensors_projProd_nonreal`.
- Section 3.2 (Equivalent presentations):
  - `M = Q^H` specialization: `starMProd_conjTranspose_eq_projProd`.
  - Eq. (3.2): `projProd_firstRowsMat_eq_starMProd`,
    `projProd_lastRowsMat_eq_starMProd`.
  - Eq. (3.3): `eq_mode3Prod_proj_add_orth`.
  - Eq. (3.4): `starMProd_eq_projProd_add_orth`.
  - Eq. (3.5): `starMProd_eq_projProd_add_projProd_perp`.
  - Eq. (3.6): `mode3Prod_starMProd_firstRowsMat`, `mode3Prod_starMProd_lastRowsMat`.
  - Eqs. (3.7a)–(3.7b): `mode3Prod_projProd_first_lastRowsMat_eq_zero`,
    `mode3Prod_projProd_perp_firstRowsMat_eq_zero`, `not_mode3Prod_projProd_perp_full_eq_zero`.
- Section 3.3 (Algebraic properties):
  - Theorem 3.1: `projProd_tube_comm`.
  - Theorem 3.2: `projProd_assoc`, `projProd_tube_assoc`, `projProd_add_left`
    (in `ProjectedProducts.lean`), `projProd_add_right` (in `ProjectedProducts.lean`).
  - Theorem 3.3: `projConjTranspose_projProd`.
  - `⋆_{Q^H}'`-inverse of a `⋆_{Q^H}'`-product: `IsProjInverse`,
    `isProjInverse_projProd`.

## Formalization notes

1. **Complementary slice annihilation row range (Section 3.2, Eq. (3.7b), `arXiv:2409.19402v1`)**:
   the second equation writes `(A ⋆_{Q_⊥^H}' B) ×₃ M_{1:n₃, :} = 0` (the full `n₃ × n₃` unitary
   transform `M`) instead of `(A ⋆_{Q_⊥^H}' B) ×₃ M_{1:p, :} = 0`. Refuted over `ℂ` (`n₃ = 2`,
   `p = 1`) by `Papers.arxiv_2409_19402.not_mode3Prod_projProd_perp_full_eq_zero`, and repaired on
   the leading `p` rows `M_{1:p, :}` by
   `Papers.arxiv_2409_19402.mode3Prod_projProd_perp_firstRowsMat_eq_zero`.
-/

public section

namespace Papers.arxiv_2409_19402

open Matrix
open scoped ComplexOrder

/-! ### 1. Special Considerations for Projected Products -/

section SpecialConsiderations

variable {n₁ m n₂ n₃ p : ℕ} {R : Type*} [Ring R] [StarRing R]

/-- Adding a nullspace perturbation `E ×₃ (I_{n₃} - Q Qᴴ)` to the left factor leaves `projProd Q`
unchanged. -/
theorem projProd_add_mode3Prod_orth_left {Q : Matrix (Fin n₃) (Fin p) R}
    (hQ : Q ∈ stiefelSet n₃ p R) (A E : Tensor3 n₁ m n₃ R) (B : Tensor3 m n₂ n₃ R) :
    projProd Q (A + mode3Prod E (1 - Q * Qᴴ)) B = projProd Q A B := by
  rw [projProd_add_left, projProd_def Q (mode3Prod E _) B,
    mode3Prod_orth_mode3Prod_conjTranspose_eq_zero hQ, facewiseProd_zero_left,
    mode3Prod_zero_left, add_zero]

/-- Any perturbation `projIdentity Q n₂ + E ×₃ (I_{n₃} - Q Qᴴ)` acts on the right under
`projProd Q` by orthogonal mode-`3` projection `×₃ (Q * Qᴴ)`. -/
theorem projProd_projIdentity_add_orth_right {Q : Matrix (Fin n₃) (Fin p) R}
    (hQ : Q ∈ stiefelSet n₃ p R) (A : Tensor3 n₁ n₂ n₃ R) (E : Tensor3 n₂ n₂ n₃ R) :
    projProd Q A (projIdentity Q n₂ + mode3Prod E (1 - Q * Qᴴ)) = mode3Prod A (Q * Qᴴ) := by
  rw [projProd_add_mode3Prod_orth_right hQ, projProd_projIdentity_right hQ]

/-- Any perturbation `projIdentity Q n₁ + E ×₃ (I_{n₃} - Q Qᴴ)` acts on the left under
`projProd Q` by orthogonal mode-`3` projection `×₃ (Q * Qᴴ)`. -/
theorem projProd_projIdentity_add_orth_left {Q : Matrix (Fin n₃) (Fin p) R}
    (hQ : Q ∈ stiefelSet n₃ p R) (E : Tensor3 n₁ n₁ n₃ R) (A : Tensor3 n₁ n₂ n₃ R) :
    projProd Q (projIdentity Q n₁ + mode3Prod E (1 - Q * Qᴴ)) A = mode3Prod A (Q * Qᴴ) := by
  rw [projProd_add_mode3Prod_orth_left hQ, projProd_projIdentity_left hQ]

/-- Every order-`3` tensor splits along mode `3` into its `Q * Qᴴ` projection plus its
`1 - Q * Qᴴ` residual. -/
theorem eq_mode3Prod_proj_add_orth (Q : Matrix (Fin n₃) (Fin p) R)
    (C : Tensor3 n₁ n₂ n₃ R) :
    C = mode3Prod C (Q * Qᴴ) + mode3Prod C (1 - Q * Qᴴ) := by
  rw [← mode3Prod_add_right, add_sub_cancel, mode3Prod_one]

/-- For `Q ∈ stiefelSet n₃ p R`, double `⋆_{Q^H}'`-conjugate transposition recovers `B` iff the
complementary mode-`3` component `B ×₃ (1 - Q * Qᴴ)` vanishes. -/
theorem projConjTranspose_projConjTranspose_eq_self_iff {Q : Matrix (Fin n₃) (Fin p) R}
    (hQ : Q ∈ stiefelSet n₃ p R) {B : Tensor3 n₁ n₂ n₃ R} :
    projConjTranspose Q (projConjTranspose Q B) = B ↔ mode3Prod B (1 - Q * Qᴴ) = 0 := by
  rw [projConjTranspose_projConjTranspose hQ, mode3Prod_sub_right, mode3Prod_one, sub_eq_zero,
    eq_comm]

/-- Whenever `B ×₃ (1 - Q * Qᴴ) ≠ 0`, `projConjTranspose Q` fails to be an involution at `B`. -/
theorem projConjTranspose_projConjTranspose_ne_self {Q : Matrix (Fin n₃) (Fin p) R}
    (hQ : Q ∈ stiefelSet n₃ p R) {B : Tensor3 n₁ n₂ n₃ R}
    (hB : mode3Prod B (1 - Q * Qᴴ) ≠ 0) :
    projConjTranspose Q (projConjTranspose Q B) ≠ B :=
  mt (projConjTranspose_projConjTranspose_eq_self_iff hQ).mp hB

/-- If `A` has zero `(1 - Q * Qᴴ)` residual and `E ×₃ (1 - Q * Qᴴ) ≠ 0`, then
`B = A + E ×₃ (1 - Q * Qᴴ)` satisfies `(B^H)^H ≠ B` even though `B^H = A^H`. -/
theorem projConjTranspose_projConjTranspose_add_orth_ne {Q : Matrix (Fin n₃) (Fin p) R}
    (hQ : Q ∈ stiefelSet n₃ p R) {A E : Tensor3 n₁ n₂ n₃ R}
    (hA : mode3Prod A (1 - Q * Qᴴ) = 0) (hE : mode3Prod E (1 - Q * Qᴴ) ≠ 0) :
    projConjTranspose Q (projConjTranspose Q (A + mode3Prod E (1 - Q * Qᴴ))) ≠
      A + mode3Prod E (1 - Q * Qᴴ) := by
  refine projConjTranspose_projConjTranspose_ne_self hQ ?_
  have horth_idem : (1 - Q * Qᴴ) * (1 - Q * Qᴴ) = 1 - Q * Qᴴ := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.mul_assoc Q Qᴴ (Q * Qᴴ), ← Matrix.mul_assoc Qᴴ Q Qᴴ,
      mem_stiefelSet_iff.mp hQ, Matrix.one_mul, sub_self, sub_zero]
  rw [mode3Prod_add_left, hA, zero_add, mode3Prod_mode3Prod, horth_idem]
  exact hE

end SpecialConsiderations

/-- Concrete witness on `ℂ` (`2 × 2 × 2`, `p = 1`) exhibiting `Q ∈ stiefelSet 2 1 ℂ` and distinct
tensors `A, B : Tensor3 2 2 2 ℂ` with `projConjTranspose Q B = projConjTranspose Q A` yet
`projConjTranspose Q (projConjTranspose Q B) ≠ B`. -/
theorem exists_projConjTranspose_eq_and_invol_ne :
    ∃ (Q : Matrix (Fin 2) (Fin 1) ℂ) (A B : Tensor3 2 2 2 ℂ),
      Q ∈ stiefelSet 2 1 ℂ ∧ B ≠ A ∧
        projConjTranspose Q B = projConjTranspose Q A ∧
        projConjTranspose Q (projConjTranspose Q B) ≠ B := by
  have hp : 1 ≤ 2 := by decide
  have hI : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ stiefelSet 2 2 ℂ := by simp [mem_stiefelSet_iff]
  let Q : Matrix (Fin 2) (Fin 1) ℂ := takeColsMat 1 hp
  have hQ : Q ∈ stiefelSet 2 1 ℂ := takeColsMat_mem_stiefelSet hI hp
  let A : Tensor3 2 2 2 ℂ := fun i j k ↦ if i = 0 ∧ j = 0 ∧ k = 0 then 1 else 0
  let E : Tensor3 2 2 2 ℂ := fun i j k ↦ if i = 0 ∧ j = 1 ∧ k = 1 then 1 else 0
  let B : Tensor3 2 2 2 ℂ := A + mode3Prod E (1 - Q * Qᴴ)
  have hA : mode3Prod A (1 - Q * Qᴴ) = 0 := by
    funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [A, Q, Matrix.mul_apply, Matrix.one_apply]
  have hE1 : mode3Prod E (1 - Q * Qᴴ) 0 1 1 = 1 := by
    simp [E, Q, Matrix.mul_apply, Matrix.one_apply]
  have hE : mode3Prod E (1 - Q * Qᴴ) ≠ 0 := by
    intro h0
    have hval := congrArg (fun X : Tensor3 2 2 2 ℂ ↦ X 0 1 1) h0
    rw [hE1] at hval
    exact one_ne_zero hval
  have hBA : B ≠ A := by
    intro hEq
    have hval := congrArg (fun X : Tensor3 2 2 2 ℂ ↦ X 0 1 1) hEq
    change A 0 1 1 + mode3Prod E (1 - Q * Qᴴ) 0 1 1 = A 0 1 1 at hval
    rw [hE1, add_eq_left] at hval
    exact one_ne_zero hval
  exact ⟨Q, A, B, hQ, hBA, projConjTranspose_add_mode3Prod_orth hQ A E,
    projConjTranspose_projConjTranspose_add_orth_ne hQ hA hE⟩

/-- Concrete witness with real tubes `a b : Tensor3 1 1 2 ℝ` and `Q ∈ stiefelSet 2 1 ℂ` whose
complex projected product `projProd Q a b` has a strictly non-real entry. -/
theorem exists_real_tensors_projProd_nonreal :
    ∃ (Q : Matrix (Fin 2) (Fin 1) ℂ) (a b : Tensor3 1 1 2 ℝ),
      Q ∈ stiefelSet 2 1 ℂ ∧
        ∃ k : Fin 2,
          (projProd Q (fun i j l ↦ (a i j l : ℂ)) (fun i j l ↦ (b i j l : ℂ)) 0 0 k).im ≠ 0 := by
  let Q : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![(3 / 5 : ℂ)], ![(4 / 5 : ℂ) * Complex.I]]
  let a : Tensor3 1 1 2 ℝ := ofTubeVec ![1, 0]
  let b : Tensor3 1 1 2 ℝ := ofTubeVec ![1, 1]
  have hQ : Q ∈ stiefelSet 2 1 ℂ := by
    rw [mem_stiefelSet_iff]
    ext i j
    fin_cases i; fin_cases j
    simp only [Q, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Fin.sum_univ_two,
      Fin.isValue, Matrix.cons_val, Matrix.one_apply_eq, Complex.ext_iff]
    norm_num
  refine ⟨Q, a, b, hQ, 0, ?_⟩
  simp only [projProd_def, mode3Prod_apply, facewiseProd_apply, conjTranspose_apply,
    Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue, Q, a, b, Matrix.of_apply, Matrix.cons_val,
    ofTubeVec_apply, Complex.ofReal_one, Complex.ofReal_zero]
  norm_num [Complex.mul_im]

section DFT4Contrast

/-- Normalized unitary `4 × 4` discrete Fourier transform matrix `F₄`. -/
noncomputable def dft4Mat : Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / 2 : ℂ) • Matrix.of
    ![![1, 1, 1, 1],
      ![1, -Complex.I, -1, Complex.I],
      ![1, -1, 1, -1],
      ![1, Complex.I, -1, -Complex.I]]

theorem dft4Mat_def :
    dft4Mat = (1 / 2 : ℂ) • Matrix.of
      ![![1, 1, 1, 1],
        ![1, -Complex.I, -1, Complex.I],
        ![1, -1, 1, -1],
        ![1, Complex.I, -1, -Complex.I]] := by
  rfl

/-- The normalized `4 × 4` discrete Fourier transform matrix `dft4Mat` is unitary
(`dft4Mat ∈ stiefelSet 4 4 ℂ`). -/
theorem dft4Mat_mem_stiefelSet : dft4Mat ∈ stiefelSet 4 4 ℂ := by
  rw [mem_stiefelSet_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp only [dft4Mat_def, Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply,
        Matrix.of_apply, smul_eq_mul, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val,
        Matrix.one_apply, Complex.ext_iff]
      norm_num

/-- Under the full `4 × 4` unitary discrete Fourier transform `dft4Mat`, the `⋆_F`-product of any
compatibly-sized real tensors has zero imaginary part in every entry. -/
theorem starMProd_dft4Mat_im_eq_zero {n₁ m n₂ : ℕ}
    (A : Tensor3 n₁ m 4 ℝ) (B : Tensor3 m n₂ 4 ℝ)
    (i : Fin n₁) (j : Fin n₂) (k : Fin 4) :
    (starMProd dft4Mat (fun r s l ↦ (A r s l : ℂ))
      (fun r s l ↦ (B r s l : ℂ)) i j k).im = 0 := by
  rw [starMProd_def, inv_eq_conjTranspose_of_mem_stiefelSet_self dft4Mat_mem_stiefelSet,
    mode3Prod_apply]
  simp only [facewiseProd_apply, mode3Prod_apply, Finset.mul_sum]
  rw [Finset.sum_comm, Complex.im_sum]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  fin_cases k <;>
    · simp [dft4Mat_def, Fin.sum_univ_four]
      ring

/-- Under the truncated `4 × 4` discrete Fourier transform `Q = (firstRowsMat dft4Mat hp)ᴴ` with
`p = 2`, there exist real tubes `a b : Tensor3 1 1 4 ℝ` whose projected product has a nonzero
imaginary part. -/
theorem exists_real_tensors_dft4Mat_projProd_nonreal :
    ∃ (a b : Tensor3 1 1 4 ℝ) (k : Fin 4),
      (projProd (firstRowsMat dft4Mat (by decide : 2 ≤ 4))ᴴ
        (fun i j l ↦ (a i j l : ℂ)) (fun i j l ↦ (b i j l : ℂ)) 0 0 k).im ≠ 0 := by
  refine ⟨ofTubeVec ![1, 0, 0, 0], ofTubeVec ![0, 1, 0, 0], 0, ?_⟩
  simp only [projProd_def, mode3Prod_apply, facewiseProd_apply, conjTranspose_conjTranspose,
    conjTranspose_apply, firstRowsMat_apply, dft4Mat_def, Matrix.smul_apply, Matrix.of_apply,
    ofTubeVec_apply, smul_eq_mul, Fin.sum_univ_one, Fin.sum_univ_two, Fin.sum_univ_four,
    Fin.castLE, Fin.isValue, Matrix.cons_val, Complex.ofReal_one, Complex.ofReal_zero]
  norm_num [Complex.mul_re, Complex.mul_im]

end DFT4Contrast

/-! ### 2. Equivalent Presentations of Projected Products -/

section EquivalentPresentations

private lemma facewiseProd_mode3Prod_of_row_orth {n₁ m n₂ n₃ q : ℕ} {R : Type*} [CommSemiring R]
    (U : Tensor3 n₁ m q R) (V : Tensor3 m n₂ q R) (J : Matrix (Fin n₃) (Fin q) R)
    (hIdem : ∀ (k : Fin n₃) (i : Fin q), J k i * J k i = J k i)
    (hOrth : ∀ (k : Fin n₃) (i₁ i₂ : Fin q), i₁ ≠ i₂ → J k i₁ * J k i₂ = 0) :
    facewiseProd (mode3Prod U J) (mode3Prod V J) = mode3Prod (facewiseProd U V) J := by
  funext r c k
  simp only [facewiseProd_apply, mode3Prod_apply]
  have hterm (l : Fin m) :
      (∑ i₁ : Fin q, J k i₁ * U r l i₁) * (∑ i₂ : Fin q, J k i₂ * V l c i₂) =
        ∑ i₁ : Fin q, J k i₁ * (U r l i₁ * V l c i₁) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.sum_eq_single i₁]
    · rw [mul_mul_mul_comm, hIdem k i₁]
    · intro i₂ _ hne
      rw [mul_mul_mul_comm, hOrth k i₁ i₂ hne.symm, zero_mul]
    · intro hi₁
      exact False.elim (hi₁ (Finset.mem_univ i₁))
  simp_rw [hterm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum Finset.univ _ (J k i)).symm

private lemma facewiseProd_mode3Prod_of_disjoint {n₁ m n₂ n₃ q₁ q₂ : ℕ} {R : Type*}
    [CommSemiring R] (U : Tensor3 n₁ m q₁ R) (V : Tensor3 m n₂ q₂ R)
    (J₁ : Matrix (Fin n₃) (Fin q₁) R) (J₂ : Matrix (Fin n₃) (Fin q₂) R)
    (hDisj : ∀ (k : Fin n₃) (i₁ : Fin q₁) (i₂ : Fin q₂), J₁ k i₁ * J₂ k i₂ = 0) :
    facewiseProd (mode3Prod U J₁) (mode3Prod V J₂) = 0 := by
  funext r c k
  simp only [facewiseProd_apply, mode3Prod_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [Finset.sum_mul_sum]
  refine Finset.sum_eq_zero fun i₁ _ ↦ Finset.sum_eq_zero fun i₂ _ ↦ ?_
  rw [mul_mul_mul_comm, hDisj k i₁ i₂, zero_mul]

variable {n₁ m n₂ n₃ p : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- For a square unitary matrix `Q ∈ stiefelSet n₃ n₃ 𝕜`, `starMProd Qᴴ` coincides with
`projProd Q`. -/
theorem starMProd_conjTranspose_eq_projProd {Q : Matrix (Fin n₃) (Fin n₃) 𝕜}
    (hQ : Q ∈ stiefelSet n₃ n₃ 𝕜) (A : Tensor3 n₁ m n₃ 𝕜) (B : Tensor3 m n₂ n₃ 𝕜) :
    starMProd Qᴴ A B = projProd Q A B := by
  have hQH : Qᴴ ∈ stiefelSet n₃ n₃ 𝕜 := by
    rw [mem_stiefelSet_iff, conjTranspose_conjTranspose]
    exact mul_conjTranspose_self_of_mem_stiefelSet_self hQ
  rw [starMProd_def, inv_eq_conjTranspose_of_mem_stiefelSet_self hQH,
    conjTranspose_conjTranspose, ← projProd_def]

private lemma mul_conjTranspose_firstRowsMat_apply {M : Matrix (Fin n₃) (Fin n₃) 𝕜}
    (hM : M ∈ stiefelSet n₃ n₃ 𝕜) (hp : p ≤ n₃) (k : Fin n₃) (i : Fin p) :
    (M * (firstRowsMat M hp)ᴴ) k i = if k = Fin.castLE hp i then 1 else 0 := by
  have h1 := congrArg (fun X : Matrix (Fin n₃) (Fin n₃) 𝕜 ↦ X k (Fin.castLE hp i))
    (mul_conjTranspose_self_of_mem_stiefelSet_self hM)
  simpa only [Matrix.mul_apply, conjTranspose_apply, firstRowsMat_apply,
    Matrix.one_apply] using h1

private lemma mul_conjTranspose_lastRowsMat_apply {M : Matrix (Fin n₃) (Fin n₃) 𝕜}
    (hM : M ∈ stiefelSet n₃ n₃ 𝕜) (hp : p ≤ n₃) (k : Fin n₃) (i : Fin (n₃ - p)) :
    (M * (lastRowsMat M hp)ᴴ) k i = if k = ⟨p + i.1, by omega⟩ then 1 else 0 := by
  have h1 := congrArg (fun X : Matrix (Fin n₃) (Fin n₃) 𝕜 ↦ X k ⟨p + i.1, by omega⟩)
    (mul_conjTranspose_self_of_mem_stiefelSet_self hM)
  simpa only [Matrix.mul_apply, conjTranspose_apply, lastRowsMat_apply, Matrix.one_apply] using h1

/-- Column-space projection identity for `Q = (firstRowsMat M hp)ᴴ`: `projProd Q A B` equals the
`⋆_M`-product after orthogonally projecting both inputs onto `\mathrm{col}(Q)`. -/
theorem projProd_firstRowsMat_eq_starMProd {M : Matrix (Fin n₃) (Fin n₃) 𝕜}
    (hM : M ∈ stiefelSet n₃ n₃ 𝕜) (hp : p ≤ n₃)
    (A : Tensor3 n₁ m n₃ 𝕜) (B : Tensor3 m n₂ n₃ 𝕜) :
    projProd (firstRowsMat M hp)ᴴ A B =
      starMProd M (mode3Prod A ((firstRowsMat M hp)ᴴ * firstRowsMat M hp))
        (mode3Prod B ((firstRowsMat M hp)ᴴ * firstRowsMat M hp)) := by
  have hIdem (k : Fin n₃) (i : Fin p) :
      (M * (firstRowsMat M hp)ᴴ) k i * (M * (firstRowsMat M hp)ᴴ) k i =
        (M * (firstRowsMat M hp)ᴴ) k i := by
    rw [mul_conjTranspose_firstRowsMat_apply hM hp]
    split_ifs <;> simp
  have hOrth (k : Fin n₃) (i₁ i₂ : Fin p) (hne : i₁ ≠ i₂) :
      (M * (firstRowsMat M hp)ᴴ) k i₁ * (M * (firstRowsMat M hp)ᴴ) k i₂ = 0 := by
    rw [mul_conjTranspose_firstRowsMat_apply hM hp, mul_conjTranspose_firstRowsMat_apply hM hp]
    split_ifs with h1 h2
    · exact False.elim (hne (Fin.castLE_inj.mp (h1.symm.trans h2)))
    · exact mul_zero 1
    · exact zero_mul 1
    · exact zero_mul 0
  have hinvJ₁ : M⁻¹ * (M * (firstRowsMat M hp)ᴴ) = (firstRowsMat M hp)ᴴ := by
    rw [inv_eq_conjTranspose_of_mem_stiefelSet_self hM, ← Matrix.mul_assoc,
      mem_stiefelSet_iff.mp hM, Matrix.one_mul]
  rw [starMProd_def, mode3Prod_mode3Prod, mode3Prod_mode3Prod,
    ← Matrix.mul_assoc M (firstRowsMat M hp)ᴴ (firstRowsMat M hp),
    ← mode3Prod_mode3Prod A (firstRowsMat M hp) (M * (firstRowsMat M hp)ᴴ),
    ← mode3Prod_mode3Prod B (firstRowsMat M hp) (M * (firstRowsMat M hp)ᴴ),
    facewiseProd_mode3Prod_of_row_orth _ _ _ hIdem hOrth, mode3Prod_mode3Prod, hinvJ₁,
    projProd_def, conjTranspose_conjTranspose]

/-- Complementary column-space projection identity for `Q_⊥ = (lastRowsMat M hp)ᴴ`:
`projProd Q_⊥ A B` equals the `⋆_M`-product after projecting both inputs onto
`\mathrm{col}(Q_⊥)`. -/
theorem projProd_lastRowsMat_eq_starMProd {M : Matrix (Fin n₃) (Fin n₃) 𝕜}
    (hM : M ∈ stiefelSet n₃ n₃ 𝕜) (hp : p ≤ n₃)
    (A : Tensor3 n₁ m n₃ 𝕜) (B : Tensor3 m n₂ n₃ 𝕜) :
    projProd (lastRowsMat M hp)ᴴ A B =
      starMProd M (mode3Prod A ((lastRowsMat M hp)ᴴ * lastRowsMat M hp))
        (mode3Prod B ((lastRowsMat M hp)ᴴ * lastRowsMat M hp)) := by
  have hIdem (k : Fin n₃) (i : Fin (n₃ - p)) :
      (M * (lastRowsMat M hp)ᴴ) k i * (M * (lastRowsMat M hp)ᴴ) k i =
        (M * (lastRowsMat M hp)ᴴ) k i := by
    rw [mul_conjTranspose_lastRowsMat_apply hM hp]
    split_ifs <;> simp
  have hOrth (k : Fin n₃) (i₁ i₂ : Fin (n₃ - p)) (hne : i₁ ≠ i₂) :
      (M * (lastRowsMat M hp)ᴴ) k i₁ * (M * (lastRowsMat M hp)ᴴ) k i₂ = 0 := by
    rw [mul_conjTranspose_lastRowsMat_apply hM hp, mul_conjTranspose_lastRowsMat_apply hM hp]
    split_ifs with h1 h2
    · refine False.elim (hne (Fin.ext ?_))
      have hv := congrArg Fin.val (h1.symm.trans h2)
      dsimp at hv
      omega
    · exact mul_zero 1
    · exact zero_mul 1
    · exact zero_mul 0
  have hinvJ₂ : M⁻¹ * (M * (lastRowsMat M hp)ᴴ) = (lastRowsMat M hp)ᴴ := by
    rw [inv_eq_conjTranspose_of_mem_stiefelSet_self hM, ← Matrix.mul_assoc,
      mem_stiefelSet_iff.mp hM, Matrix.one_mul]
  rw [starMProd_def, mode3Prod_mode3Prod, mode3Prod_mode3Prod,
    ← Matrix.mul_assoc M (lastRowsMat M hp)ᴴ (lastRowsMat M hp),
    ← mode3Prod_mode3Prod A (lastRowsMat M hp) (M * (lastRowsMat M hp)ᴴ),
    ← mode3Prod_mode3Prod B (lastRowsMat M hp) (M * (lastRowsMat M hp)ᴴ),
    facewiseProd_mode3Prod_of_row_orth _ _ _ hIdem hOrth, mode3Prod_mode3Prod, hinvJ₂,
    projProd_def, conjTranspose_conjTranspose]

/-- Spatial-domain decomposition of `starMProd M A B` as the sum of the projected products over
`Q = (firstRowsMat M hp)ᴴ` and `Q_⊥ = (lastRowsMat M hp)ᴴ`. -/
theorem starMProd_eq_projProd_add_projProd_perp {M : Matrix (Fin n₃) (Fin n₃) 𝕜}
    (hM : M ∈ stiefelSet n₃ n₃ 𝕜) (hp : p ≤ n₃)
    (A : Tensor3 n₁ m n₃ 𝕜) (B : Tensor3 m n₂ n₃ 𝕜) :
    starMProd M A B =
      projProd (firstRowsMat M hp)ᴴ A B + projProd (lastRowsMat M hp)ᴴ A B := by
  have hMsplit :
      M = (M * (firstRowsMat M hp)ᴴ) * firstRowsMat M hp +
        (M * (lastRowsMat M hp)ᴴ) * lastRowsMat M hp := by
    calc M = M * 1 := (Matrix.mul_one M).symm
      _ = M * ((firstRowsMat M hp)ᴴ * firstRowsMat M hp +
            (lastRowsMat M hp)ᴴ * lastRowsMat M hp) := by
          rw [conjTranspose_firstRowsMat_mul_add_conjTranspose_lastRowsMat_mul hM hp]
      _ = (M * (firstRowsMat M hp)ᴴ) * firstRowsMat M hp +
            (M * (lastRowsMat M hp)ᴴ) * lastRowsMat M hp := by
          rw [Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc]
  have hDisj₁₂ (k : Fin n₃) (i₁ : Fin p) (i₂ : Fin (n₃ - p)) :
      (M * (firstRowsMat M hp)ᴴ) k i₁ * (M * (lastRowsMat M hp)ᴴ) k i₂ = 0 := by
    rw [mul_conjTranspose_firstRowsMat_apply hM hp, mul_conjTranspose_lastRowsMat_apply hM hp]
    split_ifs with h1 h2
    · have hv := congrArg Fin.val (h1.symm.trans h2)
      dsimp at hv
      omega
    · exact mul_zero 1
    · exact zero_mul 1
    · exact zero_mul 0
  have hDisj₂₁ (k : Fin n₃) (i₂ : Fin (n₃ - p)) (i₁ : Fin p) :
      (M * (lastRowsMat M hp)ᴴ) k i₂ * (M * (firstRowsMat M hp)ᴴ) k i₁ = 0 := by
    rw [mul_comm, hDisj₁₂ k i₁ i₂]
  have hExpand {d₁ d₂ : ℕ} (X : Tensor3 d₁ d₂ n₃ 𝕜) :
      mode3Prod X M =
        mode3Prod (mode3Prod X (firstRowsMat M hp)) (M * (firstRowsMat M hp)ᴴ) +
          mode3Prod (mode3Prod X (lastRowsMat M hp)) (M * (lastRowsMat M hp)ᴴ) := by
    conv_lhs => rw [hMsplit]
    rw [mode3Prod_add_right, mode3Prod_mode3Prod, mode3Prod_mode3Prod]
  rw [projProd_firstRowsMat_eq_starMProd hM hp, projProd_lastRowsMat_eq_starMProd hM hp,
    starMProd_def, starMProd_def, starMProd_def, hExpand A, hExpand B,
    facewiseProd_add_left, facewiseProd_add_right, facewiseProd_add_right,
    facewiseProd_mode3Prod_of_disjoint _ _ _ _ hDisj₁₂,
    facewiseProd_mode3Prod_of_disjoint _ _ _ _ hDisj₂₁, add_zero, zero_add, mode3Prod_add_left]
  simp only [mode3Prod_mode3Prod, ← Matrix.mul_assoc]

/-- Transforming `projProd (firstRowsMat M hp)ᴴ A B` by `lastRowsMat M hp` annihilates all
`n₃ - p` back frontal slices. -/
theorem mode3Prod_projProd_first_lastRowsMat_eq_zero {M : Matrix (Fin n₃) (Fin n₃) 𝕜}
    (hM : M ∈ stiefelSet n₃ n₃ 𝕜) (hp : p ≤ n₃)
    (A : Tensor3 n₁ m n₃ 𝕜) (B : Tensor3 m n₂ n₃ 𝕜) :
    mode3Prod (projProd (firstRowsMat M hp)ᴴ A B) (lastRowsMat M hp) = 0 := by
  rw [projProd_def, mode3Prod_mode3Prod, lastRowsMat_mul_conjTranspose_firstRowsMat hM hp,
    mode3Prod_zero_right]

/-- Transforming `projProd (lastRowsMat M hp)ᴴ A B` by `firstRowsMat M hp` annihilates all `p`
leading frontal slices. -/
theorem mode3Prod_projProd_perp_firstRowsMat_eq_zero {M : Matrix (Fin n₃) (Fin n₃) 𝕜}
    (hM : M ∈ stiefelSet n₃ n₃ 𝕜) (hp : p ≤ n₃)
    (A : Tensor3 n₁ m n₃ 𝕜) (B : Tensor3 m n₂ n₃ 𝕜) :
    mode3Prod (projProd (lastRowsMat M hp)ᴴ A B) (firstRowsMat M hp) = 0 := by
  rw [projProd_def, mode3Prod_mode3Prod, firstRowsMat_mul_conjTranspose_lastRowsMat hM hp,
    mode3Prod_zero_right]

/-- First `p` transform-domain frontal slices of `starMProd M A B` match those of
`projProd (firstRowsMat M hp)ᴴ A B`. -/
theorem mode3Prod_starMProd_firstRowsMat {M : Matrix (Fin n₃) (Fin n₃) 𝕜}
    (hM : M ∈ stiefelSet n₃ n₃ 𝕜) (hp : p ≤ n₃)
    (A : Tensor3 n₁ m n₃ 𝕜) (B : Tensor3 m n₂ n₃ 𝕜) :
    mode3Prod (starMProd M A B) (firstRowsMat M hp) =
      mode3Prod (projProd (firstRowsMat M hp)ᴴ A B) (firstRowsMat M hp) := by
  rw [starMProd_eq_projProd_add_projProd_perp hM hp, mode3Prod_add_left,
    mode3Prod_projProd_perp_firstRowsMat_eq_zero hM hp, add_zero]

/-- Remaining `n₃ - p` transform-domain frontal slices of `starMProd M A B` match those of
`projProd (lastRowsMat M hp)ᴴ A B`. -/
theorem mode3Prod_starMProd_lastRowsMat {M : Matrix (Fin n₃) (Fin n₃) 𝕜}
    (hM : M ∈ stiefelSet n₃ n₃ 𝕜) (hp : p ≤ n₃)
    (A : Tensor3 n₁ m n₃ 𝕜) (B : Tensor3 m n₂ n₃ 𝕜) :
    mode3Prod (starMProd M A B) (lastRowsMat M hp) =
      mode3Prod (projProd (lastRowsMat M hp)ᴴ A B) (lastRowsMat M hp) := by
  rw [starMProd_eq_projProd_add_projProd_perp hM hp, mode3Prod_add_left,
    mode3Prod_projProd_first_lastRowsMat_eq_zero hM hp, zero_add]

/-- Nullspace-error decomposition of `starMProd M A B` into `projProd (firstRowsMat M hp)ᴴ A B`
plus the orthogonal residual `(starMProd M A B) ×₃ (1 - Q Qᴴ)`. -/
theorem starMProd_eq_projProd_add_orth {M : Matrix (Fin n₃) (Fin n₃) 𝕜}
    (hM : M ∈ stiefelSet n₃ n₃ 𝕜) (hp : p ≤ n₃)
    (A : Tensor3 n₁ m n₃ 𝕜) (B : Tensor3 m n₂ n₃ 𝕜) :
    starMProd M A B =
      projProd (firstRowsMat M hp)ᴴ A B +
        mode3Prod (starMProd M A B) (1 - (firstRowsMat M hp)ᴴ * firstRowsMat M hp) := by
  have hQ : (firstRowsMat M hp)ᴴ ∈ stiefelSet n₃ p 𝕜 :=
    conjTranspose_firstRowsMat_mem_stiefelSet hM hp
  have hproj :
      mode3Prod (starMProd M A B) ((firstRowsMat M hp)ᴴ * firstRowsMat M hp) =
        projProd (firstRowsMat M hp)ᴴ A B := by
    rw [← mode3Prod_mode3Prod, mode3Prod_starMProd_firstRowsMat hM hp, mode3Prod_mode3Prod]
    simpa only [conjTranspose_conjTranspose] using mode3Prod_projProd_proj hQ A B
  simpa only [conjTranspose_conjTranspose, hproj] using
    eq_mode3Prod_proj_add_orth (firstRowsMat M hp)ᴴ (starMProd M A B)

/-- Counterexample over `ℂ` (`n₃ = 2`, `p = 1`) refuting full-transform annihilation
`mode3Prod (projProd (lastRowsMat M hp)ᴴ A B) M = 0`. -/
theorem not_mode3Prod_projProd_perp_full_eq_zero :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℂ) (p : ℕ) (hp : p ≤ 2) (A B : Tensor3 2 2 2 ℂ),
      M ∈ stiefelSet 2 2 ℂ ∧ mode3Prod (projProd (lastRowsMat M hp)ᴴ A B) M ≠ 0 := by
  have hp : 1 ≤ 2 := by decide
  have hM : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ stiefelSet 2 2 ℂ := by simp [mem_stiefelSet_iff]
  let A : Tensor3 2 2 2 ℂ := fun i j k ↦ if i = 0 ∧ j = 0 ∧ k = 1 then 1 else 0
  refine ⟨1, 1, hp, A, A, hM, fun h0 ↦ ?_⟩
  have hval := congrArg (fun X : Tensor3 2 2 2 ℂ ↦ X 0 0 1) h0
  simp only [projProd_def, mode3Prod_apply, facewiseProd_apply, conjTranspose_conjTranspose,
    conjTranspose_apply, lastRowsMat_apply, Matrix.one_apply, Fin.sum_univ_two, Fin.isValue,
    Pi.zero_apply, A] at hval
  norm_num at hval

end EquivalentPresentations

/-! ### 3. Algebraic Properties of Projected Products -/

section AlgebraicProperties

section CommTube

variable {n₃ p : ℕ} {R : Type*} [CommSemiring R]

private lemma facewiseProd_tube_comm (u v : Tensor3 1 1 p R) :
    facewiseProd u v = facewiseProd v u := by
  funext i j k
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, facewiseProd_apply, facewiseProd_apply,
    Fin.sum_univ_one, Fin.sum_univ_one, mul_comm]

/-- Commutativity of `projProd` on `1 × 1 × n₃` tubes over any commutative star-semiring. -/
theorem projProd_tube_comm [StarRing R] (Q : Matrix (Fin n₃) (Fin p) R)
    (a b : Tensor3 1 1 n₃ R) :
    projProd Q a b = projProd Q b a := by
  rw [projProd_def, facewiseProd_tube_comm, ← projProd_def]

end CommTube

section SemiringAlgebra

variable {n₁ m m₁ m₂ n₂ n₃ p : ℕ} {R : Type*} [Semiring R] [StarRing R]

/-- Associativity of `projProd Q` for compatibly-sized order-`3` tensors when
`Q ∈ stiefelSet n₃ p R`. -/
theorem projProd_assoc {Q : Matrix (Fin n₃) (Fin p) R} (hQ : Q ∈ stiefelSet n₃ p R)
    (A : Tensor3 n₁ m₁ n₃ R) (B : Tensor3 m₁ m₂ n₃ R) (C : Tensor3 m₂ n₂ n₃ R) :
    projProd Q (projProd Q A B) C = projProd Q A (projProd Q B C) := by
  rw [projProd_def Q (projProd Q A B) C, mode3Prod_projProd_conjTranspose hQ, facewiseProd_assoc,
    ← mode3Prod_projProd_conjTranspose hQ B C, ← projProd_def]

/-- Associativity of `projProd Q` specialized to `1 × 1 × n₃` tubes when
`Q ∈ stiefelSet n₃ p R`. -/
theorem projProd_tube_assoc {Q : Matrix (Fin n₃) (Fin p) R} (hQ : Q ∈ stiefelSet n₃ p R)
    (a b c : Tensor3 1 1 n₃ R) :
    projProd Q (projProd Q a b) c = projProd Q a (projProd Q b c) :=
  projProd_assoc hQ a b c

/-- Reverse-order conjugate-transpose law `(A ⋆_{Q^H}' B)^H = B^H ⋆_{Q^H}' A^H` for
`Q ∈ stiefelSet n₃ p R`. -/
theorem projConjTranspose_projProd {Q : Matrix (Fin n₃) (Fin p) R}
    (hQ : Q ∈ stiefelSet n₃ p R) (A : Tensor3 n₁ m n₃ R) (B : Tensor3 m n₂ n₃ R) :
    projConjTranspose Q (projProd Q A B) =
      projProd Q (projConjTranspose Q B) (projConjTranspose Q A) := by
  have hCT {d₁ d₂ : ℕ} (X : Tensor3 d₁ d₂ n₃ R) :
      mode3Prod (projConjTranspose Q X) Qᴴ = facewiseConjTranspose (mode3Prod X Qᴴ) := by
    rw [projConjTranspose_def, mode3Prod_mode3Prod, mem_stiefelSet_iff.mp hQ, mode3Prod_one]
  rw [projConjTranspose_def, mode3Prod_projProd_conjTranspose hQ,
    facewiseConjTranspose_facewiseProd, projProd_def, hCT B, hCT A]

/-- Two-sided `⋆_{Q^H}'`-inverse relation `A ⋆_{Q^H}' A_inv = I` and `A_inv ⋆_{Q^H}' A = I` on
`m × m × n₃` tensors. -/
def IsProjInverse (Q : Matrix (Fin n₃) (Fin p) R) (A A_inv : Tensor3 m m n₃ R) : Prop :=
  projProd Q A A_inv = projIdentity Q m ∧ projProd Q A_inv A = projIdentity Q m

theorem isProjInverse_def (Q : Matrix (Fin n₃) (Fin p) R) (A A_inv : Tensor3 m m n₃ R) :
    IsProjInverse Q A A_inv =
      (projProd Q A A_inv = projIdentity Q m ∧ projProd Q A_inv A = projIdentity Q m) := by
  rfl

@[simp, grind =] theorem isProjInverse_iff {Q : Matrix (Fin n₃) (Fin p) R}
    {A A_inv : Tensor3 m m n₃ R} :
    IsProjInverse Q A A_inv ↔
      projProd Q A A_inv = projIdentity Q m ∧ projProd Q A_inv A = projIdentity Q m := by
  rfl

/-- Every `⋆_{Q^H}'`-unitary tensor has `projConjTranspose Q U` as a `⋆_{Q^H}'`-inverse. -/
theorem IsProjUnitary.isProjInverse {Q : Matrix (Fin n₃) (Fin p) R} {U : Tensor3 m m n₃ R}
    (hU : IsProjUnitary Q U) : IsProjInverse Q U (projConjTranspose Q U) := by
  rw [isProjUnitary_iff] at hU
  exact isProjInverse_iff.mpr ⟨hU.2, hU.1⟩

/-- Reverse-order `⋆_{Q^H}'`-inverse law: if `A_inv` is a `⋆_{Q^H}'`-inverse of `A` and `B_inv` is
a `⋆_{Q^H}'`-inverse of `B`, then `B_inv ⋆_{Q^H}' A_inv` is a `⋆_{Q^H}'`-inverse of
`A ⋆_{Q^H}' B`. -/
theorem isProjInverse_projProd {Q : Matrix (Fin n₃) (Fin p) R}
    (hQ : Q ∈ stiefelSet n₃ p R) {A A_inv B B_inv : Tensor3 m m n₃ R}
    (hA : IsProjInverse Q A A_inv) (hB : IsProjInverse Q B B_inv) :
    IsProjInverse Q (projProd Q A B) (projProd Q B_inv A_inv) := by
  have hproj_left (X Y : Tensor3 m m n₃ R) :
      projProd Q (mode3Prod X (Q * Qᴴ)) Y = projProd Q X Y := by
    rw [projProd_def, mode3Prod_mode3Prod, ← Matrix.mul_assoc, mem_stiefelSet_iff.mp hQ,
      Matrix.one_mul, ← projProd_def]
  rw [isProjInverse_iff] at hA hB ⊢
  refine ⟨?_, ?_⟩
  · rw [← projProd_assoc hQ, projProd_assoc hQ A B B_inv, hB.1, projProd_projIdentity_right hQ,
      hproj_left, hA.1]
  · rw [← projProd_assoc hQ, projProd_assoc hQ B_inv A_inv A, hA.2,
      projProd_projIdentity_right hQ, hproj_left, hB.2]

end SemiringAlgebra

end AlgebraicProperties

end Papers.arxiv_2409_19402
