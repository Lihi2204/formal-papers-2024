module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katherine Keegan, Elizabeth Newman,
   "Projected tensor-tensor products for efficient computation of optimal multiway data
   representations", arXiv:2409.19402, https://arxiv.org/abs/2409.19402, DOI:
   https://doi.org/10.1016/j.laa.2025.09.018. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Papers.arxiv_2409_19402.AlgebraicProperties

/-!
# Generalized Projected Products and the Haar Wavelet Example

Formalization of Section 3.4 and Section 7 (Appendix A in preprint numbering) of Keegan–Newman
(`arXiv:2409.19402`), proved under standard Lean axioms:
1. **Generalized projected products (Section 3.4)**: Moore–Penrose generalized product
   `projGenProd`, pseudoinverse scaling on Stiefel matrices
   (`pinv_smul_conjTranspose_of_mem_stiefelSet`), coincidence with `projProd` on Stiefel matrices
   (`projGenProd_eq_projProd_of_mem_stiefelSet`), conjugated scalar law, real-scalar
   specialization, preservation of bilinearity, tube commutativity, associativity, and
   conjugate-transpose reversal (`projGenProd_smul_eq`, `projGenProd_real_smul_eq`,
   `projGenProd_add_left`, `projGenProd_add_right`, `projGenProd_smul_left`,
   `projGenProd_smul_right`, `projGenProd_tube_comm`, `projGenProd_smul_stiefel_assoc`,
   `projConjTranspose_projGenProd_smul`), and rectangular Stiefel complex counterexample
   (`not_projGenProd_smul_eq_smul`).
2. **Haar wavelet example (Section 7)**: `4 × 4` Haar wavelet matrix `haar4Mat` and benchmark real
   tubes `haar4VecA`, `haar4VecB`, verifying Stiefel orthogonality, projected tubes onto
   `\mathrm{col}(Q)` and `\mathrm{col}(Q_⊥)`, `⋆_M` and projected products, complementary
   nullspace annihilation, and non-vanishing under the full `4 × 4` transform
   (`haar4Mat_transpose_mem_stiefelSet`, `haar4_proj_first_tubes`, `haar4_proj_last_tubes`,
   `haar4_projProd_first_eq`, `haar4_projProd_last_eq`, `haar4_starMProd_eq`,
   `haar4_proj_first_tubes_nullspace`, `haar4_projProd_last_mode3Prod_ne_zero`).

## Main declarations

- `Papers.arxiv_2409_19402.projGenProd`,
  `Papers.arxiv_2409_19402.pinv_smul_conjTranspose_of_mem_stiefelSet`,
  `Papers.arxiv_2409_19402.projGenProd_eq_projProd_of_mem_stiefelSet`,
  `Papers.arxiv_2409_19402.projGenProd_smul_eq`,
  `Papers.arxiv_2409_19402.projGenProd_real_smul_eq`,
  `Papers.arxiv_2409_19402.projGenProd_tube_comm`,
  `Papers.arxiv_2409_19402.projGenProd_smul_stiefel_assoc`,
  `Papers.arxiv_2409_19402.projConjTranspose_projGenProd_smul`,
  `Papers.arxiv_2409_19402.not_projGenProd_smul_eq_smul`.
- `Papers.arxiv_2409_19402.haar4Mat`, `Papers.arxiv_2409_19402.haar4VecA`,
  `Papers.arxiv_2409_19402.haar4VecB`,
  `Papers.arxiv_2409_19402.haar4Mat_transpose_mem_stiefelSet`,
  `Papers.arxiv_2409_19402.haar4_proj_first_tubes`,
  `Papers.arxiv_2409_19402.haar4_proj_last_tubes`,
  `Papers.arxiv_2409_19402.haar4_projProd_first_eq`,
  `Papers.arxiv_2409_19402.haar4_projProd_last_eq`,
  `Papers.arxiv_2409_19402.haar4_starMProd_eq`,
  `Papers.arxiv_2409_19402.haar4_proj_first_tubes_nullspace`,
  `Papers.arxiv_2409_19402.haar4_projProd_last_mode3Prod_ne_zero`.

## Source correspondence

- `03_04_generalized_projected_products.tex`,
  `\label{sec:starQgeneral}`: `projGenProd`, `pinv_smul_conjTranspose_of_mem_stiefelSet`,
  `projGenProd_eq_projProd_of_mem_stiefelSet`, `projGenProd_smul_eq`, `projGenProd_real_smul_eq`,
  `projGenProd_add_left`, `projGenProd_add_right`, `projGenProd_smul_left`,
  `projGenProd_smul_right`, `projGenProd_tube_comm`, `projGenProd_smul_stiefel_assoc`,
  `not_projGenProd_smul_eq_smul`.
- `07_projected_products_example.tex`,
  `\label{sec:projected_products_example}`:
  - `\label{eq:abM}`: `haar4_starMProd_eq`.
  - `\label{eq:abQ1}`: `haar4_projProd_first_eq`.
  - `\label{eq:abQ2}`: `haar4_projProd_last_eq`.
  - `\label{eq:Q}`: `haar4_proj_first_tubes`, `haar4_proj_first_tubes_nullspace`.
  - `\label{eq:Qperp}`: `haar4_proj_last_tubes`, `haar4_projProd_last_mode3Prod_ne_zero`.

## Formalization Notes

1. **Missing complex conjugation in scalar-multiple generalized product
   (`03_04_generalized_projected_products.tex:11–12`, `arXiv:2409.19402`)**: for `W = c Q` with
   `Q ∈ St_{n₃, p}(ℂ)` and `c ∈ ℂ \ {0}`, `W^H = \bar{c} Q^H` and `(W^H)^† = \bar{c}^{-1} Q`,
   giving `A ⋆_{W^H}' B = \bar{c} (A ⋆_{Q^H}' B)` rather than `c (A ⋆_{Q^H}' B)` whenever
   `c ∉ ℝ`. Refuted on rectangular `Q ∈ St_{2, 1}(ℂ)` at `c = i` by
   `Papers.arxiv_2409_19402.not_projGenProd_smul_eq_smul`, and repaired with `star c` by
   `Papers.arxiv_2409_19402.projGenProd_smul_eq` (with real-scalar specialization
   `Papers.arxiv_2409_19402.projGenProd_real_smul_eq`).
-/

public section

namespace Papers.arxiv_2409_19402

open Matrix
open scoped ComplexOrder

/-! ### 1. Generalized Projected Products -/

section GeneralizedProjProd

variable {n₁ m m₁ m₂ n₂ n₃ p : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- Generalized projected `⋆_{W^H}'`-product `((A ×₃ Wᴴ) △ (B ×₃ Wᴴ)) ×₃ (Wᴴ)†` defined via the
Moore–Penrose pseudoinverse `Matrix.pinv`. -/
noncomputable def projGenProd (W : Matrix (Fin n₃) (Fin p) 𝕜)
    (A : Tensor3 n₁ m n₃ 𝕜) (B : Tensor3 m n₂ n₃ 𝕜) : Tensor3 n₁ n₂ n₃ 𝕜 :=
  mode3Prod (facewiseProd (mode3Prod A Wᴴ) (mode3Prod B Wᴴ)) (Wᴴ).pinv

theorem projGenProd_def (W : Matrix (Fin n₃) (Fin p) 𝕜)
    (A : Tensor3 n₁ m n₃ 𝕜) (B : Tensor3 m n₂ n₃ 𝕜) :
    projGenProd W A B =
      mode3Prod (facewiseProd (mode3Prod A Wᴴ) (mode3Prod B Wᴴ)) (Wᴴ).pinv := by
  rfl

/-- Left additivity of `projGenProd`. -/
theorem projGenProd_add_left (W : Matrix (Fin n₃) (Fin p) 𝕜)
    (A₁ A₂ : Tensor3 n₁ m n₃ 𝕜) (B : Tensor3 m n₂ n₃ 𝕜) :
    projGenProd W (A₁ + A₂) B = projGenProd W A₁ B + projGenProd W A₂ B := by
  rw [projGenProd_def, mode3Prod_add_left, facewiseProd_add_left, mode3Prod_add_left,
    ← projGenProd_def, ← projGenProd_def]

/-- Right additivity of `projGenProd`. -/
theorem projGenProd_add_right (W : Matrix (Fin n₃) (Fin p) 𝕜)
    (A : Tensor3 n₁ m n₃ 𝕜) (B₁ B₂ : Tensor3 m n₂ n₃ 𝕜) :
    projGenProd W A (B₁ + B₂) = projGenProd W A B₁ + projGenProd W A B₂ := by
  rw [projGenProd_def, mode3Prod_add_left, facewiseProd_add_right, mode3Prod_add_left,
    ← projGenProd_def, ← projGenProd_def]

/-- Scalar-left compatibility of `projGenProd`. -/
theorem projGenProd_smul_left (W : Matrix (Fin n₃) (Fin p) 𝕜) (a : 𝕜)
    (A : Tensor3 n₁ m n₃ 𝕜) (B : Tensor3 m n₂ n₃ 𝕜) :
    projGenProd W (a • A) B = a • projGenProd W A B := by
  rw [projGenProd_def, mode3Prod_smul_left, facewiseProd_smul_left, mode3Prod_smul_left,
    ← projGenProd_def]

/-- Scalar-right compatibility of `projGenProd`. -/
theorem projGenProd_smul_right (W : Matrix (Fin n₃) (Fin p) 𝕜) (a : 𝕜)
    (A : Tensor3 n₁ m n₃ 𝕜) (B : Tensor3 m n₂ n₃ 𝕜) :
    projGenProd W A (a • B) = a • projGenProd W A B := by
  rw [projGenProd_def, mode3Prod_smul_left, facewiseProd_smul_right, mode3Prod_smul_left,
    ← projGenProd_def]

/-- Commutativity of `projGenProd W` on `1 × 1 × n₃` tubes. -/
theorem projGenProd_tube_comm (W : Matrix (Fin n₃) (Fin p) 𝕜)
    (a b : Tensor3 1 1 n₃ 𝕜) :
    projGenProd W a b = projGenProd W b a := by
  have hcomm :
      facewiseProd (mode3Prod a Wᴴ) (mode3Prod b Wᴴ) =
        facewiseProd (mode3Prod b Wᴴ) (mode3Prod a Wᴴ) := by
    funext i j k
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, facewiseProd_apply, facewiseProd_apply,
      Fin.sum_univ_one, Fin.sum_univ_one, mul_comm]
  rw [projGenProd_def, hcomm, ← projGenProd_def]

/-- For `c ≠ 0` and `Q ∈ stiefelSet n₃ p 𝕜`, the Moore–Penrose pseudoinverse of `(c • Q)ᴴ` equals
`(star c)⁻¹ • Q`. -/
theorem pinv_smul_conjTranspose_of_mem_stiefelSet {c : 𝕜} (hc : c ≠ 0)
    {Q : Matrix (Fin n₃) (Fin p) 𝕜} (hQ : Q ∈ stiefelSet n₃ p 𝕜) :
    ((c • Q)ᴴ).pinv = (star c)⁻¹ • Q := by
  have hsc : star c ≠ 0 := star_ne_zero.mpr hc
  have hXG : (c • Q)ᴴ * ((star c)⁻¹ • Q) = 1 := by
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hsc,
      one_smul, mem_stiefelSet_iff.mp hQ]
  have hGX : ((star c)⁻¹ • Q) * (c • Q)ᴴ = Q * Qᴴ := by
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hsc,
      one_smul]
  rw [pinv_eq_iff_isMoorePenroseInverse, isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hXG, Matrix.one_mul]
  · rw [Matrix.mul_assoc, hXG, Matrix.mul_one]
  · rw [hXG]
    exact isHermitian_one
  · rw [hGX]
    exact isHermitian_mul_conjTranspose_self Q

/-- For `Q ∈ stiefelSet n₃ p 𝕜`, `projGenProd Q` coincides with `projProd Q`. -/
theorem projGenProd_eq_projProd_of_mem_stiefelSet {Q : Matrix (Fin n₃) (Fin p) 𝕜}
    (hQ : Q ∈ stiefelSet n₃ p 𝕜) (A : Tensor3 n₁ m n₃ 𝕜) (B : Tensor3 m n₂ n₃ 𝕜) :
    projGenProd Q A B = projProd Q A B := by
  have hpinv : (Qᴴ).pinv = Q := by
    simpa only [one_smul, star_one, inv_one] using
      pinv_smul_conjTranspose_of_mem_stiefelSet (one_ne_zero (α := 𝕜)) hQ
  rw [projGenProd_def, hpinv, ← projProd_def]

/-- Conjugate-linear scalar-multiple identity for `projGenProd`: for `c ≠ 0` and
`Q ∈ stiefelSet n₃ p 𝕜`, `projGenProd (c • Q) A B = star c • projProd Q A B`. -/
theorem projGenProd_smul_eq {c : 𝕜} (hc : c ≠ 0) {Q : Matrix (Fin n₃) (Fin p) 𝕜}
    (hQ : Q ∈ stiefelSet n₃ p 𝕜) (A : Tensor3 n₁ m n₃ 𝕜) (B : Tensor3 m n₂ n₃ 𝕜) :
    projGenProd (c • Q) A B = star c • projProd Q A B := by
  have hsc : star c ≠ 0 := star_ne_zero.mpr hc
  rw [projGenProd_def, pinv_smul_conjTranspose_of_mem_stiefelSet hc hQ]
  simp only [conjTranspose_smul, mode3Prod_smul_right, facewiseProd_smul_left,
    facewiseProd_smul_right, mode3Prod_smul_left, smul_smul]
  rw [← mul_assoc, inv_mul_cancel₀ hsc, one_mul, ← projProd_def]

/-- Real-scalar specialization of `projGenProd_smul_eq`: for nonzero `r : ℝ` and
`Q ∈ stiefelSet n₃ p 𝕜`, `projGenProd ((r : 𝕜) • Q) A B = (r : 𝕜) • projProd Q A B`. -/
theorem projGenProd_real_smul_eq {r : ℝ} (hr : r ≠ 0) {Q : Matrix (Fin n₃) (Fin p) 𝕜}
    (hQ : Q ∈ stiefelSet n₃ p 𝕜) (A : Tensor3 n₁ m n₃ 𝕜) (B : Tensor3 m n₂ n₃ 𝕜) :
    projGenProd ((r : 𝕜) • Q) A B = (r : 𝕜) • projProd Q A B := by
  have hrk : (r : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hr
  rw [projGenProd_smul_eq hrk hQ]
  change (starRingEnd 𝕜) (r : 𝕜) • projProd Q A B = (r : 𝕜) • projProd Q A B
  rw [RCLike.conj_ofReal]

/-- Associativity of `projGenProd (c • Q)` for nonzero `c : 𝕜` and `Q ∈ stiefelSet n₃ p 𝕜`. -/
theorem projGenProd_smul_stiefel_assoc {c : 𝕜} (hc : c ≠ 0) {Q : Matrix (Fin n₃) (Fin p) 𝕜}
    (hQ : Q ∈ stiefelSet n₃ p 𝕜) (A : Tensor3 n₁ m₁ n₃ 𝕜) (B : Tensor3 m₁ m₂ n₃ 𝕜)
    (C : Tensor3 m₂ n₂ n₃ 𝕜) :
    projGenProd (c • Q) (projGenProd (c • Q) A B) C =
      projGenProd (c • Q) A (projGenProd (c • Q) B C) := by
  rw [projGenProd_smul_eq hc hQ A B, projGenProd_smul_left,
    projGenProd_smul_eq hc hQ (projProd Q A B) C, projGenProd_smul_eq hc hQ B C,
    projGenProd_smul_right, projGenProd_smul_eq hc hQ A (projProd Q B C), projProd_assoc hQ]

/-- Conjugate-transpose reversal for `projGenProd (c • Q)` when `c ≠ 0` and
`Q ∈ stiefelSet n₃ p 𝕜`. -/
theorem projConjTranspose_projGenProd_smul {c : 𝕜} (hc : c ≠ 0) {Q : Matrix (Fin n₃) (Fin p) 𝕜}
    (hQ : Q ∈ stiefelSet n₃ p 𝕜) (A : Tensor3 n₁ m n₃ 𝕜) (B : Tensor3 m n₂ n₃ 𝕜) :
    projConjTranspose Q (projGenProd (c • Q) A B) =
      c • projProd Q (projConjTranspose Q B) (projConjTranspose Q A) := by
  have hct_smul (a : 𝕜) (X : Tensor3 n₁ n₂ n₃ 𝕜) :
      projConjTranspose Q (a • X) = star a • projConjTranspose Q X := by
    rw [projConjTranspose_def, mode3Prod_smul_left]
    have hfc : facewiseConjTranspose (a • mode3Prod X Qᴴ) =
        star a • facewiseConjTranspose (mode3Prod X Qᴴ) := by
      funext i j l
      simp [facewiseConjTranspose_apply, smul_eq_mul, mul_comm]
    rw [hfc, mode3Prod_smul_left, ← projConjTranspose_def]
  rw [projGenProd_smul_eq hc hQ, hct_smul, star_star, projConjTranspose_projProd hQ]

end GeneralizedProjProd

/-- Counterexample on rectangular Stiefel matrices (`p = 1 < n₃ = 2`) over `ℂ` refuting the
unconjugated scalar identity `projGenProd (c • Q) A B = c • projProd Q A B` at `c = Complex.I`. -/
theorem not_projGenProd_smul_eq_smul :
    ∃ (c : ℂ) (Q : Matrix (Fin 2) (Fin 1) ℂ) (A B : Tensor3 2 2 2 ℂ),
      c ≠ 0 ∧ Q ∈ stiefelSet 2 1 ℂ ∧ projGenProd (c • Q) A B ≠ c • projProd Q A B := by
  have hp : 1 ≤ 2 := by decide
  have hI : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ stiefelSet 2 2 ℂ := by simp [mem_stiefelSet_iff]
  let Q : Matrix (Fin 2) (Fin 1) ℂ := takeColsMat 1 hp
  have hQ : Q ∈ stiefelSet 2 1 ℂ := takeColsMat_mem_stiefelSet hI hp
  let A : Tensor3 2 2 2 ℂ := fun i j k ↦ if i = 0 ∧ j = 0 ∧ k = 0 then 1 else 0
  refine ⟨Complex.I, Q, A, A, Complex.I_ne_zero, hQ, fun hEq ↦ ?_⟩
  rw [projGenProd_smul_eq Complex.I_ne_zero hQ] at hEq
  have hval := congrArg (fun X : Tensor3 2 2 2 ℂ ↦ (X 0 0 0).im) hEq
  simp [projProd_def, facewiseProd_apply, Fin.sum_univ_two, Matrix.one_apply, Fin.castLE,
    Q, A] at hval
  norm_num at hval

/-! ### 2. Projected Products Example: `4 × 4` Haar Wavelet Matrix -/

section HaarExample

/-- The normalized `4 × 4` orthogonal Haar wavelet matrix `H₄`. -/
noncomputable def haar4Mat : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 2 : ℝ) • Matrix.of
    ![![1, 1, 1, 1],
      ![1, 1, -1, -1],
      ![Real.sqrt 2, -Real.sqrt 2, 0, 0],
      ![0, 0, Real.sqrt 2, -Real.sqrt 2]]

theorem haar4Mat_def :
    haar4Mat = (1 / 2 : ℝ) • Matrix.of
      ![![1, 1, 1, 1],
        ![1, 1, -1, -1],
        ![Real.sqrt 2, -Real.sqrt 2, 0, 0],
        ![0, 0, Real.sqrt 2, -Real.sqrt 2]] := by
  rfl

/-- Benchmark real tube `[2, 4, 6, 8]` in `ℝ^{1 × 1 × 4}` for the `4 × 4` Haar example. -/
def haar4VecA : Tensor3 1 1 4 ℝ := ofTubeVec ![2, 4, 6, 8]

theorem haar4VecA_def : haar4VecA = ofTubeVec ![2, 4, 6, 8] := by rfl

/-- Benchmark real tube `[1, -1, 1, 0]` in `ℝ^{1 × 1 × 4}` for the `4 × 4` Haar example. -/
def haar4VecB : Tensor3 1 1 4 ℝ := ofTubeVec ![1, -1, 1, 0]

theorem haar4VecB_def : haar4VecB = ofTubeVec ![1, -1, 1, 0] := by rfl

/-- The transposed `4 × 4` Haar wavelet matrix `M = haar4Matᵀ` is orthogonal
(`haar4Matᵀ ∈ stiefelSet 4 4 ℝ`). -/
theorem haar4Mat_transpose_mem_stiefelSet : haar4Matᵀ ∈ stiefelSet 4 4 ℝ := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [mem_stiefelSet_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp only [haar4Mat_def, Matrix.mul_apply, conjTranspose_apply, transpose_apply,
        Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, star_trivial, Fin.sum_univ_four,
        Fin.isValue, Matrix.one_apply]
      first | (norm_num; done) | (norm_num; ring_nf; rw [hsq]; ring)

private lemma haar4_first_proj_eq (hp : 2 ≤ 4) :
    (firstRowsMat haar4Matᵀ hp)ᴴ * firstRowsMat haar4Matᵀ hp =
      Matrix.of
        ![![1 / 2, 1 / 2, 0, 0], ![1 / 2, 1 / 2, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 0]] := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp only [Matrix.mul_apply, conjTranspose_apply, firstRowsMat_apply, transpose_apply,
        haar4Mat_def, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, star_trivial,
        Fin.sum_univ_two, Fin.castLE, Fin.isValue]
      first | (norm_num; done) | (norm_num; ring_nf; rw [hsq]; ring)

private lemma haar4_last_proj_eq (hp : 2 ≤ 4) :
    (lastRowsMat haar4Matᵀ hp)ᴴ * lastRowsMat haar4Matᵀ hp =
      Matrix.of
        ![![1 / 2, -1 / 2, 0, 0], ![-1 / 2, 1 / 2, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 1]] := by
  have hsum := conjTranspose_firstRowsMat_mul_add_conjTranspose_lastRowsMat_mul
    haar4Mat_transpose_mem_stiefelSet hp
  have hlast : (lastRowsMat haar4Matᵀ hp)ᴴ * lastRowsMat haar4Matᵀ hp =
      1 - (firstRowsMat haar4Matᵀ hp)ᴴ * firstRowsMat haar4Matᵀ hp :=
    eq_sub_of_add_eq' hsum
  rw [hlast, haar4_first_proj_eq hp]
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
      norm_num

private lemma mode3Prod_ofTubeVec_four (v w : Fin 4 → ℝ) (P : Matrix (Fin 4) (Fin 4) ℝ)
    (h : ∀ k : Fin 4, ∑ l : Fin 4, P k l * v l = w k) :
    mode3Prod (ofTubeVec v) P = ofTubeVec w := by
  funext i j k
  rw [mode3Prod_apply, ofTubeVec_apply]
  simpa only [ofTubeVec_apply] using h k

/-- Orthogonal projections of `haar4VecA` and `haar4VecB` onto `\mathrm{col}(Q)` for `p = 2`,
giving `[3, 3, 6, 0]` and `[0, 0, 1, 0]`. -/
theorem haar4_proj_first_tubes (hp : 2 ≤ 4) :
    mode3Prod haar4VecA ((firstRowsMat haar4Matᵀ hp)ᴴ * firstRowsMat haar4Matᵀ hp) =
        ofTubeVec ![3, 3, 6, 0] ∧
      mode3Prod haar4VecB ((firstRowsMat haar4Matᵀ hp)ᴴ * firstRowsMat haar4Matᵀ hp) =
        ofTubeVec ![0, 0, 1, 0] := by
  rw [haar4_first_proj_eq hp, haar4VecA_def, haar4VecB_def]
  refine ⟨mode3Prod_ofTubeVec_four _ _ _ fun k ↦ ?_,
    mode3Prod_ofTubeVec_four _ _ _ fun k ↦ ?_⟩ <;>
    · fin_cases k <;>
        · simp only [Fin.sum_univ_four, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
          norm_num

/-- Orthogonal projections of `haar4VecA` and `haar4VecB` onto `\mathrm{col}(Q_⊥)` for `p = 2`,
giving `[-1, 1, 0, 8]` and `[1, -1, 0, 0]`. -/
theorem haar4_proj_last_tubes (hp : 2 ≤ 4) :
    mode3Prod haar4VecA ((lastRowsMat haar4Matᵀ hp)ᴴ * lastRowsMat haar4Matᵀ hp) =
        ofTubeVec ![-1, 1, 0, 8] ∧
      mode3Prod haar4VecB ((lastRowsMat haar4Matᵀ hp)ᴴ * lastRowsMat haar4Matᵀ hp) =
        ofTubeVec ![1, -1, 0, 0] := by
  rw [haar4_last_proj_eq hp, haar4VecA_def, haar4VecB_def]
  refine ⟨mode3Prod_ofTubeVec_four _ _ _ fun k ↦ ?_,
    mode3Prod_ofTubeVec_four _ _ _ fun k ↦ ?_⟩ <;>
    · fin_cases k <;>
        · simp only [Fin.sum_univ_four, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
          norm_num

/-- The `\mathrm{col}(Q)`-projected Haar tubes lie in the nullspace of
`Q_⊥^H = lastRowsMat haar4Matᵀ hp`. -/
theorem haar4_proj_first_tubes_nullspace (hp : 2 ≤ 4) :
    mode3Prod (mode3Prod haar4VecA ((firstRowsMat haar4Matᵀ hp)ᴴ * firstRowsMat haar4Matᵀ hp))
        (lastRowsMat haar4Matᵀ hp) = 0 ∧
      mode3Prod (mode3Prod haar4VecB ((firstRowsMat haar4Matᵀ hp)ᴴ * firstRowsMat haar4Matᵀ hp))
        (lastRowsMat haar4Matᵀ hp) = 0 := by
  have hzero :
      lastRowsMat haar4Matᵀ hp *
        ((firstRowsMat haar4Matᵀ hp)ᴴ * firstRowsMat haar4Matᵀ hp) = 0 := by
    rw [← Matrix.mul_assoc,
      lastRowsMat_mul_conjTranspose_firstRowsMat haar4Mat_transpose_mem_stiefelSet hp,
      Matrix.zero_mul]
  rw [mode3Prod_mode3Prod, mode3Prod_mode3Prod, hzero, mode3Prod_zero_right, mode3Prod_zero_right]
  exact ⟨rfl, rfl⟩

/-- Projected product `a ⋆_{Q^H}' b = [3, 3, 3, 0]` on the first `p = 2` Haar rows. -/
theorem haar4_projProd_first_eq (hp : 2 ≤ 4) :
    projProd (firstRowsMat haar4Matᵀ hp)ᴴ haar4VecA haar4VecB = ofTubeVec ![3, 3, 3, 0] := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  funext i j k
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  fin_cases k <;>
    · simp only [projProd_def, mode3Prod_apply, facewiseProd_apply, conjTranspose_conjTranspose,
        conjTranspose_apply, firstRowsMat_apply, transpose_apply, haar4Mat_def, haar4VecA_def,
        haar4VecB_def, Matrix.smul_apply, Matrix.of_apply, ofTubeVec_apply, smul_eq_mul,
        star_trivial, Fin.sum_univ_one, Fin.sum_univ_two, Fin.sum_univ_four, Fin.castLE,
        Fin.isValue, Matrix.cons_val]
      first | (norm_num; done) | (norm_num; ring_nf; rw [hsq]; ring)

/-- Complementary projected product `a ⋆_{Q_⊥^H}' b = [-1, 1, 0, 8]` on the last `2` Haar rows. -/
theorem haar4_projProd_last_eq (hp : 2 ≤ 4) :
    projProd (lastRowsMat haar4Matᵀ hp)ᴴ haar4VecA haar4VecB = ofTubeVec ![-1, 1, 0, 8] := by
  have hb : mode3Prod haar4VecB (lastRowsMat haar4Matᵀ hp) =
      ofFrontalSlices fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    funext i j l
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, mode3Prod_apply, ofFrontalSlices_apply]
    match l with
    | ⟨0, _⟩ =>
      simp only [lastRowsMat_apply, transpose_apply, haar4Mat_def, haar4VecB_def,
        Matrix.smul_apply, Matrix.of_apply, ofTubeVec_apply, Matrix.one_apply_eq, smul_eq_mul,
        Fin.sum_univ_four, Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
      norm_num
    | ⟨1, _⟩ =>
      simp only [lastRowsMat_apply, transpose_apply, haar4Mat_def, haar4VecB_def,
        Matrix.smul_apply, Matrix.of_apply, ofTubeVec_apply, Matrix.one_apply_eq, smul_eq_mul,
        Fin.sum_univ_four, Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
      norm_num
    | ⟨_ + 2, hl⟩ => omega
  have hface : facewiseProd (mode3Prod haar4VecA (lastRowsMat haar4Matᵀ hp))
      (mode3Prod haar4VecB (lastRowsMat haar4Matᵀ hp)) =
      mode3Prod haar4VecA (lastRowsMat haar4Matᵀ hp) := by
    rw [hb]
    refine eq_of_frontalSlice_eq fun l ↦ ?_
    rw [frontalSlice_facewiseProd, frontalSlice_ofFrontalSlices, Matrix.mul_one]
  rw [projProd_def, conjTranspose_conjTranspose, hface, mode3Prod_mode3Prod]
  exact (haar4_proj_last_tubes hp).1

/-- Full `⋆_M`-product `a ⋆_M b = [2, 4, 3, 8]` for `M = haar4Matᵀ`. -/
theorem haar4_starMProd_eq :
    starMProd haar4Matᵀ haar4VecA haar4VecB = ofTubeVec ![2, 4, 3, 8] := by
  have hp : 2 ≤ 4 := by decide
  rw [starMProd_eq_projProd_add_projProd_perp haar4Mat_transpose_mem_stiefelSet hp,
    haar4_projProd_first_eq hp, haar4_projProd_last_eq hp]
  funext i j k
  fin_cases k <;>
    · simp only [Pi.add_apply, ofTubeVec_apply]
      norm_num

/-- On the `4 × 4` Haar wavelet example (`p = 2`), transforming `a ⋆_{Q_⊥^H}' b` by the full
`4 × 4` matrix `M = haar4Matᵀ` is nonzero, whereas its first `2` frontal slices vanish. -/
theorem haar4_projProd_last_mode3Prod_ne_zero :
    mode3Prod (projProd (lastRowsMat haar4Matᵀ (by decide : 2 ≤ 4))ᴴ haar4VecA haar4VecB)
      haar4Matᵀ ≠ 0 := by
  let hp : 2 ≤ 4 := by decide
  intro h0
  have hrec : projProd (lastRowsMat haar4Matᵀ hp)ᴴ haar4VecA haar4VecB = 0 := by
    calc projProd (lastRowsMat haar4Matᵀ hp)ᴴ haar4VecA haar4VecB
        = mode3Prod (projProd (lastRowsMat haar4Matᵀ hp)ᴴ haar4VecA haar4VecB)
            ((haar4Matᵀ)ᴴ * haar4Matᵀ) := by
            rw [mem_stiefelSet_iff.mp haar4Mat_transpose_mem_stiefelSet, mode3Prod_one]
      _ = mode3Prod (mode3Prod (projProd (lastRowsMat haar4Matᵀ hp)ᴴ haar4VecA haar4VecB)
            haar4Matᵀ) (haar4Matᵀ)ᴴ := (mode3Prod_mode3Prod _ _ _).symm
      _ = 0 := by rw [h0, mode3Prod_zero_left]
  rw [haar4_projProd_last_eq hp] at hrec
  have hval := congrArg (fun X : Tensor3 1 1 4 ℝ ↦ X 0 0 3) hrec
  simp only [ofTubeVec_apply, Fin.isValue, Matrix.cons_val_three, Pi.zero_apply] at hval
  norm_num at hval

end HaarExample

end Papers.arxiv_2409_19402
