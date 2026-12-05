module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Gerasimov, D. R. Lebedev, S. V.
   Oblezin, "The Hecke-Baxter operators via Heisenberg group extensions", arXiv:2412.11604,
   https://arxiv.org/abs/2412.11604. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11604.MatrixElement
public import Papers.arxiv_2412_11604.SymplecticExtension

/-!
# Symplectic Differential Operators on `𝓢(Mat_n(ℝ), ℂ)` and Metaplectic Eigenvalues

This file formalizes the analytic differential-operator realization of `𝔥𝔰𝔭^L_{2n}` and
`𝔥𝔰𝔭^R_{2n}` on the matrix Schwartz space `𝓢(Mat_n(ℝ), ℂ)` from Section 5 of
Gerasimov–Lebedev–Oblezin (`arXiv:2412.11604`, `main.tex:1485–1498`, `1582–1636`):

1. Quadratic symplectic continuous linear operators `schwartzMatBL`, `schwartzMatCL`,
   `schwartzMatBR`, `schwartzMatCR`, together with the sign-corrected right operators
   `schwartzMatBRCorrected` and `schwartzMatCRCorrected`.
2. Full commutator verification of `(1353)`–`(1358)` and `(1371)`–`(1374)` and the resulting
   genuine `ℝ`-Lie algebra representation `schwartzHspLeftRep` on `𝓢(Mat_n(ℝ), ℂ)` for `c ≠ 0`.
3. Exact metaplectic eigenvalue computation of `b^L_{ij} - c^L_{ij}` and `b^R_{ij} - c^R_{ij}`
   on the Gaussian spherical vector `matrixGaussian n c hc` (`main.tex:1586, 1601`), showing
   vanishing for `i ≠ j` and eigenvalue `∓ i n` on the diagonal `i = j`.
4. Exact evaluation of `b^R_{ij} - c^L_{ij}` on the Dirac-delta Whittaker tempered distribution
   `matrixWhittakerDist n` (`main.tex:1619`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2412.11604`), Section 5:
- Symplectic differential operators (`main.tex:1485–1498`): `schwartzMatBL`, `schwartzMatCL`,
  `schwartzMatBR`, `schwartzMatCR`, `schwartzMatBRCorrected`, `schwartzMatCRCorrected`,
  `schwartzHspLeftRep`.
- Action on the Gaussian spherical vector (`main.tex:1586, 1601`):
  `schwartzMatBL_sub_CL_matrixGaussian`, `schwartzMatBL_sub_CL_matrixGaussian_of_ne`,
  `schwartzMatBL_sub_CL_matrixGaussian_diag`, `schwartzMatBR_sub_CR_matrixGaussian`.
- Action on the Whittaker covector (`main.tex:1619`): `matrixWhittakerDist_BR_sub_CL`.
-/

public section

namespace Papers.arxiv_2412_11604

open Complex Matrix
open scoped Matrix.Norms.Elementwise SchwartzMap

/-! ### 1. Quadratic symplectic operators on `𝓢(Mat_n(ℝ), ℂ)` (`main.tex:1485–1498`) -/

section SymplecticSchwartzOperators

/-- Left symplectic operator `π(b^L_{ij}) = i c ∑_k ∂_{ik} ∂_{jk}` on `𝓢(Mat_n(ℝ), ℂ)`
(`main.tex` eq. `(1486)`). -/
noncomputable def schwartzMatBL (n : ℕ) (c : ℝ) (i j : Fin n) :
    𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) →L[ℂ] 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) :=
  (Complex.I * (c : ℂ)) •
    ∑ k : Fin n, (schwartzPDeriv n i k).comp (schwartzPDeriv n j k)

/-- Left symplectic operator `π(c^L_{ij}) = (i / c) ∑_k x_{ik} x_{jk}` on `𝓢(Mat_n(ℝ), ℂ)`
(`main.tex` eq. `(1492)`). -/
noncomputable def schwartzMatCL (n : ℕ) (c : ℝ) (i j : Fin n) :
    𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) →L[ℂ] 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) :=
  (Complex.I / (c : ℂ)) •
    ∑ k : Fin n, (schwartzCoordMul n i k).comp (schwartzCoordMul n j k)

/-- Right symplectic operator `b^R_{ij} = (i / c) ∑_k x_{ki} x_{kj}` on `𝓢(Mat_n(ℝ), ℂ)`
(`main.tex` eq. `(1489)`). -/
noncomputable def schwartzMatBR (n : ℕ) (c : ℝ) (i j : Fin n) :
    𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) →L[ℂ] 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) :=
  (Complex.I / (c : ℂ)) •
    ∑ k : Fin n, (schwartzCoordMul n k i).comp (schwartzCoordMul n k j)

/-- Right symplectic operator `c^R_{ij} = i c ∑_k ∂_{ki} ∂_{kj}` on `𝓢(Mat_n(ℝ), ℂ)`
(`main.tex` eq. `(1495)`, repairing the repeated-index typo `x_{ki} x_{ki}` to `x_{ki} x_{kj}`). -/
noncomputable def schwartzMatCR (n : ℕ) (c : ℝ) (i j : Fin n) :
    𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) →L[ℂ] 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) :=
  (Complex.I * (c : ℂ)) •
    ∑ k : Fin n, (schwartzPDeriv n k i).comp (schwartzPDeriv n k j)

/-- Sign-corrected right operator `-b^R_{ij}` matching the `𝔥𝔰𝔭^R_{2n}` bracket sign in
`main.tex` eq. `(1379)`. -/
noncomputable def schwartzMatBRCorrected (n : ℕ) (c : ℝ) (i j : Fin n) :
    𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) →L[ℂ] 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) :=
  -schwartzMatBR n c i j

/-- Sign-corrected right operator `-c^R_{ij}` matching the `𝔥𝔰𝔭^R_{2n}` bracket sign in
`main.tex` eq. `(1381)`. -/
noncomputable def schwartzMatCRCorrected (n : ℕ) (c : ℝ) (i j : Fin n) :
    𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) →L[ℂ] 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) :=
  -schwartzMatCR n c i j

theorem schwartzMatBL_def (n : ℕ) (c : ℝ) (i j : Fin n) :
    schwartzMatBL n c i j =
      (Complex.I * (c : ℂ)) •
        ∑ k : Fin n, (schwartzPDeriv n i k).comp (schwartzPDeriv n j k) := by
  rfl

theorem schwartzMatCL_def (n : ℕ) (c : ℝ) (i j : Fin n) :
    schwartzMatCL n c i j =
      (Complex.I / (c : ℂ)) •
        ∑ k : Fin n, (schwartzCoordMul n i k).comp (schwartzCoordMul n j k) := by
  rfl

theorem schwartzMatBR_def (n : ℕ) (c : ℝ) (i j : Fin n) :
    schwartzMatBR n c i j =
      (Complex.I / (c : ℂ)) •
        ∑ k : Fin n, (schwartzCoordMul n k i).comp (schwartzCoordMul n k j) := by
  rfl

theorem schwartzMatCR_def (n : ℕ) (c : ℝ) (i j : Fin n) :
    schwartzMatCR n c i j =
      (Complex.I * (c : ℂ)) •
        ∑ k : Fin n, (schwartzPDeriv n k i).comp (schwartzPDeriv n k j) := by
  rfl

theorem schwartzMatBRCorrected_def (n : ℕ) (c : ℝ) (i j : Fin n) :
    schwartzMatBRCorrected n c i j = -schwartzMatBR n c i j := by
  rfl

theorem schwartzMatCRCorrected_def (n : ℕ) (c : ℝ) (i j : Fin n) :
    schwartzMatCRCorrected n c i j = -schwartzMatCR n c i j := by
  rfl

@[simp]
theorem schwartzMatBL_apply (n : ℕ) (c : ℝ) (i j : Fin n)
    (f : 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ)) (x : Matrix (Fin n) (Fin n) ℝ) :
    schwartzMatBL n c i j f x =
      (Complex.I * (c : ℂ)) *
        ∑ k : Fin n, schwartzPDeriv n i k (schwartzPDeriv n j k f) x := by
  rw [schwartzMatBL_def]
  simp only [smul_apply, sum_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]

@[simp]
theorem schwartzMatCL_apply (n : ℕ) (c : ℝ) (i j : Fin n)
    (f : 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ)) (x : Matrix (Fin n) (Fin n) ℝ) :
    schwartzMatCL n c i j f x =
      (Complex.I / (c : ℂ)) *
        ∑ k : Fin n, (x i k : ℂ) * ((x j k : ℂ) * f x) := by
  rw [schwartzMatCL_def]
  simp only [smul_apply, sum_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    schwartzCoordMul_apply]

@[simp]
theorem schwartzMatBR_apply (n : ℕ) (c : ℝ) (i j : Fin n)
    (f : 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ)) (x : Matrix (Fin n) (Fin n) ℝ) :
    schwartzMatBR n c i j f x =
      (Complex.I / (c : ℂ)) *
        ∑ k : Fin n, (x k i : ℂ) * ((x k j : ℂ) * f x) := by
  rw [schwartzMatBR_def]
  simp only [smul_apply, sum_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    schwartzCoordMul_apply]

@[simp]
theorem schwartzMatCR_apply (n : ℕ) (c : ℝ) (i j : Fin n)
    (f : 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ)) (x : Matrix (Fin n) (Fin n) ℝ) :
    schwartzMatCR n c i j f x =
      (Complex.I * (c : ℂ)) *
        ∑ k : Fin n, schwartzPDeriv n k i (schwartzPDeriv n k j f) x := by
  rw [schwartzMatCR_def]
  simp only [smul_apply, sum_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]

@[simp]
theorem schwartzMatBRCorrected_apply (n : ℕ) (c : ℝ) (i j : Fin n)
    (f : 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ)) (x : Matrix (Fin n) (Fin n) ℝ) :
    schwartzMatBRCorrected n c i j f x = -schwartzMatBR n c i j f x := by
  rfl

@[simp]
theorem schwartzMatCRCorrected_apply (n : ℕ) (c : ℝ) (i j : Fin n)
    (f : 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ)) (x : Matrix (Fin n) (Fin n) ℝ) :
    schwartzMatCRCorrected n c i j f x = -schwartzMatCR n c i j f x := by
  rfl

theorem schwartzMatBL_symm (n : ℕ) (c : ℝ) (i j : Fin n) :
    schwartzMatBL n c j i = schwartzMatBL n c i j := by
  rw [schwartzMatBL_def, schwartzMatBL_def]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ schwartzPDeriv_comm n j k i k

theorem schwartzMatCL_symm (n : ℕ) (c : ℝ) (i j : Fin n) :
    schwartzMatCL n c j i = schwartzMatCL n c i j := by
  rw [schwartzMatCL_def, schwartzMatCL_def]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ schwartzCoordMul_comm n j k i k

theorem schwartzMatBR_symm (n : ℕ) (c : ℝ) (i j : Fin n) :
    schwartzMatBR n c j i = schwartzMatBR n c i j := by
  rw [schwartzMatBR_def, schwartzMatBR_def]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ schwartzCoordMul_comm n k j k i

theorem schwartzMatCR_symm (n : ℕ) (c : ℝ) (i j : Fin n) :
    schwartzMatCR n c j i = schwartzMatCR n c i j := by
  rw [schwartzMatCR_def, schwartzMatCR_def]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ schwartzPDeriv_comm n k j k i

end SymplecticSchwartzOperators

/-! ### 2. Quadratic commutation relations on `𝓢(Mat_n(ℝ), ℂ)` -/

section QuadraticCommutators

private lemma clm_mul_eq_comp {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (A B : E →L[ℂ] E) : A * B = A.comp B := by rfl

private lemma clm_comm_sum_sum {R : Type*} [Ring R] {ι : Type*} [Fintype ι] (A B : ι → R) :
    (∑ r : ι, A r) * (∑ s : ι, B s) - (∑ s : ι, B s) * (∑ r : ι, A r) =
      ∑ r : ι, ∑ s : ι, (A r * B s - B s * A r) := by
  rw [Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun s r ↦ B s * A r)]
  simp_rw [← Finset.sum_sub_distrib]

private lemma clm_comm_id_right {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousConstSMul ℂ E] (A : E →L[ℂ] E) (z : ℂ) :
    A * (z • ContinuousLinearMap.id ℂ E) - (z • ContinuousLinearMap.id ℂ E) * A = 0 := by
  rw [mul_smul_comm, smul_mul_assoc]
  change z • (A.comp (ContinuousLinearMap.id ℂ E)) -
    z • ((ContinuousLinearMap.id ℂ E).comp A) = 0
  simp

private lemma clm_comm_shift_left {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousConstSMul ℂ E] (A B : E →L[ℂ] E) (a : ℂ) :
    (A + a • ContinuousLinearMap.id ℂ E) * B - B * (A + a • ContinuousLinearMap.id ℂ E) =
    A * B - B * A := by
  have h := clm_comm_id_right B a
  have hsub : (A + a • ContinuousLinearMap.id ℂ E) * B - B * (A + a • ContinuousLinearMap.id ℂ E) =
      (A * B - B * A) - (B * (a • ContinuousLinearMap.id ℂ E) -
        (a • ContinuousLinearMap.id ℂ E) * B) := by
    simp only [add_mul, mul_add]; abel
  rw [hsub, h, sub_zero]

private lemma clm_comm_neg_shift_left {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousConstSMul ℂ E] (A B : E →L[ℂ] E) (a : ℂ) :
    (-A - a • ContinuousLinearMap.id ℂ E) * B - B * (-A - a • ContinuousLinearMap.id ℂ E) =
    -(A * B - B * A) := by
  have h := clm_comm_shift_left (-A) B (-a)
  simp only [neg_smul, ← sub_eq_add_neg, neg_mul, mul_neg] at h
  rw [h]; abel

private lemma clm_comm_coord_pderiv (n : ℕ) (i j k l : Fin n) :
    schwartzCoordMul n i j * schwartzPDeriv n k l -
        schwartzPDeriv n k l * schwartzCoordMul n i j =
      -(if k = i ∧ l = j then (1 : ℂ) else 0) •
        ContinuousLinearMap.id ℂ 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) := by
  have h : schwartzPDeriv n k l * schwartzCoordMul n i j -
      schwartzCoordMul n i j * schwartzPDeriv n k l =
      (if k = i ∧ l = j then (1 : ℂ) else 0) •
        ContinuousLinearMap.id ℂ 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) :=
    schwartzPDeriv_comp_coordMul n k l i j
  calc
    schwartzCoordMul n i j * schwartzPDeriv n k l -
        schwartzPDeriv n k l * schwartzCoordMul n i j
        = -(schwartzPDeriv n k l * schwartzCoordMul n i j -
            schwartzCoordMul n i j * schwartzPDeriv n k l) := by abel
    _ = -(if k = i ∧ l = j then (1 : ℂ) else 0) •
          ContinuousLinearMap.id ℂ 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) := by rw [h, neg_smul]

private lemma clm_comm_DD_M (n : ℕ) (a₁ b₁ a₂ b₂ k l : Fin n) :
    (schwartzPDeriv n a₁ b₁ * schwartzPDeriv n a₂ b₂) * schwartzCoordMul n k l -
        schwartzCoordMul n k l * (schwartzPDeriv n a₁ b₁ * schwartzPDeriv n a₂ b₂) =
      (if a₂ = k ∧ b₂ = l then (1 : ℂ) else 0) • schwartzPDeriv n a₁ b₁ +
        (if a₁ = k ∧ b₁ = l then (1 : ℂ) else 0) • schwartzPDeriv n a₂ b₂ := by
  set D₁ := schwartzPDeriv n a₁ b₁
  set D₂ := schwartzPDeriv n a₂ b₂
  set M := schwartzCoordMul n k l
  have h1 : D₂ * M - M * D₂ =
      (if a₂ = k ∧ b₂ = l then (1 : ℂ) else 0) •
        ContinuousLinearMap.id ℂ 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) :=
    schwartzPDeriv_comp_coordMul n a₂ b₂ k l
  have h2 : D₁ * M - M * D₁ =
      (if a₁ = k ∧ b₁ = l then (1 : ℂ) else 0) •
        ContinuousLinearMap.id ℂ 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) :=
    schwartzPDeriv_comp_coordMul n a₁ b₁ k l
  calc
    (D₁ * D₂) * M - M * (D₁ * D₂)
        = D₁ * (D₂ * M - M * D₂) + (D₁ * M - M * D₁) * D₂ := by
          simp only [mul_sub, sub_mul, mul_assoc]; abel
    _ = (if a₂ = k ∧ b₂ = l then (1 : ℂ) else 0) • D₁ +
          (if a₁ = k ∧ b₁ = l then (1 : ℂ) else 0) • D₂ := by
          rw [h1, h2, mul_smul_comm, smul_mul_assoc]; rfl

private lemma clm_comm_MM_D (n : ℕ) (a₁ b₁ a₂ b₂ k l : Fin n) :
    (schwartzCoordMul n a₁ b₁ * schwartzCoordMul n a₂ b₂) * schwartzPDeriv n k l -
        schwartzPDeriv n k l * (schwartzCoordMul n a₁ b₁ * schwartzCoordMul n a₂ b₂) =
      -(if k = a₂ ∧ l = b₂ then (1 : ℂ) else 0) • schwartzCoordMul n a₁ b₁ -
        (if k = a₁ ∧ l = b₁ then (1 : ℂ) else 0) • schwartzCoordMul n a₂ b₂ := by
  set M₁ := schwartzCoordMul n a₁ b₁
  set M₂ := schwartzCoordMul n a₂ b₂
  set D := schwartzPDeriv n k l
  calc
    (M₁ * M₂) * D - D * (M₁ * M₂)
        = M₁ * (M₂ * D - D * M₂) + (M₁ * D - D * M₁) * M₂ := by
          simp only [mul_sub, sub_mul, mul_assoc]; abel
    _ = -(if k = a₂ ∧ l = b₂ then (1 : ℂ) else 0) • M₁ -
          (if k = a₁ ∧ l = b₁ then (1 : ℂ) else 0) • M₂ := by
          rw [clm_comm_coord_pderiv, clm_comm_coord_pderiv, mul_smul_comm, smul_mul_assoc]
          have h1 : M₁ * ContinuousLinearMap.id ℂ 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) = M₁ :=
            ContinuousLinearMap.comp_id M₁
          have h2 : ContinuousLinearMap.id ℂ 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) * M₂ = M₂ :=
            ContinuousLinearMap.id_comp M₂
          rw [h1, h2, neg_smul, neg_smul, sub_eq_add_neg]

private lemma clm_comm_MD_DD (n : ℕ) (a b c d p₁ q₁ p₂ q₂ : Fin n) :
    (schwartzCoordMul n a b * schwartzPDeriv n c d) *
        (schwartzPDeriv n p₁ q₁ * schwartzPDeriv n p₂ q₂) -
      (schwartzPDeriv n p₁ q₁ * schwartzPDeriv n p₂ q₂) *
        (schwartzCoordMul n a b * schwartzPDeriv n c d) =
      -(if p₂ = a ∧ q₂ = b then (1 : ℂ) else 0) •
          (schwartzPDeriv n p₁ q₁ * schwartzPDeriv n c d) -
        (if p₁ = a ∧ q₁ = b then (1 : ℂ) else 0) •
          (schwartzPDeriv n p₂ q₂ * schwartzPDeriv n c d) := by
  set M := schwartzCoordMul n a b
  set D := schwartzPDeriv n c d
  set D₁ := schwartzPDeriv n p₁ q₁
  set D₂ := schwartzPDeriv n p₂ q₂
  have hD1 : D * D₁ = D₁ * D := schwartzPDeriv_comm n c d p₁ q₁
  have hD2 : D * D₂ = D₂ * D := schwartzPDeriv_comm n c d p₂ q₂
  have hcomm : D * (D₁ * D₂) = (D₁ * D₂) * D := by
    calc
      D * (D₁ * D₂) = (D * D₁) * D₂ := (mul_assoc _ _ _).symm
      _ = (D₁ * D) * D₂ := by rw [hD1]
      _ = D₁ * (D * D₂) := mul_assoc _ _ _
      _ = D₁ * (D₂ * D) := by rw [hD2]
      _ = (D₁ * D₂) * D := (mul_assoc _ _ _).symm
  calc
    (M * D) * (D₁ * D₂) - (D₁ * D₂) * (M * D)
        = -((D₁ * D₂) * M - M * (D₁ * D₂)) * D := by
          rw [mul_assoc M D, hcomm, ← mul_assoc, ← mul_assoc, ← mul_assoc]
          simp only [neg_sub, sub_mul]
    _ = -(if p₂ = a ∧ q₂ = b then (1 : ℂ) else 0) • (D₁ * D) -
          (if p₁ = a ∧ q₁ = b then (1 : ℂ) else 0) • (D₂ * D) := by
          rw [clm_comm_DD_M, neg_add, add_mul, neg_mul, neg_mul, smul_mul_assoc,
            smul_mul_assoc, ← neg_smul, sub_eq_add_neg]

private lemma clm_comm_MD_MM (n : ℕ) (a b c d p₁ q₁ p₂ q₂ : Fin n) :
    (schwartzCoordMul n a b * schwartzPDeriv n c d) *
        (schwartzCoordMul n p₁ q₁ * schwartzCoordMul n p₂ q₂) -
      (schwartzCoordMul n p₁ q₁ * schwartzCoordMul n p₂ q₂) *
        (schwartzCoordMul n a b * schwartzPDeriv n c d) =
      (if c = p₂ ∧ d = q₂ then (1 : ℂ) else 0) •
          (schwartzCoordMul n a b * schwartzCoordMul n p₁ q₁) +
        (if c = p₁ ∧ d = q₁ then (1 : ℂ) else 0) •
          (schwartzCoordMul n a b * schwartzCoordMul n p₂ q₂) := by
  set M := schwartzCoordMul n a b
  set D := schwartzPDeriv n c d
  set M₁ := schwartzCoordMul n p₁ q₁
  set M₂ := schwartzCoordMul n p₂ q₂
  have hM1 : M * M₁ = M₁ * M := schwartzCoordMul_comm n a b p₁ q₁
  have hM2 : M * M₂ = M₂ * M := schwartzCoordMul_comm n a b p₂ q₂
  have hcomm : M * (M₁ * M₂) = (M₁ * M₂) * M := by
    calc
      M * (M₁ * M₂) = (M * M₁) * M₂ := (mul_assoc _ _ _).symm
      _ = (M₁ * M) * M₂ := by rw [hM1]
      _ = M₁ * (M * M₂) := mul_assoc _ _ _
      _ = M₁ * (M₂ * M) := by rw [hM2]
      _ = (M₁ * M₂) * M := (mul_assoc _ _ _).symm
  calc
    (M * D) * (M₁ * M₂) - (M₁ * M₂) * (M * D)
        = -(M * ((M₁ * M₂) * D - D * (M₁ * M₂))) := by
          rw [mul_assoc M D, ← mul_assoc (M₁ * M₂), ← hcomm, mul_assoc M, mul_sub]; abel
    _ = (if c = p₂ ∧ d = q₂ then (1 : ℂ) else 0) • (M * M₁) +
          (if c = p₁ ∧ d = q₁ then (1 : ℂ) else 0) • (M * M₂) := by
          rw [clm_comm_MM_D, mul_sub, neg_sub, mul_smul_comm, mul_smul_comm, neg_smul,
            sub_neg_eq_add, add_comm]

private lemma clm_comm_DD_MM (n : ℕ) (a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : Fin n) :
    (schwartzPDeriv n a₁ b₁ * schwartzPDeriv n a₂ b₂) *
        (schwartzCoordMul n c₁ d₁ * schwartzCoordMul n c₂ d₂) -
      (schwartzCoordMul n c₁ d₁ * schwartzCoordMul n c₂ d₂) *
        (schwartzPDeriv n a₁ b₁ * schwartzPDeriv n a₂ b₂) =
      (if a₂ = c₁ ∧ b₂ = d₁ then (1 : ℂ) else 0) •
          (schwartzCoordMul n c₂ d₂ * schwartzPDeriv n a₁ b₁) +
        (if a₁ = c₁ ∧ b₁ = d₁ then (1 : ℂ) else 0) •
          (schwartzCoordMul n c₂ d₂ * schwartzPDeriv n a₂ b₂) +
        (if a₂ = c₂ ∧ b₂ = d₂ then (1 : ℂ) else 0) •
          (schwartzCoordMul n c₁ d₁ * schwartzPDeriv n a₁ b₁) +
        (if a₁ = c₂ ∧ b₁ = d₂ then (1 : ℂ) else 0) •
          (schwartzCoordMul n c₁ d₁ * schwartzPDeriv n a₂ b₂) +
        ((if a₂ = c₁ ∧ b₂ = d₁ then (1 : ℂ) else 0) * (if a₁ = c₂ ∧ b₁ = d₂ then (1 : ℂ) else 0) +
         (if a₁ = c₁ ∧ b₁ = d₁ then (1 : ℂ) else 0) * (if a₂ = c₂ ∧ b₂ = d₂ then (1 : ℂ) else 0)) •
          ContinuousLinearMap.id ℂ 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) := by
  set D₁ := schwartzPDeriv n a₁ b₁
  set D₂ := schwartzPDeriv n a₂ b₂
  set M₁ := schwartzCoordMul n c₁ d₁
  set M₂ := schwartzCoordMul n c₂ d₂
  have h1 : D₁ * M₂ = M₂ * D₁ + (if a₁ = c₂ ∧ b₁ = d₂ then (1 : ℂ) else 0) •
      ContinuousLinearMap.id ℂ 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) := by
    have h := schwartzPDeriv_comp_coordMul n a₁ b₁ c₂ d₂
    exact eq_add_of_sub_eq' h
  have h2 : D₂ * M₂ = M₂ * D₂ + (if a₂ = c₂ ∧ b₂ = d₂ then (1 : ℂ) else 0) •
      ContinuousLinearMap.id ℂ 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) := by
    have h := schwartzPDeriv_comp_coordMul n a₂ b₂ c₂ d₂
    exact eq_add_of_sub_eq' h
  calc
    (D₁ * D₂) * (M₁ * M₂) - (M₁ * M₂) * (D₁ * D₂)
        = ((D₁ * D₂) * M₁ - M₁ * (D₁ * D₂)) * M₂ +
          M₁ * ((D₁ * D₂) * M₂ - M₂ * (D₁ * D₂)) := by
          simp only [mul_sub, sub_mul, mul_assoc]; abel
    _ = ((if a₂ = c₁ ∧ b₂ = d₁ then (1 : ℂ) else 0) • D₁ +
            (if a₁ = c₁ ∧ b₁ = d₁ then (1 : ℂ) else 0) • D₂) * M₂ +
          M₁ * ((if a₂ = c₂ ∧ b₂ = d₂ then (1 : ℂ) else 0) • D₁ +
            (if a₁ = c₂ ∧ b₁ = d₂ then (1 : ℂ) else 0) • D₂) := by
          rw [clm_comm_DD_M, clm_comm_DD_M]
    _ = _ := by
          rw [add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
            h1, h2, smul_add, smul_add, smul_smul, smul_smul, add_smul]
          abel

/-- `[b^L_{ij}, b^L_{kl}] = 0` on `𝓢(Mat_n(ℝ), ℂ)`. -/
theorem schwartzMat_comm_BL_BL (n : ℕ) (c : ℝ) (i j k l : Fin n) :
    (schwartzMatBL n c i j).comp (schwartzMatBL n c k l) -
        (schwartzMatBL n c k l).comp (schwartzMatBL n c i j) = 0 := by
  simp only [schwartzMatBL_def, ← clm_mul_eq_comp, smul_mul_assoc, mul_smul_comm, ← smul_sub]
  rw [clm_comm_sum_sum]
  have hzero : ∀ r s : Fin n,
      (schwartzPDeriv n i r * schwartzPDeriv n j r) *
          (schwartzPDeriv n k s * schwartzPDeriv n l s) -
        (schwartzPDeriv n k s * schwartzPDeriv n l s) *
          (schwartzPDeriv n i r * schwartzPDeriv n j r) = 0 := by
    intro r s
    have h1 : schwartzPDeriv n j r * schwartzPDeriv n k s =
        schwartzPDeriv n k s * schwartzPDeriv n j r := schwartzPDeriv_comm n j r k s
    have h2 : schwartzPDeriv n i r * schwartzPDeriv n k s =
        schwartzPDeriv n k s * schwartzPDeriv n i r := schwartzPDeriv_comm n i r k s
    have h3 : schwartzPDeriv n j r * schwartzPDeriv n l s =
        schwartzPDeriv n l s * schwartzPDeriv n j r := schwartzPDeriv_comm n j r l s
    have h4 : schwartzPDeriv n i r * schwartzPDeriv n l s =
        schwartzPDeriv n l s * schwartzPDeriv n i r := schwartzPDeriv_comm n i r l s
    have heq : (schwartzPDeriv n i r * schwartzPDeriv n j r) *
          (schwartzPDeriv n k s * schwartzPDeriv n l s) =
        (schwartzPDeriv n k s * schwartzPDeriv n l s) *
          (schwartzPDeriv n i r * schwartzPDeriv n j r) := by
      calc
        (schwartzPDeriv n i r * schwartzPDeriv n j r) *
            (schwartzPDeriv n k s * schwartzPDeriv n l s)
            = schwartzPDeriv n i r * ((schwartzPDeriv n j r * schwartzPDeriv n k s) *
                schwartzPDeriv n l s) := by simp [mul_assoc]
        _ = (schwartzPDeriv n i r * schwartzPDeriv n k s) *
              (schwartzPDeriv n j r * schwartzPDeriv n l s) := by rw [h1]; simp [mul_assoc]
        _ = schwartzPDeriv n k s * ((schwartzPDeriv n i r * schwartzPDeriv n l s) *
              schwartzPDeriv n j r) := by rw [h2, h3]; simp [mul_assoc]
        _ = (schwartzPDeriv n k s * schwartzPDeriv n l s) *
              (schwartzPDeriv n i r * schwartzPDeriv n j r) := by rw [h4]; simp [mul_assoc]
    rw [heq, sub_self]
  simp [hzero]

private lemma schwartzMatCL_apply_factor (n : ℕ) (c : ℝ) (i j : Fin n)
    (f : 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ)) (x : Matrix (Fin n) (Fin n) ℝ) :
    schwartzMatCL n c i j f x =
      ((Complex.I / (c : ℂ)) * ∑ k : Fin n, (x i k : ℂ) * (x j k : ℂ)) * f x := by
  rw [schwartzMatCL_apply, mul_assoc, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- `[c^L_{ij}, c^L_{kl}] = 0` on `𝓢(Mat_n(ℝ), ℂ)`. -/
theorem schwartzMat_comm_CL_CL (n : ℕ) (c : ℝ) (i j k l : Fin n) :
    (schwartzMatCL n c i j).comp (schwartzMatCL n c k l) -
        (schwartzMatCL n c k l).comp (schwartzMatCL n c i j) = 0 := by
  ext f x
  change schwartzMatCL n c i j (schwartzMatCL n c k l f) x -
      schwartzMatCL n c k l (schwartzMatCL n c i j f) x = 0
  simp only [schwartzMatCL_apply_factor]
  ring

/-- `[b^L_{ij}, Y_{kl}] = 0` on `𝓢(Mat_n(ℝ), ℂ)` (`main.tex` eq. `(1371)`). -/
theorem schwartzMat_comm_BL_Y (n : ℕ) (c : ℝ) (i j k l : Fin n) :
    (schwartzMatBL n c i j).comp (schwartzMatY n c k l) -
        (schwartzMatY n c k l).comp (schwartzMatBL n c i j) = 0 := by
  simp only [schwartzMatBL_def, schwartzMatY_def, ← clm_mul_eq_comp,
    smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [mul_comm (-(c : ℂ)) (Complex.I * (c : ℂ)), ← smul_sub, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  have hzero : ∀ r : Fin n,
      (schwartzPDeriv n i r * schwartzPDeriv n j r) * schwartzPDeriv n k l -
        schwartzPDeriv n k l * (schwartzPDeriv n i r * schwartzPDeriv n j r) = 0 := by
    intro r
    have h1 : schwartzPDeriv n j r * schwartzPDeriv n k l =
        schwartzPDeriv n k l * schwartzPDeriv n j r := schwartzPDeriv_comm n j r k l
    have h2 : schwartzPDeriv n i r * schwartzPDeriv n k l =
        schwartzPDeriv n k l * schwartzPDeriv n i r := schwartzPDeriv_comm n i r k l
    rw [mul_assoc, h1, ← mul_assoc, h2, mul_assoc, sub_self]
  simp [hzero]

/-- `[b^L_{ij}, X_{kl}] = δ_{jk} Y_{il} + δ_{ik} Y_{jl}` on `𝓢(Mat_n(ℝ), ℂ)`
(`main.tex` eq. `(1372)`). -/
theorem schwartzMat_comm_BL_X (n : ℕ) (c : ℝ) (i j k l : Fin n) :
    (schwartzMatBL n c i j).comp (schwartzMatX n k l) -
        (schwartzMatX n k l).comp (schwartzMatBL n c i j) =
      (if j = k then (1 : ℂ) else 0) • schwartzMatY n c i l +
        (if i = k then (1 : ℂ) else 0) • schwartzMatY n c j l := by
  simp only [schwartzMatBL_def, schwartzMatX_def, schwartzMatY_def, ← clm_mul_eq_comp,
    smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [mul_comm Complex.I (Complex.I * (c : ℂ)), ← smul_sub, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  simp_rw [clm_comm_DD_M]
  rw [Finset.sum_eq_single l]
  · rw [smul_add, smul_smul, smul_smul]
    have hcoef : Complex.I * (c : ℂ) * Complex.I = -(c : ℂ) := by
      calc
        Complex.I * (c : ℂ) * Complex.I = (Complex.I * Complex.I) * (c : ℂ) := by ring
        _ = -(c : ℂ) := by rw [Complex.I_mul_I]; ring
    rw [hcoef]
    by_cases h1 : j = k <;> by_cases h2 : i = k <;> simp [h1, h2]
  · intro r _ hrl
    have h1 : ¬(j = k ∧ r = l) := fun h ↦ hrl h.2
    have h2 : ¬(i = k ∧ r = l) := fun h ↦ hrl h.2
    simp [h1, h2]
  · intro hl; exact absurd (Finset.mem_univ l) hl

/-- `[c^L_{ij}, X_{kl}] = 0` on `𝓢(Mat_n(ℝ), ℂ)` (`main.tex` eq. `(1373)`). -/
theorem schwartzMat_comm_CL_X (n : ℕ) (c : ℝ) (i j k l : Fin n) :
    (schwartzMatCL n c i j).comp (schwartzMatX n k l) -
        (schwartzMatX n k l).comp (schwartzMatCL n c i j) = 0 := by
  ext f x
  change schwartzMatCL n c i j (schwartzMatX n k l f) x -
      schwartzMatX n k l (schwartzMatCL n c i j f) x = 0
  simp only [schwartzMatCL_apply_factor, schwartzMatX_apply]
  ring

/-- `[c^L_{ij}, Y_{kl}] = δ_{jk} X_{il} + δ_{ik} X_{jl}` on `𝓢(Mat_n(ℝ), ℂ)` for `c ≠ 0`
(`main.tex` eq. `(1374)`). -/
theorem schwartzMat_comm_CL_Y (n : ℕ) (c : ℝ) (hc : c ≠ 0) (i j k l : Fin n) :
    (schwartzMatCL n c i j).comp (schwartzMatY n c k l) -
        (schwartzMatY n c k l).comp (schwartzMatCL n c i j) =
      (if j = k then (1 : ℂ) else 0) • schwartzMatX n i l +
        (if i = k then (1 : ℂ) else 0) • schwartzMatX n j l := by
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  simp only [schwartzMatCL_def, schwartzMatY_def, schwartzMatX_def, ← clm_mul_eq_comp,
    smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [mul_comm (-(c : ℂ)) (Complex.I / (c : ℂ)), ← smul_sub, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  simp_rw [clm_comm_MM_D]
  rw [Finset.sum_eq_single l]
  · rw [smul_sub, smul_smul, smul_smul]
    have hcoef : Complex.I / (c : ℂ) * -(c : ℂ) = -Complex.I := by field_simp [hc']
    rw [hcoef]
    by_cases h1 : j = k <;> by_cases h2 : i = k <;> simp [h1, h2, eq_comm]
  · intro r _ hrl
    have h1 : ¬(k = j ∧ l = r) := fun h ↦ hrl h.2.symm
    have h2 : ¬(k = i ∧ l = r) := fun h ↦ hrl h.2.symm
    simp [h1, h2]
  · intro hl; exact absurd (Finset.mem_univ l) hl

/-- `[e^L_{ij}, b^L_{kl}] = δ_{jk} b^L_{il} + δ_{jl} b^L_{ik}` on `𝓢(Mat_n(ℝ), ℂ)`
(`main.tex` eq. `(1357)`). -/
theorem schwartzMat_comm_EL_BL (n : ℕ) (c : ℝ) (i j k l : Fin n) :
    (schwartzMatEL n i j).comp (schwartzMatBL n c k l) -
        (schwartzMatBL n c k l).comp (schwartzMatEL n i j) =
      (if j = k then (1 : ℂ) else 0) • schwartzMatBL n c i l +
        (if j = l then (1 : ℂ) else 0) • schwartzMatBL n c i k := by
  simp only [schwartzMatEL_def, schwartzMatBL_def, ← clm_mul_eq_comp]
  rw [clm_comm_neg_shift_left, mul_smul_comm, smul_mul_assoc, ← smul_sub, ← smul_neg,
    clm_comm_sum_sum]
  simp_rw [clm_comm_MD_DD]
  have hinner : ∀ r : Fin n,
      ∑ s : Fin n,
        (-(if l = j ∧ s = r then (1 : ℂ) else 0) • (schwartzPDeriv n k s * schwartzPDeriv n i r) -
         (if k = j ∧ s = r then (1 : ℂ) else 0) • (schwartzPDeriv n l s * schwartzPDeriv n i r)) =
      -(if j = l then (1 : ℂ) else 0) • (schwartzPDeriv n i r * schwartzPDeriv n k r) -
       (if j = k then (1 : ℂ) else 0) • (schwartzPDeriv n i r * schwartzPDeriv n l r) := by
    intro r
    rw [Finset.sum_eq_single r]
    · have hk : schwartzPDeriv n k r * schwartzPDeriv n i r =
          schwartzPDeriv n i r * schwartzPDeriv n k r := schwartzPDeriv_comm n k r i r
      have hl : schwartzPDeriv n l r * schwartzPDeriv n i r =
          schwartzPDeriv n i r * schwartzPDeriv n l r := schwartzPDeriv_comm n l r i r
      rw [hk, hl]
      by_cases h1 : j = l <;> by_cases h2 : j = k <;> simp [h1, h2, eq_comm]
    · intro s _ hsr
      have h1 : ¬(l = j ∧ s = r) := fun h ↦ hsr h.2
      have h2 : ¬(k = j ∧ s = r) := fun h ↦ hsr h.2
      simp [h1, h2]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  simp_rw [hinner]
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.smul_sum, neg_sub, smul_sub]
  by_cases h1 : j = k <;> by_cases h2 : j = l <;> simp [h1, h2]

/-- `[e^L_{ij}, c^L_{kl}] = -δ_{ik} c^L_{jl} - δ_{il} c^L_{jk}` on `𝓢(Mat_n(ℝ), ℂ)`
(`main.tex` eq. `(1358)`). -/
theorem schwartzMat_comm_EL_CL (n : ℕ) (c : ℝ) (i j k l : Fin n) :
    (schwartzMatEL n i j).comp (schwartzMatCL n c k l) -
        (schwartzMatCL n c k l).comp (schwartzMatEL n i j) =
      -(if i = k then (1 : ℂ) else 0) • schwartzMatCL n c j l -
        (if i = l then (1 : ℂ) else 0) • schwartzMatCL n c j k := by
  simp only [schwartzMatEL_def, schwartzMatCL_def, ← clm_mul_eq_comp]
  rw [clm_comm_neg_shift_left, mul_smul_comm, smul_mul_assoc, ← smul_sub, ← smul_neg,
    clm_comm_sum_sum]
  simp_rw [clm_comm_MD_MM]
  have hinner : ∀ r : Fin n,
      ∑ s : Fin n,
        ((if i = l ∧ r = s then (1 : ℂ) else 0) •
            (schwartzCoordMul n j r * schwartzCoordMul n k s) +
         (if i = k ∧ r = s then (1 : ℂ) else 0) •
            (schwartzCoordMul n j r * schwartzCoordMul n l s)) =
      (if i = l then (1 : ℂ) else 0) • (schwartzCoordMul n j r * schwartzCoordMul n k r) +
       (if i = k then (1 : ℂ) else 0) • (schwartzCoordMul n j r * schwartzCoordMul n l r) := by
    intro r
    rw [Finset.sum_eq_single r]
    · by_cases h1 : i = l <;> by_cases h2 : i = k <;> simp [h1, h2]
    · intro s _ hsr
      have h1 : ¬(i = l ∧ r = s) := fun h ↦ hsr h.2.symm
      have h2 : ¬(i = k ∧ r = s) := fun h ↦ hsr h.2.symm
      simp [h1, h2]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  simp_rw [hinner]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, neg_add, smul_add]
  by_cases h1 : i = l <;> by_cases h2 : i = k <;> simp [h1, h2, sub_eq_add_neg, add_comm]

/-- `[b^L_{ij}, c^L_{kl}] = δ_{ik} e^L_{jl} + δ_{jl} e^L_{ik} + δ_{jk} e^L_{il} + δ_{il} e^L_{jk}`
on `𝓢(Mat_n(ℝ), ℂ)` for `c ≠ 0` (`main.tex` eqs. `(1355)`–`(1356)`). -/
theorem schwartzMat_comm_BL_CL (n : ℕ) (c : ℝ) (hc : c ≠ 0) (i j k l : Fin n) :
    (schwartzMatBL n c i j).comp (schwartzMatCL n c k l) -
        (schwartzMatCL n c k l).comp (schwartzMatBL n c i j) =
      (if i = k then (1 : ℂ) else 0) • schwartzMatEL n j l +
        (if j = l then (1 : ℂ) else 0) • schwartzMatEL n i k +
        (if j = k then (1 : ℂ) else 0) • schwartzMatEL n i l +
        (if i = l then (1 : ℂ) else 0) • schwartzMatEL n j k := by
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hcoef : (Complex.I * (c : ℂ)) * (Complex.I / (c : ℂ)) = -1 := by
    calc
      (Complex.I * (c : ℂ)) * (Complex.I / (c : ℂ))
          = (Complex.I * Complex.I) * ((c : ℂ) / (c : ℂ)) := by ring
      _ = -1 := by rw [Complex.I_mul_I, div_self hc']; ring
  simp only [schwartzMatBL_def, schwartzMatCL_def, ← clm_mul_eq_comp,
    smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [mul_comm (Complex.I / (c : ℂ)) (Complex.I * (c : ℂ)), hcoef, ← smul_sub, neg_one_smul,
    clm_comm_sum_sum]
  simp_rw [clm_comm_DD_MM]
  have hinner : ∀ r : Fin n,
      ∑ s : Fin n,
        ((if j = k ∧ r = s then (1 : ℂ) else 0) • (schwartzCoordMul n l s * schwartzPDeriv n i r) +
         (if i = k ∧ r = s then (1 : ℂ) else 0) • (schwartzCoordMul n l s * schwartzPDeriv n j r) +
         (if j = l ∧ r = s then (1 : ℂ) else 0) • (schwartzCoordMul n k s * schwartzPDeriv n i r) +
         (if i = l ∧ r = s then (1 : ℂ) else 0) • (schwartzCoordMul n k s * schwartzPDeriv n j r) +
         ((if j = k ∧ r = s then (1 : ℂ) else 0) * (if i = l ∧ r = s then (1 : ℂ) else 0) +
          (if i = k ∧ r = s then (1 : ℂ) else 0) * (if j = l ∧ r = s then (1 : ℂ) else 0)) •
            ContinuousLinearMap.id ℂ 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ)) =
      (if j = k then (1 : ℂ) else 0) • (schwartzCoordMul n l r * schwartzPDeriv n i r) +
        (if i = k then (1 : ℂ) else 0) • (schwartzCoordMul n l r * schwartzPDeriv n j r) +
        (if j = l then (1 : ℂ) else 0) • (schwartzCoordMul n k r * schwartzPDeriv n i r) +
        (if i = l then (1 : ℂ) else 0) • (schwartzCoordMul n k r * schwartzPDeriv n j r) +
        ((if j = k then (1 : ℂ) else 0) * (if i = l then (1 : ℂ) else 0) +
         (if i = k then (1 : ℂ) else 0) * (if j = l then (1 : ℂ) else 0)) •
          ContinuousLinearMap.id ℂ 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) := by
    intro r
    rw [Finset.sum_eq_single r]
    · by_cases h1 : j = k <;> by_cases h2 : i = k <;>
        by_cases h3 : j = l <;> by_cases h4 : i = l <;>
        simp only [h1, h2, h3, h4, and_self, ↓reduceIte, and_true]
    · intro s _ hsr
      have e1 : ¬(j = k ∧ r = s) := fun h ↦ hsr h.2.symm
      have e2 : ¬(i = k ∧ r = s) := fun h ↦ hsr h.2.symm
      have e3 : ¬(j = l ∧ r = s) := fun h ↦ hsr h.2.symm
      have e4 : ¬(i = l ∧ r = s) := fun h ↦ hsr h.2.symm
      simp [e1, e2, e3, e4]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  simp_rw [hinner]
  simp only [Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  simp only [schwartzMatEL_def, ← clm_mul_eq_comp, smul_sub, smul_neg, smul_smul, neg_add]
  have hscal :
      -(((if j = k then (1 : ℂ) else 0) * (if i = l then (1 : ℂ) else 0) +
          (if i = k then (1 : ℂ) else 0) * (if j = l then (1 : ℂ) else 0)) * (n : ℂ)) =
      -((if i = k then (1 : ℂ) else 0) * ((n : ℂ) / 2 * (if j = l then 1 else 0))) -
        ((if j = l then (1 : ℂ) else 0) * ((n : ℂ) / 2 * (if i = k then 1 else 0))) -
        ((if j = k then (1 : ℂ) else 0) * ((n : ℂ) / 2 * (if i = l then 1 else 0))) -
        ((if i = l then (1 : ℂ) else 0) * ((n : ℂ) / 2 * (if j = k then 1 else 0))) := by
    by_cases h1 : i = k <;> by_cases h2 : j = l <;> by_cases h3 : j = k <;> by_cases h4 : i = l <;>
      simp only [h1, h2, h3, h4, ↓reduceIte] <;> ring
  have hid :
      -((((if j = k then (1 : ℂ) else 0) * (if i = l then (1 : ℂ) else 0) +
          (if i = k then (1 : ℂ) else 0) * (if j = l then (1 : ℂ) else 0)) * (n : ℂ)) •
        ContinuousLinearMap.id ℂ 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ)) =
      -((if i = k then (1 : ℂ) else 0) * ((n : ℂ) / 2 * (if j = l then 1 else 0))) •
        ContinuousLinearMap.id ℂ 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) -
      ((if j = l then (1 : ℂ) else 0) * ((n : ℂ) / 2 * (if i = k then 1 else 0))) •
        ContinuousLinearMap.id ℂ 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) -
      ((if j = k then (1 : ℂ) else 0) * ((n : ℂ) / 2 * (if i = l then 1 else 0))) •
        ContinuousLinearMap.id ℂ 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) -
      ((if i = l then (1 : ℂ) else 0) * ((n : ℂ) / 2 * (if j = k then 1 else 0))) •
        ContinuousLinearMap.id ℂ 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) := by
    rw [← neg_smul, hscal]
    simp only [sub_smul, neg_smul]
  rw [hid]
  simp only [neg_smul]
  abel

end QuadraticCommutators

/-! ### 3. Lie-algebra representation `schwartzHspLeftRep` of `𝔥𝔰𝔭^L_{2n}` on `𝓢(Mat_n(ℝ), ℂ)` -/

section SchwartzHspLeftRepSection

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma sum_single_smul_real {M : Type*} [AddCommMonoid M] [Module ℝ M] {n : ℕ}
    (i j : Fin n) (F : Fin n → Fin n → M) :
    (∑ a : Fin n, ∑ b : Fin n, Matrix.single i j (1 : ℝ) a b • F a b) = F i j := by
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [Matrix.single]
    · intro b _ hbj; simp [Matrix.single, hbj.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro a _ hai
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    simp [Matrix.single, hai.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma half_sum_symm_single {M : Type*} [AddCommGroup M] [Module ℝ M] {n : ℕ}
    (i j : Fin n) (F : Fin n → Fin n → M) (hF : ∀ a b, F b a = F a b) :
    (2⁻¹ : ℝ) •
        (∑ a : Fin n, ∑ b : Fin n,
          (Matrix.single i j (1 : ℝ) + Matrix.single j i (1 : ℝ)) a b • F a b) = F i j := by
  simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  rw [sum_single_smul_real i j F, sum_single_smul_real j i F, hF i j, ← two_smul ℝ, smul_smul]
  norm_num

private noncomputable def schwartzHspLeftLinearMap (n : ℕ) (c : ℝ) :
    HspLeftLieAlgebra ℝ n →ₗ[ℝ] Module.End ℂ 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) where
  toFun z :=
    (∑ i : Fin n, ∑ j : Fin n, z.left.X i j • (schwartzMatX n i j).toLinearMap) +
    (∑ i : Fin n, ∑ j : Fin n, z.left.Y i j • (schwartzMatY n c i j).toLinearMap) +
    z.left.C • (schwartzMatC n c).toLinearMap +
    (∑ i : Fin n, ∑ j : Fin n, z.right.1.toBlocks₁₁ i j • (schwartzMatEL n i j).toLinearMap) +
    (2⁻¹ : ℝ) •
      (∑ i : Fin n, ∑ j : Fin n, z.right.1.toBlocks₁₂ i j • (schwartzMatBL n c i j).toLinearMap) +
    (2⁻¹ : ℝ) •
      (∑ i : Fin n, ∑ j : Fin n, z.right.1.toBlocks₂₁ i j • (schwartzMatCL n c i j).toLinearMap)
  map_add' z₁ z₂ := by
    have h11 : ∀ i j, (z₁.right + z₂.right).1.toBlocks₁₁ i j =
        z₁.right.1.toBlocks₁₁ i j + z₂.right.1.toBlocks₁₁ i j := fun _ _ ↦ rfl
    have h12 : ∀ i j, (z₁.right + z₂.right).1.toBlocks₁₂ i j =
        z₁.right.1.toBlocks₁₂ i j + z₂.right.1.toBlocks₁₂ i j := fun _ _ ↦ rfl
    have h21 : ∀ i j, (z₁.right + z₂.right).1.toBlocks₂₁ i j =
        z₁.right.1.toBlocks₂₁ i j + z₂.right.1.toBlocks₂₁ i j := fun _ _ ↦ rfl
    simp only [LieAlgebra.SemiDirectSum.add_eq_mk,
      MatrixHeisenberg.add_X, MatrixHeisenberg.add_Y, MatrixHeisenberg.add_C,
      h11, h12, h21, Matrix.add_apply, add_smul, Finset.sum_add_distrib, smul_add]
    abel
  map_smul' r z := by
    have h11 : ∀ i j, (r • z.right).1.toBlocks₁₁ i j = r * z.right.1.toBlocks₁₁ i j :=
      fun _ _ ↦ rfl
    have h12 : ∀ i j, (r • z.right).1.toBlocks₁₂ i j = r * z.right.1.toBlocks₁₂ i j :=
      fun _ _ ↦ rfl
    have h21 : ∀ i j, (r • z.right).1.toBlocks₂₁ i j = r * z.right.1.toBlocks₂₁ i j :=
      fun _ _ ↦ rfl
    simp only [LieAlgebra.SemiDirectSum.smul_eq_mk,
      MatrixHeisenberg.smul_X, MatrixHeisenberg.smul_Y, MatrixHeisenberg.smul_C,
      h11, h12, h21, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, smul_add,
      RingHom.id_apply, smul_comm (2⁻¹ : ℝ) r]

private lemma schwartzHspLeftLinearMap_inl (n : ℕ) (c : ℝ) (u : MatrixHeisenberg ℝ n) :
    schwartzHspLeftLinearMap n c (LieAlgebra.SemiDirectSum.inl (spLeftDerivation ℝ n) u) =
      (∑ i : Fin n, ∑ j : Fin n, u.X i j • (schwartzMatX n i j).toLinearMap) +
      (∑ i : Fin n, ∑ j : Fin n, u.Y i j • (schwartzMatY n c i j).toLinearMap) +
      u.C • (schwartzMatC n c).toLinearMap := by
  simp only [schwartzHspLeftLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
    LieAlgebra.SemiDirectSum.inl_eq_mk]
  have h11 : (0 : LieAlgebra.Symplectic.sp (Fin n) ℝ).1.toBlocks₁₁ = 0 := rfl
  have h12 : (0 : LieAlgebra.Symplectic.sp (Fin n) ℝ).1.toBlocks₁₂ = 0 := rfl
  have h21 : (0 : LieAlgebra.Symplectic.sp (Fin n) ℝ).1.toBlocks₂₁ = 0 := rfl
  simp only [h11, h12, h21, Matrix.zero_apply, zero_smul, Finset.sum_const_zero,
    smul_zero, add_zero]

private lemma schwartzHspLeftLinearMap_hspLX (n : ℕ) (c : ℝ) (i j : Fin n) :
    schwartzHspLeftLinearMap n c (hspLX i j) = (schwartzMatX n i j).toLinearMap := by
  rw [hspLX_def, schwartzHspLeftLinearMap_inl]
  simp only [heisX_X, heisX_Y, heisX_C, Matrix.zero_apply, zero_smul, Finset.sum_const_zero,
    add_zero]
  exact sum_single_smul_real i j (fun a b ↦ (schwartzMatX n a b).toLinearMap)

private lemma schwartzHspLeftLinearMap_hspLY (n : ℕ) (c : ℝ) (i j : Fin n) :
    schwartzHspLeftLinearMap n c (hspLY i j) = (schwartzMatY n c i j).toLinearMap := by
  rw [hspLY_def, schwartzHspLeftLinearMap_inl]
  simp only [heisY_X, heisY_Y, heisY_C, Matrix.zero_apply, zero_smul, Finset.sum_const_zero,
    zero_add, add_zero]
  exact sum_single_smul_real i j (fun a b ↦ (schwartzMatY n c a b).toLinearMap)

private lemma schwartzHspLeftLinearMap_hspLC (n : ℕ) (c : ℝ) :
    schwartzHspLeftLinearMap n c hspLC = (schwartzMatC n c).toLinearMap := by
  rw [hspLC_def, schwartzHspLeftLinearMap_inl]
  simp only [heisC_X, heisC_Y, heisC_C, Matrix.zero_apply, zero_smul, one_smul,
    Finset.sum_const_zero, zero_add]

private lemma schwartzHspLeftLinearMap_hspLA (n : ℕ) (c : ℝ) (i j : Fin n) :
    schwartzHspLeftLinearMap n c (hspLA i j) = (schwartzMatEL n i j).toLinearMap := by
  simp only [schwartzHspLeftLinearMap, LinearMap.coe_mk, AddHom.coe_mk, hspLA_def,
    LieAlgebra.SemiDirectSum.inr_eq_mk, MatrixHeisenberg.zero_X, MatrixHeisenberg.zero_Y,
    MatrixHeisenberg.zero_C, Matrix.zero_apply, zero_smul, Finset.sum_const_zero,
    zero_add, add_zero]
  have h11 : (spA i j : LieAlgebra.Symplectic.sp (Fin n) ℝ).1.toBlocks₁₁ =
      Matrix.single i j (1 : ℝ) := by simp [spA_val]
  have h12 : (spA i j : LieAlgebra.Symplectic.sp (Fin n) ℝ).1.toBlocks₁₂ = 0 := by simp [spA_val]
  have h21 : (spA i j : LieAlgebra.Symplectic.sp (Fin n) ℝ).1.toBlocks₂₁ = 0 := by simp [spA_val]
  simp only [h11, h12, h21, Matrix.zero_apply, zero_smul, Finset.sum_const_zero,
    smul_zero, add_zero]
  exact sum_single_smul_real i j (fun a b ↦ (schwartzMatEL n a b).toLinearMap)

private lemma schwartzHspLeftLinearMap_hspLB (n : ℕ) (c : ℝ) (i j : Fin n) :
    schwartzHspLeftLinearMap n c (hspLB i j) = (schwartzMatBL n c i j).toLinearMap := by
  simp only [schwartzHspLeftLinearMap, LinearMap.coe_mk, AddHom.coe_mk, hspLB_def,
    LieAlgebra.SemiDirectSum.inr_eq_mk, MatrixHeisenberg.zero_X, MatrixHeisenberg.zero_Y,
    MatrixHeisenberg.zero_C, Matrix.zero_apply, zero_smul, Finset.sum_const_zero,
    zero_add, add_zero]
  have h11 : (spB i j : LieAlgebra.Symplectic.sp (Fin n) ℝ).1.toBlocks₁₁ = 0 := by simp [spB_val]
  have h12 : (spB i j : LieAlgebra.Symplectic.sp (Fin n) ℝ).1.toBlocks₁₂ =
      Matrix.single i j (1 : ℝ) + Matrix.single j i (1 : ℝ) := by simp [spB_val]
  have h21 : (spB i j : LieAlgebra.Symplectic.sp (Fin n) ℝ).1.toBlocks₂₁ = 0 := by simp [spB_val]
  simp only [h11, h12, h21, Matrix.zero_apply, zero_smul, Finset.sum_const_zero, smul_zero,
    zero_add, add_zero]
  exact half_sum_symm_single i j (fun a b ↦ (schwartzMatBL n c a b).toLinearMap)
    (fun a b ↦ congrArg ContinuousLinearMap.toLinearMap (schwartzMatBL_symm n c a b))

private lemma schwartzHspLeftLinearMap_hspLCGen (n : ℕ) (c : ℝ) (i j : Fin n) :
    schwartzHspLeftLinearMap n c (hspLCGen i j) = (schwartzMatCL n c i j).toLinearMap := by
  simp only [schwartzHspLeftLinearMap, LinearMap.coe_mk, AddHom.coe_mk, hspLCGen_def,
    LieAlgebra.SemiDirectSum.inr_eq_mk, MatrixHeisenberg.zero_X, MatrixHeisenberg.zero_Y,
    MatrixHeisenberg.zero_C, Matrix.zero_apply, zero_smul, Finset.sum_const_zero,
    zero_add, add_zero]
  have h11 : (spC i j : LieAlgebra.Symplectic.sp (Fin n) ℝ).1.toBlocks₁₁ = 0 := by simp [spC_val]
  have h12 : (spC i j : LieAlgebra.Symplectic.sp (Fin n) ℝ).1.toBlocks₁₂ = 0 := by simp [spC_val]
  have h21 : (spC i j : LieAlgebra.Symplectic.sp (Fin n) ℝ).1.toBlocks₂₁ =
      Matrix.single i j (1 : ℝ) + Matrix.single j i (1 : ℝ) := by simp [spC_val]
  simp only [h11, h12, h21, Matrix.zero_apply, zero_smul, Finset.sum_const_zero, smul_zero,
    zero_add, add_zero]
  exact half_sum_symm_single i j (fun a b ↦ (schwartzMatCL n c a b).toLinearMap)
    (fun a b ↦ congrArg ContinuousLinearMap.toLinearMap (schwartzMatCL_symm n c a b))

private lemma toLinearMap_comm {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] (A B : E →L[ℂ] E) :
    ⁅A.toLinearMap, B.toLinearMap⁆ = (A.comp B - B.comp A).toLinearMap := by rfl

private lemma clm_real_smul_toLinearMap {E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [ContinuousConstSMul ℂ E]
    (r : ℝ) (A : E →L[ℂ] E) :
    r • A.toLinearMap = ((r : ℂ) • A).toLinearMap := by
  ext f; rfl

private lemma schwartzHspLeftLinearMap_ite_hspLA (n : ℕ) (c : ℝ) (p : Prop) [Decidable p]
    (a b : Fin n) :
    schwartzHspLeftLinearMap n c (if p then (hspLA a b : HspLeftLieAlgebra ℝ n) else 0) =
      ((if p then (1 : ℂ) else 0) • schwartzMatEL n a b).toLinearMap := by
  by_cases hp : p
  · simp [hp, schwartzHspLeftLinearMap_hspLA]
  · simp only [hp, ↓reduceIte, map_zero, zero_smul]; rfl

private lemma schwartzHspLeftLinearMap_ite_hspLB (n : ℕ) (c : ℝ) (p : Prop) [Decidable p]
    (a b : Fin n) :
    schwartzHspLeftLinearMap n c (if p then (hspLB a b : HspLeftLieAlgebra ℝ n) else 0) =
      ((if p then (1 : ℂ) else 0) • schwartzMatBL n c a b).toLinearMap := by
  by_cases hp : p
  · simp [hp, schwartzHspLeftLinearMap_hspLB]
  · simp only [hp, ↓reduceIte, map_zero, zero_smul]; rfl

private lemma schwartzHspLeftLinearMap_ite_hspLCGen (n : ℕ) (c : ℝ) (p : Prop) [Decidable p]
    (a b : Fin n) :
    schwartzHspLeftLinearMap n c (if p then (hspLCGen a b : HspLeftLieAlgebra ℝ n) else 0) =
      ((if p then (1 : ℂ) else 0) • schwartzMatCL n c a b).toLinearMap := by
  by_cases hp : p
  · simp [hp, schwartzHspLeftLinearMap_hspLCGen]
  · simp only [hp, ↓reduceIte, map_zero, zero_smul]; rfl

private lemma hsp_lie_compat_skew (n : ℕ) (c : ℝ) {u v : HspLeftLieAlgebra ℝ n}
    (h : schwartzHspLeftLinearMap n c ⁅u, v⁆ =
      ⁅schwartzHspLeftLinearMap n c u, schwartzHspLeftLinearMap n c v⁆) :
    schwartzHspLeftLinearMap n c ⁅v, u⁆ =
      ⁅schwartzHspLeftLinearMap n c v, schwartzHspLeftLinearMap n c u⁆ := by
  rw [← lie_skew v u, map_neg, h, lie_skew]

private lemma hsp_lie_compat_sum_left {ι : Type*} (s : Finset ι) (n : ℕ) (c : ℝ)
    (a : ι → HspLeftLieAlgebra ℝ n) (b : HspLeftLieAlgebra ℝ n)
    (h : ∀ i ∈ s, schwartzHspLeftLinearMap n c ⁅a i, b⁆ =
      ⁅schwartzHspLeftLinearMap n c (a i), schwartzHspLeftLinearMap n c b⁆) :
    schwartzHspLeftLinearMap n c ⁅∑ i ∈ s, a i, b⁆ =
      ⁅schwartzHspLeftLinearMap n c (∑ i ∈ s, a i), schwartzHspLeftLinearMap n c b⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, zero_lie, map_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, add_lie, map_add, map_add, add_lie,
      h i (Finset.mem_insert_self i s), ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj))]

private lemma hsp_lie_compat_sum_right {ι : Type*} (s : Finset ι) (n : ℕ) (c : ℝ)
    (a : HspLeftLieAlgebra ℝ n) (b : ι → HspLeftLieAlgebra ℝ n)
    (h : ∀ i ∈ s, schwartzHspLeftLinearMap n c ⁅a, b i⁆ =
      ⁅schwartzHspLeftLinearMap n c a, schwartzHspLeftLinearMap n c (b i)⁆) :
    schwartzHspLeftLinearMap n c ⁅a, ∑ i ∈ s, b i⁆ =
      ⁅schwartzHspLeftLinearMap n c a, schwartzHspLeftLinearMap n c (∑ i ∈ s, b i)⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, lie_zero, map_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, lie_add, map_add, map_add, lie_add,
      h i (Finset.mem_insert_self i s), ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj))]

private lemma schwartzHspLeftLinearMap_lie_C_right (n : ℕ) (c : ℝ) (z : HspLeftLieAlgebra ℝ n) :
    schwartzHspLeftLinearMap n c ⁅z, hspLC⁆ =
      ⁅schwartzHspLeftLinearMap n c z, schwartzHspLeftLinearMap n c hspLC⁆ := by
  rw [hspL_lie_C_right, map_zero, schwartzHspLeftLinearMap_hspLC]
  apply LinearMap.ext; intro f
  change 0 = (schwartzHspLeftLinearMap n c z) (schwartzMatC n c f) -
    schwartzMatC n c ((schwartzHspLeftLinearMap n c z) f)
  have hC : ∀ g, schwartzMatC n c g = (Complex.I * (c : ℂ)) • g := fun g ↦ by
    rw [schwartzMatC_def]; rfl
  rw [hC, hC, LinearMap.map_smul, sub_self]

private lemma schwartzHspLeftLinearMap_lie_gen_right (n : ℕ) (c : ℝ) (z : HspLeftLieAlgebra ℝ n)
    (hX : ∀ k l, schwartzHspLeftLinearMap n c ⁅z, hspLX k l⁆ =
      ⁅schwartzHspLeftLinearMap n c z, schwartzHspLeftLinearMap n c (hspLX k l)⁆)
    (hY : ∀ k l, schwartzHspLeftLinearMap n c ⁅z, hspLY k l⁆ =
      ⁅schwartzHspLeftLinearMap n c z, schwartzHspLeftLinearMap n c (hspLY k l)⁆)
    (hA : ∀ k l, schwartzHspLeftLinearMap n c ⁅z, hspLA k l⁆ =
      ⁅schwartzHspLeftLinearMap n c z, schwartzHspLeftLinearMap n c (hspLA k l)⁆)
    (hB : ∀ k l, schwartzHspLeftLinearMap n c ⁅z, hspLB k l⁆ =
      ⁅schwartzHspLeftLinearMap n c z, schwartzHspLeftLinearMap n c (hspLB k l)⁆)
    (hCGen : ∀ k l, schwartzHspLeftLinearMap n c ⁅z, hspLCGen k l⁆ =
      ⁅schwartzHspLeftLinearMap n c z, schwartzHspLeftLinearMap n c (hspLCGen k l)⁆)
    (w : HspLeftLieAlgebra ℝ n) :
    schwartzHspLeftLinearMap n c ⁅z, w⁆ =
      ⁅schwartzHspLeftLinearMap n c z, schwartzHspLeftLinearMap n c w⁆ := by
  have hadd : ∀ {b₁ b₂ : HspLeftLieAlgebra ℝ n},
      schwartzHspLeftLinearMap n c ⁅z, b₁⁆ =
        ⁅schwartzHspLeftLinearMap n c z, schwartzHspLeftLinearMap n c b₁⁆ →
      schwartzHspLeftLinearMap n c ⁅z, b₂⁆ =
        ⁅schwartzHspLeftLinearMap n c z, schwartzHspLeftLinearMap n c b₂⁆ →
      schwartzHspLeftLinearMap n c ⁅z, b₁ + b₂⁆ =
        ⁅schwartzHspLeftLinearMap n c z, schwartzHspLeftLinearMap n c (b₁ + b₂)⁆ := by
    intro b₁ b₂ h1 h2; rw [lie_add, map_add, map_add, lie_add, h1, h2]
  have hsmul : ∀ (r : ℝ) {b : HspLeftLieAlgebra ℝ n},
      schwartzHspLeftLinearMap n c ⁅z, b⁆ =
        ⁅schwartzHspLeftLinearMap n c z, schwartzHspLeftLinearMap n c b⁆ →
      schwartzHspLeftLinearMap n c ⁅z, r • b⁆ =
        ⁅schwartzHspLeftLinearMap n c z, schwartzHspLeftLinearMap n c (r • b)⁆ := by
    intro r b h; rw [lie_smul, map_smul, map_smul, lie_smul, h]
  conv_lhs => rw [HspLeftLieAlgebra.eq_sum_generators w]
  conv_rhs => rw [HspLeftLieAlgebra.eq_sum_generators w]
  refine hadd (hadd (hadd (hadd (hadd ?_ ?_) ?_) ?_) ?_) ?_
  · exact hsp_lie_compat_sum_right _ n c _ _ fun k _ ↦
      hsp_lie_compat_sum_right _ n c _ _ fun l _ ↦ hsmul _ (hX k l)
  · exact hsp_lie_compat_sum_right _ n c _ _ fun k _ ↦
      hsp_lie_compat_sum_right _ n c _ _ fun l _ ↦ hsmul _ (hY k l)
  · exact hsmul _ (schwartzHspLeftLinearMap_lie_C_right n c z)
  · exact hsp_lie_compat_sum_right _ n c _ _ fun k _ ↦
      hsp_lie_compat_sum_right _ n c _ _ fun l _ ↦ hsmul _ (hA k l)
  · exact hsmul _ (hsp_lie_compat_sum_right _ n c _ _ fun k _ ↦
      hsp_lie_compat_sum_right _ n c _ _ fun l _ ↦ hsmul _ (hB k l))
  · exact hsmul _ (hsp_lie_compat_sum_right _ n c _ _ fun k _ ↦
      hsp_lie_compat_sum_right _ n c _ _ fun l _ ↦ hsmul _ (hCGen k l))

private lemma schwartzHspLeft_lie_XX (n : ℕ) (c : ℝ) (i j k l : Fin n) :
    schwartzHspLeftLinearMap n c ⁅(hspLX (R := ℝ) i j : HspLeftLieAlgebra ℝ n), hspLX k l⁆ =
      ⁅schwartzHspLeftLinearMap n c (hspLX i j), schwartzHspLeftLinearMap n c (hspLX k l)⁆ := by
  have h0 : ⁅(hspLX (R := ℝ) i j : HspLeftLieAlgebra ℝ n), hspLX (R := ℝ) k l⁆ = 0 := by
    rw [hspLX_def (R := ℝ), hspLX_def (R := ℝ), ← LieHom.map_lie, heis_lie_X_X (R := ℝ), map_zero]
  rw [h0, map_zero, schwartzHspLeftLinearMap_hspLX, schwartzHspLeftLinearMap_hspLX,
    toLinearMap_comm, schwartzMat_comm_X_X]; rfl

private lemma schwartzHspLeft_lie_YY (n : ℕ) (c : ℝ) (i j k l : Fin n) :
    schwartzHspLeftLinearMap n c ⁅(hspLY (R := ℝ) i j : HspLeftLieAlgebra ℝ n), hspLY k l⁆ =
      ⁅schwartzHspLeftLinearMap n c (hspLY i j), schwartzHspLeftLinearMap n c (hspLY k l)⁆ := by
  have h0 : ⁅(hspLY (R := ℝ) i j : HspLeftLieAlgebra ℝ n), hspLY (R := ℝ) k l⁆ = 0 := by
    rw [hspLY_def (R := ℝ), hspLY_def (R := ℝ), ← LieHom.map_lie, heis_lie_Y_Y (R := ℝ), map_zero]
  rw [h0, map_zero, schwartzHspLeftLinearMap_hspLY, schwartzHspLeftLinearMap_hspLY,
    toLinearMap_comm, schwartzMat_comm_Y_Y]; rfl

private lemma schwartzHspLeft_lie_XY (n : ℕ) (c : ℝ) (i j k l : Fin n) :
    schwartzHspLeftLinearMap n c ⁅(hspLX (R := ℝ) i j : HspLeftLieAlgebra ℝ n), hspLY k l⁆ =
      ⁅schwartzHspLeftLinearMap n c (hspLX i j), schwartzHspLeftLinearMap n c (hspLY k l)⁆ := by
  have hxy : ⁅(hspLX (R := ℝ) i j : HspLeftLieAlgebra ℝ n), hspLY (R := ℝ) k l⁆ =
      (if i = k ∧ j = l then (1 : ℝ) else 0) • (hspLC (R := ℝ)) := by
    rw [hspLX_def, hspLY_def, hspLC_def, ← LieHom.map_lie, heis_lie_X_Y (R := ℝ), map_smul]
  rw [hxy, map_smul, schwartzHspLeftLinearMap_hspLC, schwartzHspLeftLinearMap_hspLX,
    schwartzHspLeftLinearMap_hspLY, toLinearMap_comm, schwartzMat_comm_X_Y,
    clm_real_smul_toLinearMap]
  by_cases h : i = k ∧ j = l <;> simp [h]

private lemma schwartzHspLeft_lie_AX (n : ℕ) (c : ℝ) (i j k l : Fin n) :
    schwartzHspLeftLinearMap n c ⁅(hspLA (R := ℝ) i j : HspLeftLieAlgebra ℝ n), hspLX k l⁆ =
      ⁅schwartzHspLeftLinearMap n c (hspLA i j), schwartzHspLeftLinearMap n c (hspLX k l)⁆ := by
  rw [hspL_lie_A_X, map_smul, schwartzHspLeftLinearMap_hspLX, schwartzHspLeftLinearMap_hspLA,
    schwartzHspLeftLinearMap_hspLX, toLinearMap_comm, schwartzMat_comm_EL_X,
    clm_real_smul_toLinearMap]
  by_cases h : i = k <;> simp [h]

private lemma schwartzHspLeft_lie_AY (n : ℕ) (c : ℝ) (i j k l : Fin n) :
    schwartzHspLeftLinearMap n c ⁅(hspLA (R := ℝ) i j : HspLeftLieAlgebra ℝ n), hspLY k l⁆ =
      ⁅schwartzHspLeftLinearMap n c (hspLA i j), schwartzHspLeftLinearMap n c (hspLY k l)⁆ := by
  rw [hspL_lie_A_Y, map_smul, schwartzHspLeftLinearMap_hspLY, schwartzHspLeftLinearMap_hspLA,
    schwartzHspLeftLinearMap_hspLY, toLinearMap_comm, schwartzMat_comm_EL_Y,
    clm_real_smul_toLinearMap]
  by_cases h : j = k <;> simp [h]

private lemma schwartzHspLeft_lie_BX (n : ℕ) (c : ℝ) (i j k l : Fin n) :
    schwartzHspLeftLinearMap n c ⁅(hspLB (R := ℝ) i j : HspLeftLieAlgebra ℝ n), hspLX k l⁆ =
      ⁅schwartzHspLeftLinearMap n c (hspLB i j), schwartzHspLeftLinearMap n c (hspLX k l)⁆ := by
  rw [hspL_lie_B_X, map_add, map_smul, map_smul, schwartzHspLeftLinearMap_hspLY,
    schwartzHspLeftLinearMap_hspLY, schwartzHspLeftLinearMap_hspLB,
    schwartzHspLeftLinearMap_hspLX, toLinearMap_comm, schwartzMat_comm_BL_X,
    clm_real_smul_toLinearMap, clm_real_smul_toLinearMap]
  by_cases h1 : j = k <;> by_cases h2 : i = k <;> simp [h1, h2]

private lemma schwartzHspLeft_lie_BY (n : ℕ) (c : ℝ) (i j k l : Fin n) :
    schwartzHspLeftLinearMap n c ⁅(hspLB (R := ℝ) i j : HspLeftLieAlgebra ℝ n), hspLY k l⁆ =
      ⁅schwartzHspLeftLinearMap n c (hspLB i j), schwartzHspLeftLinearMap n c (hspLY k l)⁆ := by
  rw [hspL_lie_B_Y, map_zero, schwartzHspLeftLinearMap_hspLB, schwartzHspLeftLinearMap_hspLY,
    toLinearMap_comm, schwartzMat_comm_BL_Y]; rfl

private lemma schwartzHspLeft_lie_CX (n : ℕ) (c : ℝ) (i j k l : Fin n) :
    schwartzHspLeftLinearMap n c ⁅(hspLCGen (R := ℝ) i j : HspLeftLieAlgebra ℝ n), hspLX k l⁆ =
      ⁅schwartzHspLeftLinearMap n c (hspLCGen i j), schwartzHspLeftLinearMap n c (hspLX k l)⁆ := by
  rw [hspL_lie_CGen_X, map_zero, schwartzHspLeftLinearMap_hspLCGen,
    schwartzHspLeftLinearMap_hspLX, toLinearMap_comm, schwartzMat_comm_CL_X]; rfl

private lemma schwartzHspLeft_lie_CY (n : ℕ) (c : ℝ) (hc : c ≠ 0) (i j k l : Fin n) :
    schwartzHspLeftLinearMap n c ⁅(hspLCGen (R := ℝ) i j : HspLeftLieAlgebra ℝ n), hspLY k l⁆ =
      ⁅schwartzHspLeftLinearMap n c (hspLCGen i j), schwartzHspLeftLinearMap n c (hspLY k l)⁆ := by
  rw [hspL_lie_CGen_Y, map_add, map_smul, map_smul, schwartzHspLeftLinearMap_hspLX,
    schwartzHspLeftLinearMap_hspLX, schwartzHspLeftLinearMap_hspLCGen,
    schwartzHspLeftLinearMap_hspLY, toLinearMap_comm, schwartzMat_comm_CL_Y n c hc,
    clm_real_smul_toLinearMap, clm_real_smul_toLinearMap]
  by_cases h1 : j = k <;> by_cases h2 : i = k <;> simp [h1, h2]

private lemma schwartzHspLeft_lie_AA (n : ℕ) (c : ℝ) (i j k l : Fin n) :
    schwartzHspLeftLinearMap n c ⁅(hspLA (R := ℝ) i j : HspLeftLieAlgebra ℝ n), hspLA k l⁆ =
      ⁅schwartzHspLeftLinearMap n c (hspLA i j), schwartzHspLeftLinearMap n c (hspLA k l)⁆ := by
  have haa : ⁅(hspLA (R := ℝ) i j : HspLeftLieAlgebra ℝ n), hspLA k l⁆ =
      (if j = k then (hspLA i l : HspLeftLieAlgebra ℝ n) else 0) -
        (if i = l then (hspLA k j : HspLeftLieAlgebra ℝ n) else 0) := by
    rw [hspLA_def, hspLA_def, ← LieHom.map_lie, sp_lie_A_A, map_sub]
    by_cases h1 : j = k <;> by_cases h2 : i = l <;>
      simp [h1, h2, hspLA_def]
  rw [haa, map_sub, schwartzHspLeftLinearMap_ite_hspLA, schwartzHspLeftLinearMap_ite_hspLA,
    schwartzHspLeftLinearMap_hspLA, schwartzHspLeftLinearMap_hspLA,
    toLinearMap_comm, schwartzMat_comm_EL_EL]
  by_cases h1 : j = k <;> by_cases h2 : i = l <;>
    simp [h1, h2, eq_comm (a := l) (b := i)]

private lemma schwartzHspLeft_lie_AB (n : ℕ) (c : ℝ) (i j k l : Fin n) :
    schwartzHspLeftLinearMap n c ⁅(hspLA (R := ℝ) i j : HspLeftLieAlgebra ℝ n), hspLB k l⁆ =
      ⁅schwartzHspLeftLinearMap n c (hspLA i j), schwartzHspLeftLinearMap n c (hspLB k l)⁆ := by
  have hab : ⁅(hspLA (R := ℝ) i j : HspLeftLieAlgebra ℝ n), hspLB k l⁆ =
      (if j = k then (hspLB i l : HspLeftLieAlgebra ℝ n) else 0) +
        (if j = l then (hspLB i k : HspLeftLieAlgebra ℝ n) else 0) := by
    rw [hspLA_def, hspLB_def, ← LieHom.map_lie, sp_lie_A_B, map_add]
    by_cases h1 : j = k <;> by_cases h2 : j = l <;>
      simp [h1, h2, hspLB_def, apply_ite (LieAlgebra.SemiDirectSum.inr (spLeftDerivation ℝ n))]
  rw [hab, map_add, schwartzHspLeftLinearMap_ite_hspLB, schwartzHspLeftLinearMap_ite_hspLB,
    schwartzHspLeftLinearMap_hspLA, schwartzHspLeftLinearMap_hspLB,
    toLinearMap_comm, schwartzMat_comm_EL_BL]
  rfl

private lemma schwartzHspLeft_lie_AC (n : ℕ) (c : ℝ) (i j k l : Fin n) :
    schwartzHspLeftLinearMap n c ⁅(hspLA (R := ℝ) i j : HspLeftLieAlgebra ℝ n), hspLCGen k l⁆ =
      ⁅schwartzHspLeftLinearMap n c (hspLA i j), schwartzHspLeftLinearMap n c (hspLCGen k l)⁆ := by
  have hac : ⁅(hspLA (R := ℝ) i j : HspLeftLieAlgebra ℝ n), hspLCGen k l⁆ =
      -(if i = k then (hspLCGen j l : HspLeftLieAlgebra ℝ n) else 0) -
        (if i = l then (hspLCGen j k : HspLeftLieAlgebra ℝ n) else 0) := by
    rw [hspLA_def, hspLCGen_def, ← LieHom.map_lie, sp_lie_A_C, map_sub, map_neg]
    by_cases h1 : i = k <;> by_cases h2 : i = l <;>
      simp [h1, h2, hspLCGen_def, apply_ite (LieAlgebra.SemiDirectSum.inr (spLeftDerivation ℝ n))]
  rw [hac, map_sub, map_neg, schwartzHspLeftLinearMap_ite_hspLCGen,
    schwartzHspLeftLinearMap_ite_hspLCGen, schwartzHspLeftLinearMap_hspLA,
    schwartzHspLeftLinearMap_hspLCGen, toLinearMap_comm, schwartzMat_comm_EL_CL]
  simp only [neg_smul]; rfl

private lemma schwartzHspLeft_lie_BB (n : ℕ) (c : ℝ) (i j k l : Fin n) :
    schwartzHspLeftLinearMap n c ⁅(hspLB (R := ℝ) i j : HspLeftLieAlgebra ℝ n), hspLB k l⁆ =
      ⁅schwartzHspLeftLinearMap n c (hspLB i j), schwartzHspLeftLinearMap n c (hspLB k l)⁆ := by
  have h0 : ⁅(hspLB (R := ℝ) i j : HspLeftLieAlgebra ℝ n), hspLB (R := ℝ) k l⁆ = 0 := by
    rw [hspLB_def, hspLB_def, ← LieHom.map_lie, sp_lie_B_B, map_zero]
  rw [h0, map_zero, schwartzHspLeftLinearMap_hspLB, schwartzHspLeftLinearMap_hspLB,
    toLinearMap_comm, schwartzMat_comm_BL_BL]; rfl

private lemma schwartzHspLeft_lie_CC (n : ℕ) (c : ℝ) (i j k l : Fin n) :
    schwartzHspLeftLinearMap n c
        ⁅(hspLCGen (R := ℝ) i j : HspLeftLieAlgebra ℝ n), hspLCGen k l⁆ =
      ⁅schwartzHspLeftLinearMap n c (hspLCGen i j),
        schwartzHspLeftLinearMap n c (hspLCGen k l)⁆ := by
  have h0 : ⁅(hspLCGen (R := ℝ) i j : HspLeftLieAlgebra ℝ n), hspLCGen (R := ℝ) k l⁆ = 0 := by
    rw [hspLCGen_def, hspLCGen_def, ← LieHom.map_lie, sp_lie_C_C, map_zero]
  rw [h0, map_zero, schwartzHspLeftLinearMap_hspLCGen, schwartzHspLeftLinearMap_hspLCGen,
    toLinearMap_comm, schwartzMat_comm_CL_CL]; rfl

private lemma schwartzHspLeft_lie_BC (n : ℕ) (c : ℝ) (hc : c ≠ 0) (i j k l : Fin n) :
    schwartzHspLeftLinearMap n c ⁅(hspLB (R := ℝ) i j : HspLeftLieAlgebra ℝ n), hspLCGen k l⁆ =
      ⁅schwartzHspLeftLinearMap n c (hspLB i j), schwartzHspLeftLinearMap n c (hspLCGen k l)⁆ := by
  have hbc : ⁅(hspLB (R := ℝ) i j : HspLeftLieAlgebra ℝ n), hspLCGen k l⁆ =
      (if i = k then (hspLA j l : HspLeftLieAlgebra ℝ n) else 0) +
        (if j = l then (hspLA i k : HspLeftLieAlgebra ℝ n) else 0) +
        (if j = k then (hspLA i l : HspLeftLieAlgebra ℝ n) else 0) +
        (if i = l then (hspLA j k : HspLeftLieAlgebra ℝ n) else 0) := by
    rw [hspLB_def, hspLCGen_def, ← LieHom.map_lie, sp_lie_B_C, map_add, map_add, map_add]
    by_cases h1 : i = k <;> by_cases h2 : j = l <;>
      by_cases h3 : j = k <;> by_cases h4 : i = l <;>
      simp [h1, h2, h3, h4, hspLA_def,
        apply_ite (LieAlgebra.SemiDirectSum.inr (spLeftDerivation ℝ n))]
  rw [hbc, map_add, map_add, map_add, schwartzHspLeftLinearMap_ite_hspLA,
    schwartzHspLeftLinearMap_ite_hspLA, schwartzHspLeftLinearMap_ite_hspLA,
    schwartzHspLeftLinearMap_ite_hspLA, schwartzHspLeftLinearMap_hspLB,
    schwartzHspLeftLinearMap_hspLCGen, toLinearMap_comm, schwartzMat_comm_BL_CL n c hc]
  rfl

private lemma schwartzHspLeftLinearMap_map_lie (n : ℕ) (c : ℝ) (hc : c ≠ 0)
    (u v : HspLeftLieAlgebra ℝ n) :
    schwartzHspLeftLinearMap n c ⁅u, v⁆ =
      ⁅schwartzHspLeftLinearMap n c u, schwartzHspLeftLinearMap n c v⁆ := by
  have hadd : ∀ {a₁ a₂ : HspLeftLieAlgebra ℝ n},
      schwartzHspLeftLinearMap n c ⁅a₁, v⁆ =
        ⁅schwartzHspLeftLinearMap n c a₁, schwartzHspLeftLinearMap n c v⁆ →
      schwartzHspLeftLinearMap n c ⁅a₂, v⁆ =
        ⁅schwartzHspLeftLinearMap n c a₂, schwartzHspLeftLinearMap n c v⁆ →
      schwartzHspLeftLinearMap n c ⁅a₁ + a₂, v⁆ =
        ⁅schwartzHspLeftLinearMap n c (a₁ + a₂), schwartzHspLeftLinearMap n c v⁆ := by
    intro a₁ a₂ h1 h2; rw [add_lie, map_add, map_add, add_lie, h1, h2]
  have hsmul : ∀ (r : ℝ) {a : HspLeftLieAlgebra ℝ n},
      schwartzHspLeftLinearMap n c ⁅a, v⁆ =
        ⁅schwartzHspLeftLinearMap n c a, schwartzHspLeftLinearMap n c v⁆ →
      schwartzHspLeftLinearMap n c ⁅r • a, v⁆ =
        ⁅schwartzHspLeftLinearMap n c (r • a), schwartzHspLeftLinearMap n c v⁆ := by
    intro r a h; rw [smul_lie, map_smul, map_smul, smul_lie, h]
  conv_lhs => rw [HspLeftLieAlgebra.eq_sum_generators u]
  conv_rhs => rw [HspLeftLieAlgebra.eq_sum_generators u]
  refine hadd (hadd (hadd (hadd (hadd ?_ ?_) ?_) ?_) ?_) ?_
  · exact hsp_lie_compat_sum_left _ n c _ _ fun i _ ↦ hsp_lie_compat_sum_left _ n c _ _ fun j _ ↦
      hsmul _ (schwartzHspLeftLinearMap_lie_gen_right n c _
        (schwartzHspLeft_lie_XX n c i j) (schwartzHspLeft_lie_XY n c i j)
        (fun k l ↦ hsp_lie_compat_skew n c (schwartzHspLeft_lie_AX n c k l i j))
        (fun k l ↦ hsp_lie_compat_skew n c (schwartzHspLeft_lie_BX n c k l i j))
        (fun k l ↦ hsp_lie_compat_skew n c (schwartzHspLeft_lie_CX n c k l i j)) v)
  · exact hsp_lie_compat_sum_left _ n c _ _ fun i _ ↦ hsp_lie_compat_sum_left _ n c _ _ fun j _ ↦
      hsmul _ (schwartzHspLeftLinearMap_lie_gen_right n c _
        (fun k l ↦ hsp_lie_compat_skew n c (schwartzHspLeft_lie_XY n c k l i j))
        (schwartzHspLeft_lie_YY n c i j)
        (fun k l ↦ hsp_lie_compat_skew n c (schwartzHspLeft_lie_AY n c k l i j))
        (fun k l ↦ hsp_lie_compat_skew n c (schwartzHspLeft_lie_BY n c k l i j))
        (fun k l ↦ hsp_lie_compat_skew n c (schwartzHspLeft_lie_CY n c hc k l i j)) v)
  · exact hsmul _ (hsp_lie_compat_skew n c (schwartzHspLeftLinearMap_lie_C_right n c v))
  · exact hsp_lie_compat_sum_left _ n c _ _ fun i _ ↦ hsp_lie_compat_sum_left _ n c _ _ fun j _ ↦
      hsmul _ (schwartzHspLeftLinearMap_lie_gen_right n c _
        (schwartzHspLeft_lie_AX n c i j) (schwartzHspLeft_lie_AY n c i j)
        (schwartzHspLeft_lie_AA n c i j) (schwartzHspLeft_lie_AB n c i j)
        (schwartzHspLeft_lie_AC n c i j) v)
  · exact hsmul _ (hsp_lie_compat_sum_left _ n c _ _ fun i _ ↦
      hsp_lie_compat_sum_left _ n c _ _ fun j _ ↦
        hsmul _ (schwartzHspLeftLinearMap_lie_gen_right n c _
          (schwartzHspLeft_lie_BX n c i j) (schwartzHspLeft_lie_BY n c i j)
          (fun k l ↦ hsp_lie_compat_skew n c (schwartzHspLeft_lie_AB n c k l i j))
          (schwartzHspLeft_lie_BB n c i j) (schwartzHspLeft_lie_BC n c hc i j) v))
  · exact hsmul _ (hsp_lie_compat_sum_left _ n c _ _ fun i _ ↦
      hsp_lie_compat_sum_left _ n c _ _ fun j _ ↦
        hsmul _ (schwartzHspLeftLinearMap_lie_gen_right n c _
          (schwartzHspLeft_lie_CX n c i j) (schwartzHspLeft_lie_CY n c hc i j)
          (fun k l ↦ hsp_lie_compat_skew n c (schwartzHspLeft_lie_AC n c k l i j))
          (fun k l ↦ hsp_lie_compat_skew n c (schwartzHspLeft_lie_BC n c hc k l i j))
          (schwartzHspLeft_lie_CC n c i j) v))

/-- Genuine `ℝ`-Lie algebra representation `𝔥𝔰𝔭^L_{2n}(ℝ) →ₗ⁅ℝ⁆ End_ℂ(𝓢(Mat_n(ℝ), ℂ))` for
`c ≠ 0` realizing the metaplectic oscillator representation (`main.tex:1485–1498`). -/
noncomputable def schwartzHspLeftRep (n : ℕ) (c : ℝ) (hc : c ≠ 0) :
    HspLeftLieAlgebra ℝ n →ₗ⁅ℝ⁆ Module.End ℂ 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) where
  toLinearMap := schwartzHspLeftLinearMap n c
  map_lie' {u v} := schwartzHspLeftLinearMap_map_lie n c hc u v

@[simp]
theorem schwartzHspLeftRep_hspLX (n : ℕ) (c : ℝ) (hc : c ≠ 0) (i j : Fin n) :
    schwartzHspLeftRep n c hc (hspLX i j) = (schwartzMatX n i j).toLinearMap :=
  schwartzHspLeftLinearMap_hspLX n c i j

@[simp]
theorem schwartzHspLeftRep_hspLY (n : ℕ) (c : ℝ) (hc : c ≠ 0) (i j : Fin n) :
    schwartzHspLeftRep n c hc (hspLY i j) = (schwartzMatY n c i j).toLinearMap :=
  schwartzHspLeftLinearMap_hspLY n c i j

@[simp]
theorem schwartzHspLeftRep_hspLC (n : ℕ) (c : ℝ) (hc : c ≠ 0) :
    schwartzHspLeftRep n c hc hspLC = (schwartzMatC n c).toLinearMap :=
  schwartzHspLeftLinearMap_hspLC n c

@[simp]
theorem schwartzHspLeftRep_hspLA (n : ℕ) (c : ℝ) (hc : c ≠ 0) (i j : Fin n) :
    schwartzHspLeftRep n c hc (hspLA i j) = (schwartzMatEL n i j).toLinearMap :=
  schwartzHspLeftLinearMap_hspLA n c i j

@[simp]
theorem schwartzHspLeftRep_hspLB (n : ℕ) (c : ℝ) (hc : c ≠ 0) (i j : Fin n) :
    schwartzHspLeftRep n c hc (hspLB i j) = (schwartzMatBL n c i j).toLinearMap :=
  schwartzHspLeftLinearMap_hspLB n c i j

@[simp]
theorem schwartzHspLeftRep_hspLCGen (n : ℕ) (c : ℝ) (hc : c ≠ 0) (i j : Fin n) :
    schwartzHspLeftRep n c hc (hspLCGen i j) = (schwartzMatCL n c i j).toLinearMap :=
  schwartzHspLeftLinearMap_hspLCGen n c i j

end SchwartzHspLeftRepSection

/-! ### 4. Exact metaplectic action on the Gaussian spherical vector (`main.tex:1586, 1601`) -/

section MetaplecticGaussianEigenvalues

/-- First-order Gaussian derivative identity `∂_{ab} φ = -(1 / c) M_{ab} φ`. -/
theorem schwartzPDeriv_matrixGaussian (n : ℕ) (c : ℝ) (hc : 0 < c) (a b : Fin n) :
    schwartzPDeriv n a b (matrixGaussian n c hc) =
      -(1 / (c : ℂ)) • schwartzCoordMul n a b (matrixGaussian n c hc) := by
  have h := matrixGaussian_spherical_heis n c hc a b
  rw [schwartzMatX_def, schwartzMatY_def] at h
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hscaled :
      (Complex.I / (c : ℂ)) • (Complex.I • schwartzCoordMul n a b (matrixGaussian n c hc)) =
      (Complex.I / (c : ℂ)) •
        (Complex.I • (-(c : ℂ) • schwartzPDeriv n a b (matrixGaussian n c hc))) :=
    congrArg ((Complex.I / (c : ℂ)) • ·) h
  simp only [smul_smul] at hscaled
  have hL : Complex.I / (c : ℂ) * Complex.I = -(1 / (c : ℂ)) := by
    calc
      Complex.I / (c : ℂ) * Complex.I = (Complex.I * Complex.I) / (c : ℂ) := by ring
      _ = -(1 / (c : ℂ)) := by rw [Complex.I_mul_I]; ring
  have hR : Complex.I / (c : ℂ) * (Complex.I * -(c : ℂ)) = 1 := by
    calc
      Complex.I / (c : ℂ) * (Complex.I * -(c : ℂ))
          = -(Complex.I * Complex.I) * ((c : ℂ) / (c : ℂ)) := by ring
      _ = 1 := by rw [Complex.I_mul_I, div_self hc']; ring
  rw [hL, hR, one_smul] at hscaled
  exact hscaled.symm

private lemma schwartzPDeriv_comp_matrixGaussian (n : ℕ) (c : ℝ) (hc : 0 < c)
    (a b p q : Fin n) :
    schwartzPDeriv n a b (schwartzPDeriv n p q (matrixGaussian n c hc)) =
      (1 / ((c : ℂ) * (c : ℂ))) •
          schwartzCoordMul n a b (schwartzCoordMul n p q (matrixGaussian n c hc)) -
        ((if a = p ∧ b = q then (1 : ℂ) else 0) / (c : ℂ)) • matrixGaussian n c hc := by
  rw [schwartzPDeriv_matrixGaussian n c hc p q, map_smul]
  have hcomm := congrArg (fun T ↦ T (matrixGaussian n c hc))
    (schwartzPDeriv_comp_coordMul n a b p q)
  simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply] at hcomm
  have hDM : schwartzPDeriv n a b (schwartzCoordMul n p q (matrixGaussian n c hc)) =
      schwartzCoordMul n p q (schwartzPDeriv n a b (matrixGaussian n c hc)) +
        (if a = p ∧ b = q then (1 : ℂ) else 0) • matrixGaussian n c hc :=
    eq_add_of_sub_eq' hcomm
  rw [hDM, schwartzPDeriv_matrixGaussian n c hc a b, map_smul, smul_add, smul_smul, smul_smul]
  have hMcomm : schwartzCoordMul n p q (schwartzCoordMul n a b (matrixGaussian n c hc)) =
      schwartzCoordMul n a b (schwartzCoordMul n p q (matrixGaussian n c hc)) :=
    congrArg (fun T ↦ T (matrixGaussian n c hc)) (schwartzCoordMul_comm n p q a b)
  rw [hMcomm]
  have h1 : -(1 / (c : ℂ)) * -(1 / (c : ℂ)) = 1 / ((c : ℂ) * (c : ℂ)) := by ring
  have h2 : -(1 / (c : ℂ)) * (if a = p ∧ b = q then (1 : ℂ) else 0) =
      -((if a = p ∧ b = q then (1 : ℂ) else 0) / (c : ℂ)) := by ring
  rw [h1, h2, neg_smul, sub_eq_add_neg]

/-- Exact metaplectic action of `b^L_{ij} - c^L_{ij}` on the Gaussian spherical vector
`φ = matrixGaussian n c hc` (`main.tex` eqs. `(1586)`, `(1601)`):
`(b^L_{ij} - c^L_{ij}) φ = -(i n) δ_{ij} φ`. -/
theorem schwartzMatBL_sub_CL_matrixGaussian (n : ℕ) (c : ℝ) (hc : 0 < c) (i j : Fin n) :
    (schwartzMatBL n c i j - schwartzMatCL n c i j) (matrixGaussian n c hc) =
      (if i = j then -(Complex.I * (n : ℂ)) else 0) • matrixGaussian n c hc := by
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  rw [sub_apply, schwartzMatBL_def, schwartzMatCL_def, smul_apply, smul_apply,
    sum_apply, sum_apply]
  simp only [ContinuousLinearMap.comp_apply]
  simp_rw [schwartzPDeriv_comp_matrixGaussian n c hc]
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.sum_smul, smul_sub, smul_smul, smul_smul]
  have h1 : (Complex.I * (c : ℂ)) * (1 / ((c : ℂ) * (c : ℂ))) = Complex.I / (c : ℂ) := by
    field_simp [hc']
  have hsum : (∑ _k : Fin n, ((if i = j ∧ True then (1 : ℂ) else 0) / (c : ℂ))) =
      (if i = j then (n : ℂ) / (c : ℂ) else 0) := by
    by_cases h : i = j
    · simp [h, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    · simp [h]
  rw [h1, hsum]
  have h2 : (Complex.I * (c : ℂ)) * (if i = j then (n : ℂ) / (c : ℂ) else 0) =
      if i = j then Complex.I * (n : ℂ) else 0 := by
    by_cases h : i = j
    · simp only [h, ↓reduceIte]; field_simp [hc']
    · simp [h]
  rw [h2, sub_sub_cancel_left, ← neg_smul]
  congr 1
  by_cases h : i = j <;> simp [h]

/-- Off-diagonal vanishing `(b^L_{ij} - c^L_{ij}) φ = 0` for `i ≠ j`. -/
theorem schwartzMatBL_sub_CL_matrixGaussian_of_ne (n : ℕ) (c : ℝ) (hc : 0 < c) {i j : Fin n}
    (hij : i ≠ j) :
    (schwartzMatBL n c i j - schwartzMatCL n c i j) (matrixGaussian n c hc) = 0 := by
  rw [schwartzMatBL_sub_CL_matrixGaussian, ite_eq_right_iff.mpr (fun h ↦ absurd h hij), zero_smul]

/-- Diagonal metaplectic eigenvalue `(b^L_{ii} - c^L_{ii}) φ = -(i n) φ`. -/
theorem schwartzMatBL_sub_CL_matrixGaussian_diag (n : ℕ) (c : ℝ) (hc : 0 < c) (i : Fin n) :
    (schwartzMatBL n c i i - schwartzMatCL n c i i) (matrixGaussian n c hc) =
      -(Complex.I * (n : ℂ)) • matrixGaussian n c hc := by
  rw [schwartzMatBL_sub_CL_matrixGaussian, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), neg_smul]

/-- Exact metaplectic action of `b^R_{ij} - c^R_{ij}` on the Gaussian spherical vector
`φ = matrixGaussian n c hc`: `(b^R_{ij} - c^R_{ij}) φ = (i n) δ_{ij} φ`. -/
theorem schwartzMatBR_sub_CR_matrixGaussian (n : ℕ) (c : ℝ) (hc : 0 < c) (i j : Fin n) :
    (schwartzMatBR n c i j - schwartzMatCR n c i j) (matrixGaussian n c hc) =
      (if i = j then Complex.I * (n : ℂ) else 0) • matrixGaussian n c hc := by
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  rw [sub_apply, schwartzMatBR_def, schwartzMatCR_def, smul_apply, smul_apply,
    sum_apply, sum_apply]
  simp only [ContinuousLinearMap.comp_apply]
  simp_rw [schwartzPDeriv_comp_matrixGaussian n c hc]
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.sum_smul, smul_sub, smul_smul, smul_smul]
  have h1 : (Complex.I * (c : ℂ)) * (1 / ((c : ℂ) * (c : ℂ))) = Complex.I / (c : ℂ) := by
    field_simp [hc']
  have hsum : (∑ _k : Fin n, ((if True ∧ i = j then (1 : ℂ) else 0) / (c : ℂ))) =
      (if i = j then (n : ℂ) / (c : ℂ) else 0) := by
    by_cases h : i = j
    · simp [h, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    · simp [h]
  rw [h1, hsum]
  have h2 : (Complex.I * (c : ℂ)) * (if i = j then (n : ℂ) / (c : ℂ) else 0) =
      if i = j then Complex.I * (n : ℂ) else 0 := by
    by_cases h : i = j
    · simp only [h, ↓reduceIte]; field_simp [hc']
    · simp [h]
  rw [h2, sub_sub_cancel]

/-- Off-diagonal vanishing `(b^R_{ij} - c^R_{ij}) φ = 0` for `i ≠ j`. -/
theorem schwartzMatBR_sub_CR_matrixGaussian_of_ne (n : ℕ) (c : ℝ) (hc : 0 < c) {i j : Fin n}
    (hij : i ≠ j) :
    (schwartzMatBR n c i j - schwartzMatCR n c i j) (matrixGaussian n c hc) = 0 := by
  rw [schwartzMatBR_sub_CR_matrixGaussian, ite_eq_right_iff.mpr (fun h ↦ absurd h hij), zero_smul]

/-- Diagonal metaplectic eigenvalue `(b^R_{ii} - c^R_{ii}) φ = (i n) φ`. -/
theorem schwartzMatBR_sub_CR_matrixGaussian_diag (n : ℕ) (c : ℝ) (hc : 0 < c) (i : Fin n) :
    (schwartzMatBR n c i i - schwartzMatCR n c i i) (matrixGaussian n c hc) =
      (Complex.I * (n : ℂ)) • matrixGaussian n c hc := by
  rw [schwartzMatBR_sub_CR_matrixGaussian, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

end MetaplecticGaussianEigenvalues

/-! ### 5. Action on the Whittaker tempered distribution `δ_I` (`main.tex:1619`) -/

section WhittakerQuadraticRelation

/-- Exact quadratic Whittaker relation `⟨δ_I, (b^R_{ij} - c^L_{ij}) f⟩ = 0`
(`main.tex` eq. `(1619)`). -/
theorem matrixWhittakerDist_BR_sub_CL (n : ℕ) (c : ℝ) (i j : Fin n)
    (f : 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ)) :
    matrixWhittakerDist n ((schwartzMatBR n c i j - schwartzMatCL n c i j) f) = 0 := by
  rw [matrixWhittakerDist_apply]
  change schwartzMatBR n c i j f 1 - schwartzMatCL n c i j f 1 = 0
  rw [schwartzMatBR_apply, schwartzMatCL_apply]
  have h1 : (∑ k : Fin n,
      (((1 : Matrix (Fin n) (Fin n) ℝ) k i : ℝ) : ℂ) *
        ((((1 : Matrix (Fin n) (Fin n) ℝ) k j : ℝ) : ℂ) * f 1)) =
      (if i = j then (1 : ℂ) else 0) * f 1 := by
    rw [Finset.sum_eq_single i]
    · by_cases h : i = j
      · subst h; simp
      · simp [h]
    · intro k _ hki; simp [hki, Matrix.one_apply]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have h2 : (∑ k : Fin n,
      (((1 : Matrix (Fin n) (Fin n) ℝ) i k : ℝ) : ℂ) *
        ((((1 : Matrix (Fin n) (Fin n) ℝ) j k : ℝ) : ℂ) * f 1)) =
      (if i = j then (1 : ℂ) else 0) * f 1 := by
    rw [Finset.sum_eq_single i]
    · by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h]
    · intro k _ hki; simp [hki.symm, Matrix.one_apply]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [h1, h2, sub_self]

end WhittakerQuadraticRelation

end Papers.arxiv_2412_11604
