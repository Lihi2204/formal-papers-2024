module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ahmet I. Seven and İbrahim Ünal,
"Congruence invariants of matrix mutation", arXiv:2403.10626 (v2),
https://arxiv.org/abs/2403.10626 (DOI: https://doi.org/10.1016/j.jpaa.2025.107920).
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2403.10626/README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Even-Diagonal Symmetric Matrices, Unimodular Congruence, and Modulo-4 Normal Forms

This module establishes the foundational definitions and API for even-diagonal symmetric integer
matrices, unimodular congruence over $\mathbb{Z}$ and $\mathbb{Z}/4\mathbb{Z}$, and the
block-diagonal modulo-$4$ normal forms of Seven and Ünal (`arXiv:2403.10626v2`).

## Main declarations

- `Papers.«arxiv-2403.10626».IsEvenDiagSymm`, `Papers.«arxiv-2403.10626».IsUnimodular`,
  `Papers.«arxiv-2403.10626».IsCongruentInt`, `Papers.«arxiv-2403.10626».mod4Map`,
  `Papers.«arxiv-2403.10626».mod2Map`, `Papers.«arxiv-2403.10626».IsMod4Congruent`
- `Papers.«arxiv-2403.10626».diagJoin`, `Papers.«arxiv-2403.10626».block212Int`,
  `Papers.«arxiv-2403.10626».block010Int`, `Papers.«arxiv-2403.10626».block020Int`,
  `Papers.«arxiv-2403.10626».repeatBlock2`, `Papers.«arxiv-2403.10626».repeatBlock1`,
  `Papers.«arxiv-2403.10626».mod4NormalFormInt`, `Papers.«arxiv-2403.10626».mod4NormalForm`,
  `Papers.«arxiv-2403.10626».IsNormalFormMod4`, `Papers.«arxiv-2403.10626».HasNormalFormMod4`

## Source correspondence

- `sec:intro`, `eq:normal`: Section 1 and Theorem 1.1 of `arXiv:2403.10626v2`.
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2403_10626

/-! ### 1. Even-Diagonal Symmetric Integer Matrices and Unimodular Congruence -/

section Congruence

/-- Upper-triangular decomposition of a symmetric quadratic sum over `Fin n`. -/
theorem symm_quad_sum_eq_upper {n : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsSymm) (v : Fin n → R) :
    ∑ i : Fin n, ∑ j : Fin n, v i * A i j * v j =
      ∑ i : Fin n, A i i * v i ^ 2 +
        2 * ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, A i j * (v i * v j) := by
  have hsplit : ∀ i : Fin n, ∑ j : Fin n, v i * A i j * v j =
      v i * A i i * v i + (∑ j ∈ Finset.Ioi i, v i * A i j * v j +
        ∑ j ∈ Finset.Iio i, v i * A i j * v j) := fun i ↦ by
    have huniv : (Finset.univ : Finset (Fin n)) = insert i (Finset.Ioi i ∪ Finset.Iio i) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union,
        Finset.mem_Ioi, Finset.mem_Iio, true_iff]
      exact lt_trichotomy j i |>.elim (fun h ↦ Or.inr (Or.inr h))
        (Or.elim · (fun h ↦ Or.inl h) (fun h ↦ Or.inr (Or.inl h)))
    conv_lhs => rw [huniv]
    rw [Finset.sum_insert (by simp), Finset.sum_union (Finset.disjoint_Ioi_Iio i)]
  have hswap : ∑ i : Fin n, ∑ j ∈ Finset.Iio i, v i * A i j * v j =
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, v i * A i j * v j := by
    have h1 : ∑ i : Fin n, ∑ j ∈ Finset.Iio i, v i * A i j * v j =
        ∑ i : Fin n, ∑ j : Fin n, if j < i then v i * A i j * v j else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
    have h2 : ∑ j : Fin n, ∑ i ∈ Finset.Ioi j, v j * A j i * v i =
        ∑ j : Fin n, ∑ i : Fin n, if j < i then v i * A i j * v j else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext i; simp) fun i _ ↦ ?_
      rw [hA.apply j i]; ring
    rw [h1, Finset.sum_comm, ← h2]
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [hswap]
  have hdiag : ∑ i : Fin n, v i * A i i * v i = ∑ i : Fin n, A i i * v i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  have hupper : ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, v i * A i j * v j =
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, A i j * (v i * v j) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdiag, hupper]; ring

/-- A square integer matrix `A` is *even-diagonal symmetric* if `A` is symmetric and every
diagonal entry `A i i` is even. -/
def IsEvenDiagSymm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  A.IsSymm ∧ ∀ i : Fin n, Even (A i i)

theorem isEvenDiagSymm_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    IsEvenDiagSymm A = (A.IsSymm ∧ ∀ i : Fin n, Even (A i i)) := rfl

@[simp, grind =]
theorem isEvenDiagSymm_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} :
    IsEvenDiagSymm A ↔ A.IsSymm ∧ ∀ i : Fin n, Even (A i i) := Iff.rfl

/-- Symmetry projection of `IsEvenDiagSymm`. -/
theorem IsEvenDiagSymm.isSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (h : IsEvenDiagSymm A) :
    A.IsSymm := h.1

/-- Entrywise symmetry `A i j = A j i` for an even-diagonal symmetric matrix. -/
theorem IsEvenDiagSymm.apply {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (h : IsEvenDiagSymm A)
    (i j : Fin n) : A i j = A j i := h.1.apply j i

/-- Diagonal parity projection of `IsEvenDiagSymm`. -/
theorem IsEvenDiagSymm.even_diag {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (h : IsEvenDiagSymm A)
    (i : Fin n) : Even (A i i) := h.2 i

/-- The zero `n × n` integer matrix is even-diagonal symmetric. -/
theorem isEvenDiagSymm_zero (n : ℕ) : IsEvenDiagSymm (0 : Matrix (Fin n) (Fin n) ℤ) :=
  ⟨isSymm_zero, fun _ ↦ Even.zero⟩

/-- Principal submatrices of an even-diagonal symmetric matrix are even-diagonal symmetric. -/
theorem IsEvenDiagSymm.submatrix {m n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) (f : Fin m → Fin n) : IsEvenDiagSymm (A.submatrix f f) :=
  ⟨hA.1.submatrix f, fun i ↦ hA.2 (f i)⟩

/-- Even-diagonal symmetry is preserved under `Pᵀ * A * P` for every `P : Matrix (Fin n) (Fin n) ℤ`.
-/
theorem IsEvenDiagSymm.congr {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsEvenDiagSymm A)
    (P : Matrix (Fin n) (Fin n) ℤ) : IsEvenDiagSymm (Pᵀ * A * P) := by
  refine ⟨?_, fun k ↦ ?_⟩
  · simp [IsSymm, Matrix.transpose_mul, Matrix.mul_assoc, hA.1.eq]
  · have hentry : (Pᵀ * A * P) k k = ∑ i : Fin n, ∑ j : Fin n, P i k * A i j * P j k := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hentry, symm_quad_sum_eq_upper hA.1 (fun i ↦ P i k)]
    refine Even.add ?_ (even_two_mul _)
    exact even_iff_two_dvd.mpr (Finset.dvd_sum fun i _ ↦
      dvd_mul_of_dvd_left (even_iff_two_dvd.mp (hA.2 i)) _)

/-- A square integer matrix `P` is *unimodular* if `det P = 1` or `det P = -1`. -/
def IsUnimodular {n : ℕ} (P : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  P.det = 1 ∨ P.det = -1

theorem isUnimodular_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℤ) :
    IsUnimodular P = (P.det = 1 ∨ P.det = -1) := rfl

@[simp, grind =]
theorem isUnimodular_iff {n : ℕ} {P : Matrix (Fin n) (Fin n) ℤ} :
    IsUnimodular P ↔ P.det = 1 ∨ P.det = -1 := Iff.rfl

/-- An integer matrix is unimodular if and only if its determinant is a unit in `ℤ`. -/
theorem isUnimodular_iff_isUnit_det {n : ℕ} {P : Matrix (Fin n) (Fin n) ℤ} :
    IsUnimodular P ↔ IsUnit P.det := Int.isUnit_iff.symm

/-- Determinant of a unimodular integer matrix is a unit in `ℤ`. -/
theorem IsUnimodular.isUnit_det {n : ℕ} {P : Matrix (Fin n) (Fin n) ℤ} (hP : IsUnimodular P) :
    IsUnit P.det := isUnimodular_iff_isUnit_det.mp hP

/-- A unimodular integer matrix is a unit in the matrix ring. -/
theorem IsUnimodular.isUnit {n : ℕ} {P : Matrix (Fin n) (Fin n) ℤ} (hP : IsUnimodular P) :
    IsUnit P := (isUnit_iff_isUnit_det P).mpr hP.isUnit_det

/-- The square of the determinant of a unimodular matrix equals `1`. -/
theorem IsUnimodular.det_sq {n : ℕ} {P : Matrix (Fin n) (Fin n) ℤ} (hP : IsUnimodular P) :
    P.det ^ 2 = 1 := by rcases hP with h | h <;> simp [h]

/-- Multiplying the determinant of a unimodular matrix by itself gives `1`. -/
theorem IsUnimodular.det_mul_self {n : ℕ} {P : Matrix (Fin n) (Fin n) ℤ} (hP : IsUnimodular P) :
    P.det * P.det = 1 := by rcases hP with h | h <;> simp [h]

/-- The identity matrix is unimodular. -/
theorem isUnimodular_one (n : ℕ) : IsUnimodular (1 : Matrix (Fin n) (Fin n) ℤ) := by simp

/-- Unimodular matrices are closed under matrix multiplication. -/
theorem IsUnimodular.mul {n : ℕ} {P Q : Matrix (Fin n) (Fin n) ℤ}
    (hP : IsUnimodular P) (hQ : IsUnimodular Q) : IsUnimodular (P * Q) := by
  rw [isUnimodular_iff_isUnit_det, det_mul]
  exact hP.isUnit_det.mul hQ.isUnit_det

/-- Unimodular matrices are closed under transposition. -/
theorem IsUnimodular.transpose {n : ℕ} {P : Matrix (Fin n) (Fin n) ℤ} (hP : IsUnimodular P) :
    IsUnimodular Pᵀ := by simpa [isUnimodular_iff] using hP

/-- Right-inverse identity `P * P⁻¹ = 1` for a unimodular integer matrix. -/
theorem IsUnimodular.mul_inv {n : ℕ} {P : Matrix (Fin n) (Fin n) ℤ} (hP : IsUnimodular P) :
    P * P⁻¹ = 1 := mul_nonsing_inv P hP.isUnit_det

/-- Left-inverse identity `P⁻¹ * P = 1` for a unimodular integer matrix. -/
theorem IsUnimodular.inv_mul {n : ℕ} {P : Matrix (Fin n) (Fin n) ℤ} (hP : IsUnimodular P) :
    P⁻¹ * P = 1 := nonsing_inv_mul P hP.isUnit_det

/-- Unimodular matrices are closed under nonsingular matrix inversion. -/
theorem IsUnimodular.inv {n : ℕ} {P : Matrix (Fin n) (Fin n) ℤ} (hP : IsUnimodular P) :
    IsUnimodular P⁻¹ := by
  rw [isUnimodular_iff_isUnit_det]
  exact isUnit_iff_exists_inv.mpr ⟨P.det, by rw [← det_mul, hP.inv_mul, det_one]⟩

/-- Reindexing rows and columns along an equivalence preserves unimodularity. -/
theorem IsUnimodular.submatrix {m n : ℕ} {P : Matrix (Fin n) (Fin n) ℤ}
    (hP : IsUnimodular P) (e : Fin m ≃ Fin n) : IsUnimodular (P.submatrix e e) := by
  have hmn : m = n := by simpa using Fintype.card_congr e
  subst hmn; rwa [isUnimodular_iff, det_submatrix_equiv_self]

/-- Permutation matrices obtained by permuting rows of the identity matrix are unimodular. -/
theorem isUnimodular_submatrix_one {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsUnimodular ((1 : Matrix (Fin n) (Fin n) ℤ).submatrix σ id) := by
  rw [isUnimodular_iff_isUnit_det, det_permute, det_one, mul_one]
  exact Units.isUnit _

/-- Two `n × n` integer matrices `A` and `A'` are *congruent over `ℤ`* if there exists an
`n × n` integer matrix `P` with `det P = 1 ∨ det P = -1` such that `Pᵀ * A * P = A'`. -/
def IsCongruentInt {n : ℕ} (A A' : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ P : Matrix (Fin n) (Fin n) ℤ, (P.det = 1 ∨ P.det = -1) ∧ Pᵀ * A * P = A'

theorem isCongruentInt_def {n : ℕ} (A A' : Matrix (Fin n) (Fin n) ℤ) :
    IsCongruentInt A A' =
      ∃ P : Matrix (Fin n) (Fin n) ℤ, (P.det = 1 ∨ P.det = -1) ∧ Pᵀ * A * P = A' := rfl

@[simp, grind =]
theorem isCongruentInt_iff {n : ℕ} {A A' : Matrix (Fin n) (Fin n) ℤ} :
    IsCongruentInt A A' ↔
      ∃ P : Matrix (Fin n) (Fin n) ℤ, (P.det = 1 ∨ P.det = -1) ∧ Pᵀ * A * P = A' := Iff.rfl

/-- Unfolding `IsCongruentInt` in terms of `IsUnimodular`. -/
theorem isCongruentInt_iff_isUnimodular {n : ℕ} {A A' : Matrix (Fin n) (Fin n) ℤ} :
    IsCongruentInt A A' ↔ ∃ P : Matrix (Fin n) (Fin n) ℤ, IsUnimodular P ∧ Pᵀ * A * P = A' :=
  Iff.rfl

/-- Reflexivity of unimodular congruence over `ℤ`. -/
@[refl]
theorem IsCongruentInt.refl {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : IsCongruentInt A A :=
  ⟨1, Or.inl det_one, by simp⟩

/-- Symmetry of unimodular congruence over `ℤ`. -/
@[symm]
theorem IsCongruentInt.symm {n : ℕ} {A A' : Matrix (Fin n) (Fin n) ℤ}
    (h : IsCongruentInt A A') : IsCongruentInt A' A := by
  obtain ⟨P, hP, rfl⟩ := h
  have hPu : IsUnimodular P := hP
  refine ⟨P⁻¹, hPu.inv, ?_⟩
  calc
    (P⁻¹)ᵀ * (Pᵀ * A * P) * P⁻¹ = (P * P⁻¹)ᵀ * A * (P * P⁻¹) := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = A := by simp [hPu.mul_inv]

/-- Transitivity of unimodular congruence over `ℤ`. -/
@[trans]
theorem IsCongruentInt.trans {n : ℕ} {A₁ A₂ A₃ : Matrix (Fin n) (Fin n) ℤ}
    (h₁ : IsCongruentInt A₁ A₂) (h₂ : IsCongruentInt A₂ A₃) : IsCongruentInt A₁ A₃ := by
  obtain ⟨P₁, hP₁, rfl⟩ := h₁
  obtain ⟨P₂, hP₂, rfl⟩ := h₂
  have hP₁u : IsUnimodular P₁ := hP₁
  exact ⟨P₁ * P₂, hP₁u.mul hP₂, by simp [Matrix.transpose_mul, Matrix.mul_assoc]⟩

/-- `IsCongruentInt` is an equivalence relation on `n × n` integer matrices. -/
theorem equivalence_isCongruentInt (n : ℕ) : Equivalence (@IsCongruentInt n) :=
  ⟨IsCongruentInt.refl, IsCongruentInt.symm, IsCongruentInt.trans⟩

/-- Unimodular congruence over `ℤ` preserves the integer determinant. -/
theorem IsCongruentInt.det_eq {n : ℕ} {A A' : Matrix (Fin n) (Fin n) ℤ}
    (h : IsCongruentInt A A') : A.det = A'.det := by
  obtain ⟨P, hP, rfl⟩ := h
  have hPu : IsUnimodular P := hP
  calc
    A.det = (P.det * P.det) * A.det := by rw [hPu.det_mul_self, one_mul]
    _ = (Pᵀ * A * P).det := by simp [det_mul, det_transpose]; ring

/-- Unimodular congruence over `ℤ` preserves even-diagonal symmetry. -/
theorem IsCongruentInt.isEvenDiagSymm_iff {n : ℕ} {A A' : Matrix (Fin n) (Fin n) ℤ}
    (h : IsCongruentInt A A') : IsEvenDiagSymm A ↔ IsEvenDiagSymm A' := by
  refine ⟨fun hA ↦ ?_, fun hA' ↦ ?_⟩
  · obtain ⟨P, _, rfl⟩ := h; exact hA.congr P
  · obtain ⟨P, _, rfl⟩ := h.symm; exact hA'.congr P

/-- Entrywise reduction modulo `4` of an `m × n` integer matrix. -/
def mod4Map {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin n) (ZMod 4) :=
  A.map (Int.cast : ℤ → ZMod 4)

/-- Entrywise reduction modulo `2` of an `m × n` integer matrix. -/
def mod2Map {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin n) (ZMod 2) :=
  A.map (Int.cast : ℤ → ZMod 2)

theorem mod4Map_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    mod4Map A = A.map (Int.cast : ℤ → ZMod 4) := rfl

theorem mod2Map_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    mod2Map A = A.map (Int.cast : ℤ → ZMod 2) := rfl

private theorem mod4Map_eq_mapMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    mod4Map A = (Int.castRingHom (ZMod 4)).mapMatrix A := rfl

private theorem mod2Map_eq_mapMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    mod2Map A = (Int.castRingHom (ZMod 2)).mapMatrix A := rfl

@[simp, grind =]
theorem mod4Map_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (i : Fin m) (j : Fin n) :
    mod4Map A i j = (A i j : ZMod 4) := rfl

@[simp, grind =]
theorem mod2Map_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (i : Fin m) (j : Fin n) :
    mod2Map A i j = (A i j : ZMod 2) := rfl

@[simp]
theorem mod4Map_zero (m n : ℕ) : mod4Map (0 : Matrix (Fin m) (Fin n) ℤ) = 0 := by ext; simp

@[simp]
theorem mod2Map_zero (m n : ℕ) : mod2Map (0 : Matrix (Fin m) (Fin n) ℤ) = 0 := by ext; simp

@[simp]
theorem mod4Map_one (n : ℕ) : mod4Map (1 : Matrix (Fin n) (Fin n) ℤ) = 1 :=
  map_one (Int.castRingHom (ZMod 4)).mapMatrix

@[simp]
theorem mod2Map_one (n : ℕ) : mod2Map (1 : Matrix (Fin n) (Fin n) ℤ) = 1 :=
  map_one (Int.castRingHom (ZMod 2)).mapMatrix

@[simp]
theorem mod4Map_add {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) :
    mod4Map (A + B) = mod4Map A + mod4Map B := by ext; simp

@[simp]
theorem mod2Map_add {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) :
    mod2Map (A + B) = mod2Map A + mod2Map B := by ext; simp

@[simp]
theorem mod4Map_sub {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) :
    mod4Map (A - B) = mod4Map A - mod4Map B := by ext; simp

@[simp]
theorem mod2Map_sub {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) :
    mod2Map (A - B) = mod2Map A - mod2Map B := by ext; simp

@[simp]
theorem mod4Map_neg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    mod4Map (-A) = -mod4Map A := by ext; simp

@[simp]
theorem mod2Map_neg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    mod2Map (-A) = -mod2Map A := by ext; simp

@[simp]
theorem mod4Map_mul {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℤ) (B : Matrix (Fin m) (Fin n) ℤ) :
    mod4Map (A * B) = mod4Map A * mod4Map B := by ext i j; simp [Matrix.mul_apply]

@[simp]
theorem mod2Map_mul {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℤ) (B : Matrix (Fin m) (Fin n) ℤ) :
    mod2Map (A * B) = mod2Map A * mod2Map B := by ext i j; simp [Matrix.mul_apply]

@[simp]
theorem mod4Map_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    mod4Map Aᵀ = (mod4Map A)ᵀ := rfl

@[simp]
theorem mod2Map_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    mod2Map Aᵀ = (mod2Map A)ᵀ := rfl

@[simp]
theorem mod4Map_submatrix {m n m' n' : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (f : Fin m' → Fin m) (g : Fin n' → Fin n) :
    mod4Map (A.submatrix f g) = (mod4Map A).submatrix f g := rfl

@[simp]
theorem mod2Map_submatrix {m n m' n' : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (f : Fin m' → Fin m) (g : Fin n' → Fin n) :
    mod2Map (A.submatrix f g) = (mod2Map A).submatrix f g := rfl

@[simp]
theorem det_mod4Map {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    (mod4Map A).det = (A.det : ZMod 4) := by
  rw [mod4Map_eq_mapMatrix, ← RingHom.map_det]; rfl

@[simp]
theorem det_mod2Map {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    (mod2Map A).det = (A.det : ZMod 2) := by
  rw [mod2Map_eq_mapMatrix, ← RingHom.map_det]; rfl

/-- Equality modulo `4` implies equality modulo `2`. -/
theorem mod2Map_eq_of_mod4Map_eq {m n : ℕ} {A A' : Matrix (Fin m) (Fin n) ℤ}
    (h : mod4Map A = mod4Map A') : mod2Map A = mod2Map A' := by
  ext i j
  have hij : (A i j : ZMod 4) = (A' i j : ZMod 4) := by
    simpa only [mod4Map_apply] using congr_fun (congr_fun h i) j
  simpa using congr_arg (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) hij

/-- Two `n × n` integer matrices `A` and `A'` are *congruent modulo `4`* if there exists an
`n × n` integer matrix `P` with `det P = 1 ∨ det P = -1` such that
`mod4Map (Pᵀ * A * P) = mod4Map A'`. -/
def IsMod4Congruent {n : ℕ} (A A' : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ P : Matrix (Fin n) (Fin n) ℤ, (P.det = 1 ∨ P.det = -1) ∧ mod4Map (Pᵀ * A * P) = mod4Map A'

theorem isMod4Congruent_def {n : ℕ} (A A' : Matrix (Fin n) (Fin n) ℤ) :
    IsMod4Congruent A A' =
      ∃ P : Matrix (Fin n) (Fin n) ℤ,
        (P.det = 1 ∨ P.det = -1) ∧ mod4Map (Pᵀ * A * P) = mod4Map A' := rfl

@[simp, grind =]
theorem isMod4Congruent_iff {n : ℕ} {A A' : Matrix (Fin n) (Fin n) ℤ} :
    IsMod4Congruent A A' ↔
      ∃ P : Matrix (Fin n) (Fin n) ℤ,
        (P.det = 1 ∨ P.det = -1) ∧ mod4Map (Pᵀ * A * P) = mod4Map A' := Iff.rfl

/-- Unfolding `IsMod4Congruent` in terms of `IsUnimodular`. -/
theorem isMod4Congruent_iff_isUnimodular {n : ℕ} {A A' : Matrix (Fin n) (Fin n) ℤ} :
    IsMod4Congruent A A' ↔
      ∃ P : Matrix (Fin n) (Fin n) ℤ, IsUnimodular P ∧ mod4Map (Pᵀ * A * P) = mod4Map A' :=
  Iff.rfl

/-- Two matrices that are entrywise equal modulo `4` are unimodularly congruent modulo `4`. -/
theorem IsMod4Congruent.of_mod4Map_eq {n : ℕ} {A A' : Matrix (Fin n) (Fin n) ℤ}
    (h : mod4Map A = mod4Map A') : IsMod4Congruent A A' :=
  ⟨1, Or.inl det_one, by simpa using h⟩

/-- Reflexivity of modulo-`4` unimodular congruence. -/
@[refl]
theorem IsMod4Congruent.refl {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : IsMod4Congruent A A :=
  IsMod4Congruent.of_mod4Map_eq rfl

/-- Symmetry of modulo-`4` unimodular congruence. -/
@[symm]
theorem IsMod4Congruent.symm {n : ℕ} {A A' : Matrix (Fin n) (Fin n) ℤ}
    (h : IsMod4Congruent A A') : IsMod4Congruent A' A := by
  obtain ⟨P, hP, hcong⟩ := h
  have hPu : IsUnimodular P := hP
  refine ⟨P⁻¹, hPu.inv, ?_⟩
  calc
    mod4Map ((P⁻¹)ᵀ * A' * P⁻¹)
        = (mod4Map P⁻¹)ᵀ * mod4Map A' * mod4Map P⁻¹ := by simp
    _ = (mod4Map P⁻¹)ᵀ * mod4Map (Pᵀ * A * P) * mod4Map P⁻¹ := by rw [← hcong]
    _ = (mod4Map (P * P⁻¹))ᵀ * mod4Map A * mod4Map (P * P⁻¹) := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = mod4Map A := by simp [hPu.mul_inv]

/-- Transitivity of modulo-`4` unimodular congruence. -/
@[trans]
theorem IsMod4Congruent.trans {n : ℕ} {A₁ A₂ A₃ : Matrix (Fin n) (Fin n) ℤ}
    (h₁ : IsMod4Congruent A₁ A₂) (h₂ : IsMod4Congruent A₂ A₃) : IsMod4Congruent A₁ A₃ := by
  obtain ⟨P₁, hP₁, hcong₁⟩ := h₁
  obtain ⟨P₂, hP₂, hcong₂⟩ := h₂
  have hP₁u : IsUnimodular P₁ := hP₁
  refine ⟨P₁ * P₂, hP₁u.mul hP₂, ?_⟩
  calc
    mod4Map ((P₁ * P₂)ᵀ * A₁ * (P₁ * P₂))
        = (mod4Map P₂)ᵀ * mod4Map (P₁ᵀ * A₁ * P₁) * mod4Map P₂ := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (mod4Map P₂)ᵀ * mod4Map A₂ * mod4Map P₂ := by rw [hcong₁]
    _ = mod4Map A₃ := by simpa using hcong₂

/-- `IsMod4Congruent` is an equivalence relation on `n × n` integer matrices. -/
theorem equivalence_isMod4Congruent (n : ℕ) : Equivalence (@IsMod4Congruent n) :=
  ⟨IsMod4Congruent.refl, IsMod4Congruent.symm, IsMod4Congruent.trans⟩

/-- Unimodular congruence over `ℤ` implies modulo-`4` unimodular congruence. -/
theorem IsCongruentInt.isMod4Congruent {n : ℕ} {A A' : Matrix (Fin n) (Fin n) ℤ}
    (h : IsCongruentInt A A') : IsMod4Congruent A A' := by
  obtain ⟨P, hP, rfl⟩ := h; exact ⟨P, hP, rfl⟩

/-- Modulo-`4` unimodular congruence preserves the determinant modulo `4`. -/
theorem IsMod4Congruent.det_mod4_eq {n : ℕ} {A A' : Matrix (Fin n) (Fin n) ℤ}
    (h : IsMod4Congruent A A') : (A.det : ZMod 4) = (A'.det : ZMod 4) := by
  obtain ⟨P, hP, hcong⟩ := h
  have hPu : IsUnimodular P := hP
  have hdet := congr_arg Matrix.det hcong
  rw [det_mod4Map, det_mod4Map, det_mul, det_mul, det_transpose] at hdet
  have hsq : ((P.det : ZMod 4) * (P.det : ZMod 4)) = 1 := by
    rw [← Int.cast_mul, hPu.det_mul_self, Int.cast_one]
  calc
    (A.det : ZMod 4) = ((P.det : ZMod 4) * (P.det : ZMod 4)) * (A.det : ZMod 4) := by
      rw [hsq, one_mul]
    _ = ((P.det * A.det * P.det : ℤ) : ZMod 4) := by push_cast; ring
    _ = (A'.det : ZMod 4) := hdet

end Congruence

/-! ### 2. Block Diagonal Assembly and Modulo-4 Normal Forms -/

section NormalForms

/-- Block diagonal join `diag(M₁, M₂)` of an `m × m` matrix `M₁` and an `n × n` matrix `M₂`,
reindexed along `finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m + n)`. -/
def diagJoin {m n : ℕ} {R : Type*} [Zero R]
    (M₁ : Matrix (Fin m) (Fin m) R) (M₂ : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (m + n)) (Fin (m + n)) R :=
  (Matrix.fromBlocks M₁ 0 0 M₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

theorem diagJoin_def {m n : ℕ} {R : Type*} [Zero R]
    (M₁ : Matrix (Fin m) (Fin m) R) (M₂ : Matrix (Fin n) (Fin n) R) :
    diagJoin M₁ M₂ =
      (Matrix.fromBlocks M₁ 0 0 M₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := rfl

theorem diagJoin_apply {m n : ℕ} {R : Type*} [Zero R]
    (M₁ : Matrix (Fin m) (Fin m) R) (M₂ : Matrix (Fin n) (Fin n) R)
    (i j : Fin (m + n)) :
    diagJoin M₁ M₂ i j =
      Matrix.fromBlocks M₁ 0 0 M₂ (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) := rfl

@[simp, grind =]
theorem diagJoin_apply_castAdd_castAdd {m n : ℕ} {R : Type*} [Zero R]
    (M₁ : Matrix (Fin m) (Fin m) R) (M₂ : Matrix (Fin n) (Fin n) R) (i j : Fin m) :
    diagJoin M₁ M₂ (Fin.castAdd n i) (Fin.castAdd n j) = M₁ i j := by simp [diagJoin_def]

@[simp, grind =]
theorem diagJoin_apply_castAdd_natAdd {m n : ℕ} {R : Type*} [Zero R]
    (M₁ : Matrix (Fin m) (Fin m) R) (M₂ : Matrix (Fin n) (Fin n) R) (i : Fin m) (j : Fin n) :
    diagJoin M₁ M₂ (Fin.castAdd n i) (Fin.natAdd m j) = 0 := by simp [diagJoin_def]

@[simp, grind =]
theorem diagJoin_apply_natAdd_castAdd {m n : ℕ} {R : Type*} [Zero R]
    (M₁ : Matrix (Fin m) (Fin m) R) (M₂ : Matrix (Fin n) (Fin n) R) (i : Fin n) (j : Fin m) :
    diagJoin M₁ M₂ (Fin.natAdd m i) (Fin.castAdd n j) = 0 := by simp [diagJoin_def]

@[simp, grind =]
theorem diagJoin_apply_natAdd_natAdd {m n : ℕ} {R : Type*} [Zero R]
    (M₁ : Matrix (Fin m) (Fin m) R) (M₂ : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    diagJoin M₁ M₂ (Fin.natAdd m i) (Fin.natAdd m j) = M₂ i j := by simp [diagJoin_def]

@[simp]
theorem diagJoin_zero_zero {m n : ℕ} {R : Type*} [Zero R] :
    diagJoin (0 : Matrix (Fin m) (Fin m) R) (0 : Matrix (Fin n) (Fin n) R) = 0 := by
  ext i j
  rcases finSumFinEquiv.surjective i with ⟨s, rfl⟩
  rcases finSumFinEquiv.surjective j with ⟨t, rfl⟩
  cases s <;> cases t <;> simp

@[simp]
theorem diagJoin_one_one {m n : ℕ} {R : Type*} [Zero R] [One R] :
    diagJoin (1 : Matrix (Fin m) (Fin m) R) (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  simp [diagJoin_def]

@[simp]
theorem transpose_diagJoin {m n : ℕ} {R : Type*} [Zero R]
    (M₁ : Matrix (Fin m) (Fin m) R) (M₂ : Matrix (Fin n) (Fin n) R) :
    (diagJoin M₁ M₂)ᵀ = diagJoin M₁ᵀ M₂ᵀ := by
  simp [diagJoin_def, fromBlocks_transpose]

/-- Entrywise map of `diagJoin` under a zero-preserving function. -/
theorem map_diagJoin {m n : ℕ} {R S : Type*} [Zero R] [Zero S]
    (M₁ : Matrix (Fin m) (Fin m) R) (M₂ : Matrix (Fin n) (Fin n) R)
    (f : R → S) (hf : f 0 = 0) :
    (diagJoin M₁ M₂).map f = diagJoin (M₁.map f) (M₂.map f) := by
  ext i j
  rcases finSumFinEquiv.surjective i with ⟨s, rfl⟩
  rcases finSumFinEquiv.surjective j with ⟨t, rfl⟩
  cases s <;> cases t <;> simp [diagJoin_def, hf]

@[simp]
theorem mod4Map_diagJoin {m n : ℕ}
    (M₁ : Matrix (Fin m) (Fin m) ℤ) (M₂ : Matrix (Fin n) (Fin n) ℤ) :
    mod4Map (diagJoin M₁ M₂) = diagJoin (mod4Map M₁) (mod4Map M₂) :=
  map_diagJoin M₁ M₂ _ Int.cast_zero

@[simp]
theorem mod2Map_diagJoin {m n : ℕ}
    (M₁ : Matrix (Fin m) (Fin m) ℤ) (M₂ : Matrix (Fin n) (Fin n) ℤ) :
    mod2Map (diagJoin M₁ M₂) = diagJoin (mod2Map M₁) (mod2Map M₂) :=
  map_diagJoin M₁ M₂ _ Int.cast_zero

@[simp]
theorem mul_diagJoin {m n : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (M₁ N₁ : Matrix (Fin m) (Fin m) R) (M₂ N₂ : Matrix (Fin n) (Fin n) R) :
    diagJoin M₁ M₂ * diagJoin N₁ N₂ = diagJoin (M₁ * N₁) (M₂ * N₂) := by
  simp [diagJoin_def, submatrix_mul_equiv, fromBlocks_multiply]

/-- Blockwise congruence identity for `diagJoin`. -/
theorem congr_diagJoin {m n : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (P₁ M₁ : Matrix (Fin m) (Fin m) R) (P₂ M₂ : Matrix (Fin n) (Fin n) R) :
    (diagJoin P₁ P₂)ᵀ * diagJoin M₁ M₂ * diagJoin P₁ P₂ =
      diagJoin (P₁ᵀ * M₁ * P₁) (P₂ᵀ * M₂ * P₂) := by
  rw [transpose_diagJoin, mul_diagJoin, mul_diagJoin]

@[simp]
theorem det_diagJoin {m n : ℕ} {R : Type*} [CommRing R]
    (M₁ : Matrix (Fin m) (Fin m) R) (M₂ : Matrix (Fin n) (Fin n) R) :
    (diagJoin M₁ M₂).det = M₁.det * M₂.det := by
  rw [diagJoin_def, det_submatrix_equiv_self, det_fromBlocks_zero₂₁]

/-- Associativity of `diagJoin` up to `finCongr (Nat.add_assoc _ _ _)`. -/
theorem diagJoin_assoc {m₁ m₂ m₃ : ℕ} {R : Type*} [Zero R]
    (M₁ : Matrix (Fin m₁) (Fin m₁) R) (M₂ : Matrix (Fin m₂) (Fin m₂) R)
    (M₃ : Matrix (Fin m₃) (Fin m₃) R) :
    diagJoin (diagJoin M₁ M₂) M₃ =
      (diagJoin M₁ (diagJoin M₂ M₃)).submatrix
        (finCongr (Nat.add_assoc m₁ m₂ m₃)) (finCongr (Nat.add_assoc m₁ m₂ m₃)) := by
  have hL : ∀ i : Fin m₁, finCongr (Nat.add_assoc m₁ m₂ m₃)
      (Fin.castAdd m₃ (Fin.castAdd m₂ i)) = Fin.castAdd (m₂ + m₃) i := fun i ↦ by ext; rfl
  have hM : ∀ i : Fin m₂, finCongr (Nat.add_assoc m₁ m₂ m₃)
      (Fin.castAdd m₃ (Fin.natAdd m₁ i)) = Fin.natAdd m₁ (Fin.castAdd m₃ i) :=
    fun i ↦ by ext; rfl
  have hR : ∀ i : Fin m₃, finCongr (Nat.add_assoc m₁ m₂ m₃) (Fin.natAdd (m₁ + m₂) i) =
      Fin.natAdd m₁ (Fin.natAdd m₂ i) := fun i ↦ by ext; simp [Nat.add_assoc]
  ext i j
  rcases finSumFinEquiv.surjective i with ⟨s, rfl⟩
  rcases finSumFinEquiv.surjective j with ⟨t, rfl⟩
  rcases s with s₁ | s₃ <;> rcases t with t₁ | t₃
  · rcases finSumFinEquiv.surjective s₁ with ⟨s₁₂, rfl⟩
    rcases finSumFinEquiv.surjective t₁ with ⟨t₁₂, rfl⟩
    rcases s₁₂ with i₁ | i₂ <;> rcases t₁₂ with j₁ | j₂ <;>
      simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, hL, hM]
  · rcases finSumFinEquiv.surjective s₁ with ⟨s₁₂, rfl⟩
    rcases s₁₂ with i₁ | i₂ <;>
      simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, hL, hM, hR]
  · rcases finSumFinEquiv.surjective t₁ with ⟨t₁₂, rfl⟩
    rcases t₁₂ with j₁ | j₂ <;>
      simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, hL, hM, hR]
  · simp [finSumFinEquiv_apply_right, hR]

/-- `diagJoin` preserves even-diagonal symmetry. -/
theorem IsEvenDiagSymm.diagJoin {m n : ℕ}
    {A₁ : Matrix (Fin m) (Fin m) ℤ} {A₂ : Matrix (Fin n) (Fin n) ℤ}
    (h₁ : IsEvenDiagSymm A₁) (h₂ : IsEvenDiagSymm A₂) :
    IsEvenDiagSymm (Papers.arxiv_2403_10626.diagJoin A₁ A₂) := by
  refine ⟨by rw [IsSymm, transpose_diagJoin, h₁.1.eq, h₂.1.eq], fun i ↦ ?_⟩
  rcases finSumFinEquiv.surjective i with ⟨s, rfl⟩
  cases s with
  | inl i₁ => simpa [diagJoin_def] using h₁.2 i₁
  | inr i₂ => simpa [diagJoin_def] using h₂.2 i₂

/-- `diagJoin` preserves unimodularity. -/
theorem IsUnimodular.diagJoin {m n : ℕ}
    {P₁ : Matrix (Fin m) (Fin m) ℤ} {P₂ : Matrix (Fin n) (Fin n) ℤ}
    (h₁ : IsUnimodular P₁) (h₂ : IsUnimodular P₂) :
    IsUnimodular (Papers.arxiv_2403_10626.diagJoin P₁ P₂) := by
  rw [isUnimodular_iff_isUnit_det, det_diagJoin]
  exact h₁.isUnit_det.mul h₂.isUnit_det

/-- `diagJoin` respects unimodular congruence over `ℤ`. -/
theorem IsCongruentInt.diagJoin {m n : ℕ}
    {A₁ A₁' : Matrix (Fin m) (Fin m) ℤ} {A₂ A₂' : Matrix (Fin n) (Fin n) ℤ}
    (h₁ : IsCongruentInt A₁ A₁') (h₂ : IsCongruentInt A₂ A₂') :
    IsCongruentInt (Papers.arxiv_2403_10626.diagJoin A₁ A₂)
      (Papers.arxiv_2403_10626.diagJoin A₁' A₂') := by
  obtain ⟨P₁, hP₁, rfl⟩ := h₁
  obtain ⟨P₂, hP₂, rfl⟩ := h₂
  have hP₁u : IsUnimodular P₁ := hP₁
  exact ⟨Papers.arxiv_2403_10626.diagJoin P₁ P₂, hP₁u.diagJoin hP₂,
    congr_diagJoin P₁ A₁ P₂ A₂⟩

/-- `diagJoin` respects modulo-`4` unimodular congruence. -/
theorem IsMod4Congruent.diagJoin {m n : ℕ}
    {A₁ A₁' : Matrix (Fin m) (Fin m) ℤ} {A₂ A₂' : Matrix (Fin n) (Fin n) ℤ}
    (h₁ : IsMod4Congruent A₁ A₁') (h₂ : IsMod4Congruent A₂ A₂') :
    IsMod4Congruent (Papers.arxiv_2403_10626.diagJoin A₁ A₂)
      (Papers.arxiv_2403_10626.diagJoin A₁' A₂') := by
  obtain ⟨P₁, hP₁, hc₁⟩ := h₁
  obtain ⟨P₂, hP₂, hc₂⟩ := h₂
  have hP₁u : IsUnimodular P₁ := hP₁
  refine ⟨Papers.arxiv_2403_10626.diagJoin P₁ P₂, hP₁u.diagJoin hP₂, ?_⟩
  rw [congr_diagJoin, mod4Map_diagJoin, mod4Map_diagJoin, hc₁, hc₂]

/-- The `2 × 2` symmetric integer block `[[2, 1], [1, 2]]` in the modulo-`4` normal form. -/
def block212Int : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j : Fin 2 ↦ if i = j then 2 else 1

/-- The `2 × 2` hyperbolic integer block `[[0, 1], [1, 0]]` in the modulo-`4` normal form. -/
def block010Int : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1

/-- The `2 × 2` scaled hyperbolic block `[[0, 2], [2, 0]]` in the modulo-`4` normal form. -/
def block020Int : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 2

theorem block212Int_def :
    block212Int = Matrix.of fun i j : Fin 2 ↦ if i = j then 2 else 1 := rfl

theorem block010Int_def :
    block010Int = Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1 := rfl

theorem block020Int_def :
    block020Int = Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 2 := rfl

@[simp, grind =]
theorem block212Int_apply (i j : Fin 2) : block212Int i j = if i = j then 2 else 1 := rfl

@[simp, grind =]
theorem block010Int_apply (i j : Fin 2) : block010Int i j = if i = j then 0 else 1 := rfl

@[simp, grind =]
theorem block020Int_apply (i j : Fin 2) : block020Int i j = if i = j then 0 else 2 := rfl

@[simp]
theorem transpose_block212Int : block212Intᵀ = block212Int := by ext i j; simp [eq_comm]

@[simp]
theorem transpose_block010Int : block010Intᵀ = block010Int := by ext i j; simp [eq_comm]

@[simp]
theorem transpose_block020Int : block020Intᵀ = block020Int := by ext i j; simp [eq_comm]

/-- `block212Int` is even-diagonal symmetric. -/
theorem isEvenDiagSymm_block212Int : IsEvenDiagSymm block212Int :=
  ⟨transpose_block212Int, fun _ ↦ by simp [even_two]⟩

/-- `block010Int` is even-diagonal symmetric. -/
theorem isEvenDiagSymm_block010Int : IsEvenDiagSymm block010Int :=
  ⟨transpose_block010Int, fun _ ↦ by simp [Even.zero]⟩

/-- `block020Int` is even-diagonal symmetric. -/
theorem isEvenDiagSymm_block020Int : IsEvenDiagSymm block020Int :=
  ⟨transpose_block020Int, fun _ ↦ by simp [Even.zero]⟩

@[simp]
theorem det_block212Int : block212Int.det = 3 := by simp [det_fin_two]

theorem det_block212Int_mod4 : (block212Int.det : ZMod 4) = -1 := by
  rw [det_block212Int]; decide

@[simp]
theorem det_block010Int : block010Int.det = -1 := by simp [det_fin_two]

theorem det_block010Int_mod4 : (block010Int.det : ZMod 4) = -1 := by
  rw [det_block010Int]; decide

@[simp]
theorem det_block020Int : block020Int.det = -4 := by simp [det_fin_two]

theorem det_block020Int_mod4 : (block020Int.det : ZMod 4) = 0 := by
  rw [det_block020Int]; decide

/-- Block-diagonal repetition of `k` copies of a `2 × 2` matrix `B`, placing the `i`-th copy on
consecutive indices `2 * i` and `2 * i + 1`. -/
def repeatBlock2 {R : Type*} [Zero R] :
    (k : ℕ) → Matrix (Fin 2) (Fin 2) R → Matrix (Fin (2 * k)) (Fin (2 * k)) R
  | 0, _ => 0
  | k + 1, B => diagJoin (repeatBlock2 k B) B

@[simp, grind =]
theorem repeatBlock2_zero {R : Type*} [Zero R] (B : Matrix (Fin 2) (Fin 2) R) :
    repeatBlock2 0 B = 0 := rfl

@[simp, grind =]
theorem repeatBlock2_succ {R : Type*} [Zero R] (k : ℕ) (B : Matrix (Fin 2) (Fin 2) R) :
    repeatBlock2 (k + 1) B = diagJoin (repeatBlock2 k B) B := rfl

/-- Consecutive pair index `2 * i + a` in `Fin (2 * k)` for `i : Fin k` and `a : Fin 2`. -/
def block2Idx {k : ℕ} (i : Fin k) (a : Fin 2) : Fin (2 * k) :=
  ⟨2 * i.val + a.val, by omega⟩

theorem block2Idx_def {k : ℕ} (i : Fin k) (a : Fin 2) :
    block2Idx i a = ⟨2 * i.val + a.val, by omega⟩ := rfl

@[simp, grind =]
theorem val_block2Idx {k : ℕ} (i : Fin k) (a : Fin 2) :
    (block2Idx i a).val = 2 * i.val + a.val := rfl

private theorem block2Idx_castSucc {k : ℕ} (i : Fin k) (a : Fin 2) :
    block2Idx i.castSucc a = Fin.castAdd 2 (block2Idx i a) := by
  ext; simp [Fin.val_castSucc]

private theorem block2Idx_last (k : ℕ) (a : Fin 2) :
    block2Idx (Fin.last k) a = Fin.natAdd (2 * k) a := by ext; simp

@[simp, grind =]
theorem repeatBlock2_block2Idx_same {R : Type*} [Zero R] {k : ℕ}
    (B : Matrix (Fin 2) (Fin 2) R) (i : Fin k) (a b : Fin 2) :
    repeatBlock2 k B (block2Idx i a) (block2Idx i b) = B a b := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    obtain ⟨i', rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i
    · rw [repeatBlock2_succ, block2Idx_castSucc, block2Idx_castSucc,
        diagJoin_apply_castAdd_castAdd, ih]
    · rw [repeatBlock2_succ, block2Idx_last, block2Idx_last, diagJoin_apply_natAdd_natAdd]

@[simp, grind =]
theorem repeatBlock2_block2Idx_of_ne {R : Type*} [Zero R] {k : ℕ}
    (B : Matrix (Fin 2) (Fin 2) R) {i j : Fin k} (hij : i ≠ j) (a b : Fin 2) :
    repeatBlock2 k B (block2Idx i a) (block2Idx j b) = 0 := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    obtain ⟨i', rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i <;>
      obtain ⟨j', rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last j
    · rw [repeatBlock2_succ, block2Idx_castSucc, block2Idx_castSucc,
        diagJoin_apply_castAdd_castAdd]
      exact ih fun h ↦ hij (congr_arg Fin.castSucc h)
    · rw [repeatBlock2_succ, block2Idx_castSucc, block2Idx_last, diagJoin_apply_castAdd_natAdd]
    · rw [repeatBlock2_succ, block2Idx_last, block2Idx_castSucc, diagJoin_apply_natAdd_castAdd]
    · exact absurd rfl hij

/-- Entrywise formula for `repeatBlock2` by quotient and remainder modulo `2`. -/
theorem repeatBlock2_apply {R : Type*} [Zero R] (k : ℕ) (B : Matrix (Fin 2) (Fin 2) R)
    (u v : Fin (2 * k)) :
    repeatBlock2 k B u v =
      if u.val / 2 = v.val / 2 then B ⟨u.val % 2, by omega⟩ ⟨v.val % 2, by omega⟩ else 0 := by
  let iu : Fin k := ⟨u.val / 2, by omega⟩
  let iv : Fin k := ⟨v.val / 2, by omega⟩
  let au : Fin 2 := ⟨u.val % 2, by omega⟩
  let av : Fin 2 := ⟨v.val % 2, by omega⟩
  have hu : u = block2Idx iu au := by ext; simp [iu, au]; omega
  have hv : v = block2Idx iv av := by ext; simp [iv, av]; omega
  split_ifs with h
  · have hi : iu = iv := Fin.ext h
    conv_lhs => rw [hu, hv, hi]
    exact repeatBlock2_block2Idx_same B iv au av
  · conv_lhs => rw [hu, hv]
    exact repeatBlock2_block2Idx_of_ne B (fun heq ↦ h (congr_arg Fin.val heq)) au av

@[simp]
theorem transpose_repeatBlock2 {R : Type*} [Zero R] (k : ℕ) (B : Matrix (Fin 2) (Fin 2) R) :
    (repeatBlock2 k B)ᵀ = repeatBlock2 k Bᵀ := by
  induction k with
  | zero => ext i; exact i.elim0
  | succ k ih => rw [repeatBlock2_succ, repeatBlock2_succ, transpose_diagJoin, ih]

/-- Entrywise map of `repeatBlock2` under a zero-preserving function. -/
theorem map_repeatBlock2 {R S : Type*} [Zero R] [Zero S] (k : ℕ)
    (B : Matrix (Fin 2) (Fin 2) R) (f : R → S) (hf : f 0 = 0) :
    (repeatBlock2 k B).map f = repeatBlock2 k (B.map f) := by
  induction k with
  | zero => ext i; exact i.elim0
  | succ k ih => rw [repeatBlock2_succ, repeatBlock2_succ, map_diagJoin _ _ f hf, ih]

@[simp]
theorem mod4Map_repeatBlock2 (k : ℕ) (B : Matrix (Fin 2) (Fin 2) ℤ) :
    mod4Map (repeatBlock2 k B) = repeatBlock2 k (mod4Map B) :=
  map_repeatBlock2 k B _ Int.cast_zero

@[simp]
theorem mod2Map_repeatBlock2 (k : ℕ) (B : Matrix (Fin 2) (Fin 2) ℤ) :
    mod2Map (repeatBlock2 k B) = repeatBlock2 k (mod2Map B) :=
  map_repeatBlock2 k B _ Int.cast_zero

@[simp]
theorem mul_repeatBlock2 {R : Type*} [NonUnitalNonAssocSemiring R] (k : ℕ)
    (A B : Matrix (Fin 2) (Fin 2) R) :
    repeatBlock2 k A * repeatBlock2 k B = repeatBlock2 k (A * B) := by
  induction k with
  | zero => ext i; exact i.elim0
  | succ k ih => rw [repeatBlock2_succ, repeatBlock2_succ, mul_diagJoin, ih, repeatBlock2_succ]

@[simp]
theorem det_repeatBlock2 {R : Type*} [CommRing R] (k : ℕ) (B : Matrix (Fin 2) (Fin 2) R) :
    (repeatBlock2 k B).det = B.det ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [repeatBlock2_succ, det_diagJoin, ih, pow_succ]

/-- `repeatBlock2` preserves even-diagonal symmetry. -/
theorem isEvenDiagSymm_repeatBlock2 (k : ℕ) {B : Matrix (Fin 2) (Fin 2) ℤ}
    (hB : IsEvenDiagSymm B) : IsEvenDiagSymm (repeatBlock2 k B) := by
  induction k with
  | zero => exact isEvenDiagSymm_zero 0
  | succ k ih => exact ih.diagJoin hB

/-- Diagonal matrix `diag(c, …, c)` of size `k × k` repeating the `1 × 1` scalar `c`. -/
def repeatBlock1 {R : Type*} [Zero R] (k : ℕ) (c : R) : Matrix (Fin k) (Fin k) R :=
  Matrix.diagonal fun _ ↦ c

theorem repeatBlock1_def {R : Type*} [Zero R] (k : ℕ) (c : R) :
    repeatBlock1 k c = Matrix.diagonal fun _ ↦ c := rfl

@[simp, grind =]
theorem repeatBlock1_apply {R : Type*} [Zero R] (k : ℕ) (c : R) (i j : Fin k) :
    repeatBlock1 k c i j = if i = j then c else 0 := Matrix.diagonal_apply _ i j

@[simp]
theorem transpose_repeatBlock1 {R : Type*} [Zero R] (k : ℕ) (c : R) :
    (repeatBlock1 k c)ᵀ = repeatBlock1 k c := Matrix.diagonal_transpose _

/-- Entrywise map of `repeatBlock1` under a zero-preserving function. -/
theorem map_repeatBlock1 {R S : Type*} [Zero R] [Zero S] (k : ℕ) (c : R)
    (f : R → S) (hf : f 0 = 0) :
    (repeatBlock1 k c).map f = repeatBlock1 k (f c) := Matrix.diagonal_map hf

@[simp]
theorem mod4Map_repeatBlock1 (k : ℕ) (c : ℤ) :
    mod4Map (repeatBlock1 k c) = repeatBlock1 k (c : ZMod 4) :=
  map_repeatBlock1 k c _ Int.cast_zero

@[simp]
theorem mod2Map_repeatBlock1 (k : ℕ) (c : ℤ) :
    mod2Map (repeatBlock1 k c) = repeatBlock1 k (c : ZMod 2) :=
  map_repeatBlock1 k c _ Int.cast_zero

@[simp]
theorem det_repeatBlock1 {R : Type*} [CommRing R] (k : ℕ) (c : R) :
    (repeatBlock1 k c).det = c ^ k := by simp [repeatBlock1_def]

/-- `repeatBlock1 k c` is even-diagonal symmetric whenever `c` is even. -/
theorem isEvenDiagSymm_repeatBlock1 (k : ℕ) {c : ℤ} (hc : Even c) :
    IsEvenDiagSymm (repeatBlock1 k c) :=
  ⟨transpose_repeatBlock1 k c, fun _ ↦ by simpa using hc⟩

/-- Block-diagonal joining of two `repeatBlock1` matrices with the same scalar `c`. -/
theorem diagJoin_repeatBlock1 {R : Type*} [Zero R] (k₁ k₂ : ℕ) (c : R) :
    diagJoin (repeatBlock1 k₁ c) (repeatBlock1 k₂ c) = repeatBlock1 (k₁ + k₂) c := by
  ext i j
  rcases finSumFinEquiv.surjective i with ⟨s, rfl⟩
  rcases finSumFinEquiv.surjective j with ⟨t, rfl⟩
  cases s with
  | inl i₁ =>
    cases t with
    | inl j₁ => simp [finSumFinEquiv_apply_left]
    | inr j₂ =>
      have hne : Fin.castAdd k₂ i₁ ≠ Fin.natAdd k₁ j₂ := fun h ↦ by
        have := congr_arg Fin.val h; simp at this; omega
      simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, hne]
  | inr i₂ =>
    cases t with
    | inl j₁ =>
      have hne : Fin.natAdd k₁ i₂ ≠ Fin.castAdd k₂ j₁ := fun h ↦ by
        have := congr_arg Fin.val h; simp at this; omega
      simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, hne]
    | inr j₂ => simp [finSumFinEquiv_apply_right]

/-- Integer representative of the modulo-`4` normal form with block multiplicities
`(r, s, t, p, m)`. -/
def mod4NormalFormInt (r s t p m : ℕ) :
    Matrix (Fin (2 * r + 2 * s + 2 * t + p + m))
      (Fin (2 * r + 2 * s + 2 * t + p + m)) ℤ :=
  diagJoin
    (diagJoin
      (diagJoin
        (diagJoin (repeatBlock2 r block212Int) (repeatBlock2 s block010Int))
        (repeatBlock2 t block020Int))
      (repeatBlock1 p 2))
    (repeatBlock1 m 0)

theorem mod4NormalFormInt_def (r s t p m : ℕ) :
    mod4NormalFormInt r s t p m =
      diagJoin
        (diagJoin
          (diagJoin
            (diagJoin (repeatBlock2 r block212Int) (repeatBlock2 s block010Int))
            (repeatBlock2 t block020Int))
          (repeatBlock1 p 2))
        (repeatBlock1 m 0) := rfl

/-- Modulo-`4` normal form matrix over `ZMod 4` with block multiplicities `(r, s, t, p, m)`. -/
def mod4NormalForm (r s t p m : ℕ) :
    Matrix (Fin (2 * r + 2 * s + 2 * t + p + m))
      (Fin (2 * r + 2 * s + 2 * t + p + m)) (ZMod 4) :=
  mod4Map (mod4NormalFormInt r s t p m)

theorem mod4NormalForm_def (r s t p m : ℕ) :
    mod4NormalForm r s t p m = mod4Map (mod4NormalFormInt r s t p m) := rfl

/-- Every integer normal-form matrix `mod4NormalFormInt r s t p m` is even-diagonal symmetric. -/
theorem isEvenDiagSymm_mod4NormalFormInt (r s t p m : ℕ) :
    IsEvenDiagSymm (mod4NormalFormInt r s t p m) :=
  ((((isEvenDiagSymm_repeatBlock2 r isEvenDiagSymm_block212Int).diagJoin
        (isEvenDiagSymm_repeatBlock2 s isEvenDiagSymm_block010Int)).diagJoin
      (isEvenDiagSymm_repeatBlock2 t isEvenDiagSymm_block020Int)).diagJoin
    (isEvenDiagSymm_repeatBlock1 p even_two)).diagJoin
    (isEvenDiagSymm_repeatBlock1 m Even.zero)

/-- Determinant of the modulo-`4` normal form in `ZMod 4`. -/
theorem det_mod4NormalForm (r s t p m : ℕ) :
    (mod4NormalForm r s t p m).det =
      (-1 : ZMod 4) ^ (r + s) * (2 : ZMod 4) ^ p * (0 : ZMod 4) ^ (2 * t + m) := by
  rw [mod4NormalForm_def, det_mod4Map, mod4NormalFormInt_def]
  simp only [det_diagJoin, det_repeatBlock2, det_repeatBlock1, det_block212Int,
    det_block010Int, det_block020Int]
  push_cast
  have h3 : (3 : ZMod 4) = -1 := by decide
  have h4 : (-4 : ZMod 4) = (0 : ZMod 4) ^ 2 := by decide
  rw [h3, h4, ← pow_add (-1 : ZMod 4) r s, ← pow_mul (0 : ZMod 4) 2 t]
  have hcomm :
      (-1 : ZMod 4) ^ (r + s) * (0 : ZMod 4) ^ (2 * t) * (2 : ZMod 4) ^ p * (0 : ZMod 4) ^ m =
        (-1 : ZMod 4) ^ (r + s) * (2 : ZMod 4) ^ p *
          ((0 : ZMod 4) ^ (2 * t) * (0 : ZMod 4) ^ m) := by ring
  rw [hcomm, ← pow_add]

/-- An `n × n` integer matrix `A` is *in modulo-`4` normal form* `(r, s, t, p, m)` if its size
matches `2 * r + 2 * s + 2 * t + p + m = n` and `mod4Map A` equals `mod4NormalForm r s t p m`. -/
def IsNormalFormMod4 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (r s t p m : ℕ) : Prop :=
  ∃ h : 2 * r + 2 * s + 2 * t + p + m = n,
    mod4Map A = (mod4NormalForm r s t p m).submatrix (finCongr h.symm) (finCongr h.symm)

theorem isNormalFormMod4_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (r s t p m : ℕ) :
    IsNormalFormMod4 A r s t p m =
      ∃ h : 2 * r + 2 * s + 2 * t + p + m = n,
        mod4Map A = (mod4NormalForm r s t p m).submatrix (finCongr h.symm) (finCongr h.symm) :=
  rfl

@[simp, grind =]
theorem isNormalFormMod4_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {r s t p m : ℕ} :
    IsNormalFormMod4 A r s t p m ↔
      ∃ h : 2 * r + 2 * s + 2 * t + p + m = n,
        mod4Map A = (mod4NormalForm r s t p m).submatrix (finCongr h.symm) (finCongr h.symm) :=
  Iff.rfl

/-- `mod4NormalFormInt r s t p m` is in modulo-`4` normal form `(r, s, t, p, m)`. -/
theorem isNormalFormMod4_mod4NormalFormInt (r s t p m : ℕ) :
    IsNormalFormMod4 (mod4NormalFormInt r s t p m) r s t p m :=
  ⟨rfl, by simp [mod4NormalForm_def]⟩

/-- Size identity extracted from `IsNormalFormMod4`. -/
theorem IsNormalFormMod4.size_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {r s t p m : ℕ}
    (h : IsNormalFormMod4 A r s t p m) : 2 * r + 2 * s + 2 * t + p + m = n := h.choose

/-- Transfer `IsNormalFormMod4` across `mod4Map` equality. -/
theorem IsNormalFormMod4.of_mod4Map_eq {n : ℕ} {A A' : Matrix (Fin n) (Fin n) ℤ}
    {r s t p m : ℕ} (h : IsNormalFormMod4 A r s t p m) (heq : mod4Map A = mod4Map A') :
    IsNormalFormMod4 A' r s t p m := by
  obtain ⟨hn, hA⟩ := h; exact ⟨hn, heq.symm.trans hA⟩

/-- An `n × n` integer matrix `A` *has modulo-`4` normal form* `(r, s, t, p, m)` if there exists a
unimodular matrix `P` such that `Pᵀ * A * P` is in modulo-`4` normal form `(r, s, t, p, m)`. -/
def HasNormalFormMod4 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (r s t p m : ℕ) : Prop :=
  ∃ P : Matrix (Fin n) (Fin n) ℤ,
    (P.det = 1 ∨ P.det = -1) ∧ IsNormalFormMod4 (Pᵀ * A * P) r s t p m

theorem hasNormalFormMod4_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (r s t p m : ℕ) :
    HasNormalFormMod4 A r s t p m = ∃ P : Matrix (Fin n) (Fin n) ℤ,
      (P.det = 1 ∨ P.det = -1) ∧ IsNormalFormMod4 (Pᵀ * A * P) r s t p m := rfl

@[simp, grind =]
theorem hasNormalFormMod4_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {r s t p m : ℕ} :
    HasNormalFormMod4 A r s t p m ↔ ∃ P : Matrix (Fin n) (Fin n) ℤ,
      (P.det = 1 ∨ P.det = -1) ∧ IsNormalFormMod4 (Pᵀ * A * P) r s t p m := Iff.rfl

/-- Characterization of `HasNormalFormMod4` via `IsMod4Congruent` to `mod4NormalFormInt`. -/
theorem hasNormalFormMod4_iff_isMod4Congruent {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {r s t p m : ℕ} :
    HasNormalFormMod4 A r s t p m ↔
      ∃ h : 2 * r + 2 * s + 2 * t + p + m = n,
        IsMod4Congruent A
          ((mod4NormalFormInt r s t p m).submatrix (finCongr h.symm) (finCongr h.symm)) := by
  constructor
  · rintro ⟨P, hP, hn, hmap⟩
    exact ⟨hn, P, hP, by simpa [mod4NormalForm_def] using hmap⟩
  · rintro ⟨hn, P, hP, hmap⟩
    exact ⟨P, hP, hn, by simpa [mod4NormalForm_def] using hmap⟩

/-- Every matrix already in modulo-`4` normal form satisfies `HasNormalFormMod4`. -/
theorem IsNormalFormMod4.hasNormalFormMod4 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {r s t p m : ℕ} (h : IsNormalFormMod4 A r s t p m) : HasNormalFormMod4 A r s t p m :=
  ⟨1, Or.inl det_one, by simpa using h⟩

/-- Size identity extracted from `HasNormalFormMod4`. -/
theorem HasNormalFormMod4.size_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {r s t p m : ℕ}
    (h : HasNormalFormMod4 A r s t p m) : 2 * r + 2 * s + 2 * t + p + m = n := by
  obtain ⟨_, _, hn, _⟩ := h; exact hn

/-- Modulo-`4` unimodular congruence preserves `HasNormalFormMod4`. -/
theorem IsMod4Congruent.hasNormalFormMod4_iff {n : ℕ} {A A' : Matrix (Fin n) (Fin n) ℤ}
    {r s t p m : ℕ} (h : IsMod4Congruent A A') :
    HasNormalFormMod4 A r s t p m ↔ HasNormalFormMod4 A' r s t p m := by
  simp only [hasNormalFormMod4_iff_isMod4Congruent]
  exact exists_congr fun _ ↦ ⟨fun hA ↦ h.symm.trans hA, fun hA' ↦ h.trans hA'⟩

/-- Integer unimodular congruence preserves `HasNormalFormMod4`. -/
theorem IsCongruentInt.hasNormalFormMod4_iff {n : ℕ} {A A' : Matrix (Fin n) (Fin n) ℤ}
    {r s t p m : ℕ} (h : IsCongruentInt A A') :
    HasNormalFormMod4 A r s t p m ↔ HasNormalFormMod4 A' r s t p m :=
  h.isMod4Congruent.hasNormalFormMod4_iff

/-- Determinant modulo `4` of any matrix admitting modulo-`4` normal form `(r, s, t, p, m)`. -/
theorem HasNormalFormMod4.det_mod4_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {r s t p m : ℕ}
    (h : HasNormalFormMod4 A r s t p m) :
    (A.det : ZMod 4) = (-1 : ZMod 4) ^ (r + s) * (2 : ZMod 4) ^ p * (0 : ZMod 4) ^ (2 * t + m) := by
  obtain ⟨hn, hcong⟩ := hasNormalFormMod4_iff_isMod4Congruent.mp h
  rw [hcong.det_mod4_eq]
  subst hn
  simpa [mod4NormalForm_def] using det_mod4NormalForm r s t p m

end NormalForms

end Papers.arxiv_2403_10626
