module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianming Wang, Ke Wei, "Leave-One-Out
   Analysis for Nonconvex Robust Matrix Completion with General Thresholding Functions",
   arXiv:2407.19446 (v2), https://arxiv.org/abs/2407.19446v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19446.Norms

/-!
# Observation and Leave-One-Out Operators (`arXiv:2407.19446v2`)

Observation mask projection $\mathcal{P}_\Omega$, centered operator
$\mathcal{H}_\Omega = \mathcal{I} - p^{-1}\mathcal{P}_\Omega$, leave-one-out indexing
`rowLOO` / `colLOO` / `swapLOO` on $\{0,\dots,2n\}$, row/column zeroing `zeroRowCol`, and
leave-one-out operators $\mathcal{P}_\Omega^{(-i)}$, $\mathcal{H}_\Omega^{(-i)}$ from
Wang & Wei (`arXiv:2407.19446v2`).

## Main declarations

* `obsProj`, `centeredObsOp`: mask projection $\mathcal{P}_\Omega$ and centered operator
  $\mathcal{H}_\Omega$.
* `rowLOO`, `colLOO`, `swapLOO`, `looIdx_cases`: leave-one-out index parameterization of
  $\{0,\dots,2n\}$ and transpose involution.
* `zeroRowCol`, `obsProjLOO`, `centeredObsOpLOO`, `spectralNorm_centeredObsOpLOO_le`: masked
  leave-one-out operators and spectral-norm contraction under masking.

## Source correspondence

Compiled source `main.tex` (`arXiv:2407.19446v2`):
* Section 2.1 (`Algorithm 1`) and Section 3 (`Proof Outline`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_19446

open Matrix

/-! ### Observation and Leave-One-Out Operators -/

section ObservationOperators

/-- Entrywise observation mask projection $\mathcal{P}_\Omega(Z)$. -/
def obsProj {m n : Type*} (Ω : m → n → Bool) (Z : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ if Ω i j then Z i j else 0

theorem obsProj_def {m n : Type*} (Ω : m → n → Bool) (Z : Matrix m n ℝ) :
    obsProj Ω Z = Matrix.of fun i j ↦ if Ω i j then Z i j else 0 := by rfl

@[simp] lemma obsProj_apply {m n : Type*} (Ω : m → n → Bool) (Z : Matrix m n ℝ) (i : m) (j : n) :
    obsProj Ω Z i j = if Ω i j then Z i j else 0 := by rfl

@[simp] lemma obsProj_zero {m n : Type*} (Ω : m → n → Bool) :
    obsProj Ω (0 : Matrix m n ℝ) = 0 := by
  ext i j; simp

@[simp] lemma obsProj_neg {m n : Type*} (Ω : m → n → Bool) (Z : Matrix m n ℝ) :
    obsProj Ω (-Z) = -obsProj Ω Z := by
  ext i j; by_cases h : Ω i j <;> simp [h]

lemma obsProj_add {m n : Type*} (Ω : m → n → Bool) (A B : Matrix m n ℝ) :
    obsProj Ω (A + B) = obsProj Ω A + obsProj Ω B := by
  ext i j; by_cases h : Ω i j <;> simp [h]

lemma obsProj_sub {m n : Type*} (Ω : m → n → Bool) (A B : Matrix m n ℝ) :
    obsProj Ω (A - B) = obsProj Ω A - obsProj Ω B := by
  ext i j; by_cases h : Ω i j <;> simp [h]

lemma obsProj_smul {m n : Type*} (Ω : m → n → Bool) (c : ℝ) (A : Matrix m n ℝ) :
    obsProj Ω (c • A) = c • obsProj Ω A := by
  ext i j; by_cases h : Ω i j <;> simp [h]

@[simp] lemma obsProj_transpose {m n : Type*} (Ω : m → n → Bool) (Z : Matrix m n ℝ) :
    (obsProj Ω Z)ᵀ = obsProj (fun j i ↦ Ω i j) Zᵀ := by
  ext j i; simp

lemma maxAbsNorm_obsProj_le {m n : Type*} [Fintype m] [Fintype n]
    (Ω : m → n → Bool) (Z : Matrix m n ℝ) : maxAbsNorm (obsProj Ω Z) ≤ maxAbsNorm Z := by
  refine (maxAbsNorm_le_iff _ (maxAbsNorm_nonneg Z)).mpr fun i j ↦ ?_
  by_cases h : Ω i j
  · simp [h, abs_apply_le_maxAbsNorm]
  · simp [h, maxAbsNorm_nonneg]

lemma frobNorm_obsProj_le {m n : Type*} [Fintype m] [Fintype n]
    (Ω : m → n → Bool) (Z : Matrix m n ℝ) : frobNorm (obsProj Ω Z) ≤ frobNorm Z := by
  refine (sq_le_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp ?_
  rw [frobNorm_sq_eq_sum_sq, frobNorm_sq_eq_sum_sq]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  by_cases h : Ω i j <;> simp [h, sq_nonneg]

/-- Centered observation operator $\mathcal{H}_\Omega(Z) = Z - p^{-1}\mathcal{P}_\Omega(Z)$. -/
noncomputable def centeredObsOp {m n : Type*} (Ω : m → n → Bool) (p : ℝ)
    (Z : Matrix m n ℝ) : Matrix m n ℝ :=
  Z - p⁻¹ • obsProj Ω Z

theorem centeredObsOp_def {m n : Type*} (Ω : m → n → Bool) (p : ℝ) (Z : Matrix m n ℝ) :
    centeredObsOp Ω p Z = Z - p⁻¹ • obsProj Ω Z := by rfl

@[simp] lemma centeredObsOp_apply {m n : Type*} (Ω : m → n → Bool) (p : ℝ) (Z : Matrix m n ℝ)
    (i : m) (j : n) :
    centeredObsOp Ω p Z i j = (1 - (if Ω i j then (1 : ℝ) else 0) / p) * Z i j := by
  rw [centeredObsOp_def]; by_cases h : Ω i j <;> simp [h]; ring

@[simp] lemma centeredObsOp_zero {m n : Type*} (Ω : m → n → Bool) (p : ℝ) :
    centeredObsOp Ω p (0 : Matrix m n ℝ) = 0 := by
  ext i j; simp

@[simp] lemma centeredObsOp_neg {m n : Type*} (Ω : m → n → Bool) (p : ℝ) (Z : Matrix m n ℝ) :
    centeredObsOp Ω p (-Z) = -centeredObsOp Ω p Z := by
  ext i j; simp

lemma centeredObsOp_add {m n : Type*} (Ω : m → n → Bool) (p : ℝ) (A B : Matrix m n ℝ) :
    centeredObsOp Ω p (A + B) = centeredObsOp Ω p A + centeredObsOp Ω p B := by
  ext i j; simp; ring

lemma centeredObsOp_sub {m n : Type*} (Ω : m → n → Bool) (p : ℝ) (A B : Matrix m n ℝ) :
    centeredObsOp Ω p (A - B) = centeredObsOp Ω p A - centeredObsOp Ω p B := by
  ext i j; simp; ring

lemma centeredObsOp_smul {m n : Type*} (Ω : m → n → Bool) (p c : ℝ) (A : Matrix m n ℝ) :
    centeredObsOp Ω p (c • A) = c • centeredObsOp Ω p A := by
  ext i j; simp; ring

@[simp] lemma centeredObsOp_transpose {m n : Type*} (Ω : m → n → Bool) (p : ℝ) (Z : Matrix m n ℝ) :
    (centeredObsOp Ω p Z)ᵀ = centeredObsOp (fun j i ↦ Ω i j) p Zᵀ := by
  ext j i; simp

/-- Leave-one-out row index $m \mapsto m + 1 \in \{1,\dots,n\} \subset \mathrm{Fin}(2n+1)$. -/
def rowLOO {n : ℕ} (m : Fin n) : Fin (2 * n + 1) := ⟨m.1 + 1, by omega⟩

/-- Leave-one-out column index $m \mapsto n + m + 1 \in \{n+1,\dots,2n\} \subset
\mathrm{Fin}(2n+1)$. -/
def colLOO {n : ℕ} (m : Fin n) : Fin (2 * n + 1) := ⟨n + m.1 + 1, by omega⟩

/-- Transpose involution on leave-one-out indices $\{0,\dots,2n\}$, fixing $0$ and swapping row
$m$ with column $m$. -/
def swapLOO {n : ℕ} (i : Fin (2 * n + 1)) : Fin (2 * n + 1) :=
  if i.1 = 0 then 0
  else if _h : i.1 ≤ n then ⟨n + i.1, by omega⟩
  else ⟨i.1 - n, by omega⟩

@[simp] lemma rowLOO_val {n : ℕ} (m : Fin n) : (rowLOO m).1 = m.1 + 1 := by rfl
@[simp] lemma colLOO_val {n : ℕ} (m : Fin n) : (colLOO m).1 = n + m.1 + 1 := by rfl
@[simp] lemma rowLOO_ne_zero {n : ℕ} (m : Fin n) : rowLOO m ≠ 0 := by
  intro h; have := congrArg Fin.val h; simp at this
@[simp] lemma colLOO_ne_zero {n : ℕ} (m : Fin n) : colLOO m ≠ 0 := by
  intro h; have := congrArg Fin.val h; simp at this
@[simp] lemma rowLOO_ne_colLOO {n : ℕ} (m₁ m₂ : Fin n) : rowLOO m₁ ≠ colLOO m₂ := by
  intro h; have := congrArg Fin.val h; simp at this; omega
@[simp] lemma colLOO_ne_rowLOO {n : ℕ} (m₁ m₂ : Fin n) : colLOO m₁ ≠ rowLOO m₂ :=
  (rowLOO_ne_colLOO m₂ m₁).symm

lemma rowLOO_injective {n : ℕ} : Function.Injective (@rowLOO n) := by
  intro a b h
  exact Fin.ext (by simpa only [rowLOO_val, Nat.add_right_cancel_iff] using congrArg Fin.val h)

lemma colLOO_injective {n : ℕ} : Function.Injective (@colLOO n) := by
  intro a b h
  exact Fin.ext (by
    simpa only [colLOO_val, Nat.add_right_cancel_iff, Nat.add_left_cancel_iff] using
      congrArg Fin.val h)

@[simp] lemma swapLOO_zero {n : ℕ} : swapLOO (0 : Fin (2 * n + 1)) = 0 := by
  simp [swapLOO]

@[simp] lemma swapLOO_rowLOO {n : ℕ} (m : Fin n) : swapLOO (rowLOO m) = colLOO m := by
  ext; simp only [swapLOO, rowLOO_val, colLOO_val, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    ↓reduceIte]
  split_ifs with h
  · simp; omega
  · exfalso; omega

@[simp] lemma swapLOO_colLOO {n : ℕ} (m : Fin n) : swapLOO (colLOO m) = rowLOO m := by
  ext; simp only [swapLOO, colLOO_val, rowLOO_val, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    ↓reduceIte]
  split_ifs with h
  · exfalso; omega
  · simp; omega

/-- Case exhaustion for leave-one-out indices $i \in \{0,\dots,2n\}$. -/
theorem looIdx_cases {n : ℕ} (i : Fin (2 * n + 1)) :
    i = 0 ∨ (∃ m : Fin n, i = rowLOO m) ∨ (∃ m : Fin n, i = colLOO m) := by
  by_cases h0 : i.1 = 0
  · exact Or.inl (Fin.ext h0)
  · by_cases hn : i.1 ≤ n
    · exact Or.inr (Or.inl ⟨⟨i.1 - 1, by omega⟩, Fin.ext (by simp; omega)⟩)
    · exact Or.inr (Or.inr ⟨⟨i.1 - n - 1, by omega⟩, Fin.ext (by simp; omega)⟩)

@[simp] lemma swapLOO_swapLOO {n : ℕ} (i : Fin (2 * n + 1)) : swapLOO (swapLOO i) = i := by
  rcases looIdx_cases i with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩ <;> simp

/-- Masking out row $i-1$ (for $1 \le i \le n$) or column $i-n-1$ (for $n+1 \le i \le 2n$) of a
square matrix $M \in \mathbb{R}^{n \times n}$, leaving $M$ unchanged for $i = 0$. -/
def zeroRowCol {n : ℕ} (i : Fin (2 * n + 1)) (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k ↦
    if i.1 = 0 then M j k
    else if i.1 ≤ n then (if j.1 + 1 = i.1 then 0 else M j k)
    else (if k.1 + n + 1 = i.1 then 0 else M j k)

theorem zeroRowCol_def {n : ℕ} (i : Fin (2 * n + 1)) (M : Matrix (Fin n) (Fin n) ℝ) :
    zeroRowCol i M = Matrix.of fun j k ↦
      if i.1 = 0 then M j k
      else if i.1 ≤ n then (if j.1 + 1 = i.1 then 0 else M j k)
      else (if k.1 + n + 1 = i.1 then 0 else M j k) := by rfl

@[simp] lemma zeroRowCol_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    zeroRowCol 0 M = M := by
  ext j k; simp [zeroRowCol_def]

@[simp] lemma zeroRowCol_rowLOO {n : ℕ} (m : Fin n) (M : Matrix (Fin n) (Fin n) ℝ) (j k : Fin n) :
    zeroRowCol (rowLOO m) M j k = if j = m then 0 else M j k := by
  rw [zeroRowCol_def, Matrix.of_apply, rowLOO_val]
  have h1 : m.1 + 1 ≠ 0 := Nat.succ_ne_zero m.1
  have h2 : m.1 + 1 ≤ n := m.2
  simp only [h1, ↓reduceIte, h2, Nat.add_right_cancel_iff, Fin.val_inj]

@[simp] lemma zeroRowCol_colLOO {n : ℕ} (m : Fin n) (M : Matrix (Fin n) (Fin n) ℝ) (j k : Fin n) :
    zeroRowCol (colLOO m) M j k = if k = m then 0 else M j k := by
  rw [zeroRowCol_def, Matrix.of_apply, colLOO_val]
  have h1 : n + m.1 + 1 ≠ 0 := Nat.succ_ne_zero (n + m.1)
  have h2 : ¬ (n + m.1 + 1 ≤ n) := by omega
  have heq : (k.1 + n = n + m.1) ↔ k = m := by
    rw [add_comm k.1 n, Nat.add_left_cancel_iff, Fin.val_inj]
  simp only [h1, ↓reduceIte, h2, Nat.add_right_cancel_iff, heq]

@[simp] lemma zeroRowCol_zero_matrix {n : ℕ} (i : Fin (2 * n + 1)) :
    zeroRowCol i (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  ext j k; rcases looIdx_cases i with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩ <;> simp

@[simp] lemma zeroRowCol_neg {n : ℕ} (i : Fin (2 * n + 1)) (M : Matrix (Fin n) (Fin n) ℝ) :
    zeroRowCol i (-M) = -zeroRowCol i M := by
  ext j k
  rcases looIdx_cases i with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩
  · simp
  · simp; split_ifs <;> simp
  · simp; split_ifs <;> simp

lemma zeroRowCol_add {n : ℕ} (i : Fin (2 * n + 1)) (A B : Matrix (Fin n) (Fin n) ℝ) :
    zeroRowCol i (A + B) = zeroRowCol i A + zeroRowCol i B := by
  ext j k
  rcases looIdx_cases i with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩
  · simp
  · simp; split_ifs <;> simp
  · simp; split_ifs <;> simp

lemma zeroRowCol_sub {n : ℕ} (i : Fin (2 * n + 1)) (A B : Matrix (Fin n) (Fin n) ℝ) :
    zeroRowCol i (A - B) = zeroRowCol i A - zeroRowCol i B := by
  ext j k
  rcases looIdx_cases i with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩
  · simp
  · simp; split_ifs <;> simp
  · simp; split_ifs <;> simp

lemma zeroRowCol_smul {n : ℕ} (i : Fin (2 * n + 1)) (c : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    zeroRowCol i (c • M) = c • zeroRowCol i M := by
  ext j k
  rcases looIdx_cases i with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩ <;> simp

@[simp] lemma zeroRowCol_transpose {n : ℕ} (i : Fin (2 * n + 1)) (M : Matrix (Fin n) (Fin n) ℝ) :
    (zeroRowCol i M)ᵀ = zeroRowCol (swapLOO i) Mᵀ := by
  ext j k
  rcases looIdx_cases i with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩ <;> simp

/-- Row- and column-masking never increases the spectral norm. -/
theorem spectralNorm_zeroRowCol_le {n : ℕ} (i : Fin (2 * n + 1)) (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.spectralNorm (zeroRowCol i M) ≤ Matrix.spectralNorm M := by
  rcases looIdx_cases i with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩
  · simp
  · let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun j : Fin n ↦ if j = m then 0 else 1
    have hDM : zeroRowCol (rowLOO m) M = D * M := by
      ext j k; simp [D, Matrix.diagonal_mul]
    have hD_norm : Matrix.spectralNorm D ≤ 1 := by
      rw [Matrix.spectralNorm_le_iff zero_le_one]
      intro x
      rw [one_mul]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      change ‖(D *ᵥ x.ofLp) j‖ ^ 2 ≤ ‖x.ofLp j‖ ^ 2
      by_cases hj : j = m <;>
        simp [D, hj, Matrix.mulVec_diagonal, Real.norm_eq_abs, sq_nonneg]
    rw [hDM]
    exact (Matrix.spectralNorm_mul_le D M).trans
      (by simpa using mul_le_mul_of_nonneg_right hD_norm (Matrix.spectralNorm_nonneg M))
  · let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun k : Fin n ↦ if k = m then 0 else 1
    have hMD : zeroRowCol (colLOO m) M = M * D := by
      ext j k; simp [D, Matrix.mul_diagonal]
    have hD_norm : Matrix.spectralNorm D ≤ 1 := by
      rw [Matrix.spectralNorm_le_iff zero_le_one]
      intro x
      rw [one_mul]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      change ‖(D *ᵥ x.ofLp) j‖ ^ 2 ≤ ‖x.ofLp j‖ ^ 2
      by_cases hj : j = m <;>
        simp [D, hj, Matrix.mulVec_diagonal, Real.norm_eq_abs, sq_nonneg]
    rw [hMD]
    exact (Matrix.spectralNorm_mul_le M D).trans
      (by simpa using mul_le_mul_of_nonneg_left hD_norm (Matrix.spectralNorm_nonneg M))

lemma maxAbsNorm_zeroRowCol_le {n : ℕ} (i : Fin (2 * n + 1)) (M : Matrix (Fin n) (Fin n) ℝ) :
    maxAbsNorm (zeroRowCol i M) ≤ maxAbsNorm M := by
  refine (maxAbsNorm_le_iff _ (maxAbsNorm_nonneg M)).mpr fun j k ↦ ?_
  rcases looIdx_cases i with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩
  · simp [abs_apply_le_maxAbsNorm]
  · by_cases h : j = m <;> simp [h, maxAbsNorm_nonneg, abs_apply_le_maxAbsNorm]
  · by_cases h : k = m <;> simp [h, maxAbsNorm_nonneg, abs_apply_le_maxAbsNorm]

lemma frobNorm_zeroRowCol_le {n : ℕ} (i : Fin (2 * n + 1)) (M : Matrix (Fin n) (Fin n) ℝ) :
    frobNorm (zeroRowCol i M) ≤ frobNorm M := by
  refine (sq_le_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp ?_
  rw [frobNorm_sq_eq_sum_sq, frobNorm_sq_eq_sum_sq]
  refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
  rcases looIdx_cases i with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩
  · simp
  · simp; split_ifs <;> simp [sq_nonneg]
  · simp; split_ifs <;> simp [sq_nonneg]

/-- Leave-one-out observation projection $\mathcal{P}_\Omega^{(-i)}(Z)$. -/
def obsProjLOO {n : ℕ} (Ω : Fin n → Fin n → Bool) (i : Fin (2 * n + 1))
    (Z : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  zeroRowCol i (obsProj Ω Z)

/-- Leave-one-out centered observation operator $\mathcal{H}_\Omega^{(-i)}(Z)$. -/
noncomputable def centeredObsOpLOO {n : ℕ} (Ω : Fin n → Fin n → Bool) (p : ℝ)
    (i : Fin (2 * n + 1)) (Z : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  zeroRowCol i (centeredObsOp Ω p Z)

theorem obsProjLOO_def {n : ℕ} (Ω : Fin n → Fin n → Bool) (i : Fin (2 * n + 1))
    (Z : Matrix (Fin n) (Fin n) ℝ) : obsProjLOO Ω i Z = zeroRowCol i (obsProj Ω Z) := by rfl

theorem centeredObsOpLOO_def {n : ℕ} (Ω : Fin n → Fin n → Bool) (p : ℝ) (i : Fin (2 * n + 1))
    (Z : Matrix (Fin n) (Fin n) ℝ) :
    centeredObsOpLOO Ω p i Z = zeroRowCol i (centeredObsOp Ω p Z) := by rfl

@[simp] lemma obsProjLOO_zero {n : ℕ} (Ω : Fin n → Fin n → Bool) (Z : Matrix (Fin n) (Fin n) ℝ) :
    obsProjLOO Ω 0 Z = obsProj Ω Z := by simp [obsProjLOO_def]

@[simp] lemma centeredObsOpLOO_zero {n : ℕ} (Ω : Fin n → Fin n → Bool) (p : ℝ)
    (Z : Matrix (Fin n) (Fin n) ℝ) : centeredObsOpLOO Ω p 0 Z = centeredObsOp Ω p Z := by
  simp [centeredObsOpLOO_def]

@[simp] lemma obsProjLOO_rowLOO {n : ℕ} (Ω : Fin n → Fin n → Bool) (m j k : Fin n)
    (Z : Matrix (Fin n) (Fin n) ℝ) :
    obsProjLOO Ω (rowLOO m) Z j k = if j = m then 0 else obsProj Ω Z j k := by
  simp [obsProjLOO_def]

@[simp] lemma obsProjLOO_colLOO {n : ℕ} (Ω : Fin n → Fin n → Bool) (m j k : Fin n)
    (Z : Matrix (Fin n) (Fin n) ℝ) :
    obsProjLOO Ω (colLOO m) Z j k = if k = m then 0 else obsProj Ω Z j k := by
  simp [obsProjLOO_def]

@[simp] lemma centeredObsOpLOO_rowLOO {n : ℕ} (Ω : Fin n → Fin n → Bool) (p : ℝ) (m j k : Fin n)
    (Z : Matrix (Fin n) (Fin n) ℝ) :
    centeredObsOpLOO Ω p (rowLOO m) Z j k = if j = m then 0 else centeredObsOp Ω p Z j k := by
  simp [centeredObsOpLOO_def]

@[simp] lemma centeredObsOpLOO_colLOO {n : ℕ} (Ω : Fin n → Fin n → Bool) (p : ℝ) (m j k : Fin n)
    (Z : Matrix (Fin n) (Fin n) ℝ) :
    centeredObsOpLOO Ω p (colLOO m) Z j k = if k = m then 0 else centeredObsOp Ω p Z j k := by
  simp [centeredObsOpLOO_def]

@[simp] lemma obsProjLOO_zero_matrix {n : ℕ} (Ω : Fin n → Fin n → Bool) (i : Fin (2 * n + 1)) :
    obsProjLOO Ω i (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by simp [obsProjLOO_def]

@[simp] lemma centeredObsOpLOO_zero_matrix {n : ℕ} (Ω : Fin n → Fin n → Bool) (p : ℝ)
    (i : Fin (2 * n + 1)) : centeredObsOpLOO Ω p i (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  simp [centeredObsOpLOO_def]

@[simp] lemma obsProjLOO_neg {n : ℕ} (Ω : Fin n → Fin n → Bool) (i : Fin (2 * n + 1))
    (Z : Matrix (Fin n) (Fin n) ℝ) : obsProjLOO Ω i (-Z) = -obsProjLOO Ω i Z := by
  simp [obsProjLOO_def]

@[simp] lemma centeredObsOpLOO_neg {n : ℕ} (Ω : Fin n → Fin n → Bool) (p : ℝ)
    (i : Fin (2 * n + 1)) (Z : Matrix (Fin n) (Fin n) ℝ) :
    centeredObsOpLOO Ω p i (-Z) = -centeredObsOpLOO Ω p i Z := by
  simp [centeredObsOpLOO_def]

lemma obsProjLOO_add {n : ℕ} (Ω : Fin n → Fin n → Bool) (i : Fin (2 * n + 1))
    (A B : Matrix (Fin n) (Fin n) ℝ) :
    obsProjLOO Ω i (A + B) = obsProjLOO Ω i A + obsProjLOO Ω i B := by
  simp [obsProjLOO_def, obsProj_add, zeroRowCol_add]

lemma obsProjLOO_sub {n : ℕ} (Ω : Fin n → Fin n → Bool) (i : Fin (2 * n + 1))
    (A B : Matrix (Fin n) (Fin n) ℝ) :
    obsProjLOO Ω i (A - B) = obsProjLOO Ω i A - obsProjLOO Ω i B := by
  simp [obsProjLOO_def, obsProj_sub, zeroRowCol_sub]

lemma obsProjLOO_smul {n : ℕ} (Ω : Fin n → Fin n → Bool) (i : Fin (2 * n + 1)) (c : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) : obsProjLOO Ω i (c • A) = c • obsProjLOO Ω i A := by
  simp [obsProjLOO_def, obsProj_smul, zeroRowCol_smul]

lemma centeredObsOpLOO_add {n : ℕ} (Ω : Fin n → Fin n → Bool) (p : ℝ) (i : Fin (2 * n + 1))
    (A B : Matrix (Fin n) (Fin n) ℝ) :
    centeredObsOpLOO Ω p i (A + B) = centeredObsOpLOO Ω p i A + centeredObsOpLOO Ω p i B := by
  simp [centeredObsOpLOO_def, centeredObsOp_add, zeroRowCol_add]

lemma centeredObsOpLOO_sub {n : ℕ} (Ω : Fin n → Fin n → Bool) (p : ℝ) (i : Fin (2 * n + 1))
    (A B : Matrix (Fin n) (Fin n) ℝ) :
    centeredObsOpLOO Ω p i (A - B) = centeredObsOpLOO Ω p i A - centeredObsOpLOO Ω p i B := by
  simp [centeredObsOpLOO_def, centeredObsOp_sub, zeroRowCol_sub]

lemma centeredObsOpLOO_smul {n : ℕ} (Ω : Fin n → Fin n → Bool) (p c : ℝ) (i : Fin (2 * n + 1))
    (A : Matrix (Fin n) (Fin n) ℝ) :
    centeredObsOpLOO Ω p i (c • A) = c • centeredObsOpLOO Ω p i A := by
  simp [centeredObsOpLOO_def, centeredObsOp_smul, zeroRowCol_smul]

@[simp] lemma obsProjLOO_transpose {n : ℕ} (Ω : Fin n → Fin n → Bool) (i : Fin (2 * n + 1))
    (Z : Matrix (Fin n) (Fin n) ℝ) :
    (obsProjLOO Ω i Z)ᵀ = obsProjLOO (fun j k ↦ Ω k j) (swapLOO i) Zᵀ := by
  simp [obsProjLOO_def]

@[simp] lemma centeredObsOpLOO_transpose {n : ℕ} (Ω : Fin n → Fin n → Bool) (p : ℝ)
    (i : Fin (2 * n + 1)) (Z : Matrix (Fin n) (Fin n) ℝ) :
    (centeredObsOpLOO Ω p i Z)ᵀ = centeredObsOpLOO (fun j k ↦ Ω k j) p (swapLOO i) Zᵀ := by
  simp [centeredObsOpLOO_def]

/-- Leave-one-out masking never increases the spectral norm of $\mathcal{H}_\Omega$:
$\lVert \mathcal{H}_\Omega^{(-i)}(Z)\rVert_2 \le \lVert \mathcal{H}_\Omega(Z)\rVert_2$. -/
theorem spectralNorm_centeredObsOpLOO_le {n : ℕ} (Ω : Fin n → Fin n → Bool) (p : ℝ)
    (i : Fin (2 * n + 1)) (Z : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.spectralNorm (centeredObsOpLOO Ω p i Z) ≤ Matrix.spectralNorm (centeredObsOp Ω p Z) :=
  spectralNorm_zeroRowCol_le i (centeredObsOp Ω p Z)

/-- Dropping row `m` from $\mathcal{H}_\Omega(Z)$ annihilates row `m` under right multiplication. -/
theorem rowL2Norm_centeredObsOpLOO_rowLOO_mul_self {n r : ℕ} (Ω : Fin n → Fin n → Bool) (p : ℝ)
    (m : Fin n) (Z : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin r) ℝ) :
    (centeredObsOpLOO Ω p (rowLOO m) Z * V).rowL2Norm m = 0 := by
  rw [Matrix.rowL2Norm_eq_zero_iff]; ext k; simp [Matrix.mul_apply]

/-- Dropping row `m` from $\mathcal{P}_\Omega(Z)$ annihilates row `m` under right multiplication. -/
theorem rowL2Norm_obsProjLOO_rowLOO_mul_self {n r : ℕ} (Ω : Fin n → Fin n → Bool)
    (m : Fin n) (Z : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin r) ℝ) :
    (obsProjLOO Ω (rowLOO m) Z * V).rowL2Norm m = 0 := by
  rw [Matrix.rowL2Norm_eq_zero_iff]; ext k; simp [Matrix.mul_apply]

end ObservationOperators

end Papers.arxiv_2407_19446
