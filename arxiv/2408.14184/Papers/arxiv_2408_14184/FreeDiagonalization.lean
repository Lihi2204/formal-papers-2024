module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. O. Heymans, N. F. Svaiter, B. F.
   Svaiter, A. M. S. Macêdo, "Bounds in partition functions of the continuous random field Ising
   model", arXiv:2408.14184 (v1), https://arxiv.org/abs/2408.14184v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14184.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Orthogonal Diagonalization of the Free $k$-Field Effective Action

Formalization of Section 4 (*"Free theory"*) of G. O. Heymans, N. F. Svaiter, B. F. Svaiter,
and A. M. S. Macêdo, *"Bounds in partition functions of the continuous random field Ising
model"* (`arXiv:2408.14184v1`).

## Main declarations

- `IsDiagonalizingOrthogonal`, `exists_diagonalizingOrthogonal`: characterization and explicit
  Householder construction of an orthogonal $k \times k$ matrix $O \in \mathcal{O}(k)$ whose
  first column is the normalized uniform vector $(1/\sqrt{k}, \dots, 1/\sqrt{k})$.
- `orthogonal_conj_allOnesMatrix`, `orthogonal_conj_freeMatrix`: exact conjugation
  $O^T J_k O = \mathrm{diag}(k, 0, \dots, 0)$ and
  $O^T (\alpha I_k - \sigma^2 J_k) O = \mathrm{diag}(\alpha - k\sigma^2, \alpha, \dots,
  \alpha)$.
- `rotateMultiField`, `longitudinalMode`, `transverseModes`: orthogonal field rotation
  $\Phi_i(x) = \sum_a O_{ia} \psi_a(x)$ and splitting into longitudinal mode $\phi = \psi_0$
  and transverse modes $\phi_a = \psi_{a+1}$.
- `continuumFreeEffectiveAction_diagonalize`, `latticeFreeEffectiveAction_diagonalize`:
  diagonalization of the continuum and lattice free $k$-field effective actions into one
  longitudinal mode with shifted mass $m_0^2 - k\sigma^2$ and $k - 1$ transverse modes with
  unshifted mass $m_0^2$.
- `abs_det_orthogonalGroup_eq_one`, `measurePreserving_orthogonalFieldTransform`: unit
  Jacobian determinant $|\det O| = 1$ and Lebesgue measure preservation under orthogonal field
  rotations.

## Source correspondence

- `main.tex` (`arXiv:2408.14184v1`), Section 4 (*"Free theory"*, `main.tex:392–425`):
  Eqs. (15)–(18).
-/

namespace Papers.arxiv_2408_14184

open MeasureTheory ProbabilityTheory Real Set
open scoped InnerProductSpace Matrix

public section

/-! ### Diagonalizing Orthogonal Matrix in Replica Space -/

/-- A $k \times k$ real matrix $O$ is a diagonalizing orthogonal matrix for the rank-one
disorder coupling if $O \in \mathcal{O}(k)$ and its first column is the normalized uniform
vector $O_{i,0} = 1 / \sqrt{k}$ whenever $1 \le k$. -/
@[expose] def IsDiagonalizingOrthogonal (k : ℕ) (O : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  O ∈ Matrix.orthogonalGroup (Fin k) ℝ ∧
    ∀ (hk : 1 ≤ k) (i : Fin k),
      O i ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hk⟩ = 1 / Real.sqrt k

lemma isDiagonalizingOrthogonal_def (k : ℕ) (O : Matrix (Fin k) (Fin k) ℝ) :
    IsDiagonalizingOrthogonal k O =
      (O ∈ Matrix.orthogonalGroup (Fin k) ℝ ∧
        ∀ (hk : 1 ≤ k) (i : Fin k),
          O i ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hk⟩ = 1 / Real.sqrt k) := rfl

@[grind =]
lemma isDiagonalizingOrthogonal_iff (k : ℕ) (O : Matrix (Fin k) (Fin k) ℝ) :
    IsDiagonalizingOrthogonal k O ↔
      O ∈ Matrix.orthogonalGroup (Fin k) ℝ ∧
        ∀ (hk : 1 ≤ k) (i : Fin k),
          O i ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hk⟩ = 1 / Real.sqrt k := Iff.rfl

/-- Orthogonality relation $O^T O = I_k$ for $O \in \mathcal{O}(k)$. -/
lemma orthogonalGroup_transpose_mul_self {k : ℕ} {O : Matrix (Fin k) (Fin k) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin k) ℝ) :
    Oᵀ * O = 1 := by
  have h := (Matrix.mem_unitaryGroup_iff').mp hO
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

/-- Orthogonality relation $O O^T = I_k$ for $O \in \mathcal{O}(k)$. -/
lemma orthogonalGroup_mul_transpose_self {k : ℕ} {O : Matrix (Fin k) (Fin k) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin k) ℝ) :
    O * Oᵀ = 1 := by
  have h := (Matrix.mem_unitaryGroup_iff).mp hO
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

/-- Entrywise column orthonormality $\sum_{i=0}^{k-1} O_{ia} O_{ib} = \delta_{ab}$ for
$O \in \mathcal{O}(k)$. -/
lemma orthogonalGroup_sum_col_mul {k : ℕ} {O : Matrix (Fin k) (Fin k) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin k) ℝ) (a b : Fin k) :
    ∑ i : Fin k, O i a * O i b = if a = b then 1 else 0 := by
  have h := congr_fun (congr_fun (orthogonalGroup_transpose_mul_self hO) a) b
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-- Entrywise row orthonormality $\sum_{a=0}^{k-1} O_{ia} O_{ja} = \delta_{ij}$ for
$O \in \mathcal{O}(k)$. -/
lemma orthogonalGroup_sum_row_mul {k : ℕ} {O : Matrix (Fin k) (Fin k) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin k) ℝ) (i j : Fin k) :
    ∑ a : Fin k, O i a * O j a = if i = j then 1 else 0 := by
  have h := congr_fun (congr_fun (orthogonalGroup_mul_transpose_self hO) i) j
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-- Explicit existence of a diagonalizing orthogonal matrix $O \in \mathcal{O}(k)$ for every
$k \ge 1$: for $k = 1$ we take $O = I_1$, and for $k \ge 2$ we construct the explicit
Householder reflection $O = I_k - \frac{2}{\|w\|_2^2} w w^T$ mapping $e_0$ to
$u = (1/\sqrt{k}, \dots, 1/\sqrt{k})$ with $w = e_0 - u$. -/
theorem exists_diagonalizingOrthogonal (k : ℕ) (hk : 1 ≤ k) :
    ∃ O : Matrix (Fin k) (Fin k) ℝ, IsDiagonalizingOrthogonal k O := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · refine ⟨1, ?_, fun _ i ↦ ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff]
      simp
    · fin_cases i
      simp
  · let z : Fin k := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hk⟩
    let s : ℝ := Real.sqrt k
    have hk0 : (0 : ℝ) < k := by positivity
    have hs0 : 0 < s := Real.sqrt_pos.mpr hk0
    have hs2 : s ^ 2 = k := Real.sq_sqrt (by positivity)
    have hk1_real : (1 : ℝ) < k := by exact_mod_cast hk2
    have hs1 : 1 < s := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one hk1_real
    let w : Fin k → ℝ := fun i ↦ (if i = z then 1 else 0) - 1 / s
    have hwz : w z = 1 - 1 / s := by simp [w]
    have hwz_pos : 0 < w z := by
      rw [hwz, sub_pos, div_lt_one hs0]
      exact hs1
    have hwz_ne : w z ≠ 0 := ne_of_gt hwz_pos
    have hw_sq : ∑ m : Fin k, w m ^ 2 = 2 * w z := by
      have hterm : ∀ m : Fin k, w m ^ 2 =
          (if m = z then 1 else 0) - 2 * (1 / s) * (if m = z then 1 else 0) + (1 / s) ^ 2 := by
        intro m
        by_cases hm : m = z <;> simp [w, hm]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hk_div : (k : ℝ) * (1 / s) ^ 2 = 1 := by
        calc (k : ℝ) * (1 / s) ^ 2 = (k : ℝ) / s ^ 2 := by ring
          _ = (k : ℝ) / (k : ℝ) := by rw [hs2]
          _ = 1 := div_self (ne_of_gt hk0)
      rw [hk_div, hwz]
      ring
    let O : Matrix (Fin k) (Fin k) ℝ :=
      Matrix.of fun i j ↦ (if i = j then 1 else 0) - (1 / w z) * w i * w j
    have hO_apply : ∀ i j : Fin k,
        O i j = (if i = j then 1 else 0) - (1 / w z) * w i * w j := fun _ _ ↦ rfl
    have hOT : Oᵀ = O := by
      ext i j
      rw [Matrix.transpose_apply, hO_apply, hO_apply]
      by_cases hij : i = j
      · subst hij; ring
      · have hji : j ≠ i := Ne.symm hij
        simp only [hij, hji, ↓reduceIte]
        ring
    have hOTO : Oᵀ * O = 1 := by
      ext i j
      rw [hOT, Matrix.mul_apply, Matrix.one_apply]
      have hprod : ∀ m : Fin k, O i m * O m j =
          (if m = i then (if m = j then (1 : ℝ) else 0) else 0) -
            (1 / w z) * w i * (if m = j then w m else 0) -
            (1 / w z) * w j * (if m = i then w m else 0) +
            ((1 / w z) ^ 2 * w i * w j) * w m ^ 2 := by
        intro m
        rw [hO_apply i m, hO_apply m j]
        have h_im : (if i = m then (1 : ℝ) else 0) = if m = i then 1 else 0 := by
          by_cases h : i = m
          · subst h; rfl
          · have h' : m ≠ i := Ne.symm h
            rw [ite_eq_right_iff.mpr (fun h0 ↦ False.elim (h h0)),
              ite_eq_right_iff.mpr (fun h0 ↦ False.elim (h' h0))]
        rw [h_im]
        split_ifs <;> ring
      simp_rw [hprod, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hw_sq]
      have hcancel : (1 / w z) ^ 2 * w i * w j * (2 * w z) = 2 * ((1 / w z) * w i * w j) := by
        field_simp [hwz_ne]
      rw [hcancel]
      ring
    refine ⟨O, ?_, fun _ i ↦ ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff]
      calc O * star O = O * Oᵀ := by
            rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, hOT]
        _ = 1 := by
            conv_lhs => rw [← hOT]
            exact hOTO
    · change O i z = 1 / s
      rw [hO_apply]
      have hcancel : (1 / w z) * w i * w z = w i := by field_simp [hwz_ne]
      rw [hcancel]
      by_cases hiz : i = z <;> simp [w, hiz]

/-- Column sum identity $\sum_{i=0}^{k-1} O_{ia} = \delta_{a,0} \sqrt{k}$ for a diagonalizing
orthogonal matrix $O$. -/
lemma IsDiagonalizingOrthogonal.sum_col {k : ℕ} (hk : 1 ≤ k)
    {O : Matrix (Fin k) (Fin k) ℝ} (hO : IsDiagonalizingOrthogonal k O) (a : Fin k) :
    ∑ i : Fin k, O i a = if a.val = 0 then Real.sqrt k else 0 := by
  let z : Fin k := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hk⟩
  have hk0 : (0 : ℝ) < k := by positivity
  have hs_ne : Real.sqrt k ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hk0)
  have hcol0 : ∀ i : Fin k, (1 : ℝ) = Real.sqrt k * O i z := by
    intro i
    rw [hO.2 hk i]
    field_simp [hs_ne]
  have h1 : ∑ i : Fin k, O i a = ∑ i : Fin k, (1 : ℝ) * O i a :=
    Finset.sum_congr rfl fun i _ ↦ (one_mul (O i a)).symm
  calc ∑ i : Fin k, O i a
      = ∑ i : Fin k, (1 : ℝ) * O i a := h1
    _ = ∑ i : Fin k, (Real.sqrt k * O i z) * O i a :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hcol0 i]
    _ = Real.sqrt k * ∑ i : Fin k, O i z * O i a := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
    _ = Real.sqrt k * (if z = a then 1 else 0) := by
        rw [orthogonalGroup_sum_col_mul hO.1 z a]
    _ = if a.val = 0 then Real.sqrt k else 0 := by
        by_cases ha : a.val = 0
        · have haz : z = a := Fin.ext ha.symm
          simp [ha, haz]
        · have haz : z ≠ a := fun h ↦ ha (congrArg Fin.val h).symm
          simp [ha, haz]

/-- Conjugation of the rank-one all-ones matrix $J_k$ by a diagonalizing orthogonal matrix $O$
yields $\mathrm{diag}(k, 0, \dots, 0)$ (Eq. (17), `main.tex:404–413`). -/
theorem orthogonal_conj_allOnesMatrix {k : ℕ} (hk : 1 ≤ k)
    {O : Matrix (Fin k) (Fin k) ℝ} (hO : IsDiagonalizingOrthogonal k O) :
    Oᵀ * allOnesMatrix k * O =
      Matrix.diagonal (fun a : Fin k ↦ if a.val = 0 then (k : ℝ) else 0) := by
  ext a b
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  have hrow : ∀ i : Fin k, (Oᵀ * allOnesMatrix k) a i = ∑ m : Fin k, O m a := by
    intro i
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Matrix.transpose_apply, allOnesMatrix_apply, mul_one]
  rw [Finset.sum_congr rfl fun i _ ↦ by rw [hrow i], ← Finset.mul_sum]
  simp_rw [hO.sum_col hk]
  by_cases hab : a = b
  · subst hab
    by_cases ha : a.val = 0
    · simp [ha, ← sq, Real.sq_sqrt (Nat.cast_nonneg k)]
    · simp [ha]
  · by_cases ha : a.val = 0
    · have hb : b.val ≠ 0 := fun hb0 ↦ hab (Fin.ext (ha.trans hb0.symm))
      simp [hab, ha, hb]
    · simp [hab, ha]

/-- Exact diagonalization of the free replica-space kernel matrix
$O^T (\alpha I_k - \sigma^2 J_k) O = \mathrm{diag}(\alpha - k\sigma^2, \alpha, \dots,
\alpha)$ (Eq. (17), `main.tex:404–413`). -/
theorem orthogonal_conj_freeMatrix {k : ℕ} (hk : 1 ≤ k)
    {O : Matrix (Fin k) (Fin k) ℝ} (hO : IsDiagonalizingOrthogonal k O) (α σ : ℝ) :
    Oᵀ * (α • (1 : Matrix (Fin k) (Fin k) ℝ) - σ ^ 2 • allOnesMatrix k) * O =
      Matrix.diagonal (fun a : Fin k ↦ if a.val = 0 then α - (k : ℝ) * σ ^ 2 else α) := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    orthogonalGroup_transpose_mul_self hO.1, orthogonal_conj_allOnesMatrix hk hO]
  ext a b
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
    smul_eq_mul]
  by_cases hab : a = b
  · subst hab
    by_cases ha : a.val = 0
    · simp only [ha, ↓reduceIte]
      ring
    · simp [ha]
  · simp [hab]

/-! ### Field Rotation, Mode Decomposition, and Free Effective Action Diagonalization -/

/-- Orthogonal field rotation $\Phi_i(x) = \sum_{a=0}^{k-1} O_{ia} \psi_a(x)$ mapping the
eigenmode multiplet $\psi$ to the replica multiplet $\Phi$. -/
@[expose] def rotateMultiField {α : Type*} (k : ℕ) (O : Matrix (Fin k) (Fin k) ℝ)
    (ψ : Fin k → α → ℝ) : Fin k → α → ℝ :=
  fun i x ↦ ∑ a : Fin k, O i a * ψ a x

lemma rotateMultiField_def {α : Type*} (k : ℕ) (O : Matrix (Fin k) (Fin k) ℝ)
    (ψ : Fin k → α → ℝ) :
    rotateMultiField k O ψ = fun i x ↦ ∑ a : Fin k, O i a * ψ a x := rfl

@[simp, grind =]
lemma rotateMultiField_apply {α : Type*} (k : ℕ) (O : Matrix (Fin k) (Fin k) ℝ)
    (ψ : Fin k → α → ℝ) (i : Fin k) (x : α) :
    rotateMultiField k O ψ i x = ∑ a : Fin k, O i a * ψ a x := rfl

/-- Rotation by the identity matrix leaves a field multiplet unchanged. -/
@[simp]
lemma rotateMultiField_one {α : Type*} (k : ℕ) (ψ : Fin k → α → ℝ) :
    rotateMultiField k 1 ψ = ψ := by
  ext i x
  simp [Matrix.one_apply]

/-- Composition of orthogonal field rotations corresponds to matrix multiplication. -/
lemma rotateMultiField_mul {α : Type*} (k : ℕ) (O₁ O₂ : Matrix (Fin k) (Fin k) ℝ)
    (ψ : Fin k → α → ℝ) :
    rotateMultiField k (O₁ * O₂) ψ = rotateMultiField k O₁ (rotateMultiField k O₂ ψ) := by
  ext i x
  simp only [rotateMultiField_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  ring

/-- Inverse field rotation $\tilde{\Phi} = O^T \Phi$ recovers $\psi$ when $\Phi = O \psi$ and
$O \in \mathcal{O}(k)$. -/
lemma rotateMultiField_transpose_rotateMultiField {α : Type*} {k : ℕ}
    {O : Matrix (Fin k) (Fin k) ℝ} (hO : O ∈ Matrix.orthogonalGroup (Fin k) ℝ)
    (ψ : Fin k → α → ℝ) :
    rotateMultiField k Oᵀ (rotateMultiField k O ψ) = ψ := by
  rw [← rotateMultiField_mul, orthogonalGroup_transpose_mul_self hO, rotateMultiField_one]

/-- Forward-after-transpose field rotation $O (O^T \Phi) = \Phi$ for $O \in \mathcal{O}(k)$. -/
lemma rotateMultiField_rotateMultiField_transpose {α : Type*} {k : ℕ}
    {O : Matrix (Fin k) (Fin k) ℝ} (hO : O ∈ Matrix.orthogonalGroup (Fin k) ℝ)
    (Φ : Fin k → α → ℝ) :
    rotateMultiField k O (rotateMultiField k Oᵀ Φ) = Φ := by
  rw [← rotateMultiField_mul, orthogonalGroup_mul_transpose_self hO, rotateMultiField_one]

/-- Pointwise $\ell^2$ norm invariance $\sum_i (O \psi)_i(x)^2 = \sum_a \psi_a(x)^2$ for
$O \in \mathcal{O}(k)$. -/
lemma sum_sq_rotateMultiField {α : Type*} {k : ℕ} {O : Matrix (Fin k) (Fin k) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin k) ℝ) (ψ : Fin k → α → ℝ) (x : α) :
    ∑ i : Fin k, rotateMultiField k O ψ i x ^ 2 = ∑ a : Fin k, ψ a x ^ 2 := by
  have hsq : ∀ i : Fin k, rotateMultiField k O ψ i x ^ 2 =
      ∑ a : Fin k, ∑ b : Fin k, (O i a * O i b) * (ψ a x * ψ b x) := by
    intro i
    simp only [rotateMultiField_apply, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  simp_rw [hsq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, orthogonalGroup_sum_col_mul hO a]
  simp [sq]

/-- Longitudinal (uniform) eigenmode $\phi(x) = \psi_0(x)$ associated with the shifted mass
eigenvalue $m_0^2 - k\sigma^2$. -/
@[expose] def longitudinalMode {α : Type*} {k : ℕ} (hk : 1 ≤ k) (ψ : Fin k → α → ℝ) : α → ℝ :=
  ψ ⟨0, hk⟩

lemma longitudinalMode_def {α : Type*} {k : ℕ} (hk : 1 ≤ k) (ψ : Fin k → α → ℝ) :
    longitudinalMode hk ψ = ψ ⟨0, hk⟩ := rfl

@[simp, grind =]
lemma longitudinalMode_apply {α : Type*} {k : ℕ} (hk : 1 ≤ k) (ψ : Fin k → α → ℝ) (x : α) :
    longitudinalMode hk ψ x = ψ ⟨0, hk⟩ x := rfl

/-- Transverse eigenmodes $\phi_a(x) = \psi_{a+1}(x)$ ($a = 0, \dots, k-2$) associated with
the $(k-1)$-fold degenerate mass eigenvalue $m_0^2$. -/
@[expose] def transverseModes {α : Type*} {k : ℕ} (hk : 1 ≤ k) (ψ : Fin k → α → ℝ) :
    Fin (k - 1) → α → ℝ :=
  fun a ↦ ψ ⟨a.val + 1, by omega⟩

lemma transverseModes_def {α : Type*} {k : ℕ} (hk : 1 ≤ k) (ψ : Fin k → α → ℝ) :
    transverseModes hk ψ = fun a ↦ ψ ⟨a.val + 1, by omega⟩ := rfl

@[simp, grind =]
lemma transverseModes_apply {α : Type*} {k : ℕ} (hk : 1 ≤ k) (ψ : Fin k → α → ℝ)
    (a : Fin (k - 1)) (x : α) :
    transverseModes hk ψ a x = ψ ⟨a.val + 1, by omega⟩ x := rfl

/-- Splitting a sum over `Fin k` ($k \ge 1$) into its index-$0$ term and the sum over the
remaining $k - 1$ shifted indices. -/
lemma sum_fin_split_mode {k : ℕ} (hk : 1 ≤ k) (f : Fin k → ℝ) :
    ∑ a : Fin k, f a = f ⟨0, hk⟩ + ∑ a : Fin (k - 1), f ⟨a.val + 1, by omega⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Fin.sum_univ_succ]
  rfl

/-- Splitting a sum of squared mode amplitudes into longitudinal and transverse parts. -/
lemma sum_sq_split_modes {k : ℕ} (hk : 1 ≤ k) (v : Fin k → ℝ) :
    ∑ a : Fin k, v a ^ 2 =
      v ⟨0, hk⟩ ^ 2 + ∑ a : Fin (k - 1), v ⟨a.val + 1, by omega⟩ ^ 2 :=
  sum_fin_split_mode hk (fun a ↦ v a ^ 2)

/-- Replica sum identity $\sum_{i=0}^{k-1} (O\psi)_i(x) = \sqrt{k}\,\phi(x)$ for a
diagonalizing orthogonal matrix $O$. -/
lemma sum_rotateMultiField {α : Type*} {k : ℕ} (hk : 1 ≤ k)
    {O : Matrix (Fin k) (Fin k) ℝ} (hO : IsDiagonalizingOrthogonal k O)
    (ψ : Fin k → α → ℝ) (x : α) :
    ∑ i : Fin k, rotateMultiField k O ψ i x = Real.sqrt k * longitudinalMode hk ψ x := by
  simp only [rotateMultiField_apply, longitudinalMode_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hO.sum_col hk]
  rw [sum_fin_split_mode hk]
  simp

/-- Linearity of the Euclidean Laplacian under orthogonal field rotation:
$\Delta (O\psi)_i(x) = \sum_{a=0}^{k-1} O_{ia} \Delta \psi_a(x)$ for $C^2$ fields $\psi_a$. -/
lemma laplacian_rotateMultiField {d k : ℕ} (O : Matrix (Fin k) (Fin k) ℝ)
    {ψ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ∀ a : Fin k, ContDiff ℝ 2 (ψ a)) (i : Fin k) (x : EuclideanSpace ℝ (Fin d)) :
    Laplacian.laplacian (rotateMultiField k O ψ i) x =
      ∑ a : Fin k, O i a * Laplacian.laplacian (ψ a) x := by
  have hfun : rotateMultiField k O ψ i = fun y ↦ ∑ a : Fin k, O i a • ψ a y := by
    ext y
    simp [rotateMultiField_apply, smul_eq_mul]
  rw [hfun]
  have hsum : ∀ s : Finset (Fin k),
      Laplacian.laplacian (fun y ↦ ∑ a ∈ s, O i a • ψ a y) x =
        ∑ a ∈ s, O i a * Laplacian.laplacian (ψ a) x := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      rw [InnerProductSpace.laplacian_const, Pi.zero_apply]
    | @insert a s ha ih =>
      have hins : (fun y ↦ ∑ b ∈ insert a s, O i b • ψ b y) =
          (O i a • ψ a) + (fun y ↦ ∑ b ∈ s, O i b • ψ b y) := by
        ext y
        simp [Finset.sum_insert ha]
      rw [hins, Finset.sum_insert ha]
      have hcd₁ : ContDiffAt ℝ 2 (O i a • ψ a) x :=
        ((hψ a).contDiffAt).const_smul (O i a)
      have hcd₂ : ContDiffAt ℝ 2 (fun y ↦ ∑ b ∈ s, O i b • ψ b y) x :=
        (ContDiff.sum fun b _ ↦ (hψ b).const_smul (O i b)).contDiffAt
      rw [ContDiffAt.laplacian_add hcd₁ hcd₂,
        InnerProductSpace.laplacian_smul (O i a) (hψ a).contDiffAt, smul_eq_mul, ih]
  exact hsum Finset.univ

/-- Pointwise free-action integrand identity under orthogonal field rotation $\Phi = O\psi$
(Eqs. (15), (16), and (18), `main.tex:393–422`). -/
theorem continuumFreeIntegrand_rotateMultiField {d k : ℕ} (hk : 1 ≤ k)
    {O : Matrix (Fin k) (Fin k) ℝ} (hO : IsDiagonalizingOrthogonal k O)
    (m₀ σ : ℝ) {ψ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ∀ a : Fin k, ContDiff ℝ 2 (ψ a)) (x : EuclideanSpace ℝ (Fin d)) :
    (∑ i : Fin k, (1 / 2 : ℝ) * rotateMultiField k O ψ i x *
        (-Laplacian.laplacian (rotateMultiField k O ψ i) x +
          m₀ ^ 2 * rotateMultiField k O ψ i x) -
      (σ ^ 2 / 2) * ∑ i : Fin k, ∑ i' : Fin k,
        rotateMultiField k O ψ i x * rotateMultiField k O ψ i' x) =
      (1 / 2 : ℝ) * longitudinalMode hk ψ x *
        (-Laplacian.laplacian (longitudinalMode hk ψ) x +
          (m₀ ^ 2 - (k : ℝ) * σ ^ 2) * longitudinalMode hk ψ x) +
      ∑ a : Fin (k - 1), (1 / 2 : ℝ) * transverseModes hk ψ a x *
        (-Laplacian.laplacian (transverseModes hk ψ a) x +
          m₀ ^ 2 * transverseModes hk ψ a x) := by
  have hkin : ∑ i : Fin k, (1 / 2 : ℝ) * rotateMultiField k O ψ i x *
      (-Laplacian.laplacian (rotateMultiField k O ψ i) x +
        m₀ ^ 2 * rotateMultiField k O ψ i x) =
      ∑ a : Fin k, (1 / 2 : ℝ) * ψ a x * (-Laplacian.laplacian (ψ a) x + m₀ ^ 2 * ψ a x) := by
    have hterm : ∀ i : Fin k, (1 / 2 : ℝ) * rotateMultiField k O ψ i x *
        (-Laplacian.laplacian (rotateMultiField k O ψ i) x +
          m₀ ^ 2 * rotateMultiField k O ψ i x) =
        ∑ a : Fin k, ∑ b : Fin k, (O i a * O i b) *
          ((1 / 2 : ℝ) * ψ a x * (-Laplacian.laplacian (ψ b) x + m₀ ^ 2 * ψ b x)) := by
      intro i
      rw [laplacian_rotateMultiField O hψ i x]
      simp only [rotateMultiField_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, orthogonalGroup_sum_col_mul hO.1 a]
    simp
  have hdis : (σ ^ 2 / 2) * ∑ i : Fin k, ∑ i' : Fin k,
      rotateMultiField k O ψ i x * rotateMultiField k O ψ i' x =
      ((k : ℝ) * σ ^ 2 / 2) * longitudinalMode hk ψ x ^ 2 := by
    have hfact : ∑ i : Fin k, ∑ i' : Fin k,
        rotateMultiField k O ψ i x * rotateMultiField k O ψ i' x =
        (∑ i : Fin k, rotateMultiField k O ψ i x) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hfact, sum_rotateMultiField hk hO ψ x, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
    ring
  rw [hkin, hdis, sum_fin_split_mode hk]
  have hlong_eq : longitudinalMode hk ψ = ψ ⟨0, hk⟩ := rfl
  have htrans_eq : ∀ a : Fin (k - 1), transverseModes hk ψ a = ψ ⟨a.val + 1, by omega⟩ :=
    fun _ ↦ rfl
  simp_rw [hlong_eq, htrans_eq]
  ring

/-- Diagonalization of the continuum free $k$-field effective action on $\mathbb{R}^d$
(Eq. (18), `main.tex:417–422`): under $\Phi = O\psi$ with $O \in \mathcal{O}(k)$
having first column $(1/\sqrt{k}, \dots, 1/\sqrt{k})$, the free action decouples into a
longitudinal mode $\phi = \psi_0$ with shifted mass $m_0^2 - k\sigma^2$ and $k - 1$
transverse modes $\phi_a = \psi_{a+1}$ with unshifted mass $m_0^2$. -/
theorem continuumFreeEffectiveAction_diagonalize {d k : ℕ} (hk : 1 ≤ k)
    {O : Matrix (Fin k) (Fin k) ℝ} (hO : IsDiagonalizingOrthogonal k O)
    (m₀ σ : ℝ) {ψ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ∀ a : Fin k, ContDiff ℝ 2 (ψ a))
    (hint_kin : ∀ a : Fin k, Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ψ a x * (-Laplacian.laplacian (ψ a) x + m₀ ^ 2 * ψ a x)))
    (hint_sq : ∀ a : Fin k, Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ψ a x ^ 2)) :
    continuumFreeEffectiveAction d k m₀ σ (rotateMultiField k O ψ) =
      ((1 / 2 : ℝ) * ∫ x, longitudinalMode hk ψ x *
        (-Laplacian.laplacian (longitudinalMode hk ψ) x +
          (m₀ ^ 2 - (k : ℝ) * σ ^ 2) * longitudinalMode hk ψ x)) +
      ∑ a : Fin (k - 1), (1 / 2 : ℝ) * ∫ x, transverseModes hk ψ a x *
        (-Laplacian.laplacian (transverseModes hk ψ a) x +
          m₀ ^ 2 * transverseModes hk ψ a x) := by
  rw [continuumFreeEffectiveAction_apply]
  have hcongr : (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∑ i : Fin k, (1 / 2 : ℝ) * rotateMultiField k O ψ i x *
        (-Laplacian.laplacian (rotateMultiField k O ψ i) x +
          m₀ ^ 2 * rotateMultiField k O ψ i x) -
      (σ ^ 2 / 2) * ∑ i : Fin k, ∑ i' : Fin k,
        rotateMultiField k O ψ i x * rotateMultiField k O ψ i' x) =
      fun x ↦
        ((1 / 2 : ℝ) * longitudinalMode hk ψ x *
          (-Laplacian.laplacian (longitudinalMode hk ψ) x +
            (m₀ ^ 2 - (k : ℝ) * σ ^ 2) * longitudinalMode hk ψ x)) +
        ∑ a : Fin (k - 1), (1 / 2 : ℝ) * transverseModes hk ψ a x *
          (-Laplacian.laplacian (transverseModes hk ψ a) x +
            m₀ ^ 2 * transverseModes hk ψ a x) := by
    ext x
    exact continuumFreeIntegrand_rotateMultiField hk hO m₀ σ hψ x
  rw [hcongr]
  have hlong_eq : longitudinalMode hk ψ = ψ ⟨0, hk⟩ := rfl
  have htrans_eq : ∀ a : Fin (k - 1), transverseModes hk ψ a = ψ ⟨a.val + 1, by omega⟩ :=
    fun _ ↦ rfl
  have hint_long : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (1 / 2 : ℝ) * longitudinalMode hk ψ x *
        (-Laplacian.laplacian (longitudinalMode hk ψ) x +
          (m₀ ^ 2 - (k : ℝ) * σ ^ 2) * longitudinalMode hk ψ x)) := by
    have hrew : (fun x : EuclideanSpace ℝ (Fin d) ↦
        (1 / 2 : ℝ) * longitudinalMode hk ψ x *
          (-Laplacian.laplacian (longitudinalMode hk ψ) x +
            (m₀ ^ 2 - (k : ℝ) * σ ^ 2) * longitudinalMode hk ψ x)) =
        fun x ↦ (1 / 2 : ℝ) * (ψ ⟨0, hk⟩ x *
          (-Laplacian.laplacian (ψ ⟨0, hk⟩) x + m₀ ^ 2 * ψ ⟨0, hk⟩ x)) -
          ((k : ℝ) * σ ^ 2 / 2) * (ψ ⟨0, hk⟩ x ^ 2) := by
      ext x
      rw [hlong_eq]
      ring
    rw [hrew]
    exact ((hint_kin ⟨0, hk⟩).const_mul (1 / 2 : ℝ)).sub
      ((hint_sq ⟨0, hk⟩).const_mul ((k : ℝ) * σ ^ 2 / 2))
  have hint_trans : ∀ a : Fin (k - 1), Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (1 / 2 : ℝ) * transverseModes hk ψ a x *
        (-Laplacian.laplacian (transverseModes hk ψ a) x +
          m₀ ^ 2 * transverseModes hk ψ a x)) := by
    intro a
    have hrew : (fun x : EuclideanSpace ℝ (Fin d) ↦
        (1 / 2 : ℝ) * transverseModes hk ψ a x *
          (-Laplacian.laplacian (transverseModes hk ψ a) x +
            m₀ ^ 2 * transverseModes hk ψ a x)) =
        fun x ↦ (1 / 2 : ℝ) * (ψ ⟨a.val + 1, by omega⟩ x *
          (-Laplacian.laplacian (ψ ⟨a.val + 1, by omega⟩) x +
            m₀ ^ 2 * ψ ⟨a.val + 1, by omega⟩ x)) := by
      ext x
      rw [htrans_eq]
      ring
    rw [hrew]
    exact (hint_kin ⟨a.val + 1, by omega⟩).const_mul (1 / 2 : ℝ)
  have hint_trans_gen : ∀ s : Finset (Fin (k - 1)), Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∑ a ∈ s, (1 / 2 : ℝ) * transverseModes hk ψ a x *
        (-Laplacian.laplacian (transverseModes hk ψ a) x +
          m₀ ^ 2 * transverseModes hk ψ a x)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hint_trans a).add ih
  have hint_int_gen : ∀ s : Finset (Fin (k - 1)),
      ∫ x : EuclideanSpace ℝ (Fin d), ∑ a ∈ s, (1 / 2 : ℝ) * transverseModes hk ψ a x *
        (-Laplacian.laplacian (transverseModes hk ψ a) x +
          m₀ ^ 2 * transverseModes hk ψ a x) =
      ∑ a ∈ s, ∫ x : EuclideanSpace ℝ (Fin d), (1 / 2 : ℝ) * transverseModes hk ψ a x *
        (-Laplacian.laplacian (transverseModes hk ψ a) x +
          m₀ ^ 2 * transverseModes hk ψ a x) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [MeasureTheory.integral_add (hint_trans a) (hint_trans_gen s), ih]
  rw [MeasureTheory.integral_add hint_long (hint_trans_gen Finset.univ),
    hint_int_gen Finset.univ]
  simp_rw [mul_assoc (1 / 2 : ℝ), MeasureTheory.integral_const_mul]

/-- Diagonalization of the continuum $\mathcal{O}(k)$-symmetric bounding action
$S_{\mathrm{U}}^{(k)}(O\psi, 0) = S_{\#}^{(k)}(\phi, \phi_a)$ in the source-free regime. -/
theorem continuumUpperAction_rotateMultiField_zero_source {d k : ℕ} (hk : 1 ≤ k)
    {O : Matrix (Fin k) (Fin k) ℝ} (hO : IsDiagonalizingOrthogonal k O)
    (m₀ lam₀ σ : ℝ) {ψ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ∀ a : Fin k, ContDiff ℝ 2 (ψ a)) :
    continuumUpperAction d k m₀ lam₀ σ (rotateMultiField k O ψ) 0 =
      continuumDiagonalizedBoundAction d k m₀ lam₀ σ
        (longitudinalMode hk ψ) (transverseModes hk ψ) := by
  rw [continuumUpperAction_apply, continuumDiagonalizedBoundAction_apply]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hfree := continuumFreeIntegrand_rotateMultiField hk hO m₀ σ hψ x
  have hnorm : ∑ i : Fin k, rotateMultiField k O ψ i x ^ 2 =
      longitudinalMode hk ψ x ^ 2 + ∑ a : Fin (k - 1), transverseModes hk ψ a x ^ 2 := by
    rw [sum_sq_rotateMultiField hO.1 ψ x, sum_sq_split_modes hk]
    rfl
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero]
  linarith [congrArg (fun u ↦ (lam₀ / 24) * u ^ 2) hnorm]

/-- Diagonalization of the lattice free $k$-field effective action on a finite domain $\Lambda$:
under $\Phi = O\psi$ with a diagonalizing orthogonal matrix $O$, the kinetic and disorder
quadratic terms decouple into the longitudinal mode $\phi = \psi_0$ with shifted mass
$-k\sigma^2$ and the $k - 1$ transverse modes $\phi_a = \psi_{a+1}$. -/
theorem latticeFreeEffectiveAction_diagonalize {Λ : Type*} [Fintype Λ] {k : ℕ} (hk : 1 ≤ k)
    {O : Matrix (Fin k) (Fin k) ℝ} (hO : IsDiagonalizingOrthogonal k O)
    (K : Matrix Λ Λ ℝ) (σ : ℝ) (ψ : Fin k → Λ → ℝ) :
    (1 / 2 : ℝ) * ∑ i : Fin k, ∑ x : Λ, ∑ y : Λ,
        rotateMultiField k O ψ i x * K x y * rotateMultiField k O ψ i y -
      (σ ^ 2 / 2) * ∑ x : Λ, (∑ i : Fin k, rotateMultiField k O ψ i x) ^ 2 =
      (1 / 2 : ℝ) * ∑ x : Λ, ∑ y : Λ,
          longitudinalMode hk ψ x * K x y * longitudinalMode hk ψ y -
        ((k : ℝ) * σ ^ 2 / 2) * ∑ x : Λ, longitudinalMode hk ψ x ^ 2 +
        (1 / 2 : ℝ) * ∑ a : Fin (k - 1), ∑ x : Λ, ∑ y : Λ,
          transverseModes hk ψ a x * K x y * transverseModes hk ψ a y := by
  have hkin : ∑ i : Fin k, ∑ x : Λ, ∑ y : Λ,
      rotateMultiField k O ψ i x * K x y * rotateMultiField k O ψ i y =
      ∑ a : Fin k, ∑ x : Λ, ∑ y : Λ, ψ a x * K x y * ψ a y := by
    have hterm : ∀ i : Fin k, ∑ x : Λ, ∑ y : Λ,
        rotateMultiField k O ψ i x * K x y * rotateMultiField k O ψ i y =
        ∑ a : Fin k, ∑ b : Fin k, (O i a * O i b) *
          (∑ x : Λ, ∑ y : Λ, ψ a x * K x y * ψ b y) := by
      intro i
      simp only [rotateMultiField_apply]
      have hxy : ∀ x y : Λ, (∑ a : Fin k, O i a * ψ a x) * K x y *
          (∑ b : Fin k, O i b * ψ b y) =
          ∑ a : Fin k, ∑ b : Fin k, (O i a * O i b) * (ψ a x * K x y * ψ b y) := by
        intro x y
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        ring
      simp_rw [hxy, Finset.sum_comm (s := (Finset.univ : Finset Λ))
        (t := (Finset.univ : Finset (Fin k)))]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, orthogonalGroup_sum_col_mul hO.1 a]
    simp
  have hdis : (σ ^ 2 / 2) * ∑ x : Λ, (∑ i : Fin k, rotateMultiField k O ψ i x) ^ 2 =
      ((k : ℝ) * σ ^ 2 / 2) * ∑ x : Λ, longitudinalMode hk ψ x ^ 2 := by
    simp_rw [sum_rotateMultiField hk hO ψ, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k),
      ← Finset.mul_sum]
    ring
  rw [hkin, hdis, sum_fin_split_mode hk, mul_add]
  simp only [longitudinalMode_apply, transverseModes_apply]
  ring

/-- Diagonalization of the lattice $\mathcal{O}(k)$-symmetric bounding action
$S_{\mathrm{U},\Lambda}^{(k)}(O\psi, 0) = S_{\#,\Lambda}^{(k)}(\phi, \phi_a)$ in the
source-free regime. -/
theorem latticeUpperAction_rotateMultiField_zero_source {Λ : Type*} [Fintype Λ] {k : ℕ}
    (hk : 1 ≤ k) {O : Matrix (Fin k) (Fin k) ℝ} (hO : IsDiagonalizingOrthogonal k O)
    (K : Matrix Λ Λ ℝ) (lam₀ σ : ℝ) (ψ : Fin k → Λ → ℝ) :
    latticeUpperAction k K lam₀ σ (rotateMultiField k O ψ) 0 =
      latticeDiagonalizedBoundAction k K lam₀ σ
        (longitudinalMode hk ψ) (transverseModes hk ψ) := by
  rw [latticeUpperAction_apply, latticeDiagonalizedBoundAction_apply]
  have hfree := latticeFreeEffectiveAction_diagonalize hk hO K σ ψ
  have hnorm : ∀ x : Λ, ∑ i : Fin k, rotateMultiField k O ψ i x ^ 2 =
      longitudinalMode hk ψ x ^ 2 + ∑ a : Fin (k - 1), transverseModes hk ψ a x ^ 2 := by
    intro x
    rw [sum_sq_rotateMultiField hO.1 ψ x, sum_sq_split_modes hk]
    rfl
  have hzero : (∑ i : Fin k, ∑ x : Λ, rotateMultiField k O ψ i x * (0 : Λ → ℝ) x) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun x _ ↦ by rw [Pi.zero_apply, mul_zero]
  rw [hzero, sub_zero]
  simp_rw [hnorm]
  linarith

/-! ### Orthogonal Jacobian Determinant and Functional Measure Preservation -/

/-- Every orthogonal matrix $O \in \mathcal{O}(k)$ has unit Jacobian determinant $|\det O| = 1$
(`main.tex` line 425). -/
theorem abs_det_orthogonalGroup_eq_one {k : ℕ} {O : Matrix (Fin k) (Fin k) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin k) ℝ) :
    |O.det| = 1 := by
  have hsq : O.det ^ 2 = 1 := by
    calc O.det ^ 2 = Oᵀ.det * O.det := by rw [Matrix.det_transpose, sq]
      _ = (Oᵀ * O).det := (Matrix.det_mul Oᵀ O).symm
      _ = (1 : Matrix (Fin k) (Fin k) ℝ).det := by rw [orthogonalGroup_transpose_mul_self hO]
      _ = 1 := Matrix.det_one
  rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]

/-- Linear isometry equivalence on $\mathbb{R}^k$ (`EuclideanSpace ℝ (Fin k)`) induced by an
orthogonal matrix $O \in \mathcal{O}(k)$. -/
noncomputable def orthogonalVecIsometry {k : ℕ} {O : Matrix (Fin k) (Fin k) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin k) ℝ) :
    EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k) where
  toFun v := WithLp.toLp 2 (fun i : Fin k ↦ ∑ a : Fin k, O i a * v.ofLp a)
  invFun w := WithLp.toLp 2 (fun a : Fin k ↦ ∑ i : Fin k, O i a * w.ofLp i)
  map_add' u v := by
    ext i
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    ext i
    simp [Finset.mul_sum, mul_left_comm]
  left_inv v := by
    ext a
    have hterm : ∀ i : Fin k, O i a * ∑ b : Fin k, O i b * v.ofLp b =
        ∑ b : Fin k, (O i a * O i b) * v.ofLp b := by
      intro i
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    change ∑ i : Fin k, O i a * ∑ b : Fin k, O i b * v.ofLp b = v.ofLp a
    simp_rw [hterm]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, orthogonalGroup_sum_col_mul hO a]
    simp
  right_inv w := by
    ext i
    have hterm : ∀ a : Fin k, O i a * ∑ j : Fin k, O j a * w.ofLp j =
        ∑ j : Fin k, (O i a * O j a) * w.ofLp j := by
      intro a
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    change ∑ a : Fin k, O i a * ∑ j : Fin k, O j a * w.ofLp j = w.ofLp i
    simp_rw [hterm]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, orthogonalGroup_sum_row_mul hO i]
    simp
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    have hsq : ∀ i : Fin k, (∑ a : Fin k, O i a * v.ofLp a) ^ 2 =
        ∑ a : Fin k, ∑ b : Fin k, (O i a * O i b) * (v.ofLp a * v.ofLp b) := by
      intro i
      simp only [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    change ∑ i : Fin k, (∑ a : Fin k, O i a * v.ofLp a) ^ 2 = ∑ a : Fin k, v.ofLp a ^ 2
    simp_rw [hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, orthogonalGroup_sum_col_mul hO a]
    simp [sq]

@[simp, grind =]
lemma orthogonalVecIsometry_apply {k : ℕ} {O : Matrix (Fin k) (Fin k) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin k) ℝ) (v : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    (orthogonalVecIsometry hO v).ofLp i = ∑ a : Fin k, O i a * v.ofLp a := by rfl

@[simp, grind =]
lemma orthogonalVecIsometry_symm_apply {k : ℕ} {O : Matrix (Fin k) (Fin k) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin k) ℝ) (w : EuclideanSpace ℝ (Fin k)) (a : Fin k) :
    ((orthogonalVecIsometry hO).symm w).ofLp a = ∑ i : Fin k, O i a * w.ofLp i := by rfl

/-- Single-site orthogonal linear transformation $v \mapsto O v$ preserves Lebesgue measure
on `Fin k → ℝ`. -/
theorem measurePreserving_orthogonalVec {k : ℕ} {O : Matrix (Fin k) (Fin k) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin k) ℝ) :
    MeasurePreserving (fun v : Fin k → ℝ ↦ fun i : Fin k ↦ ∑ a : Fin k, O i a * v a)
      volume volume := by
  have h1 : MeasurePreserving (@WithLp.toLp 2 (Fin k → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin k)
  have h2 : MeasurePreserving (orthogonalVecIsometry hO) volume volume :=
    LinearIsometryEquiv.measurePreserving (orthogonalVecIsometry hO)
  have h3 : MeasurePreserving (@WithLp.ofLp 2 (Fin k → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin k)
  have hcomp := h3.comp (h2.comp h1)
  have heq : (WithLp.ofLp ∘ ⇑(orthogonalVecIsometry hO) ∘ WithLp.toLp 2) =
      fun (v : Fin k → ℝ) (i : Fin k) ↦ ∑ a : Fin k, O i a * v a := by
    ext v i
    rfl
  rwa [heq] at hcomp

private def swapFinMeasurableEquiv (k : ℕ) (Λ : Type*) :
    (Fin k → Λ → ℝ) ≃ᵐ (Λ → Fin k → ℝ) where
  toEquiv := Equiv.piComm (fun _ _ ↦ ℝ)
  measurable_toFun := measurable_pi_iff.mpr fun x ↦
    measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply x).comp (measurable_pi_apply i)
  measurable_invFun := measurable_pi_iff.mpr fun i ↦
    measurable_pi_iff.mpr fun x ↦ (measurable_pi_apply i).comp (measurable_pi_apply x)

private theorem volume_preserving_swapFinMeasurableEquiv (k : ℕ) (Λ : Type*) [Fintype Λ] :
    MeasurePreserving (swapFinMeasurableEquiv k Λ) volume volume := by
  induction k with
  | zero =>
    refine ⟨(swapFinMeasurableEquiv 0 Λ).measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
    rw [(swapFinMeasurableEquiv 0 Λ).map_apply]
    by_cases hne : ∀ x : Λ, (0 : Fin 0 → ℝ) ∈ s x
    · have hpre : (swapFinMeasurableEquiv 0 Λ) ⁻¹' (Set.univ.pi s) = Set.univ := by
        ext ψ
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, iff_true]
        intro x
        convert hne x using 1
      have hsx : ∀ x : Λ, s x = Set.univ := by
        intro x
        ext v
        simp only [Set.mem_univ, iff_true]
        convert hne x using 1
      simp_rw [hsx]
      have h1 : (volume : Measure (Fin 0 → Λ → ℝ)) Set.univ = 1 := by
        change (Measure.pi fun _ : Fin 0 ↦ (volume : Measure (Λ → ℝ))) Set.univ = 1
        simp
      have h2 : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
        change (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ = 1
        simp
      simp_rw [h2]
      rw [hpre, h1]
      simp
    · push Not at hne
      obtain ⟨x₀, hx₀⟩ := hne
      have hpre : (swapFinMeasurableEquiv 0 Λ) ⁻¹' (Set.univ.pi s) = ∅ := by
        ext ψ
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
          Set.mem_empty_iff_false, iff_false]
        intro hmem
        apply hx₀
        convert hmem x₀ using 1
      have hsx₀ : s x₀ = ∅ := by
        ext v
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hv
        apply hx₀
        convert hv using 1
      rw [hpre, measure_empty, Finset.prod_eq_zero (Finset.mem_univ x₀)]
      simp [hsx₀]
  | succ n ih =>
    have h1 : MeasurePreserving
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Λ → ℝ) 0) volume volume :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ Λ → ℝ) 0
    have h2 : MeasurePreserving
        (Prod.map (id : (Λ → ℝ) → (Λ → ℝ)) ⇑(swapFinMeasurableEquiv n Λ)) volume volume :=
      (MeasurePreserving.id volume).prod ih
    have h3 : MeasurePreserving
        (MeasurableEquiv.arrowProdEquivProdArrow ℝ (Fin n → ℝ) Λ).symm volume volume :=
      (MeasureTheory.volume_measurePreserving_arrowProdEquivProdArrow ℝ (Fin n → ℝ) Λ).symm
    have h4 : MeasurePreserving
        (fun (g : Λ → ℝ × (Fin n → ℝ)) (x : Λ) ↦
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm (g x))
        volume volume :=
      MeasureTheory.volume_preserving_pi fun _ : Λ ↦
        (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
    have hcomp := h4.comp (h3.comp (h2.comp h1))
    have heq : ((fun (g : Λ → ℝ × (Fin n → ℝ)) (x : Λ) ↦
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm (g x)) ∘
        ⇑(MeasurableEquiv.arrowProdEquivProdArrow ℝ (Fin n → ℝ) Λ).symm ∘
        Prod.map (id : (Λ → ℝ) → (Λ → ℝ)) ⇑(swapFinMeasurableEquiv n Λ) ∘
        ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Λ → ℝ) 0)) =
        ⇑(swapFinMeasurableEquiv (n + 1) Λ) := by
      ext ψ x i
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro j
        rfl
    rwa [heq] at hcomp

/-- Lebesgue measure preservation of the lattice functional integral under an orthogonal
replica-space field rotation $\Phi \mapsto O\Phi$ (`main.tex` line 425). -/
theorem measurePreserving_orthogonalFieldTransform {Λ : Type*} [Fintype Λ] {k : ℕ}
    {O : Matrix (Fin k) (Fin k) ℝ} (hO : O ∈ Matrix.orthogonalGroup (Fin k) ℝ) :
    MeasurePreserving (rotateMultiField (α := Λ) k O) volume volume := by
  have hswap1 : MeasurePreserving (swapFinMeasurableEquiv k Λ) volume volume :=
    volume_preserving_swapFinMeasurableEquiv k Λ
  have hsite : MeasurePreserving
      (fun (ψ : Λ → Fin k → ℝ) (x : Λ) (i : Fin k) ↦ ∑ a : Fin k, O i a * ψ x a)
      volume volume :=
    MeasureTheory.volume_preserving_pi (fun _ : Λ ↦ measurePreserving_orthogonalVec hO)
  have hswap2 : MeasurePreserving (swapFinMeasurableEquiv k Λ).symm volume volume :=
    (volume_preserving_swapFinMeasurableEquiv k Λ).symm
  have hcomp := hswap2.comp (hsite.comp hswap1)
  have heq : (⇑(swapFinMeasurableEquiv k Λ).symm ∘
      (fun (ψ : Λ → Fin k → ℝ) (x : Λ) (i : Fin k) ↦ ∑ a : Fin k, O i a * ψ x a) ∘
      ⇑(swapFinMeasurableEquiv k Λ)) = rotateMultiField (α := Λ) k O := by
    ext ψ i x
    rfl
  rwa [heq] at hcomp

end

end Papers.arxiv_2408_14184
