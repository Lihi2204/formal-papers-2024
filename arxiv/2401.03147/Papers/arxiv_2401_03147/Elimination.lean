module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingyi Fu, Min Tang, "A fast offline/online
   forward solver for stationary transport equation with multiple inflow boundary conditions and
   varying coefficients", arXiv:2401.03147v1, https://arxiv.org/abs/2401.03147v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.LinearAlgebra.InPlaceLU

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# QR Left-Nullspace Block Elimination and PLU Local-System Solvers

Develops the block linear-algebra primitives underlying Sections 3 and 4 of `arXiv:2401.03147v1`:

1. **QR left-nullspace elimination and exact solvability**: for `G : Matrix (Fin (p + r)) (Fin n) ℝ`
   with `n ≤ p`, the last `r` rows `L` of `Qᵀ` in `G = Q * R` satisfy `L * G = 0` and
   `L *ᵥ (G *ᵥ x) = 0`; when `p = n` and `ker G = {0}`, `(∃ x, G *ᵥ x = rhs) ↔ L *ᵥ rhs = 0`.
2. **2-block and 4-block row partitions**: splitting `L` across `[A; M]` (Section 3.1) and
   `[B; D; A; M]` (Section 4.1) yields exact bidirectional reduced constraints
   `(W * A_next) *ᵥ y = rhs'` whenever the stacked local block has trivial kernel.
3. **PLU local factorization**: connecting `Matrix.exists_isTransposeLU` to `P * M = L * U` with
   `M *ᵥ x = b ↔ (L * U) *ᵥ x = P *ᵥ b`.

## Main declarations

- `Papers.arxiv_2401_03147.isUnit_of_mulVec_eq_zero`: square real matrix with trivial kernel is a
  unit (`IsUnit M`).
- `Papers.arxiv_2401_03147.QRNullElim`, `Papers.arxiv_2401_03147.exists_qrNullElim`,
  `Papers.arxiv_2401_03147.QRNullElim.exists_mulVec_iff_leftRows_mulVec_eq_zero`.
- `Papers.arxiv_2401_03147.stackVec2`, `Papers.arxiv_2401_03147.stackMat2`,
  `Papers.arxiv_2401_03147.stackVec4`, `Papers.arxiv_2401_03147.stackMat4`,
  `Papers.arxiv_2401_03147.stackMat2_mulVec_eq_iff`,
  `Papers.arxiv_2401_03147.stackMat4_mulVec_eq_iff`.
- `Papers.arxiv_2401_03147.TwoBlockQRElim`, `Papers.arxiv_2401_03147.exists_twoBlockQRElim`,
  `Papers.arxiv_2401_03147.TwoBlockQRElim.elim_eq`,
  `Papers.arxiv_2401_03147.TwoBlockQRElim.elim_iff`.
- `Papers.arxiv_2401_03147.FourBlockQRElim`, `Papers.arxiv_2401_03147.exists_fourBlockQRElim`,
  `Papers.arxiv_2401_03147.FourBlockQRElim.elim_eq`,
  `Papers.arxiv_2401_03147.FourBlockQRElim.elim_iff`.
- `Papers.arxiv_2401_03147.PLUFactor`, `Papers.arxiv_2401_03147.exists_pluFactor`,
  `Papers.arxiv_2401_03147.PLUFactor.P_def`, `Papers.arxiv_2401_03147.PLUFactor.mulVec_eq_iff`.

## Source correspondence

- Section 3.1: `Papers.arxiv_2401_03147.TwoBlockQRElim`,
  `Papers.arxiv_2401_03147.exists_twoBlockQRElim`,
  `Papers.arxiv_2401_03147.TwoBlockQRElim.elim_eq`,
  `Papers.arxiv_2401_03147.TwoBlockQRElim.elim_iff`.
- Section 3.2 & 4.2 (`P_i M_i = L_i U_i`): `Papers.arxiv_2401_03147.PLUFactor`,
  `Papers.arxiv_2401_03147.exists_pluFactor`, `Papers.arxiv_2401_03147.PLUFactor.mulVec_eq_iff`.
- Section 4.1:
  `Papers.arxiv_2401_03147.FourBlockQRElim`, `Papers.arxiv_2401_03147.exists_fourBlockQRElim`,
  `Papers.arxiv_2401_03147.FourBlockQRElim.elim_eq`,
  `Papers.arxiv_2401_03147.FourBlockQRElim.elim_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2401_03147

/-! ### 1. Full QR Left-Nullspace Elimination and Exact Solvability -/

/-- Over `ℝ`, a square matrix `M` with trivial kernel (`∀ x, M *ᵥ x = 0 → x = 0`) is invertible. -/
theorem isUnit_of_mulVec_eq_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hinj : ∀ x : Fin n → ℝ, M *ᵥ x = 0 → x = 0) : IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hv_ne (hinj v hv_zero)

/-- Bundled full QR left-nullspace elimination for a `(p + r) × n` real matrix `G` (`G = Q * R`
with `Q ∈ unitaryGroup (Fin (p + r)) ℝ` and `R` upper trapezoidal). -/
structure QRNullElim {p r n : ℕ} (G : Matrix (Fin (p + r)) (Fin n) ℝ) where
  /-- Orthogonal factor `Q ∈ O(p + r)`. -/
  Q : Matrix (Fin (p + r)) (Fin (p + r)) ℝ
  /-- Orthogonality proof `Q ∈ unitaryGroup (Fin (p + r)) ℝ`. -/
  hQ : Q ∈ Matrix.unitaryGroup (Fin (p + r)) ℝ
  /-- Upper-trapezoidal factor `R`. -/
  R : Matrix (Fin (p + r)) (Fin n) ℝ
  /-- Upper-trapezoidal witness for `R`. -/
  hR : R.IsUpperTrapezoidal
  /-- Factorization equality `G = Q * R`. -/
  hQR : G = Q * R

namespace QRNullElim

section
variable {p r n : ℕ} {G : Matrix (Fin (p + r)) (Fin n) ℝ} (qr : QRNullElim G)

/-- Bottom `r` rows of `Qᵀ` (of size `r × (p + r)`), forming the left-nullspace annihilator. -/
def leftRows : Matrix (Fin r) (Fin (p + r)) ℝ := Matrix.of fun i j ↦ qr.Q j ⟨p + i.val, by omega⟩

/-- Definitional unfolding of `QRNullElim.leftRows`. -/
theorem leftRows_def : qr.leftRows = Matrix.of fun i j ↦ qr.Q j ⟨p + i.val, by omega⟩ := rfl

/-- Entrywise evaluation of `QRNullElim.leftRows`. -/
@[simp, grind =] theorem leftRows_apply (i : Fin r) (j : Fin (p + r)) :
    qr.leftRows i j = qr.Q j ⟨p + i.val, by omega⟩ := rfl

end

/-- In a real unitary matrix `Q`, `Qᵀ * Q = 1`. -/
theorem transpose_mul_self {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin m) ℝ) : Qᵀ * Q = 1 := by
  have h := Matrix.mem_unitaryGroup_iff'.mp hQ
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

/-- In a real unitary matrix `Q`, `Q * Qᵀ = 1`. -/
theorem mul_transpose_self {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin m) ℝ) : Q * Qᵀ = 1 := by
  have h := Matrix.mem_unitaryGroup_iff.mp hQ
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

/-- For `n ≤ p`, the bottom `r` rows of `R` vanish because `R` is upper trapezoidal. -/
theorem bottom_R_eq_zero {p r n : ℕ} (hnp : n ≤ p) {G : Matrix (Fin (p + r)) (Fin n) ℝ}
    (qr : QRNullElim G) (i : Fin r) (j : Fin n) :
    qr.R ⟨p + i.val, by omega⟩ j = 0 :=
  (Matrix.isUpperTrapezoidal_iff.mp qr.hR) ⟨p + i.val, by omega⟩ j (by simp; omega)

/-- Left-nullspace annihilation identity: `qr.leftRows * G = 0` whenever `n ≤ p`. -/
theorem mul_eq_zero {p r n : ℕ} (hnp : n ≤ p) {G : Matrix (Fin (p + r)) (Fin n) ℝ}
    (qr : QRNullElim G) : qr.leftRows * G = 0 := by
  ext i j
  have hRG : qr.R = qr.Qᵀ * G := by
    calc qr.R = 1 * qr.R := (Matrix.one_mul _).symm
      _ = (qr.Qᵀ * qr.Q) * qr.R := by rw [transpose_mul_self qr.hQ]
      _ = qr.Qᵀ * (qr.Q * qr.R) := Matrix.mul_assoc _ _ _
      _ = qr.Qᵀ * G := by rw [← qr.hQR]
  have hent : (qr.leftRows * G) i j = qr.R ⟨p + i.val, by omega⟩ j := by
    rw [hRG, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [leftRows_apply, Matrix.transpose_apply]
  rw [hent, qr.bottom_R_eq_zero hnp i j, Matrix.zero_apply]

/-- Vector form of left-nullspace elimination: `qr.leftRows *ᵥ (G *ᵥ x) = 0`. -/
theorem mulVec_mulVec_eq_zero {p r n : ℕ} (hnp : n ≤ p) {G : Matrix (Fin (p + r)) (Fin n) ℝ}
    (qr : QRNullElim G) (x : Fin n → ℝ) : qr.leftRows *ᵥ (G *ᵥ x) = 0 := by
  rw [Matrix.mulVec_mulVec, qr.mul_eq_zero hnp, Matrix.zero_mulVec]

/-- Exact QR left-nullspace solvability criterion for `(n + r) × n` systems with trivial kernel:
`∃ x, G *ᵥ x = rhs` holds if and only if `qr.leftRows *ᵥ rhs = 0`. -/
theorem exists_mulVec_iff_leftRows_mulVec_eq_zero {n r : ℕ}
    {G : Matrix (Fin (n + r)) (Fin n) ℝ} (qr : QRNullElim G)
    (hinj : ∀ x : Fin n → ℝ, G *ᵥ x = 0 → x = 0) (rhs : Fin (n + r) → ℝ) :
    (∃ x : Fin n → ℝ, G *ᵥ x = rhs) ↔ qr.leftRows *ᵥ rhs = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    exact qr.mulVec_mulVec_eq_zero (le_refl n) x
  · intro hrhs
    let Rtop : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ qr.R (Fin.castAdd r i) j
    have hR_natAdd : ∀ (i : Fin r) (j : Fin n), qr.R (Fin.natAdd n i) j = 0 := fun i j ↦ by
      have hidx : (Fin.natAdd n i : Fin (n + r)) = ⟨n + i.val, by omega⟩ := Fin.ext (by simp)
      rw [hidx]; exact qr.bottom_R_eq_zero (le_refl n) i j
    have hRtop_inj : ∀ v : Fin n → ℝ, Rtop *ᵥ v = 0 → v = 0 := fun v hv ↦ by
      have hRv : qr.R *ᵥ v = 0 := by
        ext k
        refine Fin.addCases (fun i ↦ congrFun hv i) (fun i ↦ ?_) k
        simp [Matrix.mulVec, dotProduct, hR_natAdd]
      apply hinj v
      rw [qr.hQR, ← Matrix.mulVec_mulVec, hRv, Matrix.mulVec_zero]
    have hdet : IsUnit Rtop.det :=
      (Matrix.isUnit_iff_isUnit_det Rtop).mp (isUnit_of_mulVec_eq_zero hRtop_inj)
    let y : Fin (n + r) → ℝ := qr.Qᵀ *ᵥ rhs
    let ytop : Fin n → ℝ := fun i ↦ y (Fin.castAdd r i)
    let x : Fin n → ℝ := Rtop⁻¹ *ᵥ ytop
    have hRtop_x : Rtop *ᵥ x = ytop := by
      dsimp only [x]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Rtop hdet, Matrix.one_mulVec]
    have hRx : qr.R *ᵥ x = y := by
      ext k
      refine Fin.addCases (fun i ↦ congrFun hRtop_x i) (fun i ↦ ?_) k
      have hzeroR : (qr.R *ᵥ x) (Fin.natAdd n i) = 0 := by
        simp [Matrix.mulVec, dotProduct, hR_natAdd]
      have hy_bot : y (Fin.natAdd n i) = (qr.leftRows *ᵥ rhs) i := by
        dsimp only [y]
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, leftRows_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hidx : (Fin.natAdd n i : Fin (n + r)) = ⟨n + i.val, by omega⟩ := Fin.ext (by simp)
        rw [hidx]
      rw [hzeroR, hy_bot, congrFun hrhs i, Pi.zero_apply]
    refine ⟨x, ?_⟩
    calc G *ᵥ x = (qr.Q * qr.R) *ᵥ x := congrArg (· *ᵥ x) qr.hQR
      _ = qr.Q *ᵥ (qr.R *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = qr.Q *ᵥ (qr.Qᵀ *ᵥ rhs) := by rw [hRx]
      _ = (qr.Q * qr.Qᵀ) *ᵥ rhs := Matrix.mulVec_mulVec _ _ _
      _ = 1 *ᵥ rhs := by rw [mul_transpose_self qr.hQ]
      _ = rhs := Matrix.one_mulVec rhs

end QRNullElim

/-- Unconditional existence of `QRNullElim G` via Householder QR (`Matrix.exists_qr_factorization`).
-/
theorem exists_qrNullElim {p r n : ℕ} (G : Matrix (Fin (p + r)) (Fin n) ℝ) :
    Nonempty (QRNullElim G) := by
  obtain ⟨Q, hQ, R, hR, _, hQR⟩ := Matrix.exists_qr_factorization G
  exact ⟨⟨Q, hQ, R, hR, hQR⟩⟩

/-! ### 2. Stacked Block Indexing Helpers and 1D / 2D QR Sweep Structures -/

section StackHelpers
variable {m₁ m₂ m₃ m₄ n : ℕ} {α : Type*}

/-- Concatenate two `Fin`-indexed vectors `[v₁; v₂] : Fin (m₁ + m₂) → α`. -/
def stackVec2 (v₁ : Fin m₁ → α) (v₂ : Fin m₂ → α) : Fin (m₁ + m₂) → α := Fin.append v₁ v₂

/-- Definitional unfolding of `stackVec2` as `Fin.append`. -/
theorem stackVec2_def (v₁ : Fin m₁ → α) (v₂ : Fin m₂ → α) : stackVec2 v₁ v₂ = Fin.append v₁ v₂ :=
  rfl

/-- Concatenate two row-aligned matrices `[A₁; A₂]` vertically. -/
def stackMat2 (A₁ : Matrix (Fin m₁) (Fin n) α) (A₂ : Matrix (Fin m₂) (Fin n) α) :
    Matrix (Fin (m₁ + m₂)) (Fin n) α := Matrix.of (Fin.append A₁ A₂)

/-- Definitional unfolding of `stackMat2`. -/
theorem stackMat2_def (A₁ : Matrix (Fin m₁) (Fin n) α) (A₂ : Matrix (Fin m₂) (Fin n) α) :
    stackMat2 A₁ A₂ = Matrix.of (Fin.append A₁ A₂) := rfl

/-- Concatenate four `Fin`-indexed vectors `[v₁; v₂; v₃; v₄]`. -/
def stackVec4 (v₁ : Fin m₁ → α) (v₂ : Fin m₂ → α) (v₃ : Fin m₃ → α) (v₄ : Fin m₄ → α) :
    Fin (((m₁ + m₂) + m₃) + m₄) → α := Fin.append (Fin.append (Fin.append v₁ v₂) v₃) v₄

/-- Definitional unfolding of `stackVec4` as nested `Fin.append`. -/
theorem stackVec4_def (v₁ : Fin m₁ → α) (v₂ : Fin m₂ → α) (v₃ : Fin m₃ → α) (v₄ : Fin m₄ → α) :
    stackVec4 v₁ v₂ v₃ v₄ = Fin.append (Fin.append (Fin.append v₁ v₂) v₃) v₄ := rfl

/-- Concatenate four row-aligned matrices `[A₁; A₂; A₃; A₄]` vertically. -/
def stackMat4 (A₁ : Matrix (Fin m₁) (Fin n) α) (A₂ : Matrix (Fin m₂) (Fin n) α)
    (A₃ : Matrix (Fin m₃) (Fin n) α) (A₄ : Matrix (Fin m₄) (Fin n) α) :
    Matrix (Fin (((m₁ + m₂) + m₃) + m₄)) (Fin n) α :=
  Matrix.of (Fin.append (Fin.append (Fin.append A₁ A₂) A₃) A₄)

/-- Definitional unfolding of `stackMat4`. -/
theorem stackMat4_def (A₁ : Matrix (Fin m₁) (Fin n) α) (A₂ : Matrix (Fin m₂) (Fin n) α)
    (A₃ : Matrix (Fin m₃) (Fin n) α) (A₄ : Matrix (Fin m₄) (Fin n) α) :
    stackMat4 A₁ A₂ A₃ A₄ = Matrix.of (Fin.append (Fin.append (Fin.append A₁ A₂) A₃) A₄) := rfl

/-- Evaluation of `stackVec2` on the top `m₁` indices. -/
@[simp, grind =] theorem stackVec2_castAdd (v₁ : Fin m₁ → α) (v₂ : Fin m₂ → α) (i : Fin m₁) :
    stackVec2 v₁ v₂ (Fin.castAdd m₂ i) = v₁ i := Fin.append_left v₁ v₂ i

/-- Evaluation of `stackVec2` on the bottom `m₂` indices. -/
@[simp, grind =] theorem stackVec2_natAdd (v₁ : Fin m₁ → α) (v₂ : Fin m₂ → α) (i : Fin m₂) :
    stackVec2 v₁ v₂ (Fin.natAdd m₁ i) = v₂ i := Fin.append_right v₁ v₂ i

/-- Equality characterization for two-block stacked vectors `stackVec2`. -/
@[simp] theorem stackVec2_eq_iff {u₁ v₁ : Fin m₁ → α} {u₂ v₂ : Fin m₂ → α} :
    stackVec2 u₁ u₂ = stackVec2 v₁ v₂ ↔ u₁ = v₁ ∧ u₂ = v₂ := by
  refine ⟨fun h ↦ ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩, ?_⟩
  · simpa using congrFun h (Fin.castAdd m₂ i)
  · simpa using congrFun h (Fin.natAdd m₁ i)
  · rintro ⟨rfl, rfl⟩; rfl

/-- Evaluation of `stackMat2` on the top `m₁` rows. -/
@[simp, grind =] theorem stackMat2_castAdd (A₁ : Matrix (Fin m₁) (Fin n) α)
    (A₂ : Matrix (Fin m₂) (Fin n) α) (i : Fin m₁) (j : Fin n) :
    stackMat2 A₁ A₂ (Fin.castAdd m₂ i) j = A₁ i j :=
  congrFun (stackVec2_castAdd (A₁ : Fin m₁ → Fin n → α) A₂ i) j

/-- Evaluation of `stackMat2` on the bottom `m₂` rows. -/
@[simp, grind =] theorem stackMat2_natAdd (A₁ : Matrix (Fin m₁) (Fin n) α)
    (A₂ : Matrix (Fin m₂) (Fin n) α) (i : Fin m₂) (j : Fin n) :
    stackMat2 A₁ A₂ (Fin.natAdd m₁ i) j = A₂ i j :=
  congrFun (stackVec2_natAdd (A₁ : Fin m₁ → Fin n → α) A₂ i) j

/-- Evaluation of `stackVec4` on the first block `v₁`. -/
@[simp, grind =] theorem stackVec4_apply_1 (v₁ : Fin m₁ → α) (v₂ : Fin m₂ → α) (v₃ : Fin m₃ → α)
    (v₄ : Fin m₄ → α) (i : Fin m₁) :
    stackVec4 v₁ v₂ v₃ v₄ (Fin.castAdd m₄ (Fin.castAdd m₃ (Fin.castAdd m₂ i))) = v₁ i := by
  simp [stackVec4, Fin.append_left]

/-- Evaluation of `stackVec4` on the second block `v₂`. -/
@[simp, grind =] theorem stackVec4_apply_2 (v₁ : Fin m₁ → α) (v₂ : Fin m₂ → α) (v₃ : Fin m₃ → α)
    (v₄ : Fin m₄ → α) (i : Fin m₂) :
    stackVec4 v₁ v₂ v₃ v₄ (Fin.castAdd m₄ (Fin.castAdd m₃ (Fin.natAdd m₁ i))) = v₂ i := by
  simp [stackVec4, Fin.append_left, Fin.append_right]

/-- Evaluation of `stackVec4` on the third block `v₃`. -/
@[simp, grind =] theorem stackVec4_apply_3 (v₁ : Fin m₁ → α) (v₂ : Fin m₂ → α) (v₃ : Fin m₃ → α)
    (v₄ : Fin m₄ → α) (i : Fin m₃) :
    stackVec4 v₁ v₂ v₃ v₄ (Fin.castAdd m₄ (Fin.natAdd (m₁ + m₂) i)) = v₃ i := by
  simp [stackVec4, Fin.append_left, Fin.append_right]

/-- Evaluation of `stackVec4` on the fourth block `v₄`. -/
@[simp, grind =] theorem stackVec4_apply_4 (v₁ : Fin m₁ → α) (v₂ : Fin m₂ → α) (v₃ : Fin m₃ → α)
    (v₄ : Fin m₄ → α) (i : Fin m₄) :
    stackVec4 v₁ v₂ v₃ v₄ (Fin.natAdd ((m₁ + m₂) + m₃) i) = v₄ i := by
  simp [stackVec4, Fin.append_right]

/-- Equality characterization for four-block stacked vectors `stackVec4`. -/
@[simp] theorem stackVec4_eq_iff {u₁ v₁ : Fin m₁ → α} {u₂ v₂ : Fin m₂ → α}
    {u₃ v₃ : Fin m₃ → α} {u₄ v₄ : Fin m₄ → α} :
    stackVec4 u₁ u₂ u₃ u₄ = stackVec4 v₁ v₂ v₃ v₄ ↔
      u₁ = v₁ ∧ u₂ = v₂ ∧ u₃ = v₃ ∧ u₄ = v₄ := by
  refine ⟨fun h ↦ ⟨funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_⟩, ?_⟩
  · simpa using congrFun h (Fin.castAdd m₄ (Fin.castAdd m₃ (Fin.castAdd m₂ i)))
  · simpa using congrFun h (Fin.castAdd m₄ (Fin.castAdd m₃ (Fin.natAdd m₁ i)))
  · simpa using congrFun h (Fin.castAdd m₄ (Fin.natAdd (m₁ + m₂) i))
  · simpa using congrFun h (Fin.natAdd ((m₁ + m₂) + m₃) i)
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

/-- Evaluation of `stackMat4` on the first row block `A₁`. -/
@[simp, grind =] theorem stackMat4_apply_1 (A₁ : Matrix (Fin m₁) (Fin n) α)
    (A₂ : Matrix (Fin m₂) (Fin n) α) (A₃ : Matrix (Fin m₃) (Fin n) α)
    (A₄ : Matrix (Fin m₄) (Fin n) α) (i : Fin m₁) (j : Fin n) :
    stackMat4 A₁ A₂ A₃ A₄ (Fin.castAdd m₄ (Fin.castAdd m₃ (Fin.castAdd m₂ i))) j = A₁ i j :=
  congrFun (stackVec4_apply_1 (A₁ : Fin m₁ → Fin n → α) A₂ A₃ A₄ i) j

/-- Evaluation of `stackMat4` on the second row block `A₂`. -/
@[simp, grind =] theorem stackMat4_apply_2 (A₁ : Matrix (Fin m₁) (Fin n) α)
    (A₂ : Matrix (Fin m₂) (Fin n) α) (A₃ : Matrix (Fin m₃) (Fin n) α)
    (A₄ : Matrix (Fin m₄) (Fin n) α) (i : Fin m₂) (j : Fin n) :
    stackMat4 A₁ A₂ A₃ A₄ (Fin.castAdd m₄ (Fin.castAdd m₃ (Fin.natAdd m₁ i))) j = A₂ i j :=
  congrFun (stackVec4_apply_2 (A₁ : Fin m₁ → Fin n → α) A₂ A₃ A₄ i) j

/-- Evaluation of `stackMat4` on the third row block `A₃`. -/
@[simp, grind =] theorem stackMat4_apply_3 (A₁ : Matrix (Fin m₁) (Fin n) α)
    (A₂ : Matrix (Fin m₂) (Fin n) α) (A₃ : Matrix (Fin m₃) (Fin n) α)
    (A₄ : Matrix (Fin m₄) (Fin n) α) (i : Fin m₃) (j : Fin n) :
    stackMat4 A₁ A₂ A₃ A₄ (Fin.castAdd m₄ (Fin.natAdd (m₁ + m₂) i)) j = A₃ i j :=
  congrFun (stackVec4_apply_3 (A₁ : Fin m₁ → Fin n → α) A₂ A₃ A₄ i) j

/-- Evaluation of `stackMat4` on the fourth row block `A₄`. -/
@[simp, grind =] theorem stackMat4_apply_4 (A₁ : Matrix (Fin m₁) (Fin n) α)
    (A₂ : Matrix (Fin m₂) (Fin n) α) (A₃ : Matrix (Fin m₃) (Fin n) α)
    (A₄ : Matrix (Fin m₄) (Fin n) α) (i : Fin m₄) (j : Fin n) :
    stackMat4 A₁ A₂ A₃ A₄ (Fin.natAdd ((m₁ + m₂) + m₃) i) j = A₄ i j :=
  congrFun (stackVec4_apply_4 (A₁ : Fin m₁ → Fin n → α) A₂ A₃ A₄ i) j

end StackHelpers

/-- Matrix-vector product of a two-block vertically stacked matrix `stackMat2 A₁ A₂`. -/
theorem stackMat2_mulVec {m₁ m₂ n : ℕ} (A₁ : Matrix (Fin m₁) (Fin n) ℝ)
    (A₂ : Matrix (Fin m₂) (Fin n) ℝ) (x : Fin n → ℝ) :
    stackMat2 A₁ A₂ *ᵥ x = stackVec2 (A₁ *ᵥ x) (A₂ *ᵥ x) := by
  ext i; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i <;> simp [Matrix.mulVec, dotProduct]

/-- Exact equivalence splitting a stacked two-block linear system into its component equations. -/
@[simp] theorem stackMat2_mulVec_eq_iff {m₁ m₂ n : ℕ}
    {A₁ : Matrix (Fin m₁) (Fin n) ℝ} {A₂ : Matrix (Fin m₂) (Fin n) ℝ}
    {x : Fin n → ℝ} {b₁ : Fin m₁ → ℝ} {b₂ : Fin m₂ → ℝ} :
    stackMat2 A₁ A₂ *ᵥ x = stackVec2 b₁ b₂ ↔ A₁ *ᵥ x = b₁ ∧ A₂ *ᵥ x = b₂ := by
  rw [stackMat2_mulVec, stackVec2_eq_iff]

/-- Matrix-vector product of a four-block vertically stacked matrix `stackMat4 A₁ A₂ A₃ A₄`. -/
theorem stackMat4_mulVec {m₁ m₂ m₃ m₄ n : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ) (A₂ : Matrix (Fin m₂) (Fin n) ℝ)
    (A₃ : Matrix (Fin m₃) (Fin n) ℝ) (A₄ : Matrix (Fin m₄) (Fin n) ℝ) (x : Fin n → ℝ) :
    stackMat4 A₁ A₂ A₃ A₄ *ᵥ x = stackVec4 (A₁ *ᵥ x) (A₂ *ᵥ x) (A₃ *ᵥ x) (A₄ *ᵥ x) := by
  ext i
  refine Fin.addCases (fun i₁₂₃ ↦ ?_) (fun _ ↦ ?_) i
  · refine Fin.addCases (fun i₁₂ ↦ ?_) (fun _ ↦ ?_) i₁₂₃
    · refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i₁₂ <;> simp [Matrix.mulVec, dotProduct]
    · simp [Matrix.mulVec, dotProduct]
  · simp [Matrix.mulVec, dotProduct]

/-- Exact equivalence splitting a stacked four-block linear system into its component equations. -/
@[simp] theorem stackMat4_mulVec_eq_iff {m₁ m₂ m₃ m₄ n : ℕ}
    {A₁ : Matrix (Fin m₁) (Fin n) ℝ} {A₂ : Matrix (Fin m₂) (Fin n) ℝ}
    {A₃ : Matrix (Fin m₃) (Fin n) ℝ} {A₄ : Matrix (Fin m₄) (Fin n) ℝ}
    {x : Fin n → ℝ} {b₁ : Fin m₁ → ℝ} {b₂ : Fin m₂ → ℝ}
    {b₃ : Fin m₃ → ℝ} {b₄ : Fin m₄ → ℝ} :
    stackMat4 A₁ A₂ A₃ A₄ *ᵥ x = stackVec4 b₁ b₂ b₃ b₄ ↔
      A₁ *ᵥ x = b₁ ∧ A₂ *ᵥ x = b₂ ∧ A₃ *ᵥ x = b₃ ∧ A₄ *ᵥ x = b₄ := by
  rw [stackMat4_mulVec, stackVec4_eq_iff]

/-- Split `L *ᵥ stackVec2 v₁ v₂` across the left `(r × m₁)` and right `(r × m₂)` column blocks. -/
theorem mulVec_stackVec2 {r m₁ m₂ : ℕ} (L : Matrix (Fin r) (Fin (m₁ + m₂)) ℝ)
    (v₁ : Fin m₁ → ℝ) (v₂ : Fin m₂ → ℝ) :
    L *ᵥ stackVec2 v₁ v₂ =
      (Matrix.of fun i j ↦ L i (Fin.castAdd m₂ j)) *ᵥ v₁ +
      (Matrix.of fun i j ↦ L i (Fin.natAdd m₁ j)) *ᵥ v₂ := by
  ext i
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_add, stackVec2_castAdd,
    stackVec2_natAdd, Matrix.of_apply]

/-- Split `L *ᵥ stackVec4 v₁ v₂ v₃ v₄` across the four stacked column blocks. -/
theorem mulVec_stackVec4 {r m₁ m₂ m₃ m₄ : ℕ}
    (L : Matrix (Fin r) (Fin (((m₁ + m₂) + m₃) + m₄)) ℝ)
    (v₁ : Fin m₁ → ℝ) (v₂ : Fin m₂ → ℝ) (v₃ : Fin m₃ → ℝ) (v₄ : Fin m₄ → ℝ) :
    L *ᵥ stackVec4 v₁ v₂ v₃ v₄ =
      (Matrix.of fun i j ↦ L i (Fin.castAdd m₄ (Fin.castAdd m₃ (Fin.castAdd m₂ j)))) *ᵥ v₁ +
      (Matrix.of fun i j ↦ L i (Fin.castAdd m₄ (Fin.castAdd m₃ (Fin.natAdd m₁ j)))) *ᵥ v₂ +
      (Matrix.of fun i j ↦ L i (Fin.castAdd m₄ (Fin.natAdd (m₁ + m₂) j))) *ᵥ v₃ +
      (Matrix.of fun i j ↦ L i (Fin.natAdd ((m₁ + m₂) + m₃) j)) *ᵥ v₄ := by
  ext i
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_add, stackVec4_apply_1,
    stackVec4_apply_2, stackVec4_apply_3, stackVec4_apply_4, Matrix.of_apply]

/-- 1D 2-block QR elimination data: extracts
the bottom `r` rows `(W Z)` of `Qᵀ` from the QR factorization of `[A; M]`. -/
structure TwoBlockQRElim {p r n : ℕ} (A : Matrix (Fin p) (Fin n) ℝ)
    (M : Matrix (Fin r) (Fin n) ℝ) where
  /-- Underlying QR left-nullspace elimination on `stackMat2 A M`. -/
  elim : QRNullElim (stackMat2 A M)

namespace TwoBlockQRElim

section
variable {p r n : ℕ} {A : Matrix (Fin p) (Fin n) ℝ} {M : Matrix (Fin r) (Fin n) ℝ}
  (qr : TwoBlockQRElim A M)

/-- Left subblock `W : Matrix (Fin r) (Fin p) ℝ` (applied to interface blocks `A_next`). -/
def W : Matrix (Fin r) (Fin p) ℝ := Matrix.of fun i j ↦ qr.elim.leftRows i (Fin.castAdd r j)

/-- Definitional unfolding of `TwoBlockQRElim.W`. -/
theorem W_def : qr.W = Matrix.of fun i j ↦ qr.elim.leftRows i (Fin.castAdd r j) := rfl

/-- Right subblock `Z : Matrix (Fin r) (Fin r) ℝ` (applied to propagated RHS `b`). -/
def Z : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j ↦ qr.elim.leftRows i (Fin.natAdd p j)

/-- Definitional unfolding of `TwoBlockQRElim.Z`. -/
theorem Z_def : qr.Z = Matrix.of fun i j ↦ qr.elim.leftRows i (Fin.natAdd p j) := rfl

/-- Entrywise evaluation of `TwoBlockQRElim.W`. -/
@[simp, grind =] theorem W_apply (i : Fin r) (j : Fin p) :
    qr.W i j = qr.elim.leftRows i (Fin.castAdd r j) := rfl

/-- Entrywise evaluation of `TwoBlockQRElim.Z`. -/
@[simp, grind =] theorem Z_apply (i j : Fin r) :
    qr.Z i j = qr.elim.leftRows i (Fin.natAdd p j) := rfl

end

/-- Core 1D elimination lemma: if `A *ᵥ x = A' *ᵥ y` and `M *ᵥ x = b`,
then `(qr.W * A') *ᵥ y = -(qr.Z *ᵥ b)` whenever `n ≤ p`. -/
theorem elim_eq {p r n n' : ℕ} (hnp : n ≤ p)
    {A : Matrix (Fin p) (Fin n) ℝ} {M : Matrix (Fin r) (Fin n) ℝ}
    (qr : TwoBlockQRElim A M) {A' : Matrix (Fin p) (Fin n') ℝ}
    {x : Fin n → ℝ} {y : Fin n' → ℝ} {b : Fin r → ℝ}
    (hA : A *ᵥ x = A' *ᵥ y) (hM : M *ᵥ x = b) :
    (qr.W * A') *ᵥ y = -(qr.Z *ᵥ b) := by
  have hstack : stackMat2 A M *ᵥ x = stackVec2 (A' *ᵥ y) b := stackMat2_mulVec_eq_iff.mpr ⟨hA, hM⟩
  have h0 : qr.elim.leftRows *ᵥ stackVec2 (A' *ᵥ y) b = 0 := by
    rw [← hstack]; exact qr.elim.mulVec_mulVec_eq_zero hnp x
  rw [mulVec_stackVec2] at h0
  change qr.W *ᵥ (A' *ᵥ y) + qr.Z *ᵥ b = 0 at h0
  rw [Matrix.mulVec_mulVec] at h0
  exact eq_neg_of_add_eq_zero_left h0

/-- Exact 1D two-block QR elimination equivalence: when
`A : Matrix (Fin n) (Fin n) ℝ` is square and `[A; M]` has trivial kernel, a vector `x` satisfies
`A *ᵥ x = A' *ᵥ y` and `M *ᵥ x = b` if and only if `(qr.W * A') *ᵥ y = -(qr.Z *ᵥ b)`. -/
theorem elim_iff {r n n' : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {M : Matrix (Fin r) (Fin n) ℝ}
    (qr : TwoBlockQRElim A M)
    (hinj : ∀ x : Fin n → ℝ, A *ᵥ x = 0 → M *ᵥ x = 0 → x = 0)
    (A' : Matrix (Fin n) (Fin n') ℝ) (y : Fin n' → ℝ) (b : Fin r → ℝ) :
    (∃ x : Fin n → ℝ, A *ᵥ x = A' *ᵥ y ∧ M *ᵥ x = b) ↔ (qr.W * A') *ᵥ y = -(qr.Z *ᵥ b) := by
  have hzero2 : (0 : Fin (n + r) → ℝ) = stackVec2 0 0 := by
    ext k; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) k <;> simp
  have hker : ∀ x : Fin n → ℝ, stackMat2 A M *ᵥ x = 0 → x = 0 := fun x hx ↦ by
    rw [hzero2, stackMat2_mulVec_eq_iff] at hx; exact hinj x hx.1 hx.2
  have hexpand : qr.elim.leftRows *ᵥ stackVec2 (A' *ᵥ y) b = (qr.W * A') *ᵥ y + qr.Z *ᵥ b := by
    rw [mulVec_stackVec2, ← Matrix.mulVec_mulVec]; rfl
  calc (∃ x : Fin n → ℝ, A *ᵥ x = A' *ᵥ y ∧ M *ᵥ x = b)
      ↔ ∃ x : Fin n → ℝ, stackMat2 A M *ᵥ x = stackVec2 (A' *ᵥ y) b := by
        simp only [stackMat2_mulVec_eq_iff]
    _ ↔ qr.elim.leftRows *ᵥ stackVec2 (A' *ᵥ y) b = 0 :=
        qr.elim.exists_mulVec_iff_leftRows_mulVec_eq_zero hker _
    _ ↔ (qr.W * A') *ᵥ y + qr.Z *ᵥ b = 0 := by rw [hexpand]
    _ ↔ (qr.W * A') *ᵥ y = -(qr.Z *ᵥ b) := add_eq_zero_iff_eq_neg

/-- Left matrix cancellation of the two stacked blocks: `qr.W * A + qr.Z * M = 0`. -/
theorem W_mul_add_Z_mul {p r n : ℕ} (hnp : n ≤ p)
    {A : Matrix (Fin p) (Fin n) ℝ} {M : Matrix (Fin r) (Fin n) ℝ}
    (qr : TwoBlockQRElim A M) : qr.W * A + qr.Z * M = 0 := by
  ext i j
  have hcol : (qr.W * A + qr.Z * M) *ᵥ (Pi.single j 1) = 0 := by
    rw [Matrix.add_mulVec]
    have heq := qr.elim_eq hnp (A' := A) (x := Pi.single j 1) (y := Pi.single j 1)
      (b := M *ᵥ Pi.single j 1) rfl rfl
    rw [Matrix.mulVec_mulVec] at heq
    exact add_eq_zero_iff_eq_neg.mpr heq
  simpa [Matrix.mulVec_single] using congrFun hcol i

end TwoBlockQRElim

/-- Existence of `TwoBlockQRElim A M` for arbitrary real blocks `A` and `M`. -/
theorem exists_twoBlockQRElim {p r n : ℕ} (A : Matrix (Fin p) (Fin n) ℝ)
    (M : Matrix (Fin r) (Fin n) ℝ) : Nonempty (TwoBlockQRElim A M) :=
  let ⟨elim⟩ := exists_qrNullElim (stackMat2 A M)
  ⟨⟨elim⟩⟩

/-- 2D 4-block QR layer elimination data: extracts the bottom
`r'` rows `(X, Y, W, Z)` of `Qᵀ` from the QR factorization of `[B; D; A; M]`. -/
structure FourBlockQRElim {lB lD lA r r' n : ℕ}
    (B : Matrix (Fin lB) (Fin n) ℝ) (D : Matrix (Fin lD) (Fin n) ℝ)
    (A : Matrix (Fin lA) (Fin n) ℝ) (M : Matrix (Fin r) (Fin n) ℝ)
    (hsize : (lB + lD + lA + r - r') + r' = (((lB + lD) + lA) + r)) where
  /-- Underlying QR left-nullspace elimination on `stackMat4 B D A M`. -/
  elim : QRNullElim ((stackMat4 B D A M).submatrix (Fin.cast hsize) id)

namespace FourBlockQRElim

section
variable {lB lD lA r r' n : ℕ}
  {B : Matrix (Fin lB) (Fin n) ℝ} {D : Matrix (Fin lD) (Fin n) ℝ}
  {A : Matrix (Fin lA) (Fin n) ℝ} {M : Matrix (Fin r) (Fin n) ℝ}
  {hsize : (lB + lD + lA + r - r') + r' = (((lB + lD) + lA) + r)}
  (qr : FourBlockQRElim B D A M hsize)

/-- Reindexed bottom `r'` rows of `Qᵀ` aligned with the stacked blocks `[B; D; A; M]`. -/
def rowAt : Matrix (Fin r') (Fin (((lB + lD) + lA) + r)) ℝ :=
  Matrix.of fun i j ↦ qr.elim.leftRows i (Fin.cast hsize.symm j)

/-- Definitional unfolding of `FourBlockQRElim.rowAt`. -/
theorem rowAt_def : qr.rowAt = Matrix.of fun i j ↦ qr.elim.leftRows i (Fin.cast hsize.symm j) :=
  rfl

/-- Entrywise evaluation of `FourBlockQRElim.rowAt`. -/
@[simp, grind =] theorem rowAt_apply (i : Fin r') (j : Fin (((lB + lD) + lA) + r)) :
    qr.rowAt i j = qr.elim.leftRows i (Fin.cast hsize.symm j) := rfl

/-- Block `X` acting on the layer inflow boundary RHS `b^B` (`r' × lB`). -/
def X : Matrix (Fin r') (Fin lB) ℝ :=
  Matrix.of fun i j ↦ qr.rowAt i (Fin.castAdd r (Fin.castAdd lA (Fin.castAdd lD j)))

/-- Definitional unfolding of `FourBlockQRElim.X`. -/
theorem X_def :
    qr.X = Matrix.of fun i j ↦ qr.rowAt i (Fin.castAdd r (Fin.castAdd lA (Fin.castAdd lD j))) :=
  rfl

/-- Entrywise evaluation of `FourBlockQRElim.X`. -/
@[simp, grind =] theorem X_apply (i : Fin r') (j : Fin lB) :
    qr.X i j = qr.rowAt i (Fin.castAdd r (Fin.castAdd lA (Fin.castAdd lD j))) := rfl

/-- Block `Y` acting on the zero intra-layer RHS (`r' × lD`). -/
def Y : Matrix (Fin r') (Fin lD) ℝ :=
  Matrix.of fun i j ↦ qr.rowAt i (Fin.castAdd r (Fin.castAdd lA (Fin.natAdd lB j)))

/-- Definitional unfolding of `FourBlockQRElim.Y`. -/
theorem Y_def :
    qr.Y = Matrix.of fun i j ↦ qr.rowAt i (Fin.castAdd r (Fin.castAdd lA (Fin.natAdd lB j))) :=
  rfl

/-- Entrywise evaluation of `FourBlockQRElim.Y`. -/
@[simp, grind =] theorem Y_apply (i : Fin r') (j : Fin lD) :
    qr.Y i j = qr.rowAt i (Fin.castAdd r (Fin.castAdd lA (Fin.natAdd lB j))) := rfl

/-- Block `W` acting on the adjacent-layer interface matrix `A_next` (`r' × lA`). -/
def W : Matrix (Fin r') (Fin lA) ℝ :=
  Matrix.of fun i j ↦ qr.rowAt i (Fin.castAdd r (Fin.natAdd (lB + lD) j))

/-- Definitional unfolding of `FourBlockQRElim.W`. -/
theorem W_def : qr.W = Matrix.of fun i j ↦ qr.rowAt i (Fin.castAdd r (Fin.natAdd (lB + lD) j)) :=
  rfl

/-- Entrywise evaluation of `FourBlockQRElim.W`. -/
@[simp, grind =] theorem W_apply (i : Fin r') (j : Fin lA) :
    qr.W i j = qr.rowAt i (Fin.castAdd r (Fin.natAdd (lB + lD) j)) := rfl

/-- Block `Z` acting on the propagated constraint RHS `b` (`r' × r`). -/
def Z : Matrix (Fin r') (Fin r) ℝ :=
  Matrix.of fun i j ↦ qr.rowAt i (Fin.natAdd ((lB + lD) + lA) j)

/-- Definitional unfolding of `FourBlockQRElim.Z`. -/
theorem Z_def : qr.Z = Matrix.of fun i j ↦ qr.rowAt i (Fin.natAdd ((lB + lD) + lA) j) := rfl

/-- Entrywise evaluation of `FourBlockQRElim.Z`. -/
@[simp, grind =] theorem Z_apply (i : Fin r') (j : Fin r) :
    qr.Z i j = qr.rowAt i (Fin.natAdd ((lB + lD) + lA) j) := rfl

/-- Reindexing identity `qr.rowAt *ᵥ v = qr.elim.leftRows *ᵥ (v ∘ Fin.cast hsize)`. -/
theorem rowAt_mulVec (v : Fin (((lB + lD) + lA) + r) → ℝ) :
    qr.rowAt *ᵥ v = qr.elim.leftRows *ᵥ (v ∘ Fin.cast hsize) := by
  ext i
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  exact Fintype.sum_equiv (Fin.castOrderIso hsize.symm).toEquiv _ _ fun k ↦ by simp

/-- Expansion of `qr.rowAt *ᵥ stackVec4 vB vD vA vM` into blocks `X`, `Y`, `W`, and `Z`. -/
theorem rowAt_mulVec_stackVec4 (vB : Fin lB → ℝ) (vD : Fin lD → ℝ)
    (vA : Fin lA → ℝ) (vM : Fin r → ℝ) :
    qr.rowAt *ᵥ stackVec4 vB vD vA vM = qr.X *ᵥ vB + qr.Y *ᵥ vD + qr.W *ᵥ vA + qr.Z *ᵥ vM := by
  rw [mulVec_stackVec4]; rfl

end

private lemma submatrix_mulVec_eq_iff {lB lD lA r r' n : ℕ}
    {B : Matrix (Fin lB) (Fin n) ℝ} {D : Matrix (Fin lD) (Fin n) ℝ}
    {A : Matrix (Fin lA) (Fin n) ℝ} {M : Matrix (Fin r) (Fin n) ℝ}
    {hsize : (lB + lD + lA + r - r') + r' = (((lB + lD) + lA) + r)}
    {x : Fin n → ℝ} {v : Fin (((lB + lD) + lA) + r) → ℝ} :
    ((stackMat4 B D A M).submatrix (Fin.cast hsize) id) *ᵥ x = v ∘ Fin.cast hsize ↔
      stackMat4 B D A M *ᵥ x = v :=
  ⟨fun h ↦ funext fun k ↦ by
    simpa [Matrix.mulVec, dotProduct] using congrFun h (Fin.cast hsize.symm k),
   fun h ↦ funext fun i ↦ by
    simpa [Matrix.mulVec, dotProduct] using congrFun h (Fin.cast hsize i)⟩

/-- Core 2D layer elimination lemma: whenever
`n ≤ lB + lD + lA + r - r'` and `B *ᵥ x = bB`, `D *ᵥ x = 0`, `A *ᵥ x = A' *ᵥ y`, `M *ᵥ x = b`,
we obtain `(qr.W * A') *ᵥ y = -(qr.X *ᵥ bB + qr.Z *ᵥ b)`. -/
theorem elim_eq {lB lD lA r r' n n' : ℕ}
    {hsize : (lB + lD + lA + r - r') + r' = (((lB + lD) + lA) + r)}
    (hnp : n ≤ lB + lD + lA + r - r')
    {B : Matrix (Fin lB) (Fin n) ℝ} {D : Matrix (Fin lD) (Fin n) ℝ}
    {A : Matrix (Fin lA) (Fin n) ℝ} {M : Matrix (Fin r) (Fin n) ℝ}
    (qr : FourBlockQRElim B D A M hsize) {A' : Matrix (Fin lA) (Fin n') ℝ}
    {x : Fin n → ℝ} {y : Fin n' → ℝ} {bB : Fin lB → ℝ} {b : Fin r → ℝ}
    (hB : B *ᵥ x = bB) (hD : D *ᵥ x = 0) (hA : A *ᵥ x = A' *ᵥ y) (hM : M *ᵥ x = b) :
    (qr.W * A') *ᵥ y = -(qr.X *ᵥ bB + qr.Z *ᵥ b) := by
  have hsub : ((stackMat4 B D A M).submatrix (Fin.cast hsize) id) *ᵥ x =
      (stackVec4 bB (0 : Fin lD → ℝ) (A' *ᵥ y) b) ∘ Fin.cast hsize :=
    submatrix_mulVec_eq_iff.mpr (stackMat4_mulVec_eq_iff.mpr ⟨hB, hD, hA, hM⟩)
  have hrow : qr.rowAt *ᵥ stackVec4 bB (0 : Fin lD → ℝ) (A' *ᵥ y) b = 0 := by
    rw [qr.rowAt_mulVec, ← hsub]; exact qr.elim.mulVec_mulVec_eq_zero hnp x
  rw [qr.rowAt_mulVec_stackVec4, Matrix.mulVec_zero, add_zero, Matrix.mulVec_mulVec] at hrow
  apply eq_neg_of_add_eq_zero_left
  calc (qr.W * A') *ᵥ y + (qr.X *ᵥ bB + qr.Z *ᵥ b)
      = qr.X *ᵥ bB + (qr.W * A') *ᵥ y + qr.Z *ᵥ b := by abel
    _ = 0 := hrow

/-- Exact 2D four-block QR layer elimination equivalence: when
the square-top dimension identity `lB + lD + lA + r - r' = n` holds and `[B; D; A; M]` has trivial
kernel, a layer state `x` satisfies `B *ᵥ x = bB`, `D *ᵥ x = 0`, `A *ᵥ x = A' *ᵥ y`, and
`M *ᵥ x = b` if and only if `(qr.W * A') *ᵥ y = -(qr.X *ᵥ bB + qr.Z *ᵥ b)`. -/
theorem elim_iff {lB lD lA r r' n n' : ℕ}
    {B : Matrix (Fin lB) (Fin n) ℝ} {D : Matrix (Fin lD) (Fin n) ℝ}
    {A : Matrix (Fin lA) (Fin n) ℝ} {M : Matrix (Fin r) (Fin n) ℝ}
    {hsize : (lB + lD + lA + r - r') + r' = (((lB + lD) + lA) + r)}
    (qr : FourBlockQRElim B D A M hsize)
    (hdim : lB + lD + lA + r - r' = n)
    (hinj : ∀ x : Fin n → ℝ, B *ᵥ x = 0 → D *ᵥ x = 0 → A *ᵥ x = 0 → M *ᵥ x = 0 → x = 0)
    (A' : Matrix (Fin lA) (Fin n') ℝ) (y : Fin n' → ℝ)
    (bB : Fin lB → ℝ) (b : Fin r → ℝ) :
    (∃ x : Fin n → ℝ, B *ᵥ x = bB ∧ D *ᵥ x = 0 ∧ A *ᵥ x = A' *ᵥ y ∧ M *ᵥ x = b) ↔
      (qr.W * A') *ᵥ y = -(qr.X *ᵥ bB + qr.Z *ᵥ b) := by
  subst hdim
  have hzero4 : (0 : Fin (((lB + lD) + lA) + r) → ℝ) = stackVec4 0 0 0 0 := by
    ext k; refine Fin.addCases (fun i₁₂₃ ↦ ?_) (fun _ ↦ by simp) k
    refine Fin.addCases (fun i₁₂ ↦ ?_) (fun _ ↦ by simp) i₁₂₃
    refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i₁₂ <;> simp
  have hker : ∀ x : Fin (lB + lD + lA + r - r') → ℝ,
      ((stackMat4 B D A M).submatrix (Fin.cast hsize) id) *ᵥ x = 0 → x = 0 := fun x hx ↦ by
    have hx' : ((stackMat4 B D A M).submatrix (Fin.cast hsize) id) *ᵥ x =
        (0 : Fin (((lB + lD) + lA) + r) → ℝ) ∘ Fin.cast hsize := hx
    rw [submatrix_mulVec_eq_iff, hzero4, stackMat4_mulVec_eq_iff] at hx'
    exact hinj x hx'.1 hx'.2.1 hx'.2.2.1 hx'.2.2.2
  have hexpand : qr.rowAt *ᵥ stackVec4 bB (0 : Fin lD → ℝ) (A' *ᵥ y) b =
      (qr.W * A') *ᵥ y + (qr.X *ᵥ bB + qr.Z *ᵥ b) := by
    rw [qr.rowAt_mulVec_stackVec4, Matrix.mulVec_zero, add_zero, Matrix.mulVec_mulVec]; abel
  calc (∃ x, B *ᵥ x = bB ∧ D *ᵥ x = 0 ∧ A *ᵥ x = A' *ᵥ y ∧ M *ᵥ x = b)
      ↔ ∃ x, stackMat4 B D A M *ᵥ x = stackVec4 bB 0 (A' *ᵥ y) b := by
        simp only [stackMat4_mulVec_eq_iff]
    _ ↔ ∃ x, ((stackMat4 B D A M).submatrix (Fin.cast hsize) id) *ᵥ x =
          stackVec4 bB 0 (A' *ᵥ y) b ∘ Fin.cast hsize := by simp only [submatrix_mulVec_eq_iff]
    _ ↔ qr.elim.leftRows *ᵥ (stackVec4 bB 0 (A' *ᵥ y) b ∘ Fin.cast hsize) = 0 :=
        qr.elim.exists_mulVec_iff_leftRows_mulVec_eq_zero hker _
    _ ↔ qr.rowAt *ᵥ stackVec4 bB 0 (A' *ᵥ y) b = 0 := by rw [qr.rowAt_mulVec]
    _ ↔ (qr.W * A') *ᵥ y + (qr.X *ᵥ bB + qr.Z *ᵥ b) = 0 := by rw [hexpand]
    _ ↔ (qr.W * A') *ᵥ y = -(qr.X *ᵥ bB + qr.Z *ᵥ b) := add_eq_zero_iff_eq_neg

/-- Left matrix cancellation across all four stacked blocks:
`qr.X * B + qr.Y * D + qr.W * A + qr.Z * M = 0`. -/
theorem leftBlocks_mul_eq_zero {lB lD lA r r' n : ℕ}
    {hsize : (lB + lD + lA + r - r') + r' = (((lB + lD) + lA) + r)}
    (hnp : n ≤ lB + lD + lA + r - r')
    {B : Matrix (Fin lB) (Fin n) ℝ} {D : Matrix (Fin lD) (Fin n) ℝ}
    {A : Matrix (Fin lA) (Fin n) ℝ} {M : Matrix (Fin r) (Fin n) ℝ}
    (qr : FourBlockQRElim B D A M hsize) :
    qr.X * B + qr.Y * D + qr.W * A + qr.Z * M = 0 := by
  ext i j
  have hsub : ((stackMat4 B D A M).submatrix (Fin.cast hsize) id) *ᵥ (Pi.single j 1) =
      (stackVec4 (B *ᵥ Pi.single j 1) (D *ᵥ Pi.single j 1)
        (A *ᵥ Pi.single j 1) (M *ᵥ Pi.single j 1)) ∘ Fin.cast hsize :=
    submatrix_mulVec_eq_iff.mpr (stackMat4_mulVec B D A M (Pi.single j 1))
  have hrow : qr.rowAt *ᵥ stackVec4 (B *ᵥ Pi.single j 1) (D *ᵥ Pi.single j 1)
      (A *ᵥ Pi.single j 1) (M *ᵥ Pi.single j 1) = 0 := by
    rw [qr.rowAt_mulVec, ← hsub]; exact qr.elim.mulVec_mulVec_eq_zero hnp (Pi.single j 1)
  rw [qr.rowAt_mulVec_stackVec4] at hrow
  simp only [Matrix.mulVec_mulVec] at hrow
  have hcol : (qr.X * B + qr.Y * D + qr.W * A + qr.Z * M) *ᵥ Pi.single j 1 = 0 := by
    rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec]; exact hrow
  simpa [Matrix.mulVec_single] using congrFun hcol i

end FourBlockQRElim

/-- Existence of `FourBlockQRElim` whenever
`(lB + lD + lA + r - r') + r' = (((lB + lD) + lA) + r)`. -/
theorem exists_fourBlockQRElim {lB lD lA r r' n : ℕ}
    (B : Matrix (Fin lB) (Fin n) ℝ) (D : Matrix (Fin lD) (Fin n) ℝ)
    (A : Matrix (Fin lA) (Fin n) ℝ) (M : Matrix (Fin r) (Fin n) ℝ)
    (hsize : (lB + lD + lA + r - r') + r' = (((lB + lD) + lA) + r)) :
    Nonempty (FourBlockQRElim B D A M hsize) :=
  let ⟨elim⟩ := exists_qrNullElim ((stackMat4 B D A M).submatrix (Fin.cast hsize) id)
  ⟨⟨elim⟩⟩

/-! ### 3. Offline PLU Factorization for Square Local Systems -/

/-- Bundled PLU factorization `P * M = L * U` of a square real matrix `M : Matrix (Fin n) (Fin n) ℝ`
for `O(n²)` online local solves `L *ᵥ (U *ᵥ x) = P *ᵥ b`. -/
structure PLUFactor {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) where
  /-- Row permutation `σ`. -/
  perm : Equiv.Perm (Fin n)
  /-- Unit lower-triangular factor `L`. -/
  L : Matrix (Fin n) (Fin n) ℝ
  /-- Upper-triangular factor `U`. -/
  U : Matrix (Fin n) (Fin n) ℝ
  /-- Proof that `L` is unit lower-triangular. -/
  hL : L.IsUnitLowerTriangular
  /-- Proof that `U` is upper-triangular. -/
  hU : U.IsUpperTriangular
  /-- Factorization identity `P * M = L * U` where `P = perm.permMatrix ℝ`. -/
  hPM : perm.permMatrix ℝ * M = L * U

namespace PLUFactor

section
variable {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (plu : PLUFactor M)

/-- Permutation matrix `P = σ.permMatrix ℝ`. -/
def P : Matrix (Fin n) (Fin n) ℝ := plu.perm.permMatrix ℝ

/-- Definitional unfolding of `PLUFactor.P` as `plu.perm.permMatrix ℝ`. -/
theorem P_def : plu.P = plu.perm.permMatrix ℝ := rfl

/-- Entrywise evaluation of `PLUFactor.P`. -/
@[simp, grind =] theorem P_apply (i j : Fin n) : plu.P i j = plu.perm.permMatrix ℝ i j := rfl

/-- Invertibility of the permutation matrix `P`: `Pᵀ * P = 1`. -/
theorem transpose_P_mul_P : plu.Pᵀ * plu.P = 1 := by
  rw [P_def, Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel,
    Matrix.permMatrix_one]

/-- Exact equivalence between `M *ᵥ x = b` and `(L * U) *ᵥ x = P *ᵥ b` (`L_i U_i α_i = P_i b_i`). -/
theorem mulVec_eq_iff (x b : Fin n → ℝ) :
    M *ᵥ x = b ↔ (plu.L * plu.U) *ᵥ x = plu.P *ᵥ b := by
  have hPM' : plu.P * M = plu.L * plu.U := plu.hPM
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hP : plu.P *ᵥ (M *ᵥ x) = plu.P *ᵥ b := congrArg plu.P.mulVec h
    rwa [Matrix.mulVec_mulVec, hPM'] at hP
  · have hP : (plu.P * M) *ᵥ x = plu.P *ᵥ b := by rwa [hPM']
    have hmul : plu.Pᵀ *ᵥ ((plu.P * M) *ᵥ x) = plu.Pᵀ *ᵥ (plu.P *ᵥ b) :=
      congrArg plu.Pᵀ.mulVec hP
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      plu.transpose_P_mul_P, Matrix.one_mul, Matrix.one_mulVec] at hmul
    exact hmul

end

end PLUFactor

/-- Unconditional existence of `PLUFactor M` via `Matrix.exists_isTransposeLU` applied to `Mᵀ`. -/
theorem exists_pluFactor {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Nonempty (PLUFactor M) := by
  obtain ⟨σ, L, U, hL, hU, hfac⟩ := Matrix.exists_isTransposeLU Mᵀ
  rw [Matrix.transpose_transpose] at hfac
  have hPinv : σ⁻¹.permMatrix ℝ * M = L * U := by
    calc σ⁻¹.permMatrix ℝ * M
        = σ⁻¹.permMatrix ℝ * (σ.permMatrix ℝ * L * U) := by rw [hfac]
      _ = ((σ⁻¹.permMatrix ℝ * σ.permMatrix ℝ) * L) * U := by simp only [Matrix.mul_assoc]
      _ = L * U := by
          rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one, Matrix.one_mul]
  exact ⟨⟨σ⁻¹, L, U, hL, hU, hPinv⟩⟩

end Papers.arxiv_2401_03147
