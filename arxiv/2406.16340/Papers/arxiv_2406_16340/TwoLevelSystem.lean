module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. I. Krivoruchenko, "Eigenvectors in terms
   of reduced complements of minor determinants", arXiv:2406.16340 (v1),
   https://arxiv.org/abs/2406.16340. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2406_16340.NonDegenerateSpectrum
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Two-Level Quantum System (Section 3, Example 1)

This module formalizes Section 3, Example 1 of M. I. Krivoruchenko, *Eigenvectors in terms of
reduced complements of minor determinants* (`arXiv:2406.16340v1`): both Part (a), the Pauli-matrix
and projection-operator ad hoc solution, and Part (b), the adjugate-matrix construction of
eigenvectors via the $2 \times 2$ trace identity $\mathrm{adj}\,\mathbf{A} =
\mathrm{Tr}[\mathbf{A}]\mathbf{I} - \mathbf{A}$.

## Main declarations

* `twoLevelPauliHam`: $\mathbf{H} = a \mathbf{I} + b \boldsymbol{\sigma} \cdot \mathbf{n}$ via
  `TauCeti.pauli` (Eq. `\label{A 1}`).
* `twoLevelProj`: projection operators $P_\pm = \frac{1}{2}(1 \pm \boldsymbol{\sigma} \cdot
  \mathbf{n})$, with idempotence, orthogonality, completeness, and eigenvector action on
  $(1, 0)^{\mathrm{T}}$ (Eq. `\label{eigenvectors}`).
* `twoLevelPauliHam_trace`, `twoLevelPauliHam_sq_trace`, `twoLevelPauliHam_reconstruct_n`:
  trace reconstruction of $(a, b, \mathbf{n})$ (L442–453).
* `twoLevelHam`, `twoLevelOmega`, `twoLevelEig`, `twoLevelPauliVec`: general $2 \times 2$
  Hermitian parametrization, equivalence with `twoLevelPauliHam`, eigenvalues $\lambda_\pm$, and
  explicit projector entries (L455–484).
* `twoLevelChi`, `exists_unit_phase_sq_eq`: explicit normalized orthogonal eigenvectors
  $\chi_\pm$ parameterized by a coherent unit-modulus phase $u$ with $u^2 = V_{12} / |V_{12}|$
  (Eq. `\label{two level ev}`).
* `adjugate_fin_two_eq_trace_smul_one_sub`: the $2 \times 2$ trace identity
  $\mathrm{adj}\,\mathbf{A} = \mathrm{Tr}[\mathbf{A}]\mathbf{I} - \mathbf{A}$ (Eq. `\label{TI}`).
* `psiMat_twoLevelHam_entries`, `psiMat_twoLevelHam_eq_smul_proj`,
  `psiMat_twoLevelHam_parallelogram_zero`, `psiMat_twoLevelHam_parallel_chi`,
  `psiMat_twoLevelHam_normalized_col_eq_phase_smul_chi`, `twoLevelSystem_nondegenerate_witness`:
  explicit adjugate eigenvectors, parallelism, coincidence up to a unit-modulus phase factor with
  $\chi_\pm$, and a joint non-vacuity witness (L501–552).

## Source correspondence

* `main.tex` (`arXiv:2406.16340v1`):
  Section 3 Example 1, Part (a) L393–496 (Eqs. `\label{A 1}`) and Part (b) L499–553 (Eq.
  `\label{TI}`).

## Formalization notes

None for the statements formalized in this module. (The square-root phases
$(V_{21}^* / |V_{21}|)^{1/2}$ and $(V_{21} / |V_{21}|)^{1/2}$ in Eq. `\label{two level ev}`
require a coherent branch choice $u$ and $\bar{u}$ with $|u| = 1$ and $u^2 = V_{12} / |V_{12}|$,
whose existence for every $V_{12} \ne 0$ is proved in `exists_unit_phase_sq_eq`.)
-/

namespace Papers.arxiv_2406_16340

open Matrix Complex

private lemma sum_sq_eq_dotProduct (n : Fin 3 → ℝ) :
    ∑ k : Fin 3, n k ^ 2 = n ⬝ᵥ n := by
  simp [dotProduct, Fin.sum_univ_three, sq]

private lemma complex_mul_star_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]

private lemma complex_star_mul_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, complex_mul_star_eq_norm_sq]

private lemma norm_sq_eq_re_sq_add_im_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private lemma unit_phase_mul_star {u : ℂ} (hu : ‖u‖ = 1) : u * star u = 1 := by
  rw [complex_mul_star_eq_norm_sq, hu]; norm_num

private lemma unit_phase_star_mul {u : ℂ} (hu : ‖u‖ = 1) : star u * u = 1 := by
  rw [mul_comm, unit_phase_mul_star hu]

private lemma charpoly_fin_two_formula (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A.charpoly =
      Polynomial.X ^ 2 - Polynomial.C A.trace * Polynomial.X + Polynomial.C A.det := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0), Matrix.trace_fin_two,
    Matrix.det_fin_two, map_add, map_sub, map_mul]
  ring

public section

/-! ### Part (a): Pauli representation, projectors, and trace reconstruction -/

/-- **Section 3, Example 1(a), Eq. `\label{A 1}`**: Two-level Hermitian Hamiltonian in the Pauli
basis, $\mathbf{H} = a \mathbf{I} + b \boldsymbol{\sigma} \cdot \mathbf{n}$. -/
def twoLevelPauliHam (a b : ℝ) (n : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (a : ℂ) • 1 + (b : ℂ) • TauCeti.pauli n

/-- Definitional expansion of `twoLevelPauliHam`. -/
theorem twoLevelPauliHam_def (a b : ℝ) (n : Fin 3 → ℝ) :
    twoLevelPauliHam a b n = (a : ℂ) • 1 + (b : ℂ) • TauCeti.pauli n := by
  unfold twoLevelPauliHam; rfl

/-- `twoLevelPauliHam a b n` is Hermitian for all real $a, b$ and
$\mathbf{n} \in \mathbb{R}^3$. -/
theorem twoLevelPauliHam_isHermitian (a b : ℝ) (n : Fin 3 → ℝ) :
    (twoLevelPauliHam a b n).IsHermitian := by
  rw [twoLevelPauliHam_def]
  have h1 : ((a : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
      Complex.conj_ofReal]
  have h2 : ((b : ℂ) • TauCeti.pauli n).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, TauCeti.isHermitian_pauli n,
      Complex.star_def, Complex.conj_ofReal]
  exact Matrix.IsHermitian.add h1 h2

/-- **Section 3, Example 1(a), L415**: For a unit vector $\mathbf{n} \in \mathbb{R}^3$,
$(\boldsymbol{\sigma} \cdot \mathbf{n})^2 = \mathbf{I}$. -/
theorem pauli_sq_eq_one_of_unit {n : Fin 3 → ℝ} (hn : ∑ k : Fin 3, n k ^ 2 = 1) :
    TauCeti.pauli n ^ 2 = 1 := by
  rw [sq, TauCeti.pauli_mul_self, ← sum_sq_eq_dotProduct, hn, Complex.ofReal_one, one_smul]

/-- Characteristic polynomial of `twoLevelPauliHam a b n` for a unit vector $\mathbf{n}$:
$\chi_{\mathbf{H}}(X) = (X - (a + b))(X - (a - b))$. -/
theorem twoLevelPauliHam_charpoly (a b : ℝ) {n : Fin 3 → ℝ} (hn : ∑ k : Fin 3, n k ^ 2 = 1) :
    (twoLevelPauliHam a b n).charpoly =
      (Polynomial.X - Polynomial.C ((a + b : ℝ) : ℂ)) *
        (Polynomial.X - Polynomial.C ((a - b : ℝ) : ℂ)) := by
  rw [charpoly_fin_two_formula]
  have htr : (twoLevelPauliHam a b n).trace = (2 * a : ℂ) := by
    rw [twoLevelPauliHam_def, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_one, TauCeti.trace_pauli]
    simp [mul_comm]
  have hdet : (twoLevelPauliHam a b n).det = ((a : ℂ) ^ 2 - (b : ℂ) ^ 2) := by
    rw [twoLevelPauliHam_def, Matrix.det_fin_two]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, TauCeti.pauli_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide,
      show (1 : Fin 2) ≠ 0 by decide, mul_one, mul_zero, zero_add]
    have hnsq : (n 0 : ℂ) ^ 2 + (n 1 : ℂ) ^ 2 + (n 2 : ℂ) ^ 2 = 1 := by
      have hreal : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
        simpa [Fin.sum_univ_three] using hn
      exact_mod_cast hreal
    linear_combination -(b : ℂ) ^ 2 * hnsq + (b : ℂ) ^ 2 * (n 1 : ℂ) ^ 2 * Complex.I_sq
  rw [htr, hdet]
  simp only [Complex.ofReal_add, Complex.ofReal_sub, map_add, map_sub, map_mul, map_pow,
    map_ofNat]
  ring

/-- **Section 3, Example 1(a), L417**: `a + b` is an eigenvalue of `twoLevelPauliHam a b n`. -/
theorem twoLevelPauliHam_det_charMat_add (a b : ℝ) {n : Fin 3 → ℝ}
    (hn : ∑ k : Fin 3, n k ^ 2 = 1) :
    (charMat (twoLevelPauliHam a b n) ((a + b : ℝ) : ℂ)).det = 0 := by
  rw [charMat_det_eq_eval_charpoly, twoLevelPauliHam_charpoly a b hn]
  simp

/-- **Section 3, Example 1(a), L417**: `a - b` is an eigenvalue of `twoLevelPauliHam a b n`. -/
theorem twoLevelPauliHam_det_charMat_sub (a b : ℝ) {n : Fin 3 → ℝ}
    (hn : ∑ k : Fin 3, n k ^ 2 = 1) :
    (charMat (twoLevelPauliHam a b n) ((a - b : ℝ) : ℂ)).det = 0 := by
  rw [charMat_det_eq_eval_charpoly, twoLevelPauliHam_charpoly a b hn]
  simp

/-- When $b \ne 0$, the eigenvalues $a \pm b$ of `twoLevelPauliHam a b n` are non-degenerate. -/
theorem twoLevelPauliHam_algMult_pm (a b : ℝ) {n : Fin 3 → ℝ} (hn : ∑ k : Fin 3, n k ^ 2 = 1)
    (hb : b ≠ 0) (sign : Bool) :
    algMult (twoLevelPauliHam a b n) ((if sign then a + b else a - b : ℝ) : ℂ) = 1 := by
  rw [algMult_def, twoLevelPauliHam_charpoly a b hn]
  have hpne : (Polynomial.X - Polynomial.C ((a + b : ℝ) : ℂ)) *
      (Polynomial.X - Polynomial.C ((a - b : ℝ) : ℂ)) ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
  rw [Polynomial.rootMultiplicity_mul hpne, Polynomial.rootMultiplicity_X_sub_C,
    Polynomial.rootMultiplicity_X_sub_C]
  have hne : ((a + b : ℝ) : ℂ) ≠ ((a - b : ℝ) : ℂ) := by
    intro h
    have hreal : a + b = a - b := Complex.ofReal_injective h
    exact hb (by linarith)
  push_cast at hne
  cases sign
  · simp [hne.symm]
  · simp [hne]

/-- **Section 3, Example 1(a), L421**: Projection operators
$P_\pm = \frac{1}{2}(\mathbf{I} \pm \boldsymbol{\sigma} \cdot \mathbf{n})$.
`sign = true` corresponds to $P_+$ and `sign = false` to $P_-$. -/
noncomputable def twoLevelProj (n : Fin 3 → ℝ) (sign : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  (2 : ℂ)⁻¹ • (1 + (if sign then (1 : ℂ) else -1) • TauCeti.pauli n)

/-- Definitional expansion of `twoLevelProj`. -/
theorem twoLevelProj_def (n : Fin 3 → ℝ) (sign : Bool) :
    twoLevelProj n sign = (2 : ℂ)⁻¹ • (1 + (if sign then (1 : ℂ) else -1) • TauCeti.pauli n) := by
  unfold twoLevelProj; rfl

/-- The projectors $P_\pm$ are Hermitian. -/
theorem twoLevelProj_isHermitian (n : Fin 3 → ℝ) (sign : Bool) :
    (twoLevelProj n sign).IsHermitian := by
  rw [twoLevelProj_def]
  cases sign <;>
    simp [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      (TauCeti.isHermitian_pauli n).eq]

/-- Idempotence $P_\pm^2 = P_\pm$ for a unit vector $\mathbf{n}$. -/
theorem twoLevelProj_mul_self {n : Fin 3 → ℝ} (hn : ∑ k : Fin 3, n k ^ 2 = 1) (sign : Bool) :
    twoLevelProj n sign * twoLevelProj n sign = twoLevelProj n sign := by
  have hsq : TauCeti.pauli n * TauCeti.pauli n = 1 := by
    simpa [sq] using pauli_sq_eq_one_of_unit hn
  rw [twoLevelProj_def]
  cases sign
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_smul, one_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.one_mul, Matrix.mul_one, hsq]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  · simp only [↓reduceIte, one_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hsq]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring

/-- Idempotence in power notation: $P_\pm^2 = P_\pm$. -/
theorem twoLevelProj_sq {n : Fin 3 → ℝ} (hn : ∑ k : Fin 3, n k ^ 2 = 1) (sign : Bool) :
    twoLevelProj n sign ^ 2 = twoLevelProj n sign := by
  rw [sq, twoLevelProj_mul_self hn sign]

/-- Orthogonality $P_+ P_- = 0$ (Section 3, Example 1(a), L440). -/
theorem twoLevelProj_true_mul_false {n : Fin 3 → ℝ} (hn : ∑ k : Fin 3, n k ^ 2 = 1) :
    twoLevelProj n true * twoLevelProj n false = 0 := by
  have hsq : TauCeti.pauli n * TauCeti.pauli n = 1 := by
    simpa [sq] using pauli_sq_eq_one_of_unit hn
  rw [twoLevelProj_def, twoLevelProj_def]
  simp only [↓reduceIte, Bool.false_eq_true, one_smul, neg_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_neg, Matrix.one_mul, Matrix.mul_one, hsq]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply,
    smul_eq_mul]
  ring

/-- Orthogonality $P_- P_+ = 0$. -/
theorem twoLevelProj_false_mul_true {n : Fin 3 → ℝ} (hn : ∑ k : Fin 3, n k ^ 2 = 1) :
    twoLevelProj n false * twoLevelProj n true = 0 := by
  have hsq : TauCeti.pauli n * TauCeti.pauli n = 1 := by
    simpa [sq] using pauli_sq_eq_one_of_unit hn
  rw [twoLevelProj_def, twoLevelProj_def]
  simp only [↓reduceIte, Bool.false_eq_true, one_smul, neg_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.neg_mul, Matrix.one_mul, Matrix.mul_one, hsq]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply,
    smul_eq_mul]
  ring

/-- Completeness $P_+ + P_- = \mathbf{I}$. -/
theorem twoLevelProj_add_compl (n : Fin 3 → ℝ) :
    twoLevelProj n true + twoLevelProj n false = 1 := by
  rw [twoLevelProj_def, twoLevelProj_def]
  ext i j
  simp only [↓reduceIte, Bool.false_eq_true, one_smul, neg_smul, Matrix.add_apply,
    Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  ring

/-- Eigenprojector identity $\mathbf{H} P_\pm = (a \pm b) P_\pm$. -/
theorem twoLevelPauliHam_mul_twoLevelProj (a b : ℝ) {n : Fin 3 → ℝ}
    (hn : ∑ k : Fin 3, n k ^ 2 = 1) (sign : Bool) :
    twoLevelPauliHam a b n * twoLevelProj n sign =
      ((if sign then a + b else a - b : ℝ) : ℂ) • twoLevelProj n sign := by
  have hsq : TauCeti.pauli n * TauCeti.pauli n = 1 := by
    simpa [sq] using pauli_sq_eq_one_of_unit hn
  rw [twoLevelPauliHam_def, twoLevelProj_def]
  cases sign
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_smul, one_smul,
      Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_add, Matrix.mul_one, Matrix.mul_neg, hsq]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul,
      Complex.ofReal_sub]
    ring
  · simp only [↓reduceIte, one_smul, Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, hsq]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Complex.ofReal_add]
    ring

/-- **Section 3, Example 1(a), Eq. `\label{eigenvectors}`**: Acting with $P_\pm$ on the reference
spinor $(1, 0)^{\mathrm{T}}$ produces an eigenvector of $\mathbf{H}$ with eigenvalue $a \pm b$. -/
theorem twoLevelPauliHam_mulVec_proj_e0 (a b : ℝ) {n : Fin 3 → ℝ}
    (hn : ∑ k : Fin 3, n k ^ 2 = 1) (sign : Bool) :
    twoLevelPauliHam a b n *ᵥ (twoLevelProj n sign *ᵥ ![(1 : ℂ), 0]) =
      ((if sign then a + b else a - b : ℝ) : ℂ) • (twoLevelProj n sign *ᵥ ![(1 : ℂ), 0]) := by
  rw [Matrix.mulVec_mulVec, twoLevelPauliHam_mul_twoLevelProj a b hn sign, Matrix.smul_mulVec]

/-- **Section 3, Example 1(a), L440**: The projected spinors $P_+ (1, 0)^{\mathrm{T}}$ and
$P_- (1, 0)^{\mathrm{T}}$ are Hermitian-orthogonal as a direct consequence of $P_+ P_- = 0$. -/
theorem twoLevelProj_e0_orthogonal {n : Fin 3 → ℝ} (hn : ∑ k : Fin 3, n k ^ 2 = 1) :
    ∑ j : Fin 2, star ((twoLevelProj n true *ᵥ ![(1 : ℂ), 0]) j) *
        (twoLevelProj n false *ᵥ ![(1 : ℂ), 0]) j = 0 := by
  have hzero : twoLevelProj n true * twoLevelProj n false = 0 :=
    twoLevelProj_true_mul_false hn
  have h00 := congrFun (congrFun hzero 0) 0
  simp only [Matrix.mul_apply, Matrix.zero_apply] at h00
  have hherm := twoLevelProj_isHermitian n true
  have hstar : ∀ j : Fin 2,
      star ((twoLevelProj n true *ᵥ ![(1 : ℂ), 0]) j) = twoLevelProj n true 0 j := fun j ↦ by
    have hmul : (twoLevelProj n true *ᵥ ![(1 : ℂ), 0]) j = twoLevelProj n true j 0 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hmul]
    exact congrFun (congrFun hherm 0) j
  have hcol : ∀ j : Fin 2,
      (twoLevelProj n false *ᵥ ![(1 : ℂ), 0]) j = twoLevelProj n false j 0 := fun j ↦ by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp_rw [hstar, hcol]
  exact h00

/-- **Section 3, Example 1(a), L444**: $\frac{1}{2}\mathrm{Tr}[\mathbf{H}] = a$. -/
theorem twoLevelPauliHam_trace (a b : ℝ) (n : Fin 3 → ℝ) :
    (2 : ℂ)⁻¹ * (twoLevelPauliHam a b n).trace = (a : ℂ) := by
  rw [twoLevelPauliHam_def, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_one, TauCeti.trace_pauli]
  simp only [Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul, mul_zero, add_zero]
  ring

/-- **Section 3, Example 1(a), L444–445**: $\frac{1}{2}\mathrm{Tr}[\mathbf{H}^2] = a^2 + b^2$
for a unit vector $\mathbf{n}$. -/
theorem twoLevelPauliHam_sq_trace (a b : ℝ) {n : Fin 3 → ℝ} (hn : ∑ k : Fin 3, n k ^ 2 = 1) :
    (2 : ℂ)⁻¹ * (twoLevelPauliHam a b n ^ 2).trace = ((a ^ 2 + b ^ 2 : ℝ) : ℂ) := by
  have hsq : TauCeti.pauli n * TauCeti.pauli n = 1 := by
    simpa [sq] using pauli_sq_eq_one_of_unit hn
  have hH2 : twoLevelPauliHam a b n ^ 2 =
      ((a ^ 2 + b ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (2 * (a : ℂ) * (b : ℂ)) • TauCeti.pauli n := by
    rw [sq, twoLevelPauliHam_def]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hsq]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_add,
      Complex.ofReal_pow]
    ring
  rw [hH2, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one,
    TauCeti.trace_pauli]
  simp only [Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul, mul_zero, add_zero]
  ring

/-- Trace of $\sigma_k \mathbf{H}$ recovers $2 b n_k$. -/
theorem trace_pauli_single_mul_twoLevelPauliHam (a b : ℝ) (n : Fin 3 → ℝ) (k : Fin 3) :
    (2 : ℂ)⁻¹ * (TauCeti.pauli (Pi.single k 1) * twoLevelPauliHam a b n).trace =
      ((b * n k : ℝ) : ℂ) := by
  rw [twoLevelPauliHam_def, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, TauCeti.trace_pauli,
    TauCeti.trace_pauli_mul_pauli]
  have hdot : Pi.single k (1 : ℝ) ⬝ᵥ n = n k := by
    simp [dotProduct, Pi.single_apply]
  rw [hdot]
  simp only [smul_eq_mul, mul_zero, zero_add, Complex.ofReal_mul]
  ring

/-- **Section 3, Example 1(a), L449–453**: Trace reconstruction of the unit vector $\mathbf{n}$:
$n_k = \frac{\frac{1}{2}\mathrm{Tr}[\sigma_k \mathbf{H}]}{\sqrt{\frac{1}{2}
\mathrm{Tr}[\mathbf{H}^2] - \frac{1}{4}\mathrm{Tr}[\mathbf{H}]^2}}$ for $b > 0$ and
$\|\mathbf{n}\| = 1$. -/
theorem twoLevelPauliHam_reconstruct_n (a b : ℝ) {n : Fin 3 → ℝ} (hb : 0 < b)
    (hn : ∑ k : Fin 3, n k ^ 2 = 1) (k : Fin 3) :
    let H := twoLevelPauliHam a b n
    (2 : ℂ)⁻¹ * (TauCeti.pauli (Pi.single k 1) * H).trace /
        (Real.sqrt ((2 : ℝ)⁻¹ * (H ^ 2).trace.re - (4 : ℝ)⁻¹ * H.trace.re ^ 2) : ℂ) =
      (n k : ℂ) := by
  intro H
  have htr : H.trace = (2 * a : ℂ) := by
    have h := twoLevelPauliHam_trace a b n
    linear_combination 2 * h
  have htr2 : (H ^ 2).trace = (2 * (a ^ 2 + b ^ 2) : ℂ) := by
    have h := twoLevelPauliHam_sq_trace a b hn
    simp only [Complex.ofReal_add, Complex.ofReal_pow] at h
    linear_combination 2 * h
  have htr_re : H.trace.re = 2 * a := by
    rw [htr]; norm_cast
  have htr2_re : (H ^ 2).trace.re = 2 * (a ^ 2 + b ^ 2) := by
    rw [htr2]; norm_cast
  have hrad : (2 : ℝ)⁻¹ * (H ^ 2).trace.re - (4 : ℝ)⁻¹ * H.trace.re ^ 2 = b ^ 2 := by
    rw [htr_re, htr2_re]; ring
  rw [hrad, Real.sqrt_sq (le_of_lt hb), trace_pauli_single_mul_twoLevelPauliHam,
    Complex.ofReal_mul]
  have hbne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hb)
  field_simp [hbne]

/-! ### General $2 \times 2$ Hermitian parametrization and explicit eigenvectors $\chi_\pm$ -/

/-- **Section 3, Example 1(a), L457–465**: Standard parametrization of a $2 \times 2$ Hermitian
Hamiltonian $\mathbf{H} = \begin{pmatrix} V_{11} & V_{12} \\ V_{12}^* & V_{22} \end{pmatrix}$. -/
def twoLevelHam (V₁₁ V₂₂ : ℝ) (V₁₂ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(V₁₁ : ℂ), V₁₂; star V₁₂, (V₂₂ : ℂ)]

/-- Definitional expansion of `twoLevelHam`. -/
theorem twoLevelHam_def (V₁₁ V₂₂ : ℝ) (V₁₂ : ℂ) :
    twoLevelHam V₁₁ V₂₂ V₁₂ = !![(V₁₁ : ℂ), V₁₂; star V₁₂, (V₂₂ : ℂ)] := by
  unfold twoLevelHam; rfl

/-- `twoLevelHam V₁₁ V₂₂ V₁₂` is Hermitian. -/
theorem twoLevelHam_isHermitian (V₁₁ V₂₂ : ℝ) (V₁₂ : ℂ) :
    (twoLevelHam V₁₁ V₂₂ V₁₂).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twoLevelHam_def]

/-- Every $2 \times 2$ Hermitian matrix has the form `twoLevelHam`. -/
theorem isHermitian_fin_two_eq_twoLevelHam {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.IsHermitian) :
    H = twoLevelHam (H 0 0).re (H 1 1).re (H 0 1) := by
  have h00 : (H 0 0).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hH 0) 0)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h
    linarith
  have h11 : (H 1 1).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hH 1) 1)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h
    linarith
  have h10 : star (H 0 1) = H 1 0 := congrFun (congrFun hH 1) 0
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twoLevelHam_def, Complex.ext_iff, h00, h11, h10]

/-- **Section 3, Example 1(a), L473**: Level-splitting parameter
$\omega = \sqrt{(V_{11} - V_{22})^2 + 4 |V_{12}|^2}$. -/
noncomputable def twoLevelOmega (V₁₁ V₂₂ : ℝ) (V₁₂ : ℂ) : ℝ :=
  Real.sqrt ((V₁₁ - V₂₂) ^ 2 + 4 * ‖V₁₂‖ ^ 2)

/-- Definitional expansion of `twoLevelOmega`. -/
theorem twoLevelOmega_def (V₁₁ V₂₂ : ℝ) (V₁₂ : ℂ) :
    twoLevelOmega V₁₁ V₂₂ V₁₂ = Real.sqrt ((V₁₁ - V₂₂) ^ 2 + 4 * ‖V₁₂‖ ^ 2) := by
  unfold twoLevelOmega; rfl

/-- `twoLevelOmega` is nonnegative. -/
theorem twoLevelOmega_nonneg (V₁₁ V₂₂ : ℝ) (V₁₂ : ℂ) : 0 ≤ twoLevelOmega V₁₁ V₂₂ V₁₂ :=
  Real.sqrt_nonneg _

/-- Squared formula $\omega^2 = (V_{11} - V_{22})^2 + 4 |V_{12}|^2$. -/
theorem twoLevelOmega_sq (V₁₁ V₂₂ : ℝ) (V₁₂ : ℂ) :
    twoLevelOmega V₁₁ V₂₂ V₁₂ ^ 2 = (V₁₁ - V₂₂) ^ 2 + 4 * ‖V₁₂‖ ^ 2 := by
  rw [twoLevelOmega_def, Real.sq_sqrt (by positivity)]

/-- When $V_{12} \ne 0$, the splitting $\omega$ is strictly positive and strictly exceeds
$|V_{11} - V_{22}|$. -/
theorem twoLevelOmega_pos_of_ne_zero (V₁₁ V₂₂ : ℝ) {V₁₂ : ℂ} (hV : V₁₂ ≠ 0) :
    0 < twoLevelOmega V₁₁ V₂₂ V₁₂ ∧ |V₁₁ - V₂₂| < twoLevelOmega V₁₁ V₂₂ V₁₂ := by
  have hnorm : 0 < ‖V₁₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hV)
  have hpos : 0 < twoLevelOmega V₁₁ V₂₂ V₁₂ := by
    rw [twoLevelOmega_def]
    exact Real.sqrt_pos.mpr (by positivity)
  refine ⟨hpos, ?_⟩
  have hsq : |V₁₁ - V₂₂| ^ 2 < twoLevelOmega V₁₁ V₂₂ V₁₂ ^ 2 := by
    rw [sq_abs, twoLevelOmega_sq]
    linarith
  nlinarith [abs_nonneg (V₁₁ - V₂₂), hpos]

/-- **Section 3, Example 1(a), L469**: Eigenvalues
$\lambda_\pm = \frac{V_{11} + V_{22} \pm \omega}{2}$ of `twoLevelHam V₁₁ V₂₂ V₁₂`. -/
noncomputable def twoLevelEig (V₁₁ V₂₂ : ℝ) (V₁₂ : ℂ) (sign : Bool) : ℝ :=
  (V₁₁ + V₂₂ + (if sign then twoLevelOmega V₁₁ V₂₂ V₁₂ else -twoLevelOmega V₁₁ V₂₂ V₁₂)) / 2

/-- Definitional expansion of `twoLevelEig`. -/
theorem twoLevelEig_def (V₁₁ V₂₂ : ℝ) (V₁₂ : ℂ) (sign : Bool) :
    twoLevelEig V₁₁ V₂₂ V₁₂ sign =
      (V₁₁ + V₂₂ +
        (if sign then twoLevelOmega V₁₁ V₂₂ V₁₂ else -twoLevelOmega V₁₁ V₂₂ V₁₂)) / 2 := by
  unfold twoLevelEig; rfl

/-- Pauli unit vector $\mathbf{n} = (2 \mathrm{Re} V_{12} / \omega,
-2 \mathrm{Im} V_{12} / \omega, (V_{11} - V_{22}) / \omega)$ associated to `twoLevelHam`. -/
noncomputable def twoLevelPauliVec (V₁₁ V₂₂ : ℝ) (V₁₂ : ℂ) : Fin 3 → ℝ :=
  let ω := twoLevelOmega V₁₁ V₂₂ V₁₂
  ![2 * V₁₂.re / ω, -2 * V₁₂.im / ω, (V₁₁ - V₂₂) / ω]

/-- Definitional expansion of `twoLevelPauliVec`. -/
theorem twoLevelPauliVec_def (V₁₁ V₂₂ : ℝ) (V₁₂ : ℂ) :
    twoLevelPauliVec V₁₁ V₂₂ V₁₂ =
      ![2 * V₁₂.re / twoLevelOmega V₁₁ V₂₂ V₁₂,
        -2 * V₁₂.im / twoLevelOmega V₁₁ V₂₂ V₁₂,
        (V₁₁ - V₂₂) / twoLevelOmega V₁₁ V₂₂ V₁₂] := by
  unfold twoLevelPauliVec; rfl

/-- When $\omega \ne 0$, `twoLevelPauliVec V₁₁ V₂₂ V₁₂` is a real unit vector. -/
theorem twoLevelPauliVec_unit (V₁₁ V₂₂ : ℝ) (V₁₂ : ℂ) (hω : twoLevelOmega V₁₁ V₂₂ V₁₂ ≠ 0) :
    ∑ k : Fin 3, twoLevelPauliVec V₁₁ V₂₂ V₁₂ k ^ 2 = 1 := by
  rw [twoLevelPauliVec_def, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  have hsq : twoLevelOmega V₁₁ V₂₂ V₁₂ ^ 2 = (V₁₁ - V₂₂) ^ 2 + 4 * (V₁₂.re ^ 2 + V₁₂.im ^ 2) := by
    rw [twoLevelOmega_sq, norm_sq_eq_re_sq_add_im_sq]
  field_simp [hω]
  linarith

/-- Equivalence of `twoLevelHam` with `twoLevelPauliHam` whenever $\omega \ne 0$. -/
theorem twoLevelHam_eq_twoLevelPauliHam (V₁₁ V₂₂ : ℝ) (V₁₂ : ℂ)
    (hω : twoLevelOmega V₁₁ V₂₂ V₁₂ ≠ 0) :
    twoLevelHam V₁₁ V₂₂ V₁₂ =
      twoLevelPauliHam ((V₁₁ + V₂₂) / 2) (twoLevelOmega V₁₁ V₂₂ V₁₂ / 2)
        (twoLevelPauliVec V₁₁ V₂₂ V₁₂) := by
  have hωC : (twoLevelOmega V₁₁ V₂₂ V₁₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [twoLevelHam_def, twoLevelPauliHam_def, twoLevelPauliVec_def, TauCeti.pauli_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, smul_eq_mul, ↓reduceIte,
      mul_one] <;>
    apply Complex.ext <;> simp <;> field_simp [hω] <;> ring

/-- Converse equivalence expressing `twoLevelPauliHam` as `twoLevelHam`. -/
theorem twoLevelPauliHam_eq_twoLevelHam (a b : ℝ) (n : Fin 3 → ℝ) :
    twoLevelPauliHam a b n =
      twoLevelHam (a + b * n 2) (a - b * n 2) ((b * n 0 : ℂ) - (b * n 1 : ℂ) * Complex.I) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [twoLevelHam_def, twoLevelPauliHam_def, TauCeti.pauli_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val',
      smul_eq_mul, ↓reduceIte, mul_one] <;>
    apply Complex.ext <;> simp; ring

/-- Determinant of `charMat (twoLevelHam V₁₁ V₂₂ V₁₂) (twoLevelEig V₁₁ V₂₂ V₁₂ sign)` vanishes. -/
theorem twoLevelHam_det_charMat_eig (V₁₁ V₂₂ : ℝ) (V₁₂ : ℂ) (sign : Bool) :
    (charMat (twoLevelHam V₁₁ V₂₂ V₁₂) (twoLevelEig V₁₁ V₂₂ V₁₂ sign : ℂ)).det = 0 := by
  rw [Matrix.det_fin_two]
  have hsqC : (twoLevelOmega V₁₁ V₂₂ V₁₂ : ℂ) ^ 2 =
      ((V₁₁ : ℂ) - (V₂₂ : ℂ)) ^ 2 + 4 * (V₁₂ * star V₁₂) := by
    have hsq := twoLevelOmega_sq V₁₁ V₂₂ V₁₂
    rw [complex_mul_star_eq_norm_sq]
    exact_mod_cast hsq
  cases sign <;>
    simp only [charMat_apply, twoLevelHam_def, twoLevelEig_def, ↓reduceIte, Bool.false_eq_true,
      show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_div,
      Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_ofNat] <;>
    linear_combination (4 : ℂ)⁻¹ * hsqC

/-- When $\omega \ne 0$, the eigenvalues $\lambda_\pm$ of `twoLevelHam` have algebraic
multiplicity $1$. -/
theorem twoLevelHam_algMult_eig (V₁₁ V₂₂ : ℝ) (V₁₂ : ℂ) (hω : twoLevelOmega V₁₁ V₂₂ V₁₂ ≠ 0)
    (sign : Bool) :
    algMult (twoLevelHam V₁₁ V₂₂ V₁₂) (twoLevelEig V₁₁ V₂₂ V₁₂ sign : ℂ) = 1 := by
  rw [twoLevelHam_eq_twoLevelPauliHam V₁₁ V₂₂ V₁₂ hω]
  have hb : twoLevelOmega V₁₁ V₂₂ V₁₂ / 2 ≠ 0 := div_ne_zero hω two_ne_zero
  have heig : (twoLevelEig V₁₁ V₂₂ V₁₂ sign : ℂ) =
      ((if sign then (V₁₁ + V₂₂) / 2 + twoLevelOmega V₁₁ V₂₂ V₁₂ / 2
        else (V₁₁ + V₂₂) / 2 - twoLevelOmega V₁₁ V₂₂ V₁₂ / 2 : ℝ) : ℂ) := by
    cases sign <;> simp [twoLevelEig_def] <;> ring
  rw [heig]
  exact twoLevelPauliHam_algMult_pm ((V₁₁ + V₂₂) / 2) (twoLevelOmega V₁₁ V₂₂ V₁₂ / 2)
    (twoLevelPauliVec_unit V₁₁ V₂₂ V₁₂ hω) hb sign

/-- **Section 3, Example 1(a), L477–483**: Explicit matrix entries of the projectors $P_\pm$ in
the $(V_{11}, V_{22}, V_{12})$ parametrization. -/
theorem twoLevelProj_twoLevelHam_entries (V₁₁ V₂₂ : ℝ) (V₁₂ : ℂ)
    (hω : twoLevelOmega V₁₁ V₂₂ V₁₂ ≠ 0) (sign : Bool) :
    let ω : ℂ := (twoLevelOmega V₁₁ V₂₂ V₁₂ : ℂ)
    let sgn : ℂ := if sign then 1 else -1
    twoLevelProj (twoLevelPauliVec V₁₁ V₂₂ V₁₂) sign =
      !![(2 : ℂ)⁻¹ + sgn * ((V₁₁ : ℂ) - (V₂₂ : ℂ)) / (2 * ω), sgn * V₁₂ / ω;
         sgn * star V₁₂ / ω, (2 : ℂ)⁻¹ - sgn * ((V₁₁ : ℂ) - (V₂₂ : ℂ)) / (2 * ω)] := by
  intro ω sgn
  have hωC : (twoLevelOmega V₁₁ V₂₂ V₁₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  ext i j
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl <;>
    cases sign <;>
    simp only [twoLevelProj_def, twoLevelPauliVec_def, TauCeti.pauli_apply, Matrix.smul_apply,
      Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, smul_eq_mul,
      ↓reduceIte, Bool.false_eq_true, show (0 : Fin 2) ≠ 1 by decide,
      show (1 : Fin 2) ≠ 0 by decide, ω, sgn]
  · push_cast; field_simp [hωC]
  · push_cast; field_simp [hωC]
  · apply Complex.ext <;> simp <;> field_simp [hω]
  · apply Complex.ext <;> simp <;> field_simp [hω]
  · apply Complex.ext <;> simp <;> field_simp [hω]
  · apply Complex.ext <;> simp <;> field_simp [hω]
  · push_cast; field_simp [hωC]; ring
  · push_cast; field_simp [hωC]; ring

/-- **Section 3, Example 1(a), Eq. `\label{two level ev}`**: Explicit normalized eigenvectors
$\chi_\pm$ parameterized by a coherent unit-modulus square root $u$ of $V_{12} / |V_{12}|$. -/
noncomputable def twoLevelChi (V₁₁ V₂₂ : ℝ) (V₁₂ u : ℂ) (sign : Bool) : Fin 2 → ℂ :=
  let ω := twoLevelOmega V₁₁ V₂₂ V₁₂
  let sgn : ℝ := if sign then 1 else -1
  ![u * (Real.sqrt ((2 : ℝ)⁻¹ + sgn * (V₁₁ - V₂₂) / (2 * ω)) : ℂ),
    (if sign then (1 : ℂ) else -1) * star u *
      (Real.sqrt ((2 : ℝ)⁻¹ - sgn * (V₁₁ - V₂₂) / (2 * ω)) : ℂ)]

/-- Definitional expansion of `twoLevelChi`. -/
theorem twoLevelChi_def (V₁₁ V₂₂ : ℝ) (V₁₂ u : ℂ) (sign : Bool) :
    twoLevelChi V₁₁ V₂₂ V₁₂ u sign =
      ![u * (Real.sqrt ((2 : ℝ)⁻¹ +
          (if sign then (1 : ℝ) else -1) * (V₁₁ - V₂₂) / (2 * twoLevelOmega V₁₁ V₂₂ V₁₂)) : ℂ),
        (if sign then (1 : ℂ) else -1) * star u *
          (Real.sqrt ((2 : ℝ)⁻¹ -
            (if sign then (1 : ℝ) else -1) * (V₁₁ - V₂₂) /
              (2 * twoLevelOmega V₁₁ V₂₂ V₁₂)) : ℂ)] := by
  unfold twoLevelChi; rfl

/-- For every nonzero $V_{12} \in \mathbb{C}$, there exists a coherent unit-modulus phase $u$ with
$\|u\| = 1$ and $u^2 = V_{12} / \|V_{12}\|$. -/
theorem exists_unit_phase_sq_eq {V₁₂ : ℂ} (hV : V₁₂ ≠ 0) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ u ^ 2 = V₁₂ / (‖V₁₂‖ : ℂ) := by
  refine ⟨Complex.exp (((V₁₂.arg / 2 : ℝ) : ℂ) * Complex.I), ?_, ?_⟩
  · exact Complex.norm_exp_ofReal_mul_I (V₁₂.arg / 2)
  · rw [sq, ← Complex.exp_add]
    have hexp : ((V₁₂.arg / 2 : ℝ) : ℂ) * Complex.I + ((V₁₂.arg / 2 : ℝ) : ℂ) * Complex.I =
        (V₁₂.arg : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp]
    have hpolar := Complex.norm_mul_exp_arg_mul_I V₁₂
    have hnorm : (‖V₁₂‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hV)
    exact eq_div_of_mul_eq hnorm (by rw [mul_comm, hpolar])

private lemma twoLevel_c_s_identities (V₁₁ V₂₂ : ℝ) {V₁₂ : ℂ} (hV : V₁₂ ≠ 0) (sign : Bool) :
    let ω := twoLevelOmega V₁₁ V₂₂ V₁₂
    let sgn : ℝ := if sign then 1 else -1
    let c := Real.sqrt ((2 : ℝ)⁻¹ + sgn * (V₁₁ - V₂₂) / (2 * ω))
    let s := Real.sqrt ((2 : ℝ)⁻¹ - sgn * (V₁₁ - V₂₂) / (2 * ω))
    0 < c ∧ 0 < s ∧
      c ^ 2 = (2 : ℝ)⁻¹ + sgn * (V₁₁ - V₂₂) / (2 * ω) ∧
      s ^ 2 = (2 : ℝ)⁻¹ - sgn * (V₁₁ - V₂₂) / (2 * ω) ∧
      c * s = ‖V₁₂‖ / ω := by
  intro ω sgn c s
  obtain ⟨hωpos, habs⟩ := twoLevelOmega_pos_of_ne_zero V₁₁ V₂₂ hV
  have hωne : ω ≠ 0 := ne_of_gt hωpos
  have hle : |sgn * (V₁₁ - V₂₂)| < ω := by
    cases sign
    · simp only [sgn, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, abs_neg]
      exact habs
    · simp only [sgn, ↓reduceIte, one_mul]
      exact habs
  have hc_pos_arg : 0 < (2 : ℝ)⁻¹ + sgn * (V₁₁ - V₂₂) / (2 * ω) := by
    have h1 : -(ω) < sgn * (V₁₁ - V₂₂) := (abs_lt.mp hle).1
    have : 0 < (ω + sgn * (V₁₁ - V₂₂)) / (2 * ω) := div_pos (by linarith) (by positivity)
    have heq : (2 : ℝ)⁻¹ + sgn * (V₁₁ - V₂₂) / (2 * ω) = (ω + sgn * (V₁₁ - V₂₂)) / (2 * ω) := by
      field_simp [hωne]
    linarith
  have hs_pos_arg : 0 < (2 : ℝ)⁻¹ - sgn * (V₁₁ - V₂₂) / (2 * ω) := by
    have h2 : sgn * (V₁₁ - V₂₂) < ω := (abs_lt.mp hle).2
    have : 0 < (ω - sgn * (V₁₁ - V₂₂)) / (2 * ω) := div_pos (by linarith) (by positivity)
    have heq : (2 : ℝ)⁻¹ - sgn * (V₁₁ - V₂₂) / (2 * ω) = (ω - sgn * (V₁₁ - V₂₂)) / (2 * ω) := by
      field_simp [hωne]
    linarith
  have hc_sq : c ^ 2 = (2 : ℝ)⁻¹ + sgn * (V₁₁ - V₂₂) / (2 * ω) :=
    Real.sq_sqrt (le_of_lt hc_pos_arg)
  have hs_sq : s ^ 2 = (2 : ℝ)⁻¹ - sgn * (V₁₁ - V₂₂) / (2 * ω) :=
    Real.sq_sqrt (le_of_lt hs_pos_arg)
  refine ⟨Real.sqrt_pos.mpr hc_pos_arg, Real.sqrt_pos.mpr hs_pos_arg, hc_sq, hs_sq, ?_⟩
  have hcs_sq : (c * s) ^ 2 = (‖V₁₂‖ / ω) ^ 2 := by
    rw [mul_pow, hc_sq, hs_sq]
    have hωsq : ω ^ 2 = (V₁₁ - V₂₂) ^ 2 + 4 * ‖V₁₂‖ ^ 2 := twoLevelOmega_sq V₁₁ V₂₂ V₁₂
    have hsgn2 : sgn ^ 2 = 1 := by cases sign <;> simp [sgn]
    field_simp [hωne]
    linear_combination (4 * ‖V₁₂‖ ^ 2) * (by linarith : (1 : ℝ) - 1 = 0) +
      hωsq - (V₁₁ - V₂₂) ^ 2 * hsgn2
  have hcs_nn : 0 ≤ c * s := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hrhs_nn : 0 ≤ ‖V₁₂‖ / ω := div_nonneg (norm_nonneg _) (le_of_lt hωpos)
  nlinarith

/-- **Section 3, Example 1(a), Eq. `\label{eigenvectors}` → Eq. `\label{two level ev}`**:
$\chi_\pm$ arises from normalizing $P_\pm (1, 0)^{\mathrm{T}}$ by the factor
$N_\pm = u / \sqrt{\frac{1}{2} \pm \frac{V_{11} - V_{22}}{2\omega}}$. -/
theorem twoLevelChi_eq_smul_proj_e0 (V₁₁ V₂₂ : ℝ) {V₁₂ u : ℂ} (hV : V₁₂ ≠ 0) (hu : ‖u‖ = 1)
    (hu2 : u ^ 2 = V₁₂ / (‖V₁₂‖ : ℂ)) (sign : Bool) :
    let ω := twoLevelOmega V₁₁ V₂₂ V₁₂
    let sgn : ℝ := if sign then 1 else -1
    let c := Real.sqrt ((2 : ℝ)⁻¹ + sgn * (V₁₁ - V₂₂) / (2 * ω))
    twoLevelChi V₁₁ V₂₂ V₁₂ u sign =
      (u / (c : ℂ)) • (twoLevelProj (twoLevelPauliVec V₁₁ V₂₂ V₁₂) sign *ᵥ ![(1 : ℂ), 0]) := by
  intro ω sgn c
  obtain ⟨hωpos, _⟩ := twoLevelOmega_pos_of_ne_zero V₁₁ V₂₂ hV
  have hωne : ω ≠ 0 := ne_of_gt hωpos
  obtain ⟨hcpos, _, hcsq, _, hcs⟩ := twoLevel_c_s_identities V₁₁ V₂₂ hV sign
  have hcne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hcpos)
  have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hωne
  have hVnorm : (‖V₁₂‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hV)
  have hstar_sq : star u ^ 2 = star V₁₂ / (‖V₁₂‖ : ℂ) := by
    have h := congrArg star hu2
    simpa [star_pow, star_div₀] using h
  have hVstar : star V₁₂ = (‖V₁₂‖ : ℂ) * star u ^ 2 := by
    rw [hstar_sq, mul_div_cancel₀ _ hVnorm]
  have hu_mul_star : u * star u = 1 := unit_phase_mul_star hu
  rw [twoLevelProj_twoLevelHam_entries V₁₁ V₂₂ V₁₂ hωne sign]
  ext j
  rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
  · simp only [twoLevelChi_def, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
      Matrix.cons_val', mul_one, mul_zero, add_zero]
    have hcsqC : (c : ℂ) ^ 2 = (2 : ℂ)⁻¹ + (if sign then (1 : ℂ) else -1) *
        ((V₁₁ : ℂ) - (V₂₂ : ℂ)) / (2 * (ω : ℂ)) := by
      have h := congrArg Complex.ofReal hcsq
      cases sign <;> simp only [↓reduceIte, Bool.false_eq_true] at h ⊢ <;>
        (push_cast at h; exact h)
    rw [← hcsqC]
    change u * (c : ℂ) = u / (c : ℂ) * (c : ℂ) ^ 2
    field_simp [hcne]
  · simp only [twoLevelChi_def, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
      Matrix.cons_val', mul_one, mul_zero, add_zero]
    have hcsC : (c : ℂ) * (Real.sqrt ((2 : ℝ)⁻¹ -
        (if sign then (1 : ℝ) else -1) * (V₁₁ - V₂₂) / (2 * ω)) : ℂ) =
        (‖V₁₂‖ : ℂ) / (ω : ℂ) := by
      have h := congrArg Complex.ofReal hcs
      rwa [Complex.ofReal_mul, Complex.ofReal_div] at h
    rw [hVstar]
    have hstep :
        u / (c : ℂ) * ((if sign then (1 : ℂ) else -1) * ((‖V₁₂‖ : ℂ) * star u ^ 2) / (ω : ℂ)) =
          (if sign then (1 : ℂ) else -1) * (u * star u) * star u *
            (((‖V₁₂‖ : ℂ) / (ω : ℂ)) / (c : ℂ)) := by ring
    rw [hstep, hu_mul_star, mul_one, ← hcsC, mul_div_cancel_left₀ _ hcne]

/-- **Section 3, Example 1(a), Eq. `\label{two level ev}`**: $\chi_\pm$ is an eigenvector of
`twoLevelHam V₁₁ V₂₂ V₁₂` with eigenvalue $\lambda_\pm$. -/
theorem twoLevelChi_isEigenvector (V₁₁ V₂₂ : ℝ) {V₁₂ u : ℂ} (hV : V₁₂ ≠ 0) (hu : ‖u‖ = 1)
    (hu2 : u ^ 2 = V₁₂ / (‖V₁₂‖ : ℂ)) (sign : Bool) :
    twoLevelHam V₁₁ V₂₂ V₁₂ *ᵥ twoLevelChi V₁₁ V₂₂ V₁₂ u sign =
      (twoLevelEig V₁₁ V₂₂ V₁₂ sign : ℂ) • twoLevelChi V₁₁ V₂₂ V₁₂ u sign := by
  obtain ⟨hωpos, _⟩ := twoLevelOmega_pos_of_ne_zero V₁₁ V₂₂ hV
  have hωne : twoLevelOmega V₁₁ V₂₂ V₁₂ ≠ 0 := ne_of_gt hωpos
  rw [twoLevelChi_eq_smul_proj_e0 V₁₁ V₂₂ hV hu hu2 sign, Matrix.mulVec_smul,
    twoLevelHam_eq_twoLevelPauliHam V₁₁ V₂₂ V₁₂ hωne,
    twoLevelPauliHam_mulVec_proj_e0 ((V₁₁ + V₂₂) / 2) (twoLevelOmega V₁₁ V₂₂ V₁₂ / 2)
      (twoLevelPauliVec_unit V₁₁ V₂₂ V₁₂ hωne) sign, smul_comm]
  congr 1
  cases sign <;> simp [twoLevelEig_def] <;> ring

/-- **Section 3, Example 1(a), L439**: $\chi_\pm$ has unit Hermitian norm
($\chi_\pm^\dagger \chi_\pm = 1$). -/
theorem twoLevelChi_normSq (V₁₁ V₂₂ : ℝ) {V₁₂ u : ℂ} (hω : twoLevelOmega V₁₁ V₂₂ V₁₂ ≠ 0)
    (hu : ‖u‖ = 1) (sign : Bool) :
    ∑ j : Fin 2, star (twoLevelChi V₁₁ V₂₂ V₁₂ u sign j) *
        twoLevelChi V₁₁ V₂₂ V₁₂ u sign j = 1 := by
  set ω := twoLevelOmega V₁₁ V₂₂ V₁₂
  set sgn : ℝ := if sign then 1 else -1
  have hωpos : 0 < ω := lt_of_le_of_ne (twoLevelOmega_nonneg V₁₁ V₂₂ V₁₂) hω.symm
  have habs : |V₁₁ - V₂₂| ≤ ω := by
    have hsq : |V₁₁ - V₂₂| ^ 2 ≤ ω ^ 2 := by
      rw [sq_abs, twoLevelOmega_sq]
      exact le_add_of_nonneg_right (by positivity)
    nlinarith [abs_nonneg (V₁₁ - V₂₂), hωpos]
  have h1nn : 0 ≤ (2 : ℝ)⁻¹ + sgn * (V₁₁ - V₂₂) / (2 * ω) := by
    have hle : -(ω) ≤ sgn * (V₁₁ - V₂₂) := by
      cases sign <;> simp only [sgn, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul] <;>
        linarith [(abs_le.mp habs).1, (abs_le.mp habs).2]
    have : 0 ≤ (ω + sgn * (V₁₁ - V₂₂)) / (2 * ω) := div_nonneg (by linarith) (by positivity)
    have heq : (2 : ℝ)⁻¹ + sgn * (V₁₁ - V₂₂) / (2 * ω) = (ω + sgn * (V₁₁ - V₂₂)) / (2 * ω) := by
      field_simp [hω]
    linarith
  have h2nn : 0 ≤ (2 : ℝ)⁻¹ - sgn * (V₁₁ - V₂₂) / (2 * ω) := by
    have hle : sgn * (V₁₁ - V₂₂) ≤ ω := by
      cases sign <;> simp only [sgn, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul] <;>
        linarith [(abs_le.mp habs).1, (abs_le.mp habs).2]
    have : 0 ≤ (ω - sgn * (V₁₁ - V₂₂)) / (2 * ω) := div_nonneg (by linarith) (by positivity)
    have heq : (2 : ℝ)⁻¹ - sgn * (V₁₁ - V₂₂) / (2 * ω) = (ω - sgn * (V₁₁ - V₂₂)) / (2 * ω) := by
      field_simp [hω]
    linarith
  have hst1 : (starRingEnd ℂ) u * u = 1 := unit_phase_star_mul hu
  have hst2 : u * (starRingEnd ℂ) u = 1 := unit_phase_mul_star hu
  rw [Fin.sum_univ_two, twoLevelChi_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, star_mul, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_conj]
  have hsq1 : (Real.sqrt ((2 : ℝ)⁻¹ + sgn * (V₁₁ - V₂₂) / (2 * ω)) : ℂ) ^ 2 =
      (((2 : ℝ)⁻¹ + sgn * (V₁₁ - V₂₂) / (2 * ω) : ℝ) : ℂ) := by
    have h := congrArg Complex.ofReal (Real.sq_sqrt h1nn)
    rwa [Complex.ofReal_pow] at h
  have hsq2 : (Real.sqrt ((2 : ℝ)⁻¹ - sgn * (V₁₁ - V₂₂) / (2 * ω)) : ℂ) ^ 2 =
      (((2 : ℝ)⁻¹ - sgn * (V₁₁ - V₂₂) / (2 * ω) : ℝ) : ℂ) := by
    have h := congrArg Complex.ofReal (Real.sq_sqrt h2nn)
    rwa [Complex.ofReal_pow] at h
  trans ((starRingEnd ℂ) u * u) *
      (Real.sqrt ((2 : ℝ)⁻¹ + sgn * (V₁₁ - V₂₂) / (2 * ω)) : ℂ) ^ 2 +
      (u * (starRingEnd ℂ) u) *
      (Real.sqrt ((2 : ℝ)⁻¹ - sgn * (V₁₁ - V₂₂) / (2 * ω)) : ℂ) ^ 2
  · cases sign <;>
      simp only [sgn, ↓reduceIte, Bool.false_eq_true, map_neg, map_one] <;>
      ring
  · rw [hst1, hst2, hsq1, hsq2]
    push_cast
    ring

/-- **Section 3, Example 1(a), L440**: $\chi_+$ and $\chi_-$ are Hermitian-orthogonal
($\chi_+^\dagger \chi_- = 0$). -/
theorem twoLevelChi_orthogonal (V₁₁ V₂₂ : ℝ) (V₁₂ : ℂ) {u : ℂ} (hu : ‖u‖ = 1) :
    ∑ j : Fin 2, star (twoLevelChi V₁₁ V₂₂ V₁₂ u true j) *
        twoLevelChi V₁₁ V₂₂ V₁₂ u false j = 0 := by
  have hst1 : (starRingEnd ℂ) u * u = 1 := unit_phase_star_mul hu
  have hst2 : u * (starRingEnd ℂ) u = 1 := unit_phase_mul_star hu
  rw [Fin.sum_univ_two, twoLevelChi_def, twoLevelChi_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, Bool.false_eq_true, one_mul,
    neg_mul, neg_div, sub_neg_eq_add, ← sub_eq_add_neg, star_mul, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_conj]
  trans ((starRingEnd ℂ) u * u - u * (starRingEnd ℂ) u) *
    ((Real.sqrt ((2 : ℝ)⁻¹ + (V₁₁ - V₂₂) / (2 * twoLevelOmega V₁₁ V₂₂ V₁₂)) : ℂ) *
      (Real.sqrt ((2 : ℝ)⁻¹ - (V₁₁ - V₂₂) / (2 * twoLevelOmega V₁₁ V₂₂ V₁₂)) : ℂ))
  · ring
  · rw [hst1, hst2]; ring

/-! ### Part (b): Adjugate matrix method and $2 \times 2$ trace identity -/

/-- **Section 3, Example 1(b), Eq. `\label{TI}`**: For any $2 \times 2$ matrix $\mathbf{A}$ over
a commutative ring $R$, $\mathrm{adj}\,\mathbf{A} = \mathrm{Tr}[\mathbf{A}]\mathbf{I} -
\mathbf{A}$. -/
theorem adjugate_fin_two_eq_trace_smul_one_sub {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) :
    A.adjugate = A.trace • 1 - A := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_fin_two, Matrix.trace_fin_two]

/-- **Section 3, Example 1(b), L503–508**: Explicit entries of the characteristic matrix
$\mathbf{C}(\lambda_\pm) = \lambda_\pm \mathbf{I} - \mathbf{H}$ of `twoLevelHam`. -/
theorem charMat_twoLevelHam_entries (V₁₁ V₂₂ : ℝ) (V₁₂ : ℂ) (sign : Bool) :
    charMat (twoLevelHam V₁₁ V₂₂ V₁₂) (twoLevelEig V₁₁ V₂₂ V₁₂ sign : ℂ) =
      !![(((-V₁₁ + V₂₂ + (if sign then twoLevelOmega V₁₁ V₂₂ V₁₂
            else -twoLevelOmega V₁₁ V₂₂ V₁₂)) / 2 : ℝ) : ℂ), -V₁₂;
         -star V₁₂,
         (((V₁₁ - V₂₂ + (if sign then twoLevelOmega V₁₁ V₂₂ V₁₂
            else -twoLevelOmega V₁₁ V₂₂ V₁₂)) / 2 : ℝ) : ℂ)] := by
  ext i j
  cases sign <;> fin_cases i <;> fin_cases j <;>
    simp only [charMat_apply, twoLevelHam_def, twoLevelEig_def, ↓reduceIte, Bool.false_eq_true,
      Matrix.of_apply, Matrix.cons_val'] <;>
    push_cast <;> ring

/-- **Section 3, Example 1(b), L520–536**: Explicit entries of
$\psi(1, \lambda_\pm) = \mathrm{adj}\,\mathbf{C}(\lambda_\pm)$ for `twoLevelHam`, derived via
the trace identity Eq. `\label{TI}`. -/
theorem psiMat_twoLevelHam_entries (V₁₁ V₂₂ : ℝ) (V₁₂ : ℂ) (sign : Bool) :
    psiMat (twoLevelHam V₁₁ V₂₂ V₁₂) 1 (twoLevelEig V₁₁ V₂₂ V₁₂ sign : ℂ) =
      !![(((V₁₁ - V₂₂ + (if sign then twoLevelOmega V₁₁ V₂₂ V₁₂
            else -twoLevelOmega V₁₁ V₂₂ V₁₂)) / 2 : ℝ) : ℂ), V₁₂;
         star V₁₂,
         (((-V₁₁ + V₂₂ + (if sign then twoLevelOmega V₁₁ V₂₂ V₁₂
            else -twoLevelOmega V₁₁ V₂₂ V₁₂)) / 2 : ℝ) : ℂ)] := by
  rw [psiMat_one_eq_adjugate, adjugate_fin_two_eq_trace_smul_one_sub,
    charMat_twoLevelHam_entries]
  ext i j
  cases sign <;> fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.trace_fin_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, ↓reduceIte, Bool.false_eq_true, mul_one] <;>
    push_cast <;> ring

/-- Direct proportionality between the adjugate matrix $\psi(1, \lambda_\pm)$ and the
eigenprojector $P_\pm$: $\psi(1, \lambda_\pm) = (\pm \omega) P_\pm$. -/
theorem psiMat_twoLevelHam_eq_smul_proj (V₁₁ V₂₂ : ℝ) (V₁₂ : ℂ)
    (hω : twoLevelOmega V₁₁ V₂₂ V₁₂ ≠ 0) (sign : Bool) :
    psiMat (twoLevelHam V₁₁ V₂₂ V₁₂) 1 (twoLevelEig V₁₁ V₂₂ V₁₂ sign : ℂ) =
      ((if sign then twoLevelOmega V₁₁ V₂₂ V₁₂ else -twoLevelOmega V₁₁ V₂₂ V₁₂ : ℝ) : ℂ) •
        twoLevelProj (twoLevelPauliVec V₁₁ V₂₂ V₁₂) sign := by
  have hωC : (twoLevelOmega V₁₁ V₂₂ V₁₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  rw [psiMat_twoLevelHam_entries, twoLevelProj_twoLevelHam_entries V₁₁ V₂₂ V₁₂ hω sign]
  ext i j
  cases sign <;> fin_cases i <;> fin_cases j <;>
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ↓reduceIte,
      Bool.false_eq_true] <;>
    push_cast <;> field_simp [hωC] <;> ring

/-- **Section 3, Example 1(b), L540–543**: The parallelogram spanned by the two columns of
$\psi(1, \lambda_\pm)$ has zero area:
$\psi_1^j(1, \lambda_\pm) \psi_2^k(1, \lambda_\pm) -
\psi_1^k(1, \lambda_\pm) \psi_2^j(1, \lambda_\pm) = 0$. -/
theorem psiMat_twoLevelHam_parallelogram_zero (V₁₁ V₂₂ : ℝ) (V₁₂ : ℂ) (sign : Bool)
    (j k : Fin 2) :
    let ψ := psiMat (twoLevelHam V₁₁ V₂₂ V₁₂) 1 (twoLevelEig V₁₁ V₂₂ V₁₂ sign : ℂ)
    ψ j 0 * ψ k 1 - ψ k 0 * ψ j 1 = 0 := by
  intro ψ
  have hsqC : (twoLevelOmega V₁₁ V₂₂ V₁₂ : ℂ) ^ 2 =
      ((V₁₁ : ℂ) - (V₂₂ : ℂ)) ^ 2 + 4 * (V₁₂ * star V₁₂) := by
    have hsq := twoLevelOmega_sq V₁₁ V₂₂ V₁₂
    rw [complex_mul_star_eq_norm_sq]
    exact_mod_cast hsq
  simp only [ψ, psiMat_twoLevelHam_entries]
  cases sign <;> fin_cases j <;> fin_cases k <;>
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      ↓reduceIte, Bool.false_eq_true] <;>
    push_cast <;>
    (first
      | exact sub_self _
      | linear_combination (4 : ℂ)⁻¹ * hsqC
      | linear_combination -(4 : ℂ)⁻¹ * hsqC)

/-- Column `0` of $\psi(1, \lambda_\pm)$ is an explicit nonzero scalar multiple of $\chi_\pm$. -/
theorem psiMat_twoLevelHam_col_zero_eq_smul_chi (V₁₁ V₂₂ : ℝ) {V₁₂ u : ℂ} (hV : V₁₂ ≠ 0)
    (hu : ‖u‖ = 1) (hu2 : u ^ 2 = V₁₂ / (‖V₁₂‖ : ℂ)) (sign : Bool) :
    let ω := twoLevelOmega V₁₁ V₂₂ V₁₂
    let sgn : ℝ := if sign then 1 else -1
    let c := Real.sqrt ((2 : ℝ)⁻¹ + sgn * (V₁₁ - V₂₂) / (2 * ω))
    (fun j : Fin 2 ↦
        psiMat (twoLevelHam V₁₁ V₂₂ V₁₂) 1 (twoLevelEig V₁₁ V₂₂ V₁₂ sign : ℂ) j 0) =
      (((if sign then (1 : ℂ) else -1) * (ω : ℂ) * (c : ℂ) * star u)) •
        twoLevelChi V₁₁ V₂₂ V₁₂ u sign := by
  intro ω sgn c
  obtain ⟨hωpos, _⟩ := twoLevelOmega_pos_of_ne_zero V₁₁ V₂₂ hV
  have hωne : ω ≠ 0 := ne_of_gt hωpos
  have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hωne
  obtain ⟨_, _, hcsq, _, hcs⟩ := twoLevel_c_s_identities V₁₁ V₂₂ hV sign
  have hVnorm : (‖V₁₂‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hV)
  have hstar_sq : star u ^ 2 = star V₁₂ / (‖V₁₂‖ : ℂ) := by
    have h := congrArg star hu2
    simpa [star_pow, star_div₀] using h
  have hVstar : star V₁₂ = (‖V₁₂‖ : ℂ) * star u ^ 2 := by
    rw [hstar_sq, mul_div_cancel₀ _ hVnorm]
  have hst : star u * u = 1 := unit_phase_star_mul hu
  have hcsqC : (c : ℂ) ^ 2 = (2 : ℂ)⁻¹ + (if sign then (1 : ℂ) else -1) *
      ((V₁₁ : ℂ) - (V₂₂ : ℂ)) / (2 * (ω : ℂ)) := by
    have h := congrArg Complex.ofReal hcsq
    cases sign <;> simp only [↓reduceIte, Bool.false_eq_true] at h ⊢ <;>
      (push_cast at h; exact h)
  have hcsC : (c : ℂ) * (Real.sqrt ((2 : ℝ)⁻¹ -
      (if sign then (1 : ℝ) else -1) * (V₁₁ - V₂₂) / (2 * ω)) : ℂ) =
      (‖V₁₂‖ : ℂ) / (ω : ℂ) := by
    have h := congrArg Complex.ofReal hcs
    rwa [Complex.ofReal_mul, Complex.ofReal_div] at h
  ext j
  rw [psiMat_twoLevelHam_entries]
  fin_cases j
  · simp only [Pi.smul_apply, smul_eq_mul, twoLevelChi_def, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero]
    have hrearr :
        (if sign then (1 : ℂ) else -1) * (ω : ℂ) * (c : ℂ) * star u * (u * (c : ℂ)) =
          (if sign then (1 : ℂ) else -1) * (ω : ℂ) * (c : ℂ) ^ 2 * (star u * u) := by ring
    change (((V₁₁ - V₂₂ + (if sign then ω else -ω)) / 2 : ℝ) : ℂ) =
      (if sign then (1 : ℂ) else -1) * (ω : ℂ) * (c : ℂ) * star u * (u * (c : ℂ))
    rw [hrearr, hst, mul_one, hcsqC]
    cases sign <;> simp only [↓reduceIte, Bool.false_eq_true] <;> push_cast <;>
      field_simp [hωC] <;> ring
  · simp only [Pi.smul_apply, smul_eq_mul, twoLevelChi_def, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero]
    set s := Real.sqrt ((2 : ℝ)⁻¹ - (if sign then (1 : ℝ) else -1) * (V₁₁ - V₂₂) / (2 * ω))
    have hrearr :
        (if sign then (1 : ℂ) else -1) * (ω : ℂ) * (c : ℂ) * star u *
            ((if sign then (1 : ℂ) else -1) * star u * (s : ℂ)) =
          ((if sign then (1 : ℂ) else -1) ^ 2) * (ω : ℂ) * ((c : ℂ) * (s : ℂ)) *
            star u ^ 2 := by ring
    change star V₁₂ = (if sign then (1 : ℂ) else -1) * (ω : ℂ) * (c : ℂ) * star u *
      ((if sign then (1 : ℂ) else -1) * star u * (s : ℂ))
    rw [hrearr, hcsC, hVstar]
    cases sign <;> simp only [↓reduceIte, Bool.false_eq_true] <;> field_simp [hωC]

/-- Column `1` of $\psi(1, \lambda_\pm)$ is an explicit nonzero scalar multiple of $\chi_\pm$. -/
theorem psiMat_twoLevelHam_col_one_eq_smul_chi (V₁₁ V₂₂ : ℝ) {V₁₂ u : ℂ} (hV : V₁₂ ≠ 0)
    (hu : ‖u‖ = 1) (hu2 : u ^ 2 = V₁₂ / (‖V₁₂‖ : ℂ)) (sign : Bool) :
    let ω := twoLevelOmega V₁₁ V₂₂ V₁₂
    let sgn : ℝ := if sign then 1 else -1
    let s := Real.sqrt ((2 : ℝ)⁻¹ - sgn * (V₁₁ - V₂₂) / (2 * ω))
    (fun j : Fin 2 ↦
        psiMat (twoLevelHam V₁₁ V₂₂ V₁₂) 1 (twoLevelEig V₁₁ V₂₂ V₁₂ sign : ℂ) j 1) =
      (((ω : ℂ) * (s : ℂ) * u)) • twoLevelChi V₁₁ V₂₂ V₁₂ u sign := by
  intro ω sgn s
  obtain ⟨hωpos, _⟩ := twoLevelOmega_pos_of_ne_zero V₁₁ V₂₂ hV
  have hωne : ω ≠ 0 := ne_of_gt hωpos
  have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hωne
  obtain ⟨_, _, _, hssq, hcs⟩ := twoLevel_c_s_identities V₁₁ V₂₂ hV sign
  have hVnorm : (‖V₁₂‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hV)
  have hVeq : V₁₂ = (‖V₁₂‖ : ℂ) * u ^ 2 := by
    rw [hu2, mul_div_cancel₀ _ hVnorm]
  have hst : u * star u = 1 := unit_phase_mul_star hu
  have hssqC : (s : ℂ) ^ 2 = (2 : ℂ)⁻¹ - (if sign then (1 : ℂ) else -1) *
      ((V₁₁ : ℂ) - (V₂₂ : ℂ)) / (2 * (ω : ℂ)) := by
    have h := congrArg Complex.ofReal hssq
    cases sign <;> simp only [↓reduceIte, Bool.false_eq_true] at h ⊢ <;>
      (push_cast at h; exact h)
  set c := Real.sqrt ((2 : ℝ)⁻¹ + (if sign then (1 : ℝ) else -1) * (V₁₁ - V₂₂) / (2 * ω))
  have hcsC : (c : ℂ) * (s : ℂ) = (‖V₁₂‖ : ℂ) / (ω : ℂ) := by
    have h := congrArg Complex.ofReal hcs
    rwa [Complex.ofReal_mul, Complex.ofReal_div] at h
  ext j
  rw [psiMat_twoLevelHam_entries]
  fin_cases j
  · simp only [Pi.smul_apply, smul_eq_mul, twoLevelChi_def, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hrearr : (ω : ℂ) * (s : ℂ) * u * (u * (c : ℂ)) =
        (ω : ℂ) * ((c : ℂ) * (s : ℂ)) * u ^ 2 := by ring
    change V₁₂ = (ω : ℂ) * (s : ℂ) * u * (u * (c : ℂ))
    rw [hrearr, hcsC, mul_div_cancel₀ _ hωC, ← hVeq]
  · simp only [Pi.smul_apply, smul_eq_mul, twoLevelChi_def, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hrearr : (ω : ℂ) * (s : ℂ) * u * ((if sign then (1 : ℂ) else -1) * star u * (s : ℂ)) =
        (if sign then (1 : ℂ) else -1) * (ω : ℂ) * (s : ℂ) ^ 2 * (u * star u) := by ring
    change (((-V₁₁ + V₂₂ + (if sign then ω else -ω)) / 2 : ℝ) : ℂ) =
      (ω : ℂ) * (s : ℂ) * u * ((if sign then (1 : ℂ) else -1) * star u * (s : ℂ))
    rw [hrearr, hst, mul_one, hssqC]
    cases sign <;> simp only [↓reduceIte, Bool.false_eq_true] <;> push_cast <;>
      field_simp [hωC] <;> ring

/-- **Section 3, Example 1(b), L546–549**: Both columns of $\psi(1, \lambda_\pm)$ are
parallel to $\chi_\pm$:
$\psi_i^j(1, \lambda_\pm) \chi_\pm^k - \psi_i^k(1, \lambda_\pm) \chi_\pm^j = 0$. -/
theorem psiMat_twoLevelHam_parallel_chi (V₁₁ V₂₂ : ℝ) {V₁₂ u : ℂ} (hV : V₁₂ ≠ 0)
    (hu : ‖u‖ = 1) (hu2 : u ^ 2 = V₁₂ / (‖V₁₂‖ : ℂ)) (sign : Bool) (i j k : Fin 2) :
    let ψ := psiMat (twoLevelHam V₁₁ V₂₂ V₁₂) 1 (twoLevelEig V₁₁ V₂₂ V₁₂ sign : ℂ)
    let χ := twoLevelChi V₁₁ V₂₂ V₁₂ u sign
    ψ j i * χ k - ψ k i * χ j = 0 := by
  intro ψ χ
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
  · have h0 := psiMat_twoLevelHam_col_zero_eq_smul_chi V₁₁ V₂₂ hV hu hu2 sign
    have hj : ψ j 0 = _ * χ j := congrFun h0 j
    have hk : ψ k 0 = _ * χ k := congrFun h0 k
    rw [hj, hk]; ring
  · have h1 := psiMat_twoLevelHam_col_one_eq_smul_chi V₁₁ V₂₂ hV hu hu2 sign
    have hj : ψ j 1 = _ * χ j := congrFun h1 j
    have hk : ψ k 1 = _ * χ k := congrFun h1 k
    rw [hj, hk]; ring

/-- **Section 3, Example 1(b), L550**: When $V_{12} \ne 0$, both columns of
$\psi(1, \lambda_\pm)$ have positive Euclidean norm, and each normalized column coincides with
$\chi_\pm$ up to a unit-modulus phase factor. -/
theorem psiMat_twoLevelHam_normalized_col_eq_phase_smul_chi (V₁₁ V₂₂ : ℝ) {V₁₂ u : ℂ}
    (hV : V₁₂ ≠ 0) (hu : ‖u‖ = 1) (hu2 : u ^ 2 = V₁₂ / (‖V₁₂‖ : ℂ)) (sign : Bool) (i : Fin 2) :
    let v : Fin 2 → ℂ :=
      fun j ↦ psiMat (twoLevelHam V₁₁ V₂₂ V₁₂) 1 (twoLevelEig V₁₁ V₂₂ V₁₂ sign : ℂ) j i
    0 < ∑ j : Fin 2, ‖v j‖ ^ 2 ∧
      ∃ φ : ℂ, ‖φ‖ = 1 ∧
        ((Real.sqrt (∑ j : Fin 2, ‖v j‖ ^ 2) : ℝ) : ℂ)⁻¹ • v =
          φ • twoLevelChi V₁₁ V₂₂ V₁₂ u sign := by
  intro v
  obtain ⟨hωpos, _⟩ := twoLevelOmega_pos_of_ne_zero V₁₁ V₂₂ hV
  have hωne : twoLevelOmega V₁₁ V₂₂ V₁₂ ≠ 0 := ne_of_gt hωpos
  obtain ⟨hcpos, hspos, _, _, _⟩ := twoLevel_c_s_identities V₁₁ V₂₂ hV sign
  have hchi_norm : ∑ j : Fin 2, ‖twoLevelChi V₁₁ V₂₂ V₁₂ u sign j‖ ^ 2 = 1 := by
    have h := twoLevelChi_normSq V₁₁ V₂₂ hωne hu sign
    simp only [complex_star_mul_eq_norm_sq] at h
    exact_mod_cast h
  have hscale : ∃ α : ℂ, α ≠ 0 ∧ v = α • twoLevelChi V₁₁ V₂₂ V₁₂ u sign := by
    fin_cases i
    · refine ⟨(if sign then (1 : ℂ) else -1) * (twoLevelOmega V₁₁ V₂₂ V₁₂ : ℂ) *
          (Real.sqrt ((2 : ℝ)⁻¹ + (if sign then (1 : ℝ) else -1) * (V₁₁ - V₂₂) /
            (2 * twoLevelOmega V₁₁ V₂₂ V₁₂)) : ℂ) * star u, ?_,
        psiMat_twoLevelHam_col_zero_eq_smul_chi V₁₁ V₂₂ hV hu hu2 sign⟩
      have h1 : (if sign then (1 : ℂ) else -1) ≠ 0 := by cases sign <;> norm_num
      have h2 : (twoLevelOmega V₁₁ V₂₂ V₁₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hωne
      have h3 : (Real.sqrt ((2 : ℝ)⁻¹ + (if sign then (1 : ℝ) else -1) * (V₁₁ - V₂₂) /
          (2 * twoLevelOmega V₁₁ V₂₂ V₁₂)) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt hcpos)
      have h4 : star u ≠ 0 := star_ne_zero.mpr (norm_ne_zero_iff.mp (by rw [hu]; norm_num))
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4
    · refine ⟨(twoLevelOmega V₁₁ V₂₂ V₁₂ : ℂ) *
          (Real.sqrt ((2 : ℝ)⁻¹ - (if sign then (1 : ℝ) else -1) * (V₁₁ - V₂₂) /
            (2 * twoLevelOmega V₁₁ V₂₂ V₁₂)) : ℂ) * u, ?_,
        psiMat_twoLevelHam_col_one_eq_smul_chi V₁₁ V₂₂ hV hu hu2 sign⟩
      have h2 : (twoLevelOmega V₁₁ V₂₂ V₁₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hωne
      have h3 : (Real.sqrt ((2 : ℝ)⁻¹ - (if sign then (1 : ℝ) else -1) * (V₁₁ - V₂₂) /
          (2 * twoLevelOmega V₁₁ V₂₂ V₁₂)) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt hspos)
      have h4 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
      exact mul_ne_zero (mul_ne_zero h2 h3) h4
  obtain ⟨α, hα, hv⟩ := hscale
  have hnorm_v : ∑ j : Fin 2, ‖v j‖ ^ 2 = ‖α‖ ^ 2 := by
    calc
      ∑ j : Fin 2, ‖v j‖ ^ 2
        = ∑ j : Fin 2, ‖α * twoLevelChi V₁₁ V₂₂ V₁₂ u sign j‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [congrFun hv j]; rfl
      _ = ‖α‖ ^ 2 * ∑ j : Fin 2, ‖twoLevelChi V₁₁ V₂₂ V₁₂ u sign j‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by rw [norm_mul, mul_pow]
      _ = ‖α‖ ^ 2 := by rw [hchi_norm, mul_one]
  have hαpos : 0 < ‖α‖ := norm_pos_iff.mpr hα
  refine ⟨by rw [hnorm_v]; exact sq_pos_of_pos hαpos, α / (‖α‖ : ℂ), by simp [ne_of_gt hαpos], ?_⟩
  rw [hnorm_v, Real.sqrt_sq (le_of_lt hαpos), hv, smul_smul, div_eq_inv_mul]

/-- Joint non-vacuity witness for Section 3, Example 1 on the concrete non-diagonal Hermitian
Hamiltonian $\mathbf{H} = \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix} =
\sqrt{2}\,\boldsymbol{\sigma} \cdot \mathbf{n}$ ($a = 0$, $b = \sqrt{2}$, $u = 1$,
$\lambda_+ = \sqrt{2}$): all hypotheses of both the Pauli/projector construction and
`theorem1_nondegenerate_eigenvectors` are simultaneously satisfied, and both columns of
$\psi(1, \lambda_+)$ are nonzero eigenvectors of $\mathbf{H}$ coinciding after normalization
with $\chi_+$ up to a unit-modulus phase. -/
theorem twoLevelSystem_nondegenerate_witness :
    let H : Matrix (Fin 2) (Fin 2) ℂ := twoLevelHam 1 (-1) 1
    let n : Fin 3 → ℝ := twoLevelPauliVec 1 (-1) 1
    let lam : ℝ := twoLevelEig 1 (-1) 1 true
    H.IsHermitian ∧
    H 0 1 ≠ 0 ∧
    (H = twoLevelPauliHam 0 (Real.sqrt 2) n ∧ 0 < Real.sqrt 2 ∧ ∑ k : Fin 3, n k ^ 2 = 1) ∧
    algMult H (lam : ℂ) = 1 ∧
    ((1 : ℂ) ≠ 0 ∧ ‖(1 : ℂ)‖ = 1 ∧ (1 : ℂ) ^ 2 = (1 : ℂ) / (‖(1 : ℂ)‖ : ℂ)) ∧
    (∀ i : Fin 2,
      let v : Fin 2 → ℂ := fun j ↦ psiMat H 1 (lam : ℂ) j i
      v ≠ 0 ∧
      H *ᵥ v = (lam : ℂ) • v ∧
      0 < ∑ j : Fin 2, ‖v j‖ ^ 2 ∧
      ∃ φ : ℂ, ‖φ‖ = 1 ∧
        ((Real.sqrt (∑ j : Fin 2, ‖v j‖ ^ 2) : ℝ) : ℂ)⁻¹ • v =
          φ • twoLevelChi 1 (-1) 1 1 true) ∧
    ∃ (hH : H.IsHermitian) (d : Fin 2),
      algMult H (hH.eigenvalues d : ℂ) = 1 ∧
      hH.eigenvalues d = lam ∧
      (∀ i : Fin 2, (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) i d ≠ 0) ∧
      (∀ i₁ i₂ : Fin 2,
        ∃ φ : ℂ, ‖φ‖ = 1 ∧
          ((Real.sqrt (∑ j, ‖psiMat H 1 (hH.eigenvalues d : ℂ) j i₁‖ ^ 2) : ℝ) : ℂ)⁻¹ •
              (fun j ↦ psiMat H 1 (hH.eigenvalues d : ℂ) j i₁) =
            φ • (((Real.sqrt (∑ j, ‖psiMat H 1 (hH.eigenvalues d : ℂ) j i₂‖ ^ 2) : ℝ) : ℂ)⁻¹ •
              (fun j ↦ psiMat H 1 (hH.eigenvalues d : ℂ) j i₂))) := by
  intro H n lam
  have hH : H.IsHermitian := twoLevelHam_isHermitian 1 (-1) 1
  have hH01 : H 0 1 ≠ 0 := by simp [H, twoLevelHam_def]
  have hω_sq : twoLevelOmega 1 (-1) 1 ^ 2 = (2 * Real.sqrt 2) ^ 2 := by
    rw [twoLevelOmega_sq, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hω_val : twoLevelOmega 1 (-1) 1 = 2 * Real.sqrt 2 := by
    nlinarith [twoLevelOmega_nonneg 1 (-1) 1, Real.sqrt_nonneg 2]
  have hb_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hω_ne : twoLevelOmega 1 (-1) 1 ≠ 0 := by linarith
  have hH_pauli : H = twoLevelPauliHam 0 (Real.sqrt 2) n := by
    have heq := twoLevelHam_eq_twoLevelPauliHam 1 (-1) 1 hω_ne
    have ha : ((1 + (-1 : ℝ)) / 2) = 0 := by norm_num
    have hb : twoLevelOmega 1 (-1) 1 / 2 = Real.sqrt 2 := by linarith
    simpa [H, n, ha, hb] using heq
  have hn_unit : ∑ k : Fin 3, n k ^ 2 = 1 := twoLevelPauliVec_unit 1 (-1) 1 hω_ne
  have hmult : algMult H (lam : ℂ) = 1 := twoLevelHam_algMult_eig 1 (-1) 1 hω_ne true
  have hcard : (Finset.univ.filter fun c : Fin 2 ↦ hH.eigenvalues c = lam).card = 1 := by
    rw [← algMult_eq_card_eigenvalues hH lam, hmult]
  obtain ⟨d, hd_mem⟩ := Finset.card_pos.mp (hcard ▸ Nat.zero_lt_one)
  have hd : hH.eigenvalues d = lam := (Finset.mem_filter.mp hd_mem).2
  have hmult_d : algMult H (hH.eigenvalues d : ℂ) = 1 := by
    rw [hd]
    exact hmult
  have hthm1 := theorem1_nondegenerate_eigenvectors hH d hmult_d
  have hcols : ∀ i : Fin 2,
      let v : Fin 2 → ℂ := fun j ↦ psiMat H 1 (lam : ℂ) j i
      v ≠ 0 ∧
      H *ᵥ v = (lam : ℂ) • v ∧
      0 < ∑ j : Fin 2, ‖v j‖ ^ 2 ∧
      ∃ φ : ℂ, ‖φ‖ = 1 ∧
        ((Real.sqrt (∑ j : Fin 2, ‖v j‖ ^ 2) : ℝ) : ℂ)⁻¹ • v =
          φ • twoLevelChi 1 (-1) 1 1 true := by
    intro i v
    obtain ⟨hnorm_pos, hphase⟩ :=
      psiMat_twoLevelHam_normalized_col_eq_phase_smul_chi 1 (-1) (V₁₂ := 1) (u := 1)
        one_ne_zero norm_one (by simp) true i
    have hv_ne : v ≠ 0 := by
      intro hv0
      change 0 < ∑ j : Fin 2, ‖v j‖ ^ 2 at hnorm_pos
      simp [hv0] at hnorm_pos
    have heig_vec : H *ᵥ v = (lam : ℂ) • v := by
      have hcol := mulVec_psiMat_one_col hH d i
      simpa [v, hd] using hcol
    exact ⟨hv_ne, heig_vec, hnorm_pos, hphase⟩
  refine ⟨hH, hH01, ⟨hH_pauli, hb_pos, hn_unit⟩, hmult,
    ⟨one_ne_zero, norm_one, by simp⟩, hcols, hH, d, hmult_d, hd, ?_, ?_⟩
  · intro i
    have hv_ne : (fun j ↦ psiMat H 1 (hH.eigenvalues d : ℂ) j i) ≠ 0 := by
      simpa [hd] using (hcols i).1
    exact (hthm1.2.2.1.1 i).mp hv_ne
  · intro i₁ i₂
    have hi₁ : (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) i₁ d ≠ 0 := by
      have hv_ne : (fun j ↦ psiMat H 1 (hH.eigenvalues d : ℂ) j i₁) ≠ 0 := by
        simpa [hd] using (hcols i₁).1
      exact (hthm1.2.2.1.1 i₁).mp hv_ne
    have hi₂ : (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) i₂ d ≠ 0 := by
      have hv_ne : (fun j ↦ psiMat H 1 (hH.eigenvalues d : ℂ) j i₂) ≠ 0 := by
        simpa [hd] using (hcols i₂).1
      exact (hthm1.2.2.1.1 i₂).mp hv_ne
    exact (hthm1.2.2.2.1 i₁ i₂ hi₁ hi₂).2

end

end Papers.arxiv_2406_16340
