module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Priyabrata Bag, Azad Rohilla, and Harsh Trivedi, "Quantum $U$-channels on $S$-spaces",
arXiv:2404.18160v1, https://arxiv.org/abs/2404.18160. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2404_18160.Channels
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Pauli Basis and General $2 \times 2$ Fundamental Unitaries

Formalization of the $2 \times 2$ positivity criterion, Pauli basis, general $2 \times 2$ unitary
parametrization (`\label{mU}`), phase gates, and $U$-Pauli decomposition in Section 7
(`\label{sec6}`, lines 575–617) of Bag, Rohilla, and Trivedi,
*Quantum $U$-channels on $S$-spaces* (`arXiv:2404.18160v1`):

1. **Entrywise $2 \times 2$ positivity (`cstarMatrix_fin2_nonneg_iff`)**:
   - Exact characterization of $0 \le M$ for $M \in M_2(\mathbb{C})$.
2. **Pauli basis and general $2 \times 2$ unitaries (lines 575–617)**:
   - Unique Pauli decomposition $A = a I + b \sigma_x + c \sigma_y + d \sigma_z$.
   - Characterization of all $2 \times 2$ unitaries as `su2PhaseMat φ a b` with
     $|a|^2 + |b|^2 = 1$, specializing to `phaseGate φ` at $a = 1, b = 0$.
   - $U$-Pauli basis expansion $U^* A = a U^* + b \sigma_x^U + c \sigma_y^U + d \sigma_z^U$.

## Main declarations

- `Papers.«arxiv-2404.18160».Mat.cstarMatrix_fin2_nonneg_iff`.
- `Papers.«arxiv-2404.18160».Mat.pauliX`, `Papers.«arxiv-2404.18160».Mat.pauliY`,
  `Papers.«arxiv-2404.18160».Mat.pauliZ`, `Papers.«arxiv-2404.18160».Mat.eq_pauli_combo`,
  `Papers.«arxiv-2404.18160».Mat.su2PhaseMat`,
  `Papers.«arxiv-2404.18160».Mat.exists_eq_su2PhaseMat_of_mem_unitary`,
  `Papers.«arxiv-2404.18160».Mat.phaseGate`,
  `Papers.«arxiv-2404.18160».Mat.uPauli`, `Papers.«arxiv-2404.18160».Mat.eq_uPauli_combo`.

## Source correspondence

All references are to `main.tex` (`arXiv:2404.18160v1`):
- Section 7 introduction (lines 575–617): `pauliX`, `pauliY`, `pauliZ`, `eq_pauli_combo`,
  `su2PhaseMat`, `su2PhaseMat_mem_unitary`, `exists_eq_su2PhaseMat_of_mem_unitary`, `phaseGate`,
  `uPauli`, `eq_uPauli_combo`.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder MatrixOrder

namespace Papers.arxiv_2404_18160

namespace Mat

section SmallMatrixPosSemidef

private lemma quadForm2_re (r1 r2 : ℝ) (w x0 x1 : ℂ) :
    (star x0 * ((r1 : ℂ) * x0 + w * x1) + star x1 * (star w * x0 + (r2 : ℂ) * x1)).re =
      r1 * Complex.normSq x0 + 2 * (star x0 * w * x1).re + r2 * Complex.normSq x1 := by
  have h1 : star x0 * ((r1 : ℂ) * x0) = ((r1 * Complex.normSq x0 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_left_comm, mul_comm (starRingEnd ℂ x0) x0, Complex.mul_conj]
    push_cast; rfl
  have h2 : star x1 * ((r2 : ℂ) * x1) = ((r2 * Complex.normSq x1 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_left_comm, mul_comm (starRingEnd ℂ x1) x1, Complex.mul_conj]
    push_cast; rfl
  have hcross : star x0 * (w * x1) + star x1 * (star w * x0) =
      star x0 * w * x1 + star (star x0 * w * x1) := by
    simp only [star_mul, star_star]; ring
  have hcross_re : (star x0 * w * x1 + star (star x0 * w * x1)).re =
      2 * (star x0 * w * x1).re := by
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re]; ring
  calc
    (star x0 * ((r1 : ℂ) * x0 + w * x1) + star x1 * (star w * x0 + (r2 : ℂ) * x1)).re
        = (star x0 * ((r1 : ℂ) * x0) + star x1 * ((r2 : ℂ) * x1) +
            (star x0 * (w * x1) + star x1 * (star w * x0))).re := by ring_nf
    _ = r1 * Complex.normSq x0 + r2 * Complex.normSq x1 + 2 * (star x0 * w * x1).re := by
        rw [Complex.add_re, Complex.add_re, h1, h2, Complex.ofReal_re, Complex.ofReal_re,
          hcross, hcross_re]
    _ = r1 * Complex.normSq x0 + 2 * (star x0 * w * x1).re + r2 * Complex.normSq x1 := by ring

private lemma quadForm2_im (r1 r2 : ℝ) (w x0 x1 : ℂ) :
    (star x0 * ((r1 : ℂ) * x0 + w * x1) + star x1 * (star w * x0 + (r2 : ℂ) * x1)).im = 0 := by
  have h1 : star x0 * ((r1 : ℂ) * x0) = ((r1 * Complex.normSq x0 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_left_comm, mul_comm (starRingEnd ℂ x0) x0, Complex.mul_conj]
    push_cast; rfl
  have h2 : star x1 * ((r2 : ℂ) * x1) = ((r2 * Complex.normSq x1 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_left_comm, mul_comm (starRingEnd ℂ x1) x1, Complex.mul_conj]
    push_cast; rfl
  have hcross : star x0 * (w * x1) + star x1 * (star w * x0) =
      star x0 * w * x1 + star (star x0 * w * x1) := by
    simp only [star_mul, star_star]; ring
  calc
    (star x0 * ((r1 : ℂ) * x0 + w * x1) + star x1 * (star w * x0 + (r2 : ℂ) * x1)).im
        = (star x0 * ((r1 : ℂ) * x0) + star x1 * ((r2 : ℂ) * x1) +
            (star x0 * (w * x1) + star x1 * (star w * x0))).im := by ring_nf
    _ = 0 := by
        rw [Complex.add_im, Complex.add_im, h1, h2, Complex.ofReal_im, Complex.ofReal_im, hcross]
        simp only [Complex.add_im, Complex.star_def, Complex.conj_im]; ring

private lemma quadForm2_nonneg_iff {r1 r2 : ℝ} {w : ℂ} :
    (∀ x0 x1 : ℂ, 0 ≤ r1 * Complex.normSq x0 + 2 * (star x0 * w * x1).re +
        r2 * Complex.normSq x1) ↔
      0 ≤ r1 ∧ 0 ≤ r2 ∧ Complex.normSq w ≤ r1 * r2 := by
  constructor
  · intro h
    have hr1 : 0 ≤ r1 := by
      have h0 := h 1 0
      simpa using h0
    have hr2 : 0 ≤ r2 := by
      have h0 := h 0 1
      simpa using h0
    refine ⟨hr1, hr2, ?_⟩
    rcases eq_or_lt_of_le hr1 with rfl | hr1_pos
    · have hzero : w = 0 := by
        by_contra hw
        have hnw : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw
        let t : ℝ := (r2 + 1) / (2 * Complex.normSq w)
        have hval := h (-(t : ℂ) * w) 1
        have hre : (star (-(t : ℂ) * w) * w).re = -t * Complex.normSq w := by
          simp only [star_mul, star_neg, Complex.star_def, Complex.conj_ofReal]
          have hww : starRingEnd ℂ w * w = (Complex.normSq w : ℂ) := by
            rw [mul_comm, Complex.mul_conj]
          have hmul : starRingEnd ℂ w * -(t : ℂ) * w = -((t * Complex.normSq w : ℝ) : ℂ) := by
            calc
              starRingEnd ℂ w * -(t : ℂ) * w = -(t : ℂ) * (starRingEnd ℂ w * w) := by ring
              _ = -(t : ℂ) * (Complex.normSq w : ℂ) := by rw [hww]
              _ = -((t * Complex.normSq w : ℝ) : ℂ) := by push_cast; ring
          rw [hmul, Complex.neg_re, Complex.ofReal_re, neg_mul]
        rw [zero_mul, zero_add, Complex.normSq_one, mul_one, hre] at hval
        have ht : 2 * (-t * Complex.normSq w) + r2 = -1 := by
          dsimp [t]
          field_simp [hnw.ne']
          ring
        linarith
      simp [hzero]
    · have hval := h (-w) (r1 : ℂ)
      have hnw : Complex.normSq (-w) = Complex.normSq w := Complex.normSq_neg w
      have hnr : Complex.normSq (r1 : ℂ) = r1 * r1 := by
        rw [Complex.normSq_ofReal]
      have hre : (star (-w) * w * (r1 : ℂ)).re = -(r1 * Complex.normSq w) := by
        rw [star_neg, neg_mul, Complex.star_def, mul_comm (starRingEnd ℂ w) w, Complex.mul_conj]
        simp [mul_comm]
      rw [hnw, hnr, hre] at hval
      have hmul : 0 ≤ r1 * (r1 * r2 - Complex.normSq w) := by linarith
      have hnonneg : 0 ≤ r1 * r2 - Complex.normSq w :=
        nonneg_of_mul_nonneg_right hmul hr1_pos
      linarith
  · rintro ⟨hr1, hr2, hdet⟩ x0 x1
    rcases eq_or_lt_of_le hr1 with rfl | hr1_pos
    · have hnw0 : Complex.normSq w ≤ 0 := by simpa using hdet
      have hw : w = 0 := Complex.normSq_eq_zero.mp (le_antisymm hnw0 (Complex.normSq_nonneg w))
      simp [hw, mul_nonneg hr2 (Complex.normSq_nonneg x1)]
    · have hsq : 0 ≤ Complex.normSq ((r1 : ℂ) * x0 + w * x1) := Complex.normSq_nonneg _
      have hexp :
          Complex.normSq ((r1 : ℂ) * x0 + w * x1) =
            r1 * (r1 * Complex.normSq x0 + 2 * (star x0 * w * x1).re) +
              Complex.normSq w * Complex.normSq x1 := by
        have h1 : (((r1 : ℂ) * x0 + w * x1) * star ((r1 : ℂ) * x0 + w * x1)).re =
            Complex.normSq ((r1 : ℂ) * x0 + w * x1) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
        have hx0 : x0 * starRingEnd ℂ x0 = (Complex.normSq x0 : ℂ) := Complex.mul_conj x0
        have hx1 : x1 * starRingEnd ℂ x1 = (Complex.normSq x1 : ℂ) := Complex.mul_conj x1
        have hww : w * starRingEnd ℂ w = (Complex.normSq w : ℂ) := Complex.mul_conj w
        have hcross : (r1 : ℂ) * x0 * (starRingEnd ℂ x1 * starRingEnd ℂ w) +
            w * x1 * (starRingEnd ℂ x0 * (r1 : ℂ)) =
            (r1 : ℂ) * (star (starRingEnd ℂ x0 * w * x1) + starRingEnd ℂ x0 * w * x1) := by
          simp only [Complex.star_def, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
          ring
        have heq : ((r1 : ℂ) * x0 + w * x1) *
            star ((r1 : ℂ) * x0 + w * x1) =
            (r1 : ℂ) * ((r1 : ℂ) * (Complex.normSq x0 : ℂ)) +
            (Complex.normSq w : ℂ) * (Complex.normSq x1 : ℂ) +
            (r1 : ℂ) * (star (starRingEnd ℂ x0 * w * x1) + starRingEnd ℂ x0 * w * x1) := by
          calc
            ((r1 : ℂ) * x0 + w * x1) *
                star ((r1 : ℂ) * x0 + w * x1) =
                (r1 : ℂ) * ((r1 : ℂ) * (x0 * starRingEnd ℂ x0)) +
                (w * starRingEnd ℂ w) * (x1 * starRingEnd ℂ x1) +
                ((r1 : ℂ) * x0 * (starRingEnd ℂ x1 * starRingEnd ℂ w) +
                  w * x1 * (starRingEnd ℂ x0 * (r1 : ℂ))) := by
              simp only [star_add, star_mul, Complex.star_def, Complex.conj_ofReal]; ring
            _ = (r1 : ℂ) * ((r1 : ℂ) * (Complex.normSq x0 : ℂ)) +
                (Complex.normSq w : ℂ) * (Complex.normSq x1 : ℂ) +
                (r1 : ℂ) * (star (starRingEnd ℂ x0 * w * x1) + starRingEnd ℂ x0 * w * x1) := by
              rw [hx0, hx1, hww, hcross]
        have heq_re := congrArg Complex.re heq
        rw [h1] at heq_re
        simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re,
          Complex.star_def, Complex.conj_re] at heq_re
        change Complex.normSq ((r1 : ℂ) * x0 + w * x1) =
            r1 * (r1 * Complex.normSq x0) + Complex.normSq w * Complex.normSq x1 +
              r1 * ((star x0 * w * x1).re + (star x0 * w * x1).re) at heq_re
        linarith
      have hprod : 0 ≤ r1 * (r1 * Complex.normSq x0 + 2 * (star x0 * w * x1).re +
          r2 * Complex.normSq x1) := by
        have hrem : 0 ≤ (r1 * r2 - Complex.normSq w) * Complex.normSq x1 :=
          mul_nonneg (by linarith) (Complex.normSq_nonneg x1)
        nlinarith
      exact nonneg_of_mul_nonneg_right hprod hr1_pos

/-- Explicit entrywise characterization of positivity (`0 ≤ M`) for $2 \times 2$ complex
matrices in `CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
theorem cstarMatrix_fin2_nonneg_iff (M : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    0 ≤ M ↔
      (M 0 0).im = 0 ∧ (M 1 1).im = 0 ∧ M 1 0 = star (M 0 1) ∧
        0 ≤ (M 0 0).re ∧ 0 ≤ (M 1 1).re ∧
        Complex.normSq (M 0 1) ≤ (M 0 0).re * (M 1 1).re := by
  rw [CStarMatrix.nonneg_iff_posSemidef, Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨hherm, hquad⟩
    have h00 : (M 0 0).im = 0 := by
      have h := congrArg Complex.im (hherm.apply 0 0)
      simp only [CStarMatrix.ofMatrix_symm_apply, Complex.star_def, Complex.conj_im] at h
      linarith
    have h11 : (M 1 1).im = 0 := by
      have h := congrArg Complex.im (hherm.apply 1 1)
      simp only [CStarMatrix.ofMatrix_symm_apply, Complex.star_def, Complex.conj_im] at h
      linarith
    have h10 : M 1 0 = star (M 0 1) := by
      have h := (hherm.apply 1 0).symm
      simpa [CStarMatrix.ofMatrix_symm_apply] using h
    have hM00 : M 0 0 = ((M 0 0).re : ℂ) := Complex.ext rfl h00
    have hM11 : M 1 1 = ((M 1 1).re : ℂ) := Complex.ext rfl h11
    have hq2 : ∀ x0 x1 : ℂ, 0 ≤ (M 0 0).re * Complex.normSq x0 +
        2 * (star x0 * M 0 1 * x1).re + (M 1 1).re * Complex.normSq x1 := by
      intro x0 x1
      have hpos := hquad ![x0, x1]
      have hre := (Complex.nonneg_iff.mp hpos).1
      have hid : star ![x0, x1] ⬝ᵥ (CStarMatrix.ofMatrix.symm M).mulVec ![x0, x1] =
          star x0 * (((M 0 0).re : ℂ) * x0 + M 0 1 * x1) +
            star x1 * (star (M 0 1) * x0 + ((M 1 1).re : ℂ) * x1) := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, CStarMatrix.ofMatrix_symm_apply]
        rw [← hM00, ← hM11, ← h10]
      rw [hid, quadForm2_re] at hre
      exact hre
    rcases quadForm2_nonneg_iff.mp hq2 with ⟨hr0, hr1, hdet⟩
    exact ⟨h00, h11, h10, hr0, hr1, hdet⟩
  · rintro ⟨h00, h11, h10, hr0, hr1, hdet⟩
    have hM00 : M 0 0 = ((M 0 0).re : ℂ) := Complex.ext rfl h00
    have hM11 : M 1 1 = ((M 1 1).re : ℂ) := Complex.ext rfl h11
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.conjTranspose_apply, CStarMatrix.ofMatrix_symm_apply,
          Fin.zero_eta, Fin.mk_one]
      · rw [hM00]; simp
      · rw [h10, star_star]
      · rw [h10]
      · rw [hM11]; simp
    · intro x
      have hid : star x ⬝ᵥ (CStarMatrix.ofMatrix.symm M).mulVec x =
          star (x 0) * (((M 0 0).re : ℂ) * x 0 + M 0 1 * x 1) +
            star (x 1) * (star (M 0 1) * x 0 + ((M 1 1).re : ℂ) * x 1) := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
          CStarMatrix.ofMatrix_symm_apply]
        rw [← hM00, ← hM11, ← h10]
      rw [hid, Complex.nonneg_iff]
      refine ⟨?_, (quadForm2_im _ _ _ _ _).symm⟩
      rw [quadForm2_re]
      exact quadForm2_nonneg_iff.mpr ⟨hr0, hr1, hdet⟩ (x 0) (x 1)

end SmallMatrixPosSemidef

/-! ### Pauli basis and general $2 \times 2$ fundamental unitaries (Section 7, lines 575–617) -/

section TwoByTwoBasis

/-- Pauli matrix $\sigma_x = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. -/
def pauliX : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1)

/-- Definitional formula for `pauliX`. -/
theorem pauliX_def :
    pauliX = CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1) :=
  by rfl

/-- Entrywise evaluation of `pauliX`. -/
@[simp, grind =]
theorem pauliX_apply (i j : Fin 2) : pauliX i j = if i = j then 0 else 1 :=
  by rfl

/-- Pauli matrix $\sigma_y = \begin{pmatrix} 0 & -i \\ i & 0 \end{pmatrix}$. -/
def pauliY : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 1 then -Complex.I else if i = 1 ∧ j = 0 then Complex.I else 0)

/-- Definitional formula for `pauliY`. -/
theorem pauliY_def :
    pauliY = CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 1 then -Complex.I else if i = 1 ∧ j = 0 then Complex.I else 0) :=
  by rfl

/-- Entrywise evaluation of `pauliY`. -/
@[simp, grind =]
theorem pauliY_apply (i j : Fin 2) :
    pauliY i j =
      if i = 0 ∧ j = 1 then -Complex.I else if i = 1 ∧ j = 0 then Complex.I else 0 :=
  by rfl

/-- Pauli matrix $\sigma_z = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$. -/
def pauliZ : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0)

/-- Definitional formula for `pauliZ`. -/
theorem pauliZ_def :
    pauliZ = CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0) :=
  by rfl

/-- Entrywise evaluation of `pauliZ`. -/
@[simp, grind =]
theorem pauliZ_apply (i j : Fin 2) :
    pauliZ i j = if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0 :=
  by rfl

/-- Unique Pauli basis expansion of any $2 \times 2$ complex matrix $A \in M_2(\mathbb{C})$:
$A = a I + b \sigma_x + c \sigma_y + d \sigma_z$ (line 586). -/
theorem eq_pauli_combo (A : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    ∃! abcd : ℂ × ℂ × ℂ × ℂ,
      A = abcd.1 • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) +
        abcd.2.1 • pauliX + abcd.2.2.1 • pauliY + abcd.2.2.2 • pauliZ := by
  let a := (A 0 0 + A 1 1) / 2
  let b := (A 0 1 + A 1 0) / 2
  let c := Complex.I * (A 0 1 - A 1 0) / 2
  let d := (A 0 0 - A 1 1) / 2
  refine ⟨(a, b, c, d), ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [a, b, c, d, pauliX_apply, pauliY_apply, pauliZ_apply] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring
  · rintro ⟨a', b', c', d'⟩ hA
    have h00 := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hA
    have h01 := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hA
    have h10 := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) hA
    have h11 := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) hA
    simp only [CStarMatrix.add_apply, CStarMatrix.smul_apply, CStarMatrix.one_apply,
      pauliX_apply, pauliY_apply, pauliZ_apply, smul_eq_mul] at h00 h01 h10 h11
    norm_num at h00 h01 h10 h11
    have ha : a' = a := by simp only [a, h00, h11]; ring
    have hd : d' = d := by simp only [d, h00, h11]; ring
    have hb : b' = b := by simp only [b, h01, h10]; ring
    have hc : c' = c := by
      simp only [c, h01, h10]
      calc
        c' = -(c' * Complex.I ^ 2) := by rw [Complex.I_sq]; norm_num
        _ = Complex.I * (b' + -(c' * Complex.I) - (b' + c' * Complex.I)) / 2 := by ring
    simp [ha, hb, hc, hd]

/-- General $2 \times 2$ unitary matrix $U(\phi, a, b) =
\begin{pmatrix} a & b \\ -e^{i\phi}\overline{b} & e^{i\phi}\overline{a} \end{pmatrix}$
(Equation `\label{mU}`, lines 589–594). -/
def su2PhaseMat (φ : ℝ) (a b : ℂ) : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => -Complex.exp (Complex.I * φ) * star b
    | 1, 1 => Complex.exp (Complex.I * φ) * star a)

/-- Definitional formula for `su2PhaseMat`. -/
theorem su2PhaseMat_def (φ : ℝ) (a b : ℂ) :
    su2PhaseMat φ a b = CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => a
      | 0, 1 => b
      | 1, 0 => -Complex.exp (Complex.I * φ) * star b
      | 1, 1 => Complex.exp (Complex.I * φ) * star a) :=
  by rfl

/-- Entrywise evaluation of `su2PhaseMat`. -/
@[simp, grind =]
theorem su2PhaseMat_apply (φ : ℝ) (a b : ℂ) (i j : Fin 2) :
    su2PhaseMat φ a b i j =
      match i, j with
      | 0, 0 => a
      | 0, 1 => b
      | 1, 0 => -Complex.exp (Complex.I * φ) * star b
      | 1, 1 => Complex.exp (Complex.I * φ) * star a :=
  by rfl

/-- Whenever $|a|^2 + |b|^2 = 1$, `su2PhaseMat φ a b` is unitary (lines 587–594). -/
theorem su2PhaseMat_mem_unitary (φ : ℝ) {a b : ℂ}
    (hab : Complex.normSq a + Complex.normSq b = 1) :
    su2PhaseMat φ a b ∈ unitary (CStarMatrix (Fin 2) (Fin 2) ℂ) := by
  have hexp : star (Complex.exp (Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.exp_add]
    simp
  have hexp' :
      Complex.exp (Complex.I * (φ : ℂ)) * star (Complex.exp (Complex.I * (φ : ℂ))) = 1 := by
    rw [mul_comm, hexp]
  have hnorm : ∀ z : ℂ, star z * z = (Complex.normSq z : ℂ) := fun z ↦ by
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
  have hnorm' : ∀ z : ℂ, z * star z = (Complex.normSq z : ℂ) := fun z ↦ by
    rw [Complex.star_def, Complex.mul_conj]
  have habC : (Complex.normSq a : ℂ) + (Complex.normSq b : ℂ) = 1 := by
    exact_mod_cast hab
  rw [Unitary.mem_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j
    · simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, su2PhaseMat_apply,
        CStarMatrix.one_apply, Fin.sum_univ_two, star_mul', star_neg, star_star]
      calc
        star a * a +
            -star (Complex.exp (Complex.I * ↑φ)) * b * (-Complex.exp (Complex.I * ↑φ) * star b) =
            star a * a +
              (star (Complex.exp (Complex.I * ↑φ)) * Complex.exp (Complex.I * ↑φ)) *
                (b * star b) := by ring
        _ = (Complex.normSq a : ℂ) + 1 * (Complex.normSq b : ℂ) := by
          rw [hexp, hnorm, hnorm']
        _ = 1 := by simpa using habC
    · simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, su2PhaseMat_apply,
        CStarMatrix.one_apply, Fin.sum_univ_two, star_mul', star_neg, star_star]
      calc
        star a * b +
            -star (Complex.exp (Complex.I * ↑φ)) * b * (Complex.exp (Complex.I * ↑φ) * star a) =
            star a * b -
              (star (Complex.exp (Complex.I * ↑φ)) * Complex.exp (Complex.I * ↑φ)) *
                (star a * b) := by ring
        _ = 0 := by rw [hexp]; ring
    · simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, su2PhaseMat_apply,
        CStarMatrix.one_apply, Fin.sum_univ_two, star_mul', star_star]
      calc
        star b * a +
            star (Complex.exp (Complex.I * ↑φ)) * a * (-Complex.exp (Complex.I * ↑φ) * star b) =
            star b * a -
              (star (Complex.exp (Complex.I * ↑φ)) * Complex.exp (Complex.I * ↑φ)) *
                (a * star b) := by ring
        _ = 0 := by rw [hexp]; ring
    · simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, su2PhaseMat_apply,
        CStarMatrix.one_apply, Fin.sum_univ_two, star_mul', star_star]
      calc
        star b * b +
            star (Complex.exp (Complex.I * ↑φ)) * a * (Complex.exp (Complex.I * ↑φ) * star a) =
            star b * b +
              (star (Complex.exp (Complex.I * ↑φ)) * Complex.exp (Complex.I * ↑φ)) *
                (a * star a) := by ring
        _ = (Complex.normSq b : ℂ) + 1 * (Complex.normSq a : ℂ) := by
          rw [hexp, hnorm, hnorm']
        _ = 1 := by rw [one_mul, add_comm]; exact habC
  · ext i j
    fin_cases i <;> fin_cases j
    · simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, su2PhaseMat_apply,
        CStarMatrix.one_apply, Fin.sum_univ_two]
      calc
        a * star a + b * star b =
            (Complex.normSq a : ℂ) + (Complex.normSq b : ℂ) := by
          rw [hnorm', hnorm']
        _ = 1 := habC
    · simp [CStarMatrix.mul_apply, CStarMatrix.star_apply, su2PhaseMat_apply,
        Fin.sum_univ_two]
      ring
    · simp [CStarMatrix.mul_apply, CStarMatrix.star_apply, su2PhaseMat_apply,
        Fin.sum_univ_two]
      ring
    · simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, su2PhaseMat_apply,
        CStarMatrix.one_apply, Fin.sum_univ_two, star_mul', star_neg, star_star]
      calc
        -Complex.exp (Complex.I * ↑φ) * star b * (-star (Complex.exp (Complex.I * ↑φ)) * b) +
            Complex.exp (Complex.I * ↑φ) * star a * (star (Complex.exp (Complex.I * ↑φ)) * a) =
            (Complex.exp (Complex.I * ↑φ) * star (Complex.exp (Complex.I * ↑φ))) *
              (star b * b + star a * a) := by ring
        _ = 1 * ((Complex.normSq b : ℂ) + (Complex.normSq a : ℂ)) := by
          rw [hexp', hnorm, hnorm]
        _ = 1 := by rw [one_mul, add_comm]; exact habC

/-- Every $2 \times 2$ unitary matrix $U \in \mathcal{U}(M_2(\mathbb{C}))$ has the form
`su2PhaseMat φ a b` for some $\phi \in \mathbb{R}$ and $a, b \in \mathbb{C}$ with
$|a|^2 + |b|^2 = 1$ (Equation `\label{mU}`, lines 587–594). -/
theorem exists_eq_su2PhaseMat_of_mem_unitary {U : CStarMatrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ unitary (CStarMatrix (Fin 2) (Fin 2) ℂ)) :
    ∃ (φ : ℝ) (a b : ℂ), Complex.normSq a + Complex.normSq b = 1 ∧ U = su2PhaseMat φ a b := by
  let a := U 0 0
  let b := U 0 1
  let c := U 1 0
  let d := U 1 1
  have hmul := (Unitary.mem_iff.mp hU).2
  have h00 : a * star a + b * star b = 1 := by
    have h := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hmul
    simpa [a, b, CStarMatrix.mul_apply, CStarMatrix.star_apply, CStarMatrix.one_apply,
      Fin.sum_univ_two] using h
  have h11 : c * star c + d * star d = 1 := by
    have h := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) hmul
    simpa [c, d, CStarMatrix.mul_apply, CStarMatrix.star_apply, CStarMatrix.one_apply,
      Fin.sum_univ_two] using h
  have h01 : a * star c + b * star d = 0 := by
    have h := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hmul
    simpa [a, b, c, d, CStarMatrix.mul_apply, CStarMatrix.star_apply, CStarMatrix.one_apply,
      Fin.sum_univ_two] using h
  have h10 : c * star a + d * star b = 0 := by
    have h := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) hmul
    simpa [a, b, c, d, CStarMatrix.mul_apply, CStarMatrix.star_apply, CStarMatrix.one_apply,
      Fin.sum_univ_two] using h
  have hab : Complex.normSq a + Complex.normSq b = 1 := by
    have hre := congrArg Complex.re h00
    have hna : (a * star a).re = Complex.normSq a := by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    have hnb : (b * star b).re = Complex.normSq b := by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    rw [Complex.add_re, hna, hnb, Complex.one_re] at hre
    exact hre
  let w : ℂ := a * d - b * c
  have hw_mul : w * star w = 1 := by
    have hid : w * star w = (a * star a + b * star b) * (c * star c + d * star d) -
        (a * star c + b * star d) * (c * star a + d * star b) := by
      dsimp [w]
      simp only [map_sub, map_mul]
      ring
    rw [hid, h00, h11, h01, h10]
    ring
  have hw_ns : Complex.normSq w = 1 := by
    have hre := congrArg Complex.re hw_mul
    have hnw : (w * star w).re = Complex.normSq w := by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    rw [hnw, Complex.one_re] at hre
    exact hre
  have hw_norm : ‖w‖ = 1 := by
    rw [Complex.norm_def, hw_ns, Real.sqrt_one]
  have hw_exp : Complex.exp (Complex.I * (w.arg : ℂ)) = w := by
    have h := Complex.norm_mul_exp_arg_mul_I w
    rw [hw_norm, Complex.ofReal_one, one_mul, mul_comm (w.arg : ℂ) Complex.I] at h
    exact h
  have hc_eq : c = -w * star b := by
    calc
      c = c * (a * star a + b * star b) - (c * star a + d * star b) * a := by
        rw [h00, h10]; ring
      _ = -w * star b := by dsimp [w]; ring
  have hd_eq : d = w * star a := by
    calc
      d = d * (a * star a + b * star b) - (c * star a + d * star b) * b := by
        rw [h00, h10]; ring
      _ = w * star a := by dsimp [w]; ring
  refine ⟨w.arg, a, b, hab, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [su2PhaseMat_apply]
  · exact rfl
  · exact rfl
  · rw [hw_exp]; exact hc_eq
  · rw [hw_exp]; exact hd_eq

/-- Phase gate $\mathrm{diag}(1, e^{i\phi})$ as the $a = 1, b = 0$ specialization of
`su2PhaseMat` (line 596). -/
def phaseGate (φ : ℝ) : unitary (CStarMatrix (Fin 2) (Fin 2) ℂ) :=
  ⟨su2PhaseMat φ 1 0, su2PhaseMat_mem_unitary φ (by simp)⟩

/-- Entrywise evaluation of `phaseGate`. -/
@[simp, grind =]
theorem phaseGate_apply (φ : ℝ) (i j : Fin 2) :
    (phaseGate φ : CStarMatrix (Fin 2) (Fin 2) ℂ) i j =
      match i, j with
      | 0, 0 => 1
      | 0, 1 => 0
      | 1, 0 => 0
      | 1, 1 => Complex.exp (Complex.I * φ) := by
  simp [phaseGate, su2PhaseMat_apply]

/-- $U$-Pauli matrices $\sigma_x^U = U^* \sigma_x$, $\sigma_y^U = U^* \sigma_y$,
$\sigma_z^U = U^* \sigma_z$ (line 606). -/
def uPauli (U : unitary (CStarMatrix (Fin 2) (Fin 2) ℂ))
    (σ : CStarMatrix (Fin 2) (Fin 2) ℂ) : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  star (U : CStarMatrix (Fin 2) (Fin 2) ℂ) * σ

/-- Definitional formula for `uPauli`. -/
theorem uPauli_def (U : unitary (CStarMatrix (Fin 2) (Fin 2) ℂ))
    (σ : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    uPauli U σ = star (U : CStarMatrix (Fin 2) (Fin 2) ℂ) * σ :=
  by rfl

/-- $U$-Pauli decomposition $U^* A = a U^* + b \sigma_x^U + c \sigma_y^U + d \sigma_z^U$
for $A = a I + b \sigma_x + c \sigma_y + d \sigma_z$ (line 606). -/
theorem eq_uPauli_combo (U : unitary (CStarMatrix (Fin 2) (Fin 2) ℂ)) (a b c d : ℂ) :
    star (U : CStarMatrix (Fin 2) (Fin 2) ℂ) *
        (a • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) +
          b • pauliX + c • pauliY + d • pauliZ) =
      a • star (U : CStarMatrix (Fin 2) (Fin 2) ℂ) +
        b • uPauli U pauliX + c • uPauli U pauliY + d • uPauli U pauliZ := by
  simp only [uPauli_def, mul_add, mul_smul_comm, mul_one]

end TwoByTwoBasis

end Mat

end Papers.arxiv_2404_18160
