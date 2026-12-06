module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialiang Tang, Jialin Zhang, Xiaoming Sun,
   "Quantum circuit synthesis with SQiSW", arXiv:2412.14828, https://arxiv.org/abs/2412.14828,
   DOI: https://doi.org/10.22331/q-2025-10-20-1889. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14828.Defs
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Algebra.Quaternion.ComplexMatrix
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
import TauCeti.RepresentationTheory.SU2.Adjoint
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Magic Basis, `SU(2) × SU(2) ↠ SO(4)`, and Property 1 (`main.tex:258-334`)

Establishes the magic-basis unitary `magicQ`, the simultaneous diagonalization of
`canonicalMatrix k = exp(i(x X⊗X + y Y⊗Y + z Z⊗Z))`, the surjective Lie-group covering
`SU(2) × SU(2) ↠ SO(4)` in the magic basis, Property 1 (Weyl-chamber transformations preserve
local equivalence), and reduction of any interaction vector in `ℝ³` into the Weyl chamber `W`.

## Main definitions

- `magicQ`: the `4 × 4` magic-basis unitary matrix `Q` intertwining `SU(2) ⊗ SU(2)` with `SO(4)`.
- `magicAngles`, `magicDiag`: phase exponents and magic-basis diagonal matrix of `canonicalMatrix`.
- `canonicalGate`: the 2-qubit gate `exp(i(x X⊗X + y Y⊗Y + z Z⊗Z))` as a `Cslib.Quantum.Gate 2`.

## Main results

- `canonicalMatrix_eq_magicQ_mul_magicDiag`: `canonicalMatrix k = magicQ * magicDiag k * magicQ†`.
- `exists_specialOrthogonal_of_specialUnitary_kron`,
  `exists_specialUnitary_kron_of_specialOrthogonal`: `SU(2) × SU(2) ↠ SO(4)` via `magicQ`.
- `property_1_locallyEquiv_of_weylEquiv`: Weyl-equivalent vectors give locally equivalent gates
  (`main.tex:311-327`).
- `exists_weylChamber_weylEquiv`: every `k ∈ ℝ³` is Weyl-equivalent to some `k' ∈ W`
  (`main.tex:328-333`).
-/

public section

namespace Papers.arxiv_2412_14828

open Complex Matrix Cslib.Quantum
open scoped Real Quaternion

/-! ### Magic basis matrix `Q` and diagonalization of `canonicalMatrix` -/

/-- The `4 × 4` magic-basis unitary matrix `Q` mapping the computational basis to the Bell basis,
intertwining `SU(2) ⊗ SU(2)` with `SO(4)` and simultaneously diagonalizing `X⊗X`, `Y⊗Y`, `Z⊗Z`. -/
noncomputable def magicQ : Matrix (Fin 4) (Fin 4) ℂ :=
  let s : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  Matrix.of fun i j =>
    if (i = 0 ∧ j = 0) ∨ (i = 3 ∧ j = 0) ∨ (i = 1 ∧ j = 2) then s
    else if i = 2 ∧ j = 2 then -s
    else if (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 1) then I * s
    else if i = 3 ∧ j = 3 then -I * s
    else 0

private lemma sqrt_two_sq_c : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  norm_cast
  exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

theorem magicQ_apply (i j : Fin 4) :
    magicQ i j =
      let s : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
      if (i = 0 ∧ j = 0) ∨ (i = 3 ∧ j = 0) ∨ (i = 1 ∧ j = 2) then s
      else if i = 2 ∧ j = 2 then -s
      else if (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 1) then I * s
      else if i = 3 ∧ j = 3 then -I * s
      else 0 := by rfl

theorem magicQ_mem_unitaryGroup : magicQ ∈ unitaryGroup (Fin 4) ℂ := by
  rw [mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [magicQ, Matrix.mul_apply, Fin.sum_univ_four] <;>
    ring_nf <;> simp [sqrt_two_sq_c, Complex.I_sq] <;> norm_num

/-- `magicQ` as an element of `Matrix.unitaryGroup (Fin 4) ℂ`. -/
noncomputable def magicQUnitary : unitaryGroup (Fin 4) ℂ :=
  ⟨magicQ, magicQ_mem_unitaryGroup⟩

theorem star_magicQ_mul_magicQ : star magicQ * magicQ = 1 :=
  mem_unitaryGroup_iff'.mp magicQ_mem_unitaryGroup

theorem magicQ_mul_star_magicQ : magicQ * star magicQ = 1 :=
  mem_unitaryGroup_iff.mp magicQ_mem_unitaryGroup

/-- The four magic-basis phase exponents `(x-y+z, x+y-z, -x-y-z, -x+y+z)`. -/
def magicAngles (k : ℝ × ℝ × ℝ) : Fin 4 → ℝ
  | 0 => k.1 - k.2.1 + k.2.2
  | 1 => k.1 + k.2.1 - k.2.2
  | 2 => -k.1 - k.2.1 - k.2.2
  | 3 => -k.1 + k.2.1 + k.2.2

theorem magicAngles_zero (k : ℝ × ℝ × ℝ) : magicAngles k 0 = k.1 - k.2.1 + k.2.2 := by rfl
theorem magicAngles_one (k : ℝ × ℝ × ℝ) : magicAngles k 1 = k.1 + k.2.1 - k.2.2 := by rfl
theorem magicAngles_two (k : ℝ × ℝ × ℝ) : magicAngles k 2 = -k.1 - k.2.1 - k.2.2 := by rfl
theorem magicAngles_three (k : ℝ × ℝ × ℝ) : magicAngles k 3 = -k.1 + k.2.1 + k.2.2 := by rfl

/-- The diagonal matrix `diag(e^{i(x-y+z)}, e^{i(x+y-z)}, e^{i(-x-y-z)}, e^{i(-x+y+z)})` of
`canonicalMatrix k` in the magic basis. -/
noncomputable def magicDiag (k : ℝ × ℝ × ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal fun j => Complex.exp (I * (magicAngles k j : ℂ))

theorem magicDiag_eq (k : ℝ × ℝ × ℝ) :
    magicDiag k = Matrix.diagonal fun j => Complex.exp (I * (magicAngles k j : ℂ)) := by rfl

theorem star_magicQ_mul_pauliXX_mul_magicQ :
    star magicQ * pauliXX * magicQ = Matrix.diagonal ![1, 1, -1, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [magicQ, pauliXX_eq, kronFin2_apply, matX_apply, Matrix.mul_apply, Fin.sum_univ_four] <;>
    ring_nf <;> simp [sqrt_two_sq_c, Complex.I_sq]

theorem star_magicQ_mul_pauliYY_mul_magicQ :
    star magicQ * pauliYY * magicQ = Matrix.diagonal ![-1, 1, -1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [magicQ, pauliYY_eq, kronFin2_apply, matY_apply, Matrix.mul_apply, Fin.sum_univ_four] <;>
    ring_nf <;> simp [sqrt_two_sq_c, Complex.I_sq]

theorem star_magicQ_mul_pauliZZ_mul_magicQ :
    star magicQ * pauliZZ * magicQ = Matrix.diagonal ![1, -1, -1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [magicQ, pauliZZ_eq, kronFin2_apply, matZ_apply, Matrix.mul_apply, Fin.sum_univ_four] <;>
    ring_nf <;> simp [sqrt_two_sq_c, Complex.I_sq]

/-- Exact magic-basis diagonalization of `canonicalMatrix k = exp(i(x XX + y YY + z ZZ))`. -/
theorem canonicalMatrix_eq_magicQ_mul_magicDiag (k : ℝ × ℝ × ℝ) :
    canonicalMatrix k = magicQ * magicDiag k * star magicQ := by
  let Qunit : (Matrix (Fin 4) (Fin 4) ℂ)ˣ :=
    ⟨magicQ, star magicQ, magicQ_mul_star_magicQ, star_magicQ_mul_magicQ⟩
  let D : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.diagonal fun j => I * (magicAngles k j : ℂ)
  have hgen : I • ((k.1 : ℂ) • pauliXX + (k.2.1 : ℂ) • pauliYY + (k.2.2 : ℂ) • pauliZZ) =
      (Qunit : Matrix (Fin 4) (Fin 4) ℂ) * D * (↑Qunit⁻¹ : Matrix (Fin 4) (Fin 4) ℂ) := by
    have hconj : star magicQ *
        (I • ((k.1 : ℂ) • pauliXX + (k.2.1 : ℂ) • pauliYY + (k.2.2 : ℂ) • pauliZZ)) *
        magicQ = D := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
        star_magicQ_mul_pauliXX_mul_magicQ, star_magicQ_mul_pauliYY_mul_magicQ,
        star_magicQ_mul_pauliZZ_mul_magicQ]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [D, magicAngles] <;> ring
    calc
      I • ((k.1 : ℂ) • pauliXX + (k.2.1 : ℂ) • pauliYY + (k.2.2 : ℂ) • pauliZZ)
          = (magicQ * star magicQ) *
              (I • ((k.1 : ℂ) • pauliXX + (k.2.1 : ℂ) • pauliYY + (k.2.2 : ℂ) • pauliZZ)) *
              (magicQ * star magicQ) := by
            rw [magicQ_mul_star_magicQ, one_mul, mul_one]
      _ = magicQ * (star magicQ *
            (I • ((k.1 : ℂ) • pauliXX + (k.2.1 : ℂ) • pauliYY + (k.2.2 : ℂ) • pauliZZ)) *
            magicQ) * star magicQ := by
            simp only [Matrix.mul_assoc]
      _ = (Qunit : Matrix (Fin 4) (Fin 4) ℂ) * D * (↑Qunit⁻¹ : Matrix (Fin 4) (Fin 4) ℂ) := by
            rw [hconj]; rfl
  rw [canonicalMatrix_eq, hgen, Matrix.exp_units_conj]
  have hexpD : NormedSpace.exp D = magicDiag k := by
    rw [Matrix.exp_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [magicDiag, Complex.exp_eq_exp_ℂ]
    · simp [magicDiag, Matrix.diagonal_apply_ne _ hij]
  rw [hexpD]
  rfl

private lemma exp_I_mul_conj_c (r : ℝ) :
    Complex.exp (I * (r : ℂ)) * (starRingEnd ℂ) (Complex.exp (I * (r : ℂ))) = 1 := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  have h : I * (r : ℂ) + (starRingEnd ℂ) (I * (r : ℂ)) = 0 := by
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [h, Complex.exp_zero]

theorem magicDiag_mem_unitaryGroup (k : ℝ × ℝ × ℝ) :
    magicDiag k ∈ unitaryGroup (Fin 4) ℂ := by
  rw [mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [magicDiag, Matrix.mul_apply, Fin.sum_univ_four, exp_I_mul_conj_c]

theorem magicDiag_det (k : ℝ × ℝ × ℝ) : (magicDiag k).det = 1 := by
  rw [magicDiag, Matrix.det_diagonal, Fin.prod_univ_four, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_add]
  have h : I * (magicAngles k 0 : ℂ) + I * (magicAngles k 1 : ℂ) +
      I * (magicAngles k 2 : ℂ) + I * (magicAngles k 3 : ℂ) = 0 := by
    simp only [magicAngles]
    push_cast
    ring
  rw [h, Complex.exp_zero]

theorem canonicalMatrix_mem_unitaryGroup (k : ℝ × ℝ × ℝ) :
    canonicalMatrix k ∈ unitaryGroup (Fin 4) ℂ := by
  rw [canonicalMatrix_eq_magicQ_mul_magicDiag]
  exact mul_mem (mul_mem magicQ_mem_unitaryGroup (magicDiag_mem_unitaryGroup k))
    (Unitary.star_mem magicQ_mem_unitaryGroup)

theorem canonicalMatrix_det (k : ℝ × ℝ × ℝ) : (canonicalMatrix k).det = 1 := by
  rw [canonicalMatrix_eq_magicQ_mul_magicDiag, Matrix.det_mul, Matrix.det_mul, magicDiag_det,
    mul_one, mul_comm, ← Matrix.det_mul, star_magicQ_mul_magicQ, Matrix.det_one]

theorem canonicalMatrix_mem_specialUnitaryGroup (k : ℝ × ℝ × ℝ) :
    canonicalMatrix k ∈ specialUnitaryGroup (Fin 4) ℂ :=
  mem_specialUnitaryGroup_iff.mpr ⟨canonicalMatrix_mem_unitaryGroup k, canonicalMatrix_det k⟩

/-- The canonical 2-qubit interaction gate `exp(i(x X⊗X + y Y⊗Y + z Z⊗Z))` as a `Gate 2`. -/
noncomputable def canonicalGate (k : ℝ × ℝ × ℝ) : Gate 2 :=
  gate2OfFin4 (canonicalMatrix k) (canonicalMatrix_mem_unitaryGroup k)

theorem gate2EquivUnitaryFin4_canonicalGate (k : ℝ × ℝ × ℝ) :
    (gate2EquivUnitaryFin4 (canonicalGate k) : Matrix (Fin 4) (Fin 4) ℂ) = canonicalMatrix k := by
  simp [canonicalGate, gate2EquivUnitaryFin4_gate2OfFin4]

theorem canonicalMatrix_add (k₁ k₂ : ℝ × ℝ × ℝ) :
    canonicalMatrix k₁ * canonicalMatrix k₂ =
      canonicalMatrix (k₁.1 + k₂.1, k₁.2.1 + k₂.2.1, k₁.2.2 + k₂.2.2) := by
  rw [canonicalMatrix_eq_magicQ_mul_magicDiag, canonicalMatrix_eq_magicQ_mul_magicDiag,
    canonicalMatrix_eq_magicQ_mul_magicDiag]
  have hmul : magicDiag k₁ * magicDiag k₂ =
      magicDiag (k₁.1 + k₂.1, k₁.2.1 + k₂.2.1, k₁.2.2 + k₂.2.2) := by
    ext i j
    rw [magicDiag, magicDiag, Matrix.diagonal_mul_diagonal, magicDiag]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, ← Complex.exp_add]
      congr 1
      fin_cases i <;> simp [magicAngles] <;> ring
    · simp [Matrix.diagonal_apply_ne _ hij]
  calc
    magicQ * magicDiag k₁ * star magicQ * (magicQ * magicDiag k₂ * star magicQ)
        = magicQ * magicDiag k₁ * (star magicQ * magicQ) * magicDiag k₂ * star magicQ := by
          simp only [Matrix.mul_assoc]
    _ = magicQ * (magicDiag k₁ * magicDiag k₂) * star magicQ := by
          rw [star_magicQ_mul_magicQ, mul_one]; simp only [Matrix.mul_assoc]
    _ = magicQ * magicDiag (k₁.1 + k₂.1, k₁.2.1 + k₂.2.1, k₁.2.2 + k₂.2.2) * star magicQ := by
          rw [hmul]

theorem canonicalGate_add (k₁ k₂ : ℝ × ℝ × ℝ) :
    canonicalGate k₁ * canonicalGate k₂ =
      canonicalGate (k₁.1 + k₂.1, k₁.2.1 + k₂.2.1, k₁.2.2 + k₂.2.2) := by
  apply gate2EquivUnitaryFin4.injective
  apply Subtype.ext
  rw [map_mul, Submonoid.coe_mul, canonicalGate, canonicalGate, canonicalGate,
    gate2EquivUnitaryFin4_gate2OfFin4, gate2EquivUnitaryFin4_gate2OfFin4,
    gate2EquivUnitaryFin4_gate2OfFin4]
  exact canonicalMatrix_add k₁ k₂

theorem canonicalGate_zero : canonicalGate (0, 0, 0) = 1 := by
  apply gate2EquivUnitaryFin4.injective
  apply Subtype.ext
  rw [canonicalGate, gate2EquivUnitaryFin4_gate2OfFin4, map_one,
    canonicalMatrix_eq_magicQ_mul_magicDiag]
  have hd : magicDiag (0, 0, 0) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [magicDiag, magicAngles]
  rw [hd, mul_one, magicQ_mul_star_magicQ]
  rfl

/-- `SQiSW = canonicalGate (π/8, π/8, 0)` exactly (`main.tex:286, 402`). -/
theorem canonicalGate_sqisw : canonicalGate (Real.pi / 8, Real.pi / 8, 0) = sqisw := by
  apply gate2EquivUnitaryFin4.injective
  apply Subtype.ext
  rw [gate2EquivUnitaryFin4_canonicalGate, gate2EquivUnitaryFin4_sqisw,
    canonicalMatrix_eq_magicQ_mul_magicDiag]
  have hs : (Real.sqrt 2 : ℂ) / 2 = (Real.sqrt 2 : ℂ)⁻¹ := by
    have hne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    field_simp [hne]
    exact sqrt_two_sq_c
  have hpi4 : Complex.exp (I * ((Real.pi : ℂ) / 4)) =
      ((Real.sqrt 2 : ℂ)⁻¹) + I * ((Real.sqrt 2 : ℂ)⁻¹) := by
    have harg : I * ((Real.pi : ℂ) / 4) = ((Real.pi / 4 : ℝ) : ℂ) * I := by push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast; rw [hs]; ring
  have hmpi4 : Complex.exp (-(I * ((Real.pi : ℂ) / 4))) =
      ((Real.sqrt 2 : ℂ)⁻¹) - I * ((Real.sqrt 2 : ℂ)⁻¹) := by
    have harg : -(I * ((Real.pi : ℂ) / 4)) = ((-(Real.pi / 4) : ℝ) : ℂ) * I := by push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast; rw [hs]; ring
  have hd : magicDiag (Real.pi / 8, Real.pi / 8, 0) =
      Matrix.diagonal ![1, ((Real.sqrt 2 : ℂ)⁻¹) + I * ((Real.sqrt 2 : ℂ)⁻¹),
        ((Real.sqrt 2 : ℂ)⁻¹) - I * ((Real.sqrt 2 : ℂ)⁻¹), 1] := by
    have ha1 : I * ((Real.pi : ℂ) / 8 + (Real.pi : ℂ) / 8) = I * ((Real.pi : ℂ) / 4) := by ring
    have ha2 : I * (-((Real.pi : ℂ) / 8) - (Real.pi : ℂ) / 8) = -(I * ((Real.pi : ℂ) / 4)) := by
      ring
    ext i j
    fin_cases i <;> fin_cases j <;> simp [magicDiag, magicAngles, ha1, ha2, hpi4, hmpi4]
  rw [hd]
  have hcube : ((Real.sqrt 2 : ℂ)⁻¹) ^ 3 = 2⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [pow_succ, inv_pow, sqrt_two_sq_c]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [magicQ, sqiswMatrix_apply, Matrix.mul_apply, Fin.sum_univ_four] <;>
    ring_nf <;> simp [sqrt_two_sq_c, Complex.I_sq, hcube] <;> ring

/-- `R_{zz}(θ) = canonicalGate (0, 0, -θ/2)` (`main.tex:606`). -/
theorem canonicalGate_rzz (θ : ℝ) : canonicalGate (0, 0, -(θ / 2)) = rzz θ := by
  apply gate2EquivUnitaryFin4.injective
  apply Subtype.ext
  rw [gate2EquivUnitaryFin4_canonicalGate, gate2EquivUnitaryFin4_rzz,
    canonicalMatrix_eq_magicQ_mul_magicDiag]
  have hd : magicDiag (0, 0, -(θ / 2)) =
      Matrix.diagonal ![Complex.exp (-(I * ((θ / 2 : ℝ) : ℂ))),
        Complex.exp (I * ((θ / 2 : ℝ) : ℂ)),
        Complex.exp (I * ((θ / 2 : ℝ) : ℂ)),
        Complex.exp (-(I * ((θ / 2 : ℝ) : ℂ)))] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [magicDiag, magicAngles]
  rw [hd]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [magicQ, rzzMatrix_apply, Matrix.mul_apply, Fin.sum_univ_four] <;>
    ring_nf <;> simp [sqrt_two_sq_c, Complex.I_sq] <;> ring

/-- Determinant of the `4 × 4` tensor product `kronFin2 A B`. -/
theorem det_kronFin2 (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (kronFin2 A B).det = A.det ^ 2 * B.det ^ 2 := by
  rw [Matrix.det_fin_four, Matrix.det_fin_two, Matrix.det_fin_two]
  simp [kronFin2_apply]
  ring

/-! ### Isomorphism `SU(2) × SU(2) ↠ SO(4)` in the magic basis -/

private def v2q (v : Fin 4 → ℝ) : ℍ[ℝ] := ⟨v 0, v 3, v 2, v 1⟩

private def q2v (x : ℍ[ℝ]) : Fin 4 → ℝ := ![x.re, x.imK, x.imJ, x.imI]

private def rmap (q : ℍ[ℝ]) : ℍ[ℝ] := ⟨q.re, q.imI, -q.imJ, q.imK⟩

private lemma v2q_q2v (x : ℍ[ℝ]) : v2q (q2v x) = x := by
  ext <;> rfl

private lemma q2v_v2q (v : Fin 4 → ℝ) : q2v (v2q v) = v := by
  ext i; fin_cases i <;> rfl

private lemma normSq_rmap (q : ℍ[ℝ]) : Quaternion.normSq (rmap q) = Quaternion.normSq q := by
  simp [rmap, Quaternion.normSq_def']

private lemma rmap_mem_unitary {q : ℍ[ℝ]} (hq : q ∈ unitary ℍ[ℝ]) :
    rmap q ∈ unitary ℍ[ℝ] := by
  rw [Quaternion.mem_unitary_iff_normSq_eq_one] at hq ⊢
  rw [normSq_rmap, hq]

/-- The real `4 × 4` matrix of the linear map `v ↦ q2v (p * v2q v * rmap q)` on `ℝ⁴`. -/
private def magicReal (p q : ℍ[ℝ]) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => q2v (p * v2q (Pi.single j 1) * rmap q) i

private lemma magicReal_mulVec (p q : ℍ[ℝ]) (v : Fin 4 → ℝ) :
    magicReal p q *ᵥ v = q2v (p * v2q v * rmap q) := by
  ext i
  fin_cases i <;>
    simp [magicReal, Matrix.mulVec, dotProduct, Fin.sum_univ_four, q2v, v2q, rmap] <;> ring

private lemma magicReal_mul (p₁ q₁ p₂ q₂ : ℍ[ℝ]) :
    magicReal p₁ q₁ * magicReal p₂ q₂ = magicReal (p₁ * p₂) (q₁ * q₂) := by
  refine Matrix.ext_iff_mulVec.mpr fun v => ?_
  rw [← Matrix.mulVec_mulVec, magicReal_mulVec, magicReal_mulVec, magicReal_mulVec, v2q_q2v]
  have hrm : rmap q₂ * rmap q₁ = rmap (q₁ * q₂) := by
    ext <;> simp [rmap] <;> ring
  rw [← hrm]
  simp only [mul_assoc]

/-- Key magic-basis conjugation identity: `Q† (toComplexMatrix p ⊗ toComplexMatrix q) Q` equals the
real matrix `magicReal p q` embedded into `M₄(ℂ)`. -/
private lemma star_magicQ_mul_kron_toComplexMatrix_mul_magicQ (p q : ℍ[ℝ]) :
    star magicQ *
        kronFin2 (Quaternion.toComplexMatrix p) (Quaternion.toComplexMatrix q) * magicQ =
      (magicReal p q).map ((↑) : ℝ → ℂ) := by
  let Q0 : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of fun i j =>
      if (i = 0 ∧ j = 0) ∨ (i = 3 ∧ j = 0) ∨ (i = 1 ∧ j = 2) then 1
      else if i = 2 ∧ j = 2 then -1
      else if (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 1) then I
      else if i = 3 ∧ j = 3 then -I
      else 0
  have hQ : magicQ = ((Real.sqrt 2 : ℂ)⁻¹) • Q0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [magicQ, Q0, mul_comm]
  have hinter0 :
      kronFin2 (Quaternion.toComplexMatrix p) (Quaternion.toComplexMatrix q) * Q0 =
        Q0 * (magicReal p q).map ((↑) : ℝ → ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [Q0, kronFin2_apply, Quaternion.toComplexMatrix_apply, magicReal, q2v, v2q, rmap,
        Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  have hinter :
      kronFin2 (Quaternion.toComplexMatrix p) (Quaternion.toComplexMatrix q) * magicQ =
        magicQ * (magicReal p q).map ((↑) : ℝ → ℂ) := by
    rw [hQ, Matrix.mul_smul, Matrix.smul_mul, hinter0]
  calc
    star magicQ *
        kronFin2 (Quaternion.toComplexMatrix p) (Quaternion.toComplexMatrix q) * magicQ
        = star magicQ *
            (kronFin2 (Quaternion.toComplexMatrix p) (Quaternion.toComplexMatrix q) * magicQ) := by
          rw [Matrix.mul_assoc]
    _ = star magicQ * (magicQ * (magicReal p q).map ((↑) : ℝ → ℂ)) := by rw [hinter]
    _ = (star magicQ * magicQ) * (magicReal p q).map ((↑) : ℝ → ℂ) := by rw [← Matrix.mul_assoc]
    _ = (magicReal p q).map ((↑) : ℝ → ℂ) := by rw [star_magicQ_mul_magicQ, one_mul]

private lemma magicReal_mem_orthogonalGroup {p q : ℍ[ℝ]}
    (hp : p ∈ unitary ℍ[ℝ]) (hq : q ∈ unitary ℍ[ℝ]) :
    magicReal p q ∈ orthogonalGroup (Fin 4) ℝ := by
  rw [mem_orthogonalGroup_iff_dotProduct_mulVec]
  intro x y
  have hnorm (z : Fin 4 → ℝ) :
      (magicReal p q *ᵥ z) ⬝ᵥ (magicReal p q *ᵥ z) = z ⬝ᵥ z := by
    rw [magicReal_mulVec]
    have hq2v (a : ℍ[ℝ]) : q2v a ⬝ᵥ q2v a = Quaternion.normSq a := by
      simp [q2v, dotProduct, Fin.sum_univ_four, Quaternion.normSq_def']; ring
    have hv2q (v : Fin 4 → ℝ) : Quaternion.normSq (v2q v) = v ⬝ᵥ v := by
      simp [v2q, dotProduct, Fin.sum_univ_four, Quaternion.normSq_def']; ring
    rw [hq2v, map_mul, map_mul,
      (Quaternion.mem_unitary_iff_normSq_eq_one p).mp hp,
      normSq_rmap, (Quaternion.mem_unitary_iff_normSq_eq_one q).mp hq,
      one_mul, mul_one, hv2q]
  have hadd := hnorm (x + y)
  have hsub := hnorm (x - y)
  rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
    dotProduct_comm (magicReal p q *ᵥ y) (magicReal p q *ᵥ x),
    dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_comm y x] at hadd
  rw [mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct,
    dotProduct_comm (magicReal p q *ᵥ y) (magicReal p q *ᵥ x),
    dotProduct_sub, sub_dotProduct, sub_dotProduct, dotProduct_comm y x] at hsub
  linarith

private lemma magicReal_det {p q : ℍ[ℝ]}
    (hp : p ∈ unitary ℍ[ℝ]) (hq : q ∈ unitary ℍ[ℝ]) :
    (magicReal p q).det = 1 := by
  have hA := (mem_specialUnitaryGroup_iff.mp
    (Quaternion.mem_specialUnitaryGroup_toComplexMatrix hp)).2
  have hB := (mem_specialUnitaryGroup_iff.mp
    (Quaternion.mem_specialUnitaryGroup_toComplexMatrix hq)).2
  have hdet_c : ((magicReal p q).det : ℂ) = 1 := by
    have hmap : ((magicReal p q).map ((↑) : ℝ → ℂ)).det = ((magicReal p q).det : ℂ) := by
      simpa using (RingHom.map_det (algebraMap ℝ ℂ) (magicReal p q)).symm
    rw [← hmap, ← star_magicQ_mul_kron_toComplexMatrix_mul_magicQ p q,
      Matrix.det_mul, Matrix.det_mul, det_kronFin2, hA, hB]
    have hQ : (star magicQ).det * magicQ.det = 1 := by
      rw [← Matrix.det_mul, star_magicQ_mul_magicQ, Matrix.det_one]
    linear_combination hQ
  exact_mod_cast hdet_c

/-- Forward direction: for `A, B ∈ SU(2)`, `Q† (A ⊗ B) Q` is the complexification of a matrix in
`SO(4)`. -/
theorem exists_specialOrthogonal_of_specialUnitary_kron {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A ∈ specialUnitaryGroup (Fin 2) ℂ) (hB : B ∈ specialUnitaryGroup (Fin 2) ℂ) :
    ∃ O : Matrix (Fin 4) (Fin 4) ℝ, O ∈ specialOrthogonalGroup (Fin 4) ℝ ∧
      star magicQ * kronFin2 A B * magicQ = O.map ((↑) : ℝ → ℂ) := by
  obtain ⟨p, hp, rfl⟩ := Quaternion.exists_eq_toComplexMatrix_of_mem_specialUnitaryGroup hA
  obtain ⟨q, hq, rfl⟩ := Quaternion.exists_eq_toComplexMatrix_of_mem_specialUnitaryGroup hB
  exact ⟨magicReal p q, ⟨magicReal_mem_orthogonalGroup hp hq, magicReal_det hp hq⟩,
    star_magicQ_mul_kron_toComplexMatrix_mul_magicQ p q⟩

/-- Converse (surjectivity `SU(2) × SU(2) ↠ SO(4)`): every `O ∈ SO(4)` arises as `Q† (A ⊗ B) Q`
for some `A, B ∈ SU(2)`. -/
theorem exists_specialUnitary_kron_of_specialOrthogonal {O : Matrix (Fin 4) (Fin 4) ℝ}
    (hO : O ∈ specialOrthogonalGroup (Fin 4) ℝ) :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ,
      A ∈ specialUnitaryGroup (Fin 2) ℂ ∧ B ∈ specialUnitaryGroup (Fin 2) ℂ ∧
      star magicQ * kronFin2 A B * magicQ = O.map ((↑) : ℝ → ℂ) := by
  have hOorth : O ∈ orthogonalGroup (Fin 4) ℝ := hO.1
  let e0 : Fin 4 → ℝ := Pi.single 0 1
  let u : ℍ[ℝ] := v2q (O *ᵥ e0)
  have hu : u ∈ unitary ℍ[ℝ] := by
    rw [Quaternion.mem_unitary_iff_normSq_eq_one]
    have h1 : Quaternion.normSq u = (O *ᵥ e0) ⬝ᵥ (O *ᵥ e0) := by
      simp [u, v2q, Quaternion.normSq_def', dotProduct, Fin.sum_univ_four]; ring
    rw [h1, (mem_orthogonalGroup_iff_dotProduct_mulVec.mp hOorth) e0 e0]
    simp [e0]
  have hustar : star u ∈ unitary ℍ[ℝ] := Unitary.star_mem hu
  let O' : Matrix (Fin 4) (Fin 4) ℝ := magicReal (star u) 1 * O
  have hO'so : O' ∈ specialOrthogonalGroup (Fin 4) ℝ :=
    mul_mem ⟨magicReal_mem_orthogonalGroup hustar (one_mem _),
      magicReal_det hustar (one_mem _)⟩ hO
  have hO'e0 : O' *ᵥ e0 = e0 := by
    change (magicReal (star u) 1 * O) *ᵥ e0 = e0
    rw [← Matrix.mulVec_mulVec, magicReal_mulVec]
    have hrm1 : rmap (1 : ℍ[ℝ]) = 1 := by ext <;> simp [rmap]
    rw [hrm1, mul_one]
    change q2v (star u * u) = e0
    have hsu : star u * u = 1 := Unitary.coe_star_mul_self ⟨u, hu⟩
    rw [hsu]
    ext i; fin_cases i <;> simp [q2v, e0]
  have hO'col0 : ∀ i : Fin 4, O' i 0 = if i = 0 then 1 else 0 := by
    intro i
    have hi := congrFun hO'e0 i
    simpa [Matrix.mulVec_single_one, e0, Pi.single_apply] using hi
  have hO'row0 : ∀ j : Fin 4, O' 0 j = if j = 0 then 1 else 0 := by
    intro j
    by_cases hj : j = 0
    · subst hj; simpa using hO'col0 0
    · have hdot := (mem_orthogonalGroup_iff_dotProduct_mulVec.mp hO'so.1) e0 (Pi.single j 1)
      rw [hO'e0] at hdot
      have hl : e0 ⬝ᵥ (O' *ᵥ Pi.single j 1) = O' 0 j := by
        simp [e0, dotProduct, Pi.single_apply]
      have hr : e0 ⬝ᵥ (Pi.single j 1 : Fin 4 → ℝ) = 0 := by
        simp [e0, dotProduct, Pi.single_apply, hj]
      rw [hl, hr] at hdot
      simpa [hj] using hdot
  let R : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => O' i.succ j.succ
  have hRorth : R ∈ orthogonalGroup (Fin 3) ℝ := by
    rw [mem_orthogonalGroup_iff']
    ext i j
    have hO't : O'ᵀ * O' = 1 := (mem_orthogonalGroup_iff' (Fin 4) ℝ).mp hO'so.1
    have hmul := congrFun (congrFun hO't i.succ) j.succ
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_four,
      Fin.sum_univ_three] at hmul ⊢
    simp only [R, Matrix.of_apply]
    have h0i : O' 0 i.succ = 0 := by simpa using hO'row0 i.succ
    have h0j : O' 0 j.succ = 0 := by simpa using hO'row0 j.succ
    fin_cases i <;> fin_cases j <;> simp_all
  have hRdet : R.det = 1 := by
    have hd : O'.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp hO'so).2
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four] at hd
    simp only [hO'row0, ↓reduceIte, Fin.reduceEq] at hd
    have hsub : O'.submatrix Fin.succ Fin.succ = R := rfl
    simpa [hsub] using hd
  obtain ⟨g, hg⟩ := TauCeti.SU2.toSO3_surjective ⟨R, hRorth, hRdet⟩
  let w : ℍ[ℝ] := (Quaternion.unitaryEquivSpecialUnitaryGroup.symm g : ℍ[ℝ])
  have hw : w ∈ unitary ℍ[ℝ] := (Quaternion.unitaryEquivSpecialUnitaryGroup.symm g).2
  have hgw : Quaternion.toComplexMatrix w = (g : Matrix (Fin 2) (Fin 2) ℂ) :=
    Quaternion.coe_unitaryEquivSpecialUnitaryGroup_symm_apply g
  have hO'eq : O' = magicReal w (rmap (star w)) := by
    refine Matrix.ext_iff_mulVec.mpr fun v => ?_
    rw [magicReal_mulVec]
    have hrmw : rmap (rmap (star w)) = star w := by ext <;> simp [rmap]
    rw [hrmw]
    let x : Fin 3 → ℝ := fun i => v i.succ
    have hpauli_vec : TauCeti.pauli x =
        (-I) • Quaternion.toComplexMatrix ⟨0, x 2, x 1, x 0⟩ := by
      rw [Quaternion.toComplexMatrix_apply, TauCeti.pauli_apply]
      ext a b
      fin_cases a <;> fin_cases b <;> apply Complex.ext <;> simp
    have hpauli_rot : TauCeti.pauli (R *ᵥ x) =
        (g : Matrix (Fin 2) (Fin 2) ℂ) * TauCeti.pauli x *
          star (g : Matrix (Fin 2) (Fin 2) ℂ) := by
      have h1 := TauCeti.pauli_pauliRotation_mulVec
        (Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup g) x
      have hR_eq : TauCeti.pauliRotation
          (Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup g) = R := by
        simpa [TauCeti.SU2.coe_toSO3] using congrArg Subtype.val hg
      rw [hR_eq] at h1
      exact h1
    have hq_rot : w * ⟨0, x 2, x 1, x 0⟩ * star w =
        ⟨0, (R *ᵥ x) 2, (R *ᵥ x) 1, (R *ᵥ x) 0⟩ := by
      apply Quaternion.toComplexMatrix_injective
      apply smul_right_injective (Matrix (Fin 2) (Fin 2) ℂ) (show (-I : ℂ) ≠ 0 by simp)
      dsimp only
      rw [map_mul, map_mul, map_star, hgw, ← smul_mul_assoc, ← mul_smul_comm, ← hpauli_vec,
        ← hpauli_rot]
      rw [Quaternion.toComplexMatrix_apply, TauCeti.pauli_apply]
      ext a b
      fin_cases a <;> fin_cases b <;> apply Complex.ext <;> simp
    have hvsplit : v2q v = (v 0 : ℝ) • (1 : ℍ[ℝ]) + ⟨0, x 2, x 1, x 0⟩ := by
      ext <;> simp [v2q, x]
    have hmul_v : w * v2q v * star w =
        (v 0 : ℝ) • (1 : ℍ[ℝ]) + ⟨0, (R *ᵥ x) 2, (R *ᵥ x) 1, (R *ᵥ x) 0⟩ := by
      have hws : w * star w = 1 := (Unitary.mem_iff.mp hw).2
      rw [hvsplit, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, hws, hq_rot]
    rw [hmul_v]
    ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, hO'row0, q2v]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three,
        hO'col0, R, x, q2v]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three,
        hO'col0, R, x, q2v]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three,
        hO'col0, R, x, q2v]
  have hOeq : O = magicReal (u * w) (rmap (star w)) := by
    have h1 : magicReal u 1 * O' = O := by
      change magicReal u 1 * (magicReal (star u) 1 * O) = O
      have hus : u * star u = 1 := (Unitary.mem_iff.mp hu).2
      rw [← Matrix.mul_assoc, magicReal_mul, hus, mul_one]
      have hid : magicReal 1 1 = 1 := by
        refine Matrix.ext_iff_mulVec.mpr fun v => ?_
        rw [magicReal_mulVec]
        have : rmap (1 : ℍ[ℝ]) = 1 := by ext <;> simp [rmap]
        rw [this, one_mul, mul_one, q2v_v2q, one_mulVec]
      rw [hid, one_mul]
    rw [← h1, hO'eq, magicReal_mul, one_mul]
  have huw : u * w ∈ unitary ℍ[ℝ] := mul_mem hu hw
  have hrw : rmap (star w) ∈ unitary ℍ[ℝ] := rmap_mem_unitary (Unitary.star_mem hw)
  refine ⟨Quaternion.toComplexMatrix (u * w), Quaternion.toComplexMatrix (rmap (star w)),
    Quaternion.mem_specialUnitaryGroup_toComplexMatrix huw,
    Quaternion.mem_specialUnitaryGroup_toComplexMatrix hrw, ?_⟩
  rw [star_magicQ_mul_kron_toComplexMatrix_mul_magicQ, hOeq]

/-! ### Property 1: Weyl-chamber transformations (`main.tex:311-333`) -/

private lemma exists_so4_conj_diagonal_perm (σ : Equiv.Perm (Fin 4)) :
    ∃ O : Matrix (Fin 4) (Fin 4) ℝ, O ∈ specialOrthogonalGroup (Fin 4) ℝ ∧
      ∀ d : Fin 4 → ℂ,
        (O.map ((↑) : ℝ → ℂ))ᵀ * Matrix.diagonal d * (O.map ((↑) : ℝ → ℂ)) =
          Matrix.diagonal (d ∘ σ) := by
  let P : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun a b => if a = σ b then 1 else 0
  let sgn : ℝ := if P.det = 1 then 1 else -1
  let S : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal fun i => if i = 0 then sgn else 1
  let O : Matrix (Fin 4) (Fin 4) ℝ := P * S
  have hPorth : P ∈ orthogonalGroup (Fin 4) ℝ := by
    rw [mem_orthogonalGroup_iff']
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (σ i)]
    · by_cases hij : i = j
      · subst hij; simp [P]
      · have hne : σ i ≠ σ j := σ.injective.ne hij
        simp [P, hij, hne]
    · intro k _ hki
      simp [P, hki]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hPdet : P.det = 1 ∨ P.det = -1 := by
    have h := congrArg Matrix.det ((mem_orthogonalGroup_iff' (Fin 4) ℝ).mp hPorth)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    exact sq_eq_one_iff.mp (by simpa [sq] using h)
  have hsgn_sq : sgn * sgn = 1 := by
    dsimp [sgn]; split_ifs <;> norm_num
  have hSorth : S ∈ orthogonalGroup (Fin 4) ℝ := by
    rw [mem_orthogonalGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, Matrix.mul_apply, Fin.sum_univ_four, hsgn_sq]
  have hOdet : O.det = 1 := by
    rw [Matrix.det_mul]
    have hSdet : S.det = sgn := by
      rw [Matrix.det_diagonal, Fin.prod_univ_four]
      simp
    rw [hSdet]
    rcases hPdet with h1 | hm1
    · simp [sgn, h1]
    · simp [sgn, hm1]
  refine ⟨O, ⟨mul_mem hPorth hSorth, hOdet⟩, fun d => ?_⟩
  have hO_apply (a b : Fin 4) :
      O a b = (if a = σ b then 1 else 0) * (if b = 0 then sgn else 1) := by
    simp only [O, P, S, Matrix.mul_diagonal, Matrix.of_apply]
  have hsgnc : (sgn : ℂ) * (sgn : ℂ) = 1 := by exact_mod_cast hsgn_sq
  ext i j
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  calc
    (∑ k : Fin 4, ((O.map ((↑) : ℝ → ℂ))ᵀ * Matrix.diagonal d) i k *
        (O.map ((↑) : ℝ → ℂ)) k j)
        = ∑ k : Fin 4, (O k i : ℂ) * d k * (O k j : ℂ) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.mul_diagonal]
          simp [Matrix.transpose_apply, Matrix.map_apply]
    _ = (O (σ i) i : ℂ) * d (σ i) * (O (σ i) j : ℂ) := by
          rw [Finset.sum_eq_single (σ i)]
          · intro k _ hki
            simp [hO_apply, hki]
          · intro hm; exact absurd (Finset.mem_univ _) hm
    _ = if i = j then (d ∘ σ) i else 0 := by
          by_cases hij : i = j
          · subst hij
            simp only [hO_apply, ↓reduceIte, one_mul, Function.comp_apply]
            by_cases hi0 : i = 0
            · subst hi0
              simp only [↓reduceIte]
              calc
                (sgn : ℂ) * d (σ 0) * (sgn : ℂ) = ((sgn : ℂ) * (sgn : ℂ)) * d (σ 0) := by ring
                _ = d (σ 0) := by rw [hsgnc, one_mul]
            · simp [hi0]
          · have hne : σ i ≠ σ j := σ.injective.ne hij
            simp [hO_apply, hij, hne]

private lemma locallyEquiv_of_weylEquivStep {k₁ k₂ : ℝ × ℝ × ℝ} (h : WeylEquivStep k₁ k₂) :
    ∃ A₀ A₁ B₀ B₁ : Matrix (Fin 2) (Fin 2) ℂ,
      A₀ ∈ specialUnitaryGroup (Fin 2) ℂ ∧ A₁ ∈ specialUnitaryGroup (Fin 2) ℂ ∧
      B₀ ∈ specialUnitaryGroup (Fin 2) ℂ ∧ B₁ ∈ specialUnitaryGroup (Fin 2) ℂ ∧
      ∃ g : ℂ, (g = 1 ∨ g = I) ∧
        canonicalMatrix k₂ = g • (kronFin2 A₀ A₁ * canonicalMatrix k₁ * kronFin2 B₀ B₁) := by
  have fromPerm (σ : Equiv.Perm (Fin 4))
      (hσ : ∀ j : Fin 4, magicAngles k₂ j = magicAngles k₁ (σ j)) :
      ∃ A₀ A₁ B₀ B₁ : Matrix (Fin 2) (Fin 2) ℂ,
        A₀ ∈ specialUnitaryGroup (Fin 2) ℂ ∧ A₁ ∈ specialUnitaryGroup (Fin 2) ℂ ∧
        B₀ ∈ specialUnitaryGroup (Fin 2) ℂ ∧ B₁ ∈ specialUnitaryGroup (Fin 2) ℂ ∧
        ∃ g : ℂ, (g = 1 ∨ g = I) ∧
          canonicalMatrix k₂ = g • (kronFin2 A₀ A₁ * canonicalMatrix k₁ * kronFin2 B₀ B₁) := by
    obtain ⟨O, hO, hOdiag⟩ := exists_so4_conj_diagonal_perm σ
    have hOt_so : Oᵀ ∈ specialOrthogonalGroup (Fin 4) ℝ := by
      refine Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨?_, ?_⟩
      · rw [mem_orthogonalGroup_iff, Matrix.transpose_transpose]
        exact (mem_orthogonalGroup_iff' (Fin 4) ℝ).mp hO.1
      · rw [Matrix.det_transpose]
        exact (Matrix.mem_specialOrthogonalGroup_iff.mp hO).2
    obtain ⟨A₀, A₁, hA₀, hA₁, hA⟩ := exists_specialUnitary_kron_of_specialOrthogonal hOt_so
    obtain ⟨B₀, B₁, hB₀, hB₁, hB⟩ := exists_specialUnitary_kron_of_specialOrthogonal hO
    refine ⟨A₀, A₁, B₀, B₁, hA₀, hA₁, hB₀, hB₁, 1, Or.inl rfl, ?_⟩
    rw [one_smul, canonicalMatrix_eq_magicQ_mul_magicDiag, canonicalMatrix_eq_magicQ_mul_magicDiag]
    have hA' : kronFin2 A₀ A₁ = magicQ * (Oᵀ.map ((↑) : ℝ → ℂ)) * star magicQ := by
      calc
        kronFin2 A₀ A₁ = (magicQ * star magicQ) * kronFin2 A₀ A₁ * (magicQ * star magicQ) := by
          rw [magicQ_mul_star_magicQ, one_mul, mul_one]
        _ = magicQ * (star magicQ * kronFin2 A₀ A₁ * magicQ) * star magicQ := by
          simp only [Matrix.mul_assoc]
        _ = magicQ * (Oᵀ.map ((↑) : ℝ → ℂ)) * star magicQ := by rw [hA]
    have hB' : kronFin2 B₀ B₁ = magicQ * (O.map ((↑) : ℝ → ℂ)) * star magicQ := by
      calc
        kronFin2 B₀ B₁ = (magicQ * star magicQ) * kronFin2 B₀ B₁ * (magicQ * star magicQ) := by
          rw [magicQ_mul_star_magicQ, one_mul, mul_one]
        _ = magicQ * (star magicQ * kronFin2 B₀ B₁ * magicQ) * star magicQ := by
          simp only [Matrix.mul_assoc]
        _ = magicQ * (O.map ((↑) : ℝ → ℂ)) * star magicQ := by rw [hB]
    rw [hA', hB']
    have htr : Oᵀ.map ((↑) : ℝ → ℂ) = (O.map ((↑) : ℝ → ℂ))ᵀ := rfl
    rw [htr]
    have hd : magicDiag k₂ =
        (O.map ((↑) : ℝ → ℂ))ᵀ * magicDiag k₁ * (O.map ((↑) : ℝ → ℂ)) := by
      rw [magicDiag, magicDiag, hOdiag]
      ext i j
      by_cases hij : i = j
      · subst hij; simp [hσ]
      · simp [Matrix.diagonal_apply_ne _ hij]
    calc
      magicQ * magicDiag k₂ * star magicQ
          = magicQ * ((O.map ((↑) : ℝ → ℂ))ᵀ * magicDiag k₁ * (O.map ((↑) : ℝ → ℂ))) *
              star magicQ := by rw [hd]
      _ = magicQ * (O.map ((↑) : ℝ → ℂ))ᵀ * (star magicQ * magicQ) * magicDiag k₁ *
            (star magicQ * magicQ) * (O.map ((↑) : ℝ → ℂ)) * star magicQ := by
          rw [star_magicQ_mul_magicQ]; simp only [mul_one, Matrix.mul_assoc]
      _ = magicQ * (O.map ((↑) : ℝ → ℂ))ᵀ * star magicQ *
            (magicQ * magicDiag k₁ * star magicQ) *
            (magicQ * (O.map ((↑) : ℝ → ℂ)) * star magicQ) := by
          simp only [Matrix.mul_assoc]
  have hpi2 : Complex.exp (I * ((Real.pi : ℂ) / 2)) = I := by
    have h1 : I * ((Real.pi : ℂ) / 2) = (Real.pi : ℂ) / 2 * I := by ring
    rw [h1]; exact Complex.exp_pi_div_two_mul_I
  have hmpi2 : Complex.exp (-(I * ((Real.pi : ℂ) / 2))) = -I := by
    rw [Complex.exp_neg, hpi2, inv_I]
  cases h with
  | shiftX x y z =>
    have hA : ((-I) • matX) ∈ specialUnitaryGroup (Fin 2) ℂ := by
      rw [mem_specialUnitaryGroup_iff]
      refine ⟨mem_unitaryGroup_iff.mpr ?_, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [matX_apply, Matrix.mul_apply, Fin.sum_univ_two]
      · rw [Matrix.det_fin_two]; simp [matX_apply]
    have hB : (I • matX) ∈ specialUnitaryGroup (Fin 2) ℂ := by
      rw [mem_specialUnitaryGroup_iff]
      refine ⟨mem_unitaryGroup_iff.mpr ?_, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [matX_apply, Matrix.mul_apply, Fin.sum_univ_two]
      · rw [Matrix.det_fin_two]; simp [matX_apply]
    refine ⟨(-I) • matX, I • matX, 1, 1, hA, hB, one_mem _, one_mem _, I, Or.inr rfl, ?_⟩
    have hstep : canonicalMatrix (Real.pi / 2, 0, 0) = I • pauliXX := by
      rw [canonicalMatrix_eq_magicQ_mul_magicDiag]
      have hd : magicDiag (Real.pi / 2, 0, 0) = I • Matrix.diagonal ![1, 1, -1, -1] := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [magicDiag, magicAngles, hpi2, hmpi2]
      rw [hd, Matrix.mul_smul, Matrix.smul_mul, ← star_magicQ_mul_pauliXX_mul_magicQ]
      simp only [← Matrix.mul_assoc, magicQ_mul_star_magicQ, one_mul]
      rw [Matrix.mul_assoc, magicQ_mul_star_magicQ, mul_one]
    have hk : kronFin2 ((-I) • matX) (I • matX) = pauliXX := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [kronFin2_apply, pauliXX_eq, matX_apply]
    have h11 : kronFin2 (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [kronFin2_apply]
    rw [hk, h11, mul_one, ← Matrix.smul_mul, ← hstep, canonicalMatrix_add]
    congr 1; ext <;> ring
  | shiftY x y z =>
    have hA : ((-I) • matY) ∈ specialUnitaryGroup (Fin 2) ℂ := by
      rw [mem_specialUnitaryGroup_iff]
      refine ⟨mem_unitaryGroup_iff.mpr ?_, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [matY_apply, Matrix.mul_apply]
      · rw [Matrix.det_fin_two]; simp [matY_apply]
    have hB : (I • matY) ∈ specialUnitaryGroup (Fin 2) ℂ := by
      rw [mem_specialUnitaryGroup_iff]
      refine ⟨mem_unitaryGroup_iff.mpr ?_, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [matY_apply, Matrix.mul_apply]
      · rw [Matrix.det_fin_two]; simp [matY_apply]
    refine ⟨(-I) • matY, I • matY, 1, 1, hA, hB, one_mem _, one_mem _, I, Or.inr rfl, ?_⟩
    have hstep : canonicalMatrix (0, Real.pi / 2, 0) = I • pauliYY := by
      rw [canonicalMatrix_eq_magicQ_mul_magicDiag]
      have hd : magicDiag (0, Real.pi / 2, 0) = I • Matrix.diagonal ![-1, 1, -1, 1] := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [magicDiag, magicAngles, hpi2, hmpi2]
      rw [hd, Matrix.mul_smul, Matrix.smul_mul, ← star_magicQ_mul_pauliYY_mul_magicQ]
      simp only [← Matrix.mul_assoc, magicQ_mul_star_magicQ, one_mul]
      rw [Matrix.mul_assoc, magicQ_mul_star_magicQ, mul_one]
    have hk : kronFin2 ((-I) • matY) (I • matY) = pauliYY := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [kronFin2_apply, pauliYY_eq, matY_apply]
    have h11 : kronFin2 (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [kronFin2_apply]
    rw [hk, h11, mul_one, ← Matrix.smul_mul, ← hstep, canonicalMatrix_add]
    congr 1; ext <;> ring
  | shiftZ x y z =>
    have hA : ((-I) • matZ) ∈ specialUnitaryGroup (Fin 2) ℂ := by
      rw [mem_specialUnitaryGroup_iff]
      refine ⟨mem_unitaryGroup_iff.mpr ?_, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [matZ_apply, Matrix.mul_apply]
      · rw [Matrix.det_fin_two]; simp [matZ_apply]
    have hB : (I • matZ) ∈ specialUnitaryGroup (Fin 2) ℂ := by
      rw [mem_specialUnitaryGroup_iff]
      refine ⟨mem_unitaryGroup_iff.mpr ?_, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [matZ_apply, Matrix.mul_apply]
      · rw [Matrix.det_fin_two]; simp [matZ_apply]
    refine ⟨(-I) • matZ, I • matZ, 1, 1, hA, hB, one_mem _, one_mem _, I, Or.inr rfl, ?_⟩
    have hstep : canonicalMatrix (0, 0, Real.pi / 2) = I • pauliZZ := by
      rw [canonicalMatrix_eq_magicQ_mul_magicDiag]
      have hd : magicDiag (0, 0, Real.pi / 2) = I • Matrix.diagonal ![1, -1, -1, 1] := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [magicDiag, magicAngles, hpi2, hmpi2]
      rw [hd, Matrix.mul_smul, Matrix.smul_mul, ← star_magicQ_mul_pauliZZ_mul_magicQ]
      simp only [← Matrix.mul_assoc, magicQ_mul_star_magicQ, one_mul]
      rw [Matrix.mul_assoc, magicQ_mul_star_magicQ, mul_one]
    have hk : kronFin2 ((-I) • matZ) (I • matZ) = pauliZZ := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [kronFin2_apply, pauliZZ_eq, matZ_apply]
    have h11 : kronFin2 (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [kronFin2_apply]
    rw [hk, h11, mul_one, ← Matrix.smul_mul, ← hstep, canonicalMatrix_add]
    congr 1; ext <;> ring
  | negXY x y z =>
    refine fromPerm (Equiv.swap (0 : Fin 4) 3 * Equiv.swap 1 2) fun j => ?_
    fin_cases j <;> simp [magicAngles, Equiv.swap_apply_def] <;> ring
  | negXZ x y z =>
    refine fromPerm (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3) fun j => ?_
    fin_cases j <;> simp [magicAngles, Equiv.swap_apply_def] <;> ring
  | negYZ x y z =>
    refine fromPerm (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3) fun j => ?_
    fin_cases j <;> simp [magicAngles, Equiv.swap_apply_def] <;> ring
  | swapXY x y z =>
    refine fromPerm (Equiv.swap (0 : Fin 4) 3) fun j => ?_
    fin_cases j <;> simp [magicAngles, Equiv.swap_apply_def] <;> ring
  | swapXZ x y z =>
    refine fromPerm (Equiv.swap (1 : Fin 4) 3) fun j => ?_
    fin_cases j <;> simp [magicAngles, Equiv.swap_apply_def] <;> ring
  | swapYZ x y z =>
    refine fromPerm (Equiv.swap (0 : Fin 4) 1) fun j => ?_
    fin_cases j <;> simp [magicAngles, Equiv.swap_apply_def] <;> ring

/-- `SU(2)`-level local equivalence induced by Weyl-chamber equivalence `WeylEquiv`. -/
theorem su2_locallyEquiv_of_weylEquiv {k₁ k₂ : ℝ × ℝ × ℝ} (h : WeylEquiv k₁ k₂) :
    ∃ A₀ A₁ B₀ B₁ : Matrix (Fin 2) (Fin 2) ℂ,
      A₀ ∈ specialUnitaryGroup (Fin 2) ℂ ∧ A₁ ∈ specialUnitaryGroup (Fin 2) ℂ ∧
      B₀ ∈ specialUnitaryGroup (Fin 2) ℂ ∧ B₁ ∈ specialUnitaryGroup (Fin 2) ℂ ∧
      ∃ g : ℂ, (g = 1 ∨ g = I) ∧
        canonicalMatrix k₂ = g • (kronFin2 A₀ A₁ * canonicalMatrix k₁ * kronFin2 B₀ B₁) := by
  rw [weylEquiv_iff] at h
  induction h with
  | rel _ _ hstep => exact locallyEquiv_of_weylEquivStep hstep
  | refl _ =>
    refine ⟨1, 1, 1, 1, one_mem _, one_mem _, one_mem _, one_mem _, 1, Or.inl rfl, ?_⟩
    have h11 : kronFin2 (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [kronFin2_apply]
    simp [h11]
  | symm a b _ ih =>
    rcases ih with ⟨A₀, A₁, B₀, B₁, hA₀, hA₁, hB₀, hB₁, g, hg, heq⟩
    have star_su {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ∈ specialUnitaryGroup (Fin 2) ℂ) :
        star X ∈ specialUnitaryGroup (Fin 2) ℂ := by
      rw [mem_specialUnitaryGroup_iff] at hX ⊢
      refine ⟨Unitary.star_mem hX.1, ?_⟩
      rw [star_eq_conjTranspose, Matrix.det_conjTranspose, hX.2, star_one]
    have hA₀' := star_su hA₀
    have hA₁' := star_su hA₁
    have hB₀' := star_su hB₀
    have hB₁' := star_su hB₁
    have hAA : kronFin2 (star A₀) (star A₁) * kronFin2 A₀ A₁ = 1 := by
      rw [kronFin2_mul, mem_unitaryGroup_iff'.mp (specialUnitaryGroup_le_unitaryGroup hA₀),
        mem_unitaryGroup_iff'.mp (specialUnitaryGroup_le_unitaryGroup hA₁)]
      ext i j; fin_cases i <;> fin_cases j <;> simp [kronFin2_apply]
    have hBB : kronFin2 B₀ B₁ * kronFin2 (star B₀) (star B₁) = 1 := by
      rw [kronFin2_mul, mem_unitaryGroup_iff.mp (specialUnitaryGroup_le_unitaryGroup hB₀),
        mem_unitaryGroup_iff.mp (specialUnitaryGroup_le_unitaryGroup hB₁)]
      ext i j; fin_cases i <;> fin_cases j <;> simp [kronFin2_apply]
    rcases hg with rfl | rfl
    · refine ⟨star A₀, star A₁, star B₀, star B₁, hA₀', hA₁', hB₀', hB₁', 1, Or.inl rfl, ?_⟩
      rw [heq, one_smul, one_smul]
      calc
        canonicalMatrix a = 1 * canonicalMatrix a * 1 := by simp
        _ = (kronFin2 (star A₀) (star A₁) * kronFin2 A₀ A₁) * canonicalMatrix a *
              (kronFin2 B₀ B₁ * kronFin2 (star B₀) (star B₁)) := by rw [hAA, hBB]
        _ = kronFin2 (star A₀) (star A₁) *
              (kronFin2 A₀ A₁ * canonicalMatrix a * kronFin2 B₀ B₁) *
              kronFin2 (star B₀) (star B₁) := by simp only [Matrix.mul_assoc]
    · have hnegA₀ : (-star A₀) ∈ specialUnitaryGroup (Fin 2) ℂ := by
        rw [mem_specialUnitaryGroup_iff] at hA₀' ⊢
        refine ⟨mem_unitaryGroup_iff.mpr ?_, ?_⟩
        · rw [star_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
          exact mem_unitaryGroup_iff.mp hA₀'.1
        · rw [Matrix.det_neg, Fintype.card_fin]; simp [hA₀'.2]
      refine ⟨-star A₀, star A₁, star B₀, star B₁, hnegA₀, hA₁', hB₀', hB₁', I, Or.inr rfl, ?_⟩
      have hnegK : kronFin2 (-star A₀) (star A₁) = -(kronFin2 (star A₀) (star A₁)) := by
        ext i j; simp [kronFin2_apply]
      rw [heq, hnegK, Matrix.neg_mul, Matrix.mul_smul, Matrix.neg_mul, Matrix.smul_mul,
        smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
      calc
        canonicalMatrix a = 1 * canonicalMatrix a * 1 := by simp
        _ = (kronFin2 (star A₀) (star A₁) * kronFin2 A₀ A₁) * canonicalMatrix a *
              (kronFin2 B₀ B₁ * kronFin2 (star B₀) (star B₁)) := by rw [hAA, hBB]
        _ = kronFin2 (star A₀) (star A₁) *
              (kronFin2 A₀ A₁ * canonicalMatrix a * kronFin2 B₀ B₁) *
              kronFin2 (star B₀) (star B₁) := by simp only [Matrix.mul_assoc]
  | trans a b c _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨A₀, A₁, B₀, B₁, hA₀, hA₁, hB₀, hB₁, g₁, hg₁, heq₁⟩
    rcases ih₂ with ⟨C₀, C₁, D₀, D₁, hC₀, hC₁, hD₀, hD₁, g₂, hg₂, heq₂⟩
    have hmul : kronFin2 C₀ C₁ * (kronFin2 A₀ A₁ * canonicalMatrix a * kronFin2 B₀ B₁) *
        kronFin2 D₀ D₁ =
        kronFin2 (C₀ * A₀) (C₁ * A₁) * canonicalMatrix a * kronFin2 (B₀ * D₀) (B₁ * D₁) := by
      rw [← kronFin2_mul, ← kronFin2_mul]
      simp only [Matrix.mul_assoc]
    rcases hg₁ with rfl | rfl <;> rcases hg₂ with rfl | rfl
    · refine ⟨C₀ * A₀, C₁ * A₁, B₀ * D₀, B₁ * D₁, mul_mem hC₀ hA₀, mul_mem hC₁ hA₁,
        mul_mem hB₀ hD₀, mul_mem hB₁ hD₁, 1, Or.inl rfl, ?_⟩
      rw [heq₂, heq₁, one_smul, one_smul, one_smul, hmul]
    · refine ⟨C₀ * A₀, C₁ * A₁, B₀ * D₀, B₁ * D₁, mul_mem hC₀ hA₀, mul_mem hC₁ hA₁,
        mul_mem hB₀ hD₀, mul_mem hB₁ hD₁, I, Or.inr rfl, ?_⟩
      rw [heq₂, heq₁, one_smul, hmul]
    · refine ⟨C₀ * A₀, C₁ * A₁, B₀ * D₀, B₁ * D₁, mul_mem hC₀ hA₀, mul_mem hC₁ hA₁,
        mul_mem hB₀ hD₀, mul_mem hB₁ hD₁, I, Or.inr rfl, ?_⟩
      rw [heq₂, heq₁, one_smul, Matrix.mul_smul, Matrix.smul_mul, hmul]
    · have hnegCA : (-(C₀ * A₀)) ∈ specialUnitaryGroup (Fin 2) ℂ := by
        have h := mul_mem hC₀ hA₀
        rw [mem_specialUnitaryGroup_iff] at h ⊢
        refine ⟨mem_unitaryGroup_iff.mpr ?_, ?_⟩
        · rw [star_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
          exact mem_unitaryGroup_iff.mp h.1
        · rw [Matrix.det_neg, Fintype.card_fin]; simp [h.2]
      refine ⟨-(C₀ * A₀), C₁ * A₁, B₀ * D₀, B₁ * D₁, hnegCA, mul_mem hC₁ hA₁,
        mul_mem hB₀ hD₀, mul_mem hB₁ hD₁, 1, Or.inl rfl, ?_⟩
      have hnegK : kronFin2 (-(C₀ * A₀)) (C₁ * A₁) = -(kronFin2 (C₀ * A₀) (C₁ * A₁)) := by
        ext i j; simp [kronFin2_apply]
      rw [heq₂, heq₁, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Complex.I_mul_I,
        neg_one_smul, one_smul, hnegK, Matrix.neg_mul, Matrix.neg_mul, hmul]

/-- **Property 1 (`main.tex:311-327`)**: Weyl-equivalent interaction vectors yield locally
equivalent canonical gates. -/
theorem property_1_locallyEquiv_of_weylEquiv {k₁ k₂ : ℝ × ℝ × ℝ} (h : WeylEquiv k₁ k₂) :
    LocallyEquiv (canonicalGate k₂) (canonicalGate k₁) := by
  rw [locallyEquiv_iff]
  obtain ⟨A₀, A₁, B₀, B₁, hA₀, hA₁, hB₀, hB₁, g, hg, heq⟩ := su2_locallyEquiv_of_weylEquiv h
  have hgU : g • A₀ ∈ unitaryGroup (Fin 2) ℂ := by
    rcases hg with rfl | rfl
    · simpa using specialUnitaryGroup_le_unitaryGroup hA₀
    · rw [mem_unitaryGroup_iff, star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Complex.star_def, Complex.conj_I, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
      exact mem_unitaryGroup_iff.mp (specialUnitaryGroup_le_unitaryGroup hA₀)
  refine ⟨gate1OfFin2 (g • A₀) hgU, gate1OfFin2 A₁ (specialUnitaryGroup_le_unitaryGroup hA₁),
    gate1OfFin2 B₀ (specialUnitaryGroup_le_unitaryGroup hB₀),
    gate1OfFin2 B₁ (specialUnitaryGroup_le_unitaryGroup hB₁), ?_⟩
  apply gate2EquivUnitaryFin4.injective
  apply Subtype.ext
  rw [map_mul, map_mul, Submonoid.coe_mul, Submonoid.coe_mul,
    gate2EquivUnitaryFin4_kroneckerGate, gate2EquivUnitaryFin4_kroneckerGate,
    canonicalGate, canonicalGate, gate2EquivUnitaryFin4_gate2OfFin4,
    gate2EquivUnitaryFin4_gate2OfFin4]
  simp only [gate1EquivUnitaryFin2_gate1OfFin2]
  have hsmul : kronFin2 (g • A₀) A₁ = g • kronFin2 A₀ A₁ := by
    ext i j; simp [kronFin2_apply, mul_assoc]
  rw [hsmul, Matrix.smul_mul, Matrix.smul_mul, heq]

/-- Every real coordinate can be shifted by integer multiples of `π/2` into `(-π/4, π/4]`. -/
theorem exists_shift_Ioc (t : ℝ) :
    ∃ n : ℤ, -(Real.pi / 4) < t + n * (Real.pi / 2) ∧ t + n * (Real.pi / 2) ≤ Real.pi / 4 := by
  have hp : 0 < Real.pi / 2 := by positivity
  let n : ℤ := -⌈(t - Real.pi / 4) / (Real.pi / 2)⌉
  refine ⟨n, ?_, ?_⟩
  · have hgt : (⌈(t - Real.pi / 4) / (Real.pi / 2)⌉ : ℝ) - 1 <
        (t - Real.pi / 4) / (Real.pi / 2) := by
      linarith [Int.ceil_lt_add_one ((t - Real.pi / 4) / (Real.pi / 2))]
    have h1 : ((⌈(t - Real.pi / 4) / (Real.pi / 2)⌉ : ℝ) - 1) * (Real.pi / 2) <
        t - Real.pi / 4 := (lt_div_iff₀ hp).mp hgt
    simp only [n, Int.cast_neg]
    linarith
  · have hle : (t - Real.pi / 4) / (Real.pi / 2) ≤ ⌈(t - Real.pi / 4) / (Real.pi / 2)⌉ :=
      Int.le_ceil _
    have h1 : t - Real.pi / 4 ≤ (⌈(t - Real.pi / 4) / (Real.pi / 2)⌉ : ℝ) * (Real.pi / 2) :=
      (div_le_iff₀ hp).mp hle
    simp only [n, Int.cast_neg]
    linarith

theorem weylEquiv_shiftX_zsmul (n : ℤ) (x y z : ℝ) :
    WeylEquiv (x, y, z) (x + n * (Real.pi / 2), y, z) := by
  rw [weylEquiv_iff]
  induction n using Int.induction_on with
  | zero => simp [Relation.EqvGen.refl]
  | succ k ih =>
    have hstep := Relation.EqvGen.rel _ _
      (WeylEquivStep.shiftX (x + k * (Real.pi / 2)) y z)
    have heq : x + (k : ℝ) * (Real.pi / 2) + Real.pi / 2 =
        x + ((k + 1 : ℤ) : ℝ) * (Real.pi / 2) := by push_cast; ring
    rw [heq] at hstep
    exact Relation.EqvGen.trans _ _ _ ih hstep
  | pred k ih =>
    have hstep := Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
      (WeylEquivStep.shiftX (x + ((-k - 1 : ℤ) : ℝ) * (Real.pi / 2)) y z))
    have heq : x + ((-k - 1 : ℤ) : ℝ) * (Real.pi / 2) + Real.pi / 2 =
        x + ((-k : ℤ) : ℝ) * (Real.pi / 2) := by push_cast; ring
    rw [heq] at hstep
    exact Relation.EqvGen.trans _ _ _ ih hstep

theorem weylEquiv_shiftY_zsmul (n : ℤ) (x y z : ℝ) :
    WeylEquiv (x, y, z) (x, y + n * (Real.pi / 2), z) := by
  rw [weylEquiv_iff]
  exact Relation.EqvGen.trans _ (y, x, z) _
    (Relation.EqvGen.rel _ _ (WeylEquivStep.swapXY x y z))
    (Relation.EqvGen.trans _ (y + n * (Real.pi / 2), x, z) _
      ((weylEquiv_iff _ _).mp (weylEquiv_shiftX_zsmul n y x z))
      (Relation.EqvGen.rel _ _ (WeylEquivStep.swapXY _ x z)))

theorem weylEquiv_shiftZ_zsmul (n : ℤ) (x y z : ℝ) :
    WeylEquiv (x, y, z) (x, y, z + n * (Real.pi / 2)) := by
  rw [weylEquiv_iff]
  exact Relation.EqvGen.trans _ (z, y, x) _
    (Relation.EqvGen.rel _ _ (WeylEquivStep.swapXZ x y z))
    (Relation.EqvGen.trans _ (z + n * (Real.pi / 2), y, x) _
      ((weylEquiv_iff _ _).mp (weylEquiv_shiftX_zsmul n z y x))
      (Relation.EqvGen.rel _ _ (WeylEquivStep.swapXZ _ y x)))

/-- Every vector in `ℝ³` is Weyl-equivalent to a point in the Weyl chamber `W`
(`main.tex:328-333`). -/
theorem exists_weylChamber_weylEquiv (k : ℝ × ℝ × ℝ) :
    ∃ k' ∈ WeylChamber, WeylEquiv k k' := by
  rcases k with ⟨x, y, z⟩
  obtain ⟨nx, hxl, hxu⟩ := exists_shift_Ioc x
  obtain ⟨ny, hyl, hyu⟩ := exists_shift_Ioc y
  obtain ⟨nz, hzl, hzu⟩ := exists_shift_Ioc z
  let x₁ := x + nx * (Real.pi / 2)
  let y₁ := y + ny * (Real.pi / 2)
  let z₁ := z + nz * (Real.pi / 2)
  have h1 : Relation.EqvGen WeylEquivStep (x, y, z) (x₁, y₁, z₁) :=
    Relation.EqvGen.trans _ _ _ ((weylEquiv_iff _ _).mp (weylEquiv_shiftX_zsmul nx x y z))
      (Relation.EqvGen.trans _ _ _ ((weylEquiv_iff _ _).mp (weylEquiv_shiftY_zsmul ny x₁ y z))
        ((weylEquiv_iff _ _).mp (weylEquiv_shiftZ_zsmul nz x₁ y₁ z)))
  have hsort : ∃ a b c : ℝ, |a| ≤ Real.pi / 4 ∧ |b| ≤ |a| ∧ |c| ≤ |b| ∧
      Relation.EqvGen WeylEquivStep (x₁, y₁, z₁) (a, b, c) := by
    have ha : |x₁| ≤ Real.pi / 4 := abs_le.mpr ⟨by dsimp only [x₁]; linarith, hxu⟩
    have hb : |y₁| ≤ Real.pi / 4 := abs_le.mpr ⟨by dsimp only [y₁]; linarith, hyu⟩
    have hc : |z₁| ≤ Real.pi / 4 := abs_le.mpr ⟨by dsimp only [z₁]; linarith, hzu⟩
    have step1 : ∃ a b c : ℝ, |b| ≤ |a| ∧ |a| ≤ Real.pi / 4 ∧ |b| ≤ Real.pi / 4 ∧
        |c| ≤ Real.pi / 4 ∧ Relation.EqvGen WeylEquivStep (x₁, y₁, z₁) (a, b, c) := by
      by_cases hxy : |y₁| ≤ |x₁|
      · exact ⟨x₁, y₁, z₁, hxy, ha, hb, hc, Relation.EqvGen.refl _⟩
      · exact ⟨y₁, x₁, z₁, le_of_not_ge hxy, hb, ha, hc,
          Relation.EqvGen.rel _ _ (WeylEquivStep.swapXY x₁ y₁ z₁)⟩
    rcases step1 with ⟨a₁, b₁, c₁, hab₁, ha₁, hb₁, hc₁, hw1⟩
    by_cases hbc : |c₁| ≤ |b₁|
    · exact ⟨a₁, b₁, c₁, ha₁, hab₁, hbc, hw1⟩
    · by_cases hac : |c₁| ≤ |a₁|
      · exact ⟨a₁, c₁, b₁, ha₁, hac, le_of_not_ge hbc,
          Relation.EqvGen.trans _ _ _ hw1 (Relation.EqvGen.rel _ _ (WeylEquivStep.swapYZ _ _ _))⟩
      · exact ⟨c₁, a₁, b₁, hc₁, le_of_not_ge hac, hab₁,
          Relation.EqvGen.trans _ _ _ hw1
            (Relation.EqvGen.trans _ (a₁, c₁, b₁) _
              (Relation.EqvGen.rel _ _ (WeylEquivStep.swapYZ _ _ _))
              (Relation.EqvGen.rel _ _ (WeylEquivStep.swapXY _ _ _)))⟩
  rcases hsort with ⟨a, b, c, ha, hab, hbc, h2⟩
  have hnonneg1 : ∃ a' b' c' : ℝ, 0 ≤ a' ∧ a' ≤ Real.pi / 4 ∧ |b'| ≤ a' ∧ |c'| ≤ |b'| ∧
      Relation.EqvGen WeylEquivStep (a, b, c) (a', b', c') := by
    by_cases h0 : 0 ≤ a
    · refine ⟨a, b, c, h0, by rwa [abs_of_nonneg h0] at ha,
        by rwa [abs_of_nonneg h0] at hab, hbc, Relation.EqvGen.refl _⟩
    · have h0' : 0 ≤ -a := by linarith
      refine ⟨-a, b, -c, h0', by rwa [abs_of_neg (lt_of_not_ge h0)] at ha,
        by rwa [abs_of_neg (lt_of_not_ge h0)] at hab, by rwa [abs_neg],
        Relation.EqvGen.rel _ _ (WeylEquivStep.negXZ a b c)⟩
  rcases hnonneg1 with ⟨a₁, b₁, c₁, ha1, ha1u, hab1, hbc1, h3⟩
  have hnonneg2 : ∃ a' b' c' : ℝ, a' ≤ Real.pi / 4 ∧ b' ≤ a' ∧ |c'| ≤ b' ∧
      Relation.EqvGen WeylEquivStep (a₁, b₁, c₁) (a', b', c') := by
    by_cases h0 : 0 ≤ b₁
    · refine ⟨a₁, b₁, c₁, ha1u, by rwa [abs_of_nonneg h0] at hab1,
        by rwa [abs_of_nonneg h0] at hbc1, Relation.EqvGen.refl _⟩
    · refine ⟨a₁, -b₁, -c₁, ha1u, by rwa [abs_of_neg (lt_of_not_ge h0)] at hab1,
        by rw [abs_neg]; rwa [abs_of_neg (lt_of_not_ge h0)] at hbc1,
        Relation.EqvGen.rel _ _ (WeylEquivStep.negYZ a₁ b₁ c₁)⟩
  rcases hnonneg2 with ⟨a₂, b₂, c₂, ha2, hab2, hbc2, h4⟩
  have h14 : Relation.EqvGen WeylEquivStep (x, y, z) (a₂, b₂, c₂) :=
    Relation.EqvGen.trans _ _ _ h1
      (Relation.EqvGen.trans _ _ _ h2 (Relation.EqvGen.trans _ _ _ h3 h4))
  by_cases hbd : a₂ = Real.pi / 4 ∧ c₂ < 0
  · rcases hbd with ⟨rfl, hcneg⟩
    have h5 : Relation.EqvGen WeylEquivStep (Real.pi / 4, b₂, c₂) (Real.pi / 4, b₂, -c₂) := by
      have stepA := Relation.EqvGen.rel _ _ (WeylEquivStep.negXZ (Real.pi / 4) b₂ c₂)
      have stepB := Relation.EqvGen.rel _ _ (WeylEquivStep.shiftX (-(Real.pi / 4)) b₂ (-c₂))
      have heq : -(Real.pi / 4) + Real.pi / 2 = Real.pi / 4 := by ring
      rw [heq] at stepB
      exact Relation.EqvGen.trans _ _ _ stepA stepB
    refine ⟨(Real.pi / 4, b₂, -c₂),
      (mem_weylChamber_iff _).mpr ⟨le_rfl, hab2, by rwa [abs_neg], fun _ => by linarith⟩,
      (weylEquiv_iff _ _).mpr (Relation.EqvGen.trans _ _ _ h14 h5)⟩
  · refine ⟨(a₂, b₂, c₂), (mem_weylChamber_iff _).mpr ⟨ha2, hab2, hbc2, fun heq => ?_⟩,
      (weylEquiv_iff _ _).mpr h14⟩
    by_contra hlt
    exact hbd ⟨heq, lt_of_not_ge hlt⟩

attribute [nolint defsWithUnderscore] magicQ magicQUnitary magicAngles magicDiag canonicalGate

end Papers.arxiv_2412_14828
