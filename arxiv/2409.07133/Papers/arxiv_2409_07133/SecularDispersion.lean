module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. M. Lawrie, T. A. Starkey, G. Tanner, D.
   B. Moore, P. Savage, G. J. Chaplain, "Application of Quantum Graph Theory to Metamaterial
   Design: Negative Refraction of Acoustic Waveguide Modes", arXiv:2409.07133 (v1),
   https://arxiv.org/abs/2409.07133v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_07133.QuantumGraph
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Bloch Periodicity, Quantum Map, and Secular Dispersion Equations

This module formalizes the Bloch periodicity edge-matching conditions, the bond propagation
matrix `B(k, k_x, k_y)`, the unitary quantum map `U(k, k_x, k_y) = B(k, k_x, k_y) S`, the
exact `4 × 4` secular determinant `det(I - U) = 0`, the anisotropic dispersion relation, its
isotropic free-space specialization, and high-symmetry Irreducible Brillouin Zone (IBZ) values.

## Main declarations

* `Papers.arxiv_2409_07133.IsBlochEdgeMatched`: Bloch periodicity conditions relating edge
  wavefunctions across neighboring lattice vertices.
* `Papers.arxiv_2409_07133.blochBondMatrix`: the `4 × 4` bond propagation matrix `B(k, k_x, k_y)`.
* `Papers.arxiv_2409_07133.blochBondMatrix_mem_unitaryGroup`: unitarity of `B` for real
  parameters.
* `Papers.arxiv_2409_07133.quantumMap`: the quantum evolution map `U(k, k_x, k_y) = B S`.
* `Papers.arxiv_2409_07133.quantumMap_mem_unitaryGroup`: unitarity of `U` for real parameters.
* `Papers.arxiv_2409_07133.det_one_sub_quantumMap`: closed-form evaluation of
  `det(I - U(k, k_x, k_y))`.
* `Papers.arxiv_2409_07133.secular_eq_iff_anisotropic_dispersion`: equivalence of the secular
  equation `det(I - U) = 0` with
  `sin(k(ℓ_x + ℓ_y)) = sin(k ℓ_y) cos(k_x ℓ) + sin(k ℓ_x) cos(k_y ℓ)`.
* `Papers.arxiv_2409_07133.secular_eq_isotropic_iff`: specialization to `ℓ_x = ℓ_y = ℓ`
  yielding the free-space branch `2 cos(k ℓ) = cos(k_x ℓ) + cos(k_y ℓ)` and flat-band factor
  `sin(k ℓ) = 0`.

## Source correspondence

* `ArXiV_Version.tex` (`arXiv:2409.07133v1`), Section 2
  (`Quantum Graph Formulation`), equations `\label{Edge and Bloch Phase}` through
  `\label{Graph Free Space Dissipative Properties}`, and Figure 2 (`ClosedSystem.pdf`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_07133

open Complex Matrix

/-- Bloch periodicity and edge-matching conditions across neighboring vertices `(n ± 1, m)` and
`(n, m ± 1)` of the square lattice with horizontal period `ℓ` and edge lengths `ℓ_x, ℓ_y`. -/
structure IsBlochEdgeMatched (ℓ_x ℓ_y : ℝ) (k_x k_y ℓ : ℂ) (ψ : StarEdge → ℝ → ℂ) : Prop where
  left_match : ψ .left ℓ_x = Complex.exp (-Complex.I * k_x * ℓ) * ψ .right 0
  right_match : ψ .right ℓ_x = Complex.exp (Complex.I * k_x * ℓ) * ψ .left 0
  down_match : ψ .down ℓ_y = Complex.exp (-Complex.I * k_y * ℓ) * ψ .up 0
  up_match : ψ .up ℓ_y = Complex.exp (Complex.I * k_y * ℓ) * ψ .down 0

/-- Lattice translation law along `x`: `ψ_{n+1,m,e}(z) = exp(i k_x ℓ) ψ_{n,m,e}(z)`. -/
theorem blochWave_shift_x (k k_x k_y ℓ : ℂ) (n m : ℤ)
    (aOut aIn : StarEdge → ℂ) (e : StarEdge) (z : ℝ) :
    blochWave k k_x k_y ℓ (n + 1) m aOut aIn e z =
      Complex.exp (Complex.I * k_x * ℓ) * blochWave k k_x k_y ℓ n m aOut aIn e z := by
  simp only [blochWave_def, blochPhase_def, Int.cast_add, Int.cast_one, ← mul_assoc,
    ← Complex.exp_add]
  congr 2
  ring

/-- Lattice translation law along `y`: `ψ_{n,m+1,e}(z) = exp(i k_y ℓ) ψ_{n,m,e}(z)`. -/
theorem blochWave_shift_y (k k_x k_y ℓ : ℂ) (n m : ℤ)
    (aOut aIn : StarEdge → ℂ) (e : StarEdge) (z : ℝ) :
    blochWave k k_x k_y ℓ n (m + 1) aOut aIn e z =
      Complex.exp (Complex.I * k_y * ℓ) * blochWave k k_x k_y ℓ n m aOut aIn e z := by
  simp only [blochWave_def, blochPhase_def, Int.cast_add, Int.cast_one, ← mul_assoc,
    ← Complex.exp_add]
  congr 2
  ring

/-- The `4 × 4` Bloch bond-propagation matrix `B(k, k_x, k_y)` mapping outgoing wave amplitudes
`a^{out}` to incoming wave amplitudes `a^{in}` along the edges `(l, r, d, u)`. -/
noncomputable def blochBondMatrix (ℓ_x ℓ_y : ℝ) (k k_x k_y ℓ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun p q ↦
    if p = 0 ∧ q = 1 then Complex.exp (Complex.I * (k * ℓ_x - k_x * ℓ))
    else if p = 1 ∧ q = 0 then Complex.exp (Complex.I * (k * ℓ_x + k_x * ℓ))
    else if p = 2 ∧ q = 3 then Complex.exp (Complex.I * (k * ℓ_y - k_y * ℓ))
    else if p = 3 ∧ q = 2 then Complex.exp (Complex.I * (k * ℓ_y + k_y * ℓ))
    else 0

theorem blochBondMatrix_apply (ℓ_x ℓ_y : ℝ) (k k_x k_y ℓ : ℂ) (p q : Fin 4) :
    blochBondMatrix ℓ_x ℓ_y k k_x k_y ℓ p q =
      if p = 0 ∧ q = 1 then Complex.exp (Complex.I * (k * ℓ_x - k_x * ℓ))
      else if p = 1 ∧ q = 0 then Complex.exp (Complex.I * (k * ℓ_x + k_x * ℓ))
      else if p = 2 ∧ q = 3 then Complex.exp (Complex.I * (k * ℓ_y - k_y * ℓ))
      else if p = 3 ∧ q = 2 then Complex.exp (Complex.I * (k * ℓ_y + k_y * ℓ))
      else 0 := by rfl

/-- If the wave amplitudes satisfy `a^{in} = B(k, k_x, k_y) a^{out}`, then the Bloch plane wave
`ψ_{nm,e}` satisfies the Bloch edge-matching conditions across neighboring vertices. -/
theorem blochWave_isBlochEdgeMatched_of_bond (ℓ_x ℓ_y : ℝ) (k k_x k_y ℓ : ℂ) (n m : ℤ)
    (aOut aIn : StarEdge → ℂ)
    (hbond : ∀ p : Fin 4,
      aIn (starEdgeEquivFin4.symm p) =
        ((blochBondMatrix ℓ_x ℓ_y k k_x k_y ℓ).mulVec
          (fun q ↦ aOut (starEdgeEquivFin4.symm q))) p) :
    IsBlochEdgeMatched ℓ_x ℓ_y k_x k_y ℓ (blochWave k k_x k_y ℓ n m aOut aIn) := by
  have h0 := hbond 0
  have h1 := hbond 1
  have h2 := hbond 2
  have h3 := hbond 3
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, blochBondMatrix_apply,
    starEdgeEquivFin4_symm_zero, starEdgeEquivFin4_symm_one, starEdgeEquivFin4_symm_two,
    starEdgeEquivFin4_symm_three, Fin.reduceEq, false_and, true_and, ↓reduceIte, zero_mul,
    add_zero, zero_add] at h0 h1 h2 h3
  have hex1 : Complex.exp (Complex.I * (k * ℓ_x - k_x * ℓ)) * Complex.exp (-Complex.I * k * ℓ_x) =
      Complex.exp (-Complex.I * k_x * ℓ) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hex2 : Complex.exp (Complex.I * (k * ℓ_x + k_x * ℓ)) * Complex.exp (-Complex.I * k * ℓ_x) =
      Complex.exp (Complex.I * k_x * ℓ) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hex3 : Complex.exp (-Complex.I * k_x * ℓ) * Complex.exp (Complex.I * (k * ℓ_x + k_x * ℓ)) =
      Complex.exp (Complex.I * k * ℓ_x) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hex4 : Complex.exp (Complex.I * k_x * ℓ) * Complex.exp (Complex.I * (k * ℓ_x - k_x * ℓ)) =
      Complex.exp (Complex.I * k * ℓ_x) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hey1 : Complex.exp (Complex.I * (k * ℓ_y - k_y * ℓ)) * Complex.exp (-Complex.I * k * ℓ_y) =
      Complex.exp (-Complex.I * k_y * ℓ) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hey2 : Complex.exp (Complex.I * (k * ℓ_y + k_y * ℓ)) * Complex.exp (-Complex.I * k * ℓ_y) =
      Complex.exp (Complex.I * k_y * ℓ) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hey3 : Complex.exp (-Complex.I * k_y * ℓ) * Complex.exp (Complex.I * (k * ℓ_y + k_y * ℓ)) =
      Complex.exp (Complex.I * k * ℓ_y) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hey4 : Complex.exp (Complex.I * k_y * ℓ) * Complex.exp (Complex.I * (k * ℓ_y - k_y * ℓ)) =
      Complex.exp (Complex.I * k * ℓ_y) := by
    rw [← Complex.exp_add]; congr 1; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [blochWave_def, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, h0, h1]
    rw [mul_left_comm (Complex.exp (-Complex.I * k_x * ℓ))]
    apply congr_arg (blochPhase k_x k_y ℓ n m * ·)
    rw [mul_add, ← mul_assoc, hex3, mul_assoc (Complex.exp (Complex.I * (k * ℓ_x - k_x * ℓ))),
      mul_comm (aOut .right), ← mul_assoc, hex1]
    ring
  · simp only [blochWave_def, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, h0, h1]
    rw [mul_left_comm (Complex.exp (Complex.I * k_x * ℓ))]
    apply congr_arg (blochPhase k_x k_y ℓ n m * ·)
    rw [mul_add (Complex.exp (Complex.I * k_x * ℓ)),
      ← mul_assoc (Complex.exp (Complex.I * k_x * ℓ)), hex4,
      mul_assoc (Complex.exp _), mul_comm (aOut .left), ← mul_assoc, hex2]
    ring
  · simp only [blochWave_def, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, h2, h3]
    rw [mul_left_comm (Complex.exp (-Complex.I * k_y * ℓ))]
    apply congr_arg (blochPhase k_x k_y ℓ n m * ·)
    rw [mul_add, ← mul_assoc, hey3, mul_assoc (Complex.exp (Complex.I * (k * ℓ_y - k_y * ℓ))),
      mul_comm (aOut .up), ← mul_assoc, hey1]
    ring
  · simp only [blochWave_def, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, h2, h3]
    rw [mul_left_comm (Complex.exp (Complex.I * k_y * ℓ))]
    apply congr_arg (blochPhase k_x k_y ℓ n m * ·)
    rw [mul_add (Complex.exp (Complex.I * k_y * ℓ)),
      ← mul_assoc (Complex.exp (Complex.I * k_y * ℓ)), hey4,
      mul_assoc (Complex.exp _), mul_comm (aOut .down), ← mul_assoc, hey2]
    ring

private lemma exp_sub_inv_ne_zero_of_sin_ne_zero {z : ℂ} (hs : Complex.sin z ≠ 0) :
    Complex.exp (Complex.I * z) - (Complex.exp (Complex.I * z))⁻¹ ≠ 0 := by
  rw [Complex.sin] at hs
  intro h
  apply hs
  have h1 : Complex.exp (Complex.I * z) = Complex.exp (-(Complex.I * z)) := by
    rw [Complex.exp_neg]
    exact sub_eq_zero.mp h
  have h2 : (-z) * Complex.I = -(Complex.I * z) := by ring
  have h3 : z * Complex.I = Complex.I * z := by ring
  rw [h2, h3, ← h1]
  ring

private lemma bond_pair_of_match {aOL aIL aOR aIR E K : ℂ} (hE0 : E ≠ 0) (hK0 : K ≠ 0)
    (hsin : E - E⁻¹ ≠ 0)
    (hL : aOL * E + aIL * E⁻¹ = K⁻¹ * (aOR + aIR))
    (hR : aOR * E + aIR * E⁻¹ = K * (aOL + aIL)) :
    aIL = E * K⁻¹ * aOR ∧ aIR = E * K * aOL := by
  have hL' : K * E ^ 2 * aOL + K * aIL = E * aOR + E * aIR := by
    calc
      K * E ^ 2 * aOL + K * aIL = E * K * (aOL * E + aIL * E⁻¹) := by
        field_simp [hE0]
      _ = E * K * (K⁻¹ * (aOR + aIR)) := by rw [hL]
      _ = E * aOR + E * aIR := by
        field_simp [hK0]
  have hR' : E ^ 2 * aOR + aIR = K * E * aOL + K * E * aIL := by
    calc
      E ^ 2 * aOR + aIR = E * (aOR * E + aIR * E⁻¹) := by
        field_simp [hE0]
      _ = E * (K * (aOL + aIL)) := by rw [hR]
      _ = K * E * aOL + K * E * aIL := by ring
  have hc1 : K * (E ^ 2 - 1) * (aIL - E * K⁻¹ * aOR) = 0 := by
    calc
      K * (E ^ 2 - 1) * (aIL - E * K⁻¹ * aOR) =
          E * ((K * E * aOL + K * E * aIL) - (E ^ 2 * aOR + aIR)) -
            ((K * E ^ 2 * aOL + K * aIL) - (E * aOR + E * aIR)) := by
        field_simp [hK0]
        ring
      _ = 0 := by rw [hL', hR']; ring
  have hne : E ^ 2 - 1 ≠ 0 := by
    intro h
    apply hsin
    have heq : E = E⁻¹ := by
      field_simp [hE0]
      linear_combination h
    exact sub_eq_zero.mpr heq
  have haIL : aIL = E * K⁻¹ * aOR :=
    sub_eq_zero.mp ((mul_eq_zero.mp hc1).resolve_left (mul_ne_zero hK0 hne))
  have haIR : aIR = E * K * aOL := by
    have hsum : aOL * E + (E * K⁻¹ * aOR) * E⁻¹ = K⁻¹ * (aOR + aIR) := by
      rwa [← haIL]
    have hmul : K * E * aOL + aOR = aOR + aIR := by
      calc
        K * E * aOL + aOR = K * (aOL * E + (E * K⁻¹ * aOR) * E⁻¹) := by
          field_simp [hE0, hK0]
        _ = K * (K⁻¹ * (aOR + aIR)) := by rw [hsum]
        _ = aOR + aIR := by
          field_simp [hK0]
    linear_combination -hmul
  exact ⟨haIL, haIR⟩

/-- Under the non-resonance edge condition `sin(k ℓ_x) ≠ 0` and `sin(k ℓ_y) ≠ 0`, a Bloch
plane-wave solution `ψ_{nm,e}` satisfies the Bloch edge-matching conditions across neighboring
vertices if and only if `a^{in} = B(k, k_x, k_y) a^{out}`. -/
theorem blochWave_isBlochEdgeMatched_iff {ℓ_x ℓ_y : ℝ} {k k_x k_y ℓ : ℂ}
    (hsx : Complex.sin (k * ℓ_x) ≠ 0) (hsy : Complex.sin (k * ℓ_y) ≠ 0) (n m : ℤ)
    (aOut aIn : StarEdge → ℂ) :
    IsBlochEdgeMatched ℓ_x ℓ_y k_x k_y ℓ (blochWave k k_x k_y ℓ n m aOut aIn) ↔
      ∀ p : Fin 4,
        aIn (starEdgeEquivFin4.symm p) =
          ((blochBondMatrix ℓ_x ℓ_y k k_x k_y ℓ).mulVec
            (fun q ↦ aOut (starEdgeEquivFin4.symm q))) p := by
  constructor
  · rintro ⟨hL, hR, hD, hU⟩
    have hphase : blochPhase k_x k_y ℓ n m ≠ 0 := blochPhase_ne_zero k_x k_y ℓ n m
    simp only [blochWave_def, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      mul_one] at hL hR hD hU
    rw [mul_left_comm (Complex.exp (-Complex.I * k_x * ℓ))] at hL
    rw [mul_left_comm (Complex.exp (Complex.I * k_x * ℓ))] at hR
    rw [mul_left_comm (Complex.exp (-Complex.I * k_y * ℓ))] at hD
    rw [mul_left_comm (Complex.exp (Complex.I * k_y * ℓ))] at hU
    have hL' := mul_left_cancel₀ hphase hL
    have hR' := mul_left_cancel₀ hphase hR
    have hD' := mul_left_cancel₀ hphase hD
    have hU' := mul_left_cancel₀ hphase hU
    have hx_inv : Complex.exp (-Complex.I * k * ℓ_x) = (Complex.exp (Complex.I * k * ℓ_x))⁻¹ := by
      rw [← Complex.exp_neg]; congr 1; ring
    have hkx_inv : Complex.exp (-Complex.I * k_x * ℓ) = (Complex.exp (Complex.I * k_x * ℓ))⁻¹ := by
      rw [← Complex.exp_neg]; congr 1; ring
    have hy_inv : Complex.exp (-Complex.I * k * ℓ_y) = (Complex.exp (Complex.I * k * ℓ_y))⁻¹ := by
      rw [← Complex.exp_neg]; congr 1; ring
    have hky_inv : Complex.exp (-Complex.I * k_y * ℓ) = (Complex.exp (Complex.I * k_y * ℓ))⁻¹ := by
      rw [← Complex.exp_neg]; congr 1; ring
    rw [hx_inv, hkx_inv] at hL'
    rw [hx_inv] at hR'
    rw [hy_inv, hky_inv] at hD'
    rw [hy_inv] at hU'
    have hpx := bond_pair_of_match (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
      (by simpa [mul_assoc] using exp_sub_inv_ne_zero_of_sin_ne_zero hsx) hL' hR'
    have hpy := bond_pair_of_match (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
      (by simpa [mul_assoc] using exp_sub_inv_ne_zero_of_sin_ne_zero hsy) hD' hU'
    have hx_eq1 : Complex.exp (Complex.I * k * ℓ_x) * (Complex.exp (Complex.I * k_x * ℓ))⁻¹ =
        Complex.exp (Complex.I * (k * ℓ_x - k_x * ℓ)) := by
      rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; ring
    have hx_eq2 : Complex.exp (Complex.I * k * ℓ_x) * Complex.exp (Complex.I * k_x * ℓ) =
        Complex.exp (Complex.I * (k * ℓ_x + k_x * ℓ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hy_eq1 : Complex.exp (Complex.I * k * ℓ_y) * (Complex.exp (Complex.I * k_y * ℓ))⁻¹ =
        Complex.exp (Complex.I * (k * ℓ_y - k_y * ℓ)) := by
      rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; ring
    have hy_eq2 : Complex.exp (Complex.I * k * ℓ_y) * Complex.exp (Complex.I * k_y * ℓ) =
        Complex.exp (Complex.I * (k * ℓ_y + k_y * ℓ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hx_eq1, hx_eq2] at hpx
    rw [hy_eq1, hy_eq2] at hpy
    intro p
    fin_cases p <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, blochBondMatrix_apply,
        starEdgeEquivFin4_symm_zero, starEdgeEquivFin4_symm_one, starEdgeEquivFin4_symm_two,
        starEdgeEquivFin4_symm_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
        false_and, true_and, ↓reduceIte, zero_mul, add_zero, zero_add]
    · exact hpx.1
    · exact hpx.2
    · exact hpy.1
    · exact hpy.2
  · exact blochWave_isBlochEdgeMatched_of_bond ℓ_x ℓ_y k k_x k_y ℓ n m aOut aIn

private lemma star_exp_I_real (θ : ℝ) :
    star (Complex.exp (Complex.I * (θ : ℂ))) = Complex.exp (-Complex.I * (θ : ℂ)) := by
  rw [RCLike.star_def, ← Complex.exp_conj]
  simp

/-- For real wavenumber `k`, Bloch wavevector `(k_x, k_y)`, and geometric lengths `ℓ_x, ℓ_y, ℓ`,
the bond-propagation matrix `B(k, k_x, k_y)` belongs to the unitary group `U(4)`. -/
theorem blochBondMatrix_mem_unitaryGroup (ℓ_x ℓ_y k k_x k_y ℓ : ℝ) :
    blochBondMatrix ℓ_x ℓ_y k k_x k_y ℓ ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext p q
  simp only [Matrix.mul_apply, star_eq_conjTranspose, Matrix.conjTranspose_apply,
    blochBondMatrix_apply, Matrix.one_apply, Fin.sum_univ_four]
  have he1 : Complex.exp (Complex.I * ((k : ℂ) * ℓ_x - k_x * ℓ)) =
      Complex.exp (Complex.I * ((k * ℓ_x - k_x * ℓ : ℝ) : ℂ)) := by
    push_cast
    rfl
  have he2 : Complex.exp (Complex.I * ((k : ℂ) * ℓ_x + k_x * ℓ)) =
      Complex.exp (Complex.I * ((k * ℓ_x + k_x * ℓ : ℝ) : ℂ)) := by
    push_cast
    rfl
  have he3 : Complex.exp (Complex.I * ((k : ℂ) * ℓ_y - k_y * ℓ)) =
      Complex.exp (Complex.I * ((k * ℓ_y - k_y * ℓ : ℝ) : ℂ)) := by
    push_cast
    rfl
  have he4 : Complex.exp (Complex.I * ((k : ℂ) * ℓ_y + k_y * ℓ)) =
      Complex.exp (Complex.I * ((k * ℓ_y + k_y * ℓ : ℝ) : ℂ)) := by
    push_cast
    rfl
  fin_cases p <;> fin_cases q <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, and_self, and_true,
      and_false, ↓reduceIte, star_zero, mul_zero, zero_mul, add_zero, zero_add]
  · rw [he1, star_exp_I_real, ← Complex.exp_add]
    simp
  · rw [he2, star_exp_I_real, ← Complex.exp_add]
    simp
  · rw [he3, star_exp_I_real, ← Complex.exp_add]
    simp
  · rw [he4, star_exp_I_real, ← Complex.exp_add]
    simp

/-- The quantum map `U(k, k_x, k_y) = B(k, k_x, k_y) S` governing stationary Bloch states on
the periodic square quantum graph. -/
noncomputable def quantumMap (ℓ_x ℓ_y : ℝ) (k k_x k_y ℓ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  blochBondMatrix ℓ_x ℓ_y k k_x k_y ℓ * kirchhoffScatteringMatrix

theorem quantumMap_def (ℓ_x ℓ_y : ℝ) (k k_x k_y ℓ : ℂ) :
    quantumMap ℓ_x ℓ_y k k_x k_y ℓ =
      blochBondMatrix ℓ_x ℓ_y k k_x k_y ℓ * kirchhoffScatteringMatrix := by rfl

/-- For real wavenumber `k`, Bloch wavevector `(k_x, k_y)`, and lengths `ℓ_x, ℓ_y, ℓ`,
the quantum map `U(k, k_x, k_y)` belongs to the unitary group `U(4)`. -/
theorem quantumMap_mem_unitaryGroup (ℓ_x ℓ_y k k_x k_y ℓ : ℝ) :
    quantumMap ℓ_x ℓ_y k k_x k_y ℓ ∈ Matrix.unitaryGroup (Fin 4) ℂ :=
  Submonoid.mul_mem _ (blochBondMatrix_mem_unitaryGroup ℓ_x ℓ_y k k_x k_y ℓ)
    kirchhoffScatteringMatrix_mem_unitaryGroup

/-- A nontrivial incoming wave amplitude vector `a^{in} ≠ 0` satisfies the eigenvalue equation
`(I - U(k, k_x, k_y)) a^{in} = 0` if and only if the secular determinant vanishes:
`det(I - U(k, k_x, k_y)) = 0`. -/
theorem eigen_condition_iff_det_eq_zero (ℓ_x ℓ_y : ℝ) (k k_x k_y ℓ : ℂ) :
    (∃ aIn : Fin 4 → ℂ, aIn ≠ 0 ∧ (1 - quantumMap ℓ_x ℓ_y k k_x k_y ℓ).mulVec aIn = 0) ↔
      (1 - quantumMap ℓ_x ℓ_y k k_x k_y ℓ).det = 0 :=
  Matrix.exists_mulVec_eq_zero_iff

/-- Forward derivation of the quantum-graph secular equation: any nontrivial Bloch plane-wave
eigenmode (`a^{in} ≠ 0`) with `k ≠ 0`, `sin(k ℓ_x) ≠ 0`, and `sin(k ℓ_y) ≠ 0` that satisfies
both the Kirchhoff–Neumann vertex boundary conditions and Bloch edge matching satisfies
`(I - U(k, k_x, k_y)) a^{in} = 0` and hence `det(I - U(k, k_x, k_y)) = 0`. -/
theorem eigenmode_secular_eq_of_boundary_conditions {ℓ_x ℓ_y : ℝ} {k k_x k_y ℓ : ℂ}
    (hk : k ≠ 0) (hsx : Complex.sin (k * ℓ_x) ≠ 0) (hsy : Complex.sin (k * ℓ_y) ≠ 0)
    (n m : ℤ) (aOut aIn : StarEdge → ℂ)
    (hnontriv : aIn ≠ 0)
    (hkn : IsKirchhoffNeumann (blochWave k k_x k_y ℓ n m aOut aIn))
    (hbloch : IsBlochEdgeMatched ℓ_x ℓ_y k_x k_y ℓ (blochWave k k_x k_y ℓ n m aOut aIn)) :
    (1 - quantumMap ℓ_x ℓ_y k k_x k_y ℓ).det = 0 := by
  have hscat := (blochWave_isKirchhoffNeumann_iff hk n m aOut aIn).mp hkn
  have hbond := (blochWave_isBlochEdgeMatched_iff hsx hsy n m aOut aIn).mp hbloch
  set vIn : Fin 4 → ℂ := fun q ↦ aIn (starEdgeEquivFin4.symm q)
  set vOut : Fin 4 → ℂ := fun q ↦ aOut (starEdgeEquivFin4.symm q)
  have hvOut : vOut = kirchhoffScatteringMatrix.mulVec vIn := funext hscat
  have hvIn : vIn = (blochBondMatrix ℓ_x ℓ_y k k_x k_y ℓ).mulVec vOut := funext hbond
  have heig : (1 - quantumMap ℓ_x ℓ_y k k_x k_y ℓ).mulVec vIn = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, quantumMap_def, ← Matrix.mulVec_mulVec, ← hvOut,
      ← hvIn, sub_self]
  have hvIn_ne : vIn ≠ 0 := by
    intro hv0
    apply hnontriv
    ext e
    have h := congrFun hv0 (starEdgeEquivFin4 e)
    simpa [vIn] using h
  exact (eigen_condition_iff_det_eq_zero ℓ_x ℓ_y k k_x k_y ℓ).mp ⟨vIn, hvIn_ne, heig⟩

private noncomputable def blockQuantumEntry (a b c d : ℂ) (i j : ℕ) : ℂ :=
  if i = 0 then
    if j = 0 then 1 - a / 2 else if j = 1 then a / 2 else -a / 2
  else if i = 1 then
    if j = 0 then b / 2 else if j = 1 then 1 - b / 2 else -b / 2
  else if i = 2 then
    if j = 2 then 1 - c / 2 else if j = 3 then c / 2 else -c / 2
  else
    if j = 2 then d / 2 else if j = 3 then 1 - d / 2 else -d / 2

private lemma det_fin4_block_quantum (a b c d : ℂ) :
    (Matrix.of fun p q : Fin 4 ↦ blockQuantumEntry a b c d p.1 q.1).det =
      1 - a * b * c * d - ((a + b) / 2) * (1 - c * d) - ((c + d) / 2) * (1 - a * b) := by
  have h00 : (Fin.succAbove (0 : Fin 4) (0 : Fin 3)).1 = 1 := by decide
  have h01 : (Fin.succAbove (0 : Fin 4) (1 : Fin 3)).1 = 2 := by decide
  have h02 : (Fin.succAbove (0 : Fin 4) (2 : Fin 3)).1 = 3 := by decide
  have h10 : (Fin.succAbove (1 : Fin 4) (0 : Fin 3)).1 = 0 := by decide
  have h11 : (Fin.succAbove (1 : Fin 4) (1 : Fin 3)).1 = 2 := by decide
  have h12 : (Fin.succAbove (1 : Fin 4) (2 : Fin 3)).1 = 3 := by decide
  have h20 : (Fin.succAbove (2 : Fin 4) (0 : Fin 3)).1 = 0 := by decide
  have h21 : (Fin.succAbove (2 : Fin 4) (1 : Fin 3)).1 = 1 := by decide
  have h22 : (Fin.succAbove (2 : Fin 4) (2 : Fin 3)).1 = 3 := by decide
  have h30 : (Fin.succAbove (3 : Fin 4) (0 : Fin 3)).1 = 0 := by decide
  have h31 : (Fin.succAbove (3 : Fin 4) (1 : Fin 3)).1 = 1 := by decide
  have h32 : (Fin.succAbove (3 : Fin 4) (2 : Fin 3)).1 = 2 := by decide
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three,
    Matrix.submatrix_apply, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    Fin.val_succ, h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32,
    blockQuantumEntry]
  norm_num
  ring

private lemma neg_two_mul_I_mul_sin (z : ℂ) :
    -(2 * Complex.I * Complex.sin z) =
      Complex.exp (-Complex.I * z) - Complex.exp (Complex.I * z) := by
  rw [Complex.sin]
  have h1 : -z * Complex.I = -Complex.I * z := by ring
  have h2 : z * Complex.I = Complex.I * z := by ring
  rw [h1, h2]
  calc
    -(2 * Complex.I * ((Complex.exp (-Complex.I * z) - Complex.exp (Complex.I * z)) *
        Complex.I / 2)) =
      -(Complex.I ^ 2) * (Complex.exp (-Complex.I * z) - Complex.exp (Complex.I * z)) := by ring
    _ = Complex.exp (-Complex.I * z) - Complex.exp (Complex.I * z) := by
      rw [Complex.I_sq]
      ring

/-- Exact evaluation of the `4 × 4` secular determinant:
`det(I - U(k, k_x, k_y)) = 2 i exp(i k (ℓ_x + ℓ_y)) *`
`  (sin(k ℓ_y) cos(k_x ℓ) + sin(k ℓ_x) cos(k_y ℓ) - sin(k (ℓ_x + ℓ_y)))`. -/
theorem det_one_sub_quantumMap (ℓ_x ℓ_y : ℝ) (k k_x k_y ℓ : ℂ) :
    (1 - quantumMap ℓ_x ℓ_y k k_x k_y ℓ).det =
      2 * Complex.I * Complex.exp (Complex.I * k * (ℓ_x + ℓ_y)) *
        (Complex.sin (k * ℓ_y) * Complex.cos (k_x * ℓ) +
          Complex.sin (k * ℓ_x) * Complex.cos (k_y * ℓ) -
          Complex.sin (k * (ℓ_x + ℓ_y))) := by
  set a := Complex.exp (Complex.I * (k * ℓ_x - k_x * ℓ))
  set b := Complex.exp (Complex.I * (k * ℓ_x + k_x * ℓ))
  set c := Complex.exp (Complex.I * (k * ℓ_y - k_y * ℓ))
  set d := Complex.exp (Complex.I * (k * ℓ_y + k_y * ℓ))
  have hmat : 1 - quantumMap ℓ_x ℓ_y k k_x k_y ℓ =
      Matrix.of fun p q : Fin 4 ↦ blockQuantumEntry a b c d p.1 q.1 := by
    ext p q
    simp only [Matrix.sub_apply, Matrix.one_apply, quantumMap_def, Matrix.mul_apply,
      blochBondMatrix_apply, kirchhoffScatteringMatrix_apply, Fin.sum_univ_four,
      Matrix.of_apply, blockQuantumEntry]
    fin_cases p <;> fin_cases q <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, and_self, and_true,
        and_false, ↓reduceIte] <;>
      norm_num <;> ring
  rw [hmat, det_fin4_block_quantum]
  have hab : a * b = Complex.exp (2 * Complex.I * k * ℓ_x) := by
    simp only [a, b, ← Complex.exp_add]
    congr 1
    ring
  have hcd : c * d = Complex.exp (2 * Complex.I * k * ℓ_y) := by
    simp only [c, d, ← Complex.exp_add]
    congr 1
    ring
  have habcd : a * b * c * d = Complex.exp (2 * Complex.I * k * (ℓ_x + ℓ_y)) := by
    rw [mul_assoc (a * b), hab, hcd, ← Complex.exp_add]
    congr 1
    ring
  have hab_sum : (a + b) / 2 =
      Complex.exp (Complex.I * k * ℓ_x) * Complex.cos (k_x * ℓ) := by
    rw [Complex.cos]
    have ha : a = Complex.exp (Complex.I * k * ℓ_x) * Complex.exp (-(k_x * ℓ) * Complex.I) := by
      simp only [a, ← Complex.exp_add]
      congr 1
      ring
    have hb : b = Complex.exp (Complex.I * k * ℓ_x) * Complex.exp (k_x * ℓ * Complex.I) := by
      simp only [b, ← Complex.exp_add]
      congr 1
      ring
    rw [ha, hb]
    ring
  have hcd_sum : (c + d) / 2 =
      Complex.exp (Complex.I * k * ℓ_y) * Complex.cos (k_y * ℓ) := by
    rw [Complex.cos]
    have hc : c = Complex.exp (Complex.I * k * ℓ_y) * Complex.exp (-(k_y * ℓ) * Complex.I) := by
      simp only [c, ← Complex.exp_add]
      congr 1
      ring
    have hd : d = Complex.exp (Complex.I * k * ℓ_y) * Complex.exp (k_y * ℓ * Complex.I) := by
      simp only [d, ← Complex.exp_add]
      congr 1
      ring
    rw [hc, hd]
    ring
  have hsin_x : Complex.exp (Complex.I * k * ℓ_y) * (1 - Complex.exp (2 * Complex.I * k * ℓ_x)) =
      -(2 * Complex.I * Complex.exp (Complex.I * k * (ℓ_x + ℓ_y)) * Complex.sin (k * ℓ_x)) := by
    have hmul :
        -(2 * Complex.I * Complex.exp (Complex.I * k * (ℓ_x + ℓ_y)) *
          Complex.sin (k * ℓ_x)) =
          Complex.exp (Complex.I * k * (ℓ_x + ℓ_y)) *
            (-(2 * Complex.I * Complex.sin (k * ℓ_x))) := by
      ring
    rw [hmul, neg_two_mul_I_mul_sin]
    simp only [mul_sub, mul_one, ← Complex.exp_add]
    congr 2 <;> ring
  have hsin_y : Complex.exp (Complex.I * k * ℓ_x) * (1 - Complex.exp (2 * Complex.I * k * ℓ_y)) =
      -(2 * Complex.I * Complex.exp (Complex.I * k * (ℓ_x + ℓ_y)) * Complex.sin (k * ℓ_y)) := by
    have hmul :
        -(2 * Complex.I * Complex.exp (Complex.I * k * (ℓ_x + ℓ_y)) *
          Complex.sin (k * ℓ_y)) =
          Complex.exp (Complex.I * k * (ℓ_x + ℓ_y)) *
            (-(2 * Complex.I * Complex.sin (k * ℓ_y))) := by
      ring
    rw [hmul, neg_two_mul_I_mul_sin]
    simp only [mul_sub, mul_one, ← Complex.exp_add]
    congr 2 <;> ring
  have hsin_xy : 1 - Complex.exp (2 * Complex.I * k * (ℓ_x + ℓ_y)) =
      -(2 * Complex.I * Complex.exp (Complex.I * k * (ℓ_x + ℓ_y)) *
        Complex.sin (k * (ℓ_x + ℓ_y))) := by
    have hmul : -(2 * Complex.I * Complex.exp (Complex.I * k * (ℓ_x + ℓ_y)) *
          Complex.sin (k * (ℓ_x + ℓ_y))) =
        Complex.exp (Complex.I * k * (ℓ_x + ℓ_y)) *
          (-(2 * Complex.I * Complex.sin (k * (ℓ_x + ℓ_y)))) := by
      ring
    rw [hmul, neg_two_mul_I_mul_sin, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have h0 : Complex.I * k * (ℓ_x + ℓ_y) + -Complex.I * (k * (ℓ_x + ℓ_y)) = 0 := by ring
    have h2 : Complex.I * k * (ℓ_x + ℓ_y) + Complex.I * (k * (ℓ_x + ℓ_y)) =
        2 * Complex.I * k * (ℓ_x + ℓ_y) := by ring
    rw [h0, h2, Complex.exp_zero]
  rw [habcd, hab_sum, hcd_sum, hab, hcd]
  calc
    1 - Complex.exp (2 * Complex.I * k * (ℓ_x + ℓ_y)) -
        Complex.exp (Complex.I * k * ℓ_x) * Complex.cos (k_x * ℓ) *
          (1 - Complex.exp (2 * Complex.I * k * ℓ_y)) -
        Complex.exp (Complex.I * k * ℓ_y) * Complex.cos (k_y * ℓ) *
          (1 - Complex.exp (2 * Complex.I * k * ℓ_x)) =
      (1 - Complex.exp (2 * Complex.I * k * (ℓ_x + ℓ_y))) -
        (Complex.exp (Complex.I * k * ℓ_x) * (1 - Complex.exp (2 * Complex.I * k * ℓ_y))) *
          Complex.cos (k_x * ℓ) -
        (Complex.exp (Complex.I * k * ℓ_y) * (1 - Complex.exp (2 * Complex.I * k * ℓ_x))) *
          Complex.cos (k_y * ℓ) := by ring
    _ = 2 * Complex.I * Complex.exp (Complex.I * k * (ℓ_x + ℓ_y)) *
          (Complex.sin (k * ℓ_y) * Complex.cos (k_x * ℓ) +
            Complex.sin (k * ℓ_x) * Complex.cos (k_y * ℓ) -
            Complex.sin (k * (ℓ_x + ℓ_y))) := by
      rw [hsin_xy, hsin_y, hsin_x]
      ring

/-- Secular dispersion equivalence for the general anisotropic square quantum graph:
`det(I - U(k, k_x, k_y)) = 0` if and only if
`sin(k(ℓ_x + ℓ_y)) = sin(k ℓ_y) cos(k_x ℓ) + sin(k ℓ_x) cos(k_y ℓ)`. -/
theorem secular_eq_iff_anisotropic_dispersion (ℓ_x ℓ_y : ℝ) (k k_x k_y ℓ : ℂ) :
    (1 - quantumMap ℓ_x ℓ_y k k_x k_y ℓ).det = 0 ↔
      Complex.sin (k * (ℓ_x + ℓ_y)) =
        Complex.sin (k * ℓ_y) * Complex.cos (k_x * ℓ) +
          Complex.sin (k * ℓ_x) * Complex.cos (k_y * ℓ) := by
  rw [det_one_sub_quantumMap]
  have hpre : 2 * Complex.I * Complex.exp (Complex.I * k * (ℓ_x + ℓ_y)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.exp_ne_zero _)
  simp [hpre, sub_eq_zero, eq_comm]

/-- Isotropic factorization (`ℓ_x = ℓ_y = ℓ`): the secular equation decomposes into the
free-space propagating dispersion branch `2 cos(k ℓ) = cos(k_x ℓ) + cos(k_y ℓ)` and the
Dirichlet/flat-band branch `sin(k ℓ) = 0`. -/
theorem secular_eq_isotropic_iff (ℓ : ℝ) (k k_x k_y : ℂ) :
    (1 - quantumMap ℓ ℓ k k_x k_y ℓ).det = 0 ↔
      Complex.sin (k * ℓ) = 0 ∨
        2 * Complex.cos (k * ℓ) = Complex.cos (k_x * ℓ) + Complex.cos (k_y * ℓ) := by
  rw [secular_eq_iff_anisotropic_dispersion]
  have h2 : k * ((ℓ : ℂ) + (ℓ : ℂ)) = 2 * (k * ℓ) := by ring
  rw [h2, Complex.sin_two_mul]
  constructor
  · intro h
    have hfac : Complex.sin (k * ℓ) *
        (2 * Complex.cos (k * ℓ) - (Complex.cos (k_x * ℓ) + Complex.cos (k_y * ℓ))) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp hfac with hs | hc
    · exact Or.inl hs
    · exact Or.inr (sub_eq_zero.mp hc)
  · rintro (hs | hc)
    · rw [hs]
      ring
    · calc
        2 * Complex.sin (k * ℓ) * Complex.cos (k * ℓ) =
            Complex.sin (k * ℓ) * (2 * Complex.cos (k * ℓ)) := by ring
        _ = Complex.sin (k * ℓ) * (Complex.cos (k_x * ℓ) + Complex.cos (k_y * ℓ)) := by
          rw [hc]
        _ = Complex.sin (k * ℓ) * Complex.cos (k_x * ℓ) +
              Complex.sin (k * ℓ) * Complex.cos (k_y * ℓ) := by ring

/-- Free-space isotropic dispersion relation (`ℓ_x = ℓ_y = ℓ`): any solution of
`2 cos(k ℓ) = cos(k_x ℓ) + cos(k_y ℓ)` satisfies the quantum graph secular equation
`det(I - U(k, k_x, k_y)) = 0`. -/
theorem secular_eq_of_free_space_dispersion (ℓ : ℝ) (k k_x k_y : ℂ)
    (hdisp : 2 * Complex.cos (k * ℓ) = Complex.cos (k_x * ℓ) + Complex.cos (k_y * ℓ)) :
    (1 - quantumMap ℓ ℓ k k_x k_y ℓ).det = 0 :=
  (secular_eq_isotropic_iff ℓ k k_x k_y).mpr (Or.inr hdisp)

/-- High-symmetry Irreducible Brillouin Zone (IBZ) dispersion roots for the isotropic square
quantum graph (`ℓ_x = ℓ_y = ℓ`, `ℓ ≠ 0`):
* At `Γ = (0, 0)`: `k = 0`.
* At `X = (π/ℓ, 0)` and `N = (0, π/ℓ)`: `k = π / (2 ℓ)`.
* At `M = (π/ℓ, π/ℓ)`: `k = π / ℓ`. -/
theorem isotropic_ibz_high_symmetry_roots {ℓ : ℝ} (hℓ : ℓ ≠ 0) :
    (1 - quantumMap ℓ ℓ 0 0 0 ℓ).det = 0 ∧
      (1 - quantumMap ℓ ℓ (Real.pi / (2 * ℓ)) (Real.pi / ℓ) 0 ℓ).det = 0 ∧
      (1 - quantumMap ℓ ℓ (Real.pi / (2 * ℓ)) 0 (Real.pi / ℓ) ℓ).det = 0 ∧
      (1 - quantumMap ℓ ℓ (Real.pi / ℓ) (Real.pi / ℓ) (Real.pi / ℓ) ℓ).det = 0 := by
  have hℓc : (ℓ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℓ
  have hk : (Real.pi : ℂ) / (2 * ℓ) * ℓ = (Real.pi / 2 : ℝ) := by
    push_cast
    field_simp [hℓc]
  have hpi : (Real.pi : ℂ) / ℓ * ℓ = (Real.pi : ℝ) := by
    field_simp [hℓc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply secular_eq_of_free_space_dispersion
    simp only [zero_mul, Complex.cos_zero]
    norm_num
  · apply secular_eq_of_free_space_dispersion
    rw [hk, hpi, zero_mul, Complex.cos_zero, ← Complex.ofReal_cos, Real.cos_pi_div_two,
      ← Complex.ofReal_cos, Real.cos_pi]
    norm_num
  · apply secular_eq_of_free_space_dispersion
    rw [hk, hpi, zero_mul, Complex.cos_zero, ← Complex.ofReal_cos, Real.cos_pi_div_two,
      ← Complex.ofReal_cos, Real.cos_pi]
    norm_num
  · apply secular_eq_of_free_space_dispersion
    rw [hpi, ← Complex.ofReal_cos, Real.cos_pi]
    norm_num

/-- Selected high-symmetry IBZ dispersion roots for the anisotropic `ℓ_x = ℓ, ℓ_y = 4 ℓ`
square quantum graph (`ℓ ≠ 0`):
* At `Γ = (0, 0)`: `k = π / (2 ℓ)`.
* At `X = (π/ℓ, 0)`: `k = π / (2 ℓ)`.
* At `M = (π/ℓ, π/ℓ)` and `N = (0, π/ℓ)`: `k = π / (4 ℓ)`. -/
theorem anisotropic_ell4_ibz_roots {ℓ : ℝ} (hℓ : ℓ ≠ 0) :
    (1 - quantumMap ℓ (4 * ℓ) (Real.pi / (2 * ℓ)) 0 0 ℓ).det = 0 ∧
      (1 - quantumMap ℓ (4 * ℓ) (Real.pi / (2 * ℓ)) (Real.pi / ℓ) 0 ℓ).det = 0 ∧
      (1 - quantumMap ℓ (4 * ℓ) (Real.pi / (4 * ℓ)) (Real.pi / ℓ) (Real.pi / ℓ) ℓ).det = 0 ∧
      (1 - quantumMap ℓ (4 * ℓ) (Real.pi / (4 * ℓ)) 0 (Real.pi / ℓ) ℓ).det = 0 := by
  have hℓc : (ℓ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℓ
  have hpi : (Real.pi : ℂ) / ℓ * ℓ = (Real.pi : ℝ) := by
    field_simp [hℓc]
  have ha1 : (Real.pi : ℂ) / (2 * ℓ) * (ℓ + 4 * ℓ) = ((2 * Real.pi + Real.pi / 2 : ℝ) : ℂ) := by
    push_cast
    field_simp [hℓc]
    ring
  have ha2 : (Real.pi : ℂ) / (2 * ℓ) * (4 * ℓ) = ((2 * Real.pi : ℝ) : ℂ) := by
    push_cast
    field_simp [hℓc]
    ring
  have ha3 : (Real.pi : ℂ) / (2 * ℓ) * ℓ = ((Real.pi / 2 : ℝ) : ℂ) := by
    push_cast
    field_simp [hℓc]
  have hb1 : (Real.pi : ℂ) / (4 * ℓ) * (ℓ + 4 * ℓ) = ((Real.pi + Real.pi / 4 : ℝ) : ℂ) := by
    push_cast
    field_simp [hℓc]
    ring
  have hb2 : (Real.pi : ℂ) / (4 * ℓ) * (4 * ℓ) = (Real.pi : ℝ) := by
    field_simp [hℓc]
  have hb3 : (Real.pi : ℂ) / (4 * ℓ) * ℓ = ((Real.pi / 4 : ℝ) : ℂ) := by
    push_cast
    field_simp [hℓc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [secular_eq_iff_anisotropic_dispersion]
    push_cast
    rw [ha1, ha2, ha3, zero_mul, Complex.cos_zero, ← Complex.ofReal_sin, ← Complex.ofReal_sin,
      ← Complex.ofReal_sin, Real.sin_add, Real.sin_two_pi, Real.cos_two_pi, Real.sin_pi_div_two]
    norm_num
  · rw [secular_eq_iff_anisotropic_dispersion]
    push_cast
    rw [ha1, ha2, ha3, hpi, zero_mul, Complex.cos_zero, ← Complex.ofReal_sin, ← Complex.ofReal_sin,
      ← Complex.ofReal_sin, Real.sin_add, Real.sin_two_pi, Real.cos_two_pi, Real.sin_pi_div_two]
    norm_num
  · rw [secular_eq_iff_anisotropic_dispersion]
    push_cast
    rw [hb1, hb2, hb3, hpi, ← Complex.ofReal_sin, ← Complex.ofReal_sin, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, Real.sin_add, Real.sin_pi, Real.cos_pi]
    norm_num
  · rw [secular_eq_iff_anisotropic_dispersion]
    push_cast
    rw [hb1, hb2, hb3, hpi, zero_mul, Complex.cos_zero, ← Complex.ofReal_sin, ← Complex.ofReal_sin,
      ← Complex.ofReal_sin, ← Complex.ofReal_cos, Real.sin_add, Real.sin_pi, Real.cos_pi]
    norm_num

end Papers.arxiv_2409_07133
