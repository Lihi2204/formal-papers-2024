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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Periodic Square Quantum Graph and Kirchhoff–Neumann Scattering

This module formalizes the vertex star geometry, edge lengths, 1D Helmholtz wave equation,
Bloch plane-wave ansatz, Kirchhoff–Neumann vertex boundary conditions, and vertex scattering
matrix for the periodic 2D square quantum graph metamaterial model.

## Main declarations

* `Papers.arxiv_2409_07133.StarEdge`: the four edges `{l, r, d, u}` attached to a lattice vertex,
  equipped with `starEdgeEquivFin4 : StarEdge ≃ Fin 4` and valency `starValency = 4`.
* `Papers.arxiv_2409_07133.edgeLength`: anisotropic edge metric assigning `ℓ_x` to `{l, r}`
  and `ℓ_y` to `{d, u}`.
* `Papers.arxiv_2409_07133.blochWave`: Bloch plane-wave solution `ψ_{nm,e}(z)` on vertex `(n, m)`
  and edge `e`.
* `Papers.arxiv_2409_07133.blochWave_satisfies_helmholtz`: proof that `blochWave` solves the 1D
  Helmholtz wave equation `(∂²/∂z² + k²) ψ_{nm,e}(z) = 0`.
* `Papers.arxiv_2409_07133.IsKirchhoffNeumann`: vertex continuity and zero outgoing flux
  conditions at `z = 0`.
* `Papers.arxiv_2409_07133.kirchhoffScatteringMatrix`: the `4 × 4` Kirchhoff–Neumann vertex
  scattering matrix `S_{pq} = 2 / v - δ_{pq}` with `v = 4`.
* `Papers.arxiv_2409_07133.kirchhoffScatteringMatrix_mem_unitaryGroup`: unitarity of `S`.
* `Papers.arxiv_2409_07133.blochWave_isKirchhoffNeumann_iff`: equivalence between
  Kirchhoff–Neumann vertex conditions and `a^{out} = S a^{in}` for `k ≠ 0`.

## Source correspondence

* `ArXiV_Version.tex` (`arXiv:2409.07133v1`), Section 2
  (`Quantum Graph Formulation`), equations `\label{Helmholtz}` through
  `\label{Neumann Boundary Conditions}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_07133

open Complex Matrix

/-- The four directed half-edges `S = {l, r, d, u}` incident to a vertex `(n, m)` of the
periodic square lattice. -/
inductive StarEdge : Type
  | left
  | right
  | down
  | up
  deriving DecidableEq, Repr

/-- Equivalence between `StarEdge` and `Fin 4` ordering `(l, r, d, u)`. -/
def starEdgeEquivFin4 : StarEdge ≃ Fin 4 where
  toFun
    | .left => 0
    | .right => 1
    | .down => 2
    | .up => 3
  invFun i :=
    match i with
    | ⟨0, _⟩ => .left
    | ⟨1, _⟩ => .right
    | ⟨2, _⟩ => .down
    | ⟨3, _⟩ => .up
  left_inv e := by cases e <;> rfl
  right_inv i := by fin_cases i <;> rfl

@[simp]
theorem starEdgeEquivFin4_symm_zero : starEdgeEquivFin4.symm 0 = .left := by rfl

@[simp]
theorem starEdgeEquivFin4_symm_one : starEdgeEquivFin4.symm 1 = .right := by rfl

@[simp]
theorem starEdgeEquivFin4_symm_two : starEdgeEquivFin4.symm 2 = .down := by rfl

@[simp]
theorem starEdgeEquivFin4_symm_three : starEdgeEquivFin4.symm 3 = .up := by rfl

/-- Finite type instance on `StarEdge` induced by `starEdgeEquivFin4`. -/
instance instFintypeStarEdge : Fintype StarEdge :=
  Fintype.ofEquiv (Fin 4) starEdgeEquivFin4.symm

/-- The vertex valency `v = |S| = 4` of the square lattice quantum graph. -/
def starValency : ℕ := Fintype.card StarEdge

theorem starValency_eq : starValency = 4 := by rfl

/-- Anisotropic edge metric `L = {ℓ_x, ℓ_x, ℓ_y, ℓ_y}` assigning horizontal length `ℓ_x` to
`{left, right}` and vertical length `ℓ_y` to `{down, up}`. -/
def edgeLength {α : Type*} (ℓ_x ℓ_y : α) : StarEdge → α
  | .left | .right => ℓ_x
  | .down | .up => ℓ_y

@[simp]
theorem edgeLength_left {α : Type*} (ℓ_x ℓ_y : α) : edgeLength ℓ_x ℓ_y .left = ℓ_x := by rfl

@[simp]
theorem edgeLength_right {α : Type*} (ℓ_x ℓ_y : α) : edgeLength ℓ_x ℓ_y .right = ℓ_x := by rfl

@[simp]
theorem edgeLength_down {α : Type*} (ℓ_x ℓ_y : α) : edgeLength ℓ_x ℓ_y .down = ℓ_y := by rfl

@[simp]
theorem edgeLength_up {α : Type*} (ℓ_x ℓ_y : α) : edgeLength ℓ_x ℓ_y .up = ℓ_y := by rfl

/-- Bloch phase factor `exp(i * (k_x * n + k_y * m) * ℓ)` at lattice vertex `(n, m) ∈ ℤ × ℤ`. -/
noncomputable def blochPhase (k_x k_y ℓ : ℂ) (n m : ℤ) : ℂ :=
  Complex.exp (Complex.I * (k_x * n + k_y * m) * ℓ)

theorem blochPhase_def (k_x k_y ℓ : ℂ) (n m : ℤ) :
    blochPhase k_x k_y ℓ n m = Complex.exp (Complex.I * (k_x * n + k_y * m) * ℓ) := by rfl

theorem blochPhase_ne_zero (k_x k_y ℓ : ℂ) (n m : ℤ) :
    blochPhase k_x k_y ℓ n m ≠ 0 :=
  Complex.exp_ne_zero _

/-- Bloch plane-wave solution `ψ_{nm,e}(z)` at vertex `(n, m)` on edge `e` with coordinate `z`,
outgoing wave amplitudes `aOut`, and incoming wave amplitudes `aIn`. -/
noncomputable def blochWave (k k_x k_y ℓ : ℂ) (n m : ℤ)
    (aOut aIn : StarEdge → ℂ) (e : StarEdge) (z : ℝ) : ℂ :=
  blochPhase k_x k_y ℓ n m *
    (aOut e * Complex.exp (Complex.I * k * z) + aIn e * Complex.exp (-Complex.I * k * z))

theorem blochWave_def (k k_x k_y ℓ : ℂ) (n m : ℤ)
    (aOut aIn : StarEdge → ℂ) (e : StarEdge) (z : ℝ) :
    blochWave k k_x k_y ℓ n m aOut aIn e z =
      blochPhase k_x k_y ℓ n m *
        (aOut e * Complex.exp (Complex.I * k * z) + aIn e * Complex.exp (-Complex.I * k * z)) := by
  rfl

@[simp]
theorem blochWave_zero (k k_x k_y ℓ : ℂ) (n m : ℤ)
    (aOut aIn : StarEdge → ℂ) (e : StarEdge) :
    blochWave k k_x k_y ℓ n m aOut aIn e 0 =
      blochPhase k_x k_y ℓ n m * (aOut e + aIn e) := by
  simp [blochWave_def]

/-- First spatial derivative `(∂/∂z) ψ_{nm,e}(z)` of the Bloch plane-wave solution. -/
noncomputable def blochWaveDeriv (k k_x k_y ℓ : ℂ) (n m : ℤ)
    (aOut aIn : StarEdge → ℂ) (e : StarEdge) (z : ℝ) : ℂ :=
  Complex.I * k * blochPhase k_x k_y ℓ n m *
    (aOut e * Complex.exp (Complex.I * k * z) - aIn e * Complex.exp (-Complex.I * k * z))

private lemma hasDerivAt_ofReal_complex (z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 z := by
  simpa using (hasDerivAt_id z).ofReal_comp

theorem blochWave_hasDerivAt (k k_x k_y ℓ : ℂ) (n m : ℤ)
    (aOut aIn : StarEdge → ℂ) (e : StarEdge) (z : ℝ) :
    HasDerivAt (blochWave k k_x k_y ℓ n m aOut aIn e)
      (blochWaveDeriv k k_x k_y ℓ n m aOut aIn e z) z := by
  have hz := hasDerivAt_ofReal_complex z
  have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * k * (t : ℂ)) (Complex.I * k * 1) z :=
    hz.const_mul (Complex.I * k)
  have h2 : HasDerivAt (fun t : ℝ ↦ -Complex.I * k * (t : ℂ)) (-Complex.I * k * 1) z :=
    hz.const_mul (-Complex.I * k)
  have he1 : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * k * (t : ℂ)))
      (Complex.exp (Complex.I * k * (z : ℂ)) * (Complex.I * k * 1)) z :=
    (Complex.hasDerivAt_exp _).comp z h1
  have he2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (-Complex.I * k * (t : ℂ)))
      (Complex.exp (-Complex.I * k * (z : ℂ)) * (-Complex.I * k * 1)) z :=
    (Complex.hasDerivAt_exp _).comp z h2
  have hsum : HasDerivAt
      (fun t : ℝ ↦
        blochPhase k_x k_y ℓ n m *
          (aOut e * Complex.exp (Complex.I * k * (t : ℂ)) +
            aIn e * Complex.exp (-Complex.I * k * (t : ℂ))))
      (blochPhase k_x k_y ℓ n m *
        (aOut e * (Complex.exp (Complex.I * k * (z : ℂ)) * (Complex.I * k * 1)) +
          aIn e * (Complex.exp (-Complex.I * k * (z : ℂ)) * (-Complex.I * k * 1)))) z :=
    ((he1.const_mul (aOut e)).add (he2.const_mul (aIn e))).const_mul _
  convert hsum using 1
  · ext t
    rfl
  · rw [blochWaveDeriv]
    ring

@[simp]
theorem deriv_blochWave (k k_x k_y ℓ : ℂ) (n m : ℤ)
    (aOut aIn : StarEdge → ℂ) (e : StarEdge) (z : ℝ) :
    deriv (blochWave k k_x k_y ℓ n m aOut aIn e) z =
      blochWaveDeriv k k_x k_y ℓ n m aOut aIn e z :=
  (blochWave_hasDerivAt k k_x k_y ℓ n m aOut aIn e z).deriv

theorem blochWaveDeriv_hasDerivAt (k k_x k_y ℓ : ℂ) (n m : ℤ)
    (aOut aIn : StarEdge → ℂ) (e : StarEdge) (z : ℝ) :
    HasDerivAt (blochWaveDeriv k k_x k_y ℓ n m aOut aIn e)
      (-(k ^ 2) * blochWave k k_x k_y ℓ n m aOut aIn e z) z := by
  have hz := hasDerivAt_ofReal_complex z
  have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * k * (t : ℂ)) (Complex.I * k * 1) z :=
    hz.const_mul (Complex.I * k)
  have h2 : HasDerivAt (fun t : ℝ ↦ -Complex.I * k * (t : ℂ)) (-Complex.I * k * 1) z :=
    hz.const_mul (-Complex.I * k)
  have he1 : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * k * (t : ℂ)))
      (Complex.exp (Complex.I * k * (z : ℂ)) * (Complex.I * k * 1)) z :=
    (Complex.hasDerivAt_exp _).comp z h1
  have he2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (-Complex.I * k * (t : ℂ)))
      (Complex.exp (-Complex.I * k * (z : ℂ)) * (-Complex.I * k * 1)) z :=
    (Complex.hasDerivAt_exp _).comp z h2
  have hsub : HasDerivAt
      (fun t : ℝ ↦
        Complex.I * k * blochPhase k_x k_y ℓ n m *
          (aOut e * Complex.exp (Complex.I * k * (t : ℂ)) -
            aIn e * Complex.exp (-Complex.I * k * (t : ℂ))))
      (Complex.I * k * blochPhase k_x k_y ℓ n m *
        (aOut e * (Complex.exp (Complex.I * k * (z : ℂ)) * (Complex.I * k * 1)) -
          aIn e * (Complex.exp (-Complex.I * k * (z : ℂ)) * (-Complex.I * k * 1)))) z :=
    ((he1.const_mul (aOut e)).sub (he2.const_mul (aIn e))).const_mul _
  convert hsub using 1
  · ext t
    rfl
  · rw [blochWave_def]
    symm
    calc
      Complex.I * k * blochPhase k_x k_y ℓ n m *
          (aOut e * (Complex.exp (Complex.I * k * ↑z) * (Complex.I * k * 1)) -
            aIn e * (Complex.exp (-Complex.I * k * ↑z) * (-Complex.I * k * 1))) =
        Complex.I ^ 2 * k ^ 2 * blochPhase k_x k_y ℓ n m *
          (aOut e * Complex.exp (Complex.I * k * ↑z) +
            aIn e * Complex.exp (-Complex.I * k * ↑z)) := by ring
      _ = -k ^ 2 * (blochPhase k_x k_y ℓ n m *
            (aOut e * Complex.exp (Complex.I * k * ↑z) +
              aIn e * Complex.exp (-Complex.I * k * ↑z))) := by
        rw [Complex.I_sq]
        ring

/-- Every Bloch plane-wave `ψ_{nm,e}` satisfies the 1D Helmholtz wave equation
`(∂²/∂z² + k²) ψ_{nm,e}(z) = 0`. -/
theorem blochWave_satisfies_helmholtz (k k_x k_y ℓ : ℂ) (n m : ℤ)
    (aOut aIn : StarEdge → ℂ) (e : StarEdge) (z : ℝ) :
    deriv (deriv (blochWave k k_x k_y ℓ n m aOut aIn e)) z +
      k ^ 2 * blochWave k k_x k_y ℓ n m aOut aIn e z = 0 := by
  have hfun : deriv (blochWave k k_x k_y ℓ n m aOut aIn e) =
      blochWaveDeriv k k_x k_y ℓ n m aOut aIn e := by
    ext t
    exact deriv_blochWave k k_x k_y ℓ n m aOut aIn e t
  rw [hfun, (blochWaveDeriv_hasDerivAt k k_x k_y ℓ n m aOut aIn e z).deriv]
  ring

/-- Kirchhoff–Neumann vertex boundary conditions at `(n, m)`:
1. Each edge wavefunction is differentiable at the vertex `z = 0`.
2. Continuity of edge wavefunctions at `z = 0`: `ψ_{nm,e}(0) = ψ_{nm,e'}(0)` for all `e, e'`.
3. Conservation of outgoing flux at `z = 0`: `∑_{e ∈ S} (∂ψ_{nm,e}/∂z)(0) = 0`. -/
structure IsKirchhoffNeumann (ψ : StarEdge → ℝ → ℂ) : Prop where
  differentiable_at_vertex : ∀ e : StarEdge, DifferentiableAt ℝ (ψ e) 0
  continuous_at_vertex : ∀ e e' : StarEdge, ψ e 0 = ψ e' 0
  flux_conservation : ∑ e : StarEdge, deriv (ψ e) 0 = 0

/-- General Kirchhoff–Neumann star vertex scattering matrix `S_{pq} = 2 / v - δ_{pq}`
for valency `v`. -/
noncomputable def neumannStarScatteringMatrix (v : ℕ) : Matrix (Fin v) (Fin v) ℂ :=
  Matrix.of fun p q ↦ (2 : ℂ) / (v : ℂ) - if p = q then 1 else 0

theorem neumannStarScatteringMatrix_apply (v : ℕ) (p q : Fin v) :
    neumannStarScatteringMatrix v p q = (2 : ℂ) / (v : ℂ) - if p = q then 1 else 0 := by rfl

/-- The `4 × 4` Kirchhoff–Neumann vertex scattering matrix `S_{pq} = 1/2 - δ_{pq}` for the
square lattice (`v = 4`). -/
noncomputable def kirchhoffScatteringMatrix : Matrix (Fin 4) (Fin 4) ℂ :=
  neumannStarScatteringMatrix 4

@[simp]
theorem kirchhoffScatteringMatrix_apply (p q : Fin 4) :
    kirchhoffScatteringMatrix p q = (1 / 2 : ℂ) - if p = q then 1 else 0 := by
  simp only [kirchhoffScatteringMatrix, neumannStarScatteringMatrix_apply, Nat.cast_ofNat]
  norm_num

theorem kirchhoffScatteringMatrix_transpose :
    kirchhoffScatteringMatrix.transpose = kirchhoffScatteringMatrix := by
  ext p q
  simp only [Matrix.transpose_apply, kirchhoffScatteringMatrix_apply, eq_comm]

theorem kirchhoffScatteringMatrix_conjTranspose :
    kirchhoffScatteringMatrix.conjTranspose = kirchhoffScatteringMatrix := by
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [Matrix.conjTranspose_apply, kirchhoffScatteringMatrix_apply]

theorem kirchhoffScatteringMatrix_mul_self :
    kirchhoffScatteringMatrix * kirchhoffScatteringMatrix = 1 := by
  ext p q
  simp only [Matrix.mul_apply, kirchhoffScatteringMatrix_apply, Matrix.one_apply, Fin.sum_univ_four]
  fin_cases p <;> fin_cases q <;> norm_num

/-- The Kirchhoff–Neumann vertex scattering matrix `S` lies in the `4 × 4` unitary group `U(4)`. -/
theorem kirchhoffScatteringMatrix_mem_unitaryGroup :
    kirchhoffScatteringMatrix ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  rw [star_eq_conjTranspose, kirchhoffScatteringMatrix_conjTranspose,
    kirchhoffScatteringMatrix_mul_self]

/-- Action of the Kirchhoff–Neumann scattering matrix on an incoming amplitude vector:
`(S a^{in})_p = (1/2) ∑_q a^{in}_q - a^{in}_p`. -/
theorem kirchhoffScatteringMatrix_mulVec (v : Fin 4 → ℂ) (p : Fin 4) :
    (kirchhoffScatteringMatrix.mulVec v) p = (1 / 2 : ℂ) * (∑ q : Fin 4, v q) - v p := by
  simp only [Matrix.mulVec, dotProduct, kirchhoffScatteringMatrix_apply, sub_mul, one_mul,
    ite_mul, zero_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

/-- For any nonzero wavenumber `k ≠ 0`, a Bloch plane-wave solution `ψ_{nm,e}` satisfies the
Kirchhoff–Neumann vertex boundary conditions if and only if the outgoing amplitudes satisfy
`a^{out} = S a^{in}` under the `4 × 4` Kirchhoff–Neumann scattering matrix `S`. -/
theorem blochWave_isKirchhoffNeumann_iff {k k_x k_y ℓ : ℂ} (hk : k ≠ 0) (n m : ℤ)
    (aOut aIn : StarEdge → ℂ) :
    IsKirchhoffNeumann (blochWave k k_x k_y ℓ n m aOut aIn) ↔
      ∀ p : Fin 4,
        aOut (starEdgeEquivFin4.symm p) =
          (kirchhoffScatteringMatrix.mulVec (fun q ↦ aIn (starEdgeEquivFin4.symm q))) p := by
  have hphase : blochPhase k_x k_y ℓ n m ≠ 0 := blochPhase_ne_zero k_x k_y ℓ n m
  have hik : Complex.I * k * blochPhase k_x k_y ℓ n m ≠ 0 :=
    mul_ne_zero (mul_ne_zero Complex.I_ne_zero hk) hphase
  have hsum_fin : ∑ q : Fin 4, aIn (starEdgeEquivFin4.symm q) = ∑ e : StarEdge, aIn e :=
    Fintype.sum_equiv starEdgeEquivFin4.symm
      (fun q ↦ aIn (starEdgeEquivFin4.symm q)) aIn (fun _ ↦ rfl)
  have hcard : (Fintype.card StarEdge : ℂ) = 4 := rfl
  constructor
  · rintro ⟨_, hcont, hflux⟩
    have hsum_eq : ∀ e e' : StarEdge, aOut e + aIn e = aOut e' + aIn e' := by
      intro e e'
      have h := hcont e e'
      simp only [blochWave_zero] at h
      exact mul_left_cancel₀ hphase h
    have hflux' : ∑ e : StarEdge, (aOut e - aIn e) = 0 := by
      simp only [deriv_blochWave, blochWaveDeriv, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, mul_one, ← Finset.mul_sum] at hflux
      exact (mul_eq_zero.mp hflux).resolve_left hik
    have hsum_out_in : ∑ e : StarEdge, aOut e = ∑ e : StarEdge, aIn e :=
      sub_eq_zero.mp (by simpa [Finset.sum_sub_distrib] using hflux')
    have h4 : ∀ e : StarEdge, (4 : ℂ) * (aOut e + aIn e) = 2 * ∑ e' : StarEdge, aIn e' := by
      intro e
      have h1 : ∑ e' : StarEdge, (aOut e' + aIn e') = (4 : ℂ) * (aOut e + aIn e) := by
        calc
          ∑ e' : StarEdge, (aOut e' + aIn e') = ∑ _e' : StarEdge, (aOut e + aIn e) :=
            Finset.sum_congr rfl fun e' _ ↦ hsum_eq e' e
          _ = (Fintype.card StarEdge : ℂ) * (aOut e + aIn e) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ = (4 : ℂ) * (aOut e + aIn e) := by rw [hcard]
      rw [← h1, Finset.sum_add_distrib, hsum_out_in]
      ring
    intro p
    rw [kirchhoffScatteringMatrix_mulVec, hsum_fin]
    have hp := h4 (starEdgeEquivFin4.symm p)
    linear_combination (1 / 4 : ℂ) * hp
  · intro hscat
    have hscat_edge : ∀ e : StarEdge,
        aOut e = (1 / 2 : ℂ) * (∑ e' : StarEdge, aIn e') - aIn e := by
      intro e
      have h := hscat (starEdgeEquivFin4 e)
      simp only [Equiv.symm_apply_apply, kirchhoffScatteringMatrix_mulVec, hsum_fin] at h
      exact h
    refine ⟨fun e ↦ (blochWave_hasDerivAt k k_x k_y ℓ n m aOut aIn e 0).differentiableAt, ?_, ?_⟩
    · intro e e'
      simp only [blochWave_zero, hscat_edge]
      ring
    · simp only [deriv_blochWave, blochWaveDeriv, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, mul_one, ← Finset.mul_sum]
      apply mul_eq_zero_of_right
      simp only [hscat_edge]
      calc
        ∑ e : StarEdge, ((1 / 2 : ℂ) * (∑ e' : StarEdge, aIn e') - aIn e - aIn e) =
            (∑ _e : StarEdge, (1 / 2 : ℂ) * (∑ e' : StarEdge, aIn e')) -
              2 * ∑ e : StarEdge, aIn e := by
          simp only [sub_sub, Finset.sum_sub_distrib, ← two_mul, ← Finset.mul_sum]
        _ = (Fintype.card StarEdge : ℂ) * ((1 / 2 : ℂ) * (∑ e' : StarEdge, aIn e')) -
              2 * ∑ e : StarEdge, aIn e := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = 0 := by
          rw [hcard]
          ring

end Papers.arxiv_2409_07133
