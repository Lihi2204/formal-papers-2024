module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Zindorf, Sougato Bose, "All You Need is
   pi: Quantum Computing with Hermitian Gates", arXiv:2402.12356,
   https://arxiv.org/abs/2402.12356, DOI: https://doi.org/10.22331/q-2025-12-02-1925. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import PaperLib.Geometry.Euclidean.RodriguesRotation
public import TauCeti.LinearAlgebra.Matrix.Pauli
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Core Definitions for Quantum Computing with Hermitian Gates

This module defines the single-qubit, multi-controlled, and quantum-circuit objects used in
Ben Zindorf and Sougato Bose, *All You Need is pi: Quantum Computing with Hermitian Gates*
(`arXiv:2402.12356`), reusing canonical upstream carriers from `Mathlib`, `TauCeti`, `PaperLib`,
and `CslibFrontier`.

## Main definitions

* `Papers.arxiv_2402_12356.IsUnitVec`, `sphVec`, `InXYPlane`, `InXZPlane`, `midpointAxes`:
  Bloch-sphere unit axes, coordinate planes, and `π`-rotation midpoint sets `M(v₁, v₂)`.
* `Papers.arxiv_2402_12356.piRot`, `piRotSph`, `blochRot`, `phaseGate`, `eulerU`:
  `π`-rotations `Π(v)` (reusing `TauCeti.pauli`), Bloch rotations `R_v(λ)`, phase gates `P(λ)`,
  and `ZYZ` single-qubit operators.
* `Papers.arxiv_2402_12356.gate1OfUnitary`, `gate2OfUnitary`:
  canonical isomorphisms bridging `Matrix.unitaryGroup (Fin 2) ℂ` / `(Fin 4) ℂ` with
  `Cslib.Quantum.Gate 1` / `Gate 2`.
* `Papers.arxiv_2402_12356.place1`, `place2`, `cnotAt`, `multiCtrl`, `ctrl1`, `ctrl2`:
  single-qubit, two-qubit, CNOT, multi-controlled single-qubit, and controlled two-qubit gates on
  `n`-qubit registers.
* `Papers.arxiv_2402_12356.ImplementedUpToPhase`, `IsLNN`, `cnotCount`,
  `ImplementedWithOneCNOT`: circuit semantics, linear nearest-neighbor connectivity, gate counts,
  and one-CNOT implementability.

## References

* B. Zindorf and S. Bose, *All You Need is pi: Quantum Computing with Hermitian Gates*,
  arXiv:2402.12356 (Quantum **9** (2025), 1925, DOI: 10.22331/q-2025-12-02-1925).
-/

public section

open Matrix Complex Real
open scoped Matrix

namespace Papers.arxiv_2402_12356

/-! ### Bloch-sphere unit vectors and axes -/

/-- A vector `v : Fin 3 → ℝ` lies on the unit Bloch sphere (`v ⬝ᵥ v = 1`). -/
@[expose] def IsUnitVec (v : Fin 3 → ℝ) : Prop :=
  v ⬝ᵥ v = 1

/-- Standard `x` unit axis `x̂ = (1, 0, 0)`. -/
@[expose] def eX : Fin 3 → ℝ := ![1, 0, 0]

/-- Standard `y` unit axis `ŷ = (0, 1, 0)`. -/
@[expose] def eY : Fin 3 → ℝ := ![0, 1, 0]

/-- Standard `z` unit axis `ẑ = (0, 0, 1)`. -/
@[expose] def eZ : Fin 3 → ℝ := ![0, 0, 1]

/-- Hadamard axis `ĥ = (1/√2, 0, 1/√2) = v̂(π/4, 0)`. -/
@[expose] noncomputable def eH : Fin 3 → ℝ := ![(Real.sqrt 2)⁻¹, 0, (Real.sqrt 2)⁻¹]

/-- Spherical-coordinate unit vector `v̂(θ, φ) = (sin θ cos φ, sin θ sin φ, cos θ)`. -/
@[expose] noncomputable def sphVec (θ φ : ℝ) : Fin 3 → ℝ :=
  ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

/-- A vector lies in the `xy`-plane (`v ⊥ ẑ`, i.e. `v 2 = 0`). -/
@[expose] def InXYPlane (v : Fin 3 → ℝ) : Prop :=
  v 2 = 0

/-- A vector lies in the `xz`-plane (`v ⊥ ŷ`, i.e. `v 1 = 0`). -/
@[expose] def InXZPlane (v : Fin 3 → ℝ) : Prop :=
  v 1 = 0

/-- The midpoint axis set `M(v₁, v₂)` of unit vectors `vM` whose 3D `π`-rotation maps `v₁` to
`v₂`, i.e. `R̂_{vM}(π) v₁ = v₂`. -/
@[expose] def midpointAxes (v₁ v₂ : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  {vM | IsUnitVec vM ∧ Matrix.rodrigues vM Real.pi *ᵥ v₁ = v₂}

lemma isUnitVec_eX : IsUnitVec eX := by
  simp [IsUnitVec, eX, dotProduct, Fin.sum_univ_three]

lemma isUnitVec_eY : IsUnitVec eY := by
  simp [IsUnitVec, eY, dotProduct, Fin.sum_univ_three]

lemma isUnitVec_eZ : IsUnitVec eZ := by
  simp [IsUnitVec, eZ, dotProduct, Fin.sum_univ_three]

lemma isUnitVec_eH : IsUnitVec eH := by
  have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  simp only [IsUnitVec, eH, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero,
    add_zero]
  rw [h2]
  norm_num

lemma isUnitVec_sphVec (θ φ : ℝ) : IsUnitVec (sphVec θ φ) := by
  simp only [IsUnitVec, sphVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have h1 := Real.sin_sq_add_cos_sq φ
  have h2 := Real.sin_sq_add_cos_sq θ
  nlinarith [sq_nonneg (Real.sin θ), sq_nonneg (Real.cos φ), sq_nonneg (Real.sin φ)]

lemma isUnitVec_neg {v : Fin 3 → ℝ} (hv : IsUnitVec v) : IsUnitVec (-v) := by
  simpa [IsUnitVec, dotProduct] using hv

lemma sphVec_pi_div_four_zero : sphVec (Real.pi / 4) 0 = eH := by
  have h : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
    have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hne]
    exact Real.sq_sqrt (by norm_num)
  ext i
  fin_cases i
  · simp [sphVec, eH, Real.sin_pi_div_four, h]
  · simp [sphVec, eH]
  · simp [sphVec, eH, Real.cos_pi_div_four, h]

lemma sphVec_pi_div_two_zero : sphVec (Real.pi / 2) 0 = eX := by
  ext i
  fin_cases i <;> simp [sphVec, eX]

lemma sphVec_pi_div_two_pi_div_two : sphVec (Real.pi / 2) (Real.pi / 2) = eY := by
  ext i
  fin_cases i <;> simp [sphVec, eY]

lemma sphVec_zero (φ : ℝ) : sphVec 0 φ = eZ := by
  ext i
  fin_cases i <;> simp [sphVec, eZ]

lemma inXYPlane_iff_dot_eZ (v : Fin 3 → ℝ) : InXYPlane v ↔ v ⬝ᵥ eZ = 0 := by
  simp [InXYPlane, eZ, dotProduct, Fin.sum_univ_three]

lemma inXZPlane_iff_dot_eY (v : Fin 3 → ℝ) : InXZPlane v ↔ v ⬝ᵥ eY = 0 := by
  simp [InXZPlane, eY, dotProduct, Fin.sum_univ_three]

lemma inXYPlane_sphVec (φ : ℝ) : InXYPlane (sphVec (Real.pi / 2) φ) := by
  simp [InXYPlane, sphVec]

lemma rodrigues_pi_mulVec {vM : Fin 3 → ℝ} (hM : IsUnitVec vM) (w : Fin 3 → ℝ) :
    Matrix.rodrigues vM Real.pi *ᵥ w = (2 * (vM ⬝ᵥ w)) • vM - w := by
  rw [Matrix.rodrigues_mulVec_of_unit hM]
  simp only [Real.cos_pi, Real.sin_pi, zero_smul, add_zero, neg_one_smul, sub_neg_eq_add]
  ext i
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

lemma mem_midpointAxes_iff {v₁ v₂ vM : Fin 3 → ℝ} :
    vM ∈ midpointAxes v₁ v₂ ↔ IsUnitVec vM ∧ Matrix.rodrigues vM Real.pi *ᵥ v₁ = v₂ := by
  rfl

lemma mem_midpointAxes_symm {v₁ v₂ vM : Fin 3 → ℝ} (h : vM ∈ midpointAxes v₁ v₂) :
    vM ∈ midpointAxes v₂ v₁ := by
  refine ⟨h.1, ?_⟩
  rw [← h.2, Matrix.mulVec_mulVec, ← Matrix.rodrigues_add h.1, ← two_mul,
    Matrix.rodrigues_two_pi, Matrix.one_mulVec]

lemma rodrigues_mulVec_isUnitVec {n v : Fin 3 → ℝ} (hn : IsUnitVec n) (hv : IsUnitVec v)
    (θ : ℝ) : IsUnitVec (Matrix.rodrigues n θ *ᵥ v) := by
  have hQ := Matrix.rodrigues_mem_specialOrthogonalGroup hn θ
  have hO : Matrix.rodrigues n θ ∈ Matrix.orthogonalGroup (Fin 3) ℝ := hQ.1
  rw [IsUnitVec, Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec.mp hO v v]
  exact hv

/-! ### Single-qubit operators on `Matrix (Fin 2) (Fin 2) ℂ` -/

/-- The single-qubit `π`-rotation operator `Π(v) := i R_v(π) = v_x X + v_y Y + v_z Z`, defined
directly as `TauCeti.pauli v`. -/
noncomputable abbrev piRot (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli v

/-- Spherical-coordinate `π`-rotation `Π(θ, φ) := Π(v̂(θ, φ))`. -/
@[expose] noncomputable def piRotSph (θ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  piRot (sphVec θ φ)

/-- The `π`-rotation `Π_S := Π(π/2, π/4)` generating the `S` gate with `X`. -/
@[expose] noncomputable def piRotS : Matrix (Fin 2) (Fin 2) ℂ :=
  piRotSph (Real.pi / 2) (Real.pi / 4)

/-- The `π`-rotation `Π_T := Π(π/2, π/8)` generating the `T` gate with `X`. -/
@[expose] noncomputable def piRotT : Matrix (Fin 2) (Fin 2) ℂ :=
  piRotSph (Real.pi / 2) (Real.pi / 8)

/-- Bloch-sphere rotation `R_v(λ) = cos(λ/2) I - i sin(λ/2) Π(v)`. -/
@[expose] noncomputable def blochRot (v : Fin 3 → ℝ) (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.cos (lam / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
    (Complex.I * (Real.sin (lam / 2) : ℂ)) • piRot v

/-- Rotation `R_x̂(λ)` about the `x`-axis. -/
@[expose] noncomputable def rotXMat (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  blochRot eX lam

/-- Rotation `R_ŷ(λ)` about the `y`-axis. -/
@[expose] noncomputable def rotYMat (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  blochRot eY lam

/-- Rotation `R_ẑ(λ)` about the `z`-axis. -/
@[expose] noncomputable def rotZMat (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  blochRot eZ lam

/-- Phase gate `P(λ) = diag(1, e^{iλ}) = e^{iλ/2} R_ẑ(λ)`. -/
@[expose] noncomputable def phaseGate (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![1, Complex.exp (Complex.I * (lam : ℂ))]

/-- Standard `S = P(π/2)` phase gate. -/
@[expose] noncomputable def gateS : Matrix (Fin 2) (Fin 2) ℂ :=
  phaseGate (Real.pi / 2)

/-- Standard `T = P(π/4)` phase gate. -/
@[expose] noncomputable def gateT : Matrix (Fin 2) (Fin 2) ℂ :=
  phaseGate (Real.pi / 4)

/-- Standard Pauli `X = Π(x̂)` matrix. -/
@[expose] noncomputable def pauliXMat : Matrix (Fin 2) (Fin 2) ℂ :=
  piRot eX

/-- Standard Pauli `Y = Π(ŷ)` matrix. -/
@[expose] noncomputable def pauliYMat : Matrix (Fin 2) (Fin 2) ℂ :=
  piRot eY

/-- Standard Pauli `Z = Π(ẑ)` matrix. -/
@[expose] noncomputable def pauliZMat : Matrix (Fin 2) (Fin 2) ℂ :=
  piRot eZ

/-- Standard Hadamard `H = Π(ĥ)` matrix. -/
@[expose] noncomputable def gateHMat : Matrix (Fin 2) (Fin 2) ℂ :=
  piRot eH

/-- Standard three-angle `U(θ, φ, λ)` single-qubit unitary matrix (`main.tex:223-231`). -/
@[expose] noncomputable def eulerU (θ φ lam : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos (θ / 2) : ℂ), -Complex.exp (Complex.I * lam) * (Real.sin (θ / 2) : ℂ);
    Complex.exp (Complex.I * φ) * (Real.sin (θ / 2) : ℂ),
    Complex.exp (Complex.I * (φ + lam)) * (Real.cos (θ / 2) : ℂ)]

lemma piRot_apply (v : Fin 3 → ℝ) :
    piRot v = !![(v 2 : ℂ), (v 0 : ℂ) - (v 1 : ℂ) * Complex.I;
      (v 0 : ℂ) + (v 1 : ℂ) * Complex.I, -(v 2 : ℂ)] :=
  TauCeti.pauli_apply v

lemma piRot_neg (v : Fin 3 → ℝ) : piRot (-v) = -piRot v :=
  map_neg TauCeti.pauli v

lemma piRot_isHermitian (v : Fin 3 → ℝ) : (piRot v).IsHermitian :=
  TauCeti.isHermitian_pauli v

lemma star_piRot (v : Fin 3 → ℝ) : star (piRot v) = piRot v :=
  TauCeti.isHermitian_pauli v

lemma piRot_mul_self {v : Fin 3 → ℝ} (hv : IsUnitVec v) :
    piRot v * piRot v = 1 := by
  rw [TauCeti.pauli_mul_self, hv]
  simp

lemma piRot_mem_unitaryGroup {v : Fin 3 → ℝ} (hv : IsUnitVec v) :
    piRot v ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  (piRot_isHermitian v).mem_unitaryGroup_of_mul_self (piRot_mul_self hv)

lemma det_piRot {v : Fin 3 → ℝ} (hv : IsUnitVec v) :
    (piRot v).det = -1 := by
  rw [TauCeti.det_pauli, hv]
  simp

lemma piRot_eq_I_smul_blochRot_pi (v : Fin 3 → ℝ) :
    piRot v = Complex.I • blochRot v Real.pi := by
  simp [blochRot, smul_smul]

lemma piRotSph_apply (θ φ : ℝ) :
    piRotSph θ φ =
      !![(Real.cos θ : ℂ), Complex.exp (-(Complex.I * (φ : ℂ))) * (Real.sin θ : ℂ);
        Complex.exp (Complex.I * (φ : ℂ)) * (Real.sin θ : ℂ), -(Real.cos θ : ℂ)] := by
  rw [piRotSph, piRot_apply, sphVec]
  ext i j
  fin_cases i <;> fin_cases j <;> dsimp
  · rw [show -(Complex.I * (φ : ℂ)) = (-(φ : ℂ)) * Complex.I by ring, Complex.exp_mul_I]
    simp only [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.ofReal_mul]
    ring
  · rw [show Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I by ring, Complex.exp_mul_I]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_mul]
    ring

lemma blochRot_apply (v : Fin 3 → ℝ) (lam : ℝ) :
    blochRot v lam =
      !![(Real.cos (lam / 2) : ℂ) - Complex.I * (v 2 : ℂ) * (Real.sin (lam / 2) : ℂ),
        (-(v 1 : ℂ) - Complex.I * (v 0 : ℂ)) * (Real.sin (lam / 2) : ℂ);
        ((v 1 : ℂ) - Complex.I * (v 0 : ℂ)) * (Real.sin (lam / 2) : ℂ),
        (Real.cos (lam / 2) : ℂ) + Complex.I * (v 2 : ℂ) * (Real.sin (lam / 2) : ℂ)] := by
  rw [blochRot, piRot_apply]
  ext i j
  fin_cases i <;> fin_cases j
  · dsimp; simp; ring
  · dsimp; simp; ring_nf; simp [Complex.I_sq]; ring
  · dsimp; simp; ring_nf; simp [Complex.I_sq]
  · dsimp; simp; ring

lemma star_blochRot (v : Fin 3 → ℝ) (lam : ℝ) :
    star (blochRot v lam) = blochRot v (-lam) := by
  simp only [blochRot, star_sub, star_smul, star_one, star_piRot, Complex.star_def,
    star_mul', Complex.conj_I, Complex.conj_ofReal, neg_div, Real.cos_neg, Real.sin_neg,
    Complex.ofReal_neg, neg_mul, mul_neg, neg_smul, sub_neg_eq_add]

lemma blochRot_zero (v : Fin 3 → ℝ) : blochRot v 0 = 1 := by
  simp [blochRot]

lemma blochRot_add {v : Fin 3 → ℝ} (hv : IsUnitVec v) (a b : ℝ) :
    blochRot v a * blochRot v b = blochRot v (a + b) := by
  simp only [blochRot, mul_sub, sub_mul, Matrix.smul_mul, Matrix.mul_smul, mul_one, one_mul,
    piRot_mul_self hv, smul_smul]
  have h1 : (a + b) / 2 = a / 2 + b / 2 := add_div a b 2
  rw [h1, Real.cos_add, Real.sin_add]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;> simp [Complex.I_sq] <;> ring

lemma blochRot_mem_specialUnitaryGroup {v : Fin 3 → ℝ} (hv : IsUnitVec v) (lam : ℝ) :
    blochRot v lam ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  refine ⟨?_, ?_⟩
  · change blochRot v lam ∈ Matrix.unitaryGroup (Fin 2) ℂ
    rw [Matrix.mem_unitaryGroup_iff, star_blochRot, blochRot_add hv, add_neg_cancel, blochRot_zero]
  · change (blochRot v lam).det = 1
    rw [blochRot_apply, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hdot : (v 0 : ℂ) ^ 2 + (v 1 : ℂ) ^ 2 + (v 2 : ℂ) ^ 2 = 1 := by
      have h := hv
      simp only [IsUnitVec, dotProduct, Fin.sum_univ_three] at h
      exact_mod_cast (by linarith : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1)
    have htrig : (Real.cos (lam / 2) : ℂ) ^ 2 + (Real.sin (lam / 2) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (lam / 2)
    calc
      ((Real.cos (lam / 2) : ℂ) - Complex.I * (v 2 : ℂ) * (Real.sin (lam / 2) : ℂ)) *
          ((Real.cos (lam / 2) : ℂ) + Complex.I * (v 2 : ℂ) * (Real.sin (lam / 2) : ℂ)) -
        (-(v 1 : ℂ) - Complex.I * (v 0 : ℂ)) * (Real.sin (lam / 2) : ℂ) *
          (((v 1 : ℂ) - Complex.I * (v 0 : ℂ)) * (Real.sin (lam / 2) : ℂ))
      _ = (Real.cos (lam / 2) : ℂ) ^ 2 +
            (Real.sin (lam / 2) : ℂ) ^ 2 *
              ((v 0 : ℂ) ^ 2 + (v 1 : ℂ) ^ 2 + (v 2 : ℂ) ^ 2) := by
          ring_nf; simp [Complex.I_sq]; ring
      _ = 1 := by rw [hdot, mul_one, htrig]

lemma blochRot_mem_unitaryGroup {v : Fin 3 → ℝ} (hv : IsUnitVec v) (lam : ℝ) :
    blochRot v lam ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  Matrix.specialUnitaryGroup_le_unitaryGroup (blochRot_mem_specialUnitaryGroup hv lam)

lemma blochRot_neg_axis (v : Fin 3 → ℝ) (lam : ℝ) :
    blochRot (-v) lam = blochRot v (-lam) := by
  simp [blochRot, piRot_neg, neg_div]

lemma blochRot_two_pi (v : Fin 3 → ℝ) : blochRot v (2 * Real.pi) = -1 := by
  have h : 2 * Real.pi / 2 = Real.pi := by ring
  simp [blochRot, h]

lemma blochRot_eq_sub (v : Fin 3 → ℝ) (lam : ℝ) :
    blochRot v lam =
      (Real.cos (lam / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Complex.I * (Real.sin (lam / 2) : ℂ)) • piRot v :=
  rfl

lemma phaseGate_eq_exp_smul_rotZ (lam : ℝ) :
    phaseGate lam = Complex.exp (Complex.I * (lam / 2 : ℝ)) • rotZMat lam := by
  rw [phaseGate, rotZMat, blochRot_apply, eZ]
  ext i j
  fin_cases i <;> fin_cases j <;> dsimp
  · rw [show Complex.I * ((lam / 2 : ℝ) : ℂ) = ((lam / 2 : ℝ) : ℂ) * Complex.I by ring,
      Complex.exp_mul_I]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Matrix.diagonal_apply_eq,
      Matrix.cons_val_zero, mul_one]
    have hC : (Real.cos (lam / 2) : ℂ) ^ 2 + (Real.sin (lam / 2) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (lam / 2)
    have hid : ((Real.cos (lam / 2) : ℂ) + (Real.sin (lam / 2) : ℂ) * Complex.I) *
        ((Real.cos (lam / 2) : ℂ) - Complex.I * (Real.sin (lam / 2) : ℂ)) =
        (Real.cos (lam / 2) : ℂ) ^ 2 + (Real.sin (lam / 2) : ℂ) ^ 2 := by
      ring_nf; simp [Complex.I_sq]
    rw [hid, hC]
  · simp
  · simp
  · rw [show Complex.I * ((lam / 2 : ℝ) : ℂ) = ((lam / 2 : ℝ) : ℂ) * Complex.I by ring,
      show Complex.I * (lam : ℂ) = (((lam / 2 : ℝ) : ℂ) * Complex.I) +
        (((lam / 2 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_mul_I]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Matrix.diagonal_apply_eq,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one]
    ring

lemma phaseGate_mem_unitaryGroup (lam : ℝ) :
    phaseGate lam ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> dsimp
  · simp [phaseGate, Matrix.mul_apply, star_eq_conjTranspose]
  · simp [phaseGate, Matrix.mul_apply, star_eq_conjTranspose]
  · simp [phaseGate, Matrix.mul_apply, star_eq_conjTranspose]
  · simp only [phaseGate, Matrix.mul_apply, Matrix.one_apply_eq, Fin.sum_univ_two,
      Matrix.diagonal_apply, Matrix.star_apply, Fin.isValue]
    simp only [one_ne_zero, ↓reduceIte, zero_mul, zero_add, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal, ← Complex.exp_add]
    have h0 : Complex.I * (lam : ℂ) + -Complex.I * (lam : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero]

lemma phaseGate_mul (a b : ℝ) : phaseGate a * phaseGate b = phaseGate (a + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phaseGate, Matrix.mul_apply, ← Complex.exp_add, mul_add]

lemma phaseGate_zero : phaseGate 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [phaseGate]

lemma exp_I_smul_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : ℝ) {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    Complex.exp (Complex.I * (γ : ℂ)) • U ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hU, Complex.star_def,
    ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
  have h0 : Complex.I * (γ : ℂ) + -Complex.I * (γ : ℂ) = 0 := by ring
  rw [h0, Complex.exp_zero, one_smul]

/-! ### Canonical bridges to `Cslib.Quantum.Gate` and `Circuit` -/

/-- Canonical equivalence `(Fin 1 → Bool) ≃ Fin 2` mapping `|0⟩ ↦ 0` and `|1⟩ ↦ 1`. -/
@[expose] def fin1BoolEquivFin2 : (Fin 1 → Bool) ≃ Fin 2 where
  toFun b := if b 0 then 1 else 0
  invFun i _ := i = 1
  left_inv b := by
    funext k
    fin_cases k
    cases hb : b 0 <;> simp [hb]
  right_inv i := by
    fin_cases i <;> rfl

/-- Canonical equivalence `(Fin 2 → Bool) ≃ Fin 4` in big-endian binary order:
`|00⟩ ↦ 0, |01⟩ ↦ 1, |10⟩ ↦ 2, |11⟩ ↦ 3`. -/
@[expose] def fin2BoolEquivFin4 : (Fin 2 → Bool) ≃ Fin 4 where
  toFun b := ⟨(if b 0 then 2 else 0) + (if b 1 then 1 else 0), by cases b 0 <;> cases b 1 <;> simp⟩
  invFun i k := if k = 0 then (i.val / 2 = 1) else (i.val % 2 = 1)
  left_inv b := by
    funext k
    fin_cases k <;> cases hb0 : b 0 <;> cases hb1 : b 1 <;> simp [hb0, hb1]
  right_inv i := by
    fin_cases i <;> rfl

/-- Canonical multiplicative isomorphism `U(2) ≃* Cslib.Quantum.Gate 1`. -/
noncomputable def gate1OfUnitary : Matrix.unitaryGroup (Fin 2) ℂ ≃* Cslib.Quantum.Gate 1 where
  toFun U :=
    ⟨(U : Matrix (Fin 2) (Fin 2) ℂ).submatrix fin1BoolEquivFin2 fin1BoolEquivFin2,
      Matrix.submatrix_equiv_mem_unitary.mpr U.2⟩
  invFun G :=
    ⟨(G : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ).submatrix fin1BoolEquivFin2.symm
        fin1BoolEquivFin2.symm,
      Matrix.submatrix_equiv_mem_unitary.mpr G.2⟩
  left_inv U := Subtype.ext <| by ext i j; simp
  right_inv G := Subtype.ext <| by ext i j; simp
  map_mul' U V := Subtype.ext <| by
    simp only [Submonoid.coe_mul]
    exact (Matrix.submatrix_mul_equiv (U : Matrix (Fin 2) (Fin 2) ℂ)
      (V : Matrix (Fin 2) (Fin 2) ℂ) fin1BoolEquivFin2 fin1BoolEquivFin2 fin1BoolEquivFin2).symm

/-- Canonical multiplicative isomorphism `U(4) ≃* Cslib.Quantum.Gate 2`. -/
noncomputable def gate2OfUnitary : Matrix.unitaryGroup (Fin 4) ℂ ≃* Cslib.Quantum.Gate 2 where
  toFun V :=
    ⟨(V : Matrix (Fin 4) (Fin 4) ℂ).submatrix fin2BoolEquivFin4 fin2BoolEquivFin4,
      Matrix.submatrix_equiv_mem_unitary.mpr V.2⟩
  invFun G :=
    ⟨(G : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ).submatrix fin2BoolEquivFin4.symm
        fin2BoolEquivFin4.symm,
      Matrix.submatrix_equiv_mem_unitary.mpr G.2⟩
  left_inv V := Subtype.ext <| by ext i j; simp
  right_inv G := Subtype.ext <| by ext i j; simp
  map_mul' U V := Subtype.ext <| by
    simp only [Submonoid.coe_mul]
    exact (Matrix.submatrix_mul_equiv (U : Matrix (Fin 4) (Fin 4) ℂ)
      (V : Matrix (Fin 4) (Fin 4) ℂ) fin2BoolEquivFin4 fin2BoolEquivFin4 fin2BoolEquivFin4).symm

lemma gate1OfUnitary_apply (U : Matrix.unitaryGroup (Fin 2) ℂ) (y x : Fin 1 → Bool) :
    (gate1OfUnitary U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      (U : Matrix (Fin 2) (Fin 2) ℂ) (fin1BoolEquivFin2 y) (fin1BoolEquivFin2 x) := by
  rfl

lemma gate2OfUnitary_apply (V : Matrix.unitaryGroup (Fin 4) ℂ) (y x : Fin 2 → Bool) :
    (gate2OfUnitary V : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      (V : Matrix (Fin 4) (Fin 4) ℂ) (fin2BoolEquivFin4 y) (fin2BoolEquivFin4 x) := by
  rfl

/-- Scalar phase multiplication on `Cslib.Quantum.Gate k`. -/
@[expose] noncomputable def phaseMulGate {k : ℕ} (γ : ℝ) (G : Cslib.Quantum.Gate k) :
    Cslib.Quantum.Gate k :=
  ⟨Complex.exp (Complex.I * (γ : ℂ)) • (G : Matrix (Fin k → Bool) (Fin k → Bool) ℂ),
    exp_I_smul_mem_unitaryGroup γ G.2⟩

/-- Single-qubit `π`-rotation gate `Π(v)` as a `Cslib.Quantum.Gate 1`. -/
@[expose] noncomputable def piRotGate {v : Fin 3 → ℝ} (hv : IsUnitVec v) : Cslib.Quantum.Gate 1 :=
  gate1OfUnitary ⟨piRot v, piRot_mem_unitaryGroup hv⟩

/-- Spherical-coordinate `π`-rotation gate `Π(θ, φ)` as a `Cslib.Quantum.Gate 1`. -/
@[expose] noncomputable def piRotSphGate (θ φ : ℝ) : Cslib.Quantum.Gate 1 :=
  piRotGate (isUnitVec_sphVec θ φ)

/-- Single-qubit Bloch rotation gate `R_v(λ)` as a `Cslib.Quantum.Gate 1`. -/
@[expose] noncomputable def blochRotGate {v : Fin 3 → ℝ} (hv : IsUnitVec v) (lam : ℝ) :
    Cslib.Quantum.Gate 1 :=
  gate1OfUnitary ⟨blochRot v lam, blochRot_mem_unitaryGroup hv lam⟩

/-- Single-qubit `R_x̂(λ)` gate. -/
@[expose] noncomputable def rotXGate (lam : ℝ) : Cslib.Quantum.Gate 1 :=
  blochRotGate isUnitVec_eX lam

/-- Single-qubit `R_ŷ(λ)` gate. -/
@[expose] noncomputable def rotYGate (lam : ℝ) : Cslib.Quantum.Gate 1 :=
  blochRotGate isUnitVec_eY lam

/-- Single-qubit `R_ẑ(λ)` gate. -/
@[expose] noncomputable def rotZGate (lam : ℝ) : Cslib.Quantum.Gate 1 :=
  blochRotGate isUnitVec_eZ lam

/-- Single-qubit phase gate `P(λ)` as a `Cslib.Quantum.Gate 1`. -/
@[expose] noncomputable def phaseGateU (lam : ℝ) : Cslib.Quantum.Gate 1 :=
  gate1OfUnitary ⟨phaseGate lam, phaseGate_mem_unitaryGroup lam⟩

/-- Single-qubit `S = P(π/2)` gate. -/
@[expose] noncomputable def gateSU : Cslib.Quantum.Gate 1 :=
  phaseGateU (Real.pi / 2)

/-- Single-qubit `T = P(π/4)` gate (proved equal to `Cslib.Quantum.Gate.phaseT`). -/
@[expose] noncomputable def gateTU : Cslib.Quantum.Gate 1 :=
  phaseGateU (Real.pi / 4)

/-- Single-qubit `Π_S = Π(π/2, π/4)` gate. -/
@[expose] noncomputable def piRotSGate : Cslib.Quantum.Gate 1 :=
  piRotSphGate (Real.pi / 2) (Real.pi / 4)

/-- Single-qubit `Π_T = Π(π/2, π/8)` gate. -/
@[expose] noncomputable def piRotTGate : Cslib.Quantum.Gate 1 :=
  piRotSphGate (Real.pi / 2) (Real.pi / 8)

lemma piRotGate_eX_eq_not : piRotGate isUnitVec_eX = Cslib.Quantum.Gate.not := by
  apply Subtype.ext
  ext y x
  rw [piRotGate, gate1OfUnitary_apply, Cslib.Quantum.Gate.not_apply]
  have hy : y = (fun _ => y 0) := funext fun i => by fin_cases i; rfl
  cases hy0 : y 0 <;> cases hx0 : x 0 <;>
    simp [fin1BoolEquivFin2, piRot_apply, eX, hy0, hx0, funext_iff]

lemma piRotGate_eZ_eq_pauliZ : piRotGate isUnitVec_eZ = Cslib.Quantum.Gate.pauliZ := by
  apply Subtype.ext
  ext y x
  rw [piRotGate, gate1OfUnitary_apply, Cslib.Quantum.Gate.pauliZ_apply]
  cases hy0 : y 0 <;> cases hx0 : x 0 <;>
    simp [fin1BoolEquivFin2, piRot_apply, eZ, hy0, hx0]

lemma piRotGate_eH_eq_hadamard : piRotGate isUnitVec_eH = Cslib.Quantum.Gate.hadamard := by
  apply Subtype.ext
  ext y x
  rw [piRotGate, gate1OfUnitary_apply, Cslib.Quantum.Gate.hadamard_apply]
  cases hy0 : y 0 <;> cases hx0 : x 0 <;>
    simp [fin1BoolEquivFin2, piRot_apply, eH, hy0, hx0]

lemma gateTU_eq_phaseT : gateTU = Cslib.Quantum.Gate.phaseT := by
  apply Subtype.ext
  ext y x
  rw [gateTU, phaseGateU, gate1OfUnitary_apply, Cslib.Quantum.Gate.phaseT_apply]
  cases hy0 : y 0 <;> cases hx0 : x 0 <;>
    simp [fin1BoolEquivFin2, phaseGate, hy0, hx0]

lemma piRotGate_mul_self {v : Fin 3 → ℝ} (hv : IsUnitVec v) :
    piRotGate hv * piRotGate hv = 1 := by
  rw [piRotGate, ← map_mul]
  convert map_one gate1OfUnitary
  exact Subtype.ext (piRot_mul_self hv)

lemma piRotGate_isHermitian {v : Fin 3 → ℝ} (hv : IsUnitVec v) :
    (piRotGate hv : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ).IsHermitian := by
  ext y x
  change star ((piRot v) (fin1BoolEquivFin2 x) (fin1BoolEquivFin2 y)) =
    (piRot v) (fin1BoolEquivFin2 y) (fin1BoolEquivFin2 x)
  exact congrFun (congrFun (piRot_isHermitian v) (fin1BoolEquivFin2 y)) (fin1BoolEquivFin2 x)

/-! ### Wire embeddings, placement, and multi-controlled operators -/

/-- Wire embedding for a single target qubit `t : Fin n`. -/
@[expose] def wire1 {n : ℕ} (t : Fin n) : Fin 1 ↪ Fin n where
  toFun _ := t
  inj' i j _ := Subsingleton.elim i j

/-- Wire embedding for two distinct qubits `q₁, q₂ : Fin n`. -/
@[expose] def wire2 {n : ℕ} (q₁ q₂ : Fin n) (h : q₁ ≠ q₂) : Fin 2 ↪ Fin n where
  toFun i := if i = 0 then q₁ else q₂
  inj' i j hij := by
    fin_cases i <;> fin_cases j <;> simp_all

/-- Wire embedding for three pairwise distinct qubits `q₁, q₂, q₃ : Fin n`. -/
@[expose] def wire3 {n : ℕ} (q₁ q₂ q₃ : Fin n) (h₁₂ : q₁ ≠ q₂) (h₁₃ : q₁ ≠ q₃)
    (h₂₃ : q₂ ≠ q₃) : Fin 3 ↪ Fin n where
  toFun := ![q₁, q₂, q₃]
  inj' i j hij := by
    fin_cases i <;> fin_cases j <;> simp_all

lemma wire1_apply {n : ℕ} (t : Fin n) (i : Fin 1) : wire1 t i = t := rfl

lemma wire2_apply_zero {n : ℕ} (q₁ q₂ : Fin n) (h : q₁ ≠ q₂) : wire2 q₁ q₂ h 0 = q₁ := rfl

lemma wire2_apply_one {n : ℕ} (q₁ q₂ : Fin n) (h : q₁ ≠ q₂) : wire2 q₁ q₂ h 1 = q₂ := rfl

/-- Single-qubit gate `[U]_t` acting on qubit `t` of an `n`-qubit register. -/
@[expose] noncomputable def place1 {n : ℕ} (t : Fin n) :
    Cslib.Quantum.Gate 1 →* Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  Cslib.Quantum.place (wire1 t)

/-- Two-qubit gate `V` placed on distinct wires `(q₁, q₂)` of an `n`-qubit register. -/
@[expose] noncomputable def place2 {n : ℕ} (q₁ q₂ : Fin n) (h : q₁ ≠ q₂) :
    Cslib.Quantum.Gate 2 →* Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  Cslib.Quantum.place (wire2 q₁ q₂ h)

lemma place1_apply {n : ℕ} (t : Fin n) (U : Cslib.Quantum.Gate 1) (y x : Fin n → Bool) :
    (place1 t U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if ∀ j, j ≠ t → y j = x j then
        (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y t) (fun _ => x t)
      else 0 := by
  rw [place1, Cslib.Quantum.place_apply]
  have hiff : (∀ j : Fin n, (¬∃ i : Fin 1, wire1 t i = j) → y j = x j) ↔
      (∀ j : Fin n, j ≠ t → y j = x j) := by
    refine forall_congr' fun j => imp_congr_left ?_
    constructor
    · intro hn hj; exact hn ⟨0, hj.symm⟩
    · rintro hj ⟨i, hi⟩; exact hj hi.symm
  rw [if_congr hiff rfl rfl]
  rfl

lemma place2_apply {n : ℕ} (q₁ q₂ : Fin n) (h : q₁ ≠ q₂) (V : Cslib.Quantum.Gate 2)
    (y x : Fin n → Bool) :
    (place2 q₁ q₂ h V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if ∀ j, j ≠ q₁ → j ≠ q₂ → y j = x j then
        (V : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) ![y q₁, y q₂] ![x q₁, x q₂]
      else 0 := by
  rw [place2, Cslib.Quantum.place_apply]
  have hiff : (∀ j : Fin n, (¬∃ i : Fin 2, wire2 q₁ q₂ h i = j) → y j = x j) ↔
      (∀ j : Fin n, j ≠ q₁ → j ≠ q₂ → y j = x j) := by
    refine forall_congr' fun j => ?_
    have hnot : (¬∃ i : Fin 2, wire2 q₁ q₂ h i = j) ↔ (j ≠ q₁ ∧ j ≠ q₂) := by
      constructor
      · intro hn; exact ⟨fun hj => hn ⟨0, hj.symm⟩, fun hj => hn ⟨1, hj.symm⟩⟩
      · rintro ⟨h1, h2⟩ ⟨i, hi⟩; fin_cases i
        · exact h1 hi.symm
        · exact h2 hi.symm
    rw [hnot, and_imp]
  have hcomp (z : Fin n → Bool) : z ∘ wire2 q₁ q₂ h = ![z q₁, z q₂] := by
    funext i; fin_cases i <;> rfl
  rw [if_congr hiff rfl rfl, hcomp y, hcomp x]

/-- `CNOT` gate `[X]^c_t` with control `c` and target `t` (`c ≠ t`). -/
@[expose] noncomputable def cnotAt {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  place2 c t h Cslib.Quantum.Gate.cnot

/-- `SWAP` gate on two qubits as a `Cslib.Quantum.Gate 2`. -/
@[expose] noncomputable def swapGate : Cslib.Quantum.Gate 2 :=
  Cslib.Quantum.Gate.ofInvolutive (fun x i => x (1 - i)) fun x => by
    funext i; fin_cases i <;> rfl

/-- `SWAP` gate placed on distinct wires `(q₁, q₂)` of an `n`-qubit register. -/
@[expose] noncomputable def swapAt {n : ℕ} (q₁ q₂ : Fin n) (h : q₁ ≠ q₂) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  place2 q₁ q₂ h swapGate

/-- Multi-controlled single-qubit operator `[U]^C_t` applying `U` on qubit `t` when every control
qubit in `C` is `|1⟩`, and the identity otherwise (`t ∉ C`). -/
noncomputable def multiCtrl {n : ℕ} (C : Finset (Fin n)) (t : Fin n) (ht : t ∉ C) :
    Cslib.Quantum.Gate 1 →* Matrix.unitaryGroup (Fin n → Bool) ℂ where
  toFun U :=
    ⟨Matrix.of fun y x =>
        if ∀ j, j ≠ t → y j = x j then
          if ∀ c ∈ C, x c = true then
            (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y t) (fun _ => x t)
          else if y t = x t then 1 else 0
        else 0, by
      let uMat : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ := U
      have hU : uMat * star uMat = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
      have hunit (a b : Bool) :
          uMat (fun _ => a) (fun _ => true) * star (uMat (fun _ => b) (fun _ => true)) +
            uMat (fun _ => a) (fun _ => false) * star (uMat (fun _ => b) (fun _ => false)) =
            if a = b then 1 else 0 := by
        have h1 := congrFun (congrFun hU (fun _ => a)) (fun _ => b)
        rw [Matrix.mul_apply, Matrix.one_apply] at h1
        simp only [Matrix.star_apply] at h1
        have heq1 : ((fun _ : Fin 1 => a) = fun _ => b) ↔ a = b :=
          ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
        let eqv1 : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
        have hsum1 : (∑ z : Fin 1 → Bool, uMat (fun _ => a) z * star (uMat (fun _ => b) z)) =
            uMat (fun _ => a) (fun _ => true) * star (uMat (fun _ => b) (fun _ => true)) +
              uMat (fun _ => a) (fun _ => false) * star (uMat (fun _ => b) (fun _ => false)) := by
          rw [← Fintype.sum_equiv eqv1
            (fun r => uMat (fun _ => a) (fun _ => r) * star (uMat (fun _ => b) (fun _ => r))) _
            (fun _ => rfl), Fintype.sum_bool]
        rw [← hsum1]
        exact h1.trans (if_congr heq1 rfl rfl)
      rw [Matrix.mem_unitaryGroup_iff]
      ext y x
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [Matrix.star_apply, Matrix.of_apply]
      by_cases hoff : ∀ j, j ≠ t → y j = x j
      · have hsum :
            (∑ z : Fin n → Bool,
              (if ∀ j, j ≠ t → y j = z j then
                if ∀ c ∈ C, z c = true then uMat (fun _ => y t) (fun _ => z t)
                else if y t = z t then 1 else 0
              else 0) *
              star (if ∀ j, j ≠ t → x j = z j then
                if ∀ c ∈ C, z c = true then uMat (fun _ => x t) (fun _ => z t)
                else if x t = z t then 1 else 0
              else 0)) =
            ∑ b : Bool,
              (if ∀ c ∈ C, Function.update x t b c = true then
                uMat (fun _ => y t) (fun _ => b)
              else if y t = b then 1 else 0) *
              star (if ∀ c ∈ C, Function.update x t b c = true then
                uMat (fun _ => x t) (fun _ => b)
              else if x t = b then 1 else 0) := by
          rw [← Finset.sum_subset (s₁ := {Function.update x t true, Function.update x t false})
            (Finset.subset_univ _)]
          · have hne : Function.update x t true ≠ Function.update x t false := by
              intro h; have := congrFun h t; simp at this
            rw [Finset.sum_pair hne, Fintype.sum_bool]
            have h1t : ∀ j, j ≠ t → y j = Function.update x t true j := fun j hj => by
              rw [Function.update_of_ne hj]; exact hoff j hj
            have h1f : ∀ j, j ≠ t → y j = Function.update x t false j := fun j hj => by
              rw [Function.update_of_ne hj]; exact hoff j hj
            have h2t : ∀ j, j ≠ t → x j = Function.update x t true j := fun j hj => by
              rw [Function.update_of_ne hj]
            have h2f : ∀ j, j ≠ t → x j = Function.update x t false j := fun j hj => by
              rw [Function.update_of_ne hj]
            simp only [eq_true h1t, eq_true h1f, eq_true h2t, eq_true h2f, ↓reduceIte,
              Function.update_self]
          · intro z _ hz
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
            have hnot : ¬ (∀ j, j ≠ t → x j = z j) := by
              intro hxz
              cases hzt : z t
              · apply hz.2
                funext j
                by_cases hj : j = t
                · subst hj; simp [hzt]
                · rw [Function.update_of_ne hj]; exact (hxz j hj).symm
              · apply hz.1
                funext j
                by_cases hj : j = t
                · subst hj; simp [hzt]
                · rw [Function.update_of_ne hj]; exact (hxz j hj).symm
            simp only [eq_false hnot, ↓reduceIte, star_zero, mul_zero]
        rw [hsum, Fintype.sum_bool]
        have hCeq (b : Bool) :
            (∀ c ∈ C, Function.update x t b c = true) ↔ (∀ c ∈ C, x c = true) :=
          forall₂_congr fun c hc => by
            have hct : c ≠ t := fun h => by subst h; exact ht hc
            rw [Function.update_of_ne hct]
        have hyx : (y = x) ↔ (y t = x t) := by
          constructor
          · intro h; rw [h]
          · intro h; funext j; by_cases hj : j = t
            · subst hj; exact h
            · exact hoff j hj
        rw [if_congr hyx rfl rfl]
        simp only [hCeq]
        by_cases hC : ∀ c ∈ C, x c = true
        · simp only [eq_true hC, ↓reduceIte]
          exact hunit (y t) (x t)
        · simp only [eq_false hC, ↓reduceIte]
          cases y t <;> cases x t <;> simp
      · have hyx : y ≠ x := fun h => hoff (fun j _ => congrFun h j)
        simp only [hyx, ↓reduceIte]
        refine Finset.sum_eq_zero fun z _ => ?_
        by_cases hyz : ∀ j, j ≠ t → y j = z j
        · have hxz : ¬ (∀ j, j ≠ t → x j = z j) := fun h =>
            hoff fun j hj => (hyz j hj).trans (h j hj).symm
          simp only [eq_false hxz, ↓reduceIte, star_zero, mul_zero]
        · simp only [eq_false hyz, ↓reduceIte, zero_mul]⟩
  map_one' := Subtype.ext <| by
    ext y x
    simp only [Matrix.of_apply, Submonoid.coe_one, Matrix.one_apply]
    by_cases hyx : y = x
    · subst hyx; simp
    · simp only [hyx, ↓reduceIte]
      by_cases hoff : ∀ j, j ≠ t → y j = x j
      · have hne : y t ≠ x t := fun h =>
          hyx (funext fun j => if hj : j = t then hj ▸ h else hoff j hj)
        have hne1 : (fun _ : Fin 1 => y t) ≠ (fun _ => x t) := fun h => hne (congrFun h 0)
        simp [hne, hne1]
      · simp only [eq_false hoff, ↓reduceIte]
  map_mul' U V := Subtype.ext <| by
    ext y x
    simp only [Submonoid.coe_mul, Matrix.mul_apply, Matrix.of_apply]
    by_cases hoff : ∀ j, j ≠ t → y j = x j
    · simp only [eq_true hoff, ↓reduceIte]
      rw [← Finset.sum_subset (s₁ := {Function.update x t true, Function.update x t false})
        (Finset.subset_univ _)]
      · have hne : Function.update x t true ≠ Function.update x t false := by
          intro h; have := congrFun h t; simp at this
        rw [Finset.sum_pair hne]
        have h1t : ∀ j, j ≠ t → y j = Function.update x t true j := fun j hj => by
          rw [Function.update_of_ne hj]; exact hoff j hj
        have h1f : ∀ j, j ≠ t → y j = Function.update x t false j := fun j hj => by
          rw [Function.update_of_ne hj]; exact hoff j hj
        have h2t : ∀ j, j ≠ t → Function.update x t true j = x j := fun j hj =>
          Function.update_of_ne hj _ _
        have h2f : ∀ j, j ≠ t → Function.update x t false j = x j := fun j hj =>
          Function.update_of_ne hj _ _
        have hCeq (b : Bool) :
            (∀ c ∈ C, Function.update x t b c = true) ↔ (∀ c ∈ C, x c = true) :=
          forall₂_congr fun c hc => by
            have hct : c ≠ t := fun h => by subst h; exact ht hc
            rw [Function.update_of_ne hct]
        simp only [eq_true h1t, eq_true h1f, eq_true h2t, eq_true h2f, ↓reduceIte, hCeq,
          Function.update_self]
        by_cases hC : ∀ c ∈ C, x c = true
        · simp only [eq_true hC, ↓reduceIte]
          have hsum : ∀ f : (Fin 1 → Bool) → ℂ,
              (∑ j, f j) = f (fun _ => true) + f (fun _ => false) := fun f => by
            let eqv1 : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
            rw [← Fintype.sum_equiv eqv1 (fun b => f (fun _ => b)) f (fun _ => rfl),
              Fintype.sum_bool]
          exact hsum (fun z => (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y t) z *
            (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) z (fun _ => x t))
        · simp only [eq_false hC, ↓reduceIte]
          cases y t <;> cases x t <;> simp
      · intro z _ hz
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        have hnot : ¬ (∀ j, j ≠ t → z j = x j) := by
          intro hzx
          cases hzt : z t
          · apply hz.2; funext j; by_cases hj : j = t
            · subst hj; simp [hzt]
            · rw [Function.update_of_ne hj]; exact hzx j hj
          · apply hz.1; funext j; by_cases hj : j = t
            · subst hj; simp [hzt]
            · rw [Function.update_of_ne hj]; exact hzx j hj
        simp only [eq_false hnot, ↓reduceIte, mul_zero]
    · simp only [eq_false hoff, ↓reduceIte]
      refine (Finset.sum_eq_zero fun z _ => ?_).symm
      by_cases hyz : ∀ j, j ≠ t → y j = z j
      · have hzx : ¬ (∀ j, j ≠ t → z j = x j) := fun h =>
          hoff fun j hj => (hyz j hj).trans (h j hj)
        simp only [eq_false hzx, ↓reduceIte, mul_zero]
      · simp only [eq_false hyz, ↓reduceIte, zero_mul]

lemma multiCtrl_apply {n : ℕ} (C : Finset (Fin n)) (t : Fin n) (ht : t ∉ C)
    (U : Cslib.Quantum.Gate 1) (y x : Fin n → Bool) :
    (multiCtrl C t ht U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if ∀ j, j ≠ t → y j = x j then
        if ∀ c ∈ C, x c = true then
          (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y t) (fun _ => x t)
        else if y t = x t then 1 else 0
      else 0 := by
  rfl

/-- Single-controlled single-qubit gate `[U]^c_t` (`c ≠ t`). -/
@[expose] noncomputable def ctrl1 {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    Cslib.Quantum.Gate 1 →* Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  multiCtrl {c} t (by simp [h.symm])

lemma ctrl1_eq_place2_controlled {n : ℕ} (c t : Fin n) (h : c ≠ t) (U : Cslib.Quantum.Gate 1) :
    ctrl1 c t h U = place2 c t h (Cslib.Quantum.Gate.controlled U) := by
  apply Subtype.ext
  ext y x
  rw [ctrl1, multiCtrl_apply, place2_apply, Cslib.Quantum.Gate.controlled_apply]
  simp only [Finset.mem_singleton, forall_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  by_cases hoff : ∀ j, j ≠ t → y j = x j
  · have hyc : y c = x c := hoff c h
    have hoff2 : ∀ j, j ≠ c → j ≠ t → y j = x j := fun j _ hjt => hoff j hjt
    simp only [eq_true hoff, eq_true hoff2, eq_true hyc, ↓reduceIte]
  · simp only [eq_false hoff, ↓reduceIte]
    by_cases hoff2 : ∀ j, j ≠ c → j ≠ t → y j = x j
    · have hyc : y c ≠ x c := by
        intro hyc; apply hoff; intro j hjt
        by_cases hjc : j = c
        · exact hjc ▸ hyc
        · exact hoff2 j hjc hjt
      simp only [eq_true hoff2, eq_false hyc, ↓reduceIte]
    · simp only [eq_false hoff2, ↓reduceIte]

lemma ctrl1_not_eq_cnotAt {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    ctrl1 c t h Cslib.Quantum.Gate.not = cnotAt c t h := by
  rw [ctrl1_eq_place2_controlled, cnotAt]
  congr 1
  apply Subtype.ext
  ext y x
  rw [Cslib.Quantum.Gate.controlled_apply, Cslib.Quantum.Gate.cnot_apply,
    Cslib.Quantum.Gate.not_apply]
  have hfun : (y = Function.update x 1 (x 1 ^^ x 0)) ↔
      (y 0 = x 0 ∧ y 1 = (x 1 ^^ x 0)) := by
    simp [funext_iff, Fin.forall_fin_two]
  rw [if_congr hfun rfl rfl]
  cases y 0 <;> cases x 0 <;> cases y 1 <;> cases x 1 <;> simp [funext_iff]

/-- Controlled two-qubit gate `[V]^0_{1,2}` as a `Cslib.Quantum.Gate 3` (control on wire `0`,
target `V` on wires `1, 2`). -/
noncomputable def controlled2 (V : Cslib.Quantum.Gate 2) : Cslib.Quantum.Gate 3 :=
  ⟨Matrix.of fun y x =>
      if y 0 = x 0 then
        if x 0 then
          (V : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) ![y 1, y 2] ![x 1, x 2]
        else if y 1 = x 1 ∧ y 2 = x 2 then 1 else 0
      else 0, by
    let vMat : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ := V
    have hV : vMat * star vMat = 1 := Matrix.mem_unitaryGroup_iff.mp V.2
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    let eqv : (Fin 3 → Bool) ≃ Bool × (Fin 2 → Bool) :=
      { toFun := fun z => (z 0, ![z 1, z 2])
        invFun := fun p i => match i with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2 0 | ⟨2, _⟩ => p.2 1
        left_inv := fun z => by funext i; fin_cases i <;> rfl
        right_inv := fun p => by
          ext
          · rfl
          · rename_i i; fin_cases i <;> rfl }
    have hsum :
        (∑ z : Fin 3 → Bool,
          (if y 0 = z 0 then
            if z 0 then vMat ![y 1, y 2] ![z 1, z 2]
            else if y 1 = z 1 ∧ y 2 = z 2 then 1 else 0
          else 0) *
          star (if x 0 = z 0 then
            if z 0 then vMat ![x 1, x 2] ![z 1, z 2]
            else if x 1 = z 1 ∧ x 2 = z 2 then 1 else 0
          else 0)) =
        ∑ b : Bool, ∑ w : Fin 2 → Bool,
          (if y 0 = b then
            if b then vMat ![y 1, y 2] w
            else if y 1 = w 0 ∧ y 2 = w 1 then 1 else 0
          else 0) *
          star (if x 0 = b then
            if b then vMat ![x 1, x 2] w
            else if x 1 = w 0 ∧ x 2 = w 1 then 1 else 0
          else 0) := by
      refine (Fintype.sum_equiv eqv _ (fun p =>
        (if y 0 = p.1 then
          if p.1 then vMat ![y 1, y 2] p.2
          else if y 1 = p.2 0 ∧ y 2 = p.2 1 then 1 else 0
        else 0) *
        star (if x 0 = p.1 then
          if p.1 then vMat ![x 1, x 2] p.2
          else if x 1 = p.2 0 ∧ x 2 = p.2 1 then 1 else 0
        else 0)) (fun _ => rfl)).trans (Fintype.sum_prod_type _)
    rw [hsum, Fintype.sum_bool]
    have hyx : (y = x) ↔ (y 0 = x 0 ∧ y 1 = x 1 ∧ y 2 = x 2) := by
      simp [funext_iff, Fin.forall_fin_succ]
    rw [if_congr hyx rfl rfl]
    by_cases hy0 : y 0 = true <;> by_cases hx0 : x 0 = true
    · simp only [hy0, hx0, ↓reduceIte, Bool.true_eq_false, zero_mul, Finset.sum_const_zero,
        add_zero, true_and]
      have h1 := congrFun (congrFun hV ![y 1, y 2]) ![x 1, x 2]
      rw [Matrix.mul_apply, Matrix.one_apply] at h1
      simp only [Matrix.star_apply] at h1
      have h2 : (![y 1, y 2] = ![x 1, x 2]) ↔ (y 1 = x 1 ∧ y 2 = x 2) := by
        simp [funext_iff, Fin.forall_fin_two]
      exact h1.trans (if_congr h2 rfl rfl)
    · simp [hy0, hx0]
    · simp [hy0, hx0]
    · simp only [Bool.not_eq_true] at hy0 hx0
      simp only [hy0, hx0, ↓reduceIte, Bool.false_eq_true, zero_mul, Finset.sum_const_zero,
        zero_add, true_and]
      have hpair (w : Fin 2 → Bool) : (y 1 = w 0 ∧ y 2 = w 1) ↔ (w = ![y 1, y 2]) := by
        simp [funext_iff, Fin.forall_fin_two, eq_comm]
      have hpairx (w : Fin 2 → Bool) : (x 1 = w 0 ∧ x 2 = w 1) ↔ (w = ![x 1, x 2]) := by
        simp [funext_iff, Fin.forall_fin_two, eq_comm]
      simp only [hpair, hpairx, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      have h2 : (![y 1, y 2] = ![x 1, x 2]) ↔ (y 1 = x 1 ∧ y 2 = x 2) := by
        simp [funext_iff, Fin.forall_fin_two]
      by_cases h : y 1 = x 1 ∧ y 2 = x 2
      · simp [h]
      · simp [h, show ![y 1, y 2] ≠ ![x 1, x 2] from fun heq => h (h2.mp heq)]⟩

lemma controlled2_apply (V : Cslib.Quantum.Gate 2) (y x : Fin 3 → Bool) :
    (controlled2 V : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y x =
      if y 0 = x 0 then
        if x 0 then
          (V : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) ![y 1, y 2] ![x 1, x 2]
        else if y 1 = x 1 ∧ y 2 = x 2 then 1 else 0
      else 0 := by
  rfl

/-- Controlled two-qubit gate `[V]^c_{t₁, t₂}` on an `n`-qubit register with distinct control `c`
and target qubits `t₁, t₂`. -/
@[expose] noncomputable def ctrl2 {n : ℕ} (c t₁ t₂ : Fin n) (h₁ : c ≠ t₁) (h₂ : c ≠ t₂)
    (h₁₂ : t₁ ≠ t₂) (V : Cslib.Quantum.Gate 2) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  Cslib.Quantum.place (wire3 c t₁ t₂ h₁ h₂ h₁₂) (controlled2 V)

/-! ### Circuit predicates, LNN connectivity, and gate counting -/

/-- A circuit `C` implements a unitary `U` up to a global phase `e^{iγ}`. -/
@[expose] def ImplementedUpToPhase {n : ℕ} (C : Cslib.Quantum.Circuit n)
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) : Prop :=
  ∃ γ : ℝ, (C.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
    Complex.exp (Complex.I * (γ : ℂ)) • (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)

/-- A placed gate is a `CNOT` gate (on some pair of distinct wires). -/
@[expose] def IsCNOTGate {n : ℕ} (g : Cslib.Quantum.PlacedGate n) : Prop :=
  ∃ h : g.arity = 2, h ▸ g.gate = Cslib.Quantum.Gate.cnot

/-- A placed gate is a single-qubit gate (`arity = 1`). -/
@[expose] def IsSingleQubitGate {n : ℕ} (g : Cslib.Quantum.PlacedGate n) : Prop :=
  g.arity = 1

/-- A placed gate is an `R_ŷ(θ)` rotation gate for some `θ : ℝ`. -/
@[expose] def IsRotYGate {n : ℕ} (g : Cslib.Quantum.PlacedGate n) : Prop :=
  ∃ (h : g.arity = 1) (θ : ℝ), h ▸ g.gate = rotYGate θ

/-- A placed gate is an `R_ẑ(θ)` rotation gate for some `θ : ℝ`. -/
@[expose] def IsRotZGate {n : ℕ} (g : Cslib.Quantum.PlacedGate n) : Prop :=
  ∃ (h : g.arity = 1) (θ : ℝ), h ▸ g.gate = rotZGate θ

/-- A placed gate is a Bloch rotation gate `R_v(λ)` for some unit axis `v` and angle `λ`. -/
@[expose] def IsBlochRotGate {n : ℕ} (g : Cslib.Quantum.PlacedGate n) : Prop :=
  ∃ (h : g.arity = 1) (v : Fin 3 → ℝ) (hv : IsUnitVec v) (lam : ℝ),
    h ▸ g.gate = blochRotGate hv lam

/-- A placed gate is a `π`-rotation gate `Π(v)` for some unit axis `v`. -/
@[expose] def IsPiRotGate {n : ℕ} (g : Cslib.Quantum.PlacedGate n) : Prop :=
  ∃ (h : g.arity = 1) (v : Fin 3 → ℝ) (hv : IsUnitVec v),
    h ▸ g.gate = piRotGate hv

/-- A circuit uses only single-qubit gates and `CNOT` gates. -/
@[expose] def UsesOnlySingleQubitAndCNOT {n : ℕ} (C : Cslib.Quantum.Circuit n) : Prop :=
  ∀ g ∈ C, IsSingleQubitGate g ∨ IsCNOTGate g

/-- A circuit satisfies Linear Nearest Neighbor (LNN) connectivity: every gate has arity `1` or
`2`, and every 2-qubit gate acts on adjacent wires `|w(0) - w(1)| = 1`. -/
@[expose] def IsLNN {n : ℕ} (C : Cslib.Quantum.Circuit n) : Prop :=
  ∀ g ∈ C, g.arity = 1 ∨
    ∃ h : g.arity = 2,
      Int.natAbs ((g.wires (h.symm ▸ (0 : Fin 2)) : ℤ) -
        (g.wires (h.symm ▸ (1 : Fin 2)) : ℤ)) = 1

/-- Number of gates in `C` satisfying a predicate `P` (using classical decidability). -/
@[expose] noncomputable def gateCount {n : ℕ} (P : Cslib.Quantum.PlacedGate n → Prop)
    (C : Cslib.Quantum.Circuit n) : ℕ :=
  let _ := Classical.decPred P
  C.countP (fun g => decide (P g))

/-- Number of `CNOT` gates in `C`. -/
@[expose] noncomputable def cnotCount {n : ℕ} (C : Cslib.Quantum.Circuit n) : ℕ :=
  gateCount IsCNOTGate C

/-- Helper constructor for a placed single-qubit gate. -/
@[expose] def mkGate1 {n : ℕ} (t : Fin n) (U : Cslib.Quantum.Gate 1) :
    Cslib.Quantum.PlacedGate n :=
  ⟨1, U, wire1 t⟩

/-- Helper constructor for a placed `CNOT` gate on `(c, t)`. -/
@[expose] noncomputable def mkCNOT {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    Cslib.Quantum.PlacedGate n :=
  ⟨2, Cslib.Quantum.Gate.cnot, wire2 c t h⟩

/-- A two-qubit unitary `U` can be implemented using one `CNOT` gate (and arbitrary single-qubit
gates, up to a global phase). -/
@[expose] def ImplementedWithOneCNOT (U : Matrix.unitaryGroup (Fin 2 → Bool) ℂ) : Prop :=
  ∃ C : Cslib.Quantum.Circuit 2,
    UsesOnlySingleQubitAndCNOT C ∧ cnotCount C = 1 ∧ ImplementedUpToPhase C U

lemma mkGate1_matrix {n : ℕ} (t : Fin n) (U : Cslib.Quantum.Gate 1) :
    (mkGate1 t U).matrix = place1 t U := by
  rfl

lemma mkCNOT_matrix {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    (mkCNOT c t h).matrix = cnotAt c t h := by
  rfl

lemma isCNOTGate_mkCNOT {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    IsCNOTGate (mkCNOT c t h) :=
  ⟨rfl, rfl⟩

lemma not_isCNOTGate_mkGate1 {n : ℕ} (t : Fin n) (U : Cslib.Quantum.Gate 1) :
    ¬ IsCNOTGate (mkGate1 t U) := by
  rintro ⟨h, _⟩
  exact Nat.one_ne_zero (Nat.succ.inj h).symm

lemma gateCount_nil {n : ℕ} (P : Cslib.Quantum.PlacedGate n → Prop) :
    gateCount P [] = 0 := by
  rfl

lemma gateCount_cons {n : ℕ} (P : Cslib.Quantum.PlacedGate n → Prop)
    (g : Cslib.Quantum.PlacedGate n) (C : Cslib.Quantum.Circuit n) :
    gateCount P (g :: C) =
      (let _ := Classical.decPred P; if P g then 1 else 0) + gateCount P C := by
  classical
  simp only [gateCount, List.countP_cons, decide_eq_true_eq]
  split_ifs <;> omega

lemma gateCount_append {n : ℕ} (P : Cslib.Quantum.PlacedGate n → Prop)
    (C D : Cslib.Quantum.Circuit n) :
    gateCount P (C ++ D) = gateCount P C + gateCount P D := by
  classical
  simp [gateCount, List.countP_append]

lemma place1_comm {n : ℕ} {t₁ t₂ : Fin n} (h : t₁ ≠ t₂) (U V : Cslib.Quantum.Gate 1) :
    place1 t₁ U * place1 t₂ V = place1 t₂ V * place1 t₁ U := by
  let uM : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ := U
  let vM : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ := V
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, place1_apply]
  change (∑ z : Fin n → Bool,
      (if ∀ j, j ≠ t₁ → y j = z j then uM (fun _ => y t₁) (fun _ => z t₁) else 0) *
      (if ∀ j, j ≠ t₂ → z j = x j then vM (fun _ => z t₂) (fun _ => x t₂) else 0)) =
    ∑ z : Fin n → Bool,
      (if ∀ j, j ≠ t₂ → y j = z j then vM (fun _ => y t₂) (fun _ => z t₂) else 0) *
      (if ∀ j, j ≠ t₁ → z j = x j then uM (fun _ => z t₁) (fun _ => x t₁) else 0)
  by_cases hoff : ∀ j, j ≠ t₁ → j ≠ t₂ → y j = x j
  · let zL : Fin n → Bool := Function.update x t₂ (y t₂)
    let zR : Fin n → Bool := Function.update x t₁ (y t₁)
    have hL : (∑ z : Fin n → Bool,
        (if ∀ j, j ≠ t₁ → y j = z j then uM (fun _ => y t₁) (fun _ => z t₁) else 0) *
        (if ∀ j, j ≠ t₂ → z j = x j then vM (fun _ => z t₂) (fun _ => x t₂) else 0)) =
        uM (fun _ => y t₁) (fun _ => x t₁) * vM (fun _ => y t₂) (fun _ => x t₂) := by
      rw [Finset.sum_eq_single zL]
      · have h1 : ∀ j, j ≠ t₁ → y j = zL j := fun j hj => by
          dsimp only [zL]
          by_cases hj2 : j = t₂
          · rw [hj2, Function.update_self]
          · rw [Function.update_of_ne hj2]; exact hoff j hj hj2
        have h2 : ∀ j, j ≠ t₂ → zL j = x j := fun j hj => Function.update_of_ne hj _ _
        have hzL1 : zL t₁ = x t₁ := Function.update_of_ne h _ _
        have hzL2 : zL t₂ = y t₂ := Function.update_self t₂ (y t₂) x
        simp only [eq_true h1, eq_true h2, ↓reduceIte, hzL1, hzL2]
      · intro z _ hne
        by_cases h1 : ∀ j, j ≠ t₁ → y j = z j
        · have h2 : ¬ (∀ j, j ≠ t₂ → z j = x j) := by
            intro h2; apply hne; funext j
            dsimp only [zL]
            by_cases hj2 : j = t₂
            · rw [hj2, Function.update_self]; exact (h1 t₂ h.symm).symm
            · rw [Function.update_of_ne hj2]; exact h2 j hj2
          simp only [eq_false h2, ↓reduceIte, mul_zero]
        · simp only [eq_false h1, ↓reduceIte, zero_mul]
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    have hR : (∑ z : Fin n → Bool,
        (if ∀ j, j ≠ t₂ → y j = z j then vM (fun _ => y t₂) (fun _ => z t₂) else 0) *
        (if ∀ j, j ≠ t₁ → z j = x j then uM (fun _ => z t₁) (fun _ => x t₁) else 0)) =
        vM (fun _ => y t₂) (fun _ => x t₂) * uM (fun _ => y t₁) (fun _ => x t₁) := by
      rw [Finset.sum_eq_single zR]
      · have h1 : ∀ j, j ≠ t₂ → y j = zR j := fun j hj => by
          dsimp only [zR]
          by_cases hj1 : j = t₁
          · rw [hj1, Function.update_self]
          · rw [Function.update_of_ne hj1]; exact hoff j hj1 hj
        have h2 : ∀ j, j ≠ t₁ → zR j = x j := fun j hj => Function.update_of_ne hj _ _
        have hzR1 : zR t₁ = y t₁ := Function.update_self t₁ (y t₁) x
        have hzR2 : zR t₂ = x t₂ := Function.update_of_ne h.symm _ _
        simp only [eq_true h1, eq_true h2, ↓reduceIte, hzR1, hzR2]
      · intro z _ hne
        by_cases h1 : ∀ j, j ≠ t₂ → y j = z j
        · have h2 : ¬ (∀ j, j ≠ t₁ → z j = x j) := by
            intro h2; apply hne; funext j
            dsimp only [zR]
            by_cases hj1 : j = t₁
            · rw [hj1, Function.update_self]; exact (h1 t₁ h).symm
            · rw [Function.update_of_ne hj1]; exact h2 j hj1
          simp only [eq_false h2, ↓reduceIte, mul_zero]
        · simp only [eq_false h1, ↓reduceIte, zero_mul]
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    rw [hL, hR, mul_comm]
  · have hzeroL : (∑ z : Fin n → Bool,
        (if ∀ j, j ≠ t₁ → y j = z j then uM (fun _ => y t₁) (fun _ => z t₁) else 0) *
        (if ∀ j, j ≠ t₂ → z j = x j then vM (fun _ => z t₂) (fun _ => x t₂) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases h1 : ∀ j, j ≠ t₁ → y j = z j
      · have h2 : ¬ (∀ j, j ≠ t₂ → z j = x j) := fun h2 =>
          hoff fun j hj1 hj2 => (h1 j hj1).trans (h2 j hj2)
        simp only [eq_false h2, ↓reduceIte, mul_zero]
      · simp only [eq_false h1, ↓reduceIte, zero_mul]
    have hzeroR : (∑ z : Fin n → Bool,
        (if ∀ j, j ≠ t₂ → y j = z j then vM (fun _ => y t₂) (fun _ => z t₂) else 0) *
        (if ∀ j, j ≠ t₁ → z j = x j then uM (fun _ => z t₁) (fun _ => x t₁) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases h1 : ∀ j, j ≠ t₂ → y j = z j
      · have h2 : ¬ (∀ j, j ≠ t₁ → z j = x j) := fun h2 =>
          hoff fun j hj1 hj2 => (h1 j hj2).trans (h2 j hj1)
        simp only [eq_false h2, ↓reduceIte, mul_zero]
      · simp only [eq_false h1, ↓reduceIte, zero_mul]
    rw [hzeroL, hzeroR]

private lemma sum_wire_update_eq {n : ℕ} (t : Fin n) (y x : Fin n → Bool)
    (hoff : ∀ j, j ≠ t → y j = x j) (f : (Fin n → Bool) → ℂ) :
    (∑ z : Fin n → Bool,
        (if ∀ j, j ≠ t → y j = z j then if ∀ j, j ≠ t → z j = x j then f z else 0 else 0)) =
      f (Function.update x t true) + f (Function.update x t false) := by
  rw [← Finset.sum_subset (s₁ := {Function.update x t true, Function.update x t false})
    (Finset.subset_univ _)]
  · have hne' : Function.update x t true ≠ Function.update x t false := by
      intro h; have := congrFun h t; simp at this
    rw [Finset.sum_pair hne']
    have h1 (b : Bool) : ∀ j, j ≠ t → y j = Function.update x t b j := fun j hj => by
      rw [Function.update_of_ne hj]; exact hoff j hj
    have h2 (b : Bool) : ∀ j, j ≠ t → Function.update x t b j = x j := fun j hj =>
      Function.update_of_ne hj _ _
    simp only [eq_true (h1 true), eq_true (h1 false), eq_true (h2 true), eq_true (h2 false),
      ↓reduceIte]
  · intro z _ hz
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    have hnot : ¬ (∀ j, j ≠ t → z j = x j) := by
      intro hzx
      cases hzt : z t
      · apply hz.2; funext j; by_cases hj : j = t
        · subst hj; simp [hzt]
        · rw [Function.update_of_ne hj]; exact hzx j hj
      · apply hz.1; funext j; by_cases hj : j = t
        · subst hj; simp [hzt]
        · rw [Function.update_of_ne hj]; exact hzx j hj
    simp only [eq_false hnot, ↓reduceIte, ite_self]

private lemma sum_bool_fin1 (f : (Fin 1 → Bool) → ℂ) :
    f (fun _ => true) + f (fun _ => false) = ∑ j, f j := by
  let eqv1 : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
  exact (Fintype.sum_bool (fun b => f (fun _ => b))).symm.trans
    (Fintype.sum_equiv eqv1 _ f (fun _ => rfl))

lemma place1_conj_multiCtrl {n : ℕ} (C : Finset (Fin n)) (t : Fin n) (ht : t ∉ C)
    (W U : Cslib.Quantum.Gate 1) :
    place1 t W * multiCtrl C t ht U * place1 t W⁻¹ =
      multiCtrl C t ht (W * U * W⁻¹) := by
  have hmul (A B : Cslib.Quantum.Gate 1) (y x : Fin n → Bool) :
      ((place1 t A * multiCtrl C t ht B : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
        Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
        if ∀ j, j ≠ t → y j = x j then
          if ∀ c ∈ C, x c = true then
            ((A * B : Cslib.Quantum.Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
              (fun _ => y t) (fun _ => x t)
          else (A : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y t) (fun _ => x t)
        else 0 := by
    let aM : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ := A
    let bM : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ := B
    simp only [Submonoid.coe_mul, Matrix.mul_apply, place1_apply, multiCtrl_apply]
    change (∑ z : Fin n → Bool,
        (if ∀ j, j ≠ t → y j = z j then aM (fun _ => y t) (fun _ => z t) else 0) *
        (if ∀ j, j ≠ t → z j = x j then
          if ∀ c ∈ C, x c = true then bM (fun _ => z t) (fun _ => x t)
          else if z t = x t then 1 else 0
        else 0)) = _
    by_cases hoff : ∀ j, j ≠ t → y j = x j
    · simp only [eq_true hoff, ↓reduceIte]
      have hrew : ∀ z : Fin n → Bool,
          (if ∀ j, j ≠ t → y j = z j then aM (fun _ => y t) (fun _ => z t) else 0) *
            (if ∀ j, j ≠ t → z j = x j then
              if ∀ c ∈ C, x c = true then bM (fun _ => z t) (fun _ => x t)
              else if z t = x t then 1 else 0 else 0) =
          if ∀ j, j ≠ t → y j = z j then if ∀ j, j ≠ t → z j = x j then
            aM (fun _ => y t) (fun _ => z t) *
              (if ∀ c ∈ C, x c = true then bM (fun _ => z t) (fun _ => x t)
              else if z t = x t then 1 else 0) else 0 else 0 := fun z => by
        split_ifs <;> simp
      simp_rw [hrew]
      rw [sum_wire_update_eq t y x hoff]
      simp only [Function.update_self]
      by_cases hC : ∀ c ∈ C, x c = true
      · simp only [eq_true hC, ↓reduceIte]
        exact sum_bool_fin1 (fun z => aM (fun _ => y t) z * bM z (fun _ => x t))
      · simp only [eq_false hC, ↓reduceIte]
        cases x t <;> simp [aM]
    · simp only [eq_false hoff, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hyz : ∀ j, j ≠ t → y j = z j
      · have hzx : ¬ (∀ j, j ≠ t → z j = x j) := fun h =>
          hoff fun j hj => (hyz j hj).trans (h j hj)
        simp only [eq_false hzx, ↓reduceIte, mul_zero]
      · simp only [eq_false hyz, ↓reduceIte, zero_mul]
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply, multiCtrl_apply]
  simp_rw [hmul W U, place1_apply]
  by_cases hoff : ∀ j, j ≠ t → y j = x j
  · simp only [eq_true hoff, ↓reduceIte]
    have hrew : ∀ z : Fin n → Bool,
        (if ∀ j, j ≠ t → y j = z j then
          if ∀ c ∈ C, z c = true then (W * U).val (fun _ => y t) (fun _ => z t)
          else W.val (fun _ => y t) (fun _ => z t) else 0) *
          (if ∀ j, j ≠ t → z j = x j then W⁻¹.val (fun _ => z t) (fun _ => x t) else 0) =
        if ∀ j, j ≠ t → y j = z j then if ∀ j, j ≠ t → z j = x j then
          (if ∀ c ∈ C, z c = true then (W * U).val (fun _ => y t) (fun _ => z t)
          else W.val (fun _ => y t) (fun _ => z t)) *
            W⁻¹.val (fun _ => z t) (fun _ => x t) else 0 else 0 := fun z => by
      split_ifs <;> simp
    simp_rw [hrew]
    rw [sum_wire_update_eq t y x hoff]
    have hCeq (b : Bool) :
        (∀ c ∈ C, Function.update x t b c = true) ↔ (∀ c ∈ C, x c = true) :=
      forall₂_congr fun c hc => by
        have hct : c ≠ t := fun h => by subst h; exact ht hc
        rw [Function.update_of_ne hct]
    simp only [hCeq, Function.update_self]
    by_cases hC : ∀ c ∈ C, x c = true
    · simp only [eq_true hC, ↓reduceIte]
      have hmul_rhs : (W * U * W⁻¹).val = (W * U).val * (W⁻¹).val := by rw [Submonoid.coe_mul]
      rw [hmul_rhs, Matrix.mul_apply]
      exact sum_bool_fin1 (fun z => (W * U).val (fun _ => y t) z * (W⁻¹).val z (fun _ => x t))
    · simp only [eq_false hC, ↓reduceIte]
      have hWW : (W.val * (W⁻¹).val) (fun _ => y t) (fun _ => x t) =
          if y t = x t then 1 else 0 := by
        have h1 : W.val * (W⁻¹).val = (W * W⁻¹).val := by rw [Submonoid.coe_mul]
        rw [h1, mul_inv_cancel, Submonoid.coe_one, Matrix.one_apply]
        exact if_congr ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩ rfl rfl
      rw [← hWW, Matrix.mul_apply]
      exact sum_bool_fin1 (fun z => W.val (fun _ => y t) z * (W⁻¹).val z (fun _ => x t))
  · simp only [eq_false hoff, ↓reduceIte]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hyz : ∀ j, j ≠ t → y j = z j
    · have hzx : ¬ (∀ j, j ≠ t → z j = x j) := fun h =>
        hoff fun j hj => (hyz j hj).trans (h j hj)
      simp only [eq_false hzx, ↓reduceIte, mul_zero]
    · simp only [eq_false hyz, ↓reduceIte, zero_mul]

/-! ### Semantic projection and characterization API lemmas -/

lemma eX_zero : eX 0 = 1 := rfl
lemma eX_one : eX 1 = 0 := rfl
lemma eX_two : eX 2 = 0 := rfl
lemma eY_zero : eY 0 = 0 := rfl
lemma eY_one : eY 1 = 1 := rfl
lemma eY_two : eY 2 = 0 := rfl
lemma eZ_zero : eZ 0 = 0 := rfl
lemma eZ_one : eZ 1 = 0 := rfl
lemma eZ_two : eZ 2 = 1 := rfl
lemma eH_zero : eH 0 = (Real.sqrt 2)⁻¹ := rfl
lemma eH_one : eH 1 = 0 := rfl
lemma eH_two : eH 2 = (Real.sqrt 2)⁻¹ := rfl
lemma isUnitVec_dot {v : Fin 3 → ℝ} (hv : IsUnitVec v) : v ⬝ᵥ v = 1 := hv
lemma isUnitVec_iff_sq {v : Fin 3 → ℝ} : IsUnitVec v ↔ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
  simp [IsUnitVec, dotProduct, Fin.sum_univ_three, sq]
lemma sphVec_zero_coord (θ φ : ℝ) : sphVec θ φ 0 = Real.sin θ * Real.cos φ := rfl
lemma sphVec_one_coord (θ φ : ℝ) : sphVec θ φ 1 = Real.sin θ * Real.sin φ := rfl
lemma sphVec_two_coord (θ φ : ℝ) : sphVec θ φ 2 = Real.cos θ := rfl
lemma fin1BoolEquivFin2_false : fin1BoolEquivFin2 (fun _ => false) = 0 := rfl
lemma fin1BoolEquivFin2_true : fin1BoolEquivFin2 (fun _ => true) = 1 := rfl
lemma fin1BoolEquivFin2_apply (x : Fin 1 → Bool) :
    fin1BoolEquivFin2 x = if x 0 then 1 else 0 := rfl
lemma fin2BoolEquivFin4_val (x : Fin 2 → Bool) :
    (fin2BoolEquivFin4 x : ℕ) = (if x 0 then 2 else 0) + (if x 1 then 1 else 0) := by
  cases h0 : x 0 <;> cases h1 : x 1 <;> simp [fin2BoolEquivFin4, h0, h1]
lemma fin2BoolEquivFin4_apply (x : Fin 2 → Bool) :
    fin2BoolEquivFin4 x =
      if x 0 then if x 1 then 3 else 2 else if x 1 then 1 else 0 := by
  cases h0 : x 0 <;> cases h1 : x 1 <;> simp [fin2BoolEquivFin4, h0, h1]
lemma phaseGate_apply (ϕ : ℝ) (i j : Fin 2) :
    phaseGate ϕ i j =
      if i = 0 ∧ j = 0 then 1
      else if i = 1 ∧ j = 1 then Complex.exp (Complex.I * (ϕ : ℂ)) else 0 := by
  fin_cases i <;> fin_cases j <;> rfl
lemma pauliXMat_eq_piRot_eX : pauliXMat = piRot eX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliXMat, piRot_apply, eX]
lemma rotZMat_eq_blochRot (θ : ℝ) : rotZMat θ = blochRot eZ θ := rfl
lemma rotYMat_eq_blochRot (θ : ℝ) : rotYMat θ = blochRot eY θ := rfl
lemma piRotSph_eq_piRot (θ φ : ℝ) : piRotSph θ φ = piRot (sphVec θ φ) := rfl
lemma gateS_eq_phaseGate : gateS = phaseGate (Real.pi / 2) := rfl
lemma gateT_eq_phaseGate : gateT = phaseGate (Real.pi / 4) := rfl
lemma piRotS_eq_piRotSph : piRotS = piRotSph (Real.pi / 2) (Real.pi / 4) := rfl
lemma piRotT_eq_piRotSph : piRotT = piRotSph (Real.pi / 2) (Real.pi / 8) := rfl
lemma gate1OfUnitary_symm_piRotGate {v : Fin 3 → ℝ} (hv : IsUnitVec v) :
    (gate1OfUnitary.symm (piRotGate hv) : Matrix (Fin 2) (Fin 2) ℂ) = piRot v := by
  simp [piRotGate]
lemma gate1OfUnitary_symm_blochRotGate {v : Fin 3 → ℝ} (hv : IsUnitVec v) (lam : ℝ) :
    (gate1OfUnitary.symm (blochRotGate hv lam) : Matrix (Fin 2) (Fin 2) ℂ) = blochRot v lam := by
  simp [blochRotGate]
lemma gate1OfUnitary_symm_phaseGateU (ϕ : ℝ) :
    (gate1OfUnitary.symm (phaseGateU ϕ) : Matrix (Fin 2) (Fin 2) ℂ) = phaseGate ϕ := by
  simp [phaseGateU]
lemma gate1OfUnitary_symm_phaseMulGate (ψ : ℝ) (G : Cslib.Quantum.Gate 1) :
    (gate1OfUnitary.symm (phaseMulGate ψ G) : Matrix (Fin 2) (Fin 2) ℂ) =
      Complex.exp (Complex.I * (ψ : ℂ)) •
        (gate1OfUnitary.symm G : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h : phaseMulGate ψ G = gate1OfUnitary ⟨Complex.exp (Complex.I * (ψ : ℂ)) •
      (gate1OfUnitary.symm G : Matrix (Fin 2) (Fin 2) ℂ),
      exp_I_smul_mem_unitaryGroup ψ (gate1OfUnitary.symm G).2⟩ := by
    apply Subtype.ext; ext y x
    have hG := congrFun (congrFun (congrArg Subtype.val (gate1OfUnitary.apply_symm_apply G)) y) x
    rw [gate1OfUnitary_apply] at hG ⊢
    change Complex.exp (Complex.I * (ψ : ℂ)) * G.val y x = _
    rw [← hG]; rfl
  rw [h, gate1OfUnitary.symm_apply_apply]
lemma piRotGate_val_apply {v : Fin 3 → ℝ} (hv : IsUnitVec v) (y x : Fin 1 → Bool) :
    (piRotGate hv).val y x = piRot v (fin1BoolEquivFin2 y) (fin1BoolEquivFin2 x) :=
  gate1OfUnitary_apply _ y x
lemma blochRotGate_val_apply {v : Fin 3 → ℝ} (hv : IsUnitVec v) (lam : ℝ) (y x : Fin 1 → Bool) :
    (blochRotGate hv lam).val y x = blochRot v lam (fin1BoolEquivFin2 y) (fin1BoolEquivFin2 x) :=
  gate1OfUnitary_apply _ y x
lemma phaseGateU_val_apply (ϕ : ℝ) (y x : Fin 1 → Bool) :
    (phaseGateU ϕ).val y x = phaseGate ϕ (fin1BoolEquivFin2 y) (fin1BoolEquivFin2 x) :=
  gate1OfUnitary_apply _ y x
lemma phaseMulGate_val_apply (ψ : ℝ) (G : Cslib.Quantum.Gate 1) (y x : Fin 1 → Bool) :
    (phaseMulGate ψ G).val y x = Complex.exp (Complex.I * (ψ : ℂ)) * G.val y x := rfl
lemma phaseMulGate_val (ψ : ℝ) (G : Cslib.Quantum.Gate 1) :
    (phaseMulGate ψ G).val = Complex.exp (Complex.I * (ψ : ℂ)) • G.val := rfl
lemma rotZGate_eq_blochRotGate (θ : ℝ) : rotZGate θ = blochRotGate isUnitVec_eZ θ := rfl
lemma rotYGate_eq_blochRotGate (θ : ℝ) : rotYGate θ = blochRotGate isUnitVec_eY θ := rfl
lemma piRotSphGate_eq_piRotGate (θ φ : ℝ) :
    piRotSphGate θ φ = piRotGate (isUnitVec_sphVec θ φ) := rfl
lemma piRotSGate_eq_piRotSphGate : piRotSGate = piRotSphGate (Real.pi / 2) (Real.pi / 4) := rfl
lemma piRotTGate_eq_piRotSphGate : piRotTGate = piRotSphGate (Real.pi / 2) (Real.pi / 8) := rfl
lemma gateSU_eq_phaseGateU : gateSU = phaseGateU (Real.pi / 2) := rfl
lemma gateTU_eq_phaseGateU : gateTU = phaseGateU (Real.pi / 4) := rfl
lemma ctrl1_eq_multiCtrl {n : ℕ} (c t : Fin n) (h : c ≠ t) (U : Cslib.Quantum.Gate 1) :
    ctrl1 c t h U = multiCtrl {c} t (by simp [h.symm]) U := rfl
lemma ctrl1_val_apply {n : ℕ} (c t : Fin n) (h : c ≠ t) (U : Cslib.Quantum.Gate 1)
    (y x : Fin n → Bool) :
    (ctrl1 c t h U).val y x =
      if ∀ j, j ≠ t → y j = x j then
        if x c = true then U.val (fun _ => y t) (fun _ => x t)
        else if y t = x t then 1 else 0
      else 0 := by
  simpa [ctrl1] using multiCtrl_apply ({c} : Finset (Fin n)) t (by simp [h.symm]) U y x
lemma cnotAt_eq_place2 {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    cnotAt c t h = place2 c t h Cslib.Quantum.Gate.cnot := rfl
lemma swapAt_eq_place2 {n : ℕ} (a b : Fin n) (h : a ≠ b) :
    swapAt a b h = place2 a b h swapGate := rfl
lemma cnotCount_nil {n : ℕ} : cnotCount ([] : Cslib.Quantum.Circuit n) = 0 := rfl
lemma cnotCount_cons {n : ℕ} (g : Cslib.Quantum.PlacedGate n) (C : Cslib.Quantum.Circuit n) :
    cnotCount (g :: C) =
      (let _ : DecidablePred (IsCNOTGate (n := n)) := Classical.decPred _
       if IsCNOTGate g then 1 else 0) + cnotCount C :=
  gateCount_cons IsCNOTGate g C
lemma cnotCount_append {n : ℕ} (C D : Cslib.Quantum.Circuit n) :
    cnotCount (C ++ D) = cnotCount C + cnotCount D := gateCount_append IsCNOTGate C D
lemma isSingleQubitGate_mkGate1 {n : ℕ} (t : Fin n) (U : Cslib.Quantum.Gate 1) :
    IsSingleQubitGate (mkGate1 t U) := rfl
lemma not_isSingleQubitGate_mkCNOT {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    ¬ IsSingleQubitGate (mkCNOT c t h) := fun h1 => Nat.one_ne_zero (Nat.succ.inj h1)
lemma mkGate1_arity {n : ℕ} (t : Fin n) (U : Cslib.Quantum.Gate 1) :
    (mkGate1 t U).arity = 1 := rfl
lemma mkCNOT_arity {n : ℕ} (c t : Fin n) (h : c ≠ t) : (mkCNOT c t h).arity = 2 := rfl
lemma mkGate1_wires {n : ℕ} (t : Fin n) (U : Cslib.Quantum.Gate 1) :
    (mkGate1 t U).wires = wire1 t := rfl
lemma mkCNOT_wires {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    (mkCNOT c t h).wires = wire2 c t h := rfl
lemma mkGate1_gate {n : ℕ} (t : Fin n) (U : Cslib.Quantum.Gate 1) :
    (mkGate1 t U).gate = U := rfl
lemma mkCNOT_gate {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    (mkCNOT c t h).gate = Cslib.Quantum.Gate.cnot := rfl
lemma piRotGate_eq_gate1 {v : Fin 3 → ℝ} (hv : IsUnitVec v) :
    piRotGate hv = gate1OfUnitary ⟨piRot v, piRot_mem_unitaryGroup hv⟩ := rfl
lemma blochRotGate_eq_gate1 {v : Fin 3 → ℝ} (hv : IsUnitVec v) (lam : ℝ) :
    blochRotGate hv lam = gate1OfUnitary ⟨blochRot v lam, blochRot_mem_unitaryGroup hv lam⟩ := rfl
lemma phaseGateU_eq_gate1 (ϕ : ℝ) :
    phaseGateU ϕ = gate1OfUnitary ⟨phaseGate ϕ, phaseGate_mem_unitaryGroup ϕ⟩ := rfl
lemma place1_eq_place {n : ℕ} (t : Fin n) (U : Cslib.Quantum.Gate 1) :
    place1 t U = Cslib.Quantum.place (wire1 t) U := rfl
lemma place2_eq_place {n : ℕ} (a b : Fin n) (h : a ≠ b) (U : Cslib.Quantum.Gate 2) :
    place2 a b h U = Cslib.Quantum.place (wire2 a b h) U := rfl
lemma ctrl2_eq_place {n : ℕ} (c t₁ t₂ : Fin n) (h₁ : c ≠ t₁) (h₂ : c ≠ t₂) (h₁₂ : t₁ ≠ t₂)
    (V : Cslib.Quantum.Gate 2) :
    ctrl2 c t₁ t₂ h₁ h₂ h₁₂ V = Cslib.Quantum.place (wire3 c t₁ t₂ h₁ h₂ h₁₂) (controlled2 V) :=
  rfl
lemma fin2BoolEquivFin4_symm_apply (i : Fin 4) (k : Fin 2) :
    fin2BoolEquivFin4.symm i k =
      if k = 0 then decide (i.val / 2 = 1) else decide (i.val % 2 = 1) := rfl

end Papers.arxiv_2402_12356
