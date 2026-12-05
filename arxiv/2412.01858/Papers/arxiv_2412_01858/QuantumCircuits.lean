module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddhant Dutta, Nouhaila Innan, Sadok Ben
   Yahia, Muhammad Shafique, David Esteban Bernal Neira, "MQFL-FHE: Multimodal Quantum Federated
   Learning Framework with Fully Homomorphic Encryption", arXiv:2412.01858,
   https://arxiv.org/abs/2412.01858, DOI: https://doi.org/10.1109/IJCNN64981.2025.11228914.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.RepresentationTheory.SU2.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Angle Encoding, Parameterized Quantum Circuits, and Unitary Norm Preservation

Formalizes the quantum circuit constructions and unitary norm-preservation analysis of
`arXiv:2412.01858` (Section 4.1 Eqs. (3), (5)–(6); Section 4.3 Eq. (11); Appendix A Eq. (12))
on canonical `Cslib.Quantum` and `TauCeti.SU2` carriers under standard Lean axioms.

## Main definitions

* `rxMatrix`, `rxGate`: single-qubit $X$-rotation gate $R_x(\alpha) = \cos(\alpha/2) I - i
  \sin(\alpha/2) X$ in `Cslib.Quantum.Gate 1`.
* `rzSU2`, `rySU2`, `eulerSU2`: $Z$- and $Y$-rotations and the $Z$–$Y$–$Z$ Euler-angle unitary
  $U(\phi, \theta, \psi) = R_z(\phi) R_y(\theta) R_z(\psi) \in \mathrm{SU}(2)$ (`TauCeti.SU2`).
* `angleEncodingCircuit`, `angleEncodedState`: Eq. (3) multi-qubit $R_x^\dagger$ angle encoding
  $|x\rangle = \bigotimes_{j=1}^d R_x^\dagger(x_j) |0\rangle$.
* `pqcEntangleLayer`, `pqcRotationLayer`, `pqcLayerCircuit`, `pqcCircuit`: Eq. (6) $L$-layer
  $n$-qubit parameterized quantum circuit $M(\theta)$ with adjacent `Cslib.Quantum.Gate.cnot`
  entanglement and single-qubit $R_x(\theta_{l,i})$ rotations.

## Main results

* `norm_unitaryEquiv`, `dist_unitaryEquiv`: Eq. (12) Euclidean norm preservation and error
  isometry for unitary operators on quantum state spaces.
* `norm_angleEncodedState`, `angleEncodedState_apply`, `angleEncodedState_dist_le`: normalization,
  exact product-state amplitudes, and feature-perturbation stability of Eq. (3).
* `pqcCircuit_norm_eval`, `pqcCircuit_state_error_invariant`: exact norm preservation and
  input-error confinement of the Eq. (6) PQC.
* `placedRx_dist_eq`, `pqcCircuit_param_perturbation_bound`,
  `pqcCircuit_param_perturbation_l1_bound`, `pqcCircuit_param_perturbation_le_two_norm`: exact
  single-gate parameter sensitivity $2 |\sin((\alpha' - \alpha)/4)| \|\psi\|$ and sharp
  layer-wise and global bounds under FHE parameter perturbations.
* `pqcCircuit_period_four_pi`: $4\pi$-periodicity of the PQC in each rotation angle.
-/

public section

namespace Papers.arxiv_2412_01858

open Matrix Complex
open scoped Real

/-! ### 1. Single-qubit $X$-rotation gate `R_x(α)` -/

/-- Single-qubit $X$-rotation matrix
`R_x(α) = [[cos(α/2), -i sin(α/2)], [-i sin(α/2), cos(α/2)]]` indexed by `Bool`. -/
noncomputable def rxMatrix (α : ℝ) : Matrix Bool Bool ℂ :=
  fun b c =>
    if b = c then (Real.cos (α / 2) : ℂ) else -(Complex.I * (Real.sin (α / 2) : ℂ))

/-- Entrywise formula for `rxMatrix`. -/
theorem rxMatrix_apply (α : ℝ) (b c : Bool) :
    rxMatrix α b c =
      if b = c then (Real.cos (α / 2) : ℂ) else -(Complex.I * (Real.sin (α / 2) : ℂ)) :=
  (rfl)

/-- Pauli decomposition `R_x(α) = cos(α/2) I - i sin(α/2) X`. -/
theorem rxMatrix_eq_pauliX (α : ℝ) :
    rxMatrix α =
      (Real.cos (α / 2) : ℂ) • (1 : Matrix Bool Bool ℂ) -
        (Complex.I * (Real.sin (α / 2) : ℂ)) • Cslib.Quantum.pauliX := by
  ext b c
  cases b <;> cases c <;> simp [rxMatrix_apply, Cslib.Quantum.pauliX_apply]

/-- `R_x(0) = I`. -/
@[simp]
theorem rxMatrix_zero : rxMatrix 0 = 1 := by
  ext b c
  cases b <;> cases c <;> simp [rxMatrix_apply]

/-- Conjugate transpose law `R_x(α)† = R_x(-α)`. -/
@[simp]
theorem star_rxMatrix (α : ℝ) : star (rxMatrix α) = rxMatrix (-α) := by
  ext b c
  cases b <;> cases c <;>
    simp only [Matrix.star_apply, rxMatrix_apply, Bool.false_eq_true, Bool.true_eq_false,
      reduceIte, neg_div, Real.cos_neg, Real.sin_neg, RCLike.star_def, map_neg, map_mul,
      Complex.conj_ofReal, Complex.conj_I, ofReal_neg] <;>
    ring

/-- One-parameter group law `R_x(α) * R_x(β) = R_x(α + β)`. -/
theorem rxMatrix_mul (α β : ℝ) : rxMatrix α * rxMatrix β = rxMatrix (α + β) := by
  ext b c
  have hcos : (Real.cos ((α + β) / 2) : ℂ) =
      (Real.cos (α / 2) : ℂ) * Real.cos (β / 2) -
        (Real.sin (α / 2) : ℂ) * Real.sin (β / 2) := by
    rw [add_div, Real.cos_add]
    push_cast
    rfl
  have hsin : (Real.sin ((α + β) / 2) : ℂ) =
      (Real.sin (α / 2) : ℂ) * Real.cos (β / 2) +
        (Real.cos (α / 2) : ℂ) * Real.sin (β / 2) := by
    rw [add_div, Real.sin_add]
    push_cast
    rfl
  cases b <;> cases c <;>
    simp only [rxMatrix_apply, Matrix.mul_apply, Fintype.sum_bool, Bool.false_eq_true,
      Bool.true_eq_false, reduceIte, hcos, hsin]
  · linear_combination (Real.sin (α / 2) : ℂ) * Real.sin (β / 2) * Complex.I_sq
  · ring
  · ring
  · linear_combination (Real.sin (α / 2) : ℂ) * Real.sin (β / 2) * Complex.I_sq

/-- `R_x(2π) = -I`. -/
theorem rxMatrix_two_pi : rxMatrix (2 * Real.pi) = -1 := by
  ext b c
  have hdiv : 2 * Real.pi / 2 = Real.pi := by ring
  cases b <;> cases c <;> simp [rxMatrix_apply, hdiv, Real.cos_pi, Real.sin_pi]

/-- `R_x(4π) = I`. -/
theorem rxMatrix_four_pi : rxMatrix (4 * Real.pi) = 1 := by
  ext b c
  have hdiv : 4 * Real.pi / 2 = 2 * Real.pi := by ring
  cases b <;> cases c <;> simp [rxMatrix_apply, hdiv, Real.cos_two_pi, Real.sin_two_pi]

/-- `R_x(α)` is unitary: `R_x(α) ∈ U(2)`. -/
theorem rxMatrix_mem_unitaryGroup (α : ℝ) : rxMatrix α ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_rxMatrix, rxMatrix_mul, add_neg_cancel, rxMatrix_zero]

/-- Single-qubit $X$-rotation gate `R_x(α)` as an element of `Cslib.Quantum.Gate 1`. -/
noncomputable def rxGate (α : ℝ) : Cslib.Quantum.Gate 1 :=
  ⟨(rxMatrix α).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    Matrix.submatrix_equiv_mem_unitary.mpr (rxMatrix_mem_unitaryGroup α)⟩

/-- Matrix entries of `rxGate α`. -/
theorem rxGate_apply (α : ℝ) (y x : Fin 1 → Bool) :
    (rxGate α : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (Real.cos (α / 2) : ℂ) else -(Complex.I * (Real.sin (α / 2) : ℂ)) :=
  (rfl)

/-- `rxGate 0 = 1`. -/
@[simp]
theorem rxGate_zero : rxGate 0 = 1 := by
  apply Subtype.ext
  ext y x
  simp only [rxGate_apply, Submonoid.coe_one, Matrix.one_apply, zero_div, Real.cos_zero,
    Real.sin_zero, ofReal_one, ofReal_zero, mul_zero, neg_zero]
  have hiff : y = x ↔ y 0 = x 0 :=
    ⟨fun h => congrFun h 0, fun h => funext fun i => by fin_cases i; exact h⟩
  simp [hiff]

/-- Group law `rxGate α * rxGate β = rxGate (α + β)`. -/
theorem rxGate_mul (α β : ℝ) : rxGate α * rxGate β = rxGate (α + β) := by
  apply Subtype.ext
  change (rxMatrix α).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool) *
      (rxMatrix β).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool) =
    (rxMatrix (α + β)).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool)
  rw [Matrix.submatrix_mul_equiv, rxMatrix_mul]

/-- Adjoint law `star (rxGate α) = rxGate (-α)`. -/
@[simp]
theorem star_rxGate (α : ℝ) : star (rxGate α) = rxGate (-α) := by
  apply Subtype.ext
  change star (rxGate α : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
    (rxGate (-α) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
  ext y x
  simp only [Matrix.star_apply, rxGate_apply, neg_div, Real.cos_neg, Real.sin_neg]
  by_cases h : x 0 = y 0
  · rw [h]
    simp only [↓reduceIte, RCLike.star_def, Complex.conj_ofReal]
  · have h' : y 0 ≠ x 0 := fun heq => h heq.symm
    simp only [h, h', ↓reduceIte, RCLike.star_def, map_neg, map_mul, Complex.conj_I,
      Complex.conj_ofReal, ofReal_neg]
    ring

/-- `4π`-periodicity of `rxGate`. -/
theorem rxGate_add_four_pi (α : ℝ) : rxGate (α + 4 * Real.pi) = rxGate α := by
  apply Subtype.ext
  ext y x
  have hcos : Real.cos ((α + 4 * Real.pi) / 2) = Real.cos (α / 2) := by
    rw [show (α + 4 * Real.pi) / 2 = α / 2 + 2 * Real.pi by ring, Real.cos_add_two_pi]
  have hsin : Real.sin ((α + 4 * Real.pi) / 2) = Real.sin (α / 2) := by
    rw [show (α + 4 * Real.pi) / 2 = α / 2 + 2 * Real.pi by ring, Real.sin_add_two_pi]
  simp [rxGate_apply, hcos, hsin]

/-- Integer `4π`-periodicity of `rxGate`. -/
theorem rxGate_add_int_four_pi (α : ℝ) (k : ℤ) :
    rxGate (α + k * (4 * Real.pi)) = rxGate α := by
  apply Subtype.ext
  ext y x
  have hcos : Real.cos ((α + k * (4 * Real.pi)) / 2) = Real.cos (α / 2) := by
    rw [show (α + k * (4 * Real.pi)) / 2 = α / 2 + k * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi]
  have hsin : Real.sin ((α + k * (4 * Real.pi)) / 2) = Real.sin (α / 2) := by
    rw [show (α + k * (4 * Real.pi)) / 2 = α / 2 + k * (2 * Real.pi) by ring,
      Real.sin_add_int_mul_two_pi]
  simp [rxGate_apply, hcos, hsin]

/-! ### 2. `SU(2)` Euler-angle rotations and Eq. (12) unitary norm preservation -/

/-- Exact Eq. (12) norm preservation (`main.tex:454`): every unitary matrix preserves the Euclidean
norm of quantum states. -/
theorem norm_unitaryEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (v : EuclideanSpace ℂ ι) :
    ‖Cslib.Quantum.unitaryEquiv U v‖ = ‖v‖ :=
  (Cslib.Quantum.unitaryEquiv U).norm_map v

/-- Exact error-norm invariance under unitary evolution (`main.tex:454, 480`): applying a unitary
operator neither amplifies nor alters the Euclidean distance between an ideal state and an
error-perturbed state. -/
theorem dist_unitaryEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (v v_err : EuclideanSpace ℂ ι) :
    ‖Cslib.Quantum.unitaryEquiv U v_err - Cslib.Quantum.unitaryEquiv U v‖ = ‖v_err - v‖ := by
  rw [← map_sub, norm_unitaryEquiv]

/-- Single-qubit $Z$-rotation `R_z(φ) = diag(e^{-i φ / 2}, e^{i φ / 2}) ∈ SU(2)`. -/
noncomputable def rzSU2 (φ : ℝ) : TauCeti.SU2 :=
  TauCeti.SU2.torusHom (Circle.exp (-(φ / 2)))

/-- Matrix entries of `rzSU2`. -/
theorem coe_rzSU2 (φ : ℝ) :
    (rzSU2 φ : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![Complex.exp (-(φ / 2 : ℝ) * Complex.I),
        Complex.exp ((φ / 2 : ℝ) * Complex.I)] := by
  rw [rzSU2, TauCeti.SU2.coe_torusHom]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Complex.exp_neg]
  · simp
  · simp
  · simp

/-- Single-qubit $Y$-rotation `R_y(θ) = [[cos(θ/2), -sin(θ/2)], [sin(θ/2), cos(θ/2)]] ∈ SU(2)`. -/
noncomputable def rySU2 (θ : ℝ) : TauCeti.SU2 :=
  ⟨Matrix.of fun i j : Fin 2 =>
      if i = j then (Real.cos (θ / 2) : ℂ)
      else if i = 0 then -(Real.sin (θ / 2) : ℂ) else (Real.sin (θ / 2) : ℂ), by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    have hsc : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply,
          Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue, zero_ne_one, one_ne_zero,
          reduceIte, RCLike.star_def, map_neg, Complex.conj_ofReal]
      · linear_combination hsc
      · ring
      · ring
      · linear_combination hsc
    · rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Fin.isValue, zero_ne_one, one_ne_zero, reduceIte]
      linear_combination hsc⟩

/-- Matrix entries of `rySU2`. -/
theorem coe_rySU2 (θ : ℝ) :
    (rySU2 θ : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of ![![(Real.cos (θ / 2) : ℂ), -(Real.sin (θ / 2) : ℂ)],
        ![(Real.sin (θ / 2) : ℂ), (Real.cos (θ / 2) : ℂ)]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rySU2]

/-- $Z$–$Y$–$Z$ Euler-angle single-qubit unitary `U(φ, θ, ψ) = R_z(φ) R_y(θ) R_z(ψ) ∈ SU(2)`
(`main.tex:452`). -/
noncomputable def eulerSU2 (φ θ ψ : ℝ) : TauCeti.SU2 :=
  rzSU2 φ * rySU2 θ * rzSU2 ψ

/-- Factoring equation for `eulerSU2` into elementary `Z`- and `Y`-rotations. -/
theorem eulerSU2_eq (φ θ ψ : ℝ) : eulerSU2 φ θ ψ = rzSU2 φ * rySU2 θ * rzSU2 ψ :=
  (rfl)

/-- Any `U ∈ SU(2)` (in particular `eulerSU2 φ θ ψ`) preserves the Euclidean norm on `ℂ²`
(Eq. (12), `main.tex:454`). -/
theorem norm_eulerSU2_mulVec (φ θ ψ : ℝ) (v : EuclideanSpace ℂ (Fin 2)) :
    ‖Cslib.Quantum.unitaryEquiv
        (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup (eulerSU2 φ θ ψ)) v‖ =
      ‖v‖ :=
  norm_unitaryEquiv _ v

/-! ### 3. Single-wire placement and exact parameter-perturbation identity -/

/-- Wire embedding sending wire `0 : Fin 1` to qubit `i : Fin n`. -/
def wireEmb (n : ℕ) (i : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => i, fun a b _ => Subsingleton.elim a b⟩

/-- Adjacent two-qubit wire embedding `(i, i + 1)` for `i : Fin (n - 1)`. -/
def adjWireEmb {n : ℕ} (i : Fin (n - 1)) : Fin 2 ↪ Fin n :=
  ⟨fun k => if k = 0 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩, by
    intro a b h
    fin_cases a <;> fin_cases b
    · rfl
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, one_ne_zero] at h
      have hval := congrArg Fin.val h
      simp only at hval
      omega
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, one_ne_zero] at h
      have hval := congrArg Fin.val h
      simp only at hval
      omega
    · rfl⟩

/-- Single-qubit placed $R_x(\alpha)$ gate acting on qubit `i` of an `n`-qubit register. -/
noncomputable def placedRx (n : ℕ) (i : Fin n) (α : ℝ) : Cslib.Quantum.PlacedGate n :=
  ⟨1, rxGate α, wireEmb n i⟩

/-- Placed `CNOT(i, i + 1)` gate on adjacent qubits of an `n`-qubit register. -/
noncomputable def placedAdjCNOT {n : ℕ} (i : Fin (n - 1)) : Cslib.Quantum.PlacedGate n :=
  ⟨2, Cslib.Quantum.Gate.cnot, adjWireEmb i⟩

/-- Matrix-entry characterization of `placedRx n i α`. -/
theorem placedRx_matrix_apply (n : ℕ) (i : Fin n) (α : ℝ) (y x : Fin n → Bool) :
    ((placedRx n i α).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if ∀ j : Fin n, j ≠ i → y j = x j then
        if y i = x i then (Real.cos (α / 2) : ℂ) else -(Complex.I * (Real.sin (α / 2) : ℂ))
      else 0 := by
  change (Cslib.Quantum.place (wireEmb n i) (rxGate α) : Matrix _ _ ℂ) y x = _
  rw [Cslib.Quantum.place_apply]
  have hcond : (∀ j : Fin n, (¬∃ k : Fin 1, wireEmb n i k = j) → y j = x j) ↔
      (∀ j : Fin n, j ≠ i → y j = x j) := by
    constructor
    · intro h j hji
      exact h j (fun ⟨_, heq⟩ => hji heq.symm)
    · intro h j hj
      exact h j (fun hji => hj ⟨0, hji.symm⟩)
  by_cases hc : ∀ j : Fin n, j ≠ i → y j = x j
  · have hc' : ∀ j : Fin n, (¬∃ k : Fin 1, wireEmb n i k = j) → y j = x j := hcond.mpr hc
    simp only [eq_true hc', eq_true hc, ↓reduceIte]
    exact rxGate_apply α (y ∘ wireEmb n i) (x ∘ wireEmb n i)
  · have hc' : ¬∀ j : Fin n, (¬∃ k : Fin 1, wireEmb n i k = j) → y j = x j :=
      fun h => hc (hcond.mp h)
    simp only [eq_false hc', eq_false hc, ↓reduceIte]

/-- Explicit amplitude action of a single placed `R_x(α)` gate on wire `i`. -/
theorem placedRx_eval_apply (n : ℕ) (i : Fin n) (α : ℝ) (ψ : Cslib.Quantum.Qubits n)
    (b : Fin n → Bool) :
    ((placedRx n i α).eval ψ).ofLp b =
      (Real.cos (α / 2) : ℂ) * ψ.ofLp b -
        Complex.I * (Real.sin (α / 2) : ℂ) * ψ.ofLp (Function.update b i (!b i)) := by
  simp only [Cslib.Quantum.PlacedGate.eval, Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec,
    dotProduct, placedRx_matrix_apply]
  have hne : Function.update b i (!b i) ≠ b := by
    intro h
    have hi := congrFun h i
    simp at hi
  have hterm (z : Fin n → Bool) :
      (if ∀ j : Fin n, j ≠ i → b j = z j then
        if b i = z i then (Real.cos (α / 2) : ℂ) else -(Complex.I * (Real.sin (α / 2) : ℂ))
      else 0) * ψ.ofLp z =
      (if z = b then (Real.cos (α / 2) : ℂ) * ψ.ofLp b else 0) +
      (if z = Function.update b i (!b i) then
        -(Complex.I * (Real.sin (α / 2) : ℂ)) * ψ.ofLp (Function.update b i (!b i)) else 0) := by
    by_cases hzb : z = b
    · rw [hzb]
      have hne' : b ≠ Function.update b i (!b i) := hne.symm
      simp [hne']
    · by_cases hzu : z = Function.update b i (!b i)
      · rw [hzu]
        have hoff : ∀ j : Fin n, j ≠ i → b j = Function.update b i (!b i) j := by
          intro j hji
          simp [Function.update_of_ne hji]
        have hbi : b i ≠ Function.update b i (!b i) i := by simp
        simp only [eq_true hoff, hbi, hne, ↓reduceIte, zero_add]
      · have hnotoff : ¬∀ j : Fin n, j ≠ i → b j = z j := by
          intro hoff
          by_cases hbi : z i = b i
          · apply hzb
            ext j
            by_cases hji : j = i
            · subst hji; exact hbi
            · exact (hoff j hji).symm
          · apply hzu
            ext j
            by_cases hji : j = i
            · subst hji
              simp only [Function.update_self]
              cases h1 : z j <;> cases h2 : b j <;> simp_all
            · rw [Function.update_of_ne hji]
              exact (hoff j hji).symm
        simp only [eq_false hnotoff, hzb, hzu, ↓reduceIte, zero_mul, add_zero]
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Exact Euclidean perturbation identity for a placed `R_x` gate on any `n`-qubit state:
`‖(placedRx n i α').eval ψ - (placedRx n i α).eval ψ‖ = 2 * |sin ((α' - α) / 4)| * ‖ψ‖`. -/
theorem placedRx_dist_eq (n : ℕ) (i : Fin n) (α α' : ℝ) (ψ : Cslib.Quantum.Qubits n) :
    ‖(placedRx n i α').eval ψ - (placedRx n i α).eval ψ‖ =
      2 * |Real.sin ((α' - α) / 4)| * ‖ψ‖ := by
  let δ := α' - α
  have hsplit : (placedRx n i α').matrix = (placedRx n i α).matrix * (placedRx n i δ).matrix := by
    change Cslib.Quantum.place (wireEmb n i) (rxGate α') =
      Cslib.Quantum.place (wireEmb n i) (rxGate α) * Cslib.Quantum.place (wireEmb n i) (rxGate δ)
    rw [← map_mul, rxGate_mul]
    congr 2
    dsimp [δ]
    ring
  have hstep : (placedRx n i α').eval ψ - (placedRx n i α).eval ψ =
      (placedRx n i α).eval ((placedRx n i δ).eval ψ - ψ) := by
    rw [map_sub]
    congr 1
    simp only [Cslib.Quantum.PlacedGate.eval, hsplit, Cslib.Quantum.unitaryEquiv_mul]
  rw [hstep, (placedRx n i α).eval.norm_map]
  let U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := (placedRx n i δ).matrix
  have hD : (U - 1)ᴴ * (U - 1) = ((4 * Real.sin (δ / 4) ^ 2 : ℝ) : ℂ) • 1 := by
    have hUstar : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp (placedRx n i δ).matrix.2
    have hadd : Uᴴ + U = ((2 * Real.cos (δ / 2) : ℝ) : ℂ) • 1 := by
      ext y x
      simp only [Matrix.add_apply, Matrix.conjTranspose_apply, U, placedRx_matrix_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      have hcomm : (∀ j : Fin n, j ≠ i → x j = y j) ↔ (∀ j : Fin n, j ≠ i → y j = x j) :=
        ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
      by_cases hoff : ∀ j : Fin n, j ≠ i → y j = x j
      · have hoff' : ∀ j : Fin n, j ≠ i → x j = y j := hcomm.mpr hoff
        simp only [eq_true hoff', eq_true hoff, ↓reduceIte]
        by_cases hi : y i = x i
        · have hyx : y = x := by
            ext j
            by_cases hji : j = i
            · subst hji; exact hi
            · exact hoff j hji
          rw [hyx]
          simp only [↓reduceIte, RCLike.star_def, Complex.conj_ofReal, ofReal_mul, ofReal_ofNat,
            mul_one]
          ring
        · have hyx : y ≠ x := fun h => hi (congrFun h i)
          have hi' : x i ≠ y i := fun h => hi h.symm
          simp only [hi', hi, hyx, ↓reduceIte, RCLike.star_def, map_neg, map_mul, Complex.conj_I,
            Complex.conj_ofReal, mul_zero]
          ring
      · have hoff' : ¬∀ j : Fin n, j ≠ i → x j = y j := fun h => hoff (hcomm.mp h)
        have hyx : y ≠ x := fun h => hoff (fun j _ => congrFun h j)
        simp only [eq_false hoff', eq_false hoff, hyx, ↓reduceIte, star_zero, add_zero, mul_zero]
    have htrigC : (2 : ℂ) - ((2 * Real.cos (δ / 2) : ℝ) : ℂ) =
        ((4 * Real.sin (δ / 4) ^ 2 : ℝ) : ℂ) := by
      have h := Real.cos_two_mul' (δ / 4)
      have h2 : 2 * (δ / 4) = δ / 2 := by ring
      rw [h2] at h
      have hsc := Real.sin_sq_add_cos_sq (δ / 4)
      have hR : 2 - 2 * Real.cos (δ / 2) = 4 * Real.sin (δ / 4) ^ 2 := by nlinarith
      exact_mod_cast hR
    calc (U - 1)ᴴ * (U - 1)
        = Uᴴ * U - (Uᴴ + U) + 1 := by
            rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, sub_mul, mul_sub, mul_sub,
              one_mul, mul_one, mul_one]
            abel
      _ = 1 - ((2 * Real.cos (δ / 2) : ℝ) : ℂ) • 1 + 1 := by rw [hUstar, hadd]
      _ = ((2 : ℂ) - ((2 * Real.cos (δ / 2) : ℝ) : ℂ)) • 1 := by
            ext y x; simp [Matrix.sub_apply, Matrix.add_apply]; ring
      _ = ((4 * Real.sin (δ / 4) ^ 2 : ℝ) : ℂ) • 1 := by rw [htrigC]
  have hnorm_dot (v : Cslib.Quantum.Qubits n) :
      ((‖v‖ ^ 2 : ℝ) : ℂ) = star v.ofLp ⬝ᵥ v.ofLp := by
    rw [EuclideanSpace.norm_sq_eq]
    push_cast
    simp only [dotProduct, Pi.star_apply, RCLike.star_def]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Complex.conj_mul']
  have hvec : ((placedRx n i δ).eval ψ - ψ).ofLp = (U - 1) *ᵥ ψ.ofLp := by
    ext y
    simp only [WithLp.ofLp_sub, Pi.sub_apply, Cslib.Quantum.PlacedGate.eval,
      Cslib.Quantum.unitaryEquiv_apply, Matrix.sub_mulVec, Matrix.one_mulVec, U]
  have hsqC : ((‖(placedRx n i δ).eval ψ - ψ‖ ^ 2 : ℝ) : ℂ) =
      (((2 * |Real.sin (δ / 4)| * ‖ψ‖) ^ 2 : ℝ) : ℂ) := by
    have hcalc : star ((U - 1) *ᵥ ψ.ofLp) ⬝ᵥ ((U - 1) *ᵥ ψ.ofLp) =
        ((4 * Real.sin (δ / 4) ^ 2 : ℝ) : ℂ) * (star ψ.ofLp ⬝ᵥ ψ.ofLp) := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hD,
        Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hnorm_dot, hvec, hcalc, ← hnorm_dot]
    have hsqR : (2 * |Real.sin (δ / 4)| * ‖ψ‖) ^ 2 = (4 * Real.sin (δ / 4) ^ 2) * ‖ψ‖ ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]
      ring
    rw [hsqR]
    push_cast
    rfl
  have hsqR : ‖(placedRx n i δ).eval ψ - ψ‖ ^ 2 = (2 * |Real.sin (δ / 4)| * ‖ψ‖) ^ 2 :=
    Complex.ofReal_injective hsqC
  have hnonneg₁ : 0 ≤ ‖(placedRx n i δ).eval ψ - ψ‖ := norm_nonneg _
  have hnonneg₂ : 0 ≤ 2 * |Real.sin (δ / 4)| * ‖ψ‖ := by positivity
  nlinarith

/-- Linear `|α' - α| / 2` upper bound on single-gate `R_x` perturbation. -/
theorem placedRx_dist_le_half (n : ℕ) (i : Fin n) (α α' : ℝ) (ψ : Cslib.Quantum.Qubits n) :
    ‖(placedRx n i α').eval ψ - (placedRx n i α).eval ψ‖ ≤ (|α' - α| / 2) * ‖ψ‖ := by
  rw [placedRx_dist_eq]
  have hsin : |Real.sin ((α' - α) / 4)| ≤ |(α' - α) / 4| := Real.abs_sin_le_abs
  have h4 : |(α' - α) / 4| = |α' - α| / 4 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  rw [h4] at hsin
  have hnorm : 0 ≤ ‖ψ‖ := norm_nonneg ψ
  nlinarith

/-! ### 4. Eq. (3) Multi-qubit angle encoding `|x⟩ = ⊗_j R_x†(x_j) |0⟩` -/

/-- The `d`-qubit angle-encoding circuit `⊗_{j=1}^d R_x†(x_j)` (Eq. (3), `main.tex:156`),
using `R_x†(x_j) = R_x(-x_j)`. -/
noncomputable def angleEncodingCircuit {d : ℕ} (x : Fin d → ℝ) : Cslib.Quantum.Circuit d :=
  (List.finRange d).map fun j => placedRx d j (-x j)

/-- The `d`-qubit angle-encoded state `|x⟩ = U†(x) |0⟩^⊗d` (Eq. (3), `main.tex:156`). -/
noncomputable def angleEncodedState {d : ℕ} (x : Fin d → ℝ) : Cslib.Quantum.Qubits d :=
  (angleEncodingCircuit x).run (fun _ => false)

/-- Every angle-encoded state is normalized: `‖|x⟩‖ = 1`. -/
theorem norm_angleEncodedState {d : ℕ} (x : Fin d → ℝ) : ‖angleEncodedState x‖ = 1 :=
  Cslib.Quantum.Circuit.norm_run (angleEncodingCircuit x) (fun _ => false)

/-- Inductive amplitude formula for applying `R_x(-x_j)` on a duplicate-free list of wires `l`
to the `|0⟩^⊗d` basis state. -/
private theorem eval_map_placedRx_ket_zero {d : ℕ} (x : Fin d → ℝ) :
    ∀ (l : List (Fin d)), l.Nodup → ∀ b : Fin d → Bool,
      (Cslib.Quantum.Circuit.eval (l.map fun j => placedRx d j (-x j))
        (Cslib.Quantum.ket (fun _ => false))).ofLp b =
        if ∀ j : Fin d, j ∉ l → b j = false then
          ∏ j ∈ l.toFinset,
            if b j then Complex.I * (Real.sin (x j / 2) : ℂ) else (Real.cos (x j / 2) : ℂ)
        else 0 := by
  intro l
  refine List.reverseRecOn l ?_ ?_
  · intro _ b
    simp only [List.map_nil, Cslib.Quantum.Circuit.eval_nil, Cslib.Quantum.ket_apply,
      List.not_mem_nil, not_false_eq_true, forall_const, List.toFinset_nil, Finset.prod_empty]
    have hiff : b = (fun _ => false) ↔ ∀ j : Fin d, b j = false := funext_iff
    simp [hiff]
  · intro t a ih hnd b
    have hnd_t : t.Nodup := (List.nodup_append.mp hnd).1
    have hat : a ∉ t := fun hmem => (List.nodup_append.mp hnd).2.2 a hmem a (by simp) rfl
    rw [List.map_append, List.map_singleton, Cslib.Quantum.Circuit.eval_append,
      Cslib.Quantum.Circuit.eval_cons, Cslib.Quantum.Circuit.eval_nil, placedRx_eval_apply]
    rw [ih hnd_t b, ih hnd_t (Function.update b a (!b a))]
    have hcos : Real.cos (-x a / 2) = Real.cos (x a / 2) := by
      rw [neg_div, Real.cos_neg]
    have hsin : Real.sin (-x a / 2) = -Real.sin (x a / 2) := by
      rw [neg_div, Real.sin_neg]
    rw [hcos, hsin]
    have hprod_upd :
        (∏ j ∈ t.toFinset,
          if Function.update b a (!b a) j then
            Complex.I * (Real.sin (x j / 2) : ℂ)
          else (Real.cos (x j / 2) : ℂ)) =
        ∏ j ∈ t.toFinset,
          if b j then Complex.I * (Real.sin (x j / 2) : ℂ) else (Real.cos (x j / 2) : ℂ) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hja : j ≠ a := fun h => hat (h ▸ List.mem_toFinset.mp hj)
      rw [Function.update_of_ne hja]
    rw [hprod_upd]
    have htoFin : (t ++ [a]).toFinset = insert a t.toFinset := by
      ext j
      simp
    have hnotmem : a ∉ t.toFinset := by simpa using hat
    by_cases hoff : ∀ j : Fin d, j ∉ t ++ [a] → b j = false
    · have h1 : (∀ j : Fin d, j ∉ t → b j = false) ↔ b a = false := by
        constructor
        · intro h; exact h a hat
        · intro hba j hjt
          by_cases hja : j = a
          · subst hja; exact hba
          · exact hoff j (by simp [hjt, hja])
      have h2 : (∀ j : Fin d, j ∉ t → Function.update b a (!b a) j = false) ↔ b a = true := by
        constructor
        · intro h
          have ha := h a hat
          simp only [Function.update_self, Bool.not_eq_false'] at ha
          exact ha
        · intro hba j hjt
          by_cases hja : j = a
          · subst hja; simp [hba]
          · rw [Function.update_of_ne hja]
            exact hoff j (by simp [hjt, hja])
      simp only [eq_true hoff, ↓reduceIte, htoFin, Finset.prod_insert hnotmem]
      cases hba : b a
      · have hp1 : ∀ j : Fin d, j ∉ t → b j = false := h1.mpr hba
        have hp2 : ¬∀ j : Fin d, j ∉ t → Function.update b a (!false) j = false := by
          have h2' := mt h2.mp (by rw [hba]; decide)
          simpa [hba] using h2'
        simp only [eq_true hp1, eq_false hp2, ↓reduceIte, mul_zero, sub_zero, Bool.false_eq_true]
      · have hp1 : ¬∀ j : Fin d, j ∉ t → b j = false := by
          rw [h1, hba]; decide
        have hp2 : ∀ j : Fin d, j ∉ t → Function.update b a (!true) j = false := by
          simpa [hba] using h2.mpr hba
        simp only [eq_false hp1, eq_true hp2, ↓reduceIte, mul_zero, zero_sub, Complex.ofReal_neg,
          mul_neg, neg_mul, neg_neg]
    · have hp1 : ¬∀ j : Fin d, j ∉ t → b j = false := by
        intro h
        apply hoff
        intro j hj
        exact h j (fun hjt => hj (by simp [hjt]))
      have hp2 : ¬∀ j : Fin d, j ∉ t → Function.update b a (!b a) j = false := by
        intro h
        apply hoff
        intro j hj
        have hja : j ≠ a := fun heq => hj (by simp [heq])
        have hjt : j ∉ t := fun hjt => hj (by simp [hjt])
        simpa [Function.update_of_ne hja] using h j hjt
      simp only [eq_false hoff, eq_false hp1, eq_false hp2, ↓reduceIte, mul_zero, sub_self]

/-- Exact closed-form tensor-product amplitudes of the Eq. (3) angle-encoded state `|x⟩`:
`⟨b | x⟩ = ∏_j (if b_j then i sin(x_j / 2) else cos(x_j / 2))`. -/
theorem angleEncodedState_apply {d : ℕ} (x : Fin d → ℝ) (b : Fin d → Bool) :
    (angleEncodedState x).ofLp b =
      ∏ j : Fin d,
        if b j then Complex.I * (Real.sin (x j / 2) : ℂ) else (Real.cos (x j / 2) : ℂ) := by
  have h := eval_map_placedRx_ket_zero x (List.finRange d) (List.nodup_finRange d) b
  simp only [angleEncodedState, Cslib.Quantum.Circuit.run, angleEncodingCircuit]
  rw [h]
  have hfin : (List.finRange d).toFinset = Finset.univ := by
    ext j
    simp
  simp [hfin]

/-- General perturbation bound for any list of single-wire `R_x` rotations. -/
private theorem eval_map_placedRx_dist_le {n : ℕ} (l : List (Fin n)) (α α' : Fin n → ℝ)
    (ψ : Cslib.Quantum.Qubits n) :
    ‖Cslib.Quantum.Circuit.eval (l.map fun i => placedRx n i (α' i)) ψ -
        Cslib.Quantum.Circuit.eval (l.map fun i => placedRx n i (α i)) ψ‖ ≤
      (l.map fun i => 2 * |Real.sin ((α' i - α i) / 4)|).sum * ‖ψ‖ := by
  induction l generalizing ψ with
  | nil =>
      simp
  | cons a t ih =>
      simp only [List.map_cons, Cslib.Quantum.Circuit.eval_cons, List.sum_cons, add_mul]
      set g' := placedRx n a (α' a)
      set g := placedRx n a (α a)
      set C' : Cslib.Quantum.Circuit n := t.map fun i => placedRx n i (α' i)
      set C : Cslib.Quantum.Circuit n := t.map fun i => placedRx n i (α i)
      have htri : ‖Cslib.Quantum.Circuit.eval C' (g'.eval ψ) -
            Cslib.Quantum.Circuit.eval C (g.eval ψ)‖ ≤
          ‖Cslib.Quantum.Circuit.eval C' (g'.eval ψ) -
              Cslib.Quantum.Circuit.eval C (g'.eval ψ)‖ +
            ‖Cslib.Quantum.Circuit.eval C (g'.eval ψ) -
              Cslib.Quantum.Circuit.eval C (g.eval ψ)‖ := by
        simpa [sub_add_sub_cancel] using
          norm_add_le
            (Cslib.Quantum.Circuit.eval C' (g'.eval ψ) - Cslib.Quantum.Circuit.eval C (g'.eval ψ))
            (Cslib.Quantum.Circuit.eval C (g'.eval ψ) - Cslib.Quantum.Circuit.eval C (g.eval ψ))
      have h1 : ‖Cslib.Quantum.Circuit.eval C' (g'.eval ψ) -
            Cslib.Quantum.Circuit.eval C (g'.eval ψ)‖ ≤
          (t.map fun i => 2 * |Real.sin ((α' i - α i) / 4)|).sum * ‖ψ‖ := by
        simpa [C', C, g'.eval.norm_map] using ih (g'.eval ψ)
      have h2 : ‖Cslib.Quantum.Circuit.eval C (g'.eval ψ) -
            Cslib.Quantum.Circuit.eval C (g.eval ψ)‖ =
          2 * |Real.sin ((α' a - α a) / 4)| * ‖ψ‖ := by
        rw [← map_sub, (Cslib.Quantum.Circuit.eval C).norm_map, placedRx_dist_eq]
      linarith

/-- Feature-perturbation stability of Eq. (3) angle encoding:
`‖|x'⟩ - |x⟩‖ ≤ ∑_j 2 |sin ((x'_j - x_j) / 4)|`. -/
theorem angleEncodedState_dist_le {d : ℕ} (x x' : Fin d → ℝ) :
    ‖angleEncodedState x' - angleEncodedState x‖ ≤
      ∑ j : Fin d, 2 * |Real.sin ((x' j - x j) / 4)| := by
  have h := eval_map_placedRx_dist_le (List.finRange d) (fun j => -x j) (fun j => -x' j)
    (Cslib.Quantum.ket (fun _ => false))
  simp only [Cslib.Quantum.norm_ket, mul_one] at h
  have hsum : ((List.finRange d).map fun i => 2 * |Real.sin ((-x' i - -x i) / 4)|).sum =
      ∑ j : Fin d, 2 * |Real.sin ((x' j - x j) / 4)| := by
    rw [← Fin.sum_univ_def]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hneg : (-x' j - -x j) / 4 = -((x' j - x j) / 4) := by ring
    rw [hneg, Real.sin_neg, abs_neg]
  rw [hsum] at h
  exact h

/-! ### 5. Eq. (5)–(6) Parameterized Quantum Circuit `M(θ)` -/

/-- Nearest-neighbor entangling layer `∏_{i=1}^{n-1} CNOT(i, i+1)` of Eq. (6) (`main.tex:168`). -/
noncomputable def pqcEntangleLayer (n : ℕ) : Cslib.Quantum.Circuit n :=
  (List.finRange (n - 1)).map placedAdjCNOT

/-- Single-qubit rotation layer `∏_{i=1}^n R_x(φ_i)` of Eq. (6) (`main.tex:168`). -/
noncomputable def pqcRotationLayer {n : ℕ} (φ : Fin n → ℝ) : Cslib.Quantum.Circuit n :=
  (List.finRange n).map fun i => placedRx n i (φ i)

/-- One layer of the Eq. (6) PQC (`main.tex:168`): nearest-neighbor `CNOT` chain followed by
single-qubit `R_x` rotations, so its unitary matrix is
`(∏_{i=1}^n R_x(φ_i)) (∏_{i=1}^{n-1} CNOT(i, i+1))`. -/
noncomputable def pqcLayerCircuit {n : ℕ} (φ : Fin n → ℝ) : Cslib.Quantum.Circuit n :=
  pqcEntangleLayer n ++ pqcRotationLayer φ

/-- Full `L`-layer, `n`-qubit Parameterized Quantum Circuit `M(θ)` (Eqs. (5)–(6),
`main.tex:164, 168`). Layers are ordered `0, 1, ..., L - 1` so layer `0` acts first on the input
state `|x⟩` and layer `L - 1` acts last, matching `U_k(θ_k) ⋯ U_1(θ_1) |x⟩`. -/
noncomputable def pqcCircuit {L n : ℕ} (θ : Fin L → Fin n → ℝ) : Cslib.Quantum.Circuit n :=
  (List.finRange L).flatMap fun l => pqcLayerCircuit (θ l)

/-- Total gate count of the `L`-layer `n`-qubit PQC: `L * ((n - 1) + n)`. -/
theorem pqcCircuit_length {L n : ℕ} (θ : Fin L → Fin n → ℝ) :
    (pqcCircuit θ).length = L * ((n - 1) + n) := by
  simp [pqcCircuit, pqcLayerCircuit, pqcEntangleLayer, pqcRotationLayer, List.length_flatMap]

/-- Eq. (5)–(6) & Eq. (12) norm preservation for the full PQC: `‖M(θ) |ψ⟩‖ = ‖|ψ⟩‖`. -/
theorem pqcCircuit_norm_eval {L n : ℕ} (θ : Fin L → Fin n → ℝ) (ψ : Cslib.Quantum.Qubits n) :
    ‖Cslib.Quantum.Circuit.eval (pqcCircuit θ) ψ‖ = ‖ψ‖ :=
  Cslib.Quantum.Circuit.norm_eval (pqcCircuit θ) ψ

/-- Exact input-error norm invariance of the Eq. (6) PQC (`main.tex:454, 480`):
`‖M(θ) |ψ_err⟩ - M(θ) |ψ⟩‖ = ‖|ψ_err⟩ - |ψ⟩‖`. -/
theorem pqcCircuit_state_error_invariant {L n : ℕ} (θ : Fin L → Fin n → ℝ)
    (ψ ψ_err : Cslib.Quantum.Qubits n) :
    ‖Cslib.Quantum.Circuit.eval (pqcCircuit θ) ψ_err -
        Cslib.Quantum.Circuit.eval (pqcCircuit θ) ψ‖ = ‖ψ_err - ψ‖ := by
  rw [← map_sub, pqcCircuit_norm_eval]

/-- Single-layer parameter-perturbation bound for `pqcLayerCircuit`. -/
theorem pqcLayerCircuit_param_perturbation_bound {n : ℕ} (φ φ' : Fin n → ℝ)
    (ψ : Cslib.Quantum.Qubits n) :
    ‖Cslib.Quantum.Circuit.eval (pqcLayerCircuit φ') ψ -
        Cslib.Quantum.Circuit.eval (pqcLayerCircuit φ) ψ‖ ≤
      (∑ i : Fin n, 2 * |Real.sin ((φ' i - φ i) / 4)|) * ‖ψ‖ := by
  simp only [pqcLayerCircuit, Cslib.Quantum.Circuit.eval_append, pqcRotationLayer]
  have h := eval_map_placedRx_dist_le (List.finRange n) φ φ'
    (Cslib.Quantum.Circuit.eval (pqcEntangleLayer n) ψ)
  rw [(Cslib.Quantum.Circuit.eval (pqcEntangleLayer n)).norm_map, ← Fin.sum_univ_def] at h
  exact h

/-- Helper: telescoping bound over a list of layer indices. -/
private theorem eval_flatMap_pqcLayer_dist_le {L n : ℕ} (ls : List (Fin L))
    (θ θ' : Fin L → Fin n → ℝ) (ψ : Cslib.Quantum.Qubits n) :
    ‖Cslib.Quantum.Circuit.eval (ls.flatMap fun l => pqcLayerCircuit (θ' l)) ψ -
        Cslib.Quantum.Circuit.eval (ls.flatMap fun l => pqcLayerCircuit (θ l)) ψ‖ ≤
      (ls.map fun l => ∑ i : Fin n, 2 * |Real.sin ((θ' l i - θ l i) / 4)|).sum * ‖ψ‖ := by
  induction ls generalizing ψ with
  | nil =>
      simp
  | cons a t ih =>
      simp only [List.flatMap_cons, Cslib.Quantum.Circuit.eval_append, List.map_cons,
        List.sum_cons, add_mul]
      set L' : Cslib.Quantum.Circuit n := pqcLayerCircuit (θ' a)
      set L0 : Cslib.Quantum.Circuit n := pqcLayerCircuit (θ a)
      set T' : Cslib.Quantum.Circuit n := t.flatMap fun l => pqcLayerCircuit (θ' l)
      set T0 : Cslib.Quantum.Circuit n := t.flatMap fun l => pqcLayerCircuit (θ l)
      have htri : ‖Cslib.Quantum.Circuit.eval T' (Cslib.Quantum.Circuit.eval L' ψ) -
            Cslib.Quantum.Circuit.eval T0 (Cslib.Quantum.Circuit.eval L0 ψ)‖ ≤
          ‖Cslib.Quantum.Circuit.eval T' (Cslib.Quantum.Circuit.eval L' ψ) -
              Cslib.Quantum.Circuit.eval T0 (Cslib.Quantum.Circuit.eval L' ψ)‖ +
            ‖Cslib.Quantum.Circuit.eval T0 (Cslib.Quantum.Circuit.eval L' ψ) -
              Cslib.Quantum.Circuit.eval T0 (Cslib.Quantum.Circuit.eval L0 ψ)‖ := by
        simpa [sub_add_sub_cancel] using
          norm_add_le
            (Cslib.Quantum.Circuit.eval T' (Cslib.Quantum.Circuit.eval L' ψ) -
              Cslib.Quantum.Circuit.eval T0 (Cslib.Quantum.Circuit.eval L' ψ))
            (Cslib.Quantum.Circuit.eval T0 (Cslib.Quantum.Circuit.eval L' ψ) -
              Cslib.Quantum.Circuit.eval T0 (Cslib.Quantum.Circuit.eval L0 ψ))
      have h1 : ‖Cslib.Quantum.Circuit.eval T' (Cslib.Quantum.Circuit.eval L' ψ) -
            Cslib.Quantum.Circuit.eval T0 (Cslib.Quantum.Circuit.eval L' ψ)‖ ≤
          (t.map fun l => ∑ i : Fin n, 2 * |Real.sin ((θ' l i - θ l i) / 4)|).sum * ‖ψ‖ := by
        simpa [T', T0, (Cslib.Quantum.Circuit.eval L').norm_map] using
          ih (Cslib.Quantum.Circuit.eval L' ψ)
      have h2 : ‖Cslib.Quantum.Circuit.eval T0 (Cslib.Quantum.Circuit.eval L' ψ) -
            Cslib.Quantum.Circuit.eval T0 (Cslib.Quantum.Circuit.eval L0 ψ)‖ ≤
          (∑ i : Fin n, 2 * |Real.sin ((θ' a i - θ a i) / 4)|) * ‖ψ‖ := by
        rw [← map_sub, (Cslib.Quantum.Circuit.eval T0).norm_map]
        exact pqcLayerCircuit_param_perturbation_bound (θ a) (θ' a) ψ
      linarith

/-- Sharp trigonometric perturbation bound for the `L`-layer `n`-qubit PQC under FHE parameter
noise `θ' - θ`:
`‖M(θ') |ψ⟩ - M(θ) |ψ⟩‖ ≤ (∑_{l,i} 2 |sin ((θ'_{l,i} - θ_{l,i}) / 4)|) * ‖|ψ⟩‖`. -/
theorem pqcCircuit_param_perturbation_bound {L n : ℕ} (θ θ' : Fin L → Fin n → ℝ)
    (ψ : Cslib.Quantum.Qubits n) :
    ‖Cslib.Quantum.Circuit.eval (pqcCircuit θ') ψ -
        Cslib.Quantum.Circuit.eval (pqcCircuit θ) ψ‖ ≤
      (∑ l : Fin L, ∑ i : Fin n, 2 * |Real.sin ((θ' l i - θ l i) / 4)|) * ‖ψ‖ := by
  have h := eval_flatMap_pqcLayer_dist_le (List.finRange L) θ θ' ψ
  simpa [pqcCircuit, Fin.sum_univ_def] using h

/-- Linear `L¹` parameter-perturbation bound for the Eq. (6) PQC:
`‖M(θ') |ψ⟩ - M(θ) |ψ⟩‖ ≤ ((∑_{l,i} |θ'_{l,i} - θ_{l,i}|) / 2) * ‖|ψ⟩‖`. -/
theorem pqcCircuit_param_perturbation_l1_bound {L n : ℕ} (θ θ' : Fin L → Fin n → ℝ)
    (ψ : Cslib.Quantum.Qubits n) :
    ‖Cslib.Quantum.Circuit.eval (pqcCircuit θ') ψ -
        Cslib.Quantum.Circuit.eval (pqcCircuit θ) ψ‖ ≤
      ((∑ l : Fin L, ∑ i : Fin n, |θ' l i - θ l i|) / 2) * ‖ψ‖ := by
  refine (pqcCircuit_param_perturbation_bound θ θ' ψ).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg ψ)
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  have hsin : |Real.sin ((θ' l i - θ l i) / 4)| ≤ |(θ' l i - θ l i) / 4| := Real.abs_sin_le_abs
  have h4 : |(θ' l i - θ l i) / 4| = |θ' l i - θ l i| / 4 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  linarith

/-- Global noise confinement of the Eq. (6) PQC under arbitrary parameter perturbations:
regardless of circuit depth `L` or parameter error magnitude, `‖M(θ') |ψ⟩ - M(θ) |ψ⟩‖ ≤ 2 ‖|ψ⟩‖`. -/
theorem pqcCircuit_param_perturbation_le_two_norm {L n : ℕ} (θ θ' : Fin L → Fin n → ℝ)
    (ψ : Cslib.Quantum.Qubits n) :
    ‖Cslib.Quantum.Circuit.eval (pqcCircuit θ') ψ -
        Cslib.Quantum.Circuit.eval (pqcCircuit θ) ψ‖ ≤ 2 * ‖ψ‖ := by
  calc ‖Cslib.Quantum.Circuit.eval (pqcCircuit θ') ψ -
          Cslib.Quantum.Circuit.eval (pqcCircuit θ) ψ‖
      ≤ ‖Cslib.Quantum.Circuit.eval (pqcCircuit θ') ψ‖ +
          ‖Cslib.Quantum.Circuit.eval (pqcCircuit θ) ψ‖ := norm_sub_le _ _
    _ = ‖ψ‖ + ‖ψ‖ := by rw [pqcCircuit_norm_eval, pqcCircuit_norm_eval]
    _ = 2 * ‖ψ‖ := by ring

/-- `4π`-periodicity of the Eq. (6) PQC in every parameter angle. -/
theorem pqcCircuit_period_four_pi {L n : ℕ} (θ : Fin L → Fin n → ℝ) (k : Fin L → Fin n → ℤ) :
    pqcCircuit (fun l i => θ l i + k l i * (4 * Real.pi)) = pqcCircuit θ := by
  simp only [pqcCircuit, pqcLayerCircuit, pqcRotationLayer, placedRx]
  congr 1
  funext l
  congr 1
  congr 1
  funext i
  simp [rxGate_add_int_four_pi]

end Papers.arxiv_2412_01858
