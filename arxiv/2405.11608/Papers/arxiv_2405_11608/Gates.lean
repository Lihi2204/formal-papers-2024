module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Mata Ali, Adriano Mauricio Lusso,
   Edgar Mencia, "Private Delegated Quantum Computing for User-Level and Industry-Level
   Settings", arXiv:2405.11608, https://arxiv.org/abs/2405.11608. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Computability.Circuit.Quantum.PhaseCode
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import CslibFrontier.Foundations.Quantum.Clifford
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quantum Gates, Circuit Decompositions, and MBQC Primitives (`arXiv:2405.11608`)

This module defines the rotation, controlled-phase, swap, wire-permutation, and MBQC gates used
throughout Alejandro Mata Ali, Adriano Mauricio Lusso, and Edgar Mencia, *Private Delegated Quantum
Computing for User-Level and Industry-Level Settings* (`arXiv:2405.11608`), built directly on the
canonical `Cslib.Quantum.Gate`, `Cslib.Quantum.PlacedGate`, `Cslib.Quantum.Circuit`, and
`Cslib.Quantum.pauliString` carriers.

## Main definitions

* `Papers.arxiv_2405_11608.phaseGate`, `rz`, `rx`, `ry`, `rzz`: standard rotation and phase
  gates on `Cslib.Quantum.Gate`.
* `Papers.arxiv_2405_11608.cz`, `ccz`, `swap`, `phaseS`: two- and three-qubit gates reusing
  `Cslib.Quantum.Gate.controlled`, `Cslib.Quantum.Gate.pauliZ`, `Cslib.Quantum.Gate.ofInvolutive`,
  and `Cslib.Quantum.Gate.ctrlPhase`.
* `Papers.arxiv_2405_11608.wirePerm`: register-level qubit wire permutation unitary.
* `Papers.arxiv_2405_11608.printedJMatrix`, `mbqcJMatrix`, `mbqcJ`: the printed Equation (1)
  matrix (`main.tex:153-158`) and its standard unitary Danos–Kashefi–Panangaden repair.
* `Papers.arxiv_2405_11608.graphState`: MBQC graph state `|G⟩` (`main.tex:112-150`).

## Main results

* `Papers.arxiv_2405_11608.rzz_eq_cnot_rz_cnot`, `placedRZZ_eq_cnot_rz_cnot`: Figure 1
  (`fig: RZZ`, `main.tex:58-74`) decomposition `RZZ(θ) = CNOT · (I ⊗ RZ(θ)) · CNOT`.
* `Papers.arxiv_2405_11608.rz_mul`, `rz_list_prod`, `rx_mul`, `ry_mul`: additive rotation-angle
  splitting (`main.tex:314, 326`).
* `Papers.arxiv_2405_11608.place_comm_of_disjoint`, `wirePerm_conj_placedGate`: disjoint-wire
  gate commutation and wire-permutation conjugation.
* `Papers.arxiv_2405_11608.printedJMatrix_mem_unitaryGroup_iff`,
  `printedJMatrix_zero_not_unitary`: exact unitarity characterization and counterexample for the
  printed Equation (1) matrix (`main.tex:153-158`), together with `mbqcJMatrix_mem_unitaryGroup`
  and gate-generation identities for the repaired `mbqcJ`.
* `Papers.arxiv_2405_11608.norm_graphState`, `graphState_stabilizer`: normalization and
  stabilizer property of MBQC graph states (`main.tex:112-150`).
-/

public section

namespace Papers.arxiv_2405_11608

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped ComplexOrder

/-! ### Wire embeddings and placed-gate constructors -/

/-- Single-wire embedding `0 ↦ i` into an `n`-qubit register. -/
def emb1 {n : ℕ} (i : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => i, fun a b _ => Subsingleton.elim a b⟩

/-- Two-wire embedding `(0, 1) ↦ (i, j)` for distinct wires `i ≠ j`. -/
def emb2 {n : ℕ} {i j : Fin n} (hij : i ≠ j) : Fin 2 ↪ Fin n :=
  ⟨fun k => if k = 0 then i else j, by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all⟩

/-- Three-wire embedding `(0, 1, 2) ↦ (i, j, k)` for pairwise distinct wires. -/
def emb3 {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Fin 3 ↪ Fin n :=
  ⟨fun m => if m = 0 then i else if m = 1 then j else k, by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all⟩

@[simp] theorem emb1_apply {n : ℕ} (i : Fin n) (a : Fin 1) : emb1 i a = i := by rfl

@[simp] theorem emb2_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) : emb2 hij 0 = i := by rfl

@[simp] theorem emb2_one {n : ℕ} {i j : Fin n} (hij : i ≠ j) : emb2 hij 1 = j := by rfl

@[simp] theorem emb3_zero {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    emb3 hij hik hjk 0 = i := by rfl

@[simp] theorem emb3_one {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    emb3 hij hik hjk 1 = j := by rfl

@[simp] theorem emb3_two {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    emb3 hij hik hjk 2 = k := by rfl

/-- Place a 1-qubit gate on wire `i`. -/
def placed1 {n : ℕ} (U : Gate 1) (i : Fin n) : PlacedGate n :=
  ⟨1, U, emb1 i⟩

/-- Place a 2-qubit gate on distinct wires `(i, j)`. -/
def placed2 {n : ℕ} (U : Gate 2) {i j : Fin n} (hij : i ≠ j) : PlacedGate n :=
  ⟨2, U, emb2 hij⟩

/-- Place a 3-qubit gate on pairwise distinct wires `(i, j, k)`. -/
def placed3 {n : ℕ} (U : Gate 3) {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    PlacedGate n :=
  ⟨3, U, emb3 hij hik hjk⟩

@[simp] theorem placed1_arity {n : ℕ} (U : Gate 1) (i : Fin n) : (placed1 U i).arity = 1 := by rfl

@[simp] theorem placed2_arity {n : ℕ} (U : Gate 2) {i j : Fin n} (hij : i ≠ j) :
    (placed2 U hij).arity = 2 := by rfl

@[simp] theorem placed3_arity {n : ℕ} (U : Gate 3) {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : (placed3 U hij hik hjk).arity = 3 := by rfl

/-- The wire image of `placed1 U i` is `{i}`. -/
theorem placed1_wires_mem {n : ℕ} (U : Gate 1) (i : Fin n) (a : Fin (placed1 U i).arity) :
    (placed1 U i).wires a = i := by rfl

/-- The wires of `placed2 U hij` are `i` and `j`. -/
theorem placed2_wires_mem {n : ℕ} (U : Gate 2) {i j : Fin n} (hij : i ≠ j)
    (a : Fin (placed2 U hij).arity) :
    (placed2 U hij).wires a = i ∨ (placed2 U hij).wires a = j := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ### Diagonal gate helper and standard single-qubit and multi-qubit gates -/

private theorem diagonal_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℂ) (hd : ∀ x, d x * star (d x) = 1) :
    Matrix.diagonal d ∈ unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1 with x
  exact hd x

private theorem exp_i_mul_conj (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) * star (Complex.exp (Complex.I * (θ : ℂ))) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
  have h : Complex.I * (θ : ℂ) + -Complex.I * (θ : ℂ) = 0 := by ring
  rw [h, Complex.exp_zero]

private theorem exp_neg_i_mul_conj (θ : ℝ) :
    Complex.exp (-(Complex.I * (θ : ℂ))) * star (Complex.exp (-(Complex.I * (θ : ℂ)))) = 1 := by
  simpa [neg_mul] using exp_i_mul_conj (-θ)

/-- Single-qubit phase gate `P(θ) = diag(1, e^{iθ})`. -/
noncomputable def phaseGate (θ : ℝ) : Gate 1 :=
  ⟨Matrix.diagonal fun x => if x 0 then Complex.exp (Complex.I * (θ : ℂ)) else 1,
    diagonal_mem_unitaryGroup _ fun x => by
      cases hx : x 0
      · simp
      · simpa using exp_i_mul_conj θ⟩

/-- Entry formula for `phaseGate θ`. -/
theorem phaseGate_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (phaseGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y = x then (if x 0 then Complex.exp (Complex.I * (θ : ℂ)) else 1) else 0 := by
  by_cases h : y = x <;> simp [phaseGate, h]

/-- Standard `Z`-rotation gate `RZ(θ) = exp(-i (θ / 2) Z) = diag(e^{-iθ/2}, e^{iθ/2})`. -/
noncomputable def rz (θ : ℝ) : Gate 1 :=
  ⟨Matrix.diagonal fun x =>
      if x 0 then Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
      else Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))),
    diagonal_mem_unitaryGroup _ fun x => by
      cases hx : x 0
      · simpa using exp_neg_i_mul_conj (θ / 2)
      · simpa using exp_i_mul_conj (θ / 2)⟩

/-- Entry formula for `rz θ`. -/
theorem rz_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (rz θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y = x then
        (if x 0 then Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
         else Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))))
      else 0 := by
  by_cases h : y = x <;> simp [rz, h]

/-- `RZ(0) = I`. -/
@[simp] theorem rz_zero : rz 0 = 1 := by
  apply Subtype.ext
  ext y x
  rw [rz_apply, OneMemClass.coe_one, Matrix.one_apply]
  by_cases h : y = x
  · subst h; cases y 0 <;> simp
  · simp [h]

/-- Additive composition law `RZ(θ₁) * RZ(θ₂) = RZ(θ₁ + θ₂)` (`main.tex:314, 326`). -/
theorem rz_mul (θ₁ θ₂ : ℝ) : rz θ₁ * rz θ₂ = rz (θ₁ + θ₂) := by
  apply Subtype.ext
  change Matrix.diagonal _ * Matrix.diagonal _ = Matrix.diagonal _
  rw [Matrix.diagonal_mul_diagonal]
  congr 1 with x
  cases x 0 <;> simp only [Bool.false_eq_true, ↓reduceIte, ← Complex.exp_add] <;>
    congr 1 <;> push_cast <;> ring

/-- List-product angle splitting `∏_i RZ(θ_i) = RZ(∑_i θ_i)` (`main.tex:314`). -/
theorem rz_list_prod (angles : List ℝ) : (angles.map rz).prod = rz angles.sum := by
  induction angles with
  | nil => simp
  | cons θ rest ih => simp [ih, rz_mul]

/-- `RZ(θ + 2π) = -RZ(θ)` (periodicity up to global phase `-1`). -/
theorem rz_add_two_pi (θ : ℝ) :
    (rz (θ + 2 * Real.pi) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      -(rz θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
  ext y x
  rw [Matrix.neg_apply, rz_apply, rz_apply]
  by_cases h : y = x
  · subst h
    have h1 : Complex.I * (((θ + 2 * Real.pi) / 2 : ℝ) : ℂ) =
        Complex.I * ((θ / 2 : ℝ) : ℂ) + Real.pi * Complex.I := by push_cast; ring
    have h2 : -(Complex.I * (((θ + 2 * Real.pi) / 2 : ℝ) : ℂ)) =
        -(Complex.I * ((θ / 2 : ℝ) : ℂ)) + -(Real.pi * Complex.I) := by push_cast; ring
    cases y 0
    · simp only [Bool.false_eq_true, ↓reduceIte, h2, Complex.exp_add, Complex.exp_neg,
        Complex.exp_pi_mul_I]
      ring
    · simp only [↓reduceIte, h1, Complex.exp_add, Complex.exp_pi_mul_I]
      ring
  · simp [h]

/-- Standard `X`-rotation gate `RX(θ) = H · RZ(θ) · H = exp(-i (θ / 2) X)`. -/
noncomputable def rx (θ : ℝ) : Gate 1 :=
  Gate.hadamard * rz θ * Gate.hadamard

/-- Entry formula for `rx θ`: `cos(θ / 2) I - i sin(θ / 2) X`. -/
theorem rx_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (rx θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (Real.cos (θ / 2) : ℂ) else -Complex.I * (Real.sin (θ / 2) : ℂ) := by
  rw [rx, Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply]
  let eqv : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
  rw [← Fintype.sum_equiv eqv _ _ (fun _ => rfl), Fintype.sum_bool]
  simp only [Matrix.mul_apply]
  have hsum (u : Fin 1 → Bool) :
      ∑ z : Fin 1 → Bool, (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y z *
          (rz θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) z u =
        (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y u *
          (if u 0 then Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
           else Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ)))) := by
    rw [Finset.sum_eq_single u (fun w _ hw => by simp [rz_apply, hw]) (by simp)]
    simp [rz_apply]
  rw [hsum, hsum]
  simp only [eqv, Equiv.funUnique_symm_apply, Gate.hadamard_apply]
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hcos : (Real.cos (θ / 2) : ℂ) =
      (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) +
        Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ)))) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
    congr 1; ring_nf
  have hsin : -Complex.I * (Real.sin (θ / 2) : ℂ) =
      (Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) -
        Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))) / 2 := by
    rw [Complex.ofReal_sin, Complex.sin]
    have hmul : ((θ / 2 : ℝ) : ℂ) * Complex.I = Complex.I * ((θ / 2 : ℝ) : ℂ) := mul_comm _ _
    rw [hmul]
    field_simp
    rw [Complex.I_sq]
    ring
  cases hy : y 0 <;> cases hx : x 0 <;>
    simp only [Bool.false_and, Bool.true_and, Bool.and_false, ↓reduceIte, Bool.false_eq_true,
      Bool.true_eq_false]
  · rw [hcos]
    calc
      1 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
          (1 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) +
        1 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) *
          (1 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
        = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) +
              Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ)))) := by ring
      _ = _ := by rw [hsq]; ring
  · rw [hsin]
    calc
      1 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
          (-1 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) +
        1 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) *
          (1 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
        = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
            (Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) -
              Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))) := by ring
      _ = _ := by rw [hsq]; ring
  · rw [hsin]
    calc
      -1 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
          (1 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) +
        1 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) *
          (1 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
        = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
            (Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) -
              Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))) := by ring
      _ = _ := by rw [hsq]; ring
  · rw [hcos]
    calc
      -1 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
          (-1 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) +
        1 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) *
          (1 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
        = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) +
              Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ)))) := by ring
      _ = _ := by rw [hsq]; ring

/-- `RX(0) = I`. -/
@[simp] theorem rx_zero : rx 0 = 1 := by
  simp [rx, Gate.hadamard_mul_self]

/-- Additive composition law `RX(θ₁) * RX(θ₂) = RX(θ₁ + θ₂)`. -/
theorem rx_mul (θ₁ θ₂ : ℝ) : rx θ₁ * rx θ₂ = rx (θ₁ + θ₂) := by
  simp only [rx, mul_assoc]
  rw [← mul_assoc Gate.hadamard Gate.hadamard, Gate.hadamard_mul_self, one_mul,
    ← mul_assoc (rz θ₁) (rz θ₂), rz_mul]

/-- List-product angle splitting `∏_i RX(θ_i) = RX(∑_i θ_i)`. -/
theorem rx_list_prod (angles : List ℝ) : (angles.map rx).prod = rx angles.sum := by
  induction angles with
  | nil => simp
  | cons θ rest ih => simp [ih, rx_mul]

/-- Phase gate `S = diag(1, i)`, directly reusing `Cslib.Quantum.Gate.ctrlPhase 1`. -/
noncomputable abbrev phaseS : Gate 1 := Gate.ctrlPhase 1

/-- Standard `Y`-rotation gate `RY(θ) = S · RX(θ) · S⁻¹ = exp(-i (θ / 2) Y)`. -/
noncomputable def ry (θ : ℝ) : Gate 1 :=
  phaseS * rx θ * phaseS⁻¹

/-- Entry formula for `ry θ`: `[[cos(θ/2), -sin(θ/2)], [sin(θ/2), cos(θ/2)]]`. -/
theorem ry_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (ry θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (Real.cos (θ / 2) : ℂ)
      else if y 0 then (Real.sin (θ / 2) : ℂ) else -(Real.sin (θ / 2) : ℂ) := by
  rw [ry, Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply]
  have hS : ∀ (inv : Bool) (u v : Fin 1 → Bool),
      ((bif inv then (Gate.ctrlPhase 1)⁻¹ else Gate.ctrlPhase 1 : Gate 1) :
        Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) u v =
        if u = v then (if u 0 then (bif inv then -Complex.I else Complex.I) else 1) else 0 := by
    intro inv u v
    rw [Gate.ctrlPhase_cond_apply]
    by_cases h : u = v
    · subst h; simp [Fin.forall_fin_one]
    · simp [h]
  have hS_inv : ∀ u v : Fin 1 → Bool,
      ((phaseS⁻¹ : Gate 1) : Matrix _ _ ℂ) u v =
        if u = v then (if u 0 then -Complex.I else 1) else 0 := fun u v => hS true u v
  have hS_fwd : ∀ u v : Fin 1 → Bool,
      (phaseS : Matrix _ _ ℂ) u v =
        if u = v then (if u 0 then Complex.I else 1) else 0 := fun u v => hS false u v
  rw [Finset.sum_eq_single x (fun w _ hw => by simp [hS_inv, hw]) (by simp)]
  rw [Matrix.mul_apply,
    Finset.sum_eq_single y (fun w _ hw => by simp [hS_fwd, hw.symm]) (by simp)]
  rw [hS_fwd, hS_inv, rx_apply]
  simp only [↓reduceIte]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  cases hy : y 0 <;> cases hx : x 0 <;>
    simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
  · ring
  · calc
      1 * (-Complex.I * (Real.sin (θ / 2) : ℂ)) * -Complex.I
        = (Complex.I * Complex.I) * (Real.sin (θ / 2) : ℂ) := by ring
      _ = -(Real.sin (θ / 2) : ℂ) := by rw [hI2]; ring
  · calc
      Complex.I * (-Complex.I * (Real.sin (θ / 2) : ℂ)) * 1
        = -(Complex.I * Complex.I) * (Real.sin (θ / 2) : ℂ) := by ring
      _ = (Real.sin (θ / 2) : ℂ) := by rw [hI2]; ring
  · calc
      Complex.I * (Real.cos (θ / 2) : ℂ) * -Complex.I
        = -(Complex.I * Complex.I) * (Real.cos (θ / 2) : ℂ) := by ring
      _ = (Real.cos (θ / 2) : ℂ) := by rw [hI2]; ring

/-- `RY(0) = I`. -/
@[simp] theorem ry_zero : ry 0 = 1 := by
  simp [ry]

/-- Additive composition law `RY(θ₁) * RY(θ₂) = RY(θ₁ + θ₂)`. -/
theorem ry_mul (θ₁ θ₂ : ℝ) : ry θ₁ * ry θ₂ = ry (θ₁ + θ₂) := by
  simp only [ry, mul_assoc]
  rw [← mul_assoc phaseS⁻¹ phaseS, inv_mul_cancel, one_mul,
    ← mul_assoc (rx θ₁) (rx θ₂), rx_mul]

/-- List-product angle splitting `∏_i RY(θ_i) = RY(∑_i θ_i)`. -/
theorem ry_list_prod (angles : List ℝ) : (angles.map ry).prod = ry angles.sum := by
  induction angles with
  | nil => simp
  | cons θ rest ih => simp [ih, ry_mul]

/-- Two-qubit `ZZ`-rotation gate `RZZ(θ) = exp(-i (θ / 2) (Z ⊗ Z))` (`main.tex:57-74`). -/
noncomputable def rzz (θ : ℝ) : Gate 2 :=
  ⟨Matrix.diagonal fun x =>
      if xor (x 1) (x 0) then Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
      else Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))),
    diagonal_mem_unitaryGroup _ fun x => by
      cases hx : xor (x 1) (x 0)
      · simpa using exp_neg_i_mul_conj (θ / 2)
      · simpa using exp_i_mul_conj (θ / 2)⟩

/-- Entry formula for `rzz θ`. -/
theorem rzz_apply (θ : ℝ) (y x : Fin 2 → Bool) :
    (rzz θ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      if y = x then
        (if xor (x 1) (x 0) then Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
         else Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))))
      else 0 := by
  by_cases h : y = x <;> simp [rzz, h]

/-- `RZZ(0) = I`. -/
@[simp] theorem rzz_zero : rzz 0 = 1 := by
  apply Subtype.ext
  ext y x
  rw [rzz_apply, OneMemClass.coe_one, Matrix.one_apply]
  by_cases h : y = x
  · subst h; cases xor (y 1) (y 0) <;> simp
  · simp [h]

/-- Two-qubit controlled-`Z` gate `CZ = Λ(Z)`, reusing `Cslib.Quantum.Gate.controlled` and
`Cslib.Quantum.Gate.pauliZ`. -/
noncomputable abbrev cz : Gate 2 := Gate.controlled Gate.pauliZ

/-- Entry formula for `cz`. -/
theorem cz_apply (y x : Fin 2 → Bool) :
    (cz : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      if y = x then (if x 0 && x 1 then -1 else 1) else 0 := by
  rw [Gate.controlled_apply]
  have hyx : (y = x) ↔ (y 0 = x 0 ∧ y 1 = x 1) := by
    simp only [funext_iff, Fin.forall_fin_two, Fin.isValue]
  by_cases h0 : y 0 = x 0
  · by_cases h1 : y 1 = x 1
    · have heq : y = x := hyx.mpr ⟨h0, h1⟩
      subst heq
      cases y 0 <;> cases y 1 <;> simp
    · have hne : y ≠ x := fun h => h1 (hyx.mp h).2
      cases hx0 : x 0 <;> simp [h0, h1, hne]
  · have hne : y ≠ x := fun h => h0 (hyx.mp h).1
    simp [h0, hne]

/-- `CZ` is involutive: `CZ * CZ = I` (`main.tex:254, 420`). -/
@[simp] theorem cz_mul_self : cz * cz = 1 := by
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, OneMemClass.coe_one, Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single y (fun z _ hz => by
    rw [cz_apply y z, ite_eq_right (fun h => absurd h.symm hz), zero_mul]) (by simp)]
  rw [cz_apply, cz_apply]
  by_cases h : y = x
  · subst h; cases y 0 <;> cases y 1 <;> simp
  · simp [h]

/-- Three-qubit controlled-controlled-`Z` gate `CCZ = diag(1,…,1,-1)` (`main.tex:372, 414`). -/
noncomputable def ccz : Gate 3 :=
  ⟨Matrix.diagonal fun x => if x 0 && x 1 && x 2 then -1 else 1,
    diagonal_mem_unitaryGroup _ fun x => by
      cases x 0 <;> cases x 1 <;> cases x 2 <;> simp⟩

/-- Entry formula for `ccz`. -/
theorem ccz_apply (y x : Fin 3 → Bool) :
    (ccz : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y x =
      if y = x then (if x 0 && x 1 && x 2 then -1 else 1) else 0 := by
  by_cases h : y = x <;> simp [ccz, h]

/-- `CCZ` is involutive: `CCZ * CCZ = I`. -/
@[simp] theorem ccz_mul_self : ccz * ccz = 1 := by
  apply Subtype.ext
  change Matrix.diagonal _ * Matrix.diagonal _ = 1
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1 with x
  cases x 0 <;> cases x 1 <;> cases x 2 <;> simp

/-- `CNOT` is involutive: `CNOT * CNOT = I` (`main.tex:254`). -/
@[simp] theorem cnot_mul_self : Gate.cnot * Gate.cnot = 1 := by
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, OneMemClass.coe_one, Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (Function.update x 1 (x 1 ^^ x 0))
    (fun z _ hz => by rw [Gate.cnot_apply z x, ite_eq_right (fun h => absurd h hz), mul_zero])
    (by simp)]
  rw [Gate.cnot_apply, Gate.cnot_apply]
  have hinv : Function.update (Function.update x 1 (x 1 ^^ x 0)) 1
      ((Function.update x 1 (x 1 ^^ x 0)) 1 ^^ (Function.update x 1 (x 1 ^^ x 0)) 0) = x := by
    ext i; fin_cases i <;> simp
  rw [hinv]
  simp

/-- Two-qubit `SWAP` gate, reusing `Cslib.Quantum.Gate.ofInvolutive`. -/
noncomputable def swap : Gate 2 :=
  Gate.ofInvolutive (fun x i => x (Equiv.swap 0 1 i)) fun x => by
    ext i; simp

/-- Entry formula for `swap`. -/
theorem swap_apply (y x : Fin 2 → Bool) :
    (swap : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      if y = (fun i => x (Equiv.swap 0 1 i)) then 1 else 0 :=
  Gate.ofPerm_apply _ y x

/-- `SWAP` is involutive: `SWAP * SWAP = I`. -/
@[simp] theorem swap_mul_self : swap * swap = 1 := by
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, OneMemClass.coe_one, Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (fun i => x (Equiv.swap 0 1 i))
    (fun z _ hz => by rw [swap_apply z x, ite_eq_right (fun h => absurd h hz), mul_zero]) (by simp)]
  rw [swap_apply, swap_apply]
  have hinv : (fun i : Fin 2 => x (Equiv.swap 0 1 (Equiv.swap 0 1 i))) = x := by
    ext i; simp
  rw [hinv]
  simp

/-! ### Disjoint-wire commutation and wire-permutation unitaries -/

/-- Two gates placed on disjoint sets of wires commute (`main.tex:198, 473-486, 499-512`). -/
theorem place_comm_of_disjoint {n k₁ k₂ : ℕ} {A : Fin k₁ ↪ Fin n} {B : Fin k₂ ↪ Fin n}
    (hdisj : ∀ i j, A i ≠ B j) (U : Gate k₁) (V : Gate k₂) :
    place A U * place B V = place B V * place A U := by
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply, Matrix.mul_apply]
  let z₁ : Fin n → Bool := glue A (x ∘ A) y
  let z₂ : Fin n → Bool := glue B (x ∘ B) y
  by_cases hboth : ∀ j, (¬∃ i, A i = j) → (¬∃ i, B i = j) → y j = x j
  · have hz₁_A : ∀ j, (¬∃ i, A i = j) → y j = z₁ j := fun j hj =>
      (glue_of_not A (x ∘ A) y (fun i hi => hj ⟨i, hi⟩)).symm
    have hz₁_B : ∀ j, (¬∃ i, B i = j) → z₁ j = x j := by
      intro j hjB
      by_cases hjA : ∃ i, A i = j
      · rcases hjA with ⟨i, rfl⟩
        exact glue_apply_emb A (x ∘ A) y i
      · rw [show z₁ j = y j from glue_of_not A (x ∘ A) y (fun i hi => hjA ⟨i, hi⟩)]
        exact hboth j hjA hjB
    have hz₂_B : ∀ j, (¬∃ i, B i = j) → y j = z₂ j := fun j hj =>
      (glue_of_not B (x ∘ B) y (fun i hi => hj ⟨i, hi⟩)).symm
    have hz₂_A : ∀ j, (¬∃ i, A i = j) → z₂ j = x j := by
      intro j hjA
      by_cases hjB : ∃ i, B i = j
      · rcases hjB with ⟨i, rfl⟩
        exact glue_apply_emb B (x ∘ B) y i
      · rw [show z₂ j = y j from glue_of_not B (x ∘ B) y (fun i hi => hjB ⟨i, hi⟩)]
        exact hboth j hjA hjB
    have huniq₁ : ∀ z, (∀ j, (¬∃ i, A i = j) → y j = z j) →
        (∀ j, (¬∃ i, B i = j) → z j = x j) → z = z₁ := by
      intro z hA hB
      ext j
      by_cases hjA : ∃ i, A i = j
      · rcases hjA with ⟨i, rfl⟩
        rw [show z₁ (A i) = x (A i) from glue_apply_emb A (x ∘ A) y i]
        exact hB (A i) (fun ⟨l, hl⟩ => hdisj i l hl.symm)
      · rw [show z₁ j = y j from glue_of_not A (x ∘ A) y (fun i hi => hjA ⟨i, hi⟩)]
        exact (hA j hjA).symm
    have huniq₂ : ∀ z, (∀ j, (¬∃ i, B i = j) → y j = z j) →
        (∀ j, (¬∃ i, A i = j) → z j = x j) → z = z₂ := by
      intro z hB hA
      ext j
      by_cases hjB : ∃ i, B i = j
      · rcases hjB with ⟨i, rfl⟩
        rw [show z₂ (B i) = x (B i) from glue_apply_emb B (x ∘ B) y i]
        exact hA (B i) (fun ⟨l, hl⟩ => hdisj l i hl)
      · rw [show z₂ j = y j from glue_of_not B (x ∘ B) y (fun i hi => hjB ⟨i, hi⟩)]
        exact (hB j hjB).symm
    rw [Finset.sum_eq_single z₁ (fun z _ hz => by
        rw [place_apply, place_apply]
        split_ifs with hA hB
        · exact absurd (huniq₁ z hA hB) hz
        · exact mul_zero _
        · exact zero_mul _
        · exact zero_mul _) (by simp),
      Finset.sum_eq_single z₂ (fun z _ hz => by
        rw [place_apply, place_apply]
        split_ifs with hB hA
        · exact absurd (huniq₂ z hB hA) hz
        · exact mul_zero _
        · exact zero_mul _
        · exact zero_mul _) (by simp)]
    rw [place_apply, place_apply, place_apply, place_apply]
    have h1 : (if ∀ j, (¬∃ i, A i = j) → y j = z₁ j then
        (U : Matrix (Fin k₁ → Bool) (Fin k₁ → Bool) ℂ) (y ∘ A) (z₁ ∘ A) else 0) =
        (U : Matrix (Fin k₁ → Bool) (Fin k₁ → Bool) ℂ) (y ∘ A) (z₁ ∘ A) := by
      split_ifs; rfl
    have h2 : (if ∀ j, (¬∃ i, B i = j) → z₁ j = x j then
        (V : Matrix (Fin k₂ → Bool) (Fin k₂ → Bool) ℂ) (z₁ ∘ B) (x ∘ B) else 0) =
        (V : Matrix (Fin k₂ → Bool) (Fin k₂ → Bool) ℂ) (z₁ ∘ B) (x ∘ B) := by
      split_ifs; rfl
    have h3 : (if ∀ j, (¬∃ i, B i = j) → y j = z₂ j then
        (V : Matrix (Fin k₂ → Bool) (Fin k₂ → Bool) ℂ) (y ∘ B) (z₂ ∘ B) else 0) =
        (V : Matrix (Fin k₂ → Bool) (Fin k₂ → Bool) ℂ) (y ∘ B) (z₂ ∘ B) := by
      split_ifs; rfl
    have h4 : (if ∀ j, (¬∃ i, A i = j) → z₂ j = x j then
        (U : Matrix (Fin k₁ → Bool) (Fin k₁ → Bool) ℂ) (z₂ ∘ A) (x ∘ A) else 0) =
        (U : Matrix (Fin k₁ → Bool) (Fin k₁ → Bool) ℂ) (z₂ ∘ A) (x ∘ A) := by
      split_ifs; rfl
    rw [h1, h2, h3, h4]
    have hz₁_compA : z₁ ∘ A = x ∘ A := glue_comp A (x ∘ A) y
    have hz₁_compB : z₁ ∘ B = y ∘ B := by
      ext j; exact glue_of_not A (x ∘ A) y (fun i hi => hdisj i j hi)
    have hz₂_compB : z₂ ∘ B = x ∘ B := glue_comp B (x ∘ B) y
    have hz₂_compA : z₂ ∘ A = y ∘ A := by
      ext i; exact glue_of_not B (x ∘ B) y (fun j hj => hdisj i j hj.symm)
    rw [hz₁_compA, hz₁_compB, hz₂_compB, hz₂_compA, mul_comm]
  · push Not at hboth
    rcases hboth with ⟨j₀, hjA, hjB, hjne⟩
    have hjA' : ¬∃ i, A i = j₀ := fun ⟨i, hi⟩ => hjA i hi
    have hjB' : ¬∃ i, B i = j₀ := fun ⟨i, hi⟩ => hjB i hi
    have hlhs : ∑ z : Fin n → Bool,
        (place A U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y z *
          (place B V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) z x = 0 := by
      refine Finset.sum_eq_zero fun z _ => ?_
      rw [place_apply, place_apply]
      split_ifs with hA hB
      · exact absurd ((hA j₀ hjA').trans (hB j₀ hjB')) hjne
      · exact mul_zero _
      · exact zero_mul _
      · exact zero_mul _
    have hrhs : ∑ z : Fin n → Bool,
        (place B V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y z *
          (place A U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) z x = 0 := by
      refine Finset.sum_eq_zero fun z _ => ?_
      rw [place_apply, place_apply]
      split_ifs with hB hA
      · exact absurd ((hB j₀ hjB').trans (hA j₀ hjA')) hjne
      · exact mul_zero _
      · exact zero_mul _
      · exact zero_mul _
    rw [hlhs, hrhs]

/-- Register-level wire permutation unitary `wirePerm σ`: moves logical qubit `i` to physical
wire `σ i`, i.e., `wirePerm σ |x⟩ = |x ∘ σ⁻¹⟩`. -/
noncomputable def wirePerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    unitaryGroup (Fin n → Bool) ℂ :=
  Gate.ofPerm (Equiv.arrowCongr σ (Equiv.refl Bool))

/-- Entry formula for `wirePerm σ`. -/
theorem wirePerm_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (y x : Fin n → Bool) :
    (wirePerm σ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if y = x ∘ σ.symm then 1 else 0 :=
  Gate.ofPerm_apply _ y x

/-- `wirePerm 1 = 1`. -/
@[simp] theorem wirePerm_one {n : ℕ} : wirePerm (1 : Equiv.Perm (Fin n)) = 1 := by
  apply Subtype.ext
  ext y x
  rw [wirePerm_apply, OneMemClass.coe_one, Matrix.one_apply]
  rfl

/-- `wirePerm` is multiplicative: `wirePerm (τ * σ) = wirePerm τ * wirePerm σ`. -/
theorem wirePerm_mul {n : ℕ} (τ σ : Equiv.Perm (Fin n)) :
    wirePerm (τ * σ) = wirePerm τ * wirePerm σ := by
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply]
  rw [Finset.sum_eq_single (x ∘ σ.symm)
    (fun z _ hz => by
      rw [wirePerm_apply σ z x, ite_eq_right (fun h => absurd h hz), mul_zero]) (by simp)]
  rw [wirePerm_apply, wirePerm_apply, wirePerm_apply]
  have hcomp : x ∘ (τ * σ).symm = (x ∘ σ.symm) ∘ τ.symm := by
    ext i; rfl
  simp only [hcomp, ↓reduceIte, mul_one]

/-- Inverse of a wire permutation: `(wirePerm σ)⁻¹ = wirePerm σ⁻¹`. -/
theorem wirePerm_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (wirePerm σ)⁻¹ = wirePerm σ⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [← wirePerm_mul, mul_inv_cancel, wirePerm_one]

/-- Conjugating a placed gate by `wirePerm σ` relabels its wires via `PlacedGate.mapWires`. -/
theorem wirePerm_conj_placedGate {n : ℕ} (σ : Equiv.Perm (Fin n)) (g : PlacedGate n) :
    wirePerm σ * g.matrix * (wirePerm σ)⁻¹ = (g.mapWires σ.toEmbedding).matrix := by
  rw [wirePerm_inv]
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply]
  rw [Finset.sum_eq_single (x ∘ σ)
      (fun z _ hz => by
        rw [wirePerm_apply σ⁻¹ z x]
        have hsymm : (σ⁻¹ : Equiv.Perm (Fin n)).symm = σ := rfl
        rw [hsymm, ite_eq_right (fun h => absurd h hz), mul_zero]) (by simp)]
  rw [Matrix.mul_apply,
    Finset.sum_eq_single (y ∘ σ)
      (fun z _ hz => by
        rw [wirePerm_apply σ y z]
        have hne : y ≠ z ∘ σ.symm := fun h => hz (by ext i; simp [h])
        rw [ite_eq_right (fun h => absurd h hne), zero_mul]) (by simp)]
  have hy : y = (y ∘ σ) ∘ σ.symm := by ext i; simp
  have hx : x ∘ σ = x ∘ (σ⁻¹ : Equiv.Perm (Fin n)).symm := rfl
  have hagree : AgreeOff σ.toEmbedding y x := fun j hj =>
    absurd (σ.apply_symm_apply j) (hj (σ.symm j))
  rw [wirePerm_apply, wirePerm_apply, PlacedGate.matrix_apply, PlacedGate.matrix_mapWires,
    ite_eq_left_of_eq_true _ _ (eq_true hy), ite_eq_left_of_eq_true _ _ (eq_true hx), one_mul,
    mul_one, ite_eq_left_of_eq_true _ _ (eq_true hagree), PlacedGate.matrix_apply]
  rfl

/-- Conjugating a full circuit unitary by `wirePerm σ` relabels every gate in the circuit. -/
theorem wirePerm_conj_circuit {n : ℕ} (σ : Equiv.Perm (Fin n)) (C : Circuit n) :
    wirePerm σ * Circuit.matrix C * (wirePerm σ)⁻¹ =
      Circuit.matrix (Circuit.mapWires σ.toEmbedding C) := by
  induction C with
  | nil => simp
  | cons g rest ih =>
    simp only [Circuit.matrix_cons, Circuit.mapWires_cons]
    calc
      wirePerm σ * (Circuit.matrix rest * g.matrix) * (wirePerm σ)⁻¹
        = (wirePerm σ * Circuit.matrix rest * (wirePerm σ)⁻¹) *
            (wirePerm σ * g.matrix * (wirePerm σ)⁻¹) := by group
      _ = Circuit.matrix (Circuit.mapWires σ.toEmbedding rest) *
            (g.mapWires σ.toEmbedding).matrix := by rw [ih, wirePerm_conj_placedGate]

/-- Placing `swap` on distinct wires `(i, j)` equals `wirePerm (Equiv.swap i j)`. -/
theorem placedSwap_eq_wirePerm {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (placed2 swap hij).matrix = wirePerm (Equiv.swap i j) := by
  apply Subtype.ext
  ext y x
  rw [PlacedGate.matrix_apply, wirePerm_apply]
  change (if ∀ l, (¬∃ k, emb2 hij k = l) → y l = x l then
      (swap : Matrix _ _ ℂ) (y ∘ emb2 hij) (x ∘ emb2 hij) else 0) = _
  rw [swap_apply]
  have hiff : (y = x ∘ (Equiv.swap i j).symm) ↔
      ((∀ l, (¬∃ k, emb2 hij k = l) → y l = x l) ∧
        y ∘ emb2 hij = fun k => x (emb2 hij (Equiv.swap 0 1 k))) := by
    constructor
    · intro h
      refine ⟨fun l hl => ?_, ?_⟩
      · have hli : l ≠ i := fun h1 => hl ⟨0, h1.symm⟩
        have hlj : l ≠ j := fun h1 => hl ⟨1, h1.symm⟩
        simp [h, Equiv.swap_apply_of_ne_of_ne hli hlj]
      · ext k; fin_cases k <;> simp [h]
    · rintro ⟨hoff, hon⟩
      ext l
      by_cases hli : l = i
      · subst hli
        have := congrFun hon 0
        simpa using this
      · by_cases hlj : l = j
        · subst hlj
          have := congrFun hon 1
          simpa using this
        · have hnot : ¬∃ k, emb2 hij k = l := by
            rintro ⟨k, hk⟩
            fin_cases k
            · exact hli hk.symm
            · exact hlj hk.symm
          simp [hoff l hnot, Equiv.swap_apply_of_ne_of_ne hli hlj]
  split_ifs with h1 h2 h3 h4 h5
  · rfl
  · exact absurd (hiff.mpr ⟨h1, h2⟩) h3
  · exact absurd (hiff.mp h4).2 h2
  · rfl
  · exact absurd (hiff.mp h5).1 h1
  · rfl

/-! ### Figure 1 (`fig: RZZ`, `main.tex:58-74`): `RZZ` gate decomposition -/

/-- **Figure 1 (`fig: RZZ`, `main.tex:58-74`)**: exact two-qubit decomposition
`RZZ(θ) = CNOT · (I ⊗ RZ(θ)) · CNOT`. -/
theorem rzz_eq_cnot_rz_cnot (θ : ℝ) :
    Gate.cnot * (placed1 (rz θ) (1 : Fin 2)).matrix * Gate.cnot = rzz θ := by
  rw [placed1, PlacedGate.matrix]
  dsimp only
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply]
  let x' : Fin 2 → Bool := Function.update x 1 (x 1 ^^ x 0)
  rw [Finset.sum_eq_single x' (fun z _ hz => by
      rw [Gate.cnot_apply z x, ite_eq_right (fun h => absurd h hz), mul_zero]) (by simp)]
  rw [Matrix.mul_apply,
    Finset.sum_eq_single x' (fun z _ hz => by
      rw [place_apply]
      split_ifs with h
      · have hne : z ∘ emb1 (1 : Fin 2) ≠ x' ∘ emb1 (1 : Fin 2) := by
          intro h1
          apply hz
          ext j; fin_cases j
          · exact h 0 (fun ⟨i, hi⟩ => by rw [emb1_apply] at hi; exact absurd hi (by decide))
          · exact congrFun h1 0
        rw [rz_apply, ite_eq_right_of_eq_false _ _ (eq_false hne), mul_zero]
      · exact mul_zero _) (by simp)]
  rw [Gate.cnot_apply y x', place_apply, Gate.cnot_apply x' x, rz_apply, rzz_apply]
  have hinv : Function.update x' 1 (x' 1 ^^ x' 0) = x := by
    ext i; fin_cases i <;> simp [x']
  rw [hinv]
  by_cases hyx : y = x
  · subst hyx
    have htriv : ∀ j : Fin 2, (¬∃ i : Fin 1, emb1 (1 : Fin 2) i = j) → x' j = x' j :=
      fun _ _ => rfl
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true htriv),
      ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true rfl),
      ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    simp [x']
  · simp [hyx]

/-- **Figure 1 (`fig: RZZ`, `main.tex:58-74`) on arbitrary distinct wires**:
placing `RZZ(θ)` on `(c, t)` equals `CNOT(c, t) · RZ_t(θ) · CNOT(c, t)` in circuit order. -/
theorem placedRZZ_eq_cnot_rz_cnot {n : ℕ} {c t : Fin n} (hct : c ≠ t) (θ : ℝ) :
    Circuit.matrix [placed2 Gate.cnot hct, placed1 (rz θ) t, placed2 Gate.cnot hct] =
      (placed2 (rzz θ) hct).matrix := by
  simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, PlacedGate.matrix, placed1, placed2]
  have hrz : place (emb1 t) (rz θ) =
      place (emb2 hct) (place (emb1 (1 : Fin 2)) (rz θ)) := by
    apply Subtype.ext
    ext y x
    rw [place_apply, place_apply, place_apply]
    have hiff : (∀ j, (¬∃ i, emb1 t i = j) → y j = x j) ↔
        ((∀ j, (¬∃ i, emb2 hct i = j) → y j = x j) ∧
          ∀ k, (¬∃ i, emb1 (1 : Fin 2) i = k) → (y ∘ emb2 hct) k = (x ∘ emb2 hct) k) := by
      constructor
      · intro h
        refine ⟨fun j hj => h j (fun ⟨i, hi⟩ => hj ⟨1, hi⟩), fun k hk => ?_⟩
        fin_cases k
        · exact h c (fun ⟨i, hi⟩ => hct hi.symm)
        · exact absurd ⟨0, rfl⟩ hk
      · rintro ⟨h1, h2⟩ j hj
        by_cases hjc : j = c
        · subst hjc
          exact h2 0 (fun ⟨i, hi⟩ => by simp at hi)
        · exact h1 j (fun ⟨k, hk⟩ => by
            fin_cases k
            · exact hjc hk.symm
            · exact hj ⟨0, hk⟩)
    split_ifs with h h1 h2 h1' h2'
    · rfl
    · exact absurd (hiff.mp h).2 h2
    · exact absurd (hiff.mp h).1 h1
    · exact absurd (hiff.mpr ⟨h1', h2'⟩) h
    · rfl
    · rfl
  rw [hrz, ← map_mul, ← map_mul]
  congr 1
  exact rzz_eq_cnot_rz_cnot θ

/-- **Trap `CNOT` cancellation (`main.tex:254`)**: placing two `CNOT`s around `I` (or `RZ(0)`)
on distinct wires `(c, t)` equals the identity unitary. -/
theorem placedCNOT_trap_cancel {n : ℕ} {c t : Fin n} (hct : c ≠ t) :
    Circuit.matrix [placed2 Gate.cnot hct, placed1 (rz 0) t, placed2 Gate.cnot hct] = 1 := by
  rw [placedRZZ_eq_cnot_rz_cnot, rzz_zero]
  exact map_one _

/-! ### Equation (1) (`main.tex:153-158`): MBQC `J(θ)` gate discrepancy and repair -/

/-- The `2 × 2` matrix printed in Equation (1) (`main.tex:153-158`):
`(1 / √2) [[1, e^{iθ}], [1, e^{-iθ}]]`. -/
noncomputable def printedJMatrix (θ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun b c =>
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      if c then (if b then Complex.exp (-(Complex.I * (θ : ℂ)))
                 else Complex.exp (Complex.I * (θ : ℂ)))
      else 1

/-- Exact Gram matrix `J_printed(θ)ᴴ * J_printed(θ)`: diagonal entries are `1`, off-diagonal
entries are `cos θ`. -/
theorem printedJMatrix_conjTranspose_mul (θ : ℝ) (b c : Bool) :
    ((printedJMatrix θ)ᴴ * printedJMatrix θ) b c =
      if b = c then 1 else (Real.cos θ : ℂ) := by
  rw [Matrix.mul_apply, Fintype.sum_bool]
  simp only [Matrix.conjTranspose_apply, printedJMatrix, Matrix.of_apply, star_mul',
    Complex.star_def, Complex.conj_ofReal]
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hcos : (Real.cos θ : ℂ) =
      (Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-(Complex.I * (θ : ℂ)))) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]; congr 1; ring_nf
  have hconj1 : starRingEnd ℂ (Complex.exp (Complex.I * (θ : ℂ))) =
      Complex.exp (-(Complex.I * (θ : ℂ))) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  have hconj2 : starRingEnd ℂ (Complex.exp (-(Complex.I * (θ : ℂ)))) =
      Complex.exp (Complex.I * (θ : ℂ)) := by
    rw [← Complex.exp_conj, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul,
      neg_neg]
  cases b <;> cases c <;>
    simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, map_one, hconj1, hconj2]
  · calc
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 1 * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 1) +
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 1 * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 1)
        = 2 * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) := by ring
      _ = 1 := by rw [hsq]; norm_num
  · rw [hcos]
    calc
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 1 *
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ)))) +
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 1 *
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
        = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-(Complex.I * (θ : ℂ)))) := by ring
      _ = _ := by rw [hsq]; ring
  · rw [hcos]
    calc
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 1) +
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ))) *
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 1)
        = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-(Complex.I * (θ : ℂ)))) := by ring
      _ = _ := by rw [hsq]; ring
  · have hpos : Complex.exp (-(Complex.I * (θ : ℂ))) * Complex.exp (Complex.I * (θ : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    have hpos' : Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-(Complex.I * (θ : ℂ))) = 1 := by
      rw [mul_comm]; exact hpos
    calc
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ)))) +
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ))) *
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
        = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-(Complex.I * (θ : ℂ))) +
              Complex.exp (-(Complex.I * (θ : ℂ))) * Complex.exp (Complex.I * (θ : ℂ))) := by ring
      _ = 1 := by rw [hsq, hpos, hpos']; norm_num

/-- **Unitarity characterization of printed Eq. (1) (`main.tex:153-158`)**: `printedJMatrix θ` is
unitary if and only if `cos θ = 0`. -/
theorem printedJMatrix_mem_unitaryGroup_iff (θ : ℝ) :
    printedJMatrix θ ∈ unitaryGroup Bool ℂ ↔ Real.cos θ = 0 := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  constructor
  · intro h
    have h01 := congrFun (congrFun h false) true
    rw [printedJMatrix_conjTranspose_mul, Matrix.one_apply] at h01
    simp only [Bool.false_eq_true, ↓reduceIte] at h01
    exact_mod_cast h01
  · intro hcos
    ext b c
    rw [printedJMatrix_conjTranspose_mul, Matrix.one_apply, hcos, Complex.ofReal_zero]

/-- **Counterexample to Equation (1) (`main.tex:153-158`)**: at `θ = 0`, the printed matrix
`printedJMatrix 0` is not unitary (`cos 0 = 1 ≠ 0`). -/
theorem printedJMatrix_zero_not_unitary :
    printedJMatrix 0 ∉ unitaryGroup Bool ℂ := by
  rw [printedJMatrix_mem_unitaryGroup_iff, Real.cos_zero]
  norm_num

/-- Repaired standard Danos–Kashefi–Panangaden MBQC measurement gate matrix:
`J(θ) = (1 / √2) [[1, e^{iθ}], [1, -e^{iθ}]]` (`main.tex:153-158`). -/
noncomputable def mbqcJMatrix (θ : ℝ) : Matrix Bool Bool ℂ :=
  Gate.hadamardMatrix * Matrix.diagonal fun b => if b then Complex.exp (Complex.I * (θ : ℂ)) else 1

/-- Entry formula for the repaired MBQC gate `mbqcJMatrix θ`. -/
theorem mbqcJMatrix_apply (θ : ℝ) (b c : Bool) :
    mbqcJMatrix θ b c =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        if c then (if b then -Complex.exp (Complex.I * (θ : ℂ))
                   else Complex.exp (Complex.I * (θ : ℂ)))
        else 1 := by
  rw [mbqcJMatrix, Matrix.mul_diagonal]
  simp only [Gate.hadamardMatrix]
  cases b <;> cases c <;> simp

/-- The repaired MBQC gate `mbqcJMatrix θ` is unitary for every `θ : ℝ`. -/
theorem mbqcJMatrix_mem_unitaryGroup (θ : ℝ) :
    mbqcJMatrix θ ∈ unitaryGroup Bool ℂ := by
  refine Submonoid.mul_mem _ Gate.hadamardMatrix_mem_unitaryGroup ?_
  exact diagonal_mem_unitaryGroup _ fun b => by
    cases b
    · simp
    · simpa using exp_i_mul_conj θ

/-- Repaired single-qubit MBQC gate `J(θ) = H · P(θ) : Gate 1`. -/
noncomputable def mbqcJ (θ : ℝ) : Gate 1 :=
  Gate.hadamard * phaseGate θ

/-- Entry formula for `mbqcJ θ` matching `mbqcJMatrix θ`. -/
theorem mbqcJ_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (mbqcJ θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x = mbqcJMatrix θ (y 0) (x 0) := by
  rw [mbqcJ, Submonoid.coe_mul, Matrix.mul_apply,
    Finset.sum_eq_single x (fun z _ hz => by simp [phaseGate_apply, hz]) (by simp)]
  rw [Gate.hadamard_apply, phaseGate_apply, mbqcJMatrix_apply]
  cases y 0 <;> cases x 0 <;> simp

/-- `J(0) = H`. -/
@[simp] theorem mbqcJ_zero_eq_hadamard : mbqcJ 0 = Gate.hadamard := by
  apply Subtype.ext
  ext y x
  rw [mbqcJ_apply, mbqcJMatrix_apply, Gate.hadamard_apply]
  cases y 0 <;> cases x 0 <;> simp

/-- `J(0) · J(θ) = P(θ)`, generating arbitrary `Z`-phase rotations (`main.tex:159`). -/
theorem mbqcJ_zero_mul_mbqcJ (θ : ℝ) : mbqcJ 0 * mbqcJ θ = phaseGate θ := by
  rw [mbqcJ_zero_eq_hadamard, mbqcJ, ← mul_assoc, Gate.hadamard_mul_self, one_mul]

/-- `J(0) · J(π / 4) = T`, generating the non-Clifford `T` gate (`main.tex:159`). -/
theorem mbqcJ_zero_mul_mbqcJ_pi_div_four : mbqcJ 0 * mbqcJ (Real.pi / 4) = Gate.phaseT := by
  rw [mbqcJ_zero_mul_mbqcJ]
  apply Subtype.ext
  ext y x
  rw [phaseGate_apply, Gate.phaseT_apply]
  by_cases h : y = x
  · subst h; simp
  · have hne : y 0 ≠ x 0 := fun h0 => h (funext fun i => by fin_cases i; exact h0)
    simp [h, hne]

/-- `J(0) · J(θ)` equals `e^{iθ/2} · RZ(θ)` (so `J` generates `RZ(θ)` up to global phase). -/
theorem mbqcJ_zero_mul_mbqcJ_eq_rz (θ : ℝ) :
    ((mbqcJ 0 * mbqcJ θ : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) •
        (rz θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
  rw [mbqcJ_zero_mul_mbqcJ]
  ext y x
  rw [phaseGate_apply, Matrix.smul_apply, rz_apply, smul_eq_mul]
  by_cases h : y = x
  · subst h
    cases y 0
    · simp only [Bool.false_eq_true, ↓reduceIte, ← Complex.exp_add]
      have hz : Complex.I * ((θ / 2 : ℝ) : ℂ) + -(Complex.I * ((θ / 2 : ℝ) : ℂ)) = 0 := by ring
      rw [hz, Complex.exp_zero]
    · simp only [↓reduceIte, ← Complex.exp_add]
      congr 1; push_cast; ring
  · simp [h]

/-- `J(θ) · J(0) = e^{iθ/2} · RX(θ)` (so `J` generates `RX(θ)` up to global phase). -/
theorem mbqcJ_mul_mbqcJ_zero_eq_rx (θ : ℝ) :
    ((mbqcJ θ * mbqcJ 0 : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) •
        (rx θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
  have h1 : mbqcJ θ * mbqcJ 0 = Gate.hadamard * (mbqcJ 0 * mbqcJ θ) * Gate.hadamard := by
    rw [mbqcJ_zero_mul_mbqcJ, mbqcJ_zero_eq_hadamard, mbqcJ]
  rw [h1, Submonoid.coe_mul, Submonoid.coe_mul, mbqcJ_zero_mul_mbqcJ_eq_rz]
  simp [rx]

/-! ### MBQC Graph States (`main.tex:112-150`) -/

/-- The **MBQC graph state** `|G⟩` on `n` qubits (`main.tex:112-150`): uniform superposition
`2^{-n/2} ∑_x (-1)^{e_G(x)} |x⟩`, where `e_G(x)` counts unordered edges `{u, v}` of `G` with
`x u = true` and `x v = true`. -/
noncomputable def graphState {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Qubits n :=
  WithLp.toLp 2 fun x : Fin n → Bool =>
    (((Real.sqrt 2)⁻¹ : ℝ) ^ n : ℂ) *
      (-1 : ℂ) ^ (Finset.univ.filter fun p : Fin n × Fin n =>
        p.1 < p.2 ∧ G.Adj p.1 p.2 ∧ x p.1 = true ∧ x p.2 = true).card

/-- Amplitude formula for the graph state `|G⟩`. -/
theorem graphState_apply {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : Fin n → Bool) :
    (graphState G).ofLp x =
      (((Real.sqrt 2)⁻¹ : ℝ) ^ n : ℂ) *
        (-1 : ℂ) ^ (Finset.univ.filter fun p : Fin n × Fin n =>
          p.1 < p.2 ∧ G.Adj p.1 p.2 ∧ x p.1 = true ∧ x p.2 = true).card := by
  rfl

/-- Every MBQC graph state `|G⟩` is a unit vector (`‖|G⟩‖ = 1`). -/
theorem norm_graphState {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ‖graphState G‖ = 1 := by
  have hsq : ‖graphState G‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ x : Fin n → Bool, ‖(graphState G).ofLp x‖ ^ 2 = ((2 : ℝ)⁻¹) ^ n := by
      intro x
      rw [graphState_apply, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, mul_one,
        Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), ← pow_mul, mul_comm n 2, pow_mul,
        inv_pow, Real.sq_sqrt (by norm_num)]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
  nlinarith [norm_nonneg (graphState G)]

/-- **Graph state stabilizer identity (`main.tex:112-150`)**: for every vertex `v`,
`X_v (∏_{u ∼ v} Z_u) |G⟩ = |G⟩`. -/
theorem graphState_stabilizer {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    let a : Fin n → Bool := fun u => decide (u = v)
    let b : Fin n → Bool := fun u => decide (G.Adj u v)
    unitaryEquiv ⟨pauliString a b, pauliString_mem_unitaryGroup a b⟩ (graphState G) =
      graphState G := by
  intro a b
  ext y
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  change ∑ z : Fin n → Bool, pauliString a b y z * (graphState G).ofLp z = (graphState G).ofLp y
  rw [Finset.sum_eq_single (y + a) (fun z _ hz => by
    rw [pauliString_apply, ite_eq_right (fun h => absurd h hz), zero_mul]) (by simp)]
  rw [pauliString_apply, graphState_apply, graphState_apply]
  simp only [↓reduceIte]
  have hdot : (signVal (b ⬝ᵥ (y + a)) : ℂ) =
      (-1 : ℂ) ^ (Finset.univ.filter fun u : Fin n => G.Adj u v ∧ y u = true).card := by
    have hbv : b v = false := by simp [b]
    have hparity : ∀ s : Finset (Fin n),
        (signVal (∑ u ∈ s, b u * (y + a) u) : ℂ) =
          (-1 : ℂ) ^ (s.filter fun u => G.Adj u v ∧ y u = true).card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [signVal]
      | insert u s hus ih =>
        rw [Finset.sum_insert hus]
        change (signVal (xor (b u * (y + a) u) (∑ x ∈ s, b x * (y + a) x)) : ℂ) = _
        rw [signVal_xor, Complex.ofReal_mul, ih, Finset.filter_insert]
        by_cases huv : u = v
        · subst huv
          have hfalse : b u * (y + a) u = false := by
            change (b u && (y + a) u) = false; simp [hbv]
          have hnot : ¬(G.Adj u u ∧ y u = true) := fun h => G.loopless.irrefl u h.1
          rw [hfalse, ite_eq_right_of_eq_false _ _ (eq_false hnot)]
          simp [signVal]
        · have hyua : (y + a) u = y u := by
            change Bool.xor (y u) (a u) = y u
            simp [a, huv]
          rw [hyua]
          by_cases h : G.Adj u v ∧ y u = true
          · rw [ite_eq_left_of_eq_true _ _ (eq_true h),
              Finset.card_insert_of_notMem (fun hm => hus (Finset.mem_filter.mp hm).1)]
            have htrue : b u * y u = true := by
              change (b u && y u) = true; simp [b, h.1, h.2]
            rw [htrue]
            simp [signVal, pow_succ, mul_comm]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
            have hfalse : b u * y u = false := by
              change (b u && y u) = false
              by_cases hadj : G.Adj u v
              · have hyu : y u = false := Bool.eq_false_iff.mpr fun ht => h ⟨hadj, ht⟩
                simp [hyu]
              · simp [b, hadj]
            rw [hfalse]
            simp [signVal]
    exact hparity Finset.univ
  rw [hdot]
  let S (z : Fin n → Bool) : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p => p.1 < p.2 ∧ G.Adj p.1 p.2 ∧ z p.1 = true ∧ z p.2 = true
  let Nv : Finset (Fin n) := Finset.univ.filter fun u => G.Adj u v ∧ y u = true
  have hcard : (S (y + a)).card + Nv.card ≡ (S y).card [MOD 2] := by
    let T (z : Fin n → Bool) := (S z).filter fun p => p.1 = v ∨ p.2 = v
    let R (z : Fin n → Bool) := (S z).filter fun p => ¬(p.1 = v ∨ p.2 = v)
    have hsplit (z : Fin n → Bool) : (S z).card = (T z).card + (R z).card :=
      (Finset.card_filter_add_card_filter_not _).symm
    have hR : R (y + a) = R y := by
      ext ⟨u, w⟩
      simp only [R, S, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
      constructor <;> rintro ⟨⟨hlt, hadj, hu, hw⟩, h1, h2⟩
      · have hau : a u = false := by simp [a, h1]
        have haw : a w = false := by simp [a, h2]
        have hu' : y u = true := by
          change Bool.xor (y u) (a u) = true at hu; simpa [hau] using hu
        have hw' : y w = true := by
          change Bool.xor (y w) (a w) = true at hw; simpa [haw] using hw
        exact ⟨⟨hlt, hadj, hu', hw'⟩, h1, h2⟩
      · refine ⟨⟨hlt, hadj, ?_, ?_⟩, h1, h2⟩
        · change Bool.xor (y u) (a u) = true; simp [a, h1, hu]
        · change Bool.xor (y w) (a w) = true; simp [a, h2, hw]
    have hT_eq : ∀ z : Fin n → Bool, (T z).card = if z v = true then
        (Finset.univ.filter fun u => G.Adj u v ∧ z u = true).card else 0 := by
      intro z
      by_cases hzv : z v = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hzv)]
        refine Finset.card_bij (fun p _ => if p.1 = v then p.2 else p.1) ?_ ?_ ?_
        · intro ⟨u, w⟩ hp
          simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          rcases hp with ⟨⟨hlt, hadj, hu, hw⟩, h1 | h2⟩
          · simp only [h1, ↓reduceIte]
            exact ⟨(G.adj_comm _ _).mp (h1 ▸ hadj), hw⟩
          · have hne : u ≠ v := h2 ▸ ne_of_lt hlt
            simp only [hne, ↓reduceIte]
            exact ⟨h2 ▸ hadj, hu⟩
        · intro ⟨u₁, w₁⟩ hp₁ ⟨u₂, w₂⟩ hp₂ heq
          simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
          rcases hp₁ with ⟨⟨hlt₁, _, _, _⟩, h1 | h1⟩ <;>
            rcases hp₂ with ⟨⟨hlt₂, _, _, _⟩, h2 | h2⟩
          · simp only [h1, h2, ↓reduceIte] at heq
            exact Prod.ext (h1.trans h2.symm) heq
          · exfalso
            have hne₂ : u₂ ≠ v := h2 ▸ ne_of_lt hlt₂
            simp only [h1, hne₂, ↓reduceIte] at heq
            exact lt_asymm (h1 ▸ hlt₁) (heq ▸ h2 ▸ hlt₂)
          · exfalso
            have hne₁ : u₁ ≠ v := h1 ▸ ne_of_lt hlt₁
            simp only [hne₁, h2, ↓reduceIte] at heq
            exact lt_asymm (h2 ▸ hlt₂) (heq.symm ▸ h1 ▸ hlt₁)
          · have hne₁ : u₁ ≠ v := h1 ▸ ne_of_lt hlt₁
            have hne₂ : u₂ ≠ v := h2 ▸ ne_of_lt hlt₂
            simp only [hne₁, hne₂, ↓reduceIte] at heq
            exact Prod.ext heq (h1.trans h2.symm)
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          rcases lt_or_gt_of_ne (G.ne_of_adj hu.1) with hlt | hgt
          · refine ⟨(u, v), ?_, ?_⟩
            · simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨⟨hlt, hu.1, hu.2, hzv⟩, Or.inr trivial⟩
            · simp [ne_of_lt hlt]
          · refine ⟨(v, u), ?_, ?_⟩
            · simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨⟨hgt, (G.adj_comm _ _).mp hu.1, hzv, hu.2⟩, Or.inl trivial⟩
            · simp
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hzv), Finset.card_eq_zero,
          Finset.eq_empty_iff_forall_notMem]
        intro ⟨u, w⟩ hp
        simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases hp with ⟨⟨_, _, hu, hw⟩, h1 | h2⟩
        · exact hzv (h1 ▸ hu)
        · exact hzv (h2 ▸ hw)
    have hNv : (Finset.univ.filter fun u => G.Adj u v ∧ (y + a) u = true) = Nv := by
      ext u
      simp only [Nv, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor <;> rintro ⟨hadj, hu⟩
      · have hne : u ≠ v := G.ne_of_adj hadj
        have hau : a u = false := by simp [a, hne]
        exact ⟨hadj, by change Bool.xor (y u) (a u) = true at hu; simpa [hau] using hu⟩
      · have hne : u ≠ v := G.ne_of_adj hadj
        exact ⟨hadj, by change Bool.xor (y u) (a u) = true; simp [a, hne, hu]⟩
    have hNv_self : (Finset.univ.filter fun u => G.Adj u v ∧ y u = true) = Nv := rfl
    rw [hsplit (y + a), hsplit y, hR, hT_eq (y + a), hT_eq y, hNv, hNv_self]
    have hyv_xor : (y + a) v = !y v := by
      change Bool.xor (y v) (a v) = !y v; simp [a]
    rw [hyv_xor]
    cases y v <;> simp [Nat.ModEq] <;> omega
  have hpow : (-1 : ℂ) ^ Nv.card * (-1 : ℂ) ^ (S (y + a)).card = (-1 : ℂ) ^ (S y).card := by
    rw [← pow_add, add_comm]
    have hmod : ((S (y + a)).card + Nv.card) % 2 = (S y).card % 2 := hcard
    rw [← Nat.div_add_mod ((S (y + a)).card + Nv.card) 2, ← Nat.div_add_mod (S y).card 2, hmod]
    simp [pow_add, pow_mul]
  calc
    (-1 : ℂ) ^ Nv.card * ((((Real.sqrt 2)⁻¹ : ℝ) ^ n : ℂ) * (-1 : ℂ) ^ (S (y + a)).card)
      = (((Real.sqrt 2)⁻¹ : ℝ) ^ n : ℂ) * ((-1 : ℂ) ^ Nv.card * (-1 : ℂ) ^ (S (y + a)).card) := by
        ring
    _ = (((Real.sqrt 2)⁻¹ : ℝ) ^ n : ℂ) * (-1 : ℂ) ^ (S y).card := by rw [hpow]

/-! ### Placed-gate matrix-entry API -/

/-- Matrix entries of a placed single-qubit gate `placed1 U i`. -/
theorem placed1_matrix_apply {n : ℕ} (U : Gate 1) (i : Fin n) (y x : Fin n → Bool) :
    ((placed1 U i).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if ∀ j, j ≠ i → y j = x j then
        (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y i) (fun _ => x i)
      else 0 := by
  rw [placed1, PlacedGate.matrix_apply]
  dsimp only
  have hiff : (∀ j, (¬∃ k : Fin 1, emb1 i k = j) → y j = x j) ↔ (∀ j, j ≠ i → y j = x j) := by
    constructor <;> intro h j hj
    · exact h j (fun ⟨k, hk⟩ => hj hk.symm)
    · exact h j (fun hji => hj ⟨0, hji.symm⟩)
  by_cases h : ∀ j, j ≠ i → y j = x j
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr h)),
      ite_eq_left_of_eq_true _ _ (eq_true h)]
    rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun hc => h (hiff.mp hc))),
      ite_eq_right_of_eq_false _ _ (eq_false h)]

/-- Matrix entries of placed Pauli-`X` (`placed1 Gate.not i`). -/
theorem placedNot_matrix_apply {n : ℕ} (i : Fin n) (y x : Fin n → Bool) :
    ((placed1 Gate.not i).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if y = Function.update x i (!x i) then 1 else 0 := by
  rw [placed1_matrix_apply, Gate.not_apply]
  have hiff : (y = Function.update x i (!x i)) ↔
      ((∀ j, j ≠ i → y j = x j) ∧ (fun _ : Fin 1 => y i) = (fun _ => !x i)) := by
    constructor
    · intro h
      refine ⟨fun j hj => by simp [h, hj], funext fun _ => by simp [h]⟩
    · rintro ⟨h1, h2⟩
      ext j
      by_cases hj : j = i
      · subst hj; simpa using congrFun h2 0
      · simp [h1 j hj, hj]
  by_cases h : y = Function.update x i (!x i)
  · obtain ⟨h1, h2⟩ := hiff.mp h
    rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2),
      ite_eq_left_of_eq_true _ _ (eq_true h)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    by_cases h1 : ∀ j, j ≠ i → y j = x j
    · have h2 : (fun _ : Fin 1 => y i) ≠ (fun _ => !x i) := fun h2 => h (hiff.mpr ⟨h1, h2⟩)
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]

/-- Matrix entries of placed Pauli-`Z` (`placed1 Gate.pauliZ i`). -/
theorem placedPauliZ_matrix_apply {n : ℕ} (i : Fin n) (y x : Fin n → Bool) :
    ((placed1 Gate.pauliZ i).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if y = x then (signVal (x i) : ℂ) else 0 := by
  rw [placed1_matrix_apply, Gate.pauliZ_apply]
  by_cases hyx : y = x
  · subst hyx
    rw [ite_eq_left_of_eq_true _ _ (eq_true (fun _ _ => rfl)),
      ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    cases y i <;> simp [signVal]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hyx)]
    by_cases h1 : ∀ j, j ≠ i → y j = x j
    · have h2 : y i ≠ x i := fun h2 => hyx (funext fun j =>
        if hj : j = i then hj ▸ h2 else h1 j hj)
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]

/-- Matrix entries of placed Hadamard (`placed1 Gate.hadamard i`). -/
theorem placedHadamard_matrix_apply {n : ℕ} (i : Fin n) (y x : Fin n → Bool) :
    ((placed1 Gate.hadamard i).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if ∀ j, j ≠ i → y j = x j then
        (signVal (y i && x i) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      else 0 := by
  rw [placed1_matrix_apply, Gate.hadamard_apply]
  by_cases h : ∀ j, j ≠ i → y j = x j
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h)]
    cases y i <;> cases x i <;> simp [signVal]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h)]

/-- Matrix entries of placed phase `S` (`placed1 phaseS i`). -/
theorem placedPhaseS_matrix_apply {n : ℕ} (i : Fin n) (y x : Fin n → Bool) :
    ((placed1 phaseS i).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if y = x then (if x i then Complex.I else 1) else 0 := by
  rw [placed1_matrix_apply]
  have hS : ∀ u v : Fin 1 → Bool,
      (phaseS : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) u v =
        if u = v then (if u 0 then Complex.I else 1) else 0 := by
    intro u v
    have h := Gate.ctrlPhase_cond_apply 1 false u v
    by_cases huv : u = v
    · subst huv; simpa [phaseS, Fin.forall_fin_one] using h
    · simpa [phaseS, huv] using h
  rw [hS]
  by_cases hyx : y = x
  · subst hyx
    rw [ite_eq_left_of_eq_true _ _ (eq_true (fun _ _ => rfl)),
      ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hyx)]
    by_cases h1 : ∀ j, j ≠ i → y j = x j
    · have h2 : (fun _ : Fin 1 => y i) ≠ (fun _ => x i) := fun h2 => hyx (funext fun j =>
        if hj : j = i then hj ▸ congrFun h2 0 else h1 j hj)
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]

/-- Matrix entries of placed `RZ(θ)` (`placed1 (rz θ) i`). -/
theorem placedRZ_matrix_apply {n : ℕ} (θ : ℝ) (i : Fin n) (y x : Fin n → Bool) :
    ((placed1 (rz θ) i).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if y = x then
        (if x i then Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
         else Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))))
      else 0 := by
  rw [placed1_matrix_apply, rz_apply]
  by_cases hyx : y = x
  · subst hyx
    rw [ite_eq_left_of_eq_true _ _ (eq_true (fun _ _ => rfl)),
      ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hyx)]
    by_cases h1 : ∀ j, j ≠ i → y j = x j
    · have h2 : (fun _ : Fin 1 => y i) ≠ (fun _ => x i) := fun h2 => hyx (funext fun j =>
        if hj : j = i then hj ▸ congrFun h2 0 else h1 j hj)
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]

/-- Matrix entries of placed `CNOT` (`placed2 Gate.cnot hct`). -/
theorem placedCNOT_matrix_apply {n : ℕ} {c t : Fin n} (hct : c ≠ t) (y x : Fin n → Bool) :
    ((placed2 Gate.cnot hct).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if y = Function.update x t (xor (x t) (x c)) then 1 else 0 := by
  rw [placed2, PlacedGate.matrix_apply]
  dsimp only
  rw [Gate.cnot_apply]
  have hiff : (y = Function.update x t (xor (x t) (x c))) ↔
      ((∀ j, (¬∃ k : Fin 2, emb2 hct k = j) → y j = x j) ∧
        y ∘ emb2 hct = Function.update (x ∘ emb2 hct) 1
          ((x ∘ emb2 hct) 1 ^^ (x ∘ emb2 hct) 0)) := by
    constructor
    · intro h
      refine ⟨fun j hj => ?_, ?_⟩
      · have hjt : j ≠ t := fun h1 => hj ⟨1, h1.symm⟩
        simp [h, hjt]
      · ext k; fin_cases k <;> simp [h, hct]
    · rintro ⟨h1, h2⟩
      ext j
      by_cases hjt : j = t
      · subst hjt; simpa [hct] using congrFun h2 1
      · by_cases hjc : j = c
        · subst hjc; simpa [hct] using congrFun h2 0
        · have hnot : ¬∃ k : Fin 2, emb2 hct k = j := by
            rintro ⟨k, hk⟩; fin_cases k
            · exact hjc hk.symm
            · exact hjt hk.symm
          simp [h1 j hnot, hjt]
  by_cases h : y = Function.update x t (xor (x t) (x c))
  · obtain ⟨h1, h2⟩ := hiff.mp h
    rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2),
      ite_eq_left_of_eq_true _ _ (eq_true h)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    by_cases h1 : ∀ j, (¬∃ k : Fin 2, emb2 hct k = j) → y j = x j
    · have h2 : y ∘ emb2 hct ≠ Function.update (x ∘ emb2 hct) 1
          ((x ∘ emb2 hct) 1 ^^ (x ∘ emb2 hct) 0) := fun h2 => h (hiff.mpr ⟨h1, h2⟩)
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]

/-- Matrix entries of placed `CZ` (`placed2 cz huv`). -/
theorem placedCZ_matrix_apply {n : ℕ} {u v : Fin n} (huv : u ≠ v) (y x : Fin n → Bool) :
    ((placed2 cz huv).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if y = x then (signVal (x u && x v) : ℂ) else 0 := by
  rw [placed2, PlacedGate.matrix_apply]
  dsimp only
  rw [cz_apply]
  by_cases hyx : y = x
  · subst hyx
    rw [ite_eq_left_of_eq_true _ _ (eq_true (fun _ _ => rfl)),
      ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    simp only [Function.comp_apply, emb2_zero, emb2_one]
    cases y u <;> cases y v <;> simp [signVal]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hyx)]
    by_cases h1 : ∀ j, (¬∃ k : Fin 2, emb2 huv k = j) → y j = x j
    · have h2 : y ∘ emb2 huv ≠ x ∘ emb2 huv := fun h2 => hyx (funext fun j => by
        by_cases hju : j = u
        · subst hju; simpa using congrFun h2 0
        · by_cases hjv : j = v
          · subst hjv; simpa using congrFun h2 1
          · exact h1 j (fun ⟨k, hk⟩ => by fin_cases k <;> simp_all))
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]

/-- Matrix entries of placed `RZZ(θ)` (`placed2 (rzz θ) hct`). -/
theorem placedRZZ_matrix_apply {n : ℕ} {c t : Fin n} (hct : c ≠ t) (θ : ℝ)
    (y x : Fin n → Bool) :
    ((placed2 (rzz θ) hct).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if y = x then
        (if xor (x t) (x c) then Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
         else Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))))
      else 0 := by
  rw [placed2, PlacedGate.matrix_apply]
  dsimp only
  rw [rzz_apply]
  by_cases hyx : y = x
  · subst hyx
    rw [ite_eq_left_of_eq_true _ _ (eq_true (fun _ _ => rfl)),
      ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hyx)]
    by_cases h1 : ∀ j, (¬∃ k : Fin 2, emb2 hct k = j) → y j = x j
    · have h2 : y ∘ emb2 hct ≠ x ∘ emb2 hct := fun h2 => hyx (funext fun j => by
        by_cases hjc : j = c
        · subst hjc; simpa using congrFun h2 0
        · by_cases hjt : j = t
          · subst hjt; simpa using congrFun h2 1
          · exact h1 j (fun ⟨k, hk⟩ => by fin_cases k <;> simp_all))
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]

/-- Matrix entries of placed `CCZ` (`placed3 ccz hij hik hjk`). -/
theorem placedCCZ_matrix_apply {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (y x : Fin n → Bool) :
    ((placed3 ccz hij hik hjk).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if y = x then (if x i && x j && x k then -1 else 1) else 0 := by
  rw [placed3, PlacedGate.matrix_apply]
  dsimp only
  rw [ccz_apply]
  by_cases hyx : y = x
  · subst hyx
    rw [ite_eq_left_of_eq_true _ _ (eq_true (fun _ _ => rfl)),
      ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hyx)]
    by_cases h1 : ∀ l, (¬∃ m : Fin 3, emb3 hij hik hjk m = l) → y l = x l
    · have h2 : y ∘ emb3 hij hik hjk ≠ x ∘ emb3 hij hik hjk := fun h2 => hyx (funext fun l => by
        by_cases hli : l = i
        · subst hli; simpa using congrFun h2 0
        · by_cases hlj : l = j
          · subst hlj; simpa using congrFun h2 1
          · by_cases hlk : l = k
            · subst hlk; simpa using congrFun h2 2
            · exact h1 l (fun ⟨m, hm⟩ => by fin_cases m <;> simp_all))
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]

/-- Placing the identity gate on wire `i` yields the identity unitary. -/
@[simp] theorem placed1_one {n : ℕ} (i : Fin n) : (placed1 1 i).matrix = 1 := by
  simp only [placed1, PlacedGate.matrix]
  exact (place (emb1 i)).map_one

/-- Placing two 1-qubit gates sequentially on the same wire `i` composes their matrices. -/
theorem placed1_mul {n : ℕ} (U V : Gate 1) (i : Fin n) :
    (placed1 U i).matrix * (placed1 V i).matrix = (placed1 (U * V) i).matrix := by
  simp only [placed1, PlacedGate.matrix]
  exact ((place (emb1 i)).map_mul U V).symm

/-- Two 1-qubit gates placed on distinct wires commute. -/
theorem placed1_comm_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) (U V : Gate 1) :
    (placed1 U i).matrix * (placed1 V j).matrix =
      (placed1 V j).matrix * (placed1 U i).matrix := by
  simp only [placed1, PlacedGate.matrix]
  exact place_comm_of_disjoint (fun _ _ => hij) U V

/-- Relabeling a placed 1-qubit gate by a wire permutation `p` moves it from wire `q` to `p q`. -/
theorem placed1_mapWires_perm {n : ℕ} (p : Equiv.Perm (Fin n)) (U : Gate 1) (q : Fin n) :
    (placed1 U q).mapWires p.toEmbedding = placed1 U (p q) := by
  rfl

/-- Relabeling a placed 2-qubit gate by a wire permutation `p` moves `(u, v)` to `(p u, p v)`. -/
theorem placed2_mapWires_perm {n : ℕ} (p : Equiv.Perm (Fin n)) (U : Gate 2)
    {u v : Fin n} (huv : u ≠ v) :
    (placed2 U huv).mapWires p.toEmbedding = placed2 U (p.injective.ne huv) := by
  simp only [placed2, PlacedGate.mapWires]
  congr 1; ext k; fin_cases k <;> rfl

/-- A 1-qubit gate on wire `i` commutes with a 2-qubit gate on wires `(u, v)` disjoint from `i`. -/
theorem placed1_comm_placed2 {n : ℕ} {i u v : Fin n} (huv : u ≠ v) (hiu : i ≠ u) (hiv : i ≠ v)
    (U : Gate 1) (V : Gate 2) :
    (placed1 U i).matrix * (placed2 V huv).matrix =
      (placed2 V huv).matrix * (placed1 U i).matrix := by
  simp only [placed1, placed2, PlacedGate.matrix]
  refine place_comm_of_disjoint (fun a b => ?_) U V
  fin_cases a; fin_cases b
  · simpa using hiu
  · simpa using hiv

end Papers.arxiv_2405_11608
