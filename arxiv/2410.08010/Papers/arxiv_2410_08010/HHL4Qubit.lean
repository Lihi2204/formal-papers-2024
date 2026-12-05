module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizhuo Tan, Hrvoje Kukina, Jakub Szefer,
   "Securing HHL Quantum Algorithm against Quantum Computer Attacks", arXiv:2410.08010,
   https://arxiv.org/abs/2410.08010. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import Papers.arxiv_2410_08010.LinearAlgebra

import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact 4-Qubit HHL Quantum Circuit and Ideal IIA Analysis

This module constructs the concrete 4-qubit HHL quantum circuit (wires: `ancilla`, `clock0`,
`clock1`, `b`) for the $2 \times 2$ benchmark linear system
$A = \begin{bmatrix} 3/4 & 1/4 \\ 1/4 & 3/4 \end{bmatrix}$,
$b = \begin{bmatrix} 0 \\ 1 \end{bmatrix}$
on `Cslib.Quantum.Circuit 4` and formalizes the exact ideal-simulator baseline and Improper
Initialization Attack (IIA) analysis from Tan, Kukina, and Szefer (`arXiv:2410.08010`,
Section 5 and Section 7, Table 4).

## Main definitions

* `Papers.arxiv_2410_08010.ryGate`, `phaseGate`, `swapGate`, `expPiAGate`: elementary 1- and
  2-qubit unitary gates in `Cslib.Quantum.Gate`.
* `Papers.arxiv_2410_08010.invQFT2`: 2-qubit inverse Quantum Fourier Transform circuit,
  proved equal to `star (qftUnitary 4)` under binary encoding.
* `Papers.arxiv_2410_08010.hhl4Circuit`: full 4-qubit HHL circuit on `Cslib.Quantum.Circuit 4`.
* `Papers.arxiv_2410_08010.iiaHHL4Circuit`: IIA emulation circuit prepending `X` gates on
  attacked wires (Section 5, Fig. 3, `main.tex:204-208, 266`).
* `Papers.arxiv_2410_08010.hhl4OutputPMF`: marginal `(b, ancilla)` output distribution in
  `PMF (Bool × Bool)`.

## Main results

* `Papers.arxiv_2410_08010.expPiAGate_mulVec_eigenU0`, `expPiAGate_mulVec_eigenU1`,
  `expPiAGate_sq_eq_not`: exact Hamiltonian evolution $U = e^{i \pi A}$ satisfies
  $U |u_0\rangle = i |u_0\rangle$, $U |u_1\rangle = -|u_1\rangle$, and $U^2 = X$.
* `Papers.arxiv_2410_08010.invQFT2_matrix_eq_star_qft4`: `invQFT2` agrees identically with
  `star (qftUnitary 4)`.
* `Papers.arxiv_2410_08010.iiaHHL4Circuit_run_eq`: prepending `X` gates on attacked wires
  from $|0000\rangle$ equals running `hhl4Circuit` on the improperly initialized basis state.
* `Papers.arxiv_2410_08010.hhl4_baseline_ratio_one_to_nine`: exact baseline output probabilities
  $(3/16, 1/16, 3/16, 9/16)$ and post-selected $b$-ratio $1 : 9$.
* `Papers.arxiv_2410_08010.hhl4_iia_ancilla_ratio_and_tvd`,
  `hhl4_iia_clock0_ratio_and_tvd`, `hhl4_iia_clock1_ratio_and_tvd`,
  `hhl4_iia_clock01_ratio_and_tvd`, `hhl4_iia_b_ratio_and_tvd`: exact post-selected ratios
  and variational distances (`1/2`, `1/2`, `1/4`, `1/4`, `1/2`) under every IIA configuration
  in Section 7 and Table 4, plus the strict ordering `1/4 < 1/2` (`main.tex:519`).
-/

public section

namespace Papers.arxiv_2410_08010

open Cslib.Quantum Matrix Complex
open scoped BigOperators Cslib.Probability.PMF

/-! ### Wire Indices and Elementary Gates -/

/-- Wire index `0` for the HHL ancilla qubit. -/
def ancillaWire4 : Fin 4 := 0

/-- Wire index `1` for the LSB clock qubit (`clock0`, controls $U$ and $R_y(\pi)$). -/
def clock0Wire4 : Fin 4 := 1

/-- Wire index `2` for the MSB clock qubit (`clock1`, controls $U^2 = X$ and $R_y(\pi/3)$). -/
def clock1Wire4 : Fin 4 := 2

/-- Wire index `3` for the target/solution register qubit (`b`). -/
def bWire4 : Fin 4 := 3

/-- Single-qubit wire embedding `Fin 1 ↪ Fin n`. -/
def wire1 {n : ℕ} (w : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ ↦ w, fun a b _ ↦ Subsingleton.elim a b⟩

/-- Application formula for `wire1`. -/
@[simp] theorem wire1_apply {n : ℕ} (w : Fin n) (i : Fin 1) : wire1 w i = w := by
  rfl

/-- Two-qubit wire embedding `Fin 2 ↪ Fin n` for distinct wires `w₀ ≠ w₁`. -/
def wire2 {n : ℕ} (w₀ w₁ : Fin n) (h : w₀ ≠ w₁) : Fin 2 ↪ Fin n :=
  ⟨fun i ↦ if i = 0 then w₀ else w₁, by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab h
    · exact absurd hab.symm h
    · rfl⟩

/-- First wire of `wire2`. -/
@[simp] theorem wire2_zero {n : ℕ} (w₀ w₁ : Fin n) (h : w₀ ≠ w₁) :
    wire2 w₀ w₁ h 0 = w₀ := by
  rfl

/-- Second wire of `wire2`. -/
@[simp] theorem wire2_one {n : ℕ} (w₀ w₁ : Fin n) (h : w₀ ≠ w₁) :
    wire2 w₀ w₁ h 1 = w₁ := by
  rfl

private theorem sum_fin1_bool (f : (Fin 1 → Bool) → ℂ) :
    ∑ z : Fin 1 → Bool, f z = f (fun _ ↦ false) + f (fun _ ↦ true) := by
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool, add_comm]
  rfl

private theorem fin1_eq_iff (y x : Fin 1 → Bool) : y = x ↔ y 0 = x 0 :=
  ⟨fun h ↦ congrFun h 0, fun h ↦ by funext i; fin_cases i; exact h⟩

/-- Single-qubit $Y$-rotation gate
$R_y(\theta) = \begin{bmatrix} \cos(\theta/2) & -\sin(\theta/2) \\
\sin(\theta/2) & \cos(\theta/2) \end{bmatrix}$ in `Cslib.Quantum.Gate 1`. -/
noncomputable def ryGate (θ : ℝ) : Gate 1 :=
  ⟨Matrix.of fun y x : Fin 1 → Bool ↦
    match y 0, x 0 with
    | false, false => (Real.cos (θ / 2) : ℂ)
    | false, true  => -(Real.sin (θ / 2) : ℂ)
    | true, false  => (Real.sin (θ / 2) : ℂ)
    | true, true   => (Real.cos (θ / 2) : ℂ), by
    rw [Matrix.mem_unitaryGroup_iff]
    have hsq : (Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) +
        (Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
        ← sq, ← sq, Real.cos_sq_add_sin_sq, Complex.ofReal_one]
    ext y x
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply,
      sum_fin1_bool, fin1_eq_iff]
    cases hy : y 0 <;> cases hx : x 0
    · simp only [↓reduceIte, Complex.star_def, map_neg, Complex.conj_ofReal]
      linear_combination hsq
    · simp only [Bool.false_eq_true, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
      ring
    · simp only [Bool.true_eq_false, ↓reduceIte, Complex.star_def, map_neg, Complex.conj_ofReal]
      ring
    · simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal]
      linear_combination hsq⟩

/-- Entry formula for `ryGate θ`. -/
theorem ryGate_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (ryGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      match y 0, x 0 with
      | false, false => (Real.cos (θ / 2) : ℂ)
      | false, true  => -(Real.sin (θ / 2) : ℂ)
      | true, false  => (Real.sin (θ / 2) : ℂ)
      | true, true   => (Real.cos (θ / 2) : ℂ) := by
  rfl

/-- Single-qubit phase gate $P(\varphi) = \mathrm{diag}(1, e^{i \varphi})$ in
`Cslib.Quantum.Gate 1`. -/
noncomputable def phaseGate (φ : ℝ) : Gate 1 :=
  ⟨Matrix.of fun y x : Fin 1 → Bool ↦
    if y 0 = x 0 then (if x 0 then Complex.exp (Complex.I * (φ : ℂ)) else 1) else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply,
      sum_fin1_bool, fin1_eq_iff]
    have hexp :
        Complex.exp (Complex.I * (φ : ℂ)) *
          starRingEnd ℂ (Complex.exp (Complex.I * (φ : ℂ))) = 1 := by
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
      have h0 : Complex.I * (φ : ℂ) + -Complex.I * (φ : ℂ) = 0 := by ring
      rw [h0, Complex.exp_zero]
    cases hy : y 0 <;> cases hx : x 0 <;> simp [hexp]⟩

/-- Entry formula for `phaseGate φ`. -/
theorem phaseGate_apply (φ : ℝ) (y x : Fin 1 → Bool) :
    (phaseGate φ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (if x 0 then Complex.exp (Complex.I * (φ : ℂ)) else 1) else 0 := by
  rfl

/-- Two-qubit SWAP gate `|a, b⟩ ↦ |b, a⟩` in `Cslib.Quantum.Gate 2`. -/
noncomputable def swapGate : Gate 2 :=
  Gate.ofInvolutive (fun x i ↦ if i = 0 then x 1 else x 0) fun x ↦ by
    funext i; fin_cases i <;> rfl

/-- Entry formula for `swapGate`. -/
theorem swapGate_apply (y x : Fin 2 → Bool) :
    (swapGate : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      if y = (fun i ↦ if i = 0 then x 1 else x 0) then 1 else 0 := by
  change (Gate.ofPerm
    (Function.Involutive.toPerm (fun x i ↦ if i = 0 then x 1 else x 0) _)).1 y x = _
  rw [Gate.ofPerm_apply]
  rfl

/-- Exact Hamiltonian simulation gate $U = e^{i \pi A} =
\frac{1}{2} \begin{bmatrix} i - 1 & -i - 1 \\ -i - 1 & i - 1 \end{bmatrix}$
for `benchmarkA` (eigenvalue $i$ on `eigenU0`, eigenvalue $-1$ on `eigenU1`). -/
noncomputable def expPiAGate : Gate 1 :=
  ⟨Matrix.of fun y x : Fin 1 → Bool ↦
    if y 0 = x 0 then (Complex.I - 1) / 2 else (-Complex.I - 1) / 2, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply,
      sum_fin1_bool, fin1_eq_iff]
    cases hy : y 0 <;> cases hx : x 0 <;>
      simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, Complex.star_def,
        map_div₀, map_sub, map_neg, Complex.conj_I, map_one, map_ofNat] <;>
      ring_nf <;> simp [Complex.I_sq] <;> norm_num⟩

/-- Entry formula for `expPiAGate`. -/
theorem expPiAGate_apply (y x : Fin 1 → Bool) :
    (expPiAGate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (Complex.I - 1) / 2 else (-Complex.I - 1) / 2 := by
  rfl

/-- `expPiAGate` acts on `eigenU0` with eigenvalue $e^{i \pi / 2} = i$. -/
theorem expPiAGate_mulVec_eigenU0 :
    (expPiAGate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ).submatrix
        (Equiv.funUnique (Fin 1) Bool).symm (Equiv.funUnique (Fin 1) Bool).symm *ᵥ
        eigenU0.ofLp =
      Complex.I • eigenU0.ofLp := by
  ext b
  cases b <;>
    simp [Matrix.mulVec, dotProduct, expPiAGate_apply, eigenU0_apply, Equiv.funUnique] <;>
    ring

/-- `expPiAGate` acts on `eigenU1` with eigenvalue $e^{i \pi} = -1$. -/
theorem expPiAGate_mulVec_eigenU1 :
    (expPiAGate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ).submatrix
        (Equiv.funUnique (Fin 1) Bool).symm (Equiv.funUnique (Fin 1) Bool).symm *ᵥ
        eigenU1.ofLp =
      (-1 : ℂ) • eigenU1.ofLp := by
  ext b
  cases b <;>
    simp [Matrix.mulVec, dotProduct, expPiAGate_apply, eigenU1_apply, Equiv.funUnique] <;>
    ring

/-- The square $U^2 = e^{2 \pi i A}$ equals the Pauli-$X$ gate `Gate.not`. -/
theorem expPiAGate_sq_eq_not : expPiAGate * expPiAGate = Gate.not := by
  apply Subtype.ext
  ext y x
  change ((expPiAGate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
      (expPiAGate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)) y x =
    (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x
  simp only [Matrix.mul_apply, expPiAGate_apply, Gate.not_apply, sum_fin1_bool, fin1_eq_iff]
  cases hy : y 0 <;> cases hx : x 0 <;> simp <;> ring_nf <;> simp [Complex.I_sq] <;> norm_num

/-! ### Coordinate-Level Gate Evaluation Helpers -/

/-- Coordinate-level evaluation of a 1-qubit gate placed on wire `w`. -/
private theorem eval_place1_apply {n : ℕ} (g : Gate 1) (w : Fin n) (ψ : Qubits n)
    (y : Fin n → Bool) :
    ((PlacedGate.mk 1 g (wire1 w)).eval ψ).ofLp y =
      (g : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y w) (fun _ ↦ false) *
          ψ.ofLp (Function.update y w false) +
        (g : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y w) (fun _ ↦ true) *
          ψ.ofLp (Function.update y w true) := by
  simp only [PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct,
    PlacedGate.matrix_apply]
  have hne : Function.update y w false ≠ Function.update y w true := by
    intro h; have := congrFun h w; simp at this
  have hzero : ∀ x : Fin n → Bool, x ∉ ({Function.update y w false, Function.update y w true} :
      Finset (Fin n → Bool)) →
      (if ∀ j, (¬∃ i, wire1 w i = j) → y j = x j then
          (g : Matrix _ _ ℂ) (y ∘ wire1 w) (x ∘ wire1 w) else 0) * ψ.ofLp x = 0 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    have hnot : ¬∀ j, (¬∃ i, wire1 w i = j) → y j = x j := by
      intro hall
      cases hxw : x w
      · apply hx.1
        funext j
        by_cases hj : j = w
        · subst hj; simp [hxw]
        · rw [Function.update_of_ne hj]
          exact (hall j (by rintro ⟨i, hi⟩; exact hj (by simpa using hi.symm))).symm
      · apply hx.2
        funext j
        by_cases hj : j = w
        · subst hj; simp [hxw]
        · rw [Function.update_of_ne hj]
          exact (hall j (by rintro ⟨i, hi⟩; exact hj (by simpa using hi.symm))).symm
    simp only [hnot, ↓reduceIte, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ _) (fun x _ hx ↦ hzero x hx),
    Finset.sum_pair hne]
  have hcond : ∀ b : Bool, ∀ j, (¬∃ i, wire1 w i = j) → y j = Function.update y w b j := by
    intro b j hj
    have hne' : j ≠ w := fun h ↦ hj ⟨0, by simp [h]⟩
    rw [Function.update_of_ne hne']
  have hcomp : ∀ b : Bool, (Function.update y w b) ∘ wire1 w = fun _ ↦ b := fun b ↦ by
    funext i; simp
  have hycomp : y ∘ wire1 w = fun _ ↦ y w := by funext i; simp
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hcond false) h),
    ite_eq_left_iff.mpr (fun h ↦ absurd (hcond true) h), hcomp, hcomp, hycomp]

/-- Coordinate-level evaluation of a 2-qubit controlled gate `Gate.controlled V` on `(c, t)`. -/
private theorem eval_controlled_apply {n : ℕ} (V : Gate 1) (c t : Fin n) (hct : c ≠ t)
    (ψ : Qubits n) (y : Fin n → Bool) :
    ((PlacedGate.mk 2 (Gate.controlled V) (wire2 c t hct)).eval ψ).ofLp y =
      if y c then
        (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y t) (fun _ ↦ false) *
            ψ.ofLp (Function.update y t false) +
          (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y t) (fun _ ↦ true) *
            ψ.ofLp (Function.update y t true)
      else ψ.ofLp y := by
  simp only [PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct,
    PlacedGate.matrix_apply]
  have hne : Function.update y t false ≠ Function.update y t true := by
    intro h; have := congrFun h t; simp at this
  have hzero : ∀ x : Fin n → Bool, x ∉ ({Function.update y t false, Function.update y t true} :
      Finset (Fin n → Bool)) →
      (if ∀ j, (¬∃ i, wire2 c t hct i = j) → y j = x j then
          (Gate.controlled V : Matrix _ _ ℂ) (y ∘ wire2 c t hct) (x ∘ wire2 c t hct) else 0) *
        ψ.ofLp x = 0 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    by_cases hother : ∀ j, (¬∃ i, wire2 c t hct i = j) → y j = x j
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hother h), Gate.controlled_apply]
      simp only [Function.comp_apply, wire2_zero, wire2_one]
      by_cases hc : y c = x c
      · exfalso
        cases hxt : x t
        · apply hx.1; funext j
          by_cases hjt : j = t
          · subst hjt; simp [hxt]
          · rw [Function.update_of_ne hjt]
            by_cases hjc : j = c
            · subst hjc; exact hc.symm
            · exact (hother j (by
                rintro ⟨i, hi⟩; fin_cases i
                · exact hjc (by simpa using hi.symm)
                · exact hjt (by simpa using hi.symm))).symm
        · apply hx.2; funext j
          by_cases hjt : j = t
          · subst hjt; simp [hxt]
          · rw [Function.update_of_ne hjt]
            by_cases hjc : j = c
            · subst hjc; exact hc.symm
            · exact (hother j (by
                rintro ⟨i, hi⟩; fin_cases i
                · exact hjc (by simpa using hi.symm)
                · exact hjt (by simpa using hi.symm))).symm
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc), zero_mul]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hother), zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ _) (fun x _ hx ↦ hzero x hx),
    Finset.sum_pair hne]
  have hcond : ∀ b : Bool, ∀ j, (¬∃ i, wire2 c t hct i = j) → y j = Function.update y t b j := by
    intro b j hj
    have hjt : j ≠ t := fun h ↦ hj ⟨1, by simp [h]⟩
    rw [Function.update_of_ne hjt]
  have hupd_c : ∀ b : Bool, Function.update y t b c = y c := fun b ↦
    Function.update_of_ne hct b y
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hcond false) h),
    ite_eq_left_iff.mpr (fun h ↦ absurd (hcond true) h),
    Gate.controlled_apply, Gate.controlled_apply]
  simp only [Function.comp_apply, wire2_zero, wire2_one, hupd_c, Function.update_self, ↓reduceIte]
  cases hyc : y c
  · cases hyt : y t
    · have hself : Function.update y t false = y := Function.update_eq_self_iff.mpr hyt.symm
      simp [hself]
    · have hself : Function.update y t true = y := Function.update_eq_self_iff.mpr hyt.symm
      simp [hself]
  · simp

/-- Coordinate-level evaluation of `Gate.hadamard` placed on wire `w`. -/
private theorem eval_hadamard_apply {n : ℕ} (w : Fin n) (ψ : Qubits n) (y : Fin n → Bool) :
    ((PlacedGate.mk 1 Gate.hadamard (wire1 w)).eval ψ).ofLp y =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
        (ψ.ofLp (Function.update y w false) +
          (if y w then -1 else 1) * ψ.ofLp (Function.update y w true)) := by
  rw [eval_place1_apply]
  simp only [Gate.hadamard_apply, Bool.and_false, Bool.and_true, Complex.ofReal_inv]
  cases y w <;> simp <;> ring

/-- Coordinate-level evaluation of `Gate.not` placed on wire `w`. -/
private theorem eval_not_apply {n : ℕ} (w : Fin n) (ψ : Qubits n) (y : Fin n → Bool) :
    ((PlacedGate.mk 1 Gate.not (wire1 w)).eval ψ).ofLp y =
      ψ.ofLp (Function.update y w (!y w)) := by
  rw [eval_place1_apply, Gate.not_apply, Gate.not_apply]
  simp only [fin1_eq_iff]
  cases hy : y w <;> simp

/-- Coordinate-level evaluation of `Gate.cnot` placed on `(c, t)`. -/
private theorem eval_cnot_apply {n : ℕ} (c t : Fin n) (hct : c ≠ t) (ψ : Qubits n)
    (y : Fin n → Bool) :
    ((PlacedGate.mk 2 Gate.cnot (wire2 c t hct)).eval ψ).ofLp y =
      ψ.ofLp (Function.update y t (y t ^^ y c)) := by
  have hcnot_eq : Gate.cnot = Gate.controlled Gate.not := by
    apply Subtype.ext
    ext a b
    rw [Gate.controlled_apply, Gate.not_apply, Gate.cnot_apply]
    have hiff2 : a = Function.update b 1 (b 1 ^^ b 0) ↔ a 0 = b 0 ∧ a 1 = (b 1 ^^ b 0) := by
      constructor
      · intro h; rw [h]; simp
      · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> simp [h0, h1]
    simp only [fin1_eq_iff, hiff2]
    cases ha0 : a 0 <;> cases hb0 : b 0 <;> cases ha1 : a 1 <;> cases hb1 : b 1 <;> simp
  rw [hcnot_eq, eval_controlled_apply, Gate.not_apply, Gate.not_apply]
  simp only [fin1_eq_iff]
  cases hyc : y c
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
    rw [Function.update_eq_self]
  · cases hyt : y t <;> simp

/-- Coordinate-level evaluation of `swapGate` placed on `(w₀, w₁)`. -/
private theorem eval_swap_apply {n : ℕ} (w₀ w₁ : Fin n) (h : w₀ ≠ w₁) (ψ : Qubits n)
    (y : Fin n → Bool) :
    ((PlacedGate.mk 2 swapGate (wire2 w₀ w₁ h)).eval ψ).ofLp y =
      ψ.ofLp (Function.update (Function.update y w₀ (y w₁)) w₁ (y w₀)) := by
  let f : (Fin n → Bool) → (Fin n → Bool) :=
    fun x ↦ Function.update (Function.update x w₀ (x w₁)) w₁ (x w₀)
  have hf : Function.Involutive f := by
    intro x
    funext j
    by_cases hj1 : j = w₁
    · subst hj1; simp [f, Function.update_of_ne h]
    · by_cases hj0 : j = w₀
      · subst hj0
        simp only [f, Function.update_of_ne h, Function.update_self]
      · simp [f, Function.update_of_ne hj1, Function.update_of_ne hj0]
  have hket : ∀ x : Fin n → Bool,
      (PlacedGate.mk 2 swapGate (wire2 w₀ w₁ h)).eval (ket x) = ket (f x) := by
    intro x
    ext z
    rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, ket_apply, swapGate_apply]
    have hiff : ((∀ j, (¬∃ i, wire2 w₀ w₁ h i = j) → z j = x j) ∧
        z ∘ wire2 w₀ w₁ h =
          (fun i ↦ if i = 0 then (x ∘ wire2 w₀ w₁ h) 1 else (x ∘ wire2 w₀ w₁ h) 0)) ↔
        z = f x := by
      constructor
      · rintro ⟨hother, hcomp⟩
        funext j
        by_cases hj1 : j = w₁
        · subst hj1
          have := congrFun hcomp 1
          simpa [f] using this
        · by_cases hj0 : j = w₀
          · subst hj0
            have := congrFun hcomp 0
            simpa [f, Function.update_of_ne h] using this
          · simp only [f, Function.update_of_ne hj1, Function.update_of_ne hj0]
            exact hother j (by
              rintro ⟨i, hi⟩; fin_cases i
              · exact hj0 (by simpa using hi.symm)
              · exact hj1 (by simpa using hi.symm))
      · intro hz; subst hz
        refine ⟨fun j hj ↦ ?_, ?_⟩
        · have hj0 : j ≠ w₀ := fun h0 ↦ hj ⟨0, by simp [h0]⟩
          have hj1 : j ≠ w₁ := fun h1 ↦ hj ⟨1, by simp [h1]⟩
          simp [f, Function.update_of_ne hj1, Function.update_of_ne hj0]
        · funext i
          fin_cases i
          · simp [f, Function.update_of_ne h]
          · simp [f]
    by_cases h1 : ∀ j, (¬∃ i, wire2 w₀ w₁ h i = j) → z j = x j
    · by_cases h2 : z ∘ wire2 w₀ w₁ h =
          (fun i ↦ if i = 0 then (x ∘ wire2 w₀ w₁ h) 1 else (x ∘ wire2 w₀ w₁ h) 0)
      · have hz : z = f x := hiff.mp ⟨h1, h2⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
          ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hz h)]
      · have hz : z ≠ f x := fun heq ↦ h2 (hiff.mpr heq).2
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hz)]
    · have hz : z ≠ f x := fun heq ↦ h1 (hiff.mpr heq).1
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hz)]
  exact PlacedGate.eval_apply_of_involutive _ hf hket ψ y

/-! ### 2-Qubit Inverse QFT Circuit and Equivalence with `star (qftUnitary 4)` -/

/-- Binary encoding `Fin 2 → Bool ≃ ZMod 4` mapping `(c₀, c₁) ↦ c₀ + 2 c₁`. -/
def fin2ToZMod4 (x : Fin 2 → Bool) : ZMod 4 :=
  (if x 0 then 1 else 0) + (if x 1 then 2 else 0)

/-- Two-qubit inverse QFT gate sequence on `Circuit 2`:
`SWAP(0, 1) ; H(0) ; CP(-π/2, 0, 1) ; H(1)`. -/
noncomputable def invQFT2 : Circuit 2 :=
  [ PlacedGate.mk 2 swapGate (wire2 0 1 (by decide)),
    PlacedGate.mk 1 Gate.hadamard (wire1 0),
    PlacedGate.mk 2 (Gate.controlled (phaseGate (-Real.pi / 2))) (wire2 0 1 (by decide)),
    PlacedGate.mk 1 Gate.hadamard (wire1 1) ]

/-- The 2-qubit inverse QFT gate sequence `invQFT2` equals `star (qftUnitary 4)` entrywise under
the binary encoding `fin2ToZMod4` (Section 2.1, `main.tex:157`). -/
theorem invQFT2_matrix_eq_star_qft4 (y x : Fin 2 → Bool) :
    (invQFT2.matrix : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      (star (qftUnitary 4 : Matrix (ZMod 4) (ZMod 4) ℂ)) (fin2ToZMod4 y) (fin2ToZMod4 x) := by
  have h1 : (invQFT2.matrix : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      (invQFT2.run x).ofLp y := by
    simp only [Circuit.run, Circuit.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct,
      ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [h1]
  have hsqrt2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hsqrt2_sq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = (2 : ℂ)⁻¹ := by
    rw [sq, hsqrt2]
  have hsqrt4 : (Real.sqrt ((4 : ℕ) : ℝ) : ℂ) = 2 := by
    have : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
      rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [this]; norm_num
  have hexp_neg_half : Complex.exp (Complex.I * ((-Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
    rw [show Complex.I * ((-Real.pi / 2 : ℝ) : ℂ) = -(Real.pi / 2 * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
  have hexp_pi_half : Complex.exp (Real.pi / 2 * Complex.I) = Complex.I :=
    Complex.exp_pi_div_two_mul_I
  have hexp_pi : Complex.exp (Real.pi * Complex.I) = -1 := Complex.exp_pi_mul_I
  have hexp_3pi_half : Complex.exp (3 * Real.pi / 2 * Complex.I) = -Complex.I := by
    rw [show (3 * Real.pi / 2 * Complex.I : ℂ) = Real.pi * Complex.I + Real.pi / 2 * Complex.I by
      ring, Complex.exp_add, hexp_pi, hexp_pi_half]
    ring
  have hexp_2pi : Complex.exp (2 * Real.pi * Complex.I) = 1 := Complex.exp_two_pi_mul_I
  have hexp_9pi_half : Complex.exp (9 * Real.pi / 2 * Complex.I) = Complex.I := by
    rw [show (9 * Real.pi / 2 * Complex.I : ℂ) =
        2 * (2 * Real.pi * Complex.I) + Real.pi / 2 * Complex.I by ring,
      Complex.exp_add, show (2 : ℂ) * (2 * Real.pi * Complex.I) =
        ((2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) by norm_num,
      Complex.exp_nat_mul, hexp_2pi, one_pow, one_mul, hexp_pi_half]
  simp only [invQFT2, Circuit.run, Circuit.eval_cons, Circuit.eval_nil,
    eval_hadamard_apply, eval_controlled_apply, eval_swap_apply, phaseGate_apply,
    ket_apply, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), hexp_neg_half]
  have hfun : ∀ a b : Fin 2 → Bool, a = b ↔ a 0 = b 0 ∧ a 1 = b 1 := fun a b ↦
    ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩,
     fun ⟨h0, h1⟩ ↦ by funext i; fin_cases i <;> assumption⟩
  simp only [hfun, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  rw [Matrix.star_apply, qftUnitary_apply, hsqrt4]
  cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hx0 : x 0 <;> cases hx1 : x 1 <;>
    simp only [fin2ToZMod4, hy0, hy1, hx0, hx1, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
      and_true, and_false, zero_add, add_zero,
      show (0 : ZMod 4).val = 0 from rfl,
      show (1 : ZMod 4).val = 1 from rfl,
      show (2 : ZMod 4).val = 2 from rfl,
      show ((1 : ZMod 4) + 2).val = 3 from rfl,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero, zero_mul, zero_div, mul_one,
      Complex.exp_zero, Complex.star_def, map_div₀, map_one, map_ofNat,
      show (2 * Real.pi * Complex.I * 2 / 4 : ℂ) = Real.pi * Complex.I by ring,
      show (2 * Real.pi * Complex.I * 3 / 4 : ℂ) = 3 * Real.pi / 2 * Complex.I by ring,
      show (2 * Real.pi * Complex.I / 4 : ℂ) = Real.pi / 2 * Complex.I by ring,
      show (2 * Real.pi * Complex.I * 2 * 2 / 4 : ℂ) = 2 * Real.pi * Complex.I by ring,
      show (2 * Real.pi * Complex.I * 2 * 3 / 4 : ℂ) =
        2 * Real.pi * Complex.I + Real.pi * Complex.I by ring,
      show (2 * Real.pi * Complex.I * 3 * 2 / 4 : ℂ) =
        2 * Real.pi * Complex.I + Real.pi * Complex.I by ring,
      show (2 * Real.pi * Complex.I * 3 * 3 / 4 : ℂ) = 9 * Real.pi / 2 * Complex.I by ring,
      Complex.exp_add, hexp_pi_half, hexp_pi, hexp_3pi_half, hexp_2pi, hexp_9pi_half,
      map_neg, Complex.conj_I] <;>
    (ring_nf; simp [hsqrt2_sq]) <;>
    ring

/-! ### Complete 4-Qubit HHL Circuit and IIA Emulation Circuit -/

/-- Part 3 of the 4-qubit HHL circuit: state preparation `X` on `b` (`|0⟩ ↦ |1⟩`). -/
noncomputable def hhl4StatePrep : Circuit 4 :=
  [ PlacedGate.mk 1 Gate.not (wire1 bWire4) ]

/-- Part 4 of the 4-qubit HHL circuit: Hadamard layer + controlled-$U$ and controlled-$U^2$. -/
noncomputable def hhl4QPEPhase : Circuit 4 :=
  [ PlacedGate.mk 1 Gate.hadamard (wire1 clock0Wire4),
    PlacedGate.mk 1 Gate.hadamard (wire1 clock1Wire4),
    PlacedGate.mk 2 (Gate.controlled expPiAGate) (wire2 clock0Wire4 bWire4 (by decide)),
    PlacedGate.mk 2 Gate.cnot (wire2 clock1Wire4 bWire4 (by decide)) ]

/-- Part 5 of the 4-qubit HHL circuit: 2-qubit inverse QFT on `(clock0, clock1)`. -/
noncomputable def hhl4InvQFT : Circuit 4 :=
  [ PlacedGate.mk 2 swapGate (wire2 clock0Wire4 clock1Wire4 (by decide)),
    PlacedGate.mk 1 Gate.hadamard (wire1 clock0Wire4),
    PlacedGate.mk 2 (Gate.controlled (phaseGate (-Real.pi / 2)))
      (wire2 clock0Wire4 clock1Wire4 (by decide)),
    PlacedGate.mk 1 Gate.hadamard (wire1 clock1Wire4) ]

/-- Parts 4–5 of the 4-qubit HHL circuit: QPE followed by 2-qubit inverse QFT. -/
noncomputable def hhl4QPE : Circuit 4 :=
  hhl4QPEPhase ++ hhl4InvQFT

/-- Part 6 of the 4-qubit HHL circuit: controlled $R_y$ rotations targeting `ancilla`
(`R_y(π)` controlled on `clock0`, `R_y(π/3)` controlled on `clock1`). -/
noncomputable def hhl4CtrlRot : Circuit 4 :=
  [ PlacedGate.mk 2 (Gate.controlled (ryGate Real.pi))
      (wire2 clock0Wire4 ancillaWire4 (by decide)),
    PlacedGate.mk 2 (Gate.controlled (ryGate (Real.pi / 3)))
      (wire2 clock1Wire4 ancillaWire4 (by decide)) ]

/-- Parts 8–9 of the 4-qubit HHL circuit: 2-qubit QFT followed by inverse QPE
(exact adjoint of `hhl4QPE`). -/
noncomputable def hhl4InvQPE : Circuit 4 :=
  [ PlacedGate.mk 1 Gate.hadamard (wire1 clock1Wire4),
    PlacedGate.mk 2 (Gate.controlled (phaseGate (Real.pi / 2)))
      (wire2 clock0Wire4 clock1Wire4 (by decide)),
    PlacedGate.mk 1 Gate.hadamard (wire1 clock0Wire4),
    PlacedGate.mk 2 swapGate (wire2 clock0Wire4 clock1Wire4 (by decide)),
    PlacedGate.mk 2 Gate.cnot (wire2 clock1Wire4 bWire4 (by decide)),
    PlacedGate.mk 2 (Gate.controlled (star expPiAGate)) (wire2 clock0Wire4 bWire4 (by decide)),
    PlacedGate.mk 1 Gate.hadamard (wire1 clock1Wire4),
    PlacedGate.mk 1 Gate.hadamard (wire1 clock0Wire4) ]

/-- Complete 4-qubit HHL circuit for `benchmarkA` and `benchmarkB` (Fig. 1, Section 5). -/
noncomputable def hhl4Circuit : Circuit 4 :=
  hhl4StatePrep ++ hhl4QPE ++ hhl4CtrlRot ++ hhl4InvQPE

/-- Single-wire optional `X` gate circuit for IIA preparation. -/
private noncomputable def optNot4 (flag : Bool) (w : Fin 4) : Circuit 4 :=
  if flag then [PlacedGate.mk 1 Gate.not (wire1 w)] else []

/-- IIA attack preparation prefix: prepends `X` gates on every wire where `mask w = true`
(Section 5, Fig. 3, `main.tex:204-208, 266`). -/
noncomputable def iiaPrefix4 (mask : Fin 4 → Bool) : Circuit 4 :=
  optNot4 (mask 0) 0 ++ optNot4 (mask 1) 1 ++ optNot4 (mask 2) 2 ++ optNot4 (mask 3) 3

/-- Emulated IIA circuit on the 4-qubit HHL algorithm: `iiaPrefix4 mask ++ hhl4Circuit`. -/
noncomputable def iiaHHL4Circuit (mask : Fin 4 → Bool) : Circuit 4 :=
  iiaPrefix4 mask ++ hhl4Circuit

/-- Running `iiaHHL4Circuit mask` on $|0000\rangle$ produces the exact same quantum state as
running `hhl4Circuit` on the improperly initialized basis state $|mask\rangle$
(Section 5, Fig. 3, `main.tex:206, 266`). -/
theorem iiaHHL4Circuit_run_eq (mask : Fin 4 → Bool) :
    (iiaHHL4Circuit mask).run (fun _ ↦ false) = hhl4Circuit.run mask := by
  simp only [iiaHHL4Circuit, Circuit.run, Circuit.eval_append]
  congr 1
  have hnot_ket : ∀ (w : Fin 4) (x : Fin 4 → Bool),
      (PlacedGate.mk 1 Gate.not (wire1 w)).eval (ket x) = ket (Function.update x w (!x w)) := by
    intro w x
    ext z
    rw [eval_not_apply, ket_apply, ket_apply]
    have hiff : Function.update z w (!z w) = x ↔ z = Function.update x w (!x w) := by
      constructor
      · intro h; subst h; funext j
        by_cases hj : j = w
        · subst hj; simp
        · simp [Function.update_of_ne hj]
      · intro h; subst h; funext j
        by_cases hj : j = w
        · subst hj; simp
        · simp [Function.update_of_ne hj]
    simp only [hiff]
  have hopt : ∀ (flag : Bool) (w : Fin 4) (x : Fin 4 → Bool), x w = false →
      (optNot4 flag w).eval (ket x) = ket (Function.update x w flag) := by
    intro flag w x hxw
    cases flag
    · simp only [optNot4, Bool.false_eq_true, ↓reduceIte, Circuit.eval_nil]
      rw [Function.update_eq_self_iff.mpr hxw.symm]
    · simp only [optNot4, ↓reduceIte, Circuit.eval_cons, Circuit.eval_nil, hnot_ket, hxw,
        Bool.not_false]
  simp only [iiaPrefix4, Circuit.eval_append]
  rw [hopt (mask 0) 0 _ rfl,
    hopt (mask 1) 1 _ (by simp),
    hopt (mask 2) 2 _ (by simp),
    hopt (mask 3) 3 _ (by simp)]
  congr 1
  funext i
  fin_cases i <;> simp

/-- Marginal `(b, ancilla)` measurement distribution of the 4-qubit HHL circuit on initial
computational basis state `mask` (Section 7.1, `main.tex:467`: first bit is `b`, second bit is
`ancilla`). -/
noncomputable def hhl4OutputPMF (mask : Fin 4 → Bool) : PMF (Bool × Bool) :=
  (hhl4Circuit.measure mask).map fun y ↦ (y bWire4, y ancillaWire4)

/-! ### Exact Stage-by-Stage Eigenbasis Analysis of `hhl4QPE` and `hhl4InvQPE` -/

/-- Exact 4-qubit product state `|a, c₀, c₁⟩ ⊗ |u_j⟩` (`j = false` for `eigenU0`,
`j = true` for `eigenU1`). -/
private noncomputable def eigenState4 (a c₀ c₁ j : Bool) : Qubits 4 :=
  WithLp.toLp 2 fun y : Fin 4 → Bool ↦
    (if y 0 = a ∧ y 1 = c₀ ∧ y 2 = c₁ then 1 else 0) *
      (if j then eigenU1.ofLp (y 3) else eigenU0.ofLp (y 3))

/-- Controlled-$U$ acts diagonally on `eigenState4 a c₀ c₁ j` with eigenvalue `i` on `u₀` and
`-1` on `u₁` when `c₀ = true`. -/
private theorem eval_cu_eigenState (a c₀ c₁ j : Bool) :
    (PlacedGate.mk 2 (Gate.controlled expPiAGate)
      (wire2 clock0Wire4 bWire4 (by decide))).eval (eigenState4 a c₀ c₁ j) =
      (if c₀ then (if j then (-1 : ℂ) else Complex.I) else 1) • eigenState4 a c₀ c₁ j := by
  ext y
  rw [eval_controlled_apply]
  simp only [clock0Wire4, bWire4, expPiAGate_apply, eigenState4, eigenU0_apply, eigenU1_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3),
    Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3),
    Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3)]
  by_cases h012 : y 0 = a ∧ y 1 = c₀ ∧ y 2 = c₁
  · obtain ⟨h0, h1, h2⟩ := h012
    cases hc₀ : c₀ <;> cases hj : j <;> cases hy3 : y 3 <;>
      simp [h0, h1, h2, hc₀] <;> ring
  · simp [h012]

/-- `CNOT(clock1, b)` acts diagonally on `eigenState4 a c₀ c₁ j` with eigenvalue `-1` on `u₀`
and `+1` on `u₁` when `c₁ = true`. -/
private theorem eval_cnot_eigenState (a c₀ c₁ j : Bool) :
    (PlacedGate.mk 2 Gate.cnot
      (wire2 clock1Wire4 bWire4 (by decide))).eval (eigenState4 a c₀ c₁ j) =
      (if c₁ then (if j then (1 : ℂ) else -1) else 1) • eigenState4 a c₀ c₁ j := by
  ext y
  rw [eval_cnot_apply]
  simp only [clock1Wire4, bWire4, eigenState4, eigenU0_apply, eigenU1_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3),
    Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3),
    Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3),
    Function.update_self]
  by_cases h012 : y 0 = a ∧ y 1 = c₀ ∧ y 2 = c₁
  · obtain ⟨h0, h1, h2⟩ := h012
    cases hc₁ : c₁ <;> cases hj : j <;> cases hy3 : y 3 <;>
      simp [h0, h1, h2, hc₁]
  · simp [h012]

/-- Hadamard on `clock0` acting on `eigenState4 a c₀ c₁ j`. -/
private theorem eval_h_clock0_eigenState (a c₀ c₁ j : Bool) :
    (PlacedGate.mk 1 Gate.hadamard (wire1 clock0Wire4)).eval (eigenState4 a c₀ c₁ j) =
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • eigenState4 a false c₁ j +
      ((if c₀ then (-1 : ℂ) else 1) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • eigenState4 a true c₁ j := by
  ext y
  rw [eval_hadamard_apply]
  simp only [clock0Wire4, eigenState4, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1),
    Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1),
    Function.update_of_ne (by decide : (3 : Fin 4) ≠ 1)]
  cases c₀ <;> rcases Bool.eq_false_or_eq_true (y 1) with hy1 | hy1 <;>
    simp [hy1]

/-- Hadamard on `clock1` acting on `eigenState4 a c₀ c₁ j`. -/
private theorem eval_h_clock1_eigenState (a c₀ c₁ j : Bool) :
    (PlacedGate.mk 1 Gate.hadamard (wire1 clock1Wire4)).eval (eigenState4 a c₀ c₁ j) =
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • eigenState4 a c₀ false j +
      ((if c₁ then (-1 : ℂ) else 1) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • eigenState4 a c₀ true j := by
  ext y
  rw [eval_hadamard_apply]
  simp only [clock1Wire4, eigenState4, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2),
    Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2),
    Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2)]
  cases c₁ <;> rcases Bool.eq_false_or_eq_true (y 2) with hy2 | hy2 <;>
    simp [hy2]

/-- `SWAP(clock0, clock1)` acting on `eigenState4 a c₀ c₁ j`. -/
private theorem eval_swap_clock_eigenState (a c₀ c₁ j : Bool) :
    (PlacedGate.mk 2 swapGate
      (wire2 clock0Wire4 clock1Wire4 (by decide))).eval (eigenState4 a c₀ c₁ j) =
      eigenState4 a c₁ c₀ j := by
  ext y
  rw [eval_swap_apply]
  simp only [clock0Wire4, clock1Wire4, eigenState4, Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2),
    Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1),
    Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2),
    Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2),
    Function.update_of_ne (by decide : (3 : Fin 4) ≠ 1)]
  cases hy1 : y 1 <;> cases hy2 : y 2 <;> cases hc₀ : c₀ <;> cases hc₁ : c₁ <;> simp

/-- `CP(-π/2, clock0, clock1)` acting on `eigenState4 a c₀ c₁ j`. -/
private theorem eval_cp_clock_eigenState (a c₀ c₁ j : Bool) :
    (PlacedGate.mk 2 (Gate.controlled (phaseGate (-Real.pi / 2)))
      (wire2 clock0Wire4 clock1Wire4 (by decide))).eval (eigenState4 a c₀ c₁ j) =
      (if c₀ && c₁ then -Complex.I else 1) • eigenState4 a c₀ c₁ j := by
  have hexp_neg_half : Complex.exp (Complex.I * ((-Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
    rw [show Complex.I * ((-Real.pi / 2 : ℝ) : ℂ) = -(Real.pi / 2 * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
  ext y
  rw [eval_controlled_apply]
  simp only [clock0Wire4, clock1Wire4, phaseGate_apply, hexp_neg_half, eigenState4,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2),
    Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2),
    Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2)]
  cases hc₀ : c₀ <;> cases hc₁ : c₁ <;> cases hy1 : y 1 <;> cases hy2 : y 2 <;> simp

/-- Evaluating `hhl4QPE` on `|a, c₀, c₁⟩ ⊗ |u_j⟩` yields the exact closed-form clock state for all
8 combinations `(c₀, c₁, j)`. -/
private theorem eval_hhl4QPE_eigenState (a c₀ c₁ j : Bool) :
    hhl4QPE.eval (eigenState4 a c₀ c₁ j) =
      match c₀, c₁, j with
      | false, false, false => eigenState4 a true false false
      | false, false, true  => eigenState4 a false true true
      | true,  false, false => eigenState4 a true true false
      | true,  false, true  => eigenState4 a false false true
      | false, true,  false =>
          ((1 + Complex.I) / 2) • eigenState4 a false false false +
          ((1 - Complex.I) / 2) • eigenState4 a false true false
      | false, true,  true  =>
          ((1 + Complex.I) / 2) • eigenState4 a true false true +
          ((1 - Complex.I) / 2) • eigenState4 a true true true
      | true,  true,  false =>
          ((1 - Complex.I) / 2) • eigenState4 a false false false +
          ((1 + Complex.I) / 2) • eigenState4 a false true false
      | true,  true,  true  =>
          ((1 - Complex.I) / 2) • eigenState4 a true false true +
          ((1 + Complex.I) / 2) • eigenState4 a true true true := by
  have hsqrt2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hsqrt2_sq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = (2 : ℂ)⁻¹ := by rw [sq, hsqrt2]
  have hsqrt2_pow4 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 4 = (4 : ℂ)⁻¹ := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsqrt2_sq]; norm_num
  simp only [hhl4QPE, hhl4QPEPhase, hhl4InvQFT, Circuit.eval_append, Circuit.eval_cons,
    Circuit.eval_nil, eval_h_clock0_eigenState, eval_h_clock1_eigenState, eval_cu_eigenState,
    eval_cnot_eigenState, eval_swap_clock_eigenState, eval_cp_clock_eigenState,
    map_add, map_smul]
  cases c₀ <;> cases c₁ <;> cases j <;>
    (ext y;
     simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
       ↓reduceIte, Bool.false_eq_true, Bool.and_false, Bool.and_true];
     ring_nf;
     simp only [hsqrt2_pow4, Complex.I_sq];
     ring)

/-- `hhl4InvQPE` is the exact inverse of `hhl4QPE` on every state `ψ : Qubits 4`. -/
private theorem eval_hhl4InvQPE_hhl4QPE (ψ : Qubits 4) :
    hhl4InvQPE.eval (hhl4QPE.eval ψ) = ψ := by
  have h1 : ∀ (k : ℕ) (g : Gate k) (w : Fin k ↪ Fin 4) (φ : Qubits 4),
      (PlacedGate.mk k (star g) w).eval ((PlacedGate.mk k g w).eval φ) = φ := by
    intro k g w φ
    ext y
    simp only [PlacedGate.eval, ← unitaryEquiv_mul, PlacedGate.matrix]
    have hstar : star g * g = 1 := Subtype.ext g.2.1
    rw [← map_mul, hstar, map_one, unitaryEquiv_one]
  have hH : star Gate.hadamard = Gate.hadamard := by
    apply Subtype.ext; ext a b
    change star (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) a b =
      (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) a b
    simp only [Matrix.star_apply, Gate.hadamard_apply]
    cases a 0 <;> cases b 0 <;> simp [Complex.conj_ofReal]
  have hCNOT : star Gate.cnot = Gate.cnot := by
    apply Subtype.ext; ext a b
    change star (Gate.cnot : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) a b =
      (Gate.cnot : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) a b
    simp only [Matrix.star_apply, Gate.cnot_apply]
    have hiff : b = Function.update a 1 (a 1 ^^ a 0) ↔ a = Function.update b 1 (b 1 ^^ b 0) := by
      constructor <;> intro h <;> subst h <;> funext i <;> fin_cases i <;> simp
    by_cases h : a = Function.update b 1 (b 1 ^^ b 0)
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (hiff.mpr h) hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd h hn), star_one]
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd (hiff.mp hp) h),
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp h), star_zero]
  have hSwap : star swapGate = swapGate := by
    apply Subtype.ext; ext a b
    change star (swapGate : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) a b =
      (swapGate : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) a b
    simp only [Matrix.star_apply, swapGate_apply]
    have hiff : b = (fun i ↦ if i = 0 then a 1 else a 0) ↔
        a = (fun i ↦ if i = 0 then b 1 else b 0) := by
      constructor <;> intro h <;> subst h <;> funext i <;> fin_cases i <;> rfl
    by_cases h : a = (fun i ↦ if i = 0 then b 1 else b 0)
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (hiff.mpr h) hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd h hn), star_one]
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd (hiff.mp hp) h),
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp h), star_zero]
  have h1_self : ∀ (k : ℕ) (g : Gate k) (w : Fin k ↪ Fin 4) (φ : Qubits 4),
      star g = g → (PlacedGate.mk k g w).eval ((PlacedGate.mk k g w).eval φ) = φ := by
    intro k g w φ hself
    simpa [hself] using h1 k g w φ
  have hCP : star (Gate.controlled (phaseGate (-Real.pi / 2))) =
      Gate.controlled (phaseGate (Real.pi / 2)) := by
    apply Subtype.ext; ext a b
    change star (Gate.controlled (phaseGate (-Real.pi / 2)) : Matrix _ _ ℂ) a b =
      (Gate.controlled (phaseGate (Real.pi / 2)) : Matrix _ _ ℂ) a b
    simp only [Matrix.star_apply, Gate.controlled_apply, phaseGate_apply]
    cases a 0 <;> cases b 0 <;> cases a 1 <;> cases b 1 <;>
      simp [← Complex.exp_conj, neg_div, map_ofNat]
  have hCU : star (Gate.controlled expPiAGate) = Gate.controlled (star expPiAGate) := by
    apply Subtype.ext; ext a b
    change star (Gate.controlled expPiAGate : Matrix _ _ ℂ) a b =
      (Gate.controlled (star expPiAGate) : Matrix _ _ ℂ) a b
    simp only [Matrix.star_apply, Gate.controlled_apply]
    cases a 0 <;> cases b 0 <;> cases a 1 <;> cases b 1 <;>
      simp [Matrix.star_apply]
  simp only [hhl4QPE, hhl4QPEPhase, hhl4InvQFT, hhl4InvQPE, Circuit.eval_append,
    Circuit.eval_cons, Circuit.eval_nil]
  rw [h1_self _ _ _ _ hH, ← hCP, h1, h1_self _ _ _ _ hH, h1_self _ _ _ _ hSwap,
    h1_self _ _ _ _ hCNOT, ← hCU, h1, h1_self _ _ _ _ hH, h1_self _ _ _ _ hH]

/-- Exact action of `hhl4InvQPE` on every `eigenState4 a c₀ c₁ j`, deduced directly from
`eval_hhl4QPE_eigenState` and `eval_hhl4InvQPE_hhl4QPE`. -/
private theorem eval_hhl4InvQPE_eigenState (a c₀ c₁ j : Bool) :
    hhl4InvQPE.eval (eigenState4 a c₀ c₁ j) =
      match c₀, c₁, j with
      | true,  false, false => eigenState4 a false false false
      | false, true,  true  => eigenState4 a false false true
      | true,  true,  false => eigenState4 a true false false
      | false, false, true  => eigenState4 a true false true
      | false, false, false =>
          ((1 - Complex.I) / 2) • eigenState4 a false true false +
          ((1 + Complex.I) / 2) • eigenState4 a true true false
      | false, true,  false =>
          ((1 + Complex.I) / 2) • eigenState4 a false true false +
          ((1 - Complex.I) / 2) • eigenState4 a true true false
      | true,  false, true  =>
          ((1 - Complex.I) / 2) • eigenState4 a false true true +
          ((1 + Complex.I) / 2) • eigenState4 a true true true
      | true,  true,  true  =>
          ((1 + Complex.I) / 2) • eigenState4 a false true true +
          ((1 - Complex.I) / 2) • eigenState4 a true true true := by
  have hlin : ∀ (c₁ c₂ : ℂ) (v₁ v₂ : Qubits 4),
      hhl4InvQPE.eval (c₁ • v₁ + c₂ • v₂) =
        c₁ • hhl4InvQPE.eval v₁ + c₂ • hhl4InvQPE.eval v₂ := by
    intro c₁ c₂ v₁ v₂; rw [map_add, map_smul, map_smul]
  have hQ : ∀ x y z, hhl4InvQPE.eval (hhl4QPE.eval (eigenState4 a x y z)) =
      eigenState4 a x y z := fun x y z ↦ eval_hhl4InvQPE_hhl4QPE _
  have hsolve : ∀ (u v w₁ w₂ : Qubits 4),
      ((1 + Complex.I) / 2) • u + ((1 - Complex.I) / 2) • v = w₁ →
      ((1 - Complex.I) / 2) • u + ((1 + Complex.I) / 2) • v = w₂ →
      u = ((1 - Complex.I) / 2) • w₁ + ((1 + Complex.I) / 2) • w₂ ∧
      v = ((1 + Complex.I) / 2) • w₁ + ((1 - Complex.I) / 2) • w₂ := by
    intro u v w₁ w₂ h₁ h₂
    constructor
    · ext y
      have hy1 := congrFun (congrArg WithLp.ofLp h₁) y
      have hy2 := congrFun (congrArg WithLp.ofLp h₂) y
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        at hy1 hy2 ⊢
      rw [← hy1, ← hy2]
      ring_nf; simp [Complex.I_sq]; ring
    · ext y
      have hy1 := congrFun (congrArg WithLp.ofLp h₁) y
      have hy2 := congrFun (congrArg WithLp.ofLp h₂) y
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        at hy1 hy2 ⊢
      rw [← hy1, ← hy2]
      ring_nf; simp [Complex.I_sq]; ring
  cases c₀ <;> cases c₁ <;> cases j
  · have h1 := hQ false true false
    have h2 := hQ true true false
    rw [eval_hhl4QPE_eigenState] at h1 h2
    simp only [hlin] at h1 h2
    exact (hsolve _ _ _ _ h1 h2).1
  · simpa [eval_hhl4QPE_eigenState] using hQ true false true
  · have h1 := hQ false true false
    have h2 := hQ true true false
    rw [eval_hhl4QPE_eigenState] at h1 h2
    simp only [hlin] at h1 h2
    exact (hsolve _ _ _ _ h1 h2).2
  · simpa [eval_hhl4QPE_eigenState] using hQ false false true
  · simpa [eval_hhl4QPE_eigenState] using hQ false false false
  · have h1 := hQ false true true
    have h2 := hQ true true true
    rw [eval_hhl4QPE_eigenState] at h1 h2
    simp only [hlin] at h1 h2
    exact (hsolve _ _ _ _ h1 h2).1
  · simpa [eval_hhl4QPE_eigenState] using hQ true false false
  · have h1 := hQ false true true
    have h2 := hQ true true true
    rw [eval_hhl4QPE_eigenState] at h1 h2
    simp only [hlin] at h1 h2
    exact (hsolve _ _ _ _ h1 h2).2

/-- Exact action of `hhl4CtrlRot` on `eigenState4 a c₀ c₁ j`. -/
private theorem eval_hhl4CtrlRot_eigenState (a c₀ c₁ j : Bool) :
    hhl4CtrlRot.eval (eigenState4 a c₀ c₁ j) =
      match a, c₀, c₁ with
      | false, false, false => eigenState4 false false false j
      | false, true,  false => eigenState4 true true false j
      | false, false, true  =>
          ((Real.sqrt 3 : ℂ) / 2) • eigenState4 false false true j +
          ((1 : ℂ) / 2) • eigenState4 true false true j
      | false, true,  true  =>
          ((-1 : ℂ) / 2) • eigenState4 false true true j +
          ((Real.sqrt 3 : ℂ) / 2) • eigenState4 true true true j
      | true,  false, false => eigenState4 true false false j
      | true,  true,  false => (-1 : ℂ) • eigenState4 false true false j
      | true,  false, true  =>
          ((-1 : ℂ) / 2) • eigenState4 false false true j +
          ((Real.sqrt 3 : ℂ) / 2) • eigenState4 true false true j
      | true,  true,  true  =>
          (-(Real.sqrt 3 : ℂ) / 2) • eigenState4 false true true j +
          ((-1 : ℂ) / 2) • eigenState4 true true true j := by
  have hcos_pi2 : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
  have hsin_pi2 : Real.sin (Real.pi / 2) = 1 := Real.sin_pi_div_two
  have hcos_pi6 : Real.cos (Real.pi / 3 / 2) = Real.sqrt 3 / 2 := by
    rw [show Real.pi / 3 / 2 = Real.pi / 6 by ring, Real.cos_pi_div_six]
  have hsin_pi6 : Real.sin (Real.pi / 3 / 2) = 1 / 2 := by
    rw [show Real.pi / 3 / 2 = Real.pi / 6 by ring, Real.sin_pi_div_six]
  ext y
  simp only [hhl4CtrlRot, Circuit.eval_cons, Circuit.eval_nil, eval_controlled_apply, ryGate_apply,
    hcos_pi2, hsin_pi2, hcos_pi6, hsin_pi6, eigenState4, ancillaWire4, clock0Wire4, clock1Wire4,
    Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0),
    Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0),
    Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0)]
  cases a <;> cases c₀ <;> cases c₁ <;>
    rcases Bool.eq_false_or_eq_true (y 0) with hy0 | hy0 <;>
    rcases Bool.eq_false_or_eq_true (y 1) with hy1 | hy1 <;>
    rcases Bool.eq_false_or_eq_true (y 2) with hy2 | hy2 <;>
    simp [hy0, hy1, hy2] <;> split_ifs <;> ring

/-- Decomposition of the initial basis state `|a, c₀, c₁, b⟩` after `hhl4StatePrep` into the
eigenbasis `eigenState4`. -/
private theorem eval_hhl4StatePrep_ket (mask : Fin 4 → Bool) :
    hhl4StatePrep.eval (ket mask) =
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • eigenState4 (mask 0) (mask 1) (mask 2) true +
      ((if mask 3 then (1 : ℂ) else -1) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) •
        eigenState4 (mask 0) (mask 1) (mask 2) false := by
  have hsqrt2_sq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = (2 : ℂ)⁻¹ := by
    rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  ext y
  simp only [hhl4StatePrep, Circuit.eval_cons, Circuit.eval_nil, eval_not_apply, ket_apply,
    bWire4, eigenState4, eigenU0_apply, eigenU1_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have heq : Function.update y 3 (!y 3) = mask ↔
      y 0 = mask 0 ∧ y 1 = mask 1 ∧ y 2 = mask 2 ∧ (!y 3) = mask 3 := by
    constructor
    · intro h
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa using congrFun h 0
      · simpa using congrFun h 1
      · simpa using congrFun h 2
      · simpa using congrFun h 3
    · rintro ⟨h0, h1, h2, h3⟩
      funext i; fin_cases i <;> simp [h0, h1, h2, h3]
  simp only [heq]
  by_cases h012 : y 0 = mask 0 ∧ y 1 = mask 1 ∧ y 2 = mask 2
  · cases mask 3 <;> cases y 3 <;>
      simp [h012] <;> ring_nf <;> simp [hsqrt2_sq]
  · simp only [h012, ↓reduceIte, zero_mul, mul_zero, add_zero]
    rw [ite_eq_right_iff]
    intro h
    exact absurd ⟨h.1, h.2.1, h.2.2.1⟩ h012

/-! ### Exact Attack Masks and Helper for `(b, ancilla)` Marginal Probabilities -/

/-- Baseline (no-attack) initial mask `0000`. -/
def maskNoAttack : Fin 4 → Bool := fun _ ↦ false

/-- IIA on `ancilla` (`1000`). -/
def maskIIAAncilla : Fin 4 → Bool := fun i ↦ i = ancillaWire4

/-- IIA on `clock0` (`0100`). -/
def maskIIAClock0 : Fin 4 → Bool := fun i ↦ i = clock0Wire4

/-- IIA on `clock1` (`0010`). -/
def maskIIAClock1 : Fin 4 → Bool := fun i ↦ i = clock1Wire4

/-- IIA on both `clock0` and `clock1` (`0110`). -/
def maskIIAClock01 : Fin 4 → Bool := fun i ↦ i = clock0Wire4 ∨ i = clock1Wire4

/-- IIA on `b` (`0001`). -/
def maskIIAB : Fin 4 → Bool := fun i ↦ i = bWire4

/-- Exact formula for `(hhl4OutputPMF mask (b, a)).toReal` as the sum over `(c₀, c₁) ∈ Bool²`
of `‖(hhl4Circuit.run mask).ofLp ![a, c₀, c₁, b]‖ ^ 2`. -/
private theorem hhl4OutputPMF_toReal (mask : Fin 4 → Bool) (b a : Bool) :
    (hhl4OutputPMF mask (b, a)).toReal =
      ∑ c₀ : Bool, ∑ c₁ : Bool,
        ‖(hhl4Circuit.run mask).ofLp (fun i : Fin 4 ↦
          match i with
          | 0 => a
          | 1 => c₀
          | 2 => c₁
          | 3 => b)‖ ^ 2 := by
  unfold hhl4OutputPMF
  rw [PMF.map_apply, tsum_fintype]
  have hbi : ∑ y : Fin 4 → Bool,
      (if (b, a) = (y bWire4, y ancillaWire4) then hhl4Circuit.measure mask y else 0) =
      ∑ c₀ : Bool, ∑ c₁ : Bool,
        hhl4Circuit.measure mask (fun i : Fin 4 ↦
          match i with
          | 0 => a
          | 1 => c₀
          | 2 => c₁
          | 3 => b) := by
    let e : (Bool × Bool) × (Bool × Bool) ≃ (Fin 4 → Bool) :=
      { toFun := fun ⟨⟨a', b'⟩, ⟨c₀, c₁⟩⟩ i ↦
          match i with
          | 0 => a'
          | 1 => c₀
          | 2 => c₁
          | 3 => b'
        invFun := fun y ↦ ((y 0, y 3), (y 1, y 2))
        left_inv := fun ⟨⟨a', b'⟩, ⟨c₀, c₁⟩⟩ ↦ rfl
        right_inv := fun y ↦ by funext i; fin_cases i <;> rfl }
    rw [← e.sum_comp, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (a, b)]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c₀ _ ↦ Finset.sum_congr rfl fun c₁ _ ↦ ?_
      simp [e, ancillaWire4, bWire4]
    · intro p _ hp
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      simp only [e, ancillaWire4, bWire4, Prod.mk.injEq]
      split_ifs with h
      · exact absurd (Prod.ext h.2.symm h.1.symm) hp
      · rfl
    · simp
  trans (∑ c₀ : Bool, ∑ c₁ : Bool,
      hhl4Circuit.measure mask (fun i : Fin 4 ↦
        match i with
        | 0 => a
        | 1 => c₀
        | 2 => c₁
        | 3 => b)).toReal
  · congr 1
    exact (Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> rfl).trans hbi
  simp only [Circuit.measure_apply]
  rw [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.sum_ne_top.mpr (fun _ _ ↦ ENNReal.ofReal_ne_top))]
  refine Finset.sum_congr rfl fun c₀ _ ↦ ?_
  rw [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun c₁ _ ↦ ENNReal.toReal_ofReal (sq_nonneg _)

/-- Helper to simplify `hhl4Circuit.run mask` via the 4-stage eigenbasis decomposition. -/
private theorem hhl4Circuit_run_eq (mask : Fin 4 → Bool) :
    hhl4Circuit.run mask =
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) •
        hhl4InvQPE.eval (hhl4CtrlRot.eval (hhl4QPE.eval
          (eigenState4 (mask 0) (mask 1) (mask 2) true))) +
      ((if mask 3 then (1 : ℂ) else -1) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) •
        hhl4InvQPE.eval (hhl4CtrlRot.eval (hhl4QPE.eval
          (eigenState4 (mask 0) (mask 1) (mask 2) false))) := by
  simp only [hhl4Circuit, Circuit.run, Circuit.eval_append, eval_hhl4StatePrep_ket,
    map_add, map_smul]

/-! ### Section 7.1–7.3 & Table 4: Exact Distributions, Ratios, and Variational Distances -/

/-- Shared norm-squared simplification for exact algebraic amplitudes in `ℚ(√3, i)`. -/
private theorem complex_norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]

/-- Unified exact `(b, ancilla)` output probability calculation for the baseline and all 5 IIA
configurations in Table 4 (`main.tex:473-520`). -/
private theorem hhl4OutputPMF_six_masks (mask : Fin 4 → Bool) (m0 m1 m2 m3 : Bool)
    (h0 : mask 0 = m0) (h1 : mask 1 = m1) (h2 : mask 2 = m2) (h3 : mask 3 = m3) :
    match m0, m1, m2, m3 with
    | false, false, false, false =>
        (hhl4OutputPMF mask (false, false)).toReal = 3 / 16 ∧
        (hhl4OutputPMF mask (true,  false)).toReal = 3 / 16 ∧
        (hhl4OutputPMF mask (false, true)).toReal  = 1 / 16 ∧
        (hhl4OutputPMF mask (true,  true)).toReal  = 9 / 16
    | true,  false, false, false =>
        (hhl4OutputPMF mask (false, false)).toReal = 1 / 16 ∧
        (hhl4OutputPMF mask (true,  false)).toReal = 9 / 16 ∧
        (hhl4OutputPMF mask (false, true)).toReal  = 3 / 16 ∧
        (hhl4OutputPMF mask (true,  true)).toReal  = 3 / 16
    | false, false, false, true  =>
        (hhl4OutputPMF mask (false, false)).toReal = 3 / 16 ∧
        (hhl4OutputPMF mask (true,  false)).toReal = 3 / 16 ∧
        (hhl4OutputPMF mask (false, true)).toReal  = 9 / 16 ∧
        (hhl4OutputPMF mask (true,  true)).toReal  = 1 / 16
    | false, true,  false, false =>
        (hhl4OutputPMF mask (false, false)).toReal = 9 / 16 ∧
        (hhl4OutputPMF mask (true,  false)).toReal = 1 / 16 ∧
        (hhl4OutputPMF mask (false, true)).toReal  = 3 / 16 ∧
        (hhl4OutputPMF mask (true,  true)).toReal  = 3 / 16
    | false, false, true,  false =>
        (hhl4OutputPMF mask (false, false)).toReal = (4 + Real.sqrt 3) / 16 ∧
        (hhl4OutputPMF mask (true,  false)).toReal = (4 - Real.sqrt 3) / 16 ∧
        (hhl4OutputPMF mask (false, true)).toReal  = (4 - Real.sqrt 3) / 16 ∧
        (hhl4OutputPMF mask (true,  true)).toReal  = (4 + Real.sqrt 3) / 16
    | false, true,  true,  false =>
        (hhl4OutputPMF mask (false, false)).toReal = (4 + Real.sqrt 3) / 16 ∧
        (hhl4OutputPMF mask (true,  false)).toReal = (4 - Real.sqrt 3) / 16 ∧
        (hhl4OutputPMF mask (false, true)).toReal  = (4 - Real.sqrt 3) / 16 ∧
        (hhl4OutputPMF mask (true,  true)).toReal  = (4 + Real.sqrt 3) / 16
    | _, _, _, _ => True := by
  have hst := hhl4Circuit_run_eq mask
  have h2sq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = (2 : ℂ)⁻¹ := by
    rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h3sq : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  cases m0 <;> cases m1 <;> cases m2 <;> cases m3
  all_goals try trivial
  all_goals
    simp only [h0, h1, h2, h3, eval_hhl4QPE_eigenState, eval_hhl4CtrlRot_eigenState,
      map_add, map_smul, eval_hhl4InvQPE_eigenState, Bool.false_eq_true, ↓reduceIte] at hst
    refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    rw [hhl4OutputPMF_toReal, hst]
    simp only [Fintype.sum_bool, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, eigenState4, eigenU0_apply, eigenU1_apply, ↓reduceIte,
      Bool.false_eq_true, Bool.true_eq_false, and_true, true_and, and_false, false_and,
      mul_zero, zero_mul, one_mul, add_zero, zero_add, complex_norm_sq_eq]
    ring_nf
    norm_num [h2sq, Complex.I_sq, Complex.inv_re, Complex.inv_im, Complex.normSq_apply]
  all_goals nlinarith [h3sq]

/-- Exact `(b, ancilla)` output probabilities of the baseline (no-attack) 4-qubit HHL circuit:
`P(0, 0) = 3/16`, `P(1, 0) = 3/16`, `P(0, 1) = 1/16`, `P(1, 1) = 9/16` (Section 7.1). -/
theorem hhl4_baseline_probs :
    (hhl4OutputPMF maskNoAttack (false, false)).toReal = 3 / 16 ∧
    (hhl4OutputPMF maskNoAttack (true,  false)).toReal = 3 / 16 ∧
    (hhl4OutputPMF maskNoAttack (false, true)).toReal  = 1 / 16 ∧
    (hhl4OutputPMF maskNoAttack (true,  true)).toReal  = 9 / 16 :=
  hhl4OutputPMF_six_masks maskNoAttack false false false false rfl rfl rfl rfl

/-- The baseline 4-qubit HHL circuit reproduces the exact $1 : 9$ classical solution ratio
conditioned on ancilla $|1\rangle$ (Section 5 `main.tex:263-264`, Section 7.1 `main.tex:467`). -/
theorem hhl4_baseline_ratio_one_to_nine :
    (hhl4OutputPMF maskNoAttack (true, true)).toReal =
      9 * (hhl4OutputPMF maskNoAttack (false, true)).toReal ∧
    (hhl4OutputPMF maskNoAttack (false, true)).toReal /
      (hhl4OutputPMF maskNoAttack (true, true)).toReal = 1 / 9 := by
  obtain ⟨_, _, h01, h11⟩ := hhl4_baseline_probs
  rw [h01, h11]
  constructor <;> norm_num

/-- Exact `(b, ancilla)` output probabilities under IIA on `ancilla`:
`P(0, 0) = 1/16`, `P(1, 0) = 9/16`, `P(0, 1) = 3/16`, `P(1, 1) = 3/16` (Section 7.2.1). -/
theorem hhl4_iia_ancilla_probs :
    (hhl4OutputPMF maskIIAAncilla (false, false)).toReal = 1 / 16 ∧
    (hhl4OutputPMF maskIIAAncilla (true,  false)).toReal = 9 / 16 ∧
    (hhl4OutputPMF maskIIAAncilla (false, true)).toReal  = 3 / 16 ∧
    (hhl4OutputPMF maskIIAAncilla (true,  true)).toReal  = 3 / 16 :=
  hhl4OutputPMF_six_masks maskIIAAncilla true false false false
    (by decide) (by decide) (by decide) (by decide)

/-- IIA on `ancilla` degrades the post-selected $b$-ratio from $1 : 9$ to $1 : 1$ (a $9\times$
degradation) with exact variational distance `1/2` (Section 7.2.1 `main.tex:475`, Table 4). -/
theorem hhl4_iia_ancilla_ratio_and_tvd :
    (hhl4OutputPMF maskIIAAncilla (true, true)).toReal =
      (hhl4OutputPMF maskIIAAncilla (false, true)).toReal ∧
    dist (hhl4OutputPMF maskNoAttack) (hhl4OutputPMF maskIIAAncilla) = 1 / 2 := by
  obtain ⟨b00, b10, b01, b11⟩ := hhl4_baseline_probs
  obtain ⟨a00, a10, a01, a11⟩ := hhl4_iia_ancilla_probs
  refine ⟨by rw [a01, a11], ?_⟩
  rw [Cslib.Probability.PMF.dist_eq, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, b00, b10, b01, b11, a00, a10, a01, a11]
  norm_num

/-- Exact `(b, ancilla)` output probabilities under IIA on `b`:
`P(0, 0) = 3/16`, `P(1, 0) = 3/16`, `P(0, 1) = 9/16`, `P(1, 1) = 1/16` (Section 7.2.3). -/
theorem hhl4_iia_b_probs :
    (hhl4OutputPMF maskIIAB (false, false)).toReal = 3 / 16 ∧
    (hhl4OutputPMF maskIIAB (true,  false)).toReal = 3 / 16 ∧
    (hhl4OutputPMF maskIIAB (false, true)).toReal  = 9 / 16 ∧
    (hhl4OutputPMF maskIIAB (true,  true)).toReal  = 1 / 16 :=
  hhl4OutputPMF_six_masks maskIIAB false false false true
    (by decide) (by decide) (by decide) (by decide)

/-- IIA on `b` inverts the post-selected $b$-ratio from $1 : 9$ to $9 : 1$ (`1 : 1/9`) with exact
variational distance `1/2` (Section 7.2.3 `main.tex:514`, Table 4). -/
theorem hhl4_iia_b_ratio_and_tvd :
    (hhl4OutputPMF maskIIAB (false, true)).toReal =
      9 * (hhl4OutputPMF maskIIAB (true, true)).toReal ∧
    dist (hhl4OutputPMF maskNoAttack) (hhl4OutputPMF maskIIAB) = 1 / 2 := by
  obtain ⟨b00, b10, b01, b11⟩ := hhl4_baseline_probs
  obtain ⟨a00, a10, a01, a11⟩ := hhl4_iia_b_probs
  refine ⟨by rw [a01, a11]; norm_num, ?_⟩
  rw [Cslib.Probability.PMF.dist_eq, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, b00, b10, b01, b11, a00, a10, a01, a11]
  norm_num

/-- Exact `(b, ancilla)` output probabilities under IIA on `clock0`:
`P(0, 0) = 9/16`, `P(1, 0) = 1/16`, `P(0, 1) = 3/16`, `P(1, 1) = 3/16` (Section 7.2.2). -/
theorem hhl4_iia_clock0_probs :
    (hhl4OutputPMF maskIIAClock0 (false, false)).toReal = 9 / 16 ∧
    (hhl4OutputPMF maskIIAClock0 (true,  false)).toReal = 1 / 16 ∧
    (hhl4OutputPMF maskIIAClock0 (false, true)).toReal  = 3 / 16 ∧
    (hhl4OutputPMF maskIIAClock0 (true,  true)).toReal  = 3 / 16 :=
  hhl4OutputPMF_six_masks maskIIAClock0 false true false false
    (by decide) (by decide) (by decide) (by decide)

/-- IIA on `clock0` degrades the post-selected $b$-ratio from $1 : 9$ to $1 : 1$ with exact
variational distance `1/2` (Section 7.2.2 `main.tex:509`, Table 4). -/
theorem hhl4_iia_clock0_ratio_and_tvd :
    (hhl4OutputPMF maskIIAClock0 (true, true)).toReal =
      (hhl4OutputPMF maskIIAClock0 (false, true)).toReal ∧
    dist (hhl4OutputPMF maskNoAttack) (hhl4OutputPMF maskIIAClock0) = 1 / 2 := by
  obtain ⟨b00, b10, b01, b11⟩ := hhl4_baseline_probs
  obtain ⟨a00, a10, a01, a11⟩ := hhl4_iia_clock0_probs
  refine ⟨by rw [a01, a11], ?_⟩
  rw [Cslib.Probability.PMF.dist_eq, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, b00, b10, b01, b11, a00, a10, a01, a11]
  norm_num

/-- Exact `(b, ancilla)` output probabilities under IIA on `clock1`:
`P(0, 0) = (4 + √3)/16`, `P(1, 0) = (4 - √3)/16`,
`P(0, 1) = (4 - √3)/16`, `P(1, 1) = (4 + √3)/16` (Section 7.2.2). -/
theorem hhl4_iia_clock1_probs :
    (hhl4OutputPMF maskIIAClock1 (false, false)).toReal = (4 + Real.sqrt 3) / 16 ∧
    (hhl4OutputPMF maskIIAClock1 (true,  false)).toReal = (4 - Real.sqrt 3) / 16 ∧
    (hhl4OutputPMF maskIIAClock1 (false, true)).toReal  = (4 - Real.sqrt 3) / 16 ∧
    (hhl4OutputPMF maskIIAClock1 (true,  true)).toReal  = (4 + Real.sqrt 3) / 16 :=
  hhl4OutputPMF_six_masks maskIIAClock1 false false true false
    (by decide) (by decide) (by decide) (by decide)

/-- IIA on `clock1` yields post-selected ratio `(4 - √3) : (4 + √3)` ($\approx 1 : 2.5274$) and
exact variational distance `1/4` (Section 7.2.2 `main.tex:509`, Table 4). -/
theorem hhl4_iia_clock1_ratio_and_tvd :
    (hhl4OutputPMF maskIIAClock1 (true, true)).toReal /
      (hhl4OutputPMF maskIIAClock1 (false, true)).toReal =
      (19 + 8 * Real.sqrt 3) / 13 ∧
    dist (hhl4OutputPMF maskNoAttack) (hhl4OutputPMF maskIIAClock1) = 1 / 4 := by
  obtain ⟨b00, b10, b01, b11⟩ := hhl4_baseline_probs
  obtain ⟨a00, a10, a01, a11⟩ := hhl4_iia_clock1_probs
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3gt : (1 : ℝ) < Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3, h3sq]
  have h3lt : Real.sqrt 3 < 2 := by nlinarith [Real.sqrt_nonneg 3, h3sq]
  constructor
  · rw [a01, a11]
    have hne : (4 - Real.sqrt 3) / 16 ≠ 0 := by linarith
    rw [div_eq_iff hne]
    nlinarith [h3sq]
  · rw [Cslib.Probability.PMF.dist_eq, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, b00, b10, b01, b11, a00, a10, a01, a11]
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith),
      abs_of_neg (by linarith), abs_of_neg (by linarith)]
    ring

/-- Exact `(b, ancilla)` output probabilities under IIA on both `clock0` and `clock1`:
identical `(b, ancilla)` marginal to IIA on `clock1` (Section 7.2.2, Table 4). -/
theorem hhl4_iia_clock01_probs :
    (hhl4OutputPMF maskIIAClock01 (false, false)).toReal = (4 + Real.sqrt 3) / 16 ∧
    (hhl4OutputPMF maskIIAClock01 (true,  false)).toReal = (4 - Real.sqrt 3) / 16 ∧
    (hhl4OutputPMF maskIIAClock01 (false, true)).toReal  = (4 - Real.sqrt 3) / 16 ∧
    (hhl4OutputPMF maskIIAClock01 (true,  true)).toReal  = (4 + Real.sqrt 3) / 16 :=
  hhl4OutputPMF_six_masks maskIIAClock01 false true true false
    (by decide) (by decide) (by decide) (by decide)

/-- IIA on both `clock0` and `clock1` produces the same `(b, ancilla)` marginal distribution as
IIA on `clock1` alone, hence ratio `(19 + 8√3)/13` and exact variational distance `1/4`
(Section 7.2.2 `main.tex:509`, Table 4). -/
theorem hhl4_iia_clock01_ratio_and_tvd :
    hhl4OutputPMF maskIIAClock01 = hhl4OutputPMF maskIIAClock1 ∧
    dist (hhl4OutputPMF maskNoAttack) (hhl4OutputPMF maskIIAClock01) = 1 / 4 := by
  have heq : hhl4OutputPMF maskIIAClock01 = hhl4OutputPMF maskIIAClock1 := by
    obtain ⟨c00, c10, c01, c11⟩ := hhl4_iia_clock01_probs
    obtain ⟨d00, d10, d01, d11⟩ := hhl4_iia_clock1_probs
    ext ⟨b, a⟩
    have htoReal : (hhl4OutputPMF maskIIAClock01 (b, a)).toReal =
        (hhl4OutputPMF maskIIAClock1 (b, a)).toReal := by
      cases b <;> cases a <;> [rw [c00, d00]; rw [c01, d01]; rw [c10, d10]; rw [c11, d11]]
    exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp htoReal
  refine ⟨heq, ?_⟩
  rw [heq]
  exact hhl4_iia_clock1_ratio_and_tvd.2

/-- Summary of IIA effectiveness (Section 7.3 `main.tex:519`, Table 4):
every tested single-qubit or clock-pair IIA strictly corrupts the HHL output distribution
(`dist ≥ 1/4 > 0`), and attacking `clock1` or `(clock0, clock1)` has strictly smaller variational
distance (`1/4 < 1/2`) than attacking `ancilla`, `clock0`, or `b`. -/
theorem hhl4_iia_effectiveness_summary :
    (∀ mask ∈ ([maskIIAAncilla, maskIIAClock0, maskIIAClock1, maskIIAClock01, maskIIAB] :
        List (Fin 4 → Bool)),
      (1 / 4 : ℝ) ≤ dist (hhl4OutputPMF maskNoAttack) (hhl4OutputPMF mask)) ∧
    dist (hhl4OutputPMF maskNoAttack) (hhl4OutputPMF maskIIAClock1) <
      dist (hhl4OutputPMF maskNoAttack) (hhl4OutputPMF maskIIAAncilla) ∧
    dist (hhl4OutputPMF maskNoAttack) (hhl4OutputPMF maskIIAClock01) <
      dist (hhl4OutputPMF maskNoAttack) (hhl4OutputPMF maskIIAB) := by
  have ha := hhl4_iia_ancilla_ratio_and_tvd.2
  have hc0 := hhl4_iia_clock0_ratio_and_tvd.2
  have hc1 := hhl4_iia_clock1_ratio_and_tvd.2
  have hc01 := hhl4_iia_clock01_ratio_and_tvd.2
  have hb := hhl4_iia_b_ratio_and_tvd.2
  refine ⟨?_, by linarith, by linarith⟩
  intro mask hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl <;> linarith

end Papers.arxiv_2410_08010
