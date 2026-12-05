module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iain Burge, Michel Barbeau, Joaquin
   Garcia-Alfaro, "Quantum CORDIC -- Arcsine on a Budget", arXiv:2411.14434,
   https://arxiv.org/abs/2411.14434. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import Papers.arxiv_2411_14434.Cordic
import CslibFrontier.Computability.Circuit.Quantum.Code
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Circuits for CORDIC Arcsine and Digital-to-Amplitude Conversion (Sections 3, 5, 6)

Constructs the concrete quantum circuits from Burge, Barbeau, and Garcia-Alfaro,
*"Quantum CORDIC -- Arcsine on a Budget"* (`arXiv:2411.14434`), directly on `Cslib.Quantum`
(`Cslib.Quantum.Qubits`, `Cslib.Quantum.Gate`, `Cslib.Quantum.PlacedGate`,
`Cslib.Quantum.Circuit`, `Cslib.Quantum.Gate.controlled`, `Cslib.Quantum.Gate.cnot`,
`Cslib.Quantum.Gate.toffoli`):

1. Single-qubit real rotation gate `R_y(ω) = [[cos ω, -sin ω], [sin ω, cos ω]]` (`main.tex:259,
   495`) and its controlled version `Cslib.Quantum.Gate.controlled (ryGate ω)`.
2. Figure 1 (`\label{fig:encodeBinaryAsAmplitude}`, `main.tex:237-262`): unitary circuit `R`
   encoding a binary `aux` register into the `out` qubit amplitude.
3. Section 5 Step 1 (`main.tex:345-350`): exact 4-gate Toffoli/CNOT circuit computing the
   quadrant-safe rotation direction bit `d_i` from the sign bits of `x`, `y`, and `t - y`.
4. Figure 4 (`\label{fig:encodeDAsAmplitude}`, `main.tex:473-498`): unitary circuit `R'`
   transferring the CORDIC direction-bit register `d` into the amplitude of `out`.
5. Section 3 uncomputation conjugation (`V⁻¹ U V` / `F⁻¹ R F`, `main.tex:187-195, 215-234`)
   and the end-to-end Binary-to-Amplitude approximation theorem (`main.tex:447-468`), proving
   Euclidean state error `≤ 2^{-n}` and output measurement probability error `≤ 2^{-n}`.

## Main definitions

* `Papers.arxiv_2411_14434.ryGate`: single-qubit `R_y(ω)` gate in `Cslib.Quantum.Gate 1`.
* `Papers.arxiv_2411_14434.placeRy`, `placeCtrlRy`: placed `R_y(ω)` and controlled-`R_y(ω)`
  gates on an `n`-qubit register.
* `Papers.arxiv_2411_14434.snocBit`, `basisRotState`: appending the `out` qubit bit and the
  `(m + 1)`-qubit state `|b⟩ ⊗ (cos θ |0⟩ + sin θ |1⟩)`.
* `Papers.arxiv_2411_14434.encodeBinaryCircuit`: Figure 1 circuit `R`.
* `Papers.arxiv_2411_14434.step1SignCircuit`: Section 5 Step 1 four-gate Toffoli/CNOT circuit.
* `Papers.arxiv_2411_14434.encodeDirCircuit`: Figure 4 circuit `R'` for general angle vector
  `μ : Fin m → ℝ`.
* `Papers.arxiv_2411_14434.cordicEncodeDirCircuit`: Figure 4 instantiated with
  `μ_j = arctan(2^{-j})`.

## Main results

* `Papers.arxiv_2411_14434.ryGate_zero`, `ryGate_mul`: group homomorphism laws of `R_y`.
* `Papers.arxiv_2411_14434.eval_step1SignCircuit_ket`: exact quantum basis evaluation of
  Section 5 Step 1.
* `Papers.arxiv_2411_14434.eval_encodeBinaryCircuit_ket`: exact action of Figure 1 (`R`).
* `Papers.arxiv_2411_14434.eval_encodeDirCircuit_ket`: exact action of Figure 4 (`R'`).
* `Papers.arxiv_2411_14434.uncompute_conjugate_sum`: exact uncomputation theorem for
  `F⁻¹ R F` and `V⁻¹ U V` (`main.tex:187-195, 215-234`).
* `Papers.arxiv_2411_14434.cordic_amplitude_encoding_error`,
  `cordic_amplitude_measureProb_error`: end-to-end `≤ 2^{-n}` state-norm and measurement-
  probability accuracy of Quantum CORDIC digital-to-amplitude conversion (`main.tex:447-468`).
-/

public section

namespace Papers.arxiv_2411_14434

open Cslib.Quantum Finset Matrix Real

/-! ### Single-qubit rotation gate `R_y(ω)` and placed gates -/

/-- Single-qubit rotation gate `R_y(ω) = [[cos ω, -sin ω], [sin ω, cos ω]]` as defined in
Figures 1 and 4 (`main.tex:259, 495`), registered as a `Cslib.Quantum.Gate 1`. -/
noncomputable def ryGate (ω : ℝ) : Gate 1 :=
  ⟨Matrix.of fun y x ↦
      if y 0 then
        if x 0 then (Real.cos ω : ℂ) else (Real.sin ω : ℂ)
      else
        if x 0 then -(Real.sin ω : ℂ) else (Real.cos ω : ℂ), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    let eqv : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
    have hsum : (∑ z : Fin 1 → Bool,
        (if y 0 then if z 0 then (Real.cos ω : ℂ) else (Real.sin ω : ℂ)
          else if z 0 then -(Real.sin ω : ℂ) else (Real.cos ω : ℂ)) *
        star (if x 0 then if z 0 then (Real.cos ω : ℂ) else (Real.sin ω : ℂ)
          else if z 0 then -(Real.sin ω : ℂ) else (Real.cos ω : ℂ))) =
        ∑ b : Bool,
          (if y 0 then if b then (Real.cos ω : ℂ) else (Real.sin ω : ℂ)
            else if b then -(Real.sin ω : ℂ) else (Real.cos ω : ℂ)) *
          star (if x 0 then if b then (Real.cos ω : ℂ) else (Real.sin ω : ℂ)
            else if b then -(Real.sin ω : ℂ) else (Real.cos ω : ℂ)) :=
      Fintype.sum_equiv eqv _ _ fun _ ↦ rfl
    have heq : (y = x) ↔ y 0 = x 0 :=
      ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩
    have hpyth : (Real.cos ω : ℂ) * (Real.cos ω : ℂ) +
        (Real.sin ω : ℂ) * (Real.sin ω : ℂ) = 1 := by
      exact_mod_cast (by
        have h := Real.cos_sq_add_sin_sq ω
        linarith [sq (Real.cos ω), sq (Real.sin ω)] :
        Real.cos ω * Real.cos ω + Real.sin ω * Real.sin ω = 1)
    rw [hsum, Fintype.sum_bool, if_congr heq rfl rfl]
    cases y 0 <;> cases x 0 <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
        Complex.star_def, Complex.conj_ofReal, map_neg]
    · linear_combination hpyth
    · ring
    · ring
    · linear_combination hpyth⟩

theorem ryGate_apply (ω : ℝ) (y x : Fin 1 → Bool) :
    (ryGate ω : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 then
        if x 0 then (Real.cos ω : ℂ) else (Real.sin ω : ℂ)
      else
        if x 0 then -(Real.sin ω : ℂ) else (Real.cos ω : ℂ) := by
  simp [ryGate]

theorem ryGate_zero : ryGate 0 = 1 := by
  apply Subtype.ext
  ext y x
  have heq : (y = x) ↔ y 0 = x 0 :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩
  simp only [OneMemClass.coe_one, Matrix.one_apply, ryGate_apply, Real.cos_zero, Real.sin_zero,
    Complex.ofReal_one, Complex.ofReal_zero, neg_zero, if_congr heq rfl rfl]
  cases y 0 <;> cases x 0 <;> simp

theorem ryGate_mul (ω₁ ω₂ : ℝ) : ryGate ω₁ * ryGate ω₂ = ryGate (ω₁ + ω₂) := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, ryGate_apply]
  let eqv : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
  have hsum : (∑ z : Fin 1 → Bool,
      (if y 0 then if z 0 then (Real.cos ω₁ : ℂ) else (Real.sin ω₁ : ℂ)
        else if z 0 then -(Real.sin ω₁ : ℂ) else (Real.cos ω₁ : ℂ)) *
      (if z 0 then if x 0 then (Real.cos ω₂ : ℂ) else (Real.sin ω₂ : ℂ)
        else if x 0 then -(Real.sin ω₂ : ℂ) else (Real.cos ω₂ : ℂ))) =
      ∑ b : Bool,
        (if y 0 then if b then (Real.cos ω₁ : ℂ) else (Real.sin ω₁ : ℂ)
          else if b then -(Real.sin ω₁ : ℂ) else (Real.cos ω₁ : ℂ)) *
        (if b then if x 0 then (Real.cos ω₂ : ℂ) else (Real.sin ω₂ : ℂ)
          else if x 0 then -(Real.sin ω₂ : ℂ) else (Real.cos ω₂ : ℂ)) :=
    Fintype.sum_equiv eqv _ _ fun _ ↦ rfl
  rw [hsum, Fintype.sum_bool]
  cases y 0 <;> cases x 0 <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Real.cos_add, Real.sin_add,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul] <;> ring

/-- Placing `R_y(ω)` on qubit `t` of an `n`-qubit register. -/
noncomputable def placeRy {n : ℕ} (t : Fin n) (ω : ℝ) : PlacedGate n :=
  ⟨1, ryGate ω, ⟨fun _ ↦ t, fun a b _ ↦ Subsingleton.elim a b⟩⟩

/-- Placing controlled-`R_y(ω)` with control `c` and target `t` (`c ≠ t`) on an `n`-qubit
register, reusing `Cslib.Quantum.Gate.controlled`. -/
noncomputable def placeCtrlRy {n : ℕ} (c t : Fin n) (hct : c ≠ t) (ω : ℝ) : PlacedGate n :=
  ⟨2, Gate.controlled (ryGate ω), ⟨fun i ↦ if i = 0 then c else t, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩⟩

/-! ### Register-plus-output basis states and placed gate evaluation -/

/-- Append one output bit `a` to an `m`-bit register string `b`. -/
def snocBit {m : ℕ} (b : Fin m → Bool) (a : Bool) : Fin (m + 1) → Bool :=
  Fin.lastCases a b

@[simp]
theorem snocBit_castSucc {m : ℕ} (b : Fin m → Bool) (a : Bool) (j : Fin m) :
    snocBit b a j.castSucc = b j := by
  simp [snocBit]

@[simp]
theorem snocBit_last {m : ℕ} (b : Fin m → Bool) (a : Bool) :
    snocBit b a (Fin.last m) = a := by
  simp [snocBit]

/-- The `(m + 1)`-qubit state `|b⟩ ⊗ (cos θ |0⟩ + sin θ |1⟩)` where the first `m` qubits hold
basis bit string `b` and the last qubit holds the real-amplitude rotated qubit state. -/
noncomputable def basisRotState {m : ℕ} (b : Fin m → Bool) (θ : ℝ) : Qubits (m + 1) :=
  (Real.cos θ : ℂ) • ket (snocBit b false) + (Real.sin θ : ℂ) • ket (snocBit b true)

theorem basisRotState_zero {m : ℕ} (b : Fin m → Bool) :
    basisRotState b 0 = ket (snocBit b false) := by
  simp [basisRotState]

private theorem snocBit_eq_iff {m : ℕ} (b : Fin m → Bool) (a : Bool) (y : Fin (m + 1) → Bool) :
    y = snocBit b a ↔ (∀ j : Fin m, y j.castSucc = b j) ∧ y (Fin.last m) = a := by
  constructor
  · rintro rfl
    exact ⟨fun j ↦ snocBit_castSucc b a j, snocBit_last b a⟩
  · rintro ⟨h1, h2⟩
    funext i
    refine Fin.lastCases ?_ ?_ i
    · rw [snocBit_last, h2]
    · intro j; rw [snocBit_castSucc, h1 j]

theorem placeRy_eval_basisRotState {m : ℕ} (b : Fin m → Bool) (θ ω : ℝ) :
    (placeRy (Fin.last m) ω).eval (basisRotState b θ) = basisRotState b (θ + ω) := by
  unfold basisRotState
  rw [map_add, map_smul, map_smul]
  ext y
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, placeRy, Function.comp_apply,
    ryGate_apply, ket_apply]
  have hoff : ∀ a : Bool,
      (∀ j : Fin (m + 1), (¬ ∃ _ : Fin 1, Fin.last m = j) → y j = snocBit b a j) ↔
        ∀ j : Fin m, y j.castSucc = b j := by
    intro a
    constructor
    · intro h j
      have hne : ¬ ∃ _ : Fin 1, Fin.last m = j.castSucc := by
        rintro ⟨_, hEq⟩; exact (Fin.castSucc_ne_last j) hEq.symm
      simpa [snocBit_castSucc] using h j.castSucc hne
    · intro h i
      cases i using Fin.lastCases with
      | last => intro hi; exact False.elim (hi ⟨0, rfl⟩)
      | cast j => intro _; simpa [snocBit_castSucc] using h j
  change (Real.cos θ : ℂ) *
      (if ∀ j : Fin (m + 1), (¬ ∃ _ : Fin 1, Fin.last m = j) → y j = snocBit b false j then
        (if y (Fin.last m) then
          if snocBit b false (Fin.last m) then (Real.cos ω : ℂ) else (Real.sin ω : ℂ)
        else
          if snocBit b false (Fin.last m) then -(Real.sin ω : ℂ) else (Real.cos ω : ℂ))
       else 0) +
    (Real.sin θ : ℂ) *
      (if ∀ j : Fin (m + 1), (¬ ∃ _ : Fin 1, Fin.last m = j) → y j = snocBit b true j then
        (if y (Fin.last m) then
          if snocBit b true (Fin.last m) then (Real.cos ω : ℂ) else (Real.sin ω : ℂ)
        else
          if snocBit b true (Fin.last m) then -(Real.sin ω : ℂ) else (Real.cos ω : ℂ))
       else 0) =
    (Real.cos (θ + ω) : ℂ) * (if y = snocBit b false then 1 else 0) +
    (Real.sin (θ + ω) : ℂ) * (if y = snocBit b true then 1 else 0)
  rw [if_congr (hoff false) rfl rfl, if_congr (hoff true) rfl rfl,
    if_congr (snocBit_eq_iff b false y) rfl rfl, if_congr (snocBit_eq_iff b true y) rfl rfl]
  simp only [snocBit_last, Bool.false_eq_true, ↓reduceIte]
  by_cases hb : ∀ j : Fin m, y j.castSucc = b j
  · simp only [hb, implies_true, ↓reduceIte, true_and]
    cases hy : y (Fin.last m) <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Real.cos_add, Real.sin_add,
        Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, mul_one, mul_zero,
        add_zero, zero_add] <;> ring
  · simp [hb]

theorem placeCtrlRy_eval_basisRotState {m : ℕ} (j : Fin m) (b : Fin m → Bool) (θ ω : ℝ) :
    (placeCtrlRy j.castSucc (Fin.last m) (Fin.castSucc_ne_last j) ω).eval (basisRotState b θ) =
      basisRotState b (θ + if b j then ω else 0) := by
  unfold basisRotState
  rw [map_add, map_smul, map_smul]
  ext y
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, placeCtrlRy, Function.comp_apply,
    Gate.controlled_apply, ryGate_apply, ket_apply]
  have hoff : ∀ a : Bool,
      (∀ k : Fin (m + 1),
          (¬ ∃ i : Fin 2, (if i = 0 then j.castSucc else Fin.last m) = k) →
          y k = snocBit b a k) ↔
        ∀ r : Fin m, r ≠ j → y r.castSucc = b r := by
    intro a
    constructor
    · intro h r hr
      have hne : ¬ ∃ i : Fin 2, (if i = 0 then j.castSucc else Fin.last m) = r.castSucc := by
        rintro ⟨i, hi⟩
        fin_cases i
        · simp only [Fin.zero_eta, ↓reduceIte, Fin.castSucc_inj] at hi
          exact hr hi.symm
        · simp at hi
          exact (Fin.castSucc_ne_last r) hi.symm
      simpa [snocBit_castSucc] using h r.castSucc hne
    · intro h k
      cases k using Fin.lastCases with
      | last => intro hk; exact False.elim (hk ⟨1, by simp⟩)
      | cast r =>
        intro hk
        have hr : r ≠ j := by
          intro hEq; subst hEq; exact hk ⟨0, by simp⟩
        simpa [snocBit_castSucc] using h r hr
  change (Real.cos θ : ℂ) *
      (if ∀ k : Fin (m + 1),
          (¬ ∃ i : Fin 2, (if i = 0 then j.castSucc else Fin.last m) = k) →
          y k = snocBit b false k then
        (if y j.castSucc = snocBit b false j.castSucc then
          if snocBit b false j.castSucc then
            if y (Fin.last m) then
              if snocBit b false (Fin.last m) then (Real.cos ω : ℂ) else (Real.sin ω : ℂ)
            else
              if snocBit b false (Fin.last m) then -(Real.sin ω : ℂ) else (Real.cos ω : ℂ)
          else if y (Fin.last m) = snocBit b false (Fin.last m) then 1 else 0
        else 0)
       else 0) +
    (Real.sin θ : ℂ) *
      (if ∀ k : Fin (m + 1),
          (¬ ∃ i : Fin 2, (if i = 0 then j.castSucc else Fin.last m) = k) →
          y k = snocBit b true k then
        (if y j.castSucc = snocBit b true j.castSucc then
          if snocBit b true j.castSucc then
            if y (Fin.last m) then
              if snocBit b true (Fin.last m) then (Real.cos ω : ℂ) else (Real.sin ω : ℂ)
            else
              if snocBit b true (Fin.last m) then -(Real.sin ω : ℂ) else (Real.cos ω : ℂ)
          else if y (Fin.last m) = snocBit b true (Fin.last m) then 1 else 0
        else 0)
       else 0) =
    (Real.cos (θ + if b j then ω else 0) : ℂ) * (if y = snocBit b false then 1 else 0) +
    (Real.sin (θ + if b j then ω else 0) : ℂ) * (if y = snocBit b true then 1 else 0)
  rw [if_congr (hoff false) rfl rfl, if_congr (hoff true) rfl rfl,
    if_congr (snocBit_eq_iff b false y) rfl rfl, if_congr (snocBit_eq_iff b true y) rfl rfl]
  simp only [snocBit_castSucc, snocBit_last, Bool.false_eq_true, ↓reduceIte]
  by_cases hb : ∀ r : Fin m, y r.castSucc = b r
  · simp only [hb, implies_true, ↓reduceIte, true_and]
    cases hval : b j <;> cases hy : y (Fin.last m) <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, add_zero, Real.cos_add,
        Real.sin_add, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, mul_one,
        mul_zero, zero_add] <;> ring
  · have hnot : ¬ ((∀ r : Fin m, r ≠ j → y r.castSucc = b r) ∧ y j.castSucc = b j) := by
      rintro ⟨h1, h2⟩
      apply hb
      intro r
      by_cases hr : r = j
      · subst hr; exact h2
      · exact h1 r hr
    by_cases hsub : ∀ r : Fin m, r ≠ j → y r.castSucc = b r
    · have hne : y j.castSucc ≠ b j := fun h2 ↦ hnot ⟨hsub, h2⟩
      simp [hb, hne]
    · simp [hb, hsub]

/-! ### Section 5 Step 1 four-gate Toffoli/CNOT circuit (`main.tex:345-350`) -/

private def embed3 (a b c : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Fin 3 ↪ Fin 4 :=
  ⟨fun i ↦ match i with | 0 => a | 1 => b | 2 => c, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

private def embed2 (a b : Fin 4) (hab : a ≠ b) : Fin 2 ↪ Fin 4 :=
  ⟨fun i ↦ if i = 0 then a else b, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

/-- **Section 5 Step 1 quantum circuit (`main.tex:345-350`)** on the 4 sign/direction qubits
`(0: s(x), 1: s(y), 2: s(t - y), 3: d_i)`:
1. Toffoli on `(s(x), s(t - y)) -> d_i`
2. Toffoli on `(s(x), s(y)) -> d_i`
3. CNOT on `s(x) -> d_i`
4. CNOT on `s(t - y) -> d_i` -/
noncomputable def step1SignCircuit : Circuit 4 :=
  [ ⟨3, Gate.toffoli, embed3 0 2 3 (by decide) (by decide) (by decide)⟩,
    ⟨3, Gate.toffoli, embed3 0 1 3 (by decide) (by decide) (by decide)⟩,
    ⟨2, Gate.cnot, embed2 0 3 (by decide)⟩,
    ⟨2, Gate.cnot, embed2 2 3 (by decide)⟩ ]

private theorem eval_placed_toffoli (a b c : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (x : Fin 4 → Bool) :
    (PlacedGate.mk 3 Gate.toffoli (embed3 a b c hab hac hbc)).eval (ket x) =
      ket (Function.update x c (x c ^^ (x a && x b))) := by
  exact PlacedGate.eval_ofPerm_ket_of_update
    (σ := Function.Involutive.toPerm
      (fun z : Fin 3 → Bool ↦ Function.update z 2 (z 2 ^^ (z 0 && z 1))) fun z ↦ by
        funext i; fin_cases i <;> simp [Function.update])
    (embed3 a b c hab hac hbc) 2 (fun z ↦ z 2 ^^ (z 0 && z 1)) (fun _ ↦ rfl) x

private theorem eval_placed_cnot (a b : Fin 4) (hab : a ≠ b) (x : Fin 4 → Bool) :
    (PlacedGate.mk 2 Gate.cnot (embed2 a b hab)).eval (ket x) =
      ket (Function.update x b (x b ^^ x a)) := by
  exact PlacedGate.eval_ofPerm_ket_of_update
    (σ := Function.Involutive.toPerm
      (fun z : Fin 2 → Bool ↦ Function.update z 1 (z 1 ^^ z 0)) fun z ↦ by
        funext i; fin_cases i <;> simp [Function.update])
    (embed2 a b hab) 1 (fun z ↦ z 1 ^^ z 0) (fun _ ↦ rfl) x

/-- **Exact quantum basis evaluation of Section 5 Step 1 (`main.tex:345-350`)**:
on computational basis state `|sx, sy, st, d₀⟩`, `step1SignCircuit` XORs `step1Bool sx sy st`
into the direction qubit `d₀` without side effects on `(sx, sy, st)`. -/
theorem eval_step1SignCircuit_ket (sx sy st d0 : Bool) :
    step1SignCircuit.eval (ket ![sx, sy, st, d0]) =
      ket ![sx, sy, st, d0 ^^ step1Bool sx sy st] := by
  simp only [step1SignCircuit, Circuit.eval_cons, Circuit.eval_nil]
  rw [eval_placed_toffoli, eval_placed_toffoli, eval_placed_cnot, eval_placed_cnot]
  congr 1
  funext i
  fin_cases i
  · simp [Function.update]
  · simp [Function.update]
  · simp [Function.update]
  · rw [step1Bool_eq]
    cases sx <;> cases sy <;> cases st <;> cases d0 <;> decide

/-- Running `step1SignCircuit` twice is the identity on computational basis states. -/
theorem step1SignCircuit_involutive_ket (sx sy st d0 : Bool) :
    (step1SignCircuit ++ step1SignCircuit).eval (ket ![sx, sy, st, d0]) =
      ket ![sx, sy, st, d0] := by
  rw [Circuit.eval_append, eval_step1SignCircuit_ket, eval_step1SignCircuit_ket]
  simp

/-! ### Figure 1 circuit `R` (`\label{fig:encodeBinaryAsAmplitude}`, `main.tex:237-262`) -/

/-- **Figure 1 circuit `R`** (`\label{fig:encodeBinaryAsAmplitude}`, `main.tex:237-262`):
for each `j ∈ {0, ..., n - 1}`, applies controlled-`R_y(π / 2^{j+2})` from `aux[j]` to `out`. -/
noncomputable def encodeBinaryCircuit (n : ℕ) : Circuit (n + 1) :=
  List.ofFn fun j : Fin n ↦
    placeCtrlRy j.castSucc (Fin.last n) (Fin.castSucc_ne_last j) (Real.pi / (2 : ℝ) ^ (j.1 + 2))

private theorem eval_list_ctrlRy {m : ℕ} (L : List (Fin m × ℝ)) (b : Fin m → Bool) (θ : ℝ) :
    Circuit.eval (L.map fun p ↦
        placeCtrlRy p.1.castSucc (Fin.last m) (Fin.castSucc_ne_last p.1) p.2)
      (basisRotState b θ) =
      basisRotState b (θ + (L.map fun p ↦ if b p.1 then p.2 else 0).sum) := by
  induction L generalizing θ with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, Circuit.eval_cons, List.sum_cons]
    rw [placeCtrlRy_eval_basisRotState, ih, add_assoc]

/-- **Exact action of Figure 1 circuit `R` (`main.tex:220-262`)**:
maps `|b⟩_aux |0⟩_out` to `|b⟩_aux (cos Θ(b) |0⟩ + sin Θ(b) |1⟩)_out` where
`Θ(b) = ∑_{j=0}^{n-1} b_j · π / 2^{j+2}`. -/
theorem eval_encodeBinaryCircuit_ket (n : ℕ) (b : Fin n → Bool) :
    (encodeBinaryCircuit n).eval (ket (snocBit b false)) =
      basisRotState b (∑ j : Fin n, if b j then Real.pi / (2 : ℝ) ^ (j.1 + 2) else 0) := by
  rw [← basisRotState_zero b]
  have hmap : encodeBinaryCircuit n =
      (List.finRange n |>.map fun j ↦ (j, Real.pi / (2 : ℝ) ^ (j.1 + 2))).map fun p ↦
        placeCtrlRy p.1.castSucc (Fin.last n) (Fin.castSucc_ne_last p.1) p.2 := by
    simp [encodeBinaryCircuit, List.ofFn_eq_map, List.map_map, Function.comp_def]
  rw [hmap, eval_list_ctrlRy, zero_add]
  congr 1
  rw [List.map_map]
  simpa [Function.comp_def] using (Fin.sum_univ_def fun j : Fin n ↦
    if b j then Real.pi / (2 : ℝ) ^ (j.1 + 2) else 0).symm

/-! ### Figure 4 circuit `R'` (`\label{fig:encodeDAsAmplitude}`, `main.tex:473-498`) -/

/-- One wire-`j` gadget of Figure 4 (`main.tex:489`): controlled-`R_y(-2 μ_j)` followed by
unconditional `R_y(μ_j)`, rotating `out` by `(-1)^{d_j} μ_j`. -/
noncomputable def encodeDirStep {m : ℕ} (j : Fin m) (μ : ℝ) : Circuit (m + 1) :=
  [ placeCtrlRy j.castSucc (Fin.last m) (Fin.castSucc_ne_last j) (-2 * μ),
    placeRy (Fin.last m) μ ]

/-- **Figure 4 circuit `R'`** (`\label{fig:encodeDAsAmplitude}`, `main.tex:473-498`):
applies `encodeDirStep j (μ j)` for each `j : Fin m`, followed by `R_y(π / 4)` on `out`. -/
noncomputable def encodeDirCircuit {m : ℕ} (μ : Fin m → ℝ) : Circuit (m + 1) :=
  (List.finRange m).flatMap (fun j ↦ encodeDirStep j (μ j)) ++ [placeRy (Fin.last m) (Real.pi / 4)]

/-- Figure 4 instantiated with the CORDIC angles `μ_j = arctan(2^{-j})` for `j = 0, ..., n`
(`main.tex:442, 495`). -/
noncomputable def cordicEncodeDirCircuit (n : ℕ) : Circuit (n + 2) :=
  encodeDirCircuit (m := n + 1) (fun j ↦ Real.arctan ((2 : ℝ) ^ j.1)⁻¹)

theorem encodeDirCircuit_length {m : ℕ} (μ : Fin m → ℝ) :
    (encodeDirCircuit μ).length = 2 * m + 1 := by
  unfold encodeDirCircuit encodeDirStep
  rw [List.length_append, List.length_singleton, List.length_flatMap]
  have hconst : (List.finRange m).map (fun j ↦
      ([placeCtrlRy j.castSucc (Fin.last m) (Fin.castSucc_ne_last j) (-2 * μ j),
        placeRy (Fin.last m) (μ j)] : Circuit (m + 1)).length) = List.replicate m 2 := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp
  rw [hconst, List.sum_replicate, smul_eq_mul, mul_comm]

/-- Gate count of Figure 4's CORDIC amplitude-encoding circuit `cordicEncodeDirCircuit n`:
`2 n + 3` gates on `n + 2` qubits. -/
theorem cordicEncodeDirCircuit_length (n : ℕ) :
    (cordicEncodeDirCircuit n).length = 2 * n + 3 := by
  unfold cordicEncodeDirCircuit
  rw [encodeDirCircuit_length]
  omega

private theorem eval_encodeDirStep {m : ℕ} (j : Fin m) (μ : ℝ) (d : Fin m → Bool) (θ : ℝ) :
    (encodeDirStep j μ).eval (basisRotState d θ) =
      basisRotState d (θ + (if d j then (-1 : ℝ) else 1) * μ) := by
  simp only [encodeDirStep, Circuit.eval_cons, Circuit.eval_nil]
  rw [placeCtrlRy_eval_basisRotState, placeRy_eval_basisRotState]
  congr 1
  cases d j
  · simp
  · simp; ring

private theorem eval_flatMap_encodeDirStep {m : ℕ} (μ : Fin m → ℝ) (L : List (Fin m))
    (d : Fin m → Bool) (θ : ℝ) :
    Circuit.eval (L.flatMap fun j ↦ encodeDirStep j (μ j)) (basisRotState d θ) =
      basisRotState d (θ + (L.map fun j ↦ (if d j then (-1 : ℝ) else 1) * μ j).sum) := by
  induction L generalizing θ with
  | nil => simp
  | cons j L ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
    rw [Circuit.eval_append, eval_encodeDirStep, ih, add_assoc]

/-- **Exact action of Figure 4 circuit `R'` (`main.tex:447-454, 473-498`)**:
maps `|d⟩_d |0⟩_out` to
`|d⟩_d (cos(π/4 + ∑_j (-1)^{d_j} μ_j) |0⟩ + sin(π/4 + ∑_j (-1)^{d_j} μ_j) |1⟩)_out`. -/
theorem eval_encodeDirCircuit_ket {m : ℕ} (μ : Fin m → ℝ) (d : Fin m → Bool) :
    (encodeDirCircuit μ).eval (ket (snocBit d false)) =
      basisRotState d (Real.pi / 4 + ∑ j : Fin m, (if d j then (-1 : ℝ) else 1) * μ j) := by
  rw [← basisRotState_zero d]
  unfold encodeDirCircuit
  rw [Circuit.eval_append, eval_flatMap_encodeDirStep, zero_add]
  simp only [Circuit.eval_cons, Circuit.eval_nil]
  rw [placeRy_eval_basisRotState]
  congr 1
  rw [add_comm]
  rfl

/-! ### Uncomputation conjugation (`V⁻¹ U V` and `F⁻¹ R F`, Section 3 `main.tex:187-235`) -/

/-- **Uncomputation conjugation theorem (`main.tex:187-195, 215-234`)**:
given a reversible computation `F` mapping `|k, 0, b⟩ ↦ |k, a_k, b⟩` for `b ∈ {0, 1}` and a
controlled rotation `R` mapping `|k, a_k, 0⟩ ↦ c_k |k, a_k, 0⟩ + s_k |k, a_k, 1⟩`, the
conjugated unitary `F⁻¹ ∘ R ∘ F` transforms any superposition `∑_k α_k |k, 0, 0⟩` into
`∑_k α_k (c_k |k, 0, 0⟩ + s_k |k, 0, 1⟩)`, cleanly uncomputing the auxiliary register. -/
theorem uncompute_conjugate_sum {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (F R : E ≃ₗᵢ[ℂ] E) (basis0 basis1 aux0 aux1 : ι → E) (α c s : ι → ℂ)
    (hF0 : ∀ k, F (basis0 k) = aux0 k)
    (hF1 : ∀ k, F (basis1 k) = aux1 k)
    (hR : ∀ k, R (aux0 k) = c k • aux0 k + s k • aux1 k) :
    F.symm (R (F (∑ k : ι, α k • basis0 k))) =
      ∑ k : ι, α k • (c k • basis0 k + s k • basis1 k) := by
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, map_smul, map_smul, hF0 k, hR k, map_add, map_smul, map_smul,
    ← hF0 k, ← hF1 k, F.symm_apply_apply, F.symm_apply_apply]

/-! ### End-to-end Quantum CORDIC Digital-to-Amplitude Accuracy (`main.tex:447-468`) -/

/-- Euclidean distance between two rotated output states with the same control basis `d`:
`‖basisRotState d θ₁ - basisRotState d θ₂‖ ≤ |θ₁ - θ₂|`. -/
theorem norm_basisRotState_sub_le {m : ℕ} (d : Fin m → Bool) (θ₁ θ₂ : ℝ) :
    ‖basisRotState d θ₁ - basisRotState d θ₂‖ ≤ |θ₁ - θ₂| := by
  have hneq : snocBit d false ≠ snocBit d true := by
    intro h
    have := congrFun h (Fin.last m)
    simp [snocBit_last] at this
  have hsq : ‖basisRotState d θ₁ - basisRotState d θ₂‖ ^ 2 =
      (Real.cos θ₁ - Real.cos θ₂) ^ 2 + (Real.sin θ₁ - Real.sin θ₂) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcoeff : ∀ y : Fin (m + 1) → Bool,
        ‖(basisRotState d θ₁ - basisRotState d θ₂).ofLp y‖ ^ 2 =
          if y = snocBit d false then (Real.cos θ₁ - Real.cos θ₂) ^ 2
          else if y = snocBit d true then (Real.sin θ₁ - Real.sin θ₂) ^ 2
          else 0 := by
      intro y
      simp only [basisRotState, WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ket_apply]
      by_cases h0 : y = snocBit d false
      · subst h0
        simp only [↓reduceIte, hneq, mul_one, mul_zero, add_zero]
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      · by_cases h1 : y = snocBit d true
        · subst h1
          simp only [h0, ↓reduceIte, mul_one, mul_zero, zero_add]
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        · simp [h0, h1]
    simp_rw [hcoeff]
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun y : Fin (m + 1) → Bool ↦
        if y = snocBit d false then (Real.cos θ₁ - Real.cos θ₂) ^ 2
        else if y = snocBit d true then (Real.sin θ₁ - Real.sin θ₂) ^ 2 else 0)
      (Finset.mem_univ (snocBit d false))
    rw [← hsplit, ite_eq_left rfl]
    congr 1
    have herase : ∑ x ∈ Finset.univ.erase (snocBit d false),
        (if x = snocBit d false then (Real.cos θ₁ - Real.cos θ₂) ^ 2
         else if x = snocBit d true then (Real.sin θ₁ - Real.sin θ₂) ^ 2 else 0) =
        ∑ x ∈ Finset.univ.erase (snocBit d false),
          (if x = snocBit d true then (Real.sin θ₁ - Real.sin θ₂) ^ 2 else 0) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [ite_eq_right (Finset.mem_erase.mp hx).1]
    rw [herase, Finset.sum_ite_eq']
    simp [hneq.symm]
  have htrig : (Real.cos θ₁ - Real.cos θ₂) ^ 2 + (Real.sin θ₁ - Real.sin θ₂) ^ 2 =
      4 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
    have h1 : (Real.cos θ₁ - Real.cos θ₂) ^ 2 + (Real.sin θ₁ - Real.sin θ₂) ^ 2 =
        2 - 2 * Real.cos (θ₁ - θ₂) := by
      rw [Real.cos_sub]
      linear_combination Real.cos_sq_add_sin_sq θ₁ + Real.cos_sq_add_sin_sq θ₂
    have h2 : Real.cos (θ₁ - θ₂) = 1 - 2 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
      have hdouble : θ₁ - θ₂ = 2 * ((θ₁ - θ₂) / 2) := by ring
      conv_lhs => rw [hdouble, Real.cos_two_mul']
      linear_combination Real.cos_sq_add_sin_sq ((θ₁ - θ₂) / 2)
    linarith
  have hsin_le : |Real.sin ((θ₁ - θ₂) / 2)| ≤ |(θ₁ - θ₂) / 2| :=
    Real.abs_sin_le_abs
  have hsq_le : ‖basisRotState d θ₁ - basisRotState d θ₂‖ ^ 2 ≤ |θ₁ - θ₂| ^ 2 := by
    rw [hsq, htrig]
    have h1 : Real.sin ((θ₁ - θ₂) / 2) ^ 2 ≤ ((θ₁ - θ₂) / 2) ^ 2 := by
      rw [← sq_abs (Real.sin _), ← sq_abs ((θ₁ - θ₂) / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
    have h2 : 4 * ((θ₁ - θ₂) / 2) ^ 2 = |θ₁ - θ₂| ^ 2 := by
      rw [sq_abs]; ring
    linarith
  nlinarith [norm_nonneg (basisRotState d θ₁ - basisRotState d θ₂), abs_nonneg (θ₁ - θ₂)]

/-- Ideal target digital-to-amplitude state `|d⟩ ⊗ (√(1 - h) |0⟩ + √h |1⟩)` (`main.tex:464-465`). -/
noncomputable def idealAmpState {m : ℕ} (d : Fin m → Bool) (h : ℝ) : Qubits (m + 1) :=
  (√(1 - h) : ℂ) • ket (snocBit d false) + (√h : ℂ) • ket (snocBit d true)

/-- **End-to-End Quantum CORDIC Digital-to-Amplitude Accuracy Theorem (`main.tex:447-468`)**:
for any `h ∈ [0, 1]` and precision `n : ℕ`, let `h' = 2 h - 1` and let
`d : Fin (n + 1) → Bool` be the CORDIC direction bits `cordicDirBitFromZero h'`.
Running Figure 4's circuit `cordicEncodeDirCircuit n` on `|d⟩_d |0⟩_out` produces a state
within Euclidean distance `≤ 2^{-n}` of the ideal digital-to-amplitude state
`|d⟩_d (√(1 - h) |0⟩ + √h |1⟩)_out`. -/
theorem cordic_amplitude_encoding_error {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (n : ℕ) :
    let d : Fin (n + 1) → Bool := fun j ↦ cordicDirBitFromZero (2 * h - 1) j.1
    ‖(cordicEncodeDirCircuit n).eval (ket (snocBit d false)) - idealAmpState d h‖ ≤
      ((2 : ℝ) ^ n)⁻¹ := by
  intro d
  unfold cordicEncodeDirCircuit
  rw [eval_encodeDirCircuit_ket]
  have hideal : idealAmpState d h =
      basisRotState d (Real.pi / 4 + Real.arcsin (2 * h - 1) / 2) := by
    unfold idealAmpState basisRotState
    obtain ⟨hc, hs⟩ := cos_sin_pi_div_four_add_half_arcsin hh0 hh1
    rw [hc, hs]
  rw [hideal]
  calc
    ‖basisRotState d
          (Real.pi / 4 + ∑ j : Fin (n + 1), (if d j then (-1 : ℝ) else 1) *
            Real.arctan ((2 : ℝ) ^ j.1)⁻¹) -
        basisRotState d (Real.pi / 4 + Real.arcsin (2 * h - 1) / 2)‖
        ≤ |(Real.pi / 4 + ∑ j : Fin (n + 1), (if d j then (-1 : ℝ) else 1) *
              Real.arctan ((2 : ℝ) ^ j.1)⁻¹) -
            (Real.pi / 4 + Real.arcsin (2 * h - 1) / 2)| :=
          norm_basisRotState_sub_le d _ _
    _ = |Real.arcsin (2 * h - 1) / 2 -
          ∑ j ∈ range (n + 1), (if cordicDirBitFromZero (2 * h - 1) j then (-1 : ℝ) else 1) *
            Real.arctan ((2 : ℝ) ^ j)⁻¹| := by
          rw [add_sub_add_left_eq_sub, abs_sub_comm]
          dsimp only [d]
          rw [Fin.sum_univ_eq_sum_range (fun j ↦
            (if cordicDirBitFromZero (2 * h - 1) j then (-1 : ℝ) else 1) *
              Real.arctan ((2 : ℝ) ^ j)⁻¹)]
    _ ≤ ((2 : ℝ) ^ n)⁻¹ :=
          cordic_half_arcsin_approx_from_zero (2 * h - 1) n

/-- **Measurement-probability accuracy of Quantum CORDIC digital-to-amplitude conversion**:
measuring `out = true` on the state produced by `cordicEncodeDirCircuit n` from `|d⟩_d |0⟩_out`
yields probability within `2^{-n}` of `h`. -/
theorem cordic_amplitude_measureProb_error {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (n : ℕ) :
    let d : Fin (n + 1) → Bool := fun j ↦ cordicDirBitFromZero (2 * h - 1) j.1
    let ψ := (cordicEncodeDirCircuit n).eval (ket (snocBit d false))
    |measureProb ψ {snocBit d true} - h| ≤ ((2 : ℝ) ^ n)⁻¹ := by
  intro d ψ
  have hψ : ψ = basisRotState d
      (Real.pi / 4 + ∑ j : Fin (n + 1), (if d j then (-1 : ℝ) else 1) *
        Real.arctan ((2 : ℝ) ^ j.1)⁻¹) := by
    simp only [ψ, cordicEncodeDirCircuit]
    exact eval_encodeDirCircuit_ket _ d
  set θ₁ := Real.pi / 4 + ∑ j : Fin (n + 1), (if d j then (-1 : ℝ) else 1) *
      Real.arctan ((2 : ℝ) ^ j.1)⁻¹
  set θ₂ := Real.pi / 4 + Real.arcsin (2 * h - 1) / 2
  have hneq : snocBit d true ≠ snocBit d false := by
    intro heq
    have := congrFun heq (Fin.last (n + 1))
    simp [snocBit_last] at this
  have hprob : measureProb ψ {snocBit d true} = Real.sin θ₁ ^ 2 := by
    rw [hψ, measureProb, Finset.sum_singleton]
    simp only [basisRotState, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, ket_apply, hneq, ↓reduceIte, mul_zero, zero_add, mul_one, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  have hh_eq : h = Real.sin θ₂ ^ 2 := by
    obtain ⟨_, hs⟩ := cos_sin_pi_div_four_add_half_arcsin hh0 hh1
    rw [hs, Real.sq_sqrt hh0]
  rw [hprob, hh_eq]
  have hsin_diff : Real.sin θ₁ ^ 2 - Real.sin θ₂ ^ 2 =
      Real.sin (θ₁ - θ₂) * Real.sin (θ₁ + θ₂) := by
    rw [Real.sin_add θ₁ θ₂, Real.sin_sub θ₁ θ₂]
    linear_combination Real.sin θ₂ ^ 2 * Real.cos_sq_add_sin_sq θ₁ -
      Real.sin θ₁ ^ 2 * Real.cos_sq_add_sin_sq θ₂
  rw [hsin_diff, abs_mul]
  calc
    |Real.sin (θ₁ - θ₂)| * |Real.sin (θ₁ + θ₂)|
        ≤ |θ₁ - θ₂| * 1 :=
          mul_le_mul Real.abs_sin_le_abs (Real.abs_sin_le_one _) (abs_nonneg _) (abs_nonneg _)
    _ = |θ₁ - θ₂| := mul_one _
    _ = |Real.arcsin (2 * h - 1) / 2 -
          ∑ j ∈ range (n + 1), (if cordicDirBitFromZero (2 * h - 1) j then (-1 : ℝ) else 1) *
            Real.arctan ((2 : ℝ) ^ j)⁻¹| := by
          simp only [θ₁, θ₂]
          rw [add_sub_add_left_eq_sub, abs_sub_comm]
          dsimp only [d]
          rw [Fin.sum_univ_eq_sum_range (fun j ↦
            (if cordicDirBitFromZero (2 * h - 1) j then (-1 : ℝ) else 1) *
              Real.arctan ((2 : ℝ) ^ j)⁻¹)]
    _ ≤ ((2 : ℝ) ^ n)⁻¹ :=
          cordic_half_arcsin_approx_from_zero (2 * h - 1) n

/-- **Superposition Digital-to-Amplitude Accuracy (`main.tex:456-467`)**:
applying `cordicEncodeDirCircuit n` to any superposition `∑ k, α k • |d_k⟩_d |0⟩_out` where
`d_k` holds the CORDIC direction bits of `2 h_k - 1` (`h_k ∈ [0, 1]`) produces a state within
Euclidean distance `(∑ k, ‖α k‖) · 2^{-n}` of `∑ k, α k • |d_k⟩_d (√(1 - h_k)|0⟩ + √h_k|1⟩)`. -/
theorem cordic_amplitude_encoding_superposition_l1_error {ι : Type*} [Fintype ι]
    (α : ι → ℂ) (h : ι → ℝ) (hh : ∀ k, 0 ≤ h k ∧ h k ≤ 1) (n : ℕ) :
    let d : ι → Fin (n + 1) → Bool := fun k j ↦ cordicDirBitFromZero (2 * h k - 1) j.1
    ‖(cordicEncodeDirCircuit n).eval (∑ k : ι, α k • ket (snocBit (d k) false)) -
        ∑ k : ι, α k • idealAmpState (d k) (h k)‖ ≤
      (∑ k : ι, ‖α k‖) * ((2 : ℝ) ^ n)⁻¹ := by
  intro d
  rw [map_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ k : ι,
      (cordicEncodeDirCircuit n).eval (α k • ket (snocBit (d k) false)) -
          α k • idealAmpState (d k) (h k) =
        α k • ((cordicEncodeDirCircuit n).eval (ket (snocBit (d k) false)) -
          idealAmpState (d k) (h k)) := fun k ↦ by
    rw [map_smul, ← smul_sub]
  simp_rw [hterm]
  calc
    ‖∑ k : ι, α k • ((cordicEncodeDirCircuit n).eval (ket (snocBit (d k) false)) -
          idealAmpState (d k) (h k))‖
        ≤ ∑ k : ι, ‖α k • ((cordicEncodeDirCircuit n).eval (ket (snocBit (d k) false)) -
            idealAmpState (d k) (h k))‖ := norm_sum_le _ _
    _ = ∑ k : ι, ‖α k‖ * ‖(cordicEncodeDirCircuit n).eval (ket (snocBit (d k) false)) -
            idealAmpState (d k) (h k)‖ := by
          refine Finset.sum_congr rfl fun k _ ↦ norm_smul _ _
    _ ≤ ∑ k : ι, ‖α k‖ * ((2 : ℝ) ^ n)⁻¹ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (cordic_amplitude_encoding_error (hh k).1 (hh k).2 n) (norm_nonneg _)
    _ = (∑ k : ι, ‖α k‖) * ((2 : ℝ) ^ n)⁻¹ := (Finset.sum_mul _ _ _).symm

/-- **Normalized Superposition Accuracy (`main.tex:456-467`)**:
when the CORDIC bit strings `d_k` are pairwise distinct and `∑ k, ‖α k‖^2 ≤ 1`, the error
vectors for distinct `k` are mutually orthogonal, giving Euclidean error `≤ 2^{-n}` independent
of the superposition size. -/
theorem cordic_amplitude_encoding_superposition_error {ι : Type*} [Fintype ι]
    (α : ι → ℂ) (h : ι → ℝ) (hh : ∀ k, 0 ≤ h k ∧ h k ≤ 1) (n : ℕ)
    (hnorm : ∑ k : ι, ‖α k‖ ^ 2 ≤ 1)
    (hinj : Function.Injective
      (fun (k : ι) (j : Fin (n + 1)) ↦ cordicDirBitFromZero (2 * h k - 1) j.1)) :
    let d : ι → Fin (n + 1) → Bool := fun k j ↦ cordicDirBitFromZero (2 * h k - 1) j.1
    ‖(cordicEncodeDirCircuit n).eval (∑ k : ι, α k • ket (snocBit (d k) false)) -
        ∑ k : ι, α k • idealAmpState (d k) (h k)‖ ≤
      ((2 : ℝ) ^ n)⁻¹ := by
  classical
  intro d
  set err : ι → Qubits (n + 2) := fun k ↦
    (cordicEncodeDirCircuit n).eval (ket (snocBit (d k) false)) - idealAmpState (d k) (h k)
  have hdiff : (cordicEncodeDirCircuit n).eval (∑ k : ι, α k • ket (snocBit (d k) false)) -
      ∑ k : ι, α k • idealAmpState (d k) (h k) = ∑ k : ι, α k • err k := by
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, ← smul_sub]
  rw [hdiff]
  have hsupp : ∀ (k : ι) (y : Fin (n + 2) → Bool),
      (∀ j : Fin (n + 1), y j.castSucc = d k j) ∨ (err k).ofLp y = 0 := by
    intro k y
    by_cases hy : ∀ j : Fin (n + 1), y j.castSucc = d k j
    · exact Or.inl hy
    · refine Or.inr ?_
      have heval : (cordicEncodeDirCircuit n).eval (ket (snocBit (d k) false)) =
          basisRotState (d k) (Real.pi / 4 + ∑ j : Fin (n + 1),
            (if d k j then (-1 : ℝ) else 1) * Real.arctan ((2 : ℝ) ^ j.1)⁻¹) :=
        eval_encodeDirCircuit_ket _ (d k)
      have hne0 : y ≠ snocBit (d k) false := fun hEq ↦ hy fun j ↦ by rw [hEq, snocBit_castSucc]
      have hne1 : y ≠ snocBit (d k) true := fun hEq ↦ hy fun j ↦ by rw [hEq, snocBit_castSucc]
      simp [err, heval, basisRotState, idealAmpState, hne0, hne1]
  have hsq : ‖∑ k : ι, α k • err k‖ ^ 2 = ∑ k : ι, ‖α k‖ ^ 2 * ‖err k‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ y : Fin (n + 2) → Bool,
        ‖(∑ k : ι, α k • err k).ofLp y‖ ^ 2 = ∑ k : ι, ‖α k‖ ^ 2 * ‖(err k).ofLp y‖ ^ 2 := by
      intro y
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      by_cases hex : ∃ k₀ : ι, ∀ j : Fin (n + 1), y j.castSucc = d k₀ j
      · obtain ⟨k₀, hk₀⟩ := hex
        have hzero : ∀ k : ι, k ≠ k₀ → (err k).ofLp y = 0 := by
          intro k hne
          rcases hsupp k y with hsame | hz
          · exfalso
            apply hne
            apply hinj
            funext j
            exact (hsame j).symm.trans (hk₀ j)
          · exact hz
        rw [Finset.sum_eq_single k₀
            (fun k _ hne ↦ by simp [hzero k hne])
            (fun h ↦ False.elim (h (Finset.mem_univ k₀)))]
        rw [Finset.sum_eq_single k₀
            (fun k _ hne ↦ by simp [hzero k hne])
            (fun h ↦ False.elim (h (Finset.mem_univ k₀)))]
        simp [mul_pow]
      · have hall : ∀ k : ι, (err k).ofLp y = 0 := by
          intro k
          rcases hsupp k y with hsame | hz
          · exact False.elim (hex ⟨k, hsame⟩)
          · exact hz
        simp [hall]
    simp_rw [hcoord]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
  have hbound : ‖∑ k : ι, α k • err k‖ ^ 2 ≤ (((2 : ℝ) ^ n)⁻¹) ^ 2 := by
    rw [hsq]
    calc
      ∑ k : ι, ‖α k‖ ^ 2 * ‖err k‖ ^ 2
          ≤ ∑ k : ι, ‖α k‖ ^ 2 * (((2 : ℝ) ^ n)⁻¹) ^ 2 := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _)
                (cordic_amplitude_encoding_error (hh k).1 (hh k).2 n) 2)
              (sq_nonneg _)
      _ = (∑ k : ι, ‖α k‖ ^ 2) * (((2 : ℝ) ^ n)⁻¹) ^ 2 := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (((2 : ℝ) ^ n)⁻¹) ^ 2 := by gcongr
      _ = (((2 : ℝ) ^ n)⁻¹) ^ 2 := one_mul _
  nlinarith [norm_nonneg (∑ k : ι, α k • err k), (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹)]

/-- Non-vacuity witness for Quantum CORDIC amplitude encoding at `h = 3 / 4`, `n = 6`. -/
theorem cordic_amplitude_encoding_nonvacuity :
    ∃ (h : ℝ) (n : ℕ), 0 < h ∧ h < 1 ∧ 0 < n ∧
      let d : Fin (n + 1) → Bool := fun j ↦ cordicDirBitFromZero (2 * h - 1) j.1
      ‖(cordicEncodeDirCircuit n).eval (ket (snocBit d false)) - idealAmpState d h‖ ≤
        ((2 : ℝ) ^ n)⁻¹ :=
  ⟨3 / 4, 6, by norm_num, by norm_num, by omega,
    cordic_amplitude_encoding_error (by norm_num) (by norm_num) 6⟩

end Papers.arxiv_2411_14434

end
