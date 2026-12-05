module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Guseynov, Nana Liu, "Efficient
   explicit circuit for quantum state preparation of piecewise continuous functions",
   arXiv:2411.01131, https://arxiv.org/abs/2411.01131, DOI: https://doi.org/10.1103/plc3-2jyx.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01131.Defs
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary Gate Synthesis, Controlled Gates, Toffoli, and Multiplexers

Explicit decompositions over `elementaryGateSet` (arbitrary single-qubit unitaries and CNOT)
for `arXiv:2411.01131`:

- Basis-state action of placed elementary gates (`eval_placeNot_ket`, `eval_placeRotZ_ket`,
  `eval_placeRotY_ket`, `eval_placeHadamard_ket`, `eval_placePhaseS_ket`, `eval_placePauliZ_ket`).
- Single-qubit `ZYZ` Euler decomposition (`exists_zyz_decomp`, Nielsen & Chuang Theorem 4.1).
- Controlled `R_y` (`2` single-qubit gates, `2` CNOTs) and controlled arbitrary single-qubit
  unitaries (`4` single-qubit gates, `2` CNOTs; `main.tex:521`, `579`).
- Generalized Toffoli `C_X^{b₀, b₁}` (and Fig. 7 OR gate) in `8` single-qubit gates and `6`
  CNOTs (`genToffoliCircuit`, `main.tex:335`, `691`).
- Generic single-qubit-controlled circuit functor `controlCircuit` (`0` extra ancillas,
  `4 g₁ + 8 g₂` single-qubit gates and `2 g₁ + 6 g₂` CNOTs).
- Uniformly controlled `R_z` and `R_y` multiplexers (`multiplexedRzCircuit`,
  `multiplexedRyCircuit`, `0` ancillas).
-/

public section

namespace Papers.arxiv_2411_01131

open Cslib.Quantum Matrix Finset Complex
open scoped Real

/-! ### Placed-gate evaluation on computational basis states -/

/-- Action of a diagonal single-qubit gate `U` on wire `w` on a basis state `|x⟩`. -/
theorem eval_placeOne_diag_ket {N : ℕ} (U : Gate 1) (w : Fin N) (d : Bool → ℂ)
    (hU : ∀ y x : Fin 1 → Bool,
      (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x = if y 0 = x 0 then d (x 0) else 0)
    (x : Fin N → Bool) :
    (placeOne U w).eval (ket x) = d (x w) • ket x := by
  rw [eval_placeOne_ket, hU, hU]
  cases hxw : x w <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, zero_smul, zero_add,
      add_zero] <;>
    rw [← hxw, Function.update_eq_self]

private theorem gateNot_apply (y x : Fin 1 → Bool) :
    (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x = if y 0 = !x 0 then 1 else 0 := by
  simp only [Gate.not, Gate.ofInvolutive, Gate.ofPerm_apply]
  change (if y = fun _ ↦ !x 0 then 1 else 0) = if y 0 = !x 0 then 1 else 0
  exact if_congr
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i]; exact h⟩ rfl rfl

theorem eval_placeNot_ket {N : ℕ} (w : Fin N) (x : Fin N → Bool) :
    (placeOne Gate.not w).eval (ket x) = ket (Function.update x w (!x w)) := by
  rw [eval_placeOne_ket, gateNot_apply, gateNot_apply]
  cases hxw : x w <;> simp

theorem eval_placeRotZ_ket {N : ℕ} (θ : ℝ) (w : Fin N) (x : Fin N → Bool) :
    (placeOne (rotZ θ) w).eval (ket x) =
      (if x w then Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
      else Complex.exp (Complex.I * ((-(θ / 2) : ℝ) : ℂ))) • ket x :=
  eval_placeOne_diag_ket (rotZ θ) w
    (fun b ↦ if b then Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
      else Complex.exp (Complex.I * ((-(θ / 2) : ℝ) : ℂ)))
    (fun y z ↦ rotZ_apply θ y z) x

theorem eval_placePhaseT_ket {N : ℕ} (w : Fin N) (x : Fin N → Bool) :
    (placeOne Gate.phaseT w).eval (ket x) =
      (if x w then Complex.exp (Complex.I * (π / 4)) else 1) • ket x :=
  eval_placeOne_diag_ket Gate.phaseT w
    (fun b ↦ if b then Complex.exp (Complex.I * (π / 4)) else 1)
    (fun y z ↦ Gate.phaseT_apply y z) x

theorem eval_placePhaseS_ket {N : ℕ} (w : Fin N) (x : Fin N → Bool) :
    (placeOne phaseS w).eval (ket x) =
      (if x w then Complex.I else 1) • ket x :=
  eval_placeOne_diag_ket phaseS w (fun b ↦ if b then Complex.I else 1)
    (fun y z ↦ phaseS_apply y z) x

theorem eval_placePauliZ_ket {N : ℕ} (w : Fin N) (x : Fin N → Bool) :
    (placeOne Gate.pauliZ w).eval (ket x) =
      (if x w then (-1 : ℂ) else 1) • ket x :=
  eval_placeOne_diag_ket Gate.pauliZ w (fun b ↦ if b then (-1 : ℂ) else 1)
    (fun y z ↦ by
      rw [Gate.pauliZ_apply]
      by_cases h : y 0 = z 0
      · simp [h]
      · simp [h]) x

theorem eval_placeHadamard_ket {N : ℕ} (w : Fin N) (x : Fin N → Bool) :
    (placeOne Gate.hadamard w).eval (ket x) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket (Function.update x w false) +
        ((if x w then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) •
          ket (Function.update x w true) := by
  rw [eval_placeOne_ket, Gate.hadamard_apply, Gate.hadamard_apply]
  cases x w <;> simp

theorem eval_placeRotY_ket {N : ℕ} (θ : ℝ) (w : Fin N) (x : Fin N → Bool) :
    (placeOne (rotY θ) w).eval (ket x) =
      (if x w then -(Real.sin (θ / 2) : ℂ) else (Real.cos (θ / 2) : ℂ)) •
          ket (Function.update x w false) +
        (if x w then (Real.cos (θ / 2) : ℂ) else (Real.sin (θ / 2) : ℂ)) •
          ket (Function.update x w true) := by
  rw [eval_placeOne_ket, rotY_apply, rotY_apply]
  cases x w <;> simp

/-! ### Single-qubit algebra and `ZYZ` Euler decomposition -/

/-- Global phase gate `e^{i α} I` on 1 qubit. -/
noncomputable def globalPhase (α : ℝ) : Gate 1 :=
  ⟨Matrix.diagonal fun _ ↦ Complex.exp (Complex.I * (α : ℂ)), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single y]
    · by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte, RCLike.star_def]
        rw [← Complex.exp_conj, ← Complex.exp_add]
        have h0 : Complex.I * (α : ℂ) + (starRingEnd ℂ) (Complex.I * (α : ℂ)) = 0 := by
          simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
        rw [h0, Complex.exp_zero]
      · simp [Ne.symm hyx, hyx]
    · intro z _ hz; simp [hz.symm]
    · intro h; exact absurd (Finset.mem_univ _) h⟩

/-- Phase gate `diag(1, e^{i α})` (if `b = true`) or `diag(e^{i α}, 1)` (if `b = false`). -/
noncomputable def ctrlPhaseGate (b : Bool) (α : ℝ) : Gate 1 :=
  ⟨Matrix.diagonal fun z ↦ if z 0 = b then Complex.exp (Complex.I * (α : ℂ)) else 1, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single y]
    · by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte, RCLike.star_def]
        split_ifs
        · rw [← Complex.exp_conj, ← Complex.exp_add]
          have h0 : Complex.I * (α : ℂ) + (starRingEnd ℂ) (Complex.I * (α : ℂ)) = 0 := by
            simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
          rw [h0, Complex.exp_zero]
        · simp
      · simp [Ne.symm hyx, hyx]
    · intro z _ hz; simp [hz.symm]
    · intro h; exact absurd (Finset.mem_univ _) h⟩

private theorem sum_fin1_bool {α : Type*} [AddCommMonoid α] (f : (Fin 1 → Bool) → α) :
    ∑ z : Fin 1 → Bool, f z = f (fun _ ↦ false) + f (fun _ ↦ true) := by
  have h := Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) f (fun b ↦ f (fun _ ↦ b)) fun z ↦ by
    congr 1; ext i; rw [Fin.eq_zero i]; rfl
  rw [h, Fintype.sum_bool, add_comm]

theorem rotZ_mul_rotZ (α β : ℝ) : rotZ α * rotZ β = rotZ (α + β) := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, sum_fin1_bool, rotZ_apply]
  cases y 0 <;> cases x 0 <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, mul_zero, zero_mul, add_zero,
      zero_add]
  · rw [← Complex.exp_add]; congr 1; push_cast; ring
  · rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem rotZ_zero : rotZ 0 = 1 := by
  apply Subtype.ext
  ext y x
  simp only [rotZ_apply, OneMemClass.coe_one, Matrix.one_apply]
  have heq : (y = x) ↔ y 0 = x 0 :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩
  rw [if_congr heq rfl rfl]
  cases y 0 <;> cases x 0 <;> simp

theorem rotY_mul_rotY (α β : ℝ) : rotY α * rotY β = rotY (α + β) := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, sum_fin1_bool, rotY_apply]
  have hcos : (Real.cos ((α + β) / 2) : ℂ) =
      (Real.cos (α / 2) : ℂ) * (Real.cos (β / 2) : ℂ) -
        (Real.sin (α / 2) : ℂ) * (Real.sin (β / 2) : ℂ) := by
    rw [show (α + β) / 2 = α / 2 + β / 2 by ring, Real.cos_add]
    push_cast; ring
  have hsin : (Real.sin ((α + β) / 2) : ℂ) =
      (Real.sin (α / 2) : ℂ) * (Real.cos (β / 2) : ℂ) +
        (Real.cos (α / 2) : ℂ) * (Real.sin (β / 2) : ℂ) := by
    rw [show (α + β) / 2 = α / 2 + β / 2 by ring, Real.sin_add]
    push_cast; ring
  cases y 0 <;> cases x 0 <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  · rw [hcos]; ring
  · rw [hsin]; ring
  · rw [hsin]
  · rw [hcos]; ring

theorem rotY_zero : rotY 0 = 1 := by
  apply Subtype.ext
  ext y x
  simp only [rotY_apply, OneMemClass.coe_one, Matrix.one_apply]
  have heq : (y = x) ↔ y 0 = x 0 :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩
  rw [if_congr heq rfl rfl]
  cases y 0 <;> cases x 0 <;> simp

theorem not_mul_not : Gate.not * Gate.not = 1 := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, sum_fin1_bool, gateNot_apply,
    OneMemClass.coe_one, Matrix.one_apply]
  have heq : (y = x) ↔ y 0 = x 0 :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩
  rw [if_congr heq rfl rfl]
  cases y 0 <;> cases x 0 <;> simp

theorem not_mul_rotY_mul_not (θ : ℝ) : Gate.not * rotY θ * Gate.not = rotY (-θ) := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, sum_fin1_bool, gateNot_apply, rotY_apply]
  cases y 0 <;> cases x 0 <;> simp [neg_div, Real.cos_neg, Real.sin_neg]

theorem not_mul_rotZ_mul_not (θ : ℝ) : Gate.not * rotZ θ * Gate.not = rotZ (-θ) := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, sum_fin1_bool, gateNot_apply, rotZ_apply]
  cases y 0 <;> cases x 0 <;> simp [neg_div]

/-- Every single-qubit unitary `V : Gate 1` admits a `ZYZ` Euler decomposition
`V = globalPhase α * rotZ β * rotY γ * rotZ δ` (Nielsen & Chuang Theorem 4.1). -/
theorem exists_zyz_decomp (V : Gate 1) :
    ∃ α β γ δ : ℝ, V = globalPhase α * rotZ β * rotY γ * rotZ δ := by
  let vMat : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ := V
  set b0 : Fin 1 → Bool := fun _ ↦ false
  set b1 : Fin 1 → Bool := fun _ ↦ true
  set u00 : ℂ := vMat b0 b0
  set u01 : ℂ := vMat b0 b1
  set u10 : ℂ := vMat b1 b0
  set u11 : ℂ := vMat b1 b1
  have hVV : vMat * star vMat = 1 := Matrix.mem_unitaryGroup_iff.mp V.2
  have hV'V : star vMat * vMat = 1 := Matrix.mem_unitaryGroup_iff'.mp V.2
  have hr00 : u00 * star u00 + u01 * star u01 = 1 := by
    have h := congrFun (congrFun hVV b0) b0
    simpa [Matrix.mul_apply, sum_fin1_bool, Matrix.star_apply, u00, u01, b0, b1] using h
  have hr11 : u10 * star u10 + u11 * star u11 = 1 := by
    have h := congrFun (congrFun hVV b1) b1
    simpa [Matrix.mul_apply, sum_fin1_bool, Matrix.star_apply, u10, u11, b0, b1] using h
  have hr01 : u00 * star u10 + u01 * star u11 = 0 := by
    have h := congrFun (congrFun hVV b0) b1
    have hne : b0 ≠ b1 := fun heq ↦ by simpa [b0, b1] using congrFun heq 0
    simpa [Matrix.mul_apply, sum_fin1_bool, Matrix.star_apply, hne, u00, u01, u10, u11, b0, b1]
      using h
  have hc00 : star u00 * u00 + star u10 * u10 = 1 := by
    have h := congrFun (congrFun hV'V b0) b0
    simpa [Matrix.mul_apply, sum_fin1_bool, Matrix.star_apply, u00, u10, b0, b1] using h
  set detV : ℂ := u00 * u11 - u01 * u10
  have hdet_sq : detV * star detV = 1 := by
    have h1 : (u00 * star u00 + u01 * star u01) * (u10 * star u10 + u11 * star u11) -
        (u00 * star u10 + u01 * star u11) * (star u00 * u10 + star u01 * u11) =
        detV * star detV := by
      simp only [detV, star_sub, star_mul]
      ring
    rw [hr00, hr11, hr01, one_mul, zero_mul, sub_zero] at h1
    exact h1.symm
  have hdet_norm : ‖detV‖ = 1 := by
    have hsq : ‖detV‖ ^ 2 = 1 := by
      have hre := congrArg Complex.re hdet_sq
      rw [Complex.one_re] at hre
      have hmul : (detV * star detV).re = ‖detV‖ ^ 2 := by
        rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      linarith
    nlinarith [norm_nonneg detV]
  set α : ℝ := Complex.arg detV / 2
  have hdet_exp : Complex.exp (Complex.I * ((2 * α : ℝ) : ℂ)) = detV := by
    have h := Complex.norm_mul_exp_arg_mul_I detV
    rw [hdet_norm, Complex.ofReal_one, one_mul] at h
    convert h using 2
    simp only [α]
    push_cast
    ring
  set e : ℂ := Complex.exp (Complex.I * ((-α : ℝ) : ℂ))
  have he_star : e * star e = 1 := by
    simp only [e, RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    have h0 : Complex.I * ((-α : ℝ) : ℂ) +
        (starRingEnd ℂ) (Complex.I * ((-α : ℝ) : ℂ)) = 0 := by
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
    rw [h0, Complex.exp_zero]
  have he_sq : e * e * detV = 1 := by
    rw [← hdet_exp]
    simp only [e, ← Complex.exp_add]
    have h0 : Complex.I * ((-α : ℝ) : ℂ) + Complex.I * ((-α : ℝ) : ℂ) +
        Complex.I * ((2 * α : ℝ) : ℂ) = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero]
  set a : ℂ := e * u00
  set b : ℂ := e * u10
  have hsu2_01 : e * u01 = -star b := by
    have hdet_c : a * (e * u11) - (e * u01) * b = 1 := by
      have : a * (e * u11) - (e * u01) * b = e * e * detV := by simp only [a, b, detV]; ring
      rw [this, he_sq]
    have hrow : a * star b + (e * u01) * star (e * u11) = 0 := by
      have : a * star b + (e * u01) * star (e * u11) =
          (e * star e) * (u00 * star u10 + u01 * star u11) := by
        simp only [a, b, star_mul]; ring
      rw [this, he_star, hr01, mul_zero]
    have hr11' : b * star b + (e * u11) * star (e * u11) = 1 := by
      have : b * star b + (e * u11) * star (e * u11) =
          (e * star e) * (u10 * star u10 + u11 * star u11) := by
        simp only [b, star_mul]; ring
      rw [this, he_star, hr11, mul_one]
    calc e * u01
        = (e * u01) * (b * star b + (e * u11) * star (e * u11)) := by rw [hr11', mul_one]
      _ = ((e * u01) * b) * star b + (e * u11) * ((e * u01) * star (e * u11)) := by ring
      _ = (a * (e * u11) - 1) * star b + (e * u11) * (-(a * star b)) := by
            rw [show (e * u01) * b = a * (e * u11) - 1 by linear_combination -hdet_c,
              show (e * u01) * star (e * u11) = -(a * star b) by linear_combination hrow]
      _ = -star b := by ring
  have hsu2_11 : e * u11 = star a := by
    have hdet_c : a * (e * u11) - (e * u01) * b = 1 := by
      have : a * (e * u11) - (e * u01) * b = e * e * detV := by simp only [a, b, detV]; ring
      rw [this, he_sq]
    have hrow : a * star b + (e * u01) * star (e * u11) = 0 := by
      have : a * star b + (e * u01) * star (e * u11) =
          (e * star e) * (u00 * star u10 + u01 * star u11) := by
        simp only [a, b, star_mul]; ring
      rw [this, he_star, hr01, mul_zero]
    have hcol : star a * a + star b * b = 1 := by
      have : star a * a + star b * b = (e * star e) * (star u00 * u00 + star u10 * u10) := by
        simp only [a, b, star_mul]; ring
      rw [this, he_star, hc00, mul_one]
    by_cases hb : b = 0
    · rw [hb, star_zero, neg_zero] at hsu2_01
      rw [hb, mul_zero, sub_zero] at hdet_c
      rw [hb, star_zero, mul_zero, add_zero] at hcol
      calc e * u11 = (star a * a) * (e * u11) := by rw [hcol, one_mul]
        _ = star a * (a * (e * u11)) := by ring
        _ = star a := by rw [hdet_c, mul_one]
    · have hsb : star b ≠ 0 := fun h ↦ hb (by simpa using congrArg star h)
      rw [hsu2_01] at hrow
      have hfac : star b * (a - star (e * u11)) = 0 := by linear_combination hrow
      have hdiff : a - star (e * u11) = 0 := (mul_eq_zero.mp hfac).resolve_left hsb
      have ha_eq' : a = star (e * u11) := sub_eq_zero.mp hdiff
      simpa using congrArg star ha_eq'.symm
  have hnorm_ab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
    have hcol : star a * a + star b * b = 1 := by
      have : star a * a + star b * b = (e * star e) * (star u00 * u00 + star u10 * u10) := by
        simp only [a, b, star_mul]; ring
      rw [this, he_star, hc00, mul_one]
    have hre := congrArg Complex.re hcol
    have hma : (star a * a).re = ‖a‖ ^ 2 := by
      rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hmb : (star b * b).re = ‖b‖ ^ 2 := by
      rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp only [Complex.add_re, Complex.one_re, hma, hmb] at hre
    exact hre
  have ha_le : ‖a‖ ≤ 1 := by nlinarith [norm_nonneg a, norm_nonneg b]
  set γ : ℝ := 2 * Real.arccos ‖a‖
  have hcos_γ : Real.cos (γ / 2) = ‖a‖ := by
    rw [show γ / 2 = Real.arccos ‖a‖ by ring,
      Real.cos_arccos (by linarith [norm_nonneg a]) ha_le]
  have hsin_γ : Real.sin (γ / 2) = ‖b‖ := by
    rw [show γ / 2 = Real.arccos ‖a‖ by ring, Real.sin_arccos]
    have hsq : 1 - ‖a‖ ^ 2 = ‖b‖ ^ 2 := by linarith
    rw [hsq, Real.sqrt_sq (norm_nonneg b)]
  set φa : ℝ := Complex.arg a
  set φb : ℝ := Complex.arg b
  set β : ℝ := φb - φa
  set δ : ℝ := -(φb + φa)
  refine ⟨α, β, γ, δ, ?_⟩
  have ha_eq : (‖a‖ : ℂ) * Complex.exp (Complex.I * (φa : ℂ)) = a := by
    rw [mul_comm Complex.I]
    exact Complex.norm_mul_exp_arg_mul_I a
  have hb_eq : (‖b‖ : ℂ) * Complex.exp (Complex.I * (φb : ℂ)) = b := by
    rw [mul_comm Complex.I]
    exact Complex.norm_mul_exp_arg_mul_I b
  have ha_star : (‖a‖ : ℂ) * Complex.exp (Complex.I * ((-φa : ℝ) : ℂ)) = star a := by
    have h := congrArg star ha_eq
    simp only [star_mul, RCLike.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_I] at h
    rw [RCLike.star_def, ← h, mul_comm]; congr 2; push_cast; ring
  have hb_star : (‖b‖ : ℂ) * Complex.exp (Complex.I * ((-φb : ℝ) : ℂ)) = star b := by
    have h := congrArg star hb_eq
    simp only [star_mul, RCLike.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_I] at h
    rw [RCLike.star_def, ← h, mul_comm]; congr 2; push_cast; ring
  have he_inv : Complex.exp (Complex.I * (α : ℂ)) * e = 1 := by
    simp only [e, ← Complex.exp_add]
    have h0 : Complex.I * (α : ℂ) + Complex.I * ((-α : ℝ) : ℂ) = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero]
  have hstep1 (y x : Fin 1 → Bool) :
      ((globalPhase α * rotZ β : Gate 1) : Matrix _ _ ℂ) y x =
        if y 0 = x 0 then
          Complex.exp (Complex.I * (α : ℂ)) *
            (if x 0 then Complex.exp (Complex.I * ((β / 2 : ℝ) : ℂ))
            else Complex.exp (Complex.I * ((-(β / 2) : ℝ) : ℂ)))
        else 0 := by
    simp only [Submonoid.coe_mul, Matrix.mul_apply, sum_fin1_bool, globalPhase,
      Matrix.diagonal_apply, rotZ_apply]
    have hy0 : (y = b0) ↔ y 0 = false :=
      ⟨fun h ↦ by rw [h], fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩
    have hy1 : (y = b1) ↔ y 0 = true :=
      ⟨fun h ↦ by rw [h], fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩
    have hb01 : b0 ≠ b1 := fun h ↦ by simpa [b0, b1] using congrFun h 0
    cases h0 : y 0 <;> cases h1 : x 0
    · rw [hy0.mpr h0]; simp [b0, b1, hb01]
    · rw [hy0.mpr h0]; simp [b0, b1, hb01]
    · rw [hy1.mpr h0]; simp [b0, b1, hb01.symm]
    · rw [hy1.mpr h0]; simp [b0, b1, hb01.symm]
  have hstep2 (y x : Fin 1 → Bool) :
      ((rotY γ * rotZ δ : Gate 1) : Matrix _ _ ℂ) y x =
        (if y 0 = x 0 then (Real.cos (γ / 2) : ℂ)
        else if y 0 then (Real.sin (γ / 2) : ℂ) else -(Real.sin (γ / 2) : ℂ)) *
        (if x 0 then Complex.exp (Complex.I * ((δ / 2 : ℝ) : ℂ))
        else Complex.exp (Complex.I * ((-(δ / 2) : ℝ) : ℂ))) := by
    simp only [Submonoid.coe_mul, Matrix.mul_apply, sum_fin1_bool, rotY_apply, rotZ_apply]
    cases y 0 <;> cases x 0 <;> simp
  have hprod : globalPhase α * rotZ β * rotY γ * rotZ δ =
      (globalPhase α * rotZ β) * (rotY γ * rotZ δ) := by simp only [mul_assoc]
  rw [hprod]
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply, sum_fin1_bool, hstep1, hstep1, hstep2, hstep2]
  have hyb (z : Fin 1 → Bool) : (z = b0) ↔ z 0 = false :=
    ⟨fun h ↦ by rw [h], fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩
  have hy1 (z : Fin 1 → Bool) : (z = b1) ↔ z 0 = true :=
    ⟨fun h ↦ by rw [h], fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩
  cases hy0 : y 0 <;> cases hx0 : x 0
  · have hy' : y = b0 := (hyb y).mpr hy0
    have hx' : x = b0 := (hyb x).mpr hx0
    subst hy'; subst hx'
    simp only [b0, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, zero_mul,
      add_zero, hcos_γ]
    have hmul :
        Complex.exp (Complex.I * (α : ℂ)) * Complex.exp (Complex.I * ((-(β / 2) : ℝ) : ℂ)) *
          ((‖a‖ : ℂ) * Complex.exp (Complex.I * ((-(δ / 2) : ℝ) : ℂ))) =
        Complex.exp (Complex.I * (α : ℂ)) *
          ((‖a‖ : ℂ) * Complex.exp (Complex.I * (φa : ℂ))) := by
      have hexp :
          Complex.exp (Complex.I * ((-(β / 2) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((-(δ / 2) : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (φa : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; simp only [β, δ]; push_cast; ring
      calc _ = Complex.exp (Complex.I * (α : ℂ)) * (‖a‖ : ℂ) *
            (Complex.exp (Complex.I * ((-(β / 2) : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((-(δ / 2) : ℝ) : ℂ))) := by ring
        _ = _ := by rw [hexp]; ring
    change u00 = _
    rw [hmul, ha_eq]
    calc u00 = (Complex.exp (Complex.I * (α : ℂ)) * e) * u00 := by rw [he_inv, one_mul]
      _ = Complex.exp (Complex.I * (α : ℂ)) * a := by simp only [a]; ring
  · have hy' : y = b0 := (hyb y).mpr hy0
    have hx' : x = b1 := (hy1 x).mpr hx0
    subst hy'; subst hx'
    simp only [b0, b1, Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero, hsin_γ]
    have hmul :
        Complex.exp (Complex.I * (α : ℂ)) * Complex.exp (Complex.I * ((-(β / 2) : ℝ) : ℂ)) *
          (-(‖b‖ : ℂ) * Complex.exp (Complex.I * ((δ / 2 : ℝ) : ℂ))) =
        Complex.exp (Complex.I * (α : ℂ)) *
          (-((‖b‖ : ℂ) * Complex.exp (Complex.I * ((-φb : ℝ) : ℂ)))) := by
      have hexp :
          Complex.exp (Complex.I * ((-(β / 2) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((δ / 2 : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((-φb : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; simp only [β, δ]; push_cast; ring
      calc _ = -(Complex.exp (Complex.I * (α : ℂ)) * (‖b‖ : ℂ) *
            (Complex.exp (Complex.I * ((-(β / 2) : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((δ / 2 : ℝ) : ℂ)))) := by ring
        _ = _ := by rw [hexp]; ring
    change u01 = _
    rw [hmul, hb_star, ← hsu2_01]
    calc u01 = (Complex.exp (Complex.I * (α : ℂ)) * e) * u01 := by rw [he_inv, one_mul]
      _ = Complex.exp (Complex.I * (α : ℂ)) * (e * u01) := by ring
  · have hy' : y = b1 := (hy1 y).mpr hy0
    have hx' : x = b0 := (hyb x).mpr hx0
    subst hy'; subst hx'
    simp only [b0, b1, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, zero_mul, zero_add,
      hsin_γ]
    have hmul :
        Complex.exp (Complex.I * (α : ℂ)) * Complex.exp (Complex.I * ((β / 2 : ℝ) : ℂ)) *
          ((‖b‖ : ℂ) * Complex.exp (Complex.I * ((-(δ / 2) : ℝ) : ℂ))) =
        Complex.exp (Complex.I * (α : ℂ)) *
          ((‖b‖ : ℂ) * Complex.exp (Complex.I * (φb : ℂ))) := by
      have hexp :
          Complex.exp (Complex.I * ((β / 2 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((-(δ / 2) : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (φb : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; simp only [β, δ]; push_cast; ring
      calc _ = Complex.exp (Complex.I * (α : ℂ)) * (‖b‖ : ℂ) *
            (Complex.exp (Complex.I * ((β / 2 : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((-(δ / 2) : ℝ) : ℂ))) := by ring
        _ = _ := by rw [hexp]; ring
    change u10 = _
    rw [hmul, hb_eq]
    calc u10 = (Complex.exp (Complex.I * (α : ℂ)) * e) * u10 := by rw [he_inv, one_mul]
      _ = Complex.exp (Complex.I * (α : ℂ)) * b := by simp only [b]; ring
  · have hy' : y = b1 := (hy1 y).mpr hy0
    have hx' : x = b1 := (hy1 x).mpr hx0
    subst hy'; subst hx'
    simp only [b1, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, zero_mul, zero_add, hcos_γ]
    have hmul :
        Complex.exp (Complex.I * (α : ℂ)) * Complex.exp (Complex.I * ((β / 2 : ℝ) : ℂ)) *
          ((‖a‖ : ℂ) * Complex.exp (Complex.I * ((δ / 2 : ℝ) : ℂ))) =
        Complex.exp (Complex.I * (α : ℂ)) *
          ((‖a‖ : ℂ) * Complex.exp (Complex.I * ((-φa : ℝ) : ℂ))) := by
      have hexp :
          Complex.exp (Complex.I * ((β / 2 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((δ / 2 : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((-φa : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; simp only [β, δ]; push_cast; ring
      calc _ = Complex.exp (Complex.I * (α : ℂ)) * (‖a‖ : ℂ) *
            (Complex.exp (Complex.I * ((β / 2 : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((δ / 2 : ℝ) : ℂ))) := by ring
        _ = _ := by rw [hexp]; ring
    change u11 = _
    rw [hmul, ha_star, ← hsu2_11]
    calc u11 = (Complex.exp (Complex.I * (α : ℂ)) * e) * u11 := by rw [he_inv, one_mul]
      _ = Complex.exp (Complex.I * (α : ℂ)) * (e * u11) := by ring

/-! ### Controlled single-qubit gates (`ctrlRotYCircuit` and `ctrlOneCircuit`) -/

/-- Exact 1-controlled `R_y(θ)` circuit (controlled on `x c = b`) using `2` single-qubit gates
and `2` CNOTs (`main.tex:521`, `579`). -/
noncomputable def ctrlRotYCircuit {N : ℕ} (b : Bool) (θ : ℝ) (c t : Fin N) (h : c ≠ t) :
    Circuit N :=
  if b then
    [placeCnot c t h, placeOne (rotY (-(θ / 2))) t, placeCnot c t h, placeOne (rotY (θ / 2)) t]
  else
    [placeCnot c t h, placeOne (rotY (θ / 2)) t, placeCnot c t h, placeOne (rotY (θ / 2)) t]

theorem isOver_elementary_ctrlRotYCircuit {N : ℕ} (b : Bool) (θ : ℝ) (c t : Fin N) (h : c ≠ t) :
    (ctrlRotYCircuit b θ c t h).IsOver elementaryGateSet := by
  intro g hg
  unfold ctrlRotYCircuit at hg
  split_ifs at hg <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hg <;>
    rcases hg with rfl | rfl | rfl | rfl
  all_goals first | exact placeOne_mem_elementary _ _ | exact placeCnot_mem_elementary _ _ _

theorem oneQubitCount_ctrlRotYCircuit {N : ℕ} (b : Bool) (θ : ℝ) (c t : Fin N) (h : c ≠ t) :
    oneQubitCount (ctrlRotYCircuit b θ c t h) = 2 := by
  cases b <;> simp [ctrlRotYCircuit]

theorem cnotCount_ctrlRotYCircuit {N : ℕ} (b : Bool) (θ : ℝ) (c t : Fin N) (h : c ≠ t) :
    cnotCount (ctrlRotYCircuit b θ c t h) = 2 := by
  cases b <;> simp [ctrlRotYCircuit]

private theorem eval_placeCnot_eq_placeNot_or_id {N : ℕ} (c t : Fin N) (h : c ≠ t)
    (x : Fin N → Bool) :
    (placeCnot c t h).eval (ket x) =
      if x c then (placeOne Gate.not t).eval (ket x) else ket x := by
  rw [eval_placeCnot_ket, eval_placeNot_ket]
  cases hxc : x c <;> simp

theorem eval_ctrlRotYCircuit_ket {N : ℕ} (b : Bool) (θ : ℝ) (c t : Fin N) (h : c ≠ t)
    (x : Fin N → Bool) :
    Circuit.eval (ctrlRotYCircuit b θ c t h) (ket x) =
      if x c = b then (placeOne (rotY θ) t).eval (ket x) else ket x := by
  have hnot_upd (u : Fin N → Bool) (v : Bool) (huc : u c = x c) :
      (placeCnot c t h).eval (ket (Function.update u t v)) =
        if x c then (placeOne Gate.not t).eval (ket (Function.update u t v))
        else ket (Function.update u t v) := by
    rw [eval_placeCnot_eq_placeNot_or_id, Function.update_of_ne h, huc]
  have hstep (φ : ℝ) :
      (placeCnot c t h).eval ((placeOne (rotY φ) t).eval ((placeCnot c t h).eval (ket x))) =
        (placeOne (if x c then rotY (-φ) else rotY φ) t).eval (ket x) := by
    rw [eval_placeCnot_eq_placeNot_or_id]
    cases hxc : x c
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [eval_placeOne_ket, map_add, map_smul, map_smul, hnot_upd x false rfl,
        hnot_upd x true rfl, hxc]
      simp
    · simp only [↓reduceIte]
      rw [← eval_placeOne_mul, eval_placeOne_ket, map_add, map_smul, map_smul,
        hnot_upd x false rfl, hnot_upd x true rfl, hxc]
      simp only [↓reduceIte, ← map_smul, ← map_add, ← eval_placeOne_ket, ← eval_placeOne_mul,
        ← mul_assoc, not_mul_rotY_mul_not]
  cases b
  · simp only [ctrlRotYCircuit, Bool.false_eq_true, ↓reduceIte, Circuit.eval_cons, Circuit.eval_nil]
    rw [hstep (θ / 2), ← eval_placeOne_mul]
    cases hxc : x c
    · simp [rotY_mul_rotY, add_halves]
    · simp [rotY_mul_rotY, rotY_zero, eval_placeOne_one]
  · simp only [ctrlRotYCircuit, ↓reduceIte, Circuit.eval_cons, Circuit.eval_nil]
    rw [hstep (-(θ / 2)), ← eval_placeOne_mul]
    cases hxc : x c
    · simp [rotY_mul_rotY, rotY_zero, eval_placeOne_one]
    · simp [rotY_mul_rotY, add_halves]

/-- Controlled arbitrary single-qubit gate `V : Gate 1` (controlled on `x c = b`) using
exactly `4` single-qubit gates and `2` CNOTs (Nielsen & Chuang Corollary 4.2). -/
noncomputable def ctrlOneCircuit {N : ℕ} (b : Bool) (V : Gate 1) (c t : Fin N) (h : c ≠ t) :
    Circuit N :=
  let hzyz := exists_zyz_decomp V
  let α := hzyz.choose
  let β := hzyz.choose_spec.choose
  let γ := hzyz.choose_spec.choose_spec.choose
  let δ := hzyz.choose_spec.choose_spec.choose_spec.choose
  let A : Gate 1 := rotZ β * rotY (γ / 2)
  let B : Gate 1 := rotY (-(γ / 2)) * rotZ (-((δ + β) / 2))
  let C : Gate 1 := rotZ ((δ - β) / 2)
  if b then
    [placeOne C t, placeCnot c t h, placeOne B t, placeCnot c t h,
      placeOne A t, placeOne (ctrlPhaseGate true α) c]
  else
    [placeOne (Gate.not * C) t, placeCnot c t h, placeOne B t, placeCnot c t h,
      placeOne (A * Gate.not) t, placeOne (ctrlPhaseGate false α) c]

theorem isOver_elementary_ctrlOneCircuit {N : ℕ} (b : Bool) (V : Gate 1) (c t : Fin N)
    (h : c ≠ t) : (ctrlOneCircuit b V c t h).IsOver elementaryGateSet := by
  intro g hg
  unfold ctrlOneCircuit at hg
  dsimp only at hg
  split_ifs at hg <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hg <;>
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact placeOne_mem_elementary _ _ | exact placeCnot_mem_elementary _ _ _

theorem oneQubitCount_ctrlOneCircuit {N : ℕ} (b : Bool) (V : Gate 1) (c t : Fin N) (h : c ≠ t) :
    oneQubitCount (ctrlOneCircuit b V c t h) = 4 := by
  cases b <;> simp [ctrlOneCircuit]

theorem cnotCount_ctrlOneCircuit {N : ℕ} (b : Bool) (V : Gate 1) (c t : Fin N) (h : c ≠ t) :
    cnotCount (ctrlOneCircuit b V c t h) = 2 := by
  cases b <;> simp [ctrlOneCircuit]

theorem eval_ctrlOneCircuit_ket {N : ℕ} (b : Bool) (V : Gate 1) (c t : Fin N) (h : c ≠ t)
    (x : Fin N → Bool) :
    Circuit.eval (ctrlOneCircuit b V c t h) (ket x) =
      if x c = b then (placeOne V t).eval (ket x) else ket x := by
  set hzyz := exists_zyz_decomp V
  set α := hzyz.choose
  set β := hzyz.choose_spec.choose
  set γ := hzyz.choose_spec.choose_spec.choose
  set δ := hzyz.choose_spec.choose_spec.choose_spec.choose
  have hV : V = globalPhase α * rotZ β * rotY γ * rotZ δ :=
    hzyz.choose_spec.choose_spec.choose_spec.choose_spec
  set A : Gate 1 := rotZ β * rotY (γ / 2)
  set B : Gate 1 := rotY (-(γ / 2)) * rotZ (-((δ + β) / 2))
  set C : Gate 1 := rotZ ((δ - β) / 2)
  have hABC : A * B * C = 1 := by
    calc A * B * C
        = rotZ β * (rotY (γ / 2) * rotY (-(γ / 2))) *
            (rotZ (-((δ + β) / 2)) * rotZ ((δ - β) / 2)) := by
            simp only [A, B, C, mul_assoc]
      _ = rotZ β * rotY 0 * rotZ (-β) := by
            rw [rotY_mul_rotY, rotZ_mul_rotZ, show γ / 2 + -(γ / 2) = 0 by ring,
              show -((δ + β) / 2) + (δ - β) / 2 = -β by ring]
      _ = rotZ β * rotZ (-β) := by rw [rotY_zero, mul_one]
      _ = 1 := by rw [rotZ_mul_rotZ, add_neg_cancel, rotZ_zero]
  have hAXBXC : A * Gate.not * B * Gate.not * C = rotZ β * rotY γ * rotZ δ := by
    have hXBX : Gate.not * B * Gate.not = rotY (γ / 2) * rotZ ((δ + β) / 2) := by
      calc Gate.not * B * Gate.not
          = (Gate.not * rotY (-(γ / 2)) * Gate.not) *
              (Gate.not * rotZ (-((δ + β) / 2)) * Gate.not) := by
              simp only [B, mul_assoc, ← mul_assoc Gate.not Gate.not, not_mul_not, one_mul]
        _ = rotY (γ / 2) * rotZ ((δ + β) / 2) := by
              rw [not_mul_rotY_mul_not, not_mul_rotZ_mul_not, neg_neg, neg_neg]
    calc A * Gate.not * B * Gate.not * C
        = A * (Gate.not * B * Gate.not) * C := by simp only [mul_assoc]
      _ = rotZ β * (rotY (γ / 2) * rotY (γ / 2)) *
            (rotZ ((δ + β) / 2) * rotZ ((δ - β) / 2)) := by
            rw [hXBX]; simp only [A, C, mul_assoc]
      _ = rotZ β * rotY γ * rotZ δ := by
            rw [rotY_mul_rotY, rotZ_mul_rotZ, add_halves,
              show (δ + β) / 2 + (δ - β) / 2 = δ by ring]
  have hphase_apply (b' : Bool) (u : Fin N → Bool) :
      (placeOne (ctrlPhaseGate b' α) c).eval (ket u) =
        (if u c = b' then Complex.exp (Complex.I * (α : ℂ)) else 1) • ket u :=
    eval_placeOne_diag_ket (ctrlPhaseGate b' α) c
      (fun bit ↦ if bit = b' then Complex.exp (Complex.I * (α : ℂ)) else 1)
      (fun y z ↦ by
        simp only [ctrlPhaseGate, Matrix.diagonal_apply]
        have heq : (y = z) ↔ y 0 = z 0 :=
          ⟨fun h' ↦ congrFun h' 0, fun h' ↦ funext fun i ↦ by rw [Fin.eq_zero i, h']⟩
        rw [if_congr heq rfl rfl]
        by_cases h0 : y 0 = z 0
        · simp [h0]
        · simp [h0]) u
  have hphase_on_t (b' : Bool) (G : Gate 1) :
      (placeOne (ctrlPhaseGate b' α) c).eval ((placeOne G t).eval (ket x)) =
        (if x c = b' then Complex.exp (Complex.I * (α : ℂ)) else 1) • (placeOne G t).eval (ket x) :=
    by
    rw [eval_placeOne_ket, map_add, map_smul, map_smul, hphase_apply, hphase_apply,
      Function.update_of_ne h, Function.update_of_ne h, smul_add]
    congr 1 <;> rw [smul_comm]
  have hglobal (G : Gate 1) :
      Complex.exp (Complex.I * (α : ℂ)) • (placeOne G t).eval (ket x) =
        (placeOne (globalPhase α * G) t).eval (ket x) := by
    rw [eval_placeOne_mul, eval_placeOne_ket, map_add, map_smul, map_smul]
    have hg (u : Fin N → Bool) :
        (placeOne (globalPhase α) t).eval (ket u) = Complex.exp (Complex.I * (α : ℂ)) • ket u :=
      eval_placeOne_diag_ket (globalPhase α) t (fun _ ↦ Complex.exp (Complex.I * (α : ℂ)))
        (fun y z ↦ by
          simp only [globalPhase, Matrix.diagonal_apply]
          exact if_congr
            ⟨fun h' ↦ congrFun h' 0, fun h' ↦ funext fun i ↦ by rw [Fin.eq_zero i, h']⟩ rfl rfl) u
    rw [hg, hg, smul_add]
    congr 1 <;> rw [smul_comm]
  have hsand (G₁ G₂ G₃ : Gate 1) :
      (placeOne G₃ t).eval ((placeCnot c t h).eval ((placeOne G₂ t).eval
        ((placeCnot c t h).eval ((placeOne G₁ t).eval (ket x))))) =
      (placeOne (if x c then G₃ * Gate.not * G₂ * Gate.not * G₁ else G₃ * G₂ * G₁) t).eval
        (ket x) := by
    have hnot_upd (u : Fin N → Bool) (v : Bool) (huc : u c = x c) :
        (placeCnot c t h).eval (ket (Function.update u t v)) =
          if x c then (placeOne Gate.not t).eval (ket (Function.update u t v))
          else ket (Function.update u t v) := by
      rw [eval_placeCnot_eq_placeNot_or_id, Function.update_of_ne h, huc]
    have hcn (M : Gate 1) :
        (placeCnot c t h).eval ((placeOne M t).eval (ket x)) =
          (placeOne (if x c then Gate.not * M else M) t).eval (ket x) := by
      rw [eval_placeOne_ket, map_add, map_smul, map_smul, hnot_upd x false rfl,
        hnot_upd x true rfl]
      cases hxc : x c
      · simp [eval_placeOne_ket]
      · simp only [↓reduceIte, ← map_smul, ← map_add, ← eval_placeOne_ket, ← eval_placeOne_mul]
    rw [hcn G₁, ← eval_placeOne_mul, hcn, ← eval_placeOne_mul]
    cases x c <;> simp [mul_assoc]
  cases b
  · change Circuit.eval
      [placeOne (Gate.not * C) t, placeCnot c t h, placeOne B t, placeCnot c t h,
        placeOne (A * Gate.not) t, placeOne (ctrlPhaseGate false α) c] (ket x) = _
    simp only [Circuit.eval_cons, Circuit.eval_nil]
    rw [hsand (Gate.not * C) B (A * Gate.not), hphase_on_t]
    cases hxc : x c
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hglobal]
      congr 2
      rw [hV]
      have : A * Gate.not * B * (Gate.not * C) = A * Gate.not * B * Gate.not * C := by
        simp only [mul_assoc]
      rw [this, hAXBXC]; simp only [mul_assoc]
    · simp only [Bool.true_eq_false, ↓reduceIte, one_smul]
      have h1 : A * Gate.not * Gate.not * B * Gate.not * (Gate.not * C) = A * B * C := by
        simp only [mul_assoc, ← mul_assoc Gate.not Gate.not, not_mul_not, one_mul, mul_one]
      rw [h1, hABC, eval_placeOne_one]
  · change Circuit.eval
      [placeOne C t, placeCnot c t h, placeOne B t, placeCnot c t h,
        placeOne A t, placeOne (ctrlPhaseGate true α) c] (ket x) = _
    simp only [Circuit.eval_cons, Circuit.eval_nil]
    rw [hsand C B A, hphase_on_t]
    cases hxc : x c
    · simp only [Bool.false_eq_true, ↓reduceIte, one_smul, hABC, eval_placeOne_one]
    · simp only [↓reduceIte]
      rw [hglobal]
      congr 2
      rw [hV, hAXBXC]; simp only [mul_assoc]

/-! ### Generalized Toffoli (`8` single-qubit gates + `6` CNOTs) and `controlCircuit` -/

/-- Exact generalized Toffoli `C_X^{b₀, b₁}` (with optional target flip `flipTarget` for
the OR gate of Fig. 7, `main.tex:691`) on pairwise distinct wires `c₀, c₁, t`, using
EXACTLY `8` single-qubit gates and `6` CNOTs (`main.tex:335`). -/
noncomputable def genToffoliCircuit {N : ℕ} (b₀ b₁ flipTarget : Bool)
    (c₀ c₁ t : Fin N) (h01 : c₀ ≠ c₁) (h0t : c₀ ≠ t) (h1t : c₁ ≠ t) : Circuit N :=
  let X0 : Gate 1 := if b₀ then 1 else Gate.not
  let X1 : Gate 1 := if b₁ then 1 else Gate.not
  let Xt : Gate 1 := if flipTarget then Gate.not else 1
  let T : Gate 1 := Gate.phaseT
  let Tdag : Gate 1 := Gate.phaseT⁻¹
  let H : Gate 1 := Gate.hadamard
  [ placeOne (X1 * H) t,
    placeCnot c₁ t h1t,
    placeOne (X0 * Tdag) t,
    placeCnot c₀ t h0t,
    placeOne (X1 * T) t,
    placeCnot c₁ t h1t,
    placeOne (X0 * Tdag) t,
    placeCnot c₀ t h0t,
    placeOne (X0 * X1 * T * X1) c₁,
    placeOne (Xt * H * T) t,
    placeCnot c₀ c₁ h01,
    placeOne (X0 * T * X0) c₀,
    placeOne (X0 * X1 * Tdag * X1) c₁,
    placeCnot c₀ c₁ h01 ]

theorem isOver_elementary_genToffoliCircuit {N : ℕ} (b₀ b₁ flipTarget : Bool)
    (c₀ c₁ t : Fin N) (h01 : c₀ ≠ c₁) (h0t : c₀ ≠ t) (h1t : c₁ ≠ t) :
    (genToffoliCircuit b₀ b₁ flipTarget c₀ c₁ t h01 h0t h1t).IsOver elementaryGateSet := by
  intro g hg
  unfold genToffoliCircuit at hg
  dsimp only at hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact placeOne_mem_elementary _ _ | exact placeCnot_mem_elementary _ _ _

theorem oneQubitCount_genToffoliCircuit {N : ℕ} (b₀ b₁ flipTarget : Bool)
    (c₀ c₁ t : Fin N) (h01 : c₀ ≠ c₁) (h0t : c₀ ≠ t) (h1t : c₁ ≠ t) :
    oneQubitCount (genToffoliCircuit b₀ b₁ flipTarget c₀ c₁ t h01 h0t h1t) = 8 := by
  simp [genToffoliCircuit]

theorem cnotCount_genToffoliCircuit {N : ℕ} (b₀ b₁ flipTarget : Bool)
    (c₀ c₁ t : Fin N) (h01 : c₀ ≠ c₁) (h0t : c₀ ≠ t) (h1t : c₁ ≠ t) :
    cnotCount (genToffoliCircuit b₀ b₁ flipTarget c₀ c₁ t h01 h0t h1t) = 6 := by
  simp [genToffoliCircuit]

private theorem phaseT_inv_apply (y x : Fin 1 → Bool) :
    ((Gate.phaseT⁻¹ : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (if x 0 then Complex.exp (-(Complex.I * (π / 4))) else 1) else 0 := by
  have hinv : ((Gate.phaseT⁻¹ : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      star (Gate.phaseT : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := rfl
  rw [hinv, Matrix.star_apply, Gate.phaseT_apply]
  by_cases h : x 0 = y 0
  · simp only [h, ↓reduceIte]
    cases y 0
    · simp
    · simp only [↓reduceIte, RCLike.star_def, ← Complex.exp_conj, map_mul, map_div₀,
        Complex.conj_I, Complex.conj_ofReal, map_ofNat]
      congr 1; ring
  · simp [h, Ne.symm h]

private theorem eval_placeOne_comm_of_ne {N : ℕ} {w₁ w₂ : Fin N} (h : w₁ ≠ w₂)
    (G₁ G₂ : Gate 1) (ψ : Qubits N) :
    (placeOne G₂ w₂).eval ((placeOne G₁ w₁).eval ψ) =
      (placeOne G₁ w₁).eval ((placeOne G₂ w₂).eval ψ) := by
  have hdisj (u : Fin N → Bool) :
      (placeOne G₂ w₂).eval ((placeOne G₁ w₁).eval (ket u)) =
        (placeOne G₁ w₁).eval ((placeOne G₂ w₂).eval (ket u)) := by
    rw [eval_placeOne_ket, map_add, map_smul, map_smul, eval_placeOne_ket, eval_placeOne_ket,
      eval_placeOne_ket, map_add, map_smul, map_smul, eval_placeOne_ket, eval_placeOne_ket,
      Function.update_of_ne h.symm, Function.update_of_ne h.symm,
      Function.update_of_ne h, Function.update_of_ne h,
      Function.update_comm h.symm, Function.update_comm h.symm,
      Function.update_comm h.symm, Function.update_comm h.symm]
    simp only [smul_add, smul_smul]
    ext z; simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [← sum_smul_ket ψ, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [map_smul, hdisj]

private theorem eval_stdToffoli_ket {N : ℕ} (c₀ c₁ t : Fin N)
    (h01 : c₀ ≠ c₁) (h0t : c₀ ≠ t) (h1t : c₁ ≠ t) (x : Fin N → Bool) :
    Circuit.eval (genToffoliCircuit true true false c₀ c₁ t h01 h0t h1t) (ket x) =
      ket (Function.update x t (x t ^^ (x c₀ && x c₁))) := by
  unfold genToffoliCircuit
  simp only [↓reduceIte, Bool.false_eq_true, one_mul, mul_one, Circuit.eval_cons, Circuit.eval_nil]
  have hTdag_ket (w : Fin N) (u : Fin N → Bool) :
      (placeOne Gate.phaseT⁻¹ w).eval (ket u) =
        (if u w then Complex.exp (-(Complex.I * (π / 4))) else 1) • ket u :=
    eval_placeOne_diag_ket Gate.phaseT⁻¹ w
      (fun b ↦ if b then Complex.exp (-(Complex.I * (π / 4))) else 1) phaseT_inv_apply u
  have hcn_t (c : Fin N) (hct : c ≠ t) (b : Bool) :
      (placeCnot c t hct).eval (ket (Function.update x t b)) =
        ket (Function.update x t (b ^^ x c)) := by
    rw [eval_placeCnot_ket, Function.update_self, Function.update_of_ne hct, Function.update_idem]
  have hwire_t :
      (placeOne (Gate.hadamard * Gate.phaseT) t).eval
        ((placeCnot c₀ t h0t).eval
          ((placeOne Gate.phaseT⁻¹ t).eval
            ((placeCnot c₁ t h1t).eval
              ((placeOne Gate.phaseT t).eval
                ((placeCnot c₀ t h0t).eval
                  ((placeOne Gate.phaseT⁻¹ t).eval
                    ((placeCnot c₁ t h1t).eval
                      ((placeOne Gate.hadamard t).eval (ket x))))))))) =
      (if x c₀ && x c₁ then (-Complex.I) else 1) •
        ket (Function.update x t (x t ^^ (x c₀ && x c₁))) := by
    set s2 : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    set ω : ℂ := Complex.exp (Complex.I * (π / 4))
    set ω' : ℂ := Complex.exp (-(Complex.I * (π / 4)))
    have hs2 : s2 * s2 = (1 / 2 : ℂ) := by
      simp only [s2, ← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hω_mul : ω * ω' = 1 := by
      simp only [ω, ω', ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hω2 : ω * ω = Complex.I := by
      simp only [ω, ← Complex.exp_add]
      have harg : Complex.I * (π / 4 : ℂ) + Complex.I * (π / 4 : ℂ) = (π / 2 : ℂ) * Complex.I := by
        ring
      rw [harg, Complex.exp_pi_div_two_mul_I]
    have hω'2 : ω' * ω' = -Complex.I := by
      simp only [ω', ← Complex.exp_add]
      have harg : -(Complex.I * (π / 4 : ℂ)) + -(Complex.I * (π / 4 : ℂ)) =
          -((π / 2 : ℂ) * Complex.I) := by ring
      rw [harg, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
    rw [eval_placeHadamard_ket, map_add, map_smul, map_smul,
      hcn_t c₁ h1t false, hcn_t c₁ h1t true,
      map_add, map_smul, map_smul, hTdag_ket t, hTdag_ket t,
      Function.update_self, Function.update_self,
      map_add, map_smul, map_smul, map_smul, map_smul,
      hcn_t c₀ h0t, hcn_t c₀ h0t,
      map_add, map_smul, map_smul, map_smul, map_smul,
      eval_placePhaseT_ket t, eval_placePhaseT_ket t,
      Function.update_self, Function.update_self,
      map_add, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul,
      hcn_t c₁ h1t, hcn_t c₁ h1t,
      map_add, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul,
      hTdag_ket t, hTdag_ket t, Function.update_self, Function.update_self,
      map_add, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul,
      hcn_t c₀ h0t, hcn_t c₀ h0t,
      eval_placeOne_mul, map_add, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul,
      map_smul, map_smul, eval_placePhaseT_ket t, eval_placePhaseT_ket t,
      Function.update_self, Function.update_self,
      map_add, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul,
      map_smul, map_smul, eval_placeHadamard_ket t, eval_placeHadamard_ket t,
      Function.update_self, Function.update_self, Function.update_idem, Function.update_idem]
    cases hx0 : x c₀ <;> cases hx1 : x c₁ <;> cases hxt : x t <;>
      simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
        Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, one_mul, one_smul,
        smul_add, smul_smul, Function.update_idem]
    all_goals
      ext y
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        show (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = s2 from rfl,
        show Complex.exp (Complex.I * (π / 4)) = ω from rfl]
      grind
  rw [eval_placeOne_comm_of_ne h1t Gate.phaseT (Gate.hadamard * Gate.phaseT), hwire_t]
  set x' : Fin N → Bool := Function.update x t (x t ^^ (x c₀ && x c₁))
  have hx'0 : x' c₀ = x c₀ := Function.update_of_ne h0t _ x
  have hx'1 : x' c₁ = x c₁ := Function.update_of_ne h1t _ x
  simp only [map_smul]
  rw [eval_placePhaseT_ket c₁]; simp only [map_smul]
  rw [eval_placeCnot_ket c₀ c₁ h01]
  rw [eval_placePhaseT_ket c₀]; simp only [map_smul]
  rw [hTdag_ket c₁]; simp only [map_smul]
  rw [eval_placeCnot_ket c₀ c₁ h01,
    Function.update_of_ne h01, Function.update_self, Function.update_idem,
    Bool.xor_assoc, Bool.xor_self, Bool.xor_false, Function.update_eq_self, hx'0, hx'1]
  rw [smul_smul, smul_smul, smul_smul]
  set ω : ℂ := Complex.exp (Complex.I * (π / 4))
  set ω' : ℂ := Complex.exp (-(Complex.I * (π / 4)))
  have hω_mul : ω * ω' = 1 := by
    simp only [ω, ω', ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hω2 : ω * ω = Complex.I := by
    simp only [ω, ← Complex.exp_add]
    have harg : Complex.I * (π / 4 : ℂ) + Complex.I * (π / 4 : ℂ) = (π / 2 : ℂ) * Complex.I := by
      ring
    rw [harg, Complex.exp_pi_div_two_mul_I]
  suffices hscalar :
      ((if x c₀ && x c₁ then -Complex.I else 1) *
        ((if x c₁ then ω else 1) *
          ((if x c₀ then ω else 1) * (if x c₁ ^^ x c₀ then ω' else 1)))) = 1 by
    change _ • ket x' = ket x'
    rw [show (if x c₀ && x c₁ then -Complex.I else 1) *
        (if x c₁ then ω else 1) * (if x c₀ then ω else 1) *
        (if x c₁ ^^ x c₀ then ω' else 1) = 1 by linear_combination hscalar, one_smul]
  cases x c₀ <;> cases x c₁ <;>
    simp only [Bool.and_false, Bool.and_true, Bool.xor_false, Bool.xor_true,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, mul_one, one_mul]
  · exact hω_mul
  · exact hω_mul
  · calc (-Complex.I) * (ω * ω) = (-Complex.I) * Complex.I := by rw [hω2]
      _ = 1 := by simp

private theorem eval_placeCnot_conj_not_ctrl {N : ℕ} (c t : Fin N) (h : c ≠ t) (b : Bool)
    (ψ : Qubits N) :
    let Xc : Gate 1 := if b then 1 else Gate.not
    (placeCnot c t h).eval ((placeOne Xc c).eval ψ) =
      (placeOne Xc c).eval ((placeOne Xc t).eval ((placeCnot c t h).eval ψ)) := by
  intro Xc
  have hket (u : Fin N → Bool) :
      (placeCnot c t h).eval ((placeOne Xc c).eval (ket u)) =
        (placeOne Xc c).eval ((placeOne Xc t).eval ((placeCnot c t h).eval (ket u))) := by
    cases b
    · simp only [Xc, Bool.false_eq_true, ↓reduceIte]
      rw [eval_placeNot_ket, eval_placeCnot_ket, eval_placeCnot_ket, eval_placeNot_ket,
        eval_placeNot_ket, Function.update_of_ne h.symm, Function.update_self,
        Function.update_of_ne h, Function.update_self, Function.update_idem,
        Function.update_comm h.symm]
      congr 1; funext j
      by_cases hjt : j = t
      · subst hjt
        simp only [Function.update_self]
        cases u j <;> cases u c <;> rfl
      · by_cases hjc : j = c
        · subst hjc; simp [Function.update_of_ne h, Function.update_self]
        · simp [Function.update_of_ne hjt, Function.update_of_ne hjc]
    · simp only [Xc, ↓reduceIte, eval_placeOne_one]
  rw [← sum_smul_ket ψ, map_sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [map_smul, hket]

private theorem eval_placeCnot_comm_not_tgt {N : ℕ} (c t : Fin N) (h : c ≠ t) (b : Bool)
    (ψ : Qubits N) :
    let Xt : Gate 1 := if b then 1 else Gate.not
    (placeCnot c t h).eval ((placeOne Xt t).eval ψ) =
      (placeOne Xt t).eval ((placeCnot c t h).eval ψ) := by
  intro Xt
  have hket (u : Fin N → Bool) :
      (placeCnot c t h).eval ((placeOne Xt t).eval (ket u)) =
        (placeOne Xt t).eval ((placeCnot c t h).eval (ket u)) := by
    cases b
    · simp only [Xt, Bool.false_eq_true, ↓reduceIte]
      rw [eval_placeNot_ket, eval_placeCnot_ket, eval_placeCnot_ket, eval_placeNot_ket,
        Function.update_of_ne h, Function.update_self, Function.update_self, Function.update_idem,
        Function.update_idem]
      congr 1; funext j
      by_cases hjt : j = t
      · subst hjt; simp only [Function.update_self]; cases u j <;> cases u c <;> rfl
      · simp [Function.update_of_ne hjt]
    · simp only [Xt, ↓reduceIte, eval_placeOne_one]
  rw [← sum_smul_ket ψ, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [map_smul, hket]

private theorem eval_placeCnot_comm_placeOne {N : ℕ} (c t w : Fin N) (h : c ≠ t)
    (hcw : c ≠ w) (htw : t ≠ w) (G : Gate 1) (ψ : Qubits N) :
    (placeCnot c t h).eval ((placeOne G w).eval ψ) =
      (placeOne G w).eval ((placeCnot c t h).eval ψ) := by
  have hket (u : Fin N → Bool) :
      (placeCnot c t h).eval ((placeOne G w).eval (ket u)) =
        (placeOne G w).eval ((placeCnot c t h).eval (ket u)) := by
    rw [eval_placeOne_ket, map_add, map_smul, map_smul, eval_placeCnot_ket, eval_placeCnot_ket,
      eval_placeCnot_ket, eval_placeOne_ket,
      Function.update_of_ne hcw, Function.update_of_ne hcw,
      Function.update_of_ne htw, Function.update_of_ne htw,
      Function.update_of_ne htw.symm,
      Function.update_comm htw, Function.update_comm htw]
  rw [← sum_smul_ket ψ, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [map_smul, hket]

/-- Exact action of `genToffoliCircuit` on any computational basis state `|x⟩`:
flips `t` iff `(x c₀ == b₀ && x c₁ == b₁) ^^ flipTarget`. -/
theorem eval_genToffoliCircuit_ket {N : ℕ} (b₀ b₁ flipTarget : Bool)
    (c₀ c₁ t : Fin N) (h01 : c₀ ≠ c₁) (h0t : c₀ ≠ t) (h1t : c₁ ≠ t) (x : Fin N → Bool) :
    Circuit.eval (genToffoliCircuit b₀ b₁ flipTarget c₀ c₁ t h01 h0t h1t) (ket x) =
      ket (Function.update x t (x t ^^ ((x c₀ == b₀) && (x c₁ == b₁)) ^^ flipTarget)) := by
  let X0 : Gate 1 := if b₀ then 1 else Gate.not
  let X1 : Gate 1 := if b₁ then 1 else Gate.not
  let Xt : Gate 1 := if flipTarget then Gate.not else 1
  have hX0_sq : X0 * X0 = 1 := by cases b₀ <;> simp [X0, not_mul_not]
  have hX1_sq : X1 * X1 = 1 := by cases b₁ <;> simp [X1, not_mul_not]
  have hX0_eval (w : Fin N) (ψ : Qubits N) :
      (placeOne X0 w).eval ((placeOne X0 w).eval ψ) = ψ := by
    rw [← eval_placeOne_mul, hX0_sq, eval_placeOne_one]
  have hX1_eval (w : Fin N) (ψ : Qubits N) :
      (placeOne X1 w).eval ((placeOne X1 w).eval ψ) = ψ := by
    rw [← eval_placeOne_mul, hX1_sq, eval_placeOne_one]
  have hconj (ψ : Qubits N) :
      Circuit.eval (genToffoliCircuit b₀ b₁ flipTarget c₀ c₁ t h01 h0t h1t) ψ =
        (placeOne Xt t).eval ((placeOne X0 c₀).eval ((placeOne X1 c₁).eval
          (Circuit.eval (genToffoliCircuit true true false c₀ c₁ t h01 h0t h1t)
            ((placeOne X1 c₁).eval ((placeOne X0 c₀).eval ψ))))) := by
    unfold genToffoliCircuit
    simp only [↓reduceIte, Bool.false_eq_true, one_mul, mul_one, Circuit.eval_cons,
      Circuit.eval_nil]
    -- Local aliases for CNOT conjugation with `X0`/`X1` so `rw` matches directly.
    have hc1t_ctrl (φ : Qubits N) :
        (placeCnot c₁ t h1t).eval ((placeOne X1 c₁).eval φ) =
          (placeOne X1 c₁).eval ((placeOne X1 t).eval ((placeCnot c₁ t h1t).eval φ)) :=
      eval_placeCnot_conj_not_ctrl c₁ t h1t b₁ φ
    have hc1t_tgt (φ : Qubits N) :
        (placeOne X1 t).eval ((placeCnot c₁ t h1t).eval φ) =
          (placeCnot c₁ t h1t).eval ((placeOne X1 t).eval φ) :=
      (eval_placeCnot_comm_not_tgt c₁ t h1t b₁ φ).symm
    have hc0t_ctrl (φ : Qubits N) :
        (placeCnot c₀ t h0t).eval ((placeOne X0 c₀).eval φ) =
          (placeOne X0 c₀).eval ((placeOne X0 t).eval ((placeCnot c₀ t h0t).eval φ)) :=
      eval_placeCnot_conj_not_ctrl c₀ t h0t b₀ φ
    have hc0t_tgt (φ : Qubits N) :
        (placeOne X0 t).eval ((placeCnot c₀ t h0t).eval φ) =
          (placeCnot c₀ t h0t).eval ((placeOne X0 t).eval φ) :=
      (eval_placeCnot_comm_not_tgt c₀ t h0t b₀ φ).symm
    have hc01_ctrl (φ : Qubits N) :
        (placeCnot c₀ c₁ h01).eval ((placeOne X0 c₀).eval φ) =
          (placeOne X0 c₀).eval ((placeOne X0 c₁).eval ((placeCnot c₀ c₁ h01).eval φ)) :=
      eval_placeCnot_conj_not_ctrl c₀ c₁ h01 b₀ φ
    have hc01_tgt0 (φ : Qubits N) :
        (placeOne X0 c₁).eval ((placeCnot c₀ c₁ h01).eval φ) =
          (placeCnot c₀ c₁ h01).eval ((placeOne X0 c₁).eval φ) :=
      (eval_placeCnot_comm_not_tgt c₀ c₁ h01 b₀ φ).symm
    have hc01_tgt1 (φ : Qubits N) :
        (placeCnot c₀ c₁ h01).eval ((placeOne X1 c₁).eval φ) =
          (placeOne X1 c₁).eval ((placeCnot c₀ c₁ h01).eval φ) :=
      eval_placeCnot_comm_not_tgt c₀ c₁ h01 b₁ φ
    -- Push `X0(c₀)` and `X1(c₁)` outward through the inner standard Toffoli (no outer `X0`/`X1`).
    have hinner :
        (placeCnot c₀ c₁ h01).eval ((placeOne Gate.phaseT⁻¹ c₁).eval ((placeOne Gate.phaseT c₀).eval
          ((placeCnot c₀ c₁ h01).eval ((placeOne (Gate.hadamard * Gate.phaseT) t).eval
            ((placeOne Gate.phaseT c₁).eval ((placeCnot c₀ t h0t).eval
              ((placeOne Gate.phaseT⁻¹ t).eval ((placeCnot c₁ t h1t).eval
                ((placeOne Gate.phaseT t).eval ((placeCnot c₀ t h0t).eval
                  ((placeOne Gate.phaseT⁻¹ t).eval ((placeCnot c₁ t h1t).eval
                    ((placeOne Gate.hadamard t).eval
                      ((placeOne X1 c₁).eval ((placeOne X0 c₀).eval ψ))))))))))))))) =
        (placeOne X1 c₁).eval ((placeOne X0 c₀).eval
          ((placeCnot c₀ c₁ h01).eval ((placeOne (X0 * X1 * Gate.phaseT⁻¹ * X1) c₁).eval
            ((placeOne (X0 * Gate.phaseT * X0) c₀).eval ((placeCnot c₀ c₁ h01).eval
              ((placeOne (Gate.hadamard * Gate.phaseT) t).eval
                ((placeOne (X0 * X1 * Gate.phaseT * X1) c₁).eval ((placeCnot c₀ t h0t).eval
                  ((placeOne (X0 * Gate.phaseT⁻¹) t).eval ((placeCnot c₁ t h1t).eval
                    ((placeOne (X1 * Gate.phaseT) t).eval ((placeCnot c₀ t h0t).eval
                      ((placeOne (X0 * Gate.phaseT⁻¹) t).eval ((placeCnot c₁ t h1t).eval
                        ((placeOne (X1 * Gate.hadamard) t).eval ψ))))))))))))))) := by
      have hT_c1 (φ : Qubits N) :
          (placeOne Gate.phaseT c₁).eval ((placeOne X1 c₁).eval φ) =
            (placeOne X1 c₁).eval ((placeOne (X1 * Gate.phaseT * X1) c₁).eval φ) := by
        rw [← eval_placeOne_mul, ← eval_placeOne_mul,
          show X1 * (X1 * Gate.phaseT * X1) = Gate.phaseT * X1 by
            simp only [← mul_assoc, hX1_sq, one_mul]]
      have hT_c0 (φ : Qubits N) :
          (placeOne Gate.phaseT c₀).eval ((placeOne X0 c₀).eval φ) =
            (placeOne X0 c₀).eval ((placeOne (X0 * Gate.phaseT * X0) c₀).eval φ) := by
        rw [← eval_placeOne_mul, ← eval_placeOne_mul,
          show X0 * (X0 * Gate.phaseT * X0) = Gate.phaseT * X0 by
            simp only [← mul_assoc, hX0_sq, one_mul]]
      have hTdag_c1 (φ : Qubits N) :
          (placeOne Gate.phaseT⁻¹ c₁).eval ((placeOne X1 c₁).eval φ) =
            (placeOne X1 c₁).eval ((placeOne (X1 * Gate.phaseT⁻¹ * X1) c₁).eval φ) := by
        rw [← eval_placeOne_mul, ← eval_placeOne_mul,
          show X1 * (X1 * Gate.phaseT⁻¹ * X1) = Gate.phaseT⁻¹ * X1 by
            simp only [← mul_assoc, hX1_sq, one_mul]]
      conv_lhs =>
        -- Step 1: commute `X1(c₁)`, `X0(c₀)` past `H(t)`
        rw [eval_placeOne_comm_of_ne h1t X1 Gate.hadamard,
          eval_placeOne_comm_of_ne h0t X0 Gate.hadamard]
        -- Step 2: push `X1(c₁)` past `CNOT(c₁, t)` (emits `X1(t)`), `X0(c₀)` commutes
        rw [hc1t_ctrl, hc1t_tgt,
          eval_placeOne_comm_of_ne h0t X0 X1,
          eval_placeCnot_comm_placeOne c₁ t c₀ h1t h01.symm h0t.symm X0,
          ← eval_placeOne_mul]
        -- Step 3: commute `X1(c₁)`, `X0(c₀)` past `T⁻¹(t)`
        rw [eval_placeOne_comm_of_ne h1t X1 Gate.phaseT⁻¹,
          eval_placeOne_comm_of_ne h0t X0 Gate.phaseT⁻¹]
        -- Step 4: push `X0(c₀)` past `CNOT(c₀, t)` (emits `X0(t)`)
        rw [eval_placeOne_comm_of_ne h01 X0 X1,
          hc0t_ctrl, hc0t_tgt,
          eval_placeOne_comm_of_ne h1t X1 X0,
          eval_placeCnot_comm_placeOne c₀ t c₁ h0t h01 h1t.symm X1,
          ← eval_placeOne_mul]
        -- Step 5: commute `X0(c₀)`, `X1(c₁)` past `T(t)`
        rw [eval_placeOne_comm_of_ne h0t X0 Gate.phaseT,
          eval_placeOne_comm_of_ne h1t X1 Gate.phaseT]
        -- Step 6: push `X1(c₁)` past `CNOT(c₁, t)` (emits `X1(t)`)
        rw [eval_placeOne_comm_of_ne h01.symm X1 X0,
          hc1t_ctrl, hc1t_tgt,
          eval_placeOne_comm_of_ne h0t X0 X1,
          eval_placeCnot_comm_placeOne c₁ t c₀ h1t h01.symm h0t.symm X0,
          ← eval_placeOne_mul]
        -- Step 7: commute `X1(c₁)`, `X0(c₀)` past `T⁻¹(t)`
        rw [eval_placeOne_comm_of_ne h1t X1 Gate.phaseT⁻¹,
          eval_placeOne_comm_of_ne h0t X0 Gate.phaseT⁻¹]
        -- Step 8: push `X0(c₀)` past `CNOT(c₀, t)` (emits `X0(t)`)
        rw [eval_placeOne_comm_of_ne h01 X0 X1,
          hc0t_ctrl, hc0t_tgt,
          eval_placeOne_comm_of_ne h1t X1 X0,
          eval_placeCnot_comm_placeOne c₀ t c₁ h0t h01 h1t.symm X1,
          ← eval_placeOne_mul]
        -- Step 9a (`T(c₁)`): commute `X0(c₀)` past `T(c₁)`, conjugate `T(c₁)` by `X1(c₁)`
        rw [eval_placeOne_comm_of_ne h01 X0 Gate.phaseT, hT_c1]
        -- Step 9b (`(H * T)(t)`): commute `X0(c₀)` and `X1(c₁)` past `(H * T)(t)`
        rw [eval_placeOne_comm_of_ne h0t X0 (Gate.hadamard * Gate.phaseT),
          eval_placeOne_comm_of_ne h1t X1 (Gate.hadamard * Gate.phaseT)]
        -- Step 10 (`CNOT(c₀, c₁)`): swap to `X1(c₁)` outside `X0(c₀)`, push past `CNOT(c₀, c₁)`
        rw [eval_placeOne_comm_of_ne h01.symm X1 X0,
          hc01_tgt1, hc01_ctrl, hc01_tgt0]
        -- Push `X0(c₁)` down past `(H*T)(t)` and merge with `X1 * T * X1` on `c₁`
        rw [← eval_placeOne_comm_of_ne h1t X0 (Gate.hadamard * Gate.phaseT),
          ← eval_placeOne_mul X0 (X1 * Gate.phaseT * X1) c₁,
          show X0 * (X1 * Gate.phaseT * X1) = X0 * X1 * Gate.phaseT * X1 by simp only [mul_assoc]]
        -- Step 11a (`T(c₀)`): commute `X1(c₁)` past `T(c₀)`, conjugate `T(c₀)` by `X0(c₀)`
        rw [eval_placeOne_comm_of_ne h01.symm X1 Gate.phaseT, hT_c0]
        -- Step 11b (`T⁻¹(c₁)`): swap to `X0(c₀)` outside `X1(c₁)`, commute past `T⁻¹(c₁)`
        rw [eval_placeOne_comm_of_ne h01 X0 X1,
          eval_placeOne_comm_of_ne h01 X0 Gate.phaseT⁻¹, hTdag_c1]
        -- Step 12 (`CNOT(c₀, c₁)`): swap to `X1(c₁)` outside `X0(c₀)`, push past `CNOT(c₀, c₁)`
        rw [eval_placeOne_comm_of_ne h01.symm X1 X0,
          hc01_tgt1, hc01_ctrl, hc01_tgt0]
        -- Merge `X0(c₁)` before step 12 with `X1 * T⁻¹ * X1` on `c₁`
        rw [← eval_placeOne_mul X0 (X1 * Gate.phaseT⁻¹ * X1) c₁,
          show X0 * (X1 * Gate.phaseT⁻¹ * X1) = X0 * X1 * Gate.phaseT⁻¹ * X1 by
            simp only [mul_assoc]]
    symm
    rw [hinner, hX1_eval c₁, hX0_eval c₀]
    -- Push `Xt(t)` down past steps 12, 11b, 11a, 10 to merge with `(H*T)(t)`
    rw [← eval_placeCnot_comm_placeOne c₀ c₁ t h01 h0t h1t Xt,
      eval_placeOne_comm_of_ne h1t (X0 * X1 * Gate.phaseT⁻¹ * X1) Xt,
      eval_placeOne_comm_of_ne h0t (X0 * Gate.phaseT * X0) Xt,
      ← eval_placeCnot_comm_placeOne c₀ c₁ t h01 h0t h1t Xt,
      ← eval_placeOne_mul Xt (Gate.hadamard * Gate.phaseT) t,
      show Xt * (Gate.hadamard * Gate.phaseT) = Xt * Gate.hadamard * Gate.phaseT by
        simp only [mul_assoc]]
  rw [hconj]
  have hX_ket (b : Bool) (w : Fin N) (u : Fin N → Bool) :
      (placeOne (if b then 1 else Gate.not) w).eval (ket u) =
        ket (Function.update u w (u w == b)) := by
    cases b
    · rw [ite_eq_right Bool.false_ne_true, eval_placeNot_ket]
      have hbf : (!u w) = (u w == false) := by cases u w <;> rfl
      rw [hbf]
    · rw [ite_eq_left rfl, eval_placeOne_one]
      have hbt : u w = (u w == true) := by cases u w <;> rfl
      rw [← hbt, Function.update_eq_self]
  have hXt_ket (u : Fin N → Bool) :
      (placeOne Xt t).eval (ket u) = ket (Function.update u t (u t ^^ flipTarget)) := by
    cases flipTarget
    · simp [Xt, eval_placeOne_one]
    · simp [Xt, eval_placeNot_ket]
  rw [hX_ket b₀ c₀ x, hX_ket b₁ c₁, eval_stdToffoli_ket c₀ c₁ t h01 h0t h1t,
    hX_ket b₁ c₁, hX_ket b₀ c₀, hXt_ket]
  congr 1; funext j
  by_cases hjt : j = t
  · subst hjt
    simp [Function.update_of_ne h0t, Function.update_of_ne h1t, Function.update_of_ne h0t.symm,
      Function.update_of_ne h1t.symm, Function.update_of_ne h01, Function.update_of_ne h01.symm,
      Function.update_self]
  · by_cases hj0 : j = c₀
    · subst hj0
      simp only [Function.update_of_ne h0t, Function.update_self, Function.update_of_ne h01]
      cases b₀ <;> cases x j <;> rfl
    · by_cases hj1 : j = c₁
      · subst hj1
        simp only [Function.update_of_ne h1t, Function.update_of_ne h01.symm, Function.update_self]
        cases b₁ <;> cases x j <;> rfl
      · simp [Function.update_of_ne hjt, Function.update_of_ne hj0, Function.update_of_ne hj1]

private lemma isOver_tail {N : ℕ} {g : PlacedGate N} {rest : Circuit N}
    (hC : Circuit.IsOver elementaryGateSet (g :: rest)) :
    Circuit.IsOver elementaryGateSet rest :=
  fun g' hg' ↦ hC g' (List.mem_cons_of_mem _ hg')

/-- Generic control functor: given any elementary circuit `C` on `N` qubits not touching wire
`ctrl`, produces an elementary circuit `controlCircuit b ctrl C ...` with `0` extra ancillas,
`4 * oneQubitCount C + 8 * cnotCount C` single-qubit gates, and
`2 * oneQubitCount C + 6 * cnotCount C` CNOTs that applies `C` iff `x ctrl = b`. -/
noncomputable def controlCircuit {N : ℕ} (b : Bool) (ctrl : Fin N) (C : Circuit N)
    (hC : C.IsOver elementaryGateSet) (hctrl : ∀ g ∈ C, ∀ i, g.wires i ≠ ctrl) : Circuit N :=
  match C with
  | [] => []
  | g :: rest =>
      let head : Circuit N :=
        if h1 : g.arity = 1 then
          ctrlOneCircuit b (h1 ▸ g.gate) ctrl (g.wires ⟨0, by omega⟩)
            (hctrl g List.mem_cons_self ⟨0, by omega⟩).symm
        else if h2 : g.arity = 2 then
          genToffoliCircuit b true false ctrl
            (g.wires ⟨0, by omega⟩) (g.wires ⟨1, by omega⟩)
            (hctrl g List.mem_cons_self ⟨0, by omega⟩).symm
            (hctrl g List.mem_cons_self ⟨1, by omega⟩).symm
            (fun heq ↦ by
              have := g.wires.injective heq
              simp at this)
        else []
      head ++ controlCircuit b ctrl rest (isOver_tail hC)
        (fun g' hg' i ↦ hctrl g' (List.mem_cons_of_mem _ hg') i)

theorem isOver_elementary_controlCircuit {N : ℕ} (b : Bool) (ctrl : Fin N) (C : Circuit N)
    (hC : C.IsOver elementaryGateSet) (hctrl : ∀ g ∈ C, ∀ i, g.wires i ≠ ctrl) :
    (controlCircuit b ctrl C hC hctrl).IsOver elementaryGateSet := by
  induction C with
  | nil => intro g hg; cases hg
  | cons g rest ih =>
    unfold controlCircuit
    refine isOver_append ?_ (ih _ _)
    split_ifs
    · exact isOver_elementary_ctrlOneCircuit _ _ _ _ _
    · exact isOver_elementary_genToffoliCircuit _ _ _ _ _ _ _ _ _
    · intro g' hg'; cases hg'

theorem oneQubitCount_controlCircuit {N : ℕ} (b : Bool) (ctrl : Fin N) (C : Circuit N)
    (hC : C.IsOver elementaryGateSet) (hctrl : ∀ g ∈ C, ∀ i, g.wires i ≠ ctrl) :
    oneQubitCount (controlCircuit b ctrl C hC hctrl) =
      4 * oneQubitCount C + 8 * cnotCount C := by
  induction C with
  | nil => simp [controlCircuit]
  | cons g rest ih =>
    unfold controlCircuit
    rw [oneQubitCount_append, ih, oneQubitCount_cons, cnotCount_cons]
    have hg := (mem_elementaryGateSet_iff _).mp (hC g List.mem_cons_self)
    rcases hg with h1 | ⟨h2, _⟩
    · dsimp only at h1
      simp only [h1, ↓reduceDIte, oneQubitCount_ctrlOneCircuit, show ¬(1 = 2) by omega, ↓reduceIte]
      omega
    · dsimp only at h2
      simp only [h2, show ¬(2 = 1) by omega, ↓reduceDIte, oneQubitCount_genToffoliCircuit,
        ↓reduceIte]
      omega

theorem cnotCount_controlCircuit {N : ℕ} (b : Bool) (ctrl : Fin N) (C : Circuit N)
    (hC : C.IsOver elementaryGateSet) (hctrl : ∀ g ∈ C, ∀ i, g.wires i ≠ ctrl) :
    cnotCount (controlCircuit b ctrl C hC hctrl) =
      2 * oneQubitCount C + 6 * cnotCount C := by
  induction C with
  | nil => simp [controlCircuit]
  | cons g rest ih =>
    unfold controlCircuit
    rw [cnotCount_append, ih, oneQubitCount_cons, cnotCount_cons]
    have hg := (mem_elementaryGateSet_iff _).mp (hC g List.mem_cons_self)
    rcases hg with h1 | ⟨h2, _⟩
    · dsimp only at h1
      simp only [h1, ↓reduceDIte, cnotCount_ctrlOneCircuit, show ¬(1 = 2) by omega, ↓reduceIte]
      omega
    · dsimp only at h2
      simp only [h2, show ¬(2 = 1) by omega, ↓reduceDIte, cnotCount_genToffoliCircuit,
        ↓reduceIte]
      omega

/-- Exact action of `controlCircuit`: leaves `|ψ⟩` untouched when `x ctrl ≠ b` and runs `C`
when `x ctrl = b`, for any computational basis state `|x⟩`. -/
theorem eval_controlCircuit_ket {N : ℕ} (b : Bool) (ctrl : Fin N) (C : Circuit N)
    (hC : C.IsOver elementaryGateSet) (hctrl : ∀ g ∈ C, ∀ i, g.wires i ≠ ctrl)
    (x : Fin N → Bool) :
    Circuit.eval (controlCircuit b ctrl C hC hctrl) (ket x) =
      if x ctrl = b then Circuit.eval C (ket x) else ket x := by
  suffices hgen : ∀ (b₀ : Bool) (ψ : Qubits N),
      (∀ y, y ctrl ≠ b₀ → ψ.ofLp y = 0) →
      Circuit.eval (controlCircuit b ctrl C hC hctrl) ψ =
        if b₀ = b then Circuit.eval C ψ else ψ by
    exact hgen (x ctrl) (ket x) fun y hy ↦ by
      rw [ket_apply, ite_eq_right]
      intro h; exact hy (congrFun h ctrl)
  intro b₀
  induction C with
  | nil =>
    intro ψ _
    simp [controlCircuit]
  | cons g rest ih =>
    intro ψ hψ
    have hhead :
        ∀ (u : Fin N → Bool),
          let head : Circuit N :=
            if h1 : g.arity = 1 then
              ctrlOneCircuit b (h1 ▸ g.gate) ctrl (g.wires ⟨0, by omega⟩)
                (hctrl g List.mem_cons_self ⟨0, by omega⟩).symm
            else if h2 : g.arity = 2 then
              genToffoliCircuit b true false ctrl
                (g.wires ⟨0, by omega⟩) (g.wires ⟨1, by omega⟩)
                (hctrl g List.mem_cons_self ⟨0, by omega⟩).symm
                (hctrl g List.mem_cons_self ⟨1, by omega⟩).symm
                (fun heq ↦ by have := g.wires.injective heq; simp at this)
            else []
          Circuit.eval head (ket u) = if u ctrl = b then g.eval (ket u) else ket u := by
      intro u
      rcases (mem_elementaryGateSet_iff _).mp (hC g List.mem_cons_self) with h1 | ⟨h2, hc⟩
      · dsimp only at h1
        simp only [h1, ↓reduceDIte, eval_ctrlOneCircuit_ket]
        have hgeq := placedGate_eq_placeOne g h1
        rw [show g.eval (ket u) = (placeOne (h1 ▸ g.gate) (g.wires ⟨0, by omega⟩)).eval (ket u) from
          congrArg (fun p : PlacedGate N ↦ p.eval (ket u)) hgeq]
      · dsimp only at h2 hc
        simp only [h2, show ¬(2 = 1) by omega, ↓reduceDIte, eval_genToffoliCircuit_ket]
        have hgeq := placedGate_eq_placeCnot g h2 hc
        rw [show g.eval (ket u) =
            (placeCnot (g.wires ⟨0, by omega⟩) (g.wires ⟨1, by omega⟩)
              (fun heq ↦ by have := g.wires.injective heq; simp at this)).eval (ket u) from
          congrArg (fun p : PlacedGate N ↦ p.eval (ket u)) hgeq, eval_placeCnot_ket]
        by_cases huc : u ctrl = b
        · simp [huc]
        · simp [huc, beq_false_of_ne huc]
    have hhead_ψ :
        let head : Circuit N :=
          if h1 : g.arity = 1 then
            ctrlOneCircuit b (h1 ▸ g.gate) ctrl (g.wires ⟨0, by omega⟩)
              (hctrl g List.mem_cons_self ⟨0, by omega⟩).symm
          else if h2 : g.arity = 2 then
            genToffoliCircuit b true false ctrl
              (g.wires ⟨0, by omega⟩) (g.wires ⟨1, by omega⟩)
              (hctrl g List.mem_cons_self ⟨0, by omega⟩).symm
              (hctrl g List.mem_cons_self ⟨1, by omega⟩).symm
              (fun heq ↦ by have := g.wires.injective heq; simp at this)
          else []
        Circuit.eval head ψ = if b₀ = b then g.eval ψ else ψ := by
      intro head
      rw [← sum_smul_ket ψ, map_sum]
      by_cases hb : b₀ = b
      · rw [ite_eq_left hb, map_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [map_smul, map_smul]
        by_cases huc : u ctrl = b₀
        · rw [hhead u, ite_eq_left (huc.trans hb)]
        · rw [hψ u huc, zero_smul, zero_smul]
      · rw [ite_eq_right hb]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [map_smul]
        by_cases huc : u ctrl = b₀
        · rw [hhead u, ite_eq_right (by rw [huc]; exact hb)]
        · rw [hψ u huc, zero_smul, zero_smul]
    have hsupp_g : ∀ y, y ctrl ≠ b₀ → (g.eval ψ).ofLp y = 0 := by
      intro y hy
      rw [PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hz : z ctrl = b₀
      · have hne : y ctrl ≠ z ctrl := by rw [hz]; exact hy
        rw [PlacedGate.matrix_apply, ite_eq_right]
        · simp
        · intro hall
          exact hne (hall ctrl fun ⟨i, hi⟩ ↦ hctrl g List.mem_cons_self i hi)
      · rw [hψ z hz, mul_zero]
    unfold controlCircuit
    rw [Circuit.eval_append, hhead_ψ]
    by_cases hb : b₀ = b
    · rw [ite_eq_left hb, ite_eq_left hb, Circuit.eval_cons, ih _ _ (g.eval ψ) hsupp_g,
        ite_eq_left hb]
    · rw [ite_eq_right hb, ite_eq_right hb, ih _ _ ψ hψ, ite_eq_right hb]

end Papers.arxiv_2411_01131
