module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Grier, Jackson Morris, "Quantum
   Threshold is Powerful", arXiv:2411.04953, https://arxiv.org/abs/2411.04953. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04953.Substitution
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Single-Qubit Euler Decomposition and Multi-Controlled Gate Synthesis

This module proves exact zero-ancilla universality of single-qubit gates together with `CNOT`
(Barenco–Bennett–Cleve–DiVincenzo–Margolus–Shor–Sleator–Smolin–Weinfurter 1995; Nielsen–Chuang
Ch. 4):

1. Every single-qubit gate `V : Gate 1` admits an Euler `ZYZ` factorization
   `V = gPhase α * rotZ β * rotY γ * rotZ δ` and a unitary square root `W * W = V`.
2. Every controlled single-qubit gate `Gate.controlled V` is realized with `2` `CNOT`s and
   single-qubit gates (zero ancillas).
3. Every multi-controlled single-qubit gate `multiControlled m V` is realized with zero ancillas
   over any gate set supporting `CNOT`.
4. Every unitary `U : Gate k` factors as a product of at most `2^k * (2^k - 1) / 2 + 2^k`
   two-level unitaries, yielding exact zero-ancilla synthesis over any gate set with `HasCNOT`
   (with uniform constant depth and size bounds for every fixed `k`, in particular `k = 2`).
5. Resulting complexity-class inclusions: `QNC i ⊆ QAC i ⊆ QTC i` and
   `BQNC i ⊆ BQAC i ⊆ BQTC i`.

## Main definitions

* `gPhase`, `rotZ`, `rotY`, `phaseGate1U`: single-qubit rotation and phase gates.
* `multiControlled`, `twoLevelGate`: multi-controlled and two-level unitary gates.

## Main results

* `u2_euler_decomp`, `exists_sq_eq_gate1`: exact `U(2)` Euler factorization and square roots.
* `exists_exact_controlled_gate1`, `exists_exact_multiControlled`: exact zero-ancilla controlled
  single-qubit synthesis over `{1-qubit, CNOT}`.
* `exists_exact_of_hasCNOT`: exact zero-ancilla synthesis of arbitrary `U : Gate k` with uniform
  depth/size bounds depending only on `k`.
* `boundedErrorClass_subset_of_exact_gate_sim`: exact gate simulation yields bounded-error class
  inclusion without amplification.
* `qnc_subset_qac`, `qac_subset_qtc`, `bqnc_subset_bqac`, `bqac_subset_bqtc`: standard quantum
  circuit class inclusions.
-/

public section

namespace Papers.arxiv_2411_04953

open Cslib.Quantum Matrix

/-! ### Single-Qubit Rotations, Euler ZYZ Factorization, and Square Roots -/

/-- Single-qubit computational basis bitstring `|b⟩ : Fin 1 → Bool`. -/
abbrev qubitBit (b : Bool) : Fin 1 → Bool := fun _ => b

/-- Single-qubit computational basis state `|0⟩` as a function `Fin 1 → Bool`. -/
abbrev b0 : Fin 1 → Bool := qubitBit false

/-- Single-qubit computational basis state `|1⟩` as a function `Fin 1 → Bool`. -/
abbrev b1 : Fin 1 → Bool := qubitBit true

theorem b0_apply (i : Fin 1) : b0 i = false := rfl

theorem b1_apply (i : Fin 1) : b1 i = true := rfl

theorem b0_ne_b1 : b0 ≠ b1 := fun h => by
  have := congrFun h 0; exact Bool.false_ne_true this

theorem gate_not_b0_b0 : (Gate.not : Matrix _ _ ℂ) b0 b0 = 0 := by
  rw [Gate.not_apply, ite_eq_right fun h => by
    have := congrFun h 0; simp [b0_apply] at this]

theorem gate_not_b0_b1 : (Gate.not : Matrix _ _ ℂ) b0 b1 = 1 := by
  rw [Gate.not_apply]; exact ite_eq_left (funext fun _ => rfl)

theorem gate_not_b1_b0 : (Gate.not : Matrix _ _ ℂ) b1 b0 = 1 := by
  rw [Gate.not_apply]; exact ite_eq_left (funext fun _ => rfl)

theorem gate_not_b1_b1 : (Gate.not : Matrix _ _ ℂ) b1 b1 = 0 := by
  rw [Gate.not_apply, ite_eq_right fun h => by
    have := congrFun h 0; simp [b1_apply] at this]

theorem fin1_bool_eq (w : Fin 1 → Bool) : w = if w 0 then b1 else b0 := by
  funext i; rw [Subsingleton.elim i 0]; cases w 0 <;> rfl

/-- Helper constructor for a `1`-qubit unitary from its 4 matrix entries `(a, b; c, d)`. -/
noncomputable def mkGate1 (a b c d : ℂ)
    (h00 : a * star a + b * star b = 1) (h01 : a * star c + b * star d = 0)
    (h10 : c * star a + d * star b = 0) (h11 : c * star c + d * star d = 1) : Gate 1 :=
  ⟨Matrix.of fun y x => if y 0 then (if x 0 then d else c) else (if x 0 then b else a), by
    rw [mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : (∑ z : Fin 1 → Bool,
        (Matrix.of fun y x : Fin 1 → Bool =>
            if y 0 then (if x 0 then d else c) else (if x 0 then b else a)) y z *
          (star (Matrix.of fun y x : Fin 1 → Bool =>
            if y 0 then (if x 0 then d else c) else (if x 0 then b else a))) z x) =
        (if y 0 then c else a) * star (if x 0 then c else a) +
        (if y 0 then d else b) * star (if x 0 then d else b) := by
      have h01' : b0 ≠ b1 := b0_ne_b1
      rw [Finset.sum_eq_add b0 b1 h01']
      · simp [Matrix.star_apply, b0, b1, qubitBit]
      · intro z _ ⟨hz0, hz1⟩
        exfalso; cases hz : z 0
        · exact hz0 (by rw [fin1_bool_eq z, hz]; rfl)
        · exact hz1 (by rw [fin1_bool_eq z, hz]; rfl)
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    have hyx : y = x ↔ y 0 = x 0 :=
      ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Subsingleton.elim i 0]; exact h⟩
    rw [if_congr hyx rfl rfl]
    cases hy0 : y 0 <;> cases hx0 : x 0
    · simpa [hy0, hx0] using h00
    · simpa [hy0, hx0] using h01
    · simpa [hy0, hx0] using h10
    · simpa [hy0, hx0] using h11⟩

theorem mkGate1_apply (a b c d : ℂ) (h00 h01 h10 h11) (y x : Fin 1 → Bool) :
    (mkGate1 a b c d h00 h01 h10 h11 : Matrix _ _ ℂ) y x =
      if y 0 then (if x 0 then d else c) else (if x 0 then b else a) := by
  unfold mkGate1; rfl

theorem exp_mul_star_exp (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) * star (Complex.exp ((θ : ℂ) * Complex.I)) = 1 := by
  rw [RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    ← Complex.exp_add]
  have h : (θ : ℂ) * Complex.I + (θ : ℂ) * -Complex.I = 0 := by ring
  rw [h, Complex.exp_zero]

/-- Single-qubit global phase gate `e^{i α} I`. -/
noncomputable def gPhase (α : ℝ) : Gate 1 :=
  mkGate1 (Complex.exp ((α : ℂ) * Complex.I)) 0 0 (Complex.exp ((α : ℂ) * Complex.I))
    (by simpa using exp_mul_star_exp α) (by simp) (by simp) (by simpa using exp_mul_star_exp α)

/-- Single-qubit `Z`-rotation `diag(e^{-i θ / 2}, e^{i θ / 2})`. -/
noncomputable def rotZ (θ : ℝ) : Gate 1 :=
  mkGate1 (Complex.exp ((-(θ / 2) : ℝ) * Complex.I)) 0 0
    (Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I))
    (by simpa using exp_mul_star_exp (-(θ / 2))) (by simp) (by simp)
    (by simpa using exp_mul_star_exp (θ / 2))

/-- Single-qubit `Y`-rotation `[[cos(θ/2), -sin(θ/2)], [sin(θ/2), cos(θ/2)]]`. -/
noncomputable def rotY (θ : ℝ) : Gate 1 :=
  mkGate1 (Real.cos (θ / 2)) (-Real.sin (θ / 2)) (Real.sin (θ / 2)) (Real.cos (θ / 2))
    (by
      simp only [RCLike.star_def, map_neg, Complex.conj_ofReal, neg_mul_neg, ← Complex.ofReal_mul,
        ← Complex.ofReal_add]
      have := Real.cos_sq_add_sin_sq (θ / 2)
      rw [sq, sq] at this; exact_mod_cast this)
    (by simp only [RCLike.star_def, Complex.conj_ofReal]; ring)
    (by simp only [RCLike.star_def, map_neg, Complex.conj_ofReal]; ring)
    (by
      simp only [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_add]
      have := Real.sin_sq_add_cos_sq (θ / 2)
      rw [sq, sq] at this; exact_mod_cast this)

/-- Single-qubit diagonal phase gate `diag(1, e^{i α})`. -/
noncomputable def phaseGate1U (α : ℝ) : Gate 1 :=
  mkGate1 1 0 0 (Complex.exp ((α : ℂ) * Complex.I))
    (by simp) (by simp) (by simp) (by simpa using exp_mul_star_exp α)

theorem gate1_mul_apply (U V : Gate 1) (y x : Fin 1 → Bool) :
    ((U * V : Gate 1) : Matrix _ _ ℂ) y x =
      (U : Matrix _ _ ℂ) y b0 * (V : Matrix _ _ ℂ) b0 x +
      (U : Matrix _ _ ℂ) y b1 * (V : Matrix _ _ ℂ) b1 x := by
  rw [Submonoid.coe_mul, Matrix.mul_apply]
  have h01' : b0 ≠ b1 := b0_ne_b1
  rw [Finset.sum_eq_add b0 b1 h01']
  · intro z _ ⟨hz0, hz1⟩
    exfalso; cases hz : z 0
    · exact hz0 (by rw [fin1_bool_eq z, hz]; rfl)
    · exact hz1 (by rw [fin1_bool_eq z, hz]; rfl)
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem gate1_ext {U V : Gate 1}
    (h00 : (U : Matrix _ _ ℂ) b0 b0 = (V : Matrix _ _ ℂ) b0 b0)
    (h01 : (U : Matrix _ _ ℂ) b0 b1 = (V : Matrix _ _ ℂ) b0 b1)
    (h10 : (U : Matrix _ _ ℂ) b1 b0 = (V : Matrix _ _ ℂ) b1 b0)
    (h11 : (U : Matrix _ _ ℂ) b1 b1 = (V : Matrix _ _ ℂ) b1 b1) : U = V := by
  apply Subtype.ext; ext y x
  rw [fin1_bool_eq y, fin1_bool_eq x]
  cases y 0 <;> cases x 0 <;> assumption

private theorem gPhase_mul (α β : ℝ) : gPhase α * gPhase β = gPhase (α + β) := by
  apply gate1_ext <;>
    simp only [gate1_mul_apply, gPhase, mkGate1_apply, b0, b1, qubitBit,
      Bool.false_eq_true, ↓reduceIte,
      mul_zero, zero_mul, add_zero, zero_add, ← Complex.exp_add]
  · congr 1; push_cast; ring
  · congr 1; push_cast; ring

private theorem rotZ_mul (θ₁ θ₂ : ℝ) : rotZ θ₁ * rotZ θ₂ = rotZ (θ₁ + θ₂) := by
  apply gate1_ext <;>
    simp only [gate1_mul_apply, rotZ, mkGate1_apply, b0, b1, qubitBit,
      Bool.false_eq_true, ↓reduceIte,
      mul_zero, zero_mul, add_zero, zero_add, ← Complex.exp_add]
  · congr 1; push_cast; ring
  · congr 1; push_cast; ring

private theorem rotZ_zero : rotZ 0 = 1 := by
  apply gate1_ext
  · simp [rotZ, mkGate1_apply, b0_apply]
  · simp [rotZ, mkGate1_apply, b0_apply, b1_apply, b0_ne_b1]
  · simp [rotZ, mkGate1_apply, b0_apply, b1_apply, b0_ne_b1.symm]
  · simp [rotZ, mkGate1_apply, b1_apply]

private theorem rotY_mul (θ₁ θ₂ : ℝ) : rotY θ₁ * rotY θ₂ = rotY (θ₁ + θ₂) := by
  apply gate1_ext <;>
    simp only [gate1_mul_apply, rotY, mkGate1_apply, b0, b1, qubitBit,
      Bool.false_eq_true, ↓reduceIte]
  · have h := Real.cos_add (θ₁ / 2) (θ₂ / 2)
    rw [show θ₁ / 2 + θ₂ / 2 = (θ₁ + θ₂) / 2 by ring] at h
    push_cast [h]; ring
  · have h := Real.sin_add (θ₁ / 2) (θ₂ / 2)
    rw [show θ₁ / 2 + θ₂ / 2 = (θ₁ + θ₂) / 2 by ring] at h
    push_cast [h]; ring
  · have h := Real.sin_add (θ₁ / 2) (θ₂ / 2)
    rw [show θ₁ / 2 + θ₂ / 2 = (θ₁ + θ₂) / 2 by ring] at h
    push_cast [h]; ring
  · have h := Real.cos_add (θ₁ / 2) (θ₂ / 2)
    rw [show θ₁ / 2 + θ₂ / 2 = (θ₁ + θ₂) / 2 by ring] at h
    push_cast [h]; ring

private theorem rotY_zero : rotY 0 = 1 := by
  apply gate1_ext
  · simp [rotY, mkGate1_apply, b0_apply]
  · simp [rotY, mkGate1_apply, b0_apply, b1_apply, b0_ne_b1]
  · simp [rotY, mkGate1_apply, b0_apply, b1_apply, b0_ne_b1.symm]
  · simp [rotY, mkGate1_apply, b1_apply]

private theorem not_conj_rotZ (θ : ℝ) : Gate.not * rotZ θ * Gate.not = rotZ (-θ) := by
  have h01 : b0 ≠ b1 := b0_ne_b1
  apply gate1_ext <;>
    simp only [gate1_mul_apply, rotZ, mkGate1_apply, Gate.not_apply, b0, b1, qubitBit,
      Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte, h01, h01.symm,
      mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add]
  · congr 1; push_cast; ring
  · congr 1; push_cast; ring

private theorem not_conj_rotY (θ : ℝ) : Gate.not * rotY θ * Gate.not = rotY (-θ) := by
  have h01 : b0 ≠ b1 := b0_ne_b1
  apply gate1_ext <;>
    simp only [gate1_mul_apply, rotY, mkGate1_apply, Gate.not_apply, b0, b1, qubitBit,
      Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte, h01, h01.symm,
      mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add]
  · rw [show -θ / 2 = -(θ / 2) by ring, Real.cos_neg]
  · rw [show -θ / 2 = -(θ / 2) by ring, Real.sin_neg]; simp
  · rw [show -θ / 2 = -(θ / 2) by ring, Real.sin_neg]; simp
  · rw [show -θ / 2 = -(θ / 2) by ring, Real.cos_neg]

/-- **Euler `ZYZ` decomposition for `U(2)`**: every single-qubit gate `V : Gate 1` factors as
`gPhase α * rotZ β * rotY γ * rotZ δ`. -/
theorem u2_euler_decomp (V : Gate 1) :
    ∃ α β γ δ : ℝ, V = gPhase α * rotZ β * rotY γ * rotZ δ := by
  let a : ℂ := (V : Matrix _ _ ℂ) b0 b0
  let b : ℂ := (V : Matrix _ _ ℂ) b0 b1
  let c : ℂ := (V : Matrix _ _ ℂ) b1 b0
  let d : ℂ := (V : Matrix _ _ ℂ) b1 b1
  have h01 : b0 ≠ b1 := b0_ne_b1
  have hVV : (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) * star (V : Matrix _ _ ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp V.2
  have hV'V : star (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) * (V : Matrix _ _ ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp V.2
  have hsum2 (f : (Fin 1 → Bool) → ℂ) : (∑ z : Fin 1 → Bool, f z) = f b0 + f b1 := by
    rw [Finset.sum_eq_add b0 b1 h01]
    · intro z _ ⟨hz0, hz1⟩
      exfalso; cases hz : z 0
      · exact hz0 (by rw [fin1_bool_eq z, hz]; rfl)
      · exact hz1 (by rw [fin1_bool_eq z, hz]; rfl)
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  have hrow0 : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
    have h := congrFun (congrFun hVV b0) b0
    rw [Matrix.mul_apply, Matrix.one_apply_eq, hsum2] at h
    simp only [Matrix.star_apply, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
    exact_mod_cast h
  have hcol0 : ‖a‖ ^ 2 + ‖c‖ ^ 2 = 1 := by
    have h := congrFun (congrFun hV'V b0) b0
    rw [Matrix.mul_apply, Matrix.one_apply_eq, hsum2] at h
    simp only [Matrix.star_apply, RCLike.star_def, Complex.conj_mul'] at h
    exact_mod_cast h
  have hcol1 : ‖b‖ ^ 2 + ‖d‖ ^ 2 = 1 := by
    have h := congrFun (congrFun hV'V b1) b1
    rw [Matrix.mul_apply, Matrix.one_apply_eq, hsum2] at h
    simp only [Matrix.star_apply, RCLike.star_def, Complex.conj_mul'] at h
    exact_mod_cast h
  have horth : star a * b + star c * d = 0 := by
    have h := congrFun (congrFun hV'V b0) b1
    rw [Matrix.mul_apply, Matrix.one_apply_ne h01, hsum2] at h
    simpa [Matrix.star_apply] using h
  have hnorm_ad : ‖a‖ = ‖d‖ :=
    (sq_eq_sq₀ (norm_nonneg a) (norm_nonneg d)).mp (by linarith)
  have hnorm_bc : ‖b‖ = ‖c‖ :=
    (sq_eq_sq₀ (norm_nonneg b) (norm_nonneg c)).mp (by linarith)
  have hprod_entry (α β γ δ : ℝ) :
      ((gPhase α * rotZ β * rotY γ * rotZ δ : Gate 1) : Matrix _ _ ℂ) b0 b0 =
        Complex.exp (((α - β / 2 - δ / 2 : ℝ) : ℂ) * Complex.I) * Real.cos (γ / 2) ∧
      ((gPhase α * rotZ β * rotY γ * rotZ δ : Gate 1) : Matrix _ _ ℂ) b0 b1 =
        -Complex.exp (((α - β / 2 + δ / 2 : ℝ) : ℂ) * Complex.I) * Real.sin (γ / 2) ∧
      ((gPhase α * rotZ β * rotY γ * rotZ δ : Gate 1) : Matrix _ _ ℂ) b1 b0 =
        Complex.exp (((α + β / 2 - δ / 2 : ℝ) : ℂ) * Complex.I) * Real.sin (γ / 2) ∧
      ((gPhase α * rotZ β * rotY γ * rotZ δ : Gate 1) : Matrix _ _ ℂ) b1 b1 =
        Complex.exp (((α + β / 2 + δ / 2 : ℝ) : ℂ) * Complex.I) * Real.cos (γ / 2) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [gate1_mul_apply, gPhase, rotZ, rotY, mkGate1_apply, b0, b1, qubitBit,
        Bool.false_eq_true, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add]
    · rw [mul_right_comm _ (Real.cos (γ / 2) : ℂ), ← Complex.exp_add, ← Complex.exp_add]
      congr 2; push_cast; ring
    · have hr : ∀ u v w t : ℂ, u * v * -w * t = -(u * v * t) * w := fun _ _ _ _ => by ring
      rw [hr, ← Complex.exp_add, ← Complex.exp_add]
      congr 3; push_cast; ring
    · rw [mul_right_comm _ (Real.sin (γ / 2) : ℂ), ← Complex.exp_add, ← Complex.exp_add]
      congr 2; push_cast; ring
    · rw [mul_right_comm _ (Real.cos (γ / 2) : ℂ), ← Complex.exp_add, ← Complex.exp_add]
      congr 2; push_cast; ring
  by_cases ha0 : a = 0
  · have hd0 : d = 0 := by
      have : ‖d‖ = 0 := by rw [← hnorm_ad, ha0, norm_zero]
      exact norm_eq_zero.mp this
    have hnb : ‖b‖ = 1 := (sq_eq_sq₀ (norm_nonneg b) zero_le_one).mp (by
      rw [ha0, norm_zero] at hrow0; linarith)
    have hnc : ‖c‖ = 1 := by rw [← hnorm_bc, hnb]
    let φb := b.arg
    let φc := c.arg
    refine ⟨(φb + Real.pi + φc) / 2, φc - (φb + Real.pi), Real.pi, 0, ?_⟩
    obtain ⟨e00, e01, e10, e11⟩ :=
      hprod_entry ((φb + Real.pi + φc) / 2) (φc - (φb + Real.pi)) Real.pi 0
    apply gate1_ext
    · rw [e00, Real.cos_pi_div_two]; simp [a, ha0]
    · rw [e01, Real.sin_pi_div_two]
      have harg : ((((φb + Real.pi + φc) / 2 - (φc - (φb + Real.pi)) / 2 + 0 / 2 : ℝ) : ℂ) *
          Complex.I) = (φb : ℂ) * Complex.I + (Real.pi : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_pi_mul_I]
      have hb : b = Complex.exp ((φb : ℂ) * Complex.I) := by
        have := Complex.norm_mul_exp_arg_mul_I b
        rw [hnb] at this; simpa [φb] using this.symm
      change b = _; rw [hb]; simp
    · rw [e10, Real.sin_pi_div_two]
      have harg : ((((φb + Real.pi + φc) / 2 + (φc - (φb + Real.pi)) / 2 - 0 / 2 : ℝ) : ℂ) *
          Complex.I) = (φc : ℂ) * Complex.I := by push_cast; ring
      rw [harg]
      have hc : c = Complex.exp ((φc : ℂ) * Complex.I) := by
        have := Complex.norm_mul_exp_arg_mul_I c
        rw [hnc] at this; simpa [φc] using this.symm
      change c = _; rw [hc]; simp
    · rw [e11, Real.cos_pi_div_two]; simp [d, hd0]
  · by_cases hc0 : c = 0
    · have hb0 : b = 0 := by
        have : ‖b‖ = 0 := by rw [hnorm_bc, hc0, norm_zero]
        exact norm_eq_zero.mp this
      have hna : ‖a‖ = 1 := (sq_eq_sq₀ (norm_nonneg a) zero_le_one).mp (by
        rw [hc0, norm_zero] at hcol0; linarith)
      have hnd : ‖d‖ = 1 := by rw [← hnorm_ad, hna]
      let φa := a.arg
      let φd := d.arg
      refine ⟨(φa + φd) / 2, φd - φa, 0, 0, ?_⟩
      obtain ⟨e00, e01, e10, e11⟩ := hprod_entry ((φa + φd) / 2) (φd - φa) 0 0
      apply gate1_ext
      · rw [e00, show (0 : ℝ) / 2 = 0 by norm_num, Real.cos_zero]
        have harg : ((((φa + φd) / 2 - (φd - φa) / 2 - 0 : ℝ) : ℂ) * Complex.I) =
            (φa : ℂ) * Complex.I := by push_cast; ring
        rw [harg]
        have ha' : a = Complex.exp ((φa : ℂ) * Complex.I) := by
          have := Complex.norm_mul_exp_arg_mul_I a
          rw [hna] at this; simpa [φa] using this.symm
        change a = _; rw [ha']; simp
      · rw [e01, show (0 : ℝ) / 2 = 0 by norm_num, Real.sin_zero]; simp [b, hb0]
      · rw [e10, show (0 : ℝ) / 2 = 0 by norm_num, Real.sin_zero]; simp [c, hc0]
      · rw [e11, show (0 : ℝ) / 2 = 0 by norm_num, Real.cos_zero]
        have harg : ((((φa + φd) / 2 + (φd - φa) / 2 + 0 : ℝ) : ℂ) * Complex.I) =
            (φd : ℂ) * Complex.I := by push_cast; ring
        rw [harg]
        have hd' : d = Complex.exp ((φd : ℂ) * Complex.I) := by
          have := Complex.norm_mul_exp_arg_mul_I d
          rw [hnd] at this; simpa [φd] using this.symm
        change d = _; rw [hd']; simp
    · let φa := a.arg
      let φc := c.arg
      let φd := d.arg
      let γ := 2 * Real.arccos ‖a‖
      have hna1 : ‖a‖ ≤ 1 := by nlinarith [norm_nonneg a, sq_nonneg ‖c‖]
      have hcosγ : Real.cos (γ / 2) = ‖a‖ := by
        dsimp only [γ]; rw [mul_div_cancel_left₀ _ two_ne_zero]
        exact Real.cos_arccos (by linarith [norm_nonneg a]) hna1
      have hsinγ : Real.sin (γ / 2) = ‖c‖ := by
        dsimp only [γ]; rw [mul_div_cancel_left₀ _ two_ne_zero, Real.sin_arccos]
        rw [show 1 - ‖a‖ ^ 2 = ‖c‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg c)]
      refine ⟨(φa + φd) / 2, φc - φa, γ, φd - φc, ?_⟩
      obtain ⟨e00, e01, e10, e11⟩ := hprod_entry ((φa + φd) / 2) (φc - φa) γ (φd - φc)
      have ha_pol : a = (‖a‖ : ℂ) * Complex.exp ((φa : ℂ) * Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I a).symm
      have hc_pol : c = (‖c‖ : ℂ) * Complex.exp ((φc : ℂ) * Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I c).symm
      have hd_pol : d = (‖a‖ : ℂ) * Complex.exp ((φd : ℂ) * Complex.I) := by
        rw [hnorm_ad]; exact (Complex.norm_mul_exp_arg_mul_I d).symm
      apply gate1_ext
      · rw [e00, hcosγ]
        have harg : ((((φa + φd) / 2 - (φc - φa) / 2 - (φd - φc) / 2 : ℝ) : ℂ) * Complex.I) =
            (φa : ℂ) * Complex.I := by push_cast; ring
        rw [harg]; change a = _; conv_lhs => rw [ha_pol, mul_comm]
      · rw [e01, hsinγ]
        have harg : ((((φa + φd) / 2 - (φc - φa) / 2 + (φd - φc) / 2 : ℝ) : ℂ) * Complex.I) =
            ((φa + φd - φc : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg]
        have hstar_a : star a = (‖a‖ : ℂ) * Complex.exp (-(φa : ℂ) * Complex.I) := by
          conv_lhs => rw [ha_pol]
          rw [RCLike.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
            Complex.conj_ofReal, Complex.conj_I, mul_neg, ← neg_mul]
        have hstar_c : star c = (‖c‖ : ℂ) * Complex.exp (-(φc : ℂ) * Complex.I) := by
          conv_lhs => rw [hc_pol]
          rw [RCLike.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
            Complex.conj_ofReal, Complex.conj_I, mul_neg, ← neg_mul]
        have hsa_ne : star a ≠ 0 := by simp [ha0]
        apply mul_left_cancel₀ hsa_ne
        have h1 : star a * b = -(star c * d) := eq_neg_of_add_eq_zero_left horth
        change star a * b = _
        rw [h1, hstar_a, hstar_c, hd_pol]
        have hexp : Complex.exp (-(φa : ℂ) * Complex.I) *
            Complex.exp (((φa + φd - φc : ℝ) : ℂ) * Complex.I) =
            Complex.exp (-(φc : ℂ) * Complex.I) * Complex.exp ((φd : ℂ) * Complex.I) := by
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
        calc
          -((‖c‖ : ℂ) * Complex.exp (-(φc : ℂ) * Complex.I) *
              ((‖a‖ : ℂ) * Complex.exp ((φd : ℂ) * Complex.I)))
              = -((‖a‖ : ℂ) * (‖c‖ : ℂ) *
                  (Complex.exp (-(φc : ℂ) * Complex.I) * Complex.exp ((φd : ℂ) * Complex.I))) := by
                ring
          _ = -((‖a‖ : ℂ) * (‖c‖ : ℂ) *
                  (Complex.exp (-(φa : ℂ) * Complex.I) *
                    Complex.exp (((φa + φd - φc : ℝ) : ℂ) * Complex.I))) := by rw [hexp]
          _ = (‖a‖ : ℂ) * Complex.exp (-(φa : ℂ) * Complex.I) *
                (-Complex.exp (((φa + φd - φc : ℝ) : ℂ) * Complex.I) * (‖c‖ : ℂ)) := by ring
      · rw [e10, hsinγ]
        have harg : ((((φa + φd) / 2 + (φc - φa) / 2 - (φd - φc) / 2 : ℝ) : ℂ) * Complex.I) =
            (φc : ℂ) * Complex.I := by push_cast; ring
        rw [harg]; change c = _; conv_lhs => rw [hc_pol, mul_comm]
      · rw [e11, hcosγ]
        have harg : ((((φa + φd) / 2 + (φc - φa) / 2 + (φd - φc) / 2 : ℝ) : ℂ) * Complex.I) =
            (φd : ℂ) * Complex.I := by push_cast; ring
        rw [harg]; change d = _; conv_lhs => rw [hd_pol, mul_comm]

/-- Every single-qubit gate `V : Gate 1` admits a unitary square root `W * W = V`. -/
theorem exists_sq_eq_gate1 (V : Gate 1) : ∃ W : Gate 1, W * W = V := by
  obtain ⟨α, β, γ, δ, rfl⟩ := u2_euler_decomp V
  let U₀ : Gate 1 := rotZ β * rotY γ * rotZ δ
  let p : ℂ := Complex.exp (((-(β / 2) - δ / 2 : ℝ) : ℂ) * Complex.I) * Real.cos (γ / 2)
  let q : ℂ := Complex.exp (((β / 2 - δ / 2 : ℝ) : ℂ) * Complex.I) * Real.sin (γ / 2)
  have hU₀ : (U₀ : Matrix _ _ ℂ) b0 b0 = p ∧ (U₀ : Matrix _ _ ℂ) b0 b1 = -star q ∧
      (U₀ : Matrix _ _ ℂ) b1 b0 = q ∧ (U₀ : Matrix _ _ ℂ) b1 b1 = star p := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [U₀, gate1_mul_apply, rotZ, rotY, mkGate1_apply, b0, b1, qubitBit,
        Bool.false_eq_true,
        ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, p, q]
    · rw [mul_right_comm _ (Real.cos (γ / 2) : ℂ), ← Complex.exp_add]
      congr 2; push_cast; ring
    · rw [RCLike.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
        Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_mul,
        mul_right_comm _ (Real.sin (γ / 2) : ℂ), ← Complex.exp_add]
      congr 2; congr 1; push_cast; ring
    · rw [mul_right_comm _ (Real.sin (γ / 2) : ℂ), ← Complex.exp_add]
      congr 2; push_cast; ring
    · rw [RCLike.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
        Complex.conj_ofReal, Complex.conj_I, mul_right_comm _ (Real.cos (γ / 2) : ℂ),
        ← Complex.exp_add]
      congr 2; push_cast; ring
  have hnorm_pq : p * star p + q * star q = 1 := by
    have h := congrFun (congrFun (Unitary.coe_star_mul_self U₀) b0) b0
    have h01 : b0 ≠ b1 := b0_ne_b1
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_add b0 b1 h01] at h
    · simp only [Matrix.star_apply, hU₀.1, hU₀.2.2.1] at h
      linear_combination h
    · intro z _ ⟨hz0, hz1⟩
      exfalso; cases hz : z 0
      · exact hz0 (by rw [fin1_bool_eq z, hz]; rfl)
      · exact hz1 (by rw [fin1_bool_eq z, hz]; rfl)
    · intro h'; exact absurd (Finset.mem_univ _) h'
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have hp_re_ge : -1 ≤ p.re := by
    have hp1 : ‖p‖ ≤ 1 := by
      have hr : ‖p‖ ^ 2 + ‖q‖ ^ 2 = 1 := by
        have h1 : p * star p + q * star q = ((‖p‖ ^ 2 + ‖q‖ ^ 2 : ℝ) : ℂ) := by
          simp [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [h1] at hnorm_pq; exact_mod_cast hnorm_pq
      nlinarith [norm_nonneg p, sq_nonneg ‖q‖]
    have habs : |p.re| ≤ ‖p‖ := Complex.abs_re_le_norm p
    linarith [(abs_le.mp habs).1]
  -- Find `W₀ : Gate 1` with `W₀ * W₀ = U₀`
  have hW₀ : ∃ W₀ : Gate 1, W₀ * W₀ = U₀ := by
    by_cases hc0 : 1 + p.re = 0
    · -- `p = -1`, `q = 0`, so `U₀ = -1 = rotZ π * rotZ π`
      have hp_re : p.re = -1 := by linarith
      have hr : ‖p‖ ^ 2 + ‖q‖ ^ 2 = 1 := by
        have h1 : p * star p + q * star q = ((‖p‖ ^ 2 + ‖q‖ ^ 2 : ℝ) : ℂ) := by
          simp [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [h1] at hnorm_pq; exact_mod_cast hnorm_pq
      have hp_sq : p.re ^ 2 + p.im ^ 2 = ‖p‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
      have hp_im : p.im = 0 := by nlinarith [sq_nonneg ‖q‖]
      have hq_zero : q = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg q])
      have hp_neg1 : p = -1 := Complex.ext (by simp [hp_re]) (by simp [hp_im])
      refine ⟨rotZ Real.pi, ?_⟩
      rw [rotZ_mul]
      apply gate1_ext
      · simp only [rotZ, mkGate1_apply, b0, qubitBit,
        Bool.false_eq_true, ↓reduceIte, hU₀.1, hp_neg1]
        have harg : ((-( (Real.pi + Real.pi) / 2 ) : ℝ) : ℂ) * Complex.I =
            -((Real.pi : ℂ) * Complex.I) := by push_cast; ring
        rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
      · simp [rotZ, mkGate1_apply, b0, b1, qubitBit, hU₀.2.1, hq_zero]
      · simp [rotZ, mkGate1_apply, b0, b1, qubitBit, hU₀.2.2.1, hq_zero]
      · simp only [rotZ, mkGate1_apply, b1, qubitBit,
        ↓reduceIte, hU₀.2.2.2, hp_neg1, star_neg, star_one]
        have harg : ((((Real.pi + Real.pi) / 2 : ℝ) : ℂ) * Complex.I) =
            (Real.pi : ℂ) * Complex.I := by push_cast; ring
        rw [harg, Complex.exp_pi_mul_I]
    · have hpos : 0 < 2 * (1 + p.re) := by
        have : 0 < 1 + p.re := lt_of_le_of_ne (by linarith) (Ne.symm hc0)
        linarith
      let r : ℝ := Real.sqrt (2 * (1 + p.re))
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
      have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      have hr_sq : (r : ℂ) * (r : ℂ) = 2 + p + star p := by
        have h1 : r * r = 2 * (1 + p.re) := Real.mul_self_sqrt hpos.le
        have h2 : (p + star p : ℂ) = ((2 * p.re : ℝ) : ℂ) := by
          rw [RCLike.star_def, Complex.add_conj]
        rw [← Complex.ofReal_mul, h1, add_assoc, h2]; push_cast; ring
      clear_value p q
      have hnorm_pq' : p * starRingEnd ℂ p + q * starRingEnd ℂ q = 1 := hnorm_pq
      have hr_sq' : (r : ℂ) * (r : ℂ) = 2 + p + starRingEnd ℂ p := hr_sq
      let W₀ : Gate 1 := mkGate1 ((p + 1) / r) (-star q / r) (q / r) ((star p + 1) / r)
        (by
          simp only [RCLike.star_def, map_div₀, map_add, map_neg, map_one, Complex.conj_ofReal,
            starRingEnd_self_apply]
          field_simp [hr_ne]
          linear_combination hnorm_pq' - hr_sq')
        (by
          simp only [RCLike.star_def, map_div₀, map_add, map_one, Complex.conj_ofReal,
            starRingEnd_self_apply]
          field_simp [hr_ne]; ring)
        (by
          simp only [RCLike.star_def, map_div₀, map_add, map_neg, map_one, Complex.conj_ofReal,
            starRingEnd_self_apply]
          field_simp [hr_ne]; ring)
        (by
          simp only [RCLike.star_def, map_div₀, map_add, map_one, Complex.conj_ofReal,
            starRingEnd_self_apply]
          field_simp [hr_ne]
          linear_combination hnorm_pq' - hr_sq')
      refine ⟨W₀, ?_⟩
      apply gate1_ext <;>
        simp only [gate1_mul_apply, W₀, mkGate1_apply, b0, b1, qubitBit,
          Bool.false_eq_true, ↓reduceIte,
          hU₀.1, hU₀.2.1, hU₀.2.2.1, hU₀.2.2.2] <;>
        field_simp [hr_ne]
      · linear_combination -hnorm_pq - p * hr_sq
      · linear_combination (star q) * hr_sq
      · linear_combination -q * hr_sq
      · linear_combination -hnorm_pq - (star p) * hr_sq
  obtain ⟨W₀, hW₀⟩ := hW₀
  refine ⟨gPhase (α / 2) * W₀, ?_⟩
  have hcomm (X : Gate 1) : X * gPhase (α / 2) = gPhase (α / 2) * X := by
    apply gate1_ext <;> simp [gate1_mul_apply, gPhase, mkGate1_apply, b0, b1, qubitBit, mul_comm]
  calc
    (gPhase (α / 2) * W₀) * (gPhase (α / 2) * W₀)
        = gPhase (α / 2) * (W₀ * gPhase (α / 2)) * W₀ := by simp [mul_assoc]
    _ = gPhase (α / 2) * (gPhase (α / 2) * W₀) * W₀ := by rw [hcomm]
    _ = (gPhase (α / 2) * gPhase (α / 2)) * (W₀ * W₀) := by simp [mul_assoc]
    _ = gPhase α * U₀ := by rw [gPhase_mul, add_halves, hW₀]
    _ = gPhase α * rotZ β * rotY γ * rotZ δ := by simp [U₀, mul_assoc]

/-! ### Controlled and Multi-Controlled Single-Qubit Gates over `{1-qubit, CNOT}` -/

theorem singleQubitGate_matrix {N : ℕ} (U : Gate 1) (q : Fin N) (y x : Fin N → Bool) :
    ((LayeredCircuit.singleQubitGate U q).matrix : Matrix _ _ ℂ) y x =
      if ∀ j : Fin N, j ≠ q → y j = x j then
        (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y q) (fun _ => x q)
      else 0 := by
  rw [LayeredCircuit.matrix_eq, LayeredCircuit.toCircuit_singleQubitGate, Circuit.matrix_cons,
    Circuit.matrix_nil, one_mul, PlacedGate.matrix_apply]
  refine if_congr ?_ rfl rfl
  constructor
  · intro h j hj; exact h j fun ⟨_, hq⟩ => hj hq.symm
  · intro h j hj; exact h j fun hq => hj ⟨0, hq.symm⟩

/-- Exact 2-`CNOT`, zero-ancilla synthesis of `Gate.controlled V` for any `V : Gate 1` over any
gate set `B` with `HasCNOT B` (`depth ≤ 2 * Ccnot.depth`, `size = 2 * Ccnot.size`). -/
theorem exists_exact_controlled_gate1 {B : Set (Σ m, Gate m)} {Ccnot : LayeredCircuit 2}
    (hB : Ccnot.IsOver B) (hM : Ccnot.matrix = Gate.cnot) (V : Gate 1) :
    ∃ C : LayeredCircuit 2,
      C.depth ≤ 2 * Ccnot.depth ∧ C.size = 2 * Ccnot.size ∧ C.IsOver B ∧
      C.matrix = Gate.controlled V := by
  obtain ⟨α, β, γ, δ, hV⟩ := u2_euler_decomp V
  let A : Gate 1 := rotZ β * rotY (γ / 2)
  let Bm : Gate 1 := rotY (-(γ / 2)) * rotZ (-(δ + β) / 2)
  let Cm : Gate 1 := rotZ ((δ - β) / 2)
  have hABC : A * Bm * Cm = 1 := by
    dsimp only [A, Bm, Cm]
    calc
      rotZ β * rotY (γ / 2) * (rotY (-(γ / 2)) * rotZ (-(δ + β) / 2)) * rotZ ((δ - β) / 2)
          = rotZ β * (rotY (γ / 2) * rotY (-(γ / 2))) *
              (rotZ (-(δ + β) / 2) * rotZ ((δ - β) / 2)) := by simp [mul_assoc]
      _ = rotZ β * rotY 0 * rotZ (-β) := by
            rw [rotY_mul, rotZ_mul, add_neg_cancel, show -(δ + β) / 2 + (δ - β) / 2 = -β by ring]
      _ = rotZ 0 := by rw [rotY_zero, mul_one, rotZ_mul, add_neg_cancel]
      _ = 1 := rotZ_zero
  have hAXBXC : A * Gate.not * Bm * Gate.not * Cm = rotZ β * rotY γ * rotZ δ := by
    have hconj : Gate.not * Bm * Gate.not = rotY (γ / 2) * rotZ ((δ + β) / 2) := by
      dsimp only [Bm]
      have hX2 : Gate.not * Gate.not = (1 : Gate 1) := by
        apply gate1_ext
        · simp [gate1_mul_apply, gate_not_b0_b0, gate_not_b0_b1, gate_not_b1_b0]
        · simp [gate1_mul_apply, gate_not_b0_b0, gate_not_b0_b1, gate_not_b1_b1, b0_ne_b1]
        · simp [gate1_mul_apply, gate_not_b0_b0, gate_not_b1_b0, gate_not_b1_b1, b0_ne_b1.symm]
        · simp [gate1_mul_apply, gate_not_b0_b1, gate_not_b1_b0, gate_not_b1_b1]
      calc
        Gate.not * (rotY (-(γ / 2)) * rotZ (-(δ + β) / 2)) * Gate.not
            = (Gate.not * rotY (-(γ / 2)) * Gate.not) *
                (Gate.not * rotZ (-(δ + β) / 2) * Gate.not) := by
              simp only [mul_assoc]
              rw [← mul_assoc Gate.not Gate.not, hX2, one_mul]
        _ = rotY (γ / 2) * rotZ ((δ + β) / 2) := by
              rw [not_conj_rotY, not_conj_rotZ, neg_neg, show -(-(δ + β) / 2) = (δ + β) / 2 by ring]
    calc
      A * Gate.not * Bm * Gate.not * Cm
          = A * (Gate.not * Bm * Gate.not) * Cm := by simp [mul_assoc]
      _ = rotZ β * (rotY (γ / 2) * rotY (γ / 2)) *
            (rotZ ((δ + β) / 2) * rotZ ((δ - β) / 2)) := by
              rw [hconj]; dsimp [A, Cm]; simp [mul_assoc]
      _ = rotZ β * rotY γ * rotZ δ := by
            rw [rotY_mul, rotZ_mul, add_halves, show (δ + β) / 2 + (δ - β) / 2 = δ by ring]
  let circ : LayeredCircuit 2 := LayeredCircuit.seq
    [LayeredCircuit.singleQubitGate (phaseGate1U α) 0,
     LayeredCircuit.singleQubitGate Cm 1,
     Ccnot,
     LayeredCircuit.singleQubitGate Bm 1,
     Ccnot,
     LayeredCircuit.singleQubitGate A 1]
  refine ⟨circ, ?_, ?_, ?_, ?_⟩
  · simp only [circ, LayeredCircuit.depth_seq, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, LayeredCircuit.depth_singleQubitGate, zero_add]; omega
  · simp only [circ, LayeredCircuit.size_seq, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, LayeredCircuit.size_singleQubitGate, zero_add]; ring
  · refine LayeredCircuit.isOver_seq fun E hE => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hE
    rcases hE with rfl | rfl | rfl | rfl | rfl | rfl
    · exact LayeredCircuit.isOver_singleQubitGate _ _ _
    · exact LayeredCircuit.isOver_singleQubitGate _ _ _
    · exact hB
    · exact LayeredCircuit.isOver_singleQubitGate _ _ _
    · exact hB
    · exact LayeredCircuit.isOver_singleQubitGate _ _ _
  · -- Verify `circ.matrix = Gate.controlled V` on every basis vector `|c, b⟩`
    have heval (x : Fin 2 →
      Bool) : circ.eval (ket x) = unitaryEquiv (Gate.controlled V) (ket x) := by
      have hsq1 (U : Gate 1) (c b : Bool) :
          (LayeredCircuit.singleQubitGate U 1).eval (ket (fun i : Fin 2 => if i =
            0 then c else b)) =
            (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) b0 (fun _ => b) •
              ket (fun i : Fin 2 => if i = 0 then c else false) +
            (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) b1 (fun _ => b) •
              ket (fun i : Fin 2 => if i = 0 then c else true) := by
        ext y
        rw [LayeredCircuit.eval_ket_apply, singleQubitGate_matrix]
        simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          ket_apply]
        by_cases hy0 : y 0 = c
        · have hall : ∀ j : Fin 2, j ≠ 1 → y j = (if j = 0 then c else b) := fun j hj => by
            fin_cases j
            · simpa using hy0
            · exact absurd rfl hj
          rw [ite_eq_left hall]
          cases hy1 : y 1
          · have hF : y = fun i : Fin 2 => if i = 0 then c else false := funext fun i => by
              fin_cases i <;> simp [hy0, hy1]
            have hT : y ≠ fun i : Fin 2 => if i = 0 then c else true := fun h => by
              have := congrFun h 1; simp [hy1] at this
            rw [ite_eq_left hF, ite_eq_right hT]; simp
          · have hF : y ≠ fun i : Fin 2 => if i = 0 then c else false := fun h => by
              have := congrFun h 1; simp [hy1] at this
            have hT : y = fun i : Fin 2 => if i = 0 then c else true := funext fun i => by
              fin_cases i <;> simp [hy0, hy1]
            rw [ite_eq_right hF, ite_eq_left hT]; simp
        · have hnot : ¬∀ j : Fin 2, j ≠ 1 → y j = (if j = 0 then c else b) := fun h =>
            hy0 (by simpa using h 0 (by decide))
          have hF : y ≠ fun i : Fin 2 => if i = 0 then c else false := fun h =>
            hy0 (by simpa using congrFun h 0)
          have hT : y ≠ fun i : Fin 2 => if i = 0 then c else true := fun h =>
            hy0 (by simpa using congrFun h 0)
          rw [ite_eq_right hnot, ite_eq_right hF, ite_eq_right hT]; simp
      have hsq1_lin (U : Gate 1) (c : Bool) (u0 u1 : ℂ) :
          (LayeredCircuit.singleQubitGate U 1).eval
            (u0 • ket (fun i : Fin 2 => if i = 0 then c else false) +
             u1 • ket (fun i : Fin 2 => if i = 0 then c else true)) =
            ((U : Matrix _ _ ℂ) b0 b0 * u0 + (U : Matrix _ _ ℂ) b0 b1 * u1) •
              ket (fun i : Fin 2 => if i = 0 then c else false) +
            ((U : Matrix _ _ ℂ) b1 b0 * u0 + (U : Matrix _ _ ℂ) b1 b1 * u1) •
              ket (fun i : Fin 2 => if i = 0 then c else true) := by
        rw [map_add, map_smul, map_smul, hsq1, hsq1]
        set k0 := ket (fun i : Fin 2 => if i = 0 then c else false)
        set k1 := ket (fun i : Fin 2 => if i = 0 then c else true)
        module
      have hcnot_ket (c b : Bool) :
          Ccnot.eval (ket (fun i : Fin 2 => if i = 0 then c else b)) =
            ket (fun i : Fin 2 => if i = 0 then c else (b ^^ c)) := by
        ext y
        rw [LayeredCircuit.eval_ket_apply, hM, Gate.cnot_apply, ket_apply]
        refine if_congr ?_ rfl rfl
        constructor
        · intro h; funext i; fin_cases i
          · simpa using congrFun h 0
          · simpa using congrFun h 1
        · intro h; funext i; fin_cases i
          · simpa using congrFun h 0
          · simpa using congrFun h 1
      have hph0 (c b : Bool) :
          (LayeredCircuit.singleQubitGate (phaseGate1U α) 0).eval
            (ket (fun i : Fin 2 => if i = 0 then c else b)) =
            (if c then Complex.exp ((α : ℂ) * Complex.I) else 1) •
              ket (fun i : Fin 2 => if i = 0 then c else b) := by
        ext y
        rw [LayeredCircuit.eval_ket_apply, singleQubitGate_matrix, WithLp.ofLp_smul, Pi.smul_apply,
          smul_eq_mul, ket_apply]
        by_cases hyx : y = fun i : Fin 2 => if i = 0 then c else b
        · subst hyx
          rw [ite_eq_left (fun _ _ => rfl), ite_eq_left rfl, phaseGate1U, mkGate1_apply]
          cases c <;> simp
        · rw [ite_eq_right hyx, mul_zero]
          by_cases h1 : ∀ j : Fin 2, j ≠ 0 → y j = (if j = 0 then c else b)
          · rw [ite_eq_left h1, phaseGate1U, mkGate1_apply]
            have hne0 : y 0 ≠ c := fun h0 => hyx (funext fun j => by
              fin_cases j
              · exact h0
              · exact h1 1 (by decide))
            cases hc : c <;> cases hy0 : y 0 <;> simp [hc, hy0] at hne0 ⊢
          · rw [ite_eq_right h1]
      have hx_eq : x = fun i : Fin 2 => if i = 0 then x 0 else x 1 := funext fun i => by
        fin_cases i <;> rfl
      conv_lhs => rw [hx_eq]
      conv_rhs => rw [hx_eq]
      set c := x 0
      set b := x 1
      simp only [circ, LayeredCircuit.eval_seq_cons, LayeredCircuit.eval_seq_nil]
      rw [hph0, map_smul, map_smul, map_smul, map_smul, map_smul, hsq1,
        map_add, map_smul, map_smul, hcnot_ket, hcnot_ket]
      cases c
      · simp only [Bool.false_eq_true, ↓reduceIte, one_smul, Bool.xor_false]
        rw [hsq1_lin, map_add, map_smul, map_smul, hcnot_ket, hcnot_ket]
        simp only [Bool.xor_false]
        rw [hsq1_lin]
        have hM0 :
            ((A : Matrix _ _ ℂ) b0 b0 *
              ((Bm : Matrix _ _ ℂ) b0 b0 * (Cm : Matrix _ _ ℂ) b0 (fun _ : Fin 1 => b) +
               (Bm : Matrix _ _ ℂ) b0 b1 * (Cm : Matrix _ _ ℂ) b1 (fun _ : Fin 1 => b)) +
             (A : Matrix _ _ ℂ) b0 b1 *
              ((Bm : Matrix _ _ ℂ) b1 b0 * (Cm : Matrix _ _ ℂ) b0 (fun _ : Fin 1 => b) +
               (Bm : Matrix _ _ ℂ) b1 b1 * (Cm : Matrix _ _ ℂ) b1 (fun _ : Fin 1 => b))) =
            ((A * Bm * Cm : Gate 1) : Matrix _ _ ℂ) b0 (fun _ : Fin 1 => b) := by
          simp only [gate1_mul_apply]; ring
        have hM1 :
            ((A : Matrix _ _ ℂ) b1 b0 *
              ((Bm : Matrix _ _ ℂ) b0 b0 * (Cm : Matrix _ _ ℂ) b0 (fun _ : Fin 1 => b) +
               (Bm : Matrix _ _ ℂ) b0 b1 * (Cm : Matrix _ _ ℂ) b1 (fun _ : Fin 1 => b)) +
             (A : Matrix _ _ ℂ) b1 b1 *
              ((Bm : Matrix _ _ ℂ) b1 b0 * (Cm : Matrix _ _ ℂ) b0 (fun _ : Fin 1 => b) +
               (Bm : Matrix _ _ ℂ) b1 b1 * (Cm : Matrix _ _ ℂ) b1 (fun _ : Fin 1 => b))) =
            ((A * Bm * Cm : Gate 1) : Matrix _ _ ℂ) b1 (fun _ : Fin 1 => b) := by
          simp only [gate1_mul_apply]; ring
        rw [hM0, hM1, hABC]
        ext y
        rw [unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_eq_single (fun i : Fin 2 => if i =
          0 then false else b)]
        · rw [ket_apply, ite_eq_left rfl, mul_one, Gate.controlled_apply]
          simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            ket_apply, Submonoid.coe_one, Matrix.one_apply, ↓reduceIte]
          by_cases hy0 : y 0 = false
          · rw [ite_eq_left hy0]
            have h01' : (fun _ : Fin 1 => false) ≠ (fun _ : Fin 1 => true) := fun h => by
              have := congrFun h 0; simp at this
            have hF : (y = fun i : Fin 2 => if i = 0 then false else false) ↔ y 1 = false :=
              ⟨fun h => by simpa using congrFun h 1,
               fun h => funext fun i => by fin_cases i <;> simp [hy0, h]⟩
            have hT : (y = fun i : Fin 2 => if i = 0 then false else true) ↔ y 1 = true :=
              ⟨fun h => by simpa using congrFun h 1,
               fun h => funext fun i => by fin_cases i <;> simp [hy0, h]⟩
            rw [if_congr hF rfl rfl, if_congr hT rfl rfl]
            cases hy1 : y 1 <;> cases b <;> simp [h01', h01'.symm]
          · rw [ite_eq_right hy0]
            have hF : y ≠ fun i : Fin 2 => if i = 0 then false else false := fun h =>
              hy0 (by simpa using congrFun h 0)
            have hT : y ≠ fun i : Fin 2 => if i = 0 then false else true := fun h =>
              hy0 (by simpa using congrFun h 0)
            rw [ite_eq_right hF, ite_eq_right hT]; simp
        · intro z _ hz; rw [ket_apply, ite_eq_right hz, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [↓reduceIte, Bool.xor_true, Bool.not_false, Bool.not_true]
        rw [add_comm, hsq1_lin, map_add, map_smul, map_smul, hcnot_ket, hcnot_ket]
        simp only [Bool.xor_true, Bool.not_false, Bool.not_true]
        rw [add_comm, hsq1_lin]
        have h01 : b0 ≠ b1 := b0_ne_b1
        have hV' : V = gPhase α * (rotZ β * rotY γ * rotZ δ) := by
          rw [hV]; simp [mul_assoc]
        have hM0 : Complex.exp ((α : ℂ) * Complex.I) *
            ((A : Matrix _ _ ℂ) b0 b0 *
              ((Bm : Matrix _ _ ℂ) b1 b0 * (Cm : Matrix _ _ ℂ) b1 (fun _ : Fin 1 => b) +
               (Bm : Matrix _ _ ℂ) b1 b1 * (Cm : Matrix _ _ ℂ) b0 (fun _ : Fin 1 => b)) +
             (A : Matrix _ _ ℂ) b0 b1 *
              ((Bm : Matrix _ _ ℂ) b0 b0 * (Cm : Matrix _ _ ℂ) b1 (fun _ : Fin 1 => b) +
               (Bm : Matrix _ _ ℂ) b0 b1 * (Cm : Matrix _ _ ℂ) b0 (fun _ : Fin 1 => b))) =
            (V : Matrix _ _ ℂ) b0 (fun _ : Fin 1 => b) := by
          rw [hV', ← hAXBXC]
          simp only [gate1_mul_apply, gPhase, mkGate1_apply, Gate.not_apply, b0, b1, qubitBit,
            Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte, h01, h01.symm,
            mul_zero, zero_mul, mul_one, add_zero, zero_add]
          ring
        have hM1 : Complex.exp ((α : ℂ) * Complex.I) *
            ((A : Matrix _ _ ℂ) b1 b0 *
              ((Bm : Matrix _ _ ℂ) b1 b0 * (Cm : Matrix _ _ ℂ) b1 (fun _ : Fin 1 => b) +
               (Bm : Matrix _ _ ℂ) b1 b1 * (Cm : Matrix _ _ ℂ) b0 (fun _ : Fin 1 => b)) +
             (A : Matrix _ _ ℂ) b1 b1 *
              ((Bm : Matrix _ _ ℂ) b0 b0 * (Cm : Matrix _ _ ℂ) b1 (fun _ : Fin 1 => b) +
               (Bm : Matrix _ _ ℂ) b0 b1 * (Cm : Matrix _ _ ℂ) b0 (fun _ : Fin 1 => b))) =
            (V : Matrix _ _ ℂ) b1 (fun _ : Fin 1 => b) := by
          rw [hV', ← hAXBXC]
          simp only [gate1_mul_apply, gPhase, mkGate1_apply, Gate.not_apply, b0, b1, qubitBit,
            Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte, h01, h01.symm,
            mul_zero, zero_mul, mul_one, add_zero, zero_add]
          ring
        rw [smul_add, smul_smul, smul_smul, hM0, hM1]
        ext y
        rw [unitaryEquiv_apply, mulVec, dotProduct,
          Finset.sum_eq_single (fun i : Fin 2 => if i = 0 then true else b)]
        · rw [ket_apply, ite_eq_left rfl, mul_one, Gate.controlled_apply]
          simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            ket_apply, ↓reduceIte]
          by_cases hy0 : y 0 = true
          · rw [ite_eq_left hy0]
            cases hy1 : y 1
            · have hF : y = fun i : Fin 2 => if i = 0 then true else false := funext fun i => by
                fin_cases i <;> simp [hy0, hy1]
              have hT : y ≠ fun i : Fin 2 => if i = 0 then true else true := fun h => by
                have := congrFun h 1; simp [hy1] at this
              rw [ite_eq_left hF, ite_eq_right hT]; simp
            · have hF : y ≠ fun i : Fin 2 => if i = 0 then true else false := fun h => by
                have := congrFun h 1; simp [hy1] at this
              have hT : y = fun i : Fin 2 => if i = 0 then true else true := funext fun i => by
                fin_cases i <;> simp [hy0, hy1]
              rw [ite_eq_right hF, ite_eq_left hT]; simp
          · rw [ite_eq_right hy0]
            have hF : y ≠ fun i : Fin 2 => if i = 0 then true else false := fun h =>
              hy0 (by simpa using congrFun h 0)
            have hT : y ≠ fun i : Fin 2 => if i = 0 then true else true := fun h =>
              hy0 (by simpa using congrFun h 0)
            rw [ite_eq_right hF, ite_eq_right hT]; simp
        · intro z _ hz; rw [ket_apply, ite_eq_right hz, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
    apply Subtype.ext; ext y x
    have := congrArg (fun φ : Qubits 2 => φ.ofLp y) (heval x)
    rw [LayeredCircuit.eval_ket_apply, unitaryEquiv_apply, mulVec, dotProduct,
      Finset.sum_eq_single x] at this
    · simpa [ket_apply] using this
    · intro z _ hz; rw [ket_apply, ite_eq_right hz, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Multi-controlled single-qubit gate `C^m(V)` on `m + 1` qubits: controls `0..m-1`, target
`Fin.last m`. Applies `V` on wire `Fin.last m` iff all `m` controls are `true`. -/
noncomputable def multiControlled (m : ℕ) (V : Gate 1) : Gate (m + 1) :=
  ⟨Matrix.of fun y x =>
      if ∀ i : Fin m, y i.castSucc = x i.castSucc then
        if ∀ i : Fin m, x i.castSucc = true then
          (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
            (fun _ => y (Fin.last m)) (fun _ => x (Fin.last m))
        else if y (Fin.last m) = x (Fin.last m) then 1 else 0
      else 0, by
    rw [mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hctrl : ∀ i : Fin m, y i.castSucc = x i.castSucc
    · let z0 : Fin (m + 1) → Bool := snocBit (initBits y) false
      let z1 : Fin (m + 1) → Bool := snocBit (initBits y) true
      have h01 : z0 ≠ z1 := fun h => by
        have := congrFun h (Fin.last m); simp [z0, z1] at this
      rw [Finset.sum_eq_add z0 z1 h01]
      · have hz_ctrl (c : Bool) (i : Fin m) : snocBit (initBits y) c i.castSucc = y i.castSucc := by
          simp [snocBit_apply, initBits_apply]
        have hctrl_symm : ∀ i : Fin m, x i.castSucc = y i.castSucc := fun i => (hctrl i).symm
        simp only [Matrix.star_apply, Matrix.of_apply, z0, z1, hz_ctrl, hctrl_symm, snocBit_last,
          implies_true, ↓reduceIte]
        have hyx : y = x ↔ y (Fin.last m) = x (Fin.last m) :=
          ⟨fun h => congrFun h _, fun h => funext fun k => Fin.lastCases h hctrl k⟩
        rw [if_congr hyx rfl rfl]
        by_cases hall : ∀ i : Fin m, y i.castSucc = true
        · simp only [hall, implies_true, ↓reduceIte]
          have hVV0 : (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) * star (V : Matrix _ _ ℂ) = 1 :=
            Matrix.mem_unitaryGroup_iff.mp V.2
          have hVV := congrFun (congrFun hVV0 (fun _ => y (Fin.last m)))
            (fun _ => x (Fin.last m))
          rw [Matrix.mul_apply, Matrix.one_apply] at hVV
          have hb01 : b0 ≠ b1 := b0_ne_b1
          rw [Finset.sum_eq_add b0 b1 hb01] at hVV
          · simp only [Matrix.star_apply] at hVV
            have hiff : ((fun _ : Fin 1 => y (Fin.last m)) = fun _ => x (Fin.last m)) ↔
                y (Fin.last m) = x (Fin.last m) :=
              ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
            rw [if_congr hiff rfl rfl] at hVV
            exact hVV
          · intro w _ ⟨hw0, hw1⟩
            exfalso; cases hw : w 0
            · exact hw0 (by rw [fin1_bool_eq w, hw]; rfl)
            · exact hw1 (by rw [fin1_bool_eq w, hw]; rfl)
          · intro h; exact absurd (Finset.mem_univ _) h
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hall, ↓reduceIte]
          cases y (Fin.last m) <;> cases x (Fin.last m) <;> simp
      · intro z _ ⟨hz0, hz1⟩
        simp only [Matrix.star_apply, Matrix.of_apply]
        by_cases hyz : ∀ i : Fin m, y i.castSucc = z i.castSucc
        · exfalso; cases hzl : z (Fin.last m)
          · exact hz0 (funext fun k => Fin.lastCases (by simp [z0, hzl])
              (fun i => by simp [z0, snocBit_apply, initBits_apply, hyz i]) k)
          · exact hz1 (funext fun k => Fin.lastCases (by simp [z1, hzl])
              (fun i => by simp [z1, snocBit_apply, initBits_apply, hyz i]) k)
        · simp [hyz]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hne : y ≠ x := fun h => hctrl fun i => congrFun h i.castSucc
      rw [ite_eq_right hne]
      refine Finset.sum_eq_zero fun z _ => ?_
      simp only [Matrix.star_apply, Matrix.of_apply]
      by_cases h1 : ∀ i : Fin m, y i.castSucc = z i.castSucc
      · by_cases h2 : ∀ i : Fin m, x i.castSucc = z i.castSucc
        · exact absurd (fun i => (h1 i).trans (h2 i).symm) hctrl
        · simp [h1, h2]
      · simp [h1]⟩

theorem multiControlled_apply (m : ℕ) (V : Gate 1) (y x : Fin (m + 1) → Bool) :
    (multiControlled m V : Matrix _ _ ℂ) y x =
      if ∀ i : Fin m, y i.castSucc = x i.castSucc then
        if ∀ i : Fin m, x i.castSucc = true then
          (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
            (fun _ => y (Fin.last m)) (fun _ => x (Fin.last m))
        else if y (Fin.last m) = x (Fin.last m) then 1 else 0
      else 0 := by
  unfold multiControlled; rfl

theorem eval_multiControlled_ket (m : ℕ) (V : Gate 1) (z : Fin m → Bool) (b : Bool) :
    unitaryEquiv (multiControlled m V) (ket (snocBit z b)) =
      if ∀ i : Fin m, z i = true then
        (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) b0 (fun _ => b) • ket (snocBit z false) +
        (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) b1 (fun _ => b) • ket (snocBit z true)
      else ket (snocBit z b) := by
  ext y
  rw [unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_eq_single (snocBit z b)]
  · rw [ket_apply, ite_eq_left rfl, mul_one, multiControlled_apply]
    have hinit (i : Fin m) : snocBit z b i.castSucc = z i := by simp [snocBit_apply]
    simp only [hinit, snocBit_last]
    by_cases hcz : ∀ i : Fin m, y i.castSucc = z i
    · rw [ite_eq_left hcz]
      by_cases hall : ∀ i : Fin m, z i = true
      · rw [ite_eq_left hall, ite_eq_left hall]
        simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          ket_apply]
        cases hyl : y (Fin.last m)
        · have hF : y = snocBit z false := funext fun k => Fin.lastCases (by simp [hyl])
            (fun i => by simp [snocBit_apply, hcz i]) k
          have hT : y ≠ snocBit z true := fun h => by
            have := congrFun h (Fin.last m); simp [hyl] at this
          rw [ite_eq_left hF, ite_eq_right hT]; simp
        · have hF : y ≠ snocBit z false := fun h => by
            have := congrFun h (Fin.last m); simp [hyl] at this
          have hT : y = snocBit z true := funext fun k => Fin.lastCases (by simp [hyl])
            (fun i => by simp [snocBit_apply, hcz i]) k
          rw [ite_eq_right hF, ite_eq_left hT]; simp
      · rw [ite_eq_right hall, ite_eq_right hall, ket_apply]
        have hiff : y (Fin.last m) = b ↔ y = snocBit z b :=
          ⟨fun h => funext fun k => Fin.lastCases (by simp [h])
              (fun i => by simp [snocBit_apply, hcz i]) k,
           fun h => by simpa using congrFun h (Fin.last m)⟩
        rw [if_congr hiff rfl rfl]
    · rw [ite_eq_right hcz]
      have hne (c : Bool) : y ≠ snocBit z c := fun h =>
        hcz fun i => by simpa [snocBit_apply] using congrFun h i.castSucc
      split_ifs
      · simp [ket_apply, hne false, hne true]
      · simp [ket_apply, hne b]
  · intro w _ hw; rw [ket_apply, ite_eq_right hw, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Barenco Lemma 4.3 (zero-ancilla recursion): every multi-controlled `C^m(V)` is realized
exactly with zero ancillas over any gate set with `HasCNOT B`, with depth and size bounded by
constants depending only on `m` and `Ccnot`. -/
theorem exists_exact_multiControlled {B : Set (Σ k, Gate k)} {Ccnot : LayeredCircuit 2}
    (hB : Ccnot.IsOver B) (hM : Ccnot.matrix = Gate.cnot) :
    ∀ m : ℕ, ∃ d s : ℕ, ∀ V : Gate 1,
      ∃ C : LayeredCircuit (m + 1),
        C.depth ≤ d ∧ C.size ≤ s ∧ C.IsOver B ∧ C.matrix = multiControlled m V
  | 0 => ⟨0, 0, fun V => by
      refine ⟨LayeredCircuit.singleQubitGate V 0, by simp, by simp,
        LayeredCircuit.isOver_singleQubitGate _ _ _, ?_⟩
      apply Subtype.ext; ext y x
      rw [singleQubitGate_matrix, multiControlled_apply]
      have h0 : ∀ j : Fin 1, j ≠ 0 → y j = x j := fun j hj => absurd (Subsingleton.elim j 0) hj
      rw [ite_eq_left h0, ite_eq_left (fun i => Fin.elim0 i), ite_eq_left (fun i => Fin.elim0 i)]
      rfl⟩
  | 1 => ⟨2 * Ccnot.depth, 2 * Ccnot.size, fun V => by
      obtain ⟨C, hd, hs, ho, hm⟩ := exists_exact_controlled_gate1 hB hM V
      refine ⟨C, hd, le_of_eq hs, ho, ?_⟩
      rw [hm]; apply Subtype.ext; ext y x
      rw [Gate.controlled_apply, multiControlled_apply]
      have hiff1 : (y 0 = x 0) ↔ ∀ i : Fin 1, y i.castSucc = x i.castSucc :=
        ⟨fun h i => by rw [Subsingleton.elim i 0]; exact h, fun h => h 0⟩
      have hiff2 : (x 0 = true) ↔ ∀ i : Fin 1, x i.castSucc = true :=
        ⟨fun h i => by rw [Subsingleton.elim i 0]; exact h, fun h => h 0⟩
      rw [if_congr hiff1 (if_congr hiff2 rfl rfl) rfl]
      rfl⟩
  | m + 2 => by
      obtain ⟨d', s', ih⟩ := exists_exact_multiControlled hB hM (m + 1)
      refine ⟨3 * d' + 4 * Ccnot.depth, 3 * s' + 4 * Ccnot.size, fun V => ?_⟩
      obtain ⟨W, hW⟩ := exists_sq_eq_gate1 V
      obtain ⟨CW, hdW, hsW, hoW, hmW⟩ := exists_exact_controlled_gate1 hB hM W
      obtain ⟨CWd, hdWd, hsWd, hoWd, hmWd⟩ := exists_exact_controlled_gate1 hB hM (star W)
      obtain ⟨CX, hdX, hsX, hoX, hmX⟩ := ih Gate.not
      obtain ⟨Ctop, hdT, hsT, hoT, hmT⟩ := ih W
      -- Embeddings into `m + 3` qubits:
      -- `ePair`: wires `(m + 1, m + 2)` (last control → target)
      -- `eFirst`: wires `0 .. m + 1` (first `m + 1` controls → wire `m + 1`)
      -- `eSkip`: wires `0 .. m, m + 2` (first `m + 1` controls → wire `m + 2`)
      let ePair : Fin 2 ↪ Fin (m + 3) :=
        ⟨fun i => if i = 0 then ⟨m + 1, by omega⟩ else ⟨m + 2, by omega⟩,
          fun i j h => by fin_cases i <;> fin_cases j <;> simp_all [Fin.ext_iff]⟩
      let eFirst : Fin (m + 2) ↪ Fin (m + 3) :=
        ⟨Fin.castSucc, Fin.castSucc_injective _⟩
      let eSkip : Fin (m + 2) ↪ Fin (m + 3) :=
        ⟨fun i => if h : i.1 < m + 1 then ⟨i.1, by omega⟩ else ⟨m + 2, by omega⟩,
          fun i j hij => by
            dsimp only at hij
            by_cases hi : i.1 < m + 1 <;> by_cases hj : j.1 < m + 1
            · rw [dite_eq_left hi, dite_eq_left hj] at hij
              exact Fin.ext (by simpa using congrArg Fin.val hij)
            · rw [dite_eq_left hi, dite_eq_right hj] at hij
              have hv := congrArg Fin.val hij; dsimp only at hv; omega
            · rw [dite_eq_right hi, dite_eq_left hj] at hij
              have hv := congrArg Fin.val hij; dsimp only at hv; omega
            · exact Fin.ext (by omega)⟩
      let circ : LayeredCircuit (m + 3) := LayeredCircuit.seq
        [CW.mapWires ePair, CX.mapWires eFirst, CWd.mapWires ePair,
         CX.mapWires eFirst, Ctop.mapWires eSkip]
      refine ⟨circ, ?_, ?_, ?_, ?_⟩
      · simp only [circ, LayeredCircuit.depth_seq, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero, LayeredCircuit.depth_mapWires]
        omega
      · simp only [circ, LayeredCircuit.size_seq, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero, LayeredCircuit.size_mapWires]
        omega
      · refine LayeredCircuit.isOver_seq fun E hE => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hE
        rcases hE with rfl | rfl | rfl | rfl | rfl
        · exact LayeredCircuit.isOver_mapWires _ hoW
        · exact LayeredCircuit.isOver_mapWires _ hoX
        · exact LayeredCircuit.isOver_mapWires _ hoWd
        · exact LayeredCircuit.isOver_mapWires _ hoX
        · exact LayeredCircuit.isOver_mapWires _ hoT
      · -- Check `circ.eval (ket x) = unitaryEquiv (multiControlled (m + 2) V) (ket x)` on basis
        have heval (x : Fin (m + 3) → Bool) :
            circ.eval (ket x) = unitaryEquiv (multiControlled (m + 2) V) (ket x) := by
          let pref : Fin (m + 1) → Bool := fun i => x ⟨i.1, by omega⟩
          let st (cm t : Bool) : Fin (m + 3) → Bool :=
            snocBit (snocBit pref cm) t
          have hx_eq : x = st (x ⟨m + 1, by omega⟩) (x (Fin.last (m + 2))) := by
            funext k
            refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun i => ?_) j) k
            · simp [st]
            · simp [st, snocBit_apply]; rfl
            · simp [st, snocBit_apply, pref]; rfl
          have hpair_eval (U : Gate 1) (CU : LayeredCircuit 2) (hCU : CU.matrix = Gate.controlled U)
              (cm t : Bool) :
              (CU.mapWires ePair).eval (ket (st cm t)) =
                if cm then
                  (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) b0 (fun _ => t) •
                    ket (st true false) +
                  (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) b1 (fun _ => t) •
                    ket (st true true)
                else ket (st false t) := by
            let s2 : Fin 2 → Bool := fun i => if i = 0 then cm else t
            have hst : ket (st cm t) = embedState ePair (st cm t) (ket s2) := by
              rw [embedState_ket]; congr 1; funext k
              by_cases hk : ∃ i, ePair i = k
              · obtain ⟨i, rfl⟩ := hk; rw [glue_apply_emb]
                fin_cases i
                · have he0 : ePair 0 = (Fin.last (m + 1)).castSucc := Fin.ext rfl
                  change st cm t (ePair 0) = s2 0
                  rw [he0]; simp [s2, st, snocBit_apply]
                · have he1 : ePair 1 = Fin.last (m + 2) := Fin.ext rfl
                  change st cm t (ePair 1) = s2 1
                  rw [he1]; simp [s2, st]
              · exact (glue_of_not _ _ _ (forall_not_of_not_exists hk)).symm
            rw [hst, LayeredCircuit.eval_mapWires_embedState, LayeredCircuit.eval_eq_unitaryEquiv,
              hCU]
            have hctrl : unitaryEquiv (Gate.controlled U) (ket s2) =
                if cm then
                  (U : Matrix _ _ ℂ) b0 (fun _ : Fin 1 => t) •
                    ket (fun i : Fin 2 => if i = 0 then true else false) +
                  (U : Matrix _ _ ℂ) b1 (fun _ : Fin 1 => t) •
                    ket (fun i : Fin 2 => if i = 0 then true else true)
                else ket (fun i : Fin 2 => if i = 0 then false else t) := by
              ext y; rw [unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_eq_single s2]
              · rw [ket_apply, ite_eq_left rfl, mul_one, Gate.controlled_apply]
                cases cm
                · simp only [s2, Bool.false_eq_true, ↓reduceIte, ket_apply, Fin.one_eq_zero_iff,
                    Nat.reduceEqDiff]
                  by_cases hy0 : y 0 = false
                  · rw [ite_eq_left hy0]
                    have hiff : y 1 = t ↔ y = fun i : Fin 2 => if i = 0 then false else t :=
                      ⟨fun h => funext fun i => by fin_cases i <;> simp [hy0, h],
                       fun h => by simpa using congrFun h 1⟩
                    rw [if_congr hiff rfl rfl]
                  · rw [ite_eq_right hy0]
                    refine (ite_eq_right fun h => hy0 (by simpa using congrFun h 0)).symm
                · simp only [s2, ↓reduceIte, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
                    Pi.smul_apply, smul_eq_mul, ket_apply, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
                  by_cases hy0 : y 0 = true
                  · rw [ite_eq_left hy0]
                    cases hy1 : y 1
                    · have hF : y = fun i : Fin 2 => if i = 0 then true else false :=
                        funext fun i => by fin_cases i <;> simp [hy0, hy1]
                      have hT : y ≠ fun i : Fin 2 => if i = 0 then true else true := fun h => by
                        have := congrFun h 1; simp [hy1] at this
                      rw [ite_eq_left hF, ite_eq_right hT]; simp
                    · have hF : y ≠ fun i : Fin 2 => if i = 0 then true else false := fun h => by
                        have := congrFun h 1; simp [hy1] at this
                      have hT : y = fun i : Fin 2 => if i = 0 then true else true :=
                        funext fun i => by fin_cases i <;> simp [hy0, hy1]
                      rw [ite_eq_right hF, ite_eq_left hT]; simp
                  · rw [ite_eq_right hy0]
                    have hF : y ≠ fun i : Fin 2 => if i = 0 then true else false := fun h =>
                      hy0 (by simpa using congrFun h 0)
                    have hT : y ≠ fun i : Fin 2 => if i = 0 then true else true := fun h =>
                      hy0 (by simpa using congrFun h 0)
                    rw [ite_eq_right hF, ite_eq_right hT]; simp
              · intro z _ hz; rw [ket_apply, ite_eq_right hz, mul_zero]
              · intro h; exact absurd (Finset.mem_univ _) h
            have hglue_st (cm' t' : Bool) :
                glue ePair (fun i : Fin 2 => if i = 0 then cm' else t') (st cm t) = st cm' t' := by
              funext k
              refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun i => ?_) j) k
              · have hk : Fin.last (m + 2) = ePair 1 := Fin.ext rfl
                rw [hk, glue_apply_emb, ← hk]; simp [st]
              · have hk : (Fin.last (m + 1)).castSucc = ePair 0 := Fin.ext rfl
                rw [hk, glue_apply_emb, ← hk]; simp [st, snocBit_apply]
              · have hnot : ∀ r : Fin 2, ePair r ≠ i.castSucc.castSucc := fun r h => by
                  have hv := congrArg Fin.val h
                  have hi := i.isLt
                  fin_cases r
                  · change (ePair 0).1 = i.1 at hv
                    have h0 : (ePair 0).1 = m + 1 := rfl
                    rw [h0] at hv; omega
                  · change (ePair 1).1 = i.1 at hv
                    have h1 : (ePair 1).1 = m + 2 := rfl
                    rw [h1] at hv; omega
                rw [glue_of_not _ _ _ hnot]; simp [st, snocBit_apply]
            rw [hctrl]
            cases cm
            · simp only [Bool.false_eq_true, ↓reduceIte, embedState_ket, hglue_st]
            · simp only [↓reduceIte, map_add, map_smul, embedState_ket, hglue_st]
          have hfirst_eval (cm t : Bool) :
              (CX.mapWires eFirst).eval (ket (st cm t)) =
                ket (st (if ∀ i : Fin (m + 1), pref i = true then !cm else cm) t) := by
            have hst : ket (st cm t) = embedState eFirst (st cm t) (ket (snocBit pref cm)) := by
              rw [embedState_ket]; congr 1; funext k
              refine Fin.lastCases ?_ (fun j => ?_) k
              · have hnot : ∀ r, eFirst r ≠ Fin.last (m + 2) := fun r h =>
                  Fin.castSucc_ne_last r h
                rw [glue_of_not _ _ _ hnot]
              · have hk : j.castSucc = eFirst j := rfl
                rw [hk, glue_apply_emb, ← hk]; simp [st, snocBit_apply]
            rw [hst, LayeredCircuit.eval_mapWires_embedState, LayeredCircuit.eval_eq_unitaryEquiv,
              hmX, eval_multiControlled_ket]
            have hglue_f (cm' : Bool) :
                glue eFirst (snocBit pref cm') (st cm t) = st cm' t := by
              funext k
              refine Fin.lastCases ?_ (fun j => ?_) k
              · have hnot : ∀ r, eFirst r ≠ Fin.last (m + 2) := fun r h =>
                  Fin.castSucc_ne_last r h
                rw [glue_of_not _ _ _ hnot]; simp [st]
              · have hk : j.castSucc = eFirst j := rfl
                rw [hk, glue_apply_emb, ← hk]; simp [st, snocBit_apply]
            by_cases hall : ∀ i : Fin (m + 1), pref i = true
            · rw [ite_eq_left hall, ite_eq_left hall]
              have h01' : b0 ≠ b1 := b0_ne_b1
              have h10' : b1 ≠ b0 := h01'.symm
              cases cm <;>
                simp [Gate.not_apply, h01', h10', embedState_ket, hglue_f]
            · rw [ite_eq_right hall, ite_eq_right hall, embedState_ket, hglue_f]
          have hskip_eval (cm t : Bool) :
              (Ctop.mapWires eSkip).eval (ket (st cm t)) =
                if ∀ i : Fin (m + 1), pref i = true then
                  (W : Matrix _ _ ℂ) b0 (fun _ : Fin 1 => t) • ket (st cm false) +
                  (W : Matrix _ _ ℂ) b1 (fun _ : Fin 1 => t) • ket (st cm true)
                else ket (st cm t) := by
            have heSkip_last : eSkip (Fin.last (m + 1)) = Fin.last (m + 2) := by
              apply Fin.ext
              change (if h : (Fin.last (m + 1)).1 < m + 1 then (⟨(Fin.last (m +
                1)).1, by omega⟩ : Fin (m + 3)) else ⟨m + 2, by omega⟩).1 = m + 2
              rw [dite_eq_right (by simp)]
            have heSkip_cast (i : Fin (m + 1)) : eSkip i.castSucc = i.castSucc.castSucc := by
              apply Fin.ext
              change (if h : i.castSucc.1 < m + 1 then (⟨i.castSucc.1, by omega⟩ : Fin (m +
                3)) else ⟨m + 2, by omega⟩).1 = i.1
              rw [dite_eq_left (by simp [i.isLt])]; rfl
            have heSkip_ne (r : Fin (m + 2)) : eSkip r ≠ (Fin.last (m + 1)).castSucc := fun h => by
              have hv : (eSkip r).1 = m + 1 := congrArg Fin.val h
              change (if hr : r.1 < m + 1 then (⟨r.1, by omega⟩ : Fin (m + 3)) else ⟨m +
                2, by omega⟩).1 = m + 1 at hv
              by_cases hr : r.1 < m + 1
              · simp only [hr, ↓reduceDIte] at hv; omega
              · simp only [hr, ↓reduceDIte] at hv; omega
            have hst : ket (st cm t) = embedState eSkip (st cm t) (ket (snocBit pref t)) := by
              rw [embedState_ket]; congr 1; funext k
              refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun i => ?_) j) k
              · rw [← heSkip_last, glue_apply_emb, heSkip_last]; simp [st]
              · rw [glue_of_not _ _ _ heSkip_ne]
              · rw [← heSkip_cast i, glue_apply_emb, heSkip_cast i]; simp [st, snocBit_apply]
            have hglue_s (t' : Bool) : glue eSkip (snocBit pref t') (st cm t) = st cm t' := by
              funext k
              refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun i => ?_) j) k
              · rw [← heSkip_last, glue_apply_emb, heSkip_last]; simp [st]
              · rw [glue_of_not _ _ _ heSkip_ne]; simp [st, snocBit_apply]
              · rw [← heSkip_cast i, glue_apply_emb, heSkip_cast i]; simp [st, snocBit_apply]
            rw [hst, LayeredCircuit.eval_mapWires_embedState, LayeredCircuit.eval_eq_unitaryEquiv,
              hmT, eval_multiControlled_ket]
            by_cases hall : ∀ i : Fin (m + 1), pref i = true
            · rw [ite_eq_left hall, ite_eq_left hall, map_add, map_smul, map_smul, embedState_ket,
                embedState_ket, hglue_s, hglue_s]
            · rw [ite_eq_right hall, ite_eq_right hall, embedState_ket, hglue_s]
          -- Combine all 5 stages on `st cm t`!
          rw [hx_eq]
          set cm := x ⟨m + 1, by omega⟩
          set t := x (Fin.last (m + 2))
          simp only [circ, LayeredCircuit.eval_seq_cons, LayeredCircuit.eval_seq_nil]
          have hrhs : unitaryEquiv (multiControlled (m + 2) V) (ket (st cm t)) =
              if (∀ i : Fin (m + 1), pref i = true) ∧ cm = true then
                (V : Matrix _ _ ℂ) b0 (fun _ : Fin 1 => t) • ket (st cm false) +
                (V : Matrix _ _ ℂ) b1 (fun _ : Fin 1 => t) • ket (st cm true)
              else ket (st cm t) := by
            rw [show st cm t = snocBit (snocBit pref cm) t from rfl, eval_multiControlled_ket]
            have hiff : (∀ i : Fin (m + 2), snocBit pref cm i = true) ↔
                (∀ i : Fin (m + 1), pref i = true) ∧ cm = true := by
              constructor
              · intro h; exact ⟨fun i => by simpa [snocBit_apply] using h i.castSucc,
                  by simpa using h (Fin.last (m + 1))⟩
              · rintro ⟨hp, hc⟩ i
                refine Fin.lastCases (by simpa using hc)
                  (fun j => by simpa [snocBit_apply] using hp j) i
            rw [if_congr hiff rfl rfl]
          rw [hrhs]
          -- Helper for multiplying two 1-qubit gates in linear combination form
          have hWWd : star W * W = 1 := Subtype.ext (Unitary.coe_star_mul_self W)
          have hW_Wd : W * star W = 1 := Subtype.ext (Unitary.coe_mul_star_self W)
          by_cases hall : ∀ i : Fin (m + 1), pref i = true
          · have hall' : (∀ i : Fin (m + 1), pref i = true) ↔ True := iff_true_intro hall
            cases cm
            · -- `(hall = true, cm = false)`: `I · X · W† · X · W = W * W† = I`
              simp only [hall', Bool.false_eq_true, and_false, ↓reduceIte,
                hpair_eval W CW hmW, hfirst_eval, Bool.not_false, Bool.not_true,
                hpair_eval (star W) CWd hmWd, map_add, map_smul, hskip_eval]
              have hc0 :
                  (W : Matrix _ _ ℂ) b0 b0 *
                    ((star W : Gate 1) : Matrix _ _ ℂ) b0 (fun _ : Fin 1 => t) +
                  (W : Matrix _ _ ℂ) b0 b1 *
                    ((star W : Gate 1) : Matrix _ _ ℂ) b1 (fun _ : Fin 1 => t) =
                  ((W * star W : Gate 1) : Matrix _ _ ℂ) b0 (fun _ : Fin 1 => t) := by
                rw [gate1_mul_apply]
              have hc1 :
                  (W : Matrix _ _ ℂ) b1 b0 *
                    ((star W : Gate 1) : Matrix _ _ ℂ) b0 (fun _ : Fin 1 => t) +
                  (W : Matrix _ _ ℂ) b1 b1 *
                    ((star W : Gate 1) : Matrix _ _ ℂ) b1 (fun _ : Fin 1 => t) =
                  ((W * star W : Gate 1) : Matrix _ _ ℂ) b1 (fun _ : Fin 1 => t) := by
                rw [gate1_mul_apply]
              set k0 := ket (st false false)
              set k1 := ket (st false true)
              have hlin : ((star W : Gate 1) : Matrix _ _ ℂ) b0 (fun _ : Fin 1 => t) •
                    ((W : Matrix _ _ ℂ) b0 b0 • k0 + (W : Matrix _ _ ℂ) b1 b0 • k1) +
                  ((star W : Gate 1) : Matrix _ _ ℂ) b1 (fun _ : Fin 1 => t) •
                    ((W : Matrix _ _ ℂ) b0 b1 • k0 + (W : Matrix _ _ ℂ) b1 b1 • k1) =
                  (((W : Matrix _ _ ℂ) b0 b0 *
                      ((star W : Gate 1) : Matrix _ _ ℂ) b0 (fun _ : Fin 1 => t) +
                    (W : Matrix _ _ ℂ) b0 b1 *
                      ((star W : Gate 1) : Matrix _ _ ℂ) b1 (fun _ : Fin 1 => t)) • k0 +
                   ((W : Matrix _ _ ℂ) b1 b0 *
                      ((star W : Gate 1) : Matrix _ _ ℂ) b0 (fun _ : Fin 1 => t) +
                    (W : Matrix _ _ ℂ) b1 b1 *
                      ((star W : Gate 1) : Matrix _ _ ℂ) b1 (fun _ : Fin 1 => t)) • k1) := by
                module
              rw [hlin, hc0, hc1, hW_Wd]
              have h01 : b0 ≠ b1 := b0_ne_b1
              cases t <;> simp [k0, k1, h01, h01.symm]
            · -- `(hall = true, cm = true)`: `W · X · I · X · W = W * W = V`
              simp only [hall', and_self, Bool.false_eq_true, ↓reduceIte, hpair_eval W CW hmW,
                map_add, map_smul, hfirst_eval, Bool.not_true, Bool.not_false,
                hpair_eval (star W) CWd hmWd, hskip_eval]
              have hc0 : (W : Matrix _ _ ℂ) b0 b0 * (W : Matrix _ _ ℂ) b0 (fun _ : Fin 1 => t) +
                  (W : Matrix _ _ ℂ) b0 b1 * (W : Matrix _ _ ℂ) b1 (fun _ : Fin 1 => t) =
                  (V : Matrix _ _ ℂ) b0 (fun _ : Fin 1 => t) := by rw [← hW, gate1_mul_apply]
              have hc1 : (W : Matrix _ _ ℂ) b1 b0 * (W : Matrix _ _ ℂ) b0 (fun _ : Fin 1 => t) +
                  (W : Matrix _ _ ℂ) b1 b1 * (W : Matrix _ _ ℂ) b1 (fun _ : Fin 1 => t) =
                  (V : Matrix _ _ ℂ) b1 (fun _ : Fin 1 => t) := by rw [← hW, gate1_mul_apply]
              set k0 := ket (st true false)
              set k1 := ket (st true true)
              have hlin : (W : Matrix _ _ ℂ) b0 (fun _ : Fin 1 => t) •
                    ((W : Matrix _ _ ℂ) b0 b0 • k0 + (W : Matrix _ _ ℂ) b1 b0 • k1) +
                  (W : Matrix _ _ ℂ) b1 (fun _ : Fin 1 => t) •
                    ((W : Matrix _ _ ℂ) b0 b1 • k0 + (W : Matrix _ _ ℂ) b1 b1 • k1) =
                  (((W : Matrix _ _ ℂ) b0 b0 * (W : Matrix _ _ ℂ) b0 (fun _ : Fin 1 => t) +
                    (W : Matrix _ _ ℂ) b0 b1 * (W : Matrix _ _ ℂ) b1 (fun _ : Fin 1 => t)) • k0 +
                   ((W : Matrix _ _ ℂ) b1 b0 * (W : Matrix _ _ ℂ) b0 (fun _ : Fin 1 => t) +
                    (W : Matrix _ _ ℂ) b1 b1 * (W : Matrix _ _ ℂ) b1 (fun _ : Fin 1 => t)) • k1)
                      := by
                module
              rw [hlin, hc0, hc1]
          · cases cm
            · -- `(hall = false, cm = false)`: `I · I · I · I · I = I`
              simp only [hall, false_and, Bool.false_eq_true, ↓reduceIte,
                hpair_eval W CW hmW, hfirst_eval, hpair_eval (star W) CWd hmWd, hskip_eval]
            · -- `(hall = false, cm = true)`: `W · I · W† · I · I = W† * W = I`
              simp only [hall, false_and, ↓reduceIte, hpair_eval W CW hmW, map_add, map_smul,
                hfirst_eval, hpair_eval (star W) CWd hmWd, hskip_eval]
              have hc0 : ((star W : Gate 1)
                : Matrix _ _ ℂ) b0 b0 * (W : Matrix _ _ ℂ) b0 (fun _ : Fin 1 => t) +
                  ((star W : Gate 1)
                    : Matrix _ _ ℂ) b0 b1 * (W : Matrix _ _ ℂ) b1 (fun _ : Fin 1 => t) =
                  ((star W * W : Gate 1) : Matrix _ _ ℂ) b0 (fun _ : Fin 1 => t) := by
                rw [gate1_mul_apply]
              have hc1 : ((star W : Gate 1)
                : Matrix _ _ ℂ) b1 b0 * (W : Matrix _ _ ℂ) b0 (fun _ : Fin 1 => t) +
                  ((star W : Gate 1)
                    : Matrix _ _ ℂ) b1 b1 * (W : Matrix _ _ ℂ) b1 (fun _ : Fin 1 => t) =
                  ((star W * W : Gate 1) : Matrix _ _ ℂ) b1 (fun _ : Fin 1 => t) := by
                rw [gate1_mul_apply]
              set k0 := ket (st true false)
              set k1 := ket (st true true)
              have hlin : (W : Matrix _ _ ℂ) b0 (fun _ : Fin 1 => t) •
                    (((star W : Gate 1) : Matrix _ _ ℂ) b0 b0 • k0 +
                     ((star W : Gate 1) : Matrix _ _ ℂ) b1 b0 • k1) +
                  (W : Matrix _ _ ℂ) b1 (fun _ : Fin 1 => t) •
                    (((star W : Gate 1) : Matrix _ _ ℂ) b0 b1 • k0 +
                     ((star W : Gate 1) : Matrix _ _ ℂ) b1 b1 • k1) =
                  ((((star W : Gate 1)
                    : Matrix _ _ ℂ) b0 b0 * (W : Matrix _ _ ℂ) b0 (fun _ : Fin 1 => t) +
                    ((star W : Gate 1)
                      : Matrix _ _ ℂ) b0 b1 * (W : Matrix _ _ ℂ) b1 (fun _ : Fin 1 => t)) • k0 +
                   (((star W : Gate 1)
                     : Matrix _ _ ℂ) b1 b0 * (W : Matrix _ _ ℂ) b0 (fun _ : Fin 1 => t) +
                    ((star W : Gate 1)
                      : Matrix _ _ ℂ) b1 b1 * (W : Matrix _ _ ℂ) b1 (fun _ : Fin 1 => t)) • k1)
                        := by
                module
              rw [hlin, hc0, hc1, hWWd]
              have h01 : b0 ≠ b1 := b0_ne_b1
              cases t <;> simp [k0, k1, h01, h01.symm]
        apply Subtype.ext; ext y x
        have := congrArg (fun φ : Qubits (m + 3) => φ.ofLp y) (heval x)
        rw [LayeredCircuit.eval_ket_apply, unitaryEquiv_apply, mulVec, dotProduct,
          Finset.sum_eq_single x] at this
        · simpa [ket_apply] using this
        · intro z _ hz; rw [ket_apply, ite_eq_right hz, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h

end Papers.arxiv_2411_04953
