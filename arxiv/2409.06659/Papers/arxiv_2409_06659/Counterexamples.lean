module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengkai Zhu, Yu-Ao Chen, Zhiping Liu, Zhan
   Yu, Zanqiu Shen, Xin Wang, "Amortized Stabilizer Rényi Entropy of Quantum Dynamics",
   arXiv:2409.06659, https://arxiv.org/abs/2409.06659. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06659.TCountBounds

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples: Nonstabilizing Power and Ancilla Necessity

Formalizes two concrete single-qubit counterexamples from the main text of `arXiv:2409.06659`:
* Non-subadditivity of the nonstabilizing power `M_2(U)` (`main.tex:623-627`) on
  `U_1 = R_z(π) R_x(π/2) R_z(π/10)` and `U_2 = √T`.
* Necessity of ancillary qubits (`main.tex:574`) on `U = √T H √T`, whose Choi state satisfies
  `M_2(|Φ_U⟩) = 6 - log_2 49`, strictly exceeding `M_2(U |φ⟩)` for every single-qubit stabilizer
  state `|φ⟩`.

## Main definitions

* `Papers.arxiv_2409_06659.nonstabilizingPower1`: single-qubit nonstabilizing power `M_α(U)`.
* `Papers.arxiv_2409_06659.rotZGate` and `Papers.arxiv_2409_06659.rotXGate`: single-qubit
  Pauli rotations `R_z(θ) = e^{-i θ Z / 2}` and `R_x(θ) = e^{-i θ X / 2}`.

## Main results

* `Papers.arxiv_2409_06659.nonstabilizingPower_not_subadditive`:
  `M_2(U_1 U_2) > M_2(U_1) + M_2(U_2)`.
* `Papers.arxiv_2409_06659.ancilla_necessary_sqrtT_H_sqrtT`:
  `M_2(|Φ_U⟩) = 6 - log_2 49` and `∀ φ ∈ STAB_1, M_2(U |φ⟩) < M_2(|Φ_U⟩)`.
-/

public section

namespace Papers.arxiv_2409_06659

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped BigOperators ComplexConjugate

private theorem bool_add_eq8 (a b : Bool) : a + b = (a ^^ b) := rfl
private theorem bool_mul_eq8 (a b : Bool) : a * b = (a && b) := rfl

private theorem sum_fin1_bool8 {M : Type*} [AddCommMonoid M] (f : (Fin 1 → Bool) → M) :
    (∑ z : Fin 1 → Bool, f z) = f (fun _ => false) + f (fun _ => true) := by
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) f (fun b => f (fun _ => b)) (fun z => by
    congr 1; funext i; rw [Fin.eq_zero i]; rfl), Fintype.sum_bool, add_comm]

/-! ### Non-subadditivity of the nonstabilizing power (`main.tex:623-627`) -/

/-- The single-qubit nonstabilizing power (`main.tex:625`):
`M_α(U) = (1 / |STAB_1|) ∑_{|φ⟩ ∈ STAB_1} M_α(U |φ⟩)` averaged over the 6 distinct single-qubit
stabilizer states `|0⟩, |1⟩, |+⟩, |-⟩, |+i⟩, |-i⟩`. -/
noncomputable def nonstabilizingPower1 (α : ℝ) (U : Gate 1) : ℝ :=
  (1 / 6 : ℝ) *
    (stabilizerRenyiEntropy α (actGate U (zeroState 1)) +
     stabilizerRenyiEntropy α (actGate U one1State) +
     stabilizerRenyiEntropy α (actGate U plusState) +
     stabilizerRenyiEntropy α (actGate U minus1State) +
     stabilizerRenyiEntropy α (actGate U plusI1State) +
     stabilizerRenyiEntropy α (actGate U minusI1State))

/-- Single-qubit `Z`-rotation `R_z(θ) = e^{-i θ Z / 2} = diag(e^{-iθ/2}, e^{iθ/2})`. -/
noncomputable def rotZGate (θ : ℝ) : Gate 1 :=
  ⟨Matrix.of fun y x =>
      if y 0 = x 0 then
        if x 0 then Complex.exp (Complex.I * (θ / 2 : ℝ))
        else Complex.exp (-(Complex.I * (θ / 2 : ℝ)))
      else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    have hnorm1 : Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) *
        star (Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ)))) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj, map_neg, map_mul, Complex.conj_I,
        Complex.conj_ofReal, neg_mul, neg_neg, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have hnorm2 : Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
        star (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
        Complex.conj_ofReal, neg_mul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    simp only [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply, Matrix.of_apply,
      sum_fin1_bool8, Matrix.one_apply]
    have hiff : (y = x) ↔ y 0 = x 0 :=
      ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i]; exact h⟩
    rw [if_congr hiff rfl rfl]
    cases hy : y 0 <;> cases hx : x 0 <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, star_zero, mul_zero, zero_mul,
        add_zero, zero_add, hnorm1, hnorm2]⟩

/-- Single-qubit `X`-rotation `R_x(θ) = e^{-i θ X / 2} = cos(θ/2) I - i sin(θ/2) X`. -/
noncomputable def rotXGate (θ : ℝ) : Gate 1 :=
  ⟨Matrix.of fun y x =>
      if y 0 = x 0 then (Real.cos (θ / 2) : ℂ) else -Complex.I * (Real.sin (θ / 2) : ℂ), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    simp only [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply, Matrix.of_apply,
      sum_fin1_bool8, Matrix.one_apply]
    have hiff : (y = x) ↔ y 0 = x 0 :=
      ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i]; exact h⟩
    rw [if_congr hiff rfl rfl]
    have htrig : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
      exact_mod_cast (by rw [add_comm]; exact Real.sin_sq_add_cos_sq (θ / 2))
    have hc : star (Real.cos (θ / 2) : ℂ) = (Real.cos (θ / 2) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    have hs : star (-Complex.I * (Real.sin (θ / 2) : ℂ)) = Complex.I * (Real.sin (θ / 2) : ℂ) := by
      rw [star_mul', star_neg, Complex.star_def, Complex.conj_I, Complex.conj_ofReal, neg_neg,
        mul_comm]
    cases hy : y 0 <;> cases hx : x 0 <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, hc, hs]
    · linear_combination htrig - (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq
    · ring
    · ring
    · linear_combination htrig - (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq⟩

private theorem rotZGate_eq_smul_phaseGate (θ : ℝ) :
    (rotZGate θ).1 =
      Complex.exp (-(Complex.I * (θ / 2 : ℝ))) • (phaseGate θ).1 := by
  ext y x
  simp only [rotZGate, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, phaseGate_apply]
  by_cases h : y 0 = x 0
  · rw [ite_eq_left h, ite_eq_left h]
    cases x 0
    · simp
    · simp only [↓reduceIte, ← Complex.exp_add]
      congr 1; push_cast; ring
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

private theorem rotZGate_pi_mem_cliffordGroup : rotZGate Real.pi ∈ CliffordGroup 1 := by
  have hpi : (rotZGate Real.pi).1 =
      (-Complex.I) • hermPauli (fun _ => false) (fun _ => true) := by
    ext y x
    have hexp1 : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
      rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
    have hexp2 : Complex.exp (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ))) = -Complex.I := by
      rw [show -(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) =
          ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
    simp only [rotZGate, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hermPauli_apply]
    have hiff : (x = y + fun _ => false) ↔ y 0 = x 0 := by
      constructor
      · intro h; have := congrFun h 0; simp [bool_add_eq8] at this; exact this.symm
      · intro h; funext i; rw [Fin.eq_zero i]; simp [bool_add_eq8, h]
    rw [if_congr hiff rfl rfl]
    by_cases h : y 0 = x 0
    · rw [ite_eq_left h, ite_eq_left h]
      have hov : bitOverlapCount (fun _ : Fin 1 => false) (fun _ : Fin 1 => true) = 0 := by
        rw [bitOverlapCount_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _; simp
      have hdot : (fun _ : Fin 1 => true) ⬝ᵥ x = x 0 := by
        simp [dotProduct, bool_mul_eq8]
      rw [hov, hdot, hexp1, hexp2]
      cases x 0 <;> simp
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  rw [mem_cliffordGroup_iff_conj]
  intro a b
  have hmem := ((mem_cliffordGroup_iff_conj _).mp
    (hermPauliGate_mem_cliffordGroup (fun _ : Fin 1 => false) (fun _ : Fin 1 => true))) a b
  rcases hmem with ⟨s, a', b', heq⟩
  refine ⟨s, a', b', ?_⟩
  rw [hpi, conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul]
  have h1 : star (-Complex.I) * (-Complex.I) = 1 := by
    simp [Complex.conj_I, Complex.I_mul_I]
  rw [h1, one_smul]
  simpa [hermPauliGate_coe] using heq

private theorem rotXGate_pi_div_two_mem_cliffordGroup :
    rotXGate (Real.pi / 2) ∈ CliffordGroup 1 := by
  have heq : (rotXGate (Real.pi / 2)).1 =
      Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) •
        (Gate.hadamard * phaseS * Gate.hadamard : Gate 1).1 := by
    have hcos : Real.cos (Real.pi / 4) = (Real.sqrt 2)⁻¹ := by
      rw [Real.cos_pi_div_four, inv_eq_one_div, div_eq_div_iff (by positivity) (by positivity)]
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hsin : Real.sin (Real.pi / 4) = (Real.sqrt 2)⁻¹ := by
      rw [Real.sin_pi_div_four, inv_eq_one_div, div_eq_div_iff (by positivity) (by positivity)]
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hexp : Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) =
        ((Real.sqrt 2)⁻¹ : ℂ) - Complex.I * ((Real.sqrt 2)⁻¹ : ℂ) := by
      rw [show -(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) =
          ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, hcos, hsin]
      push_cast; ring
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      norm_cast; exact Real.sq_sqrt (by norm_num)
    have hcube : ((Real.sqrt 2 : ℂ)⁻¹) ^ 3 = (2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ := by
      rw [pow_succ, inv_pow, h2]
    ext y x
    simp only [rotXGate, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Submonoid.coe_mul,
      Matrix.mul_apply, sum_fin1_bool8, Gate.hadamard_apply, phaseS_apply,
      show Real.pi / 2 / 2 = Real.pi / 4 by ring, hcos, hsin, hexp]
    cases hy : y 0 <;> cases hx : x 0 <;> simp only [Bool.and_false, Bool.and_true,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, mul_zero, add_zero, zero_add,
      one_mul, mul_one, Complex.ofReal_inv] <;>
      ring_nf <;> simp only [Complex.I_sq, hcube] <;> ring
  rw [mem_cliffordGroup_iff_conj]
  intro a b
  have hC : Gate.hadamard * phaseS * Gate.hadamard ∈ CliffordGroup 1 :=
    mul_mem (mul_mem hadamard_mem_cliffordGroup phaseS_mem_cliffordGroup)
      hadamard_mem_cliffordGroup
  rcases ((mem_cliffordGroup_iff_conj _).mp hC) a b with ⟨s, a', b', hconj⟩
  refine ⟨s, a', b', ?_⟩
  rw [heq, conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul]
  have h1 : star (Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)))) *
      Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, map_neg, map_mul, Complex.conj_I,
      Complex.conj_ofReal, neg_mul, neg_neg, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [h1, one_smul]
  exact hconj

private theorem stabilizerRenyiEntropy_actGate_rotZGate (θ : ℝ) (ψ : PureState 1) :
    stabilizerRenyiEntropy 2 (actGate (rotZGate θ) ψ) =
      stabilizerRenyiEntropy 2 (actGate (phaseGate θ) ψ) := by
  have hsame : pureState (actGate (rotZGate θ) ψ).vec =
      pureState (actGate (phaseGate θ) ψ).vec := by
    have hphase : (actGate (rotZGate θ) ψ).vec =
        Complex.exp (-(Complex.I * (θ / 2 : ℝ))) • (actGate (phaseGate θ) ψ).vec := by
      ext x
      simp only [actGate_vec, unitaryEquiv_apply, PiLp.smul_apply, smul_eq_mul,
        rotZGate_eq_smul_phaseGate, Matrix.smul_mulVec, Pi.smul_apply]
    rw [hphase]
    ext y x
    simp only [pureState_apply, PiLp.smul_apply, smul_eq_mul, star_mul']
    have hnorm : Complex.exp (-(Complex.I * (θ / 2 : ℝ))) *
        star (Complex.exp (-(Complex.I * (θ / 2 : ℝ)))) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj, map_neg, map_mul, Complex.conj_I,
        Complex.conj_ofReal, neg_mul, neg_neg, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    calc (Complex.exp (-(Complex.I * (θ / 2 : ℝ))) * (actGate (phaseGate θ) ψ).vec.ofLp y) *
          (star (Complex.exp (-(Complex.I * (θ / 2 : ℝ)))) *
            star ((actGate (phaseGate θ) ψ).vec.ofLp x))
        = (Complex.exp (-(Complex.I * (θ / 2 : ℝ))) *
            star (Complex.exp (-(Complex.I * (θ / 2 : ℝ))))) *
          ((actGate (phaseGate θ) ψ).vec.ofLp y * star ((actGate (phaseGate θ) ψ).vec.ofLp x)) := by
          ring
      _ = _ := by rw [hnorm, one_mul]
  rw [stabilizerRenyiEntropy_two_eq, stabilizerRenyiEntropy_two_eq, pauliMoment_two_eq,
    pauliMoment_two_eq]
  congr 2; congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [pauliExpect_eq_re_trace, pauliExpect_eq_re_trace, hsame]

private theorem nonstabilizingPower1_two_phaseGate (θ : ℝ) :
    nonstabilizingPower1 2 (phaseGate θ) =
      (2 / 3 : ℝ) * (3 - Real.logb 2 (7 + Real.cos (4 * θ))) := by
  have hdiag_comm : ∀ (φ : PureState 1),
      pauliExpect (actGate (phaseGate θ) φ) (fun _ => false) (fun _ => true) =
        pauliExpect φ (fun _ => false) (fun _ => true) :=
    fun φ => (pauliExpect_actGate_phaseGate θ φ).1
  have h00 : ∀ χ : PureState 1,
      pauliExpect χ (fun _ => false) (fun _ => false) = 1 := fun χ => pauliExpect_zero_zero χ
  have hne_ft : (fun _ : Fin 1 => true) ≠ (fun _ : Fin 1 => false) :=
    fun h => by simpa using congrFun h 0
  have hstab_of_z : ∀ (χ : PureState 1),
      |pauliExpect χ (fun _ => false) (fun _ => true)| = 1 →
      stabilizerRenyiEntropy 2 χ = 0 := by
    intro χ hz
    rw [stabilizerRenyiEntropy_eq_zero_iff (by norm_num)]
    have hsum := sum_sq_pauliExpect χ
    simp only [sum_fin1_bool8, h00 χ, one_pow] at hsum
    have hz2 : (pauliExpect χ (fun _ => false) (fun _ => true)) ^ 2 = 1 := by
      rw [← sq_abs, hz]; norm_num
    have hX0 : pauliExpect χ (fun _ => true) (fun _ => false) = 0 := by
      nlinarith [sq_nonneg (pauliExpect χ (fun _ => true) (fun _ => true))]
    have hY0 : pauliExpect χ (fun _ => true) (fun _ => true) = 0 := by nlinarith
    have hcard : pauliStabCard χ = 2 ^ 1 := by
      rw [pauliStabCard_eq_card]
      have hset : (Finset.univ.filter fun ab : (Fin 1 → Bool) × (Fin 1 → Bool) =>
          |pauliExpect χ ab.1 ab.2| = 1) =
          {((fun _ => false), (fun _ => false)), ((fun _ => false), (fun _ => true))} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        have ha : a = (fun _ => false) ∨ a = (fun _ => true) := by
          cases h : a 0
          · left; funext i; rw [Fin.eq_zero i, h]
          · right; funext i; rw [Fin.eq_zero i, h]
        have hb : b = (fun _ => false) ∨ b = (fun _ => true) := by
          cases h : b 0
          · left; funext i; rw [Fin.eq_zero i, h]
          · right; funext i; rw [Fin.eq_zero i, h]
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · simp [h00 χ]
        · simp [hz]
        · simp [hX0, hne_ft]
        · simp [hY0, hne_ft]
      rw [hset, Finset.card_pair (by intro h; exact hne_ft (congrArg Prod.snd h).symm)]
      norm_num
    exact (isStabilizerState_iff_card_pauli χ).mpr hcard
  have h0 : stabilizerRenyiEntropy 2 (actGate (phaseGate θ) (zeroState 1)) = 0 :=
    hstab_of_z _ (by rw [hdiag_comm, pauliExpect_zero1.1]; norm_num)
  have h1 : stabilizerRenyiEntropy 2 (actGate (phaseGate θ) one1State) = 0 :=
    hstab_of_z _ (by rw [hdiag_comm, pauliExpect_one1State.1]; norm_num)
  have hplus : stabilizerRenyiEntropy 2 (actGate (phaseGate θ) plusState) =
      3 - Real.logb 2 (7 + Real.cos (4 * θ)) := by
    rw [← equatorialState_eq_actGate]
    exact stabilizerRenyiEntropy_two_equatorialState θ
  have hZ_apply : ∀ y x : Fin 1 → Bool,
      hermPauli (fun _ => false) (fun _ => true) y x =
        if x 0 = y 0 then (signVal (x 0) : ℂ) else 0 := by
    intro y x; rw [hermPauli_apply]
    have hiff : (x = y + fun _ => false) ↔ x 0 = y 0 :=
      ⟨fun h => by have := congrFun h 0; simpa [bool_add_eq8] using this,
        fun h => funext fun i => by rw [Fin.eq_zero i]; simp [bool_add_eq8, h]⟩
    have hov : bitOverlapCount (fun _ : Fin 1 => false) (fun _ : Fin 1 => true) = 0 := by
      rw [bitOverlapCount_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _; simp
    have hdot : (fun _ : Fin 1 => true) ⬝ᵥ x = x 0 := by simp [dotProduct, bool_mul_eq8]
    rw [if_congr hiff rfl rfl, hov, hdot, pow_zero, one_mul]
  have hcomm_Z : phaseGate θ * hermPauliGate (fun _ => false) (fun _ => true) =
      hermPauliGate (fun _ => false) (fun _ => true) * phaseGate θ := by
    apply Subtype.ext; ext y x
    simp only [Submonoid.coe_mul, Matrix.mul_apply, sum_fin1_bool8, phaseGate_apply,
      hermPauliGate_coe, hZ_apply]
    cases hy : y 0 <;> cases hx : x 0 <;> simp
  have hcomm_S : phaseGate θ * phaseS = phaseS * phaseGate θ := by
    apply Subtype.ext; ext y x
    simp only [Submonoid.coe_mul, Matrix.mul_apply, sum_fin1_bool8, phaseGate_apply, phaseS_apply]
    cases hy : y 0 <;> cases hx : x 0 <;> simp [mul_comm]
  have hminus : stabilizerRenyiEntropy 2 (actGate (phaseGate θ) minus1State) =
      3 - Real.logb 2 (7 + Real.cos (4 * θ)) := by
    rw [minus1State_eq, ← actGate_mul, hcomm_Z, actGate_mul,
      stabilizerRenyiEntropy_actGate_clifford 2 (hermPauliGate_mem_cliffordGroup _ _), hplus]
  have hplusI : stabilizerRenyiEntropy 2 (actGate (phaseGate θ) plusI1State) =
      3 - Real.logb 2 (7 + Real.cos (4 * θ)) := by
    rw [plusI1State_eq, ← actGate_mul, hcomm_S, actGate_mul,
      stabilizerRenyiEntropy_actGate_clifford 2 phaseS_mem_cliffordGroup, hplus]
  have hminusI : stabilizerRenyiEntropy 2 (actGate (phaseGate θ) minusI1State) =
      3 - Real.logb 2 (7 + Real.cos (4 * θ)) := by
    rw [minusI1State_eq, ← actGate_mul, hcomm_Z, actGate_mul,
      stabilizerRenyiEntropy_actGate_clifford 2 (hermPauliGate_mem_cliffordGroup _ _), hplusI]
  rw [nonstabilizingPower1, h0, h1, hplus, hminus, hplusI, hminusI]
  ring

/-- **Non-subadditivity of the nonstabilizing power** (`main.tex:627`):
for `U₁ = R_z(π) R_x(π/2) R_z(π/10)` and `U₂ = √T`,
`M_2(U₁ U₂) > M_2(U₁) + M_2(U₂)`. -/
theorem nonstabilizingPower_not_subadditive :
    let U₁ : Gate 1 := rotZGate Real.pi * rotXGate (Real.pi / 2) * rotZGate (Real.pi / 10)
    let U₂ : Gate 1 := sqrtTGate
    nonstabilizingPower1 2 U₁ + nonstabilizingPower1 2 U₂ <
      nonstabilizingPower1 2 (U₁ * U₂) := by
  intro U₁ U₂
  have hC : rotZGate Real.pi * rotXGate (Real.pi / 2) ∈ CliffordGroup 1 :=
    mul_mem rotZGate_pi_mem_cliffordGroup rotXGate_pi_div_two_mem_cliffordGroup
  have hnsp_cliff : ∀ (C : Gate 1), C ∈ CliffordGroup 1 → ∀ U : Gate 1,
      nonstabilizingPower1 2 (C * U) = nonstabilizingPower1 2 U := by
    intro C hCl U
    simp only [nonstabilizingPower1, actGate_mul,
      stabilizerRenyiEntropy_actGate_clifford 2 hCl]
  have hnsp_rotZ : ∀ θ : ℝ,
      nonstabilizingPower1 2 (rotZGate θ) = nonstabilizingPower1 2 (phaseGate θ) := by
    intro θ
    simp only [nonstabilizingPower1, stabilizerRenyiEntropy_actGate_rotZGate]
  have hU₁ : nonstabilizingPower1 2 U₁ =
      (2 / 3 : ℝ) * (3 - Real.logb 2 (7 + Real.cos (2 * Real.pi / 5))) := by
    change nonstabilizingPower1 2 ((rotZGate Real.pi * rotXGate (Real.pi / 2)) *
      rotZGate (Real.pi / 10)) = _
    rw [hnsp_cliff _ hC, hnsp_rotZ, nonstabilizingPower1_two_phaseGate,
      show 4 * (Real.pi / 10) = 2 * Real.pi / 5 by ring]
  have hU₂ : nonstabilizingPower1 2 U₂ = (2 / 3 : ℝ) * (3 - Real.logb 2 7) := by
    change nonstabilizingPower1 2 sqrtTGate = _
    rw [sqrtTGate_eq_phaseGate, nonstabilizingPower1_two_phaseGate,
      show 4 * (Real.pi / 8) = Real.pi / 2 by ring, Real.cos_pi_div_two, add_zero]
  have hphase_mul : ∀ a b : ℝ, phaseGate a * phaseGate b = phaseGate (a + b) := by
    intro a b
    apply Subtype.ext; ext y x
    simp only [Submonoid.coe_mul, Matrix.mul_apply, sum_fin1_bool8, phaseGate_apply]
    cases hy : y 0 <;> cases hx : x 0 <;> simp [← Complex.exp_add]
    congr 1; ring
  have hU₁U₂ : nonstabilizingPower1 2 (U₁ * U₂) =
      (2 / 3 : ℝ) * (3 - Real.logb 2 (7 - Real.cos (Real.pi / 10))) := by
    have hassoc : U₁ * U₂ = (rotZGate Real.pi * rotXGate (Real.pi / 2)) *
        (rotZGate (Real.pi / 10) * sqrtTGate) := by simp [U₁, U₂, mul_assoc]
    rw [hassoc, hnsp_cliff _ hC]
    have hrot_sqrt : ∀ φ : PureState 1,
        stabilizerRenyiEntropy 2 (actGate (rotZGate (Real.pi / 10) * sqrtTGate) φ) =
          stabilizerRenyiEntropy 2 (actGate (phaseGate (9 * Real.pi / 40)) φ) := by
      intro φ
      rw [actGate_mul, stabilizerRenyiEntropy_actGate_rotZGate, ← actGate_mul,
        sqrtTGate_eq_phaseGate, hphase_mul,
        show Real.pi / 10 + Real.pi / 8 = 9 * Real.pi / 40 by ring]
    have hrew : nonstabilizingPower1 2 (rotZGate (Real.pi / 10) * sqrtTGate) =
        nonstabilizingPower1 2 (phaseGate (9 * Real.pi / 40)) := by
      simp only [nonstabilizingPower1, hrot_sqrt]
    rw [hrew, nonstabilizingPower1_two_phaseGate,
      show 4 * (9 * Real.pi / 40) = Real.pi - Real.pi / 10 by ring, Real.cos_pi_sub,
      ← sub_eq_add_neg]
  rw [hU₁, hU₂, hU₁U₂]
  have hcos1_gt : (9 / 10 : ℝ) < Real.cos (Real.pi / 10) := by
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hsq : 1 - (Real.pi / 10) ^ 2 / 2 ≤ Real.cos (Real.pi / 10) := by
      have hsin : Real.sin (Real.pi / 20) ≤ Real.pi / 20 := Real.sin_le (by linarith)
      have hsin_nn : 0 ≤ Real.sin (Real.pi / 20) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have hcos2 : Real.cos (Real.pi / 10) = 1 - 2 * Real.sin (Real.pi / 20) ^ 2 := by
        rw [show Real.pi / 10 = 2 * (Real.pi / 20) by ring, Real.cos_two_mul']
        have := Real.sin_sq_add_cos_sq (Real.pi / 20)
        linarith
      nlinarith
    nlinarith
  have hcos2_nn : 0 ≤ Real.cos (2 * Real.pi / 5) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hposA : 0 < 7 - Real.cos (Real.pi / 10) := by linarith [Real.cos_le_one (Real.pi / 10)]
  have hposB : 0 < 7 + Real.cos (2 * Real.pi / 5) := by linarith
  have hineq : 8 * (7 - Real.cos (Real.pi / 10)) < 7 * (7 + Real.cos (2 * Real.pi / 5)) := by
    nlinarith
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hineq
  rw [Real.logb_mul (by norm_num) (ne_of_gt hposA),
    Real.logb_mul (by norm_num) (ne_of_gt hposB),
    show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  norm_num at hlog
  linarith

/-! ### Ancilla necessity remark (`main.tex:574`): `U = √T H √T` -/

private theorem pauliExpect_choi_fin1 (U : Gate 1) (a₁ b₁ a₂ b₂ : Fin 1 → Bool) :
    pauliExpect (choiState U) (Fin.append a₁ a₂) (Fin.append b₁ b₂) =
      (2 : ℝ)⁻¹ * signVal (a₂ ⬝ᵥ b₂) *
        (U.1ᴴ * hermPauli a₁ b₁ * U.1 * hermPauli a₂ b₂).trace.re := by
  rw [pauliExpect_eq_re_trace, pauliExpect_maxEntangled_tensor_mul]
  have hdiv : ((signVal (a₂ ⬝ᵥ b₂) : ℂ) *
      (U.1ᴴ * hermPauli a₁ b₁ * U.1 * hermPauli a₂ b₂).trace / (2 ^ 1 : ℂ)) =
      (((2 : ℝ)⁻¹ * signVal (a₂ ⬝ᵥ b₂) : ℝ) : ℂ) *
        (U.1ᴴ * hermPauli a₁ b₁ * U.1 * hermPauli a₂ b₂).trace := by
    push_cast; ring
  rw [hdiv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- **Ancilla necessity remark (`main.tex:574`)**: for `U = √T H √T`, the Choi state `|Φ_U⟩`
(using 1 ancillary qubit) achieves `M_2(|Φ_U⟩) = 6 - log_2 49`, strictly larger than
`M_2(U |φ⟩)` for every single-qubit stabilizer state `|φ⟩`. -/
theorem ancilla_necessary_sqrtT_H_sqrtT :
    let U : Gate 1 := sqrtTGate * Gate.hadamard * sqrtTGate
    stabilizerRenyiEntropy 2 (choiState U) = 6 - Real.logb 2 49 ∧
    ∀ φ : PureState 1, IsStabilizerState φ →
      stabilizerRenyiEntropy 2 (actGate U φ) < stabilizerRenyiEntropy 2 (choiState U) := by
  intro U
  set c := Real.cos (Real.pi / 8)
  set s := Real.sin (Real.pi / 8)
  have hcs2 : c ^ 2 + s ^ 2 = 1 := by rw [add_comm]; exact Real.sin_sq_add_cos_sq (Real.pi / 8)
  have h2sc : 2 * s * c = (Real.sqrt 2)⁻¹ := by
    have h := Real.sin_two_mul (Real.pi / 8)
    rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.sin_pi_div_four] at h
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hinv : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
      rw [inv_eq_one_div, div_eq_div_iff (by positivity) (by positivity)]; nlinarith only [h2]
    linarith only [h, hinv]
  have hc2_sub_s2 : c ^ 2 - s ^ 2 = (Real.sqrt 2)⁻¹ := by
    have h := Real.cos_two_mul (Real.pi / 8)
    rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four] at h
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hinv : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
      rw [inv_eq_one_div, div_eq_div_iff (by positivity) (by positivity)]; nlinarith only [h2]
    linarith only [h, hinv, hcs2]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hinv2 : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, hs2]; norm_num
  have hsc2 : s ^ 2 * c ^ 2 = 1 / 8 := by
    calc s ^ 2 * c ^ 2 = (2 * s * c) ^ 2 / 4 := by ring
      _ = (Real.sqrt 2)⁻¹ ^ 2 / 4 := by rw [h2sc]
      _ = 1 / 8 := by rw [hinv2]; norm_num
  have hc4_add_s4 : c ^ 4 + s ^ 4 = 3 / 4 := by nlinarith only [hcs2, hsc2]
  have hc4_sub_s4 : c ^ 4 - s ^ 4 = (Real.sqrt 2)⁻¹ := by nlinarith only [hcs2, hc2_sub_s2]
  have hc8_add_s8 : c ^ 8 + s ^ 8 = 17 / 32 := by nlinarith only [hc4_add_s4, hsc2]
  have hP1 : ∀ a b y x : Fin 1 → Bool,
      hermPauli a b y x =
        if x 0 = (y 0 ^^ a 0) then
          Complex.I ^ (if a 0 && b 0 then 1 else 0) * (signVal (b 0 && x 0) : ℂ)
        else 0 := by
    intro a b y x; rw [hermPauli_apply]
    have hiff : (x = y + a) ↔ x 0 = (y 0 ^^ a 0) :=
      ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i]; exact h⟩
    have hov : bitOverlapCount a b = if a 0 && b 0 then 1 else 0 := by
      rw [bitOverlapCount_eq_card, Finset.card_filter, Fin.sum_univ_one]
    have hdot : b ⬝ᵥ x = (b 0 && x 0) := by simp [dotProduct, bool_mul_eq8]
    rw [if_congr hiff rfl rfl, hov, hdot]
  have hH_conj :
      Gate.hadamard.1ᴴ * hermPauli (fun _ => false) (fun _ => false) * Gate.hadamard.1 =
        hermPauli (fun _ => false) (fun _ => false) ∧
      Gate.hadamard.1ᴴ * hermPauli (fun _ => false) (fun _ => true) * Gate.hadamard.1 =
        hermPauli (fun _ => true) (fun _ => false) ∧
      Gate.hadamard.1ᴴ * hermPauli (fun _ => true) (fun _ => false) * Gate.hadamard.1 =
        hermPauli (fun _ => false) (fun _ => true) ∧
      Gate.hadamard.1ᴴ * hermPauli (fun _ => true) (fun _ => true) * Gate.hadamard.1 =
        (-1 : ℂ) • hermPauli (fun _ => true) (fun _ => true) := by
    have hHh : Gate.hadamard.1ᴴ = Gate.hadamard.1 := by
      ext y x; simp only [conjTranspose_apply, Gate.hadamard_apply]
      cases y 0 <;> cases x 0 <;> simp [Complex.conj_ofReal]
    have hinv2C : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
      rw [inv_pow, ← Complex.ofReal_pow, hs2]; norm_num
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (
      ext y x; rw [hHh]
      simp only [Matrix.mul_apply, sum_fin1_bool8, Gate.hadamard_apply, hP1, Matrix.smul_apply,
        smul_eq_mul]
      cases hy : y 0 <;> cases hx : x 0 <;> simp only [Bool.and_false, Bool.and_true,
        Bool.false_xor, Bool.true_xor, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
        signVal_false, signVal_true, Complex.ofReal_one, Complex.ofReal_neg, Complex.ofReal_inv,
        pow_zero, pow_one, mul_zero, zero_add, one_mul, mul_one, neg_mul,
        mul_neg, neg_neg] <;> ring_nf <;> simp only [hinv2C] <;> ring)
  have hsqrtT_conj :
      sqrtTGate.1ᴴ * hermPauli (fun _ => false) (fun _ => false) * sqrtTGate.1 =
        hermPauli (fun _ => false) (fun _ => false) ∧
      sqrtTGate.1ᴴ * hermPauli (fun _ => false) (fun _ => true) * sqrtTGate.1 =
        hermPauli (fun _ => false) (fun _ => true) ∧
      sqrtTGate.1ᴴ * hermPauli (fun _ => true) (fun _ => false) * sqrtTGate.1 =
        (c : ℂ) • hermPauli (fun _ => true) (fun _ => false) -
          (s : ℂ) • hermPauli (fun _ => true) (fun _ => true) ∧
      sqrtTGate.1ᴴ * hermPauli (fun _ => true) (fun _ => true) * sqrtTGate.1 =
        (s : ℂ) • hermPauli (fun _ => true) (fun _ => false) +
          (c : ℂ) • hermPauli (fun _ => true) (fun _ => true) := by
    rw [sqrtTGate_eq_phaseGate]
    have hexp1 : Complex.exp (Complex.I * ((Real.pi : ℂ) / 8)) = (c : ℂ) + Complex.I * (s : ℂ) := by
      rw [show Complex.I * ((Real.pi : ℂ) / 8) = ((Real.pi / 8 : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
    have hexp2 : Complex.exp (-(Complex.I * ((Real.pi : ℂ) / 8))) =
        (c : ℂ) - Complex.I * (s : ℂ) := by
      rw [show -(Complex.I * ((Real.pi : ℂ) / 8)) = ((-(Real.pi / 8) : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]; ring
    have hPh_apply : ∀ u v : Fin 1 → Bool,
        (phaseGate (Real.pi / 8)).1 u v =
          if u 0 = v 0 then (if u 0 then Complex.exp (Complex.I * ((Real.pi : ℂ) / 8)) else 1)
          else 0 := by
      intro u v; rw [phaseGate_apply]
      by_cases h : u 0 = v 0
      · rw [ite_eq_left h, ite_eq_left h, h]; push_cast; rfl
      · rw [ite_eq_right h, ite_eq_right h]
    have hPh : ∀ u v : Fin 1 → Bool,
        (phaseGate (Real.pi / 8)).1ᴴ u v =
          if v 0 = u 0 then (if u 0 then Complex.exp (-(Complex.I * ((Real.pi : ℂ) / 8))) else 1)
          else 0 := by
      intro u v; rw [conjTranspose_apply, hPh_apply]
      by_cases h : v 0 = u 0
      · rw [ite_eq_left h, ite_eq_left h, h]
        cases u 0
        · simp
        · simp only [↓reduceIte]
          rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, map_div₀,
            Complex.conj_ofReal, map_ofNat, neg_mul]
      · rw [ite_eq_right h, ite_eq_right h, star_zero]
    have hnorm : Complex.exp (-(Complex.I * ((Real.pi : ℂ) / 8))) *
        Complex.exp (Complex.I * ((Real.pi : ℂ) / 8)) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext y x; simp only [Matrix.mul_apply, sum_fin1_bool8, hPh, hPh_apply, hP1]
      cases hy : y 0 <;> cases hx : x 0
      · simp
      · simp
      · simp
      · simp [hnorm]
    · ext y x; simp only [Matrix.mul_apply, sum_fin1_bool8, hPh, hPh_apply, hP1]
      cases hy : y 0 <;> cases hx : x 0
      · simp
      · simp
      · simp
      · simp [hnorm]
    · ext y x
      simp only [Matrix.mul_apply, sum_fin1_bool8, hPh, hPh_apply, hP1, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul]
      cases hy : y 0 <;> cases hx : x 0
      · simp
      · simp [hexp1]; ring
      · simp [hexp2]; ring
      · simp
    · ext y x
      simp only [Matrix.mul_apply, sum_fin1_bool8, hPh, hPh_apply, hP1, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]
      cases hy : y 0 <;> cases hx : x 0
      · simp
      · simp [hexp1]; ring_nf; simp [Complex.I_sq]
      · simp [hexp2]; ring_nf; simp [Complex.I_sq]
      · simp
  let I1 := hermPauli (fun _ : Fin 1 => false) (fun _ => false)
  let Z1 := hermPauli (fun _ : Fin 1 => false) (fun _ => true)
  let X1 := hermPauli (fun _ : Fin 1 => true) (fun _ => false)
  let Y1 := hermPauli (fun _ : Fin 1 => true) (fun _ => true)
  have hU_conj_step : ∀ M : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ,
      U.1ᴴ * M * U.1 =
        sqrtTGate.1ᴴ * (Gate.hadamard.1ᴴ * (sqrtTGate.1ᴴ * M * sqrtTGate.1) * Gate.hadamard.1) *
          sqrtTGate.1 := by
    intro M
    simp only [U, Submonoid.coe_mul, conjTranspose_mul, Matrix.mul_assoc]
  have hU_I : U.1ᴴ * I1 * U.1 = I1 := by
    rw [hU_conj_step, hsqrtT_conj.1, hH_conj.1, hsqrtT_conj.1]
  have hU_Z : U.1ᴴ * Z1 * U.1 = (c : ℂ) • X1 - (s : ℂ) • Y1 := by
    rw [hU_conj_step, hsqrtT_conj.2.1, hH_conj.2.1, hsqrtT_conj.2.2.1]
  have hU_X : U.1ᴴ * X1 * U.1 =
      (s ^ 2 : ℂ) • X1 + (s * c : ℂ) • Y1 + (c : ℂ) • Z1 := by
    rw [hU_conj_step, hsqrtT_conj.2.2.1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hH_conj.2.2.1, hH_conj.2.2.2,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hsqrtT_conj.2.1, hsqrtT_conj.2.2.2]
    ext y x
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, X1, Y1, Z1]
    ring
  have hU_Y : U.1ᴴ * Y1 * U.1 =
      (-(s * c) : ℂ) • X1 + (-(c ^ 2) : ℂ) • Y1 + (s : ℂ) • Z1 := by
    rw [hU_conj_step, hsqrtT_conj.2.2.2, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hH_conj.2.2.1, hH_conj.2.2.2,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hsqrtT_conj.2.1, hsqrtT_conj.2.2.2]
    ext y x
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, X1, Y1, Z1]
    ring
  have htr_pauli : ∀ a b c' d' : Fin 1 → Bool,
      (hermPauli a b * hermPauli c' d').trace =
        if a 0 = c' 0 ∧ b 0 = d' 0 then (2 : ℂ) else 0 := by
    intro a b c' d'
    rw [hermPauli_trace_mul]
    have hiff : (a = c' ∧ b = d') ↔ a 0 = c' 0 ∧ b 0 = d' 0 :=
      ⟨fun ⟨h1, h2⟩ => ⟨congrFun h1 0, congrFun h2 0⟩,
        fun ⟨h1, h2⟩ => ⟨funext fun i => by rw [Fin.eq_zero i]; exact h1,
          funext fun i => by rw [Fin.eq_zero i]; exact h2⟩⟩
    rw [if_congr hiff rfl rfl]; norm_num
  have hchoi_R2 : pauliMoment 2 (choiState U) = 49 / 64 := by
    rw [pauliMoment_two_eq]
    rw [← Fintype.sum_equiv (Fin.appendEquiv 1 1) _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hinner_eq : ∀ a₁ a₂ : Fin 1 → Bool,
        (∑ b : Fin (1 + 1) → Bool, (pauliExpect (choiState U) (Fin.append a₁ a₂) b) ^ 4) =
          ∑ b₁ : Fin 1 → Bool, ∑ b₂ : Fin 1 → Bool,
            ((2 : ℝ)⁻¹ * (U.1ᴴ * hermPauli a₁ b₁ * U.1 * hermPauli a₂ b₂).trace.re) ^ 4 := by
      intro a₁ a₂
      rw [← Fintype.sum_equiv (Fin.appendEquiv 1 1) _ _ (fun _ => rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
      change (pauliExpect (choiState U) (Fin.append a₁ a₂) (Fin.append b₁ b₂)) ^ 4 = _
      rw [pauliExpect_choi_fin1]
      have hs4 : (signVal (a₂ ⬝ᵥ b₂) : ℝ) ^ 4 = 1 := by cases a₂ ⬝ᵥ b₂ <;> norm_num
      calc ((2 : ℝ)⁻¹ * signVal (a₂ ⬝ᵥ b₂) *
            (U.1ᴴ * hermPauli a₁ b₁ * U.1 * hermPauli a₂ b₂).trace.re) ^ 4
          = (signVal (a₂ ⬝ᵥ b₂) : ℝ) ^ 4 *
              ((2 : ℝ)⁻¹ * (U.1ᴴ * hermPauli a₁ b₁ * U.1 * hermPauli a₂ b₂).trace.re) ^ 4 := by
            ring
        _ = _ := by rw [hs4, one_mul]
    simp_rw [show ∀ (a₁ a₂ : Fin 1 → Bool),
        (Fin.appendEquiv 1 1) (a₁, a₂) = Fin.append a₁ a₂ from fun _ _ => rfl, hinner_eq]
    simp only [sum_fin1_bool8]
    change (2 ^ (1 + 1) : ℝ)⁻¹ * _ = 49 / 64
    simp only [show hermPauli (fun _ : Fin 1 => false) (fun _ => false) = I1 from rfl,
      show hermPauli (fun _ : Fin 1 => false) (fun _ => true) = Z1 from rfl,
      show hermPauli (fun _ : Fin 1 => true) (fun _ => false) = X1 from rfl,
      show hermPauli (fun _ : Fin 1 => true) (fun _ => true) = Y1 from rfl,
      hU_I, hU_Z, hU_X, hU_Y,
      Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul, htr_pauli,
      I1, Z1, X1, Y1]
    have hre_num : ∀ (r : ℝ), ((r : ℂ) * 2).re = r * 2 := fun r => by
      rw [show (r : ℂ) * 2 = ((r * 2 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    have hre2 : (2 : ℂ).re = 2 := rfl
    simp only [Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and, ↓reduceIte,
      mul_zero, add_zero, zero_add, sub_zero, zero_sub, Complex.neg_re, Complex.zero_re, hre2,
      show ((s ^ 2 : ℂ) * 2) = (((s ^ 2 : ℝ) : ℂ) * 2) by push_cast; rfl,
      show ((s * c : ℂ) * 2) = (((s * c : ℝ) : ℂ) * 2) by push_cast; rfl,
      show ((-(s * c) : ℂ) * 2) = (((-(s * c) : ℝ) : ℂ) * 2) by push_cast; rfl,
      show ((-(c ^ 2) : ℂ) * 2) = (((-(c ^ 2) : ℝ) : ℂ) * 2) by push_cast; rfl,
      hre_num]
    trans (1 + 2 * (c ^ 4 + s ^ 4) + (c ^ 8 + s ^ 8) + 2 * (s ^ 2 * c ^ 2) ^ 2) / 4
    · ring
    · rw [hc4_add_s4, hc8_add_s8, hsc2]; norm_num
  have hchoi_M2 : stabilizerRenyiEntropy 2 (choiState U) = 6 - Real.logb 2 49 := by
    rw [stabilizerRenyiEntropy_two_eq, hchoi_R2, Real.logb_div (by norm_num) (by norm_num),
      show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one]
    norm_num
  refine ⟨hchoi_M2, ?_⟩
  intro φ hφ
  rw [stabilizerRenyiEntropy_two_eq, stabilizerRenyiEntropy_two_eq, hchoi_R2]
  suffices hR2_gt : (49 / 64 : ℝ) < pauliMoment 2 (actGate U φ) by
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num) hR2_gt
    linarith only [hlog]
  have hsame_M : ∀ ψ : PureState 1, pureState φ.vec = pureState ψ.vec →
      pauliMoment 2 (actGate U φ) = pauliMoment 2 (actGate U ψ) := by
    intro ψ hsame
    rw [pauliMoment_two_eq, pauliMoment_two_eq]
    congr 1; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [pauliExpect_actGate, pauliExpect_actGate, hsame]
  have h00 : ∀ χ : PureState 1,
      pauliExpect χ (fun _ => false) (fun _ => false) = 1 := fun χ => pauliExpect_zero_zero χ
  have hR2_from_bloch : ∀ ψ : PureState 1,
      let z := pauliExpect ψ (fun _ => false) (fun _ => true)
      let x := pauliExpect ψ (fun _ => true) (fun _ => false)
      let y := pauliExpect ψ (fun _ => true) (fun _ => true)
      pauliMoment 2 (actGate U ψ) =
        (1 + (c * x - s * y) ^ 4 + (s ^ 2 * x + s * c * y + c * z) ^ 4 +
          (-(s * c) * x - c ^ 2 * y + s * z) ^ 4) / 2 := by
    intro ψ
    rw [pauliMoment_two_eq]
    simp only [sum_fin1_bool8, h00, one_pow]
    have hZ : pauliExpect (actGate U ψ) (fun _ => false) (fun _ => true) =
        c * pauliExpect ψ (fun _ => true) (fun _ => false) -
          s * pauliExpect ψ (fun _ => true) (fun _ => true) := by
      rw [pauliExpect_actGate, show hermPauli (fun _ => false) (fun _ => true) = Z1 from rfl,
        hU_Z, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_sub,
        Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
        trace_pureState_mul_hermPauli_eq_ofReal, trace_pureState_mul_hermPauli_eq_ofReal]
      simp [Complex.sub_re, Complex.mul_re]
    have hX : pauliExpect (actGate U ψ) (fun _ => true) (fun _ => false) =
        s ^ 2 * pauliExpect ψ (fun _ => true) (fun _ => false) +
          s * c * pauliExpect ψ (fun _ => true) (fun _ => true) +
          c * pauliExpect ψ (fun _ => false) (fun _ => true) := by
      rw [pauliExpect_actGate, show hermPauli (fun _ => true) (fun _ => false) = X1 from rfl,
        hU_X, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
        Matrix.trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        trace_pureState_mul_hermPauli_eq_ofReal, trace_pureState_mul_hermPauli_eq_ofReal,
        trace_pureState_mul_hermPauli_eq_ofReal]
      simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_add,
        Complex.ofReal_re]
    have hY : pauliExpect (actGate U ψ) (fun _ => true) (fun _ => true) =
        -(s * c) * pauliExpect ψ (fun _ => true) (fun _ => false) -
          c ^ 2 * pauliExpect ψ (fun _ => true) (fun _ => true) +
          s * pauliExpect ψ (fun _ => false) (fun _ => true) := by
      rw [pauliExpect_actGate, show hermPauli (fun _ => true) (fun _ => true) = Y1 from rfl,
        hU_Y, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
        Matrix.trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        trace_pureState_mul_hermPauli_eq_ofReal, trace_pureState_mul_hermPauli_eq_ofReal,
        trace_pureState_mul_hermPauli_eq_ofReal]
      simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
        ← Complex.ofReal_add, Complex.ofReal_re]
      ring
    rw [hZ, hX, hY]; ring
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    have hlt : Real.sqrt 2 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith only [hlt, h4]
  have hsqrt2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hc4_val : c ^ 4 = (3 + 2 * Real.sqrt 2) / 8 := by
    have h1 : c ^ 4 = (3 / 4 + (Real.sqrt 2)⁻¹) / 2 := by linarith only [hc4_add_s4, hc4_sub_s4]
    have h2 : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
      rw [inv_eq_one_div, div_eq_div_iff (by positivity) (by positivity)]; nlinarith only [hs2]
    linarith only [h1, h2]
  have hs4_val : s ^ 4 = (3 - 2 * Real.sqrt 2) / 8 := by linarith only [hc4_add_s4, hc4_val]
  have hs8_val : s ^ 8 = (17 - 12 * Real.sqrt 2) / 64 := by
    have hsq : s ^ 8 = (s ^ 4) ^ 2 := by ring
    rw [hsq, hs4_val]; nlinarith only [hs2]
  have hc8_val : c ^ 8 = (17 + 12 * Real.sqrt 2) / 64 := by
    have hsq : c ^ 8 = (c ^ 4) ^ 2 := by ring
    rw [hsq, hc4_val]; nlinarith only [hs2]
  rcases pureState_fin1_stabilizer_cases hφ with h | h | h | h | h | h
  · rw [hsame_M _ h, hR2_from_bloch, pauliExpect_zero1.1, pauliExpect_zero1.2.1,
      pauliExpect_zero1.2.2]
    have heq : (1 + (c * 0 - s * 0) ^ 4 + (s ^ 2 * 0 + s * c * 0 + c * 1) ^ 4 +
        (-(s * c) * 0 - c ^ 2 * 0 + s * 1) ^ 4) / 2 = (1 + (c ^ 4 + s ^ 4)) / 2 := by ring
    rw [heq, hc4_add_s4]; norm_num
  · rw [hsame_M _ h, hR2_from_bloch, pauliExpect_one1State.1, pauliExpect_one1State.2.1,
      pauliExpect_one1State.2.2]
    have heq : (1 + (c * 0 - s * 0) ^ 4 + (s ^ 2 * 0 + s * c * 0 + c * -1) ^ 4 +
        (-(s * c) * 0 - c ^ 2 * 0 + s * -1) ^ 4) / 2 = (1 + (c ^ 4 + s ^ 4)) / 2 := by ring
    rw [heq, hc4_add_s4]; norm_num
  · rw [hsame_M _ h, hR2_from_bloch, pauliExpect_plusState.1, pauliExpect_plusState.2.1,
      pauliExpect_plusState.2.2]
    have heq : (1 + (c * 1 - s * 0) ^ 4 + (s ^ 2 * 1 + s * c * 0 + c * 0) ^ 4 +
        (-(s * c) * 1 - c ^ 2 * 0 + s * 0) ^ 4) / 2 =
        (1 + c ^ 4 + s ^ 8 + (s ^ 2 * c ^ 2) ^ 2) / 2 := by ring
    rw [heq, hc4_val, hs8_val, hsc2]; linarith only [hsqrt2_nn]
  · rw [hsame_M _ h, hR2_from_bloch, pauliExpect_minus1State.1, pauliExpect_minus1State.2.1,
      pauliExpect_minus1State.2.2]
    have heq : (1 + (c * -1 - s * 0) ^ 4 + (s ^ 2 * -1 + s * c * 0 + c * 0) ^ 4 +
        (-(s * c) * -1 - c ^ 2 * 0 + s * 0) ^ 4) / 2 =
        (1 + c ^ 4 + s ^ 8 + (s ^ 2 * c ^ 2) ^ 2) / 2 := by ring
    rw [heq, hc4_val, hs8_val, hsc2]; linarith only [hsqrt2_nn]
  · rw [hsame_M _ h, hR2_from_bloch, pauliExpect_plusI1State.1, pauliExpect_plusI1State.2.1,
      pauliExpect_plusI1State.2.2]
    have heq : (1 + (c * 0 - s * 1) ^ 4 + (s ^ 2 * 0 + s * c * 1 + c * 0) ^ 4 +
        (-(s * c) * 0 - c ^ 2 * 1 + s * 0) ^ 4) / 2 =
        (1 + s ^ 4 + (s ^ 2 * c ^ 2) ^ 2 + c ^ 8) / 2 := by ring
    rw [heq, hs4_val, hc8_val, hsc2]; linarith only [hsqrt2_lt]
  · rw [hsame_M _ h, hR2_from_bloch, pauliExpect_minusI1State.1, pauliExpect_minusI1State.2.1,
      pauliExpect_minusI1State.2.2]
    have heq : (1 + (c * 0 - s * -1) ^ 4 + (s ^ 2 * 0 + s * c * -1 + c * 0) ^ 4 +
        (-(s * c) * 0 - c ^ 2 * -1 + s * 0) ^ 4) / 2 =
        (1 + s ^ 4 + (s ^ 2 * c ^ 2) ^ 2 + c ^ 8) / 2 := by ring
    rw [heq, hs4_val, hc8_val, hsc2]; linarith only [hsqrt2_lt]

end Papers.arxiv_2409_06659
