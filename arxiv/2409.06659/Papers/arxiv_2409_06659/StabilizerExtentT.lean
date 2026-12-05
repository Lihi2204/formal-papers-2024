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

public import Papers.arxiv_2409_06659.StabilizerExtent

import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix B `T`-Gate Stabilizer Extent Lemma and Case-1 Disproof (`main.tex:928-934`)

Formalizes the exact stabilizer extent of the single-qubit magic state `T |+⟩`, the full
two-qubit stabilizer maximization for `T ⊗ I_2`, the repaired Appendix B `T`-gate lemma
`ξ_log^A(T) = log_2((sec(π/8))²) = log_2(4 - 2√2)`, and the Case-1 disproof of the literal
unlogged formula `ξ_log^A(T) = (sec(π/8))²` in `main.tex:929`.

## Main results

* `Papers.arxiv_2409_06659.stabilizerExtent_phaseT_plusState`: `ξ(T |+⟩) = (cos(π/8))⁻¹ ^ 2`.
* `Papers.arxiv_2409_06659.amortizedLogExtent_phaseT_eq`: repaired Appendix B `T`-gate lemma,
  `ξ_log^A(T) = log_2((cos(π/8))⁻¹ ^ 2)`.
* `Papers.arxiv_2409_06659.amortizedLogExtent_phaseT_ne_sq_sec`: Case-1 disproof of the literal
  unlogged formula in `main.tex:929`.
-/

public section

namespace Papers.arxiv_2409_06659

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped BigOperators

private theorem bool_add_eq11 (a b : Bool) : a + b = (a ^^ b) := rfl
private theorem bool_mul_eq11 (a b : Bool) : a * b = (a && b) := rfl

local instance instNonemptyStabilizerStateExtT {n : ℕ} :
    Nonempty {φ : PureState n // IsStabilizerState φ} :=
  ⟨⟨zeroState n, isStabilizerState_zeroState n⟩⟩

private theorem sum_fin1_bool11 {α : Type*} [AddCommMonoid α] (f : (Fin 1 → Bool) → α) :
    ∑ u : Fin 1 → Bool, f u = f (fun _ => false) + f (fun _ => true) := by
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) f (fun b => f (fun _ => b)) fun u => by
    congr 1; funext i; rw [Fin.eq_zero i]; rfl]
  rw [Fintype.sum_bool, add_comm]

/-- Trigonometric identity `(sec(π/8))² = 4 - 2√2`. -/
theorem sq_inv_cos_pi_div_eight :
    (Real.cos (Real.pi / 8))⁻¹ ^ 2 = 4 - 2 * Real.sqrt 2 := by
  have hcos2 : Real.cos (Real.pi / 8) ^ 2 = (2 + Real.sqrt 2) / 4 := by
    have h := Real.cos_two_mul (Real.pi / 8)
    rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four] at h
    linarith
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hprod : ((2 + Real.sqrt 2) / 4) * (4 - 2 * Real.sqrt 2) = 1 := by nlinarith only [hs2]
  rw [inv_pow, hcos2]
  exact inv_eq_of_mul_eq_one_right hprod

/-- Exact stabilizer extent of the magic state `T |+⟩`: `ξ(T |+⟩) = (sec(π/8))² = 4 - 2√2`. -/
theorem stabilizerExtent_phaseT_plusState :
    stabilizerExtent (actGate Gate.phaseT plusState) = (Real.cos (Real.pi / 8))⁻¹ ^ 2 := by
  rw [sq_inv_cos_pi_div_eight]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  -- Upper bound via the optimal 2-term decomposition `T|+⟩ = a |+⟩ + b |+i⟩`.
  have hle : stabilizerExtent (actGate Gate.phaseT plusState) ≤ 4 - 2 * Real.sqrt 2 := by
    let a : ℂ := ((1 / 2 : ℝ) : ℂ) + (((Real.sqrt 2 - 1) / 2 : ℝ) : ℂ) * Complex.I
    let b : ℂ := ((1 / 2 : ℝ) : ℂ) + (((1 - Real.sqrt 2) / 2 : ℝ) : ℂ) * Complex.I
    let c : Fin 2 → ℂ := ![a, b]
    let s : Fin 2 → PureState 1 := ![plusState, plusI1State]
    have hplus : ∀ x : Fin 1 → Bool, plusState.vec.ofLp x = ((Real.sqrt 2)⁻¹ : ℂ) := by
      intro x
      rw [plusState_eq_actGate, actGate_vec, unitaryEquiv_apply, zeroState_vec, mulVec,
        dotProduct, sum_fin1_bool11]
      have hne : (fun _ : Fin 1 => true) ≠ (fun _ : Fin 1 => false) :=
        fun h => by simpa using congrFun h 0
      simp only [ket_apply, hne, ↓reduceIte, mul_zero, add_zero, mul_one, Gate.hadamard_apply]
      cases x 0 <;> simp [Complex.ofReal_inv]
    have hplusI : ∀ x : Fin 1 → Bool,
        plusI1State.vec.ofLp x =
          if x 0 then Complex.I * ((Real.sqrt 2)⁻¹ : ℂ) else ((Real.sqrt 2)⁻¹ : ℂ) := by
      intro x
      rw [plusI1State_eq, actGate_vec, unitaryEquiv_apply, mulVec, dotProduct, sum_fin1_bool11]
      simp only [phaseS_apply, hplus]
      cases x 0 <;> simp
    have hTplus : ∀ x : Fin 1 → Bool,
        (actGate Gate.phaseT plusState).vec.ofLp x =
          if x 0 then Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) * ((Real.sqrt 2)⁻¹ : ℂ)
          else ((Real.sqrt 2)⁻¹ : ℂ) := by
      intro x
      rw [← phaseGate_pi_div_four, actGate_vec, unitaryEquiv_apply, mulVec, dotProduct,
        sum_fin1_bool11]
      simp only [phaseGate_apply, hplus]
      cases x 0 <;> simp
    have hexp : Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) =
        ((Real.sqrt 2 : ℂ) / 2) + ((Real.sqrt 2 : ℂ) / 2) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_four, Real.sin_pi_div_four]
      push_cast; rfl
    have hdecomp : IsStabVecDecomp (actGate Gate.phaseT plusState).vec 2 c s := by
      rw [isStabVecDecomp_iff]
      refine ⟨fun i => by fin_cases i <;> [exact isStabilizerState_plusState;
        exact isStabilizerState_plusI1State], ?_⟩
      ext x
      rw [Fin.sum_univ_two]
      change (actGate Gate.phaseT plusState).vec.ofLp x =
        a * plusState.vec.ofLp x + b * plusI1State.vec.ofLp x
      rw [hTplus x, hplus x, hplusI x]
      cases x 0
      · simp only [Bool.false_eq_true, ↓reduceIte, a, b]
        push_cast; ring
      · simp only [↓reduceIte, hexp, a, b]
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        push_cast
        linear_combination (((1 - (Real.sqrt 2 : ℂ)) / 2) * ((Real.sqrt 2 : ℂ)⁻¹)) * (-hI2)
    have hna_sq : ‖a‖ ^ 2 = (4 - 2 * Real.sqrt 2) / 4 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have har : a.re = 1 / 2 := by simp [a]
      have hai : a.im = (Real.sqrt 2 - 1) / 2 := by simp [a]
      rw [har, hai]; nlinarith only [hs2]
    have hnb_sq : ‖b‖ ^ 2 = (4 - 2 * Real.sqrt 2) / 4 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hbr : b.re = 1 / 2 := by simp [b]
      have hbi : b.im = (1 - Real.sqrt 2) / 2 := by simp [b]
      rw [hbr, hbi]; nlinarith only [hs2]
    have hnab : ‖a‖ = ‖b‖ := by nlinarith [norm_nonneg a, norm_nonneg b]
    refine le_trans (stabilizerExtent_le_of_decomp hdecomp) (le_of_eq ?_)
    rw [Fin.sum_univ_two]
    change (‖a‖ + ‖b‖) ^ 2 = 4 - 2 * Real.sqrt 2
    rw [← hnab]; nlinarith only [hna_sq]
  -- Lower bound via the dual witness `⟨T|+⟩|φ⟩` over all 6 single-qubit stabilizer states.
  have hge : 4 - 2 * Real.sqrt 2 ≤ stabilizerExtent (actGate Gate.phaseT plusState) := by
    have hTexp := pauliExpect_actGate_phaseGate (Real.pi / 4) plusState
    rw [phaseGate_pi_div_four, pauliExpect_plusState.1, pauliExpect_plusState.2.1,
      pauliExpect_plusState.2.2, Real.cos_pi_div_four, Real.sin_pi_div_four] at hTexp
    have hoverlap_bloch : ∀ χ₁ χ₂ : PureState 1,
        ‖@inner ℂ _ _ χ₁.vec χ₂.vec‖ ^ 2 =
          (1 +
            pauliExpect χ₁ (fun _ => false) (fun _ => true) *
              pauliExpect χ₂ (fun _ => false) (fun _ => true) +
            pauliExpect χ₁ (fun _ => true) (fun _ => false) *
              pauliExpect χ₂ (fun _ => true) (fun _ => false) +
            pauliExpect χ₁ (fun _ => true) (fun _ => true) *
              pauliExpect χ₂ (fun _ => true) (fun _ => true)) / 2 := by
      intro χ₁ χ₂
      have h1 : (pureState χ₁.vec * pureState χ₂.vec).trace =
          ((‖@inner ℂ _ _ χ₁.vec χ₂.vec‖ ^ 2 : ℝ) : ℂ) := by
        have h' : (pureState χ₁.vec * pureState χ₂.vec).trace =
            (@inner ℂ _ _ χ₁.vec χ₂.vec) * (@inner ℂ _ _ χ₂.vec χ₁.vec) := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply,
            EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, Finset.sum_mul,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [h', ← inner_conj_symm χ₂.vec χ₁.vec, Complex.mul_conj', Complex.ofReal_pow]
      have hpauli_tr : (pureState χ₁.vec * pureState χ₂.vec).trace =
          ((2 : ℂ)⁻¹) * ∑ a : Fin 1 → Bool, ∑ b : Fin 1 → Bool,
            (pauliExpect χ₁ a b : ℂ) * (pauliExpect χ₂ a b : ℂ) := by
        conv_lhs => arg 1; arg 1; rw [matrix_eq_pauli_expansion (pureState χ₁.vec)]
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, pow_one, Finset.sum_mul,
          Matrix.trace_sum]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
          Matrix.trace_mul_comm (hermPauli a b), trace_pureState_mul_hermPauli_eq_ofReal,
          trace_pureState_mul_hermPauli_eq_ofReal]
      rw [h1] at hpauli_tr
      have h00 : ∀ χ : PureState 1,
          pauliExpect χ (fun _ => false) (fun _ => false) = 1 := fun χ => pauliExpect_zero_zero χ
      simp only [sum_fin1_bool11, h00, Complex.ofReal_one, one_mul] at hpauli_tr
      have hcast : ((‖@inner ℂ _ _ χ₁.vec χ₂.vec‖ ^ 2 : ℝ) : ℂ) =
          (((1 +
            pauliExpect χ₁ (fun _ => false) (fun _ => true) *
              pauliExpect χ₂ (fun _ => false) (fun _ => true) +
            pauliExpect χ₁ (fun _ => true) (fun _ => false) *
              pauliExpect χ₂ (fun _ => true) (fun _ => false) +
            pauliExpect χ₁ (fun _ => true) (fun _ => true) *
              pauliExpect χ₂ (fun _ => true) (fun _ => true)) / 2 : ℝ) : ℂ) := by
        rw [hpauli_tr]; push_cast; ring
      exact_mod_cast hcast
    have hbound : ∀ φ : PureState 1, IsStabilizerState φ →
        ‖@inner ℂ _ _ (actGate Gate.phaseT plusState).vec φ.vec‖ ^ 2 ≤ (2 + Real.sqrt 2) / 4 := by
      intro φ hφ
      have hsame : ∀ ψ : PureState 1, pureState φ.vec = pureState ψ.vec →
          ‖@inner ℂ _ _ (actGate Gate.phaseT plusState).vec φ.vec‖ ^ 2 =
            ‖@inner ℂ _ _ (actGate Gate.phaseT plusState).vec ψ.vec‖ ^ 2 := by
        intro ψ hp
        rcases exists_unit_phase_of_pureState_eq hp with ⟨α, hα, hv⟩
        rw [hv, inner_smul_right, norm_mul, hα, one_mul]
      rcases pureState_fin1_stabilizer_cases hφ with h | h | h | h | h | h
      · rw [hsame _ h, hoverlap_bloch, hTexp.1, hTexp.2.1, hTexp.2.2,
          pauliExpect_zero1.1, pauliExpect_zero1.2.1, pauliExpect_zero1.2.2]; linarith
      · rw [hsame _ h, hoverlap_bloch, hTexp.1, hTexp.2.1, hTexp.2.2,
          pauliExpect_one1State.1, pauliExpect_one1State.2.1, pauliExpect_one1State.2.2]; linarith
      · rw [hsame _ h, hoverlap_bloch, hTexp.1, hTexp.2.1, hTexp.2.2,
          pauliExpect_plusState.1, pauliExpect_plusState.2.1, pauliExpect_plusState.2.2]; linarith
      · rw [hsame _ h, hoverlap_bloch, hTexp.1, hTexp.2.1, hTexp.2.2,
          pauliExpect_minus1State.1, pauliExpect_minus1State.2.1, pauliExpect_minus1State.2.2]
        linarith
      · rw [hsame _ h, hoverlap_bloch, hTexp.1, hTexp.2.1, hTexp.2.2,
          pauliExpect_plusI1State.1, pauliExpect_plusI1State.2.1, pauliExpect_plusI1State.2.2]
        linarith
      · rw [hsame _ h, hoverlap_bloch, hTexp.1, hTexp.2.1, hTexp.2.2,
          pauliExpect_minusI1State.1, pauliExpect_minusI1State.2.1, pauliExpect_minusI1State.2.2]
        linarith
    rcases exists_stabilizerExtent_min (actGate Gate.phaseT plusState) with ⟨k, c, s, hdecomp, hmin⟩
    rw [isStabVecDecomp_iff] at hdecomp
    rw [hmin]
    set ψT := actGate Gate.phaseT plusState
    have h1_le : (1 : ℝ) ≤ (∑ i : Fin k, ‖c i‖) * Real.sqrt ((2 + Real.sqrt 2) / 4) := by
      have heq : @inner ℂ _ _ ψT.vec ψT.vec = ∑ i : Fin k, c i * @inner ℂ _ _ ψT.vec (s i).vec := by
        have hstep : @inner ℂ _ _ ψT.vec ψT.vec =
            @inner ℂ _ _ ψT.vec (∑ i : Fin k, c i • (s i).vec) := by rw [← hdecomp.2]
        rw [hstep, inner_sum]
        refine Finset.sum_congr rfl fun i _ => inner_smul_right _ _ _
      calc (1 : ℝ) = ‖@inner ℂ _ _ ψT.vec ψT.vec‖ := by
            rw [inner_self_eq_norm_sq_to_K, ψT.norm_eq_one]; norm_num
        _ = ‖∑ i : Fin k, c i * @inner ℂ _ _ ψT.vec (s i).vec‖ := by rw [heq]
        _ ≤ ∑ i : Fin k, ‖c i * @inner ℂ _ _ ψT.vec (s i).vec‖ := norm_sum_le _ _
        _ = ∑ i : Fin k, ‖c i‖ * ‖@inner ℂ _ _ ψT.vec (s i).vec‖ :=
            Finset.sum_congr rfl fun i _ => norm_mul _ _
        _ ≤ ∑ i : Fin k, ‖c i‖ * Real.sqrt ((2 + Real.sqrt 2) / 4) :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left
                (by
                  have hb := hbound (s i) (hdecomp.1 i)
                  rw [← Real.sqrt_sq (norm_nonneg _)]
                  exact Real.sqrt_le_sqrt hb)
                (norm_nonneg _)
        _ = (∑ i : Fin k, ‖c i‖) * Real.sqrt ((2 + Real.sqrt 2) / 4) := by rw [← Finset.sum_mul]
    have hsq1 : (1 : ℝ) ≤ (∑ i : Fin k, ‖c i‖) ^ 2 * ((2 + Real.sqrt 2) / 4) := by
      have hsq : (1 : ℝ) ^ 2 ≤ ((∑ i : Fin k, ‖c i‖) * Real.sqrt ((2 + Real.sqrt 2) / 4)) ^ 2 := by
        nlinarith
      rw [one_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq
      exact hsq
    have hprod : ((2 + Real.sqrt 2) / 4) * (4 - 2 * Real.sqrt 2) = 1 := by nlinarith only [hs2]
    have hpos4 : 0 ≤ 4 - 2 * Real.sqrt 2 := by nlinarith only [hs2, hs2_pos]
    nlinarith only [hsq1, hprod, hpos4]
  exact le_antisymm hle hge

private theorem stabilizerExtent_phaseT_fin1_le {φ : PureState 1} (hφ : IsStabilizerState φ) :
    stabilizerExtent (actGate Gate.phaseT φ) ≤ (Real.cos (Real.pi / 8))⁻¹ ^ 2 := by
  have h1le : (1 : ℝ) ≤ (Real.cos (Real.pi / 8))⁻¹ ^ 2 := by
    rw [← stabilizerExtent_phaseT_plusState]; exact one_le_stabilizerExtent _
  have hsame : ∀ ψ : PureState 1, pureState φ.vec = pureState ψ.vec →
      stabilizerExtent (actGate Gate.phaseT φ) = stabilizerExtent (actGate Gate.phaseT ψ) := by
    intro ψ hp
    apply stabilizerExtent_eq_of_pureState_eq
    rw [pureState_actGate, pureState_actGate, hp]
  have hfrom_exp : ∀ ψ₁ ψ₂ : PureState 1,
      pauliExpect ψ₁ (fun _ => false) (fun _ => true) =
        pauliExpect ψ₂ (fun _ => false) (fun _ => true) →
      pauliExpect ψ₁ (fun _ => true) (fun _ => false) =
        pauliExpect ψ₂ (fun _ => true) (fun _ => false) →
      pauliExpect ψ₁ (fun _ => true) (fun _ => true) =
        pauliExpect ψ₂ (fun _ => true) (fun _ => true) →
      pureState ψ₁.vec = pureState ψ₂.vec := by
    intro ψ₁ ψ₂ hZ hX hY
    have h00 : ∀ χ : PureState 1,
        pauliExpect χ (fun _ => false) (fun _ => false) = 1 := fun χ => pauliExpect_zero_zero χ
    rw [matrix_eq_pauli_expansion (pureState ψ₁.vec), matrix_eq_pauli_expansion (pureState ψ₂.vec)]
    congr 1
    simp only [sum_fin1_bool11, trace_pureState_mul_hermPauli_eq_ofReal, h00, hZ, hX, hY]
  have hcomm_Z : Gate.phaseT * hermPauliGate (fun _ : Fin 1 => false) (fun _ => true) =
      hermPauliGate (fun _ : Fin 1 => false) (fun _ => true) * Gate.phaseT := by
    apply Subtype.ext; ext y x
    simp only [Submonoid.coe_mul, Matrix.mul_apply, hermPauliGate_coe, ← phaseGate_pi_div_four,
      phaseGate_apply]
    have hZ : ∀ u v : Fin 1 → Bool,
        hermPauli (fun _ : Fin 1 => false) (fun _ : Fin 1 => true) u v =
          if u 0 = v 0 then (if v 0 then (-1 : ℂ) else 1) else 0 := by
      intro u v; rw [hermPauli_apply]
      have hiff : (v = u + fun _ => false) ↔ u 0 = v 0 := by
        constructor
        · intro h; have := congrFun h 0; simp [bool_add_eq11] at this; exact this.symm
        · intro h; funext i; rw [Fin.eq_zero i]; simp [bool_add_eq11, h]
      have hov : bitOverlapCount (fun _ : Fin 1 => false) (fun _ : Fin 1 => true) = 0 := by
        rw [bitOverlapCount_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _; simp
      have hdot : (fun _ : Fin 1 => true) ⬝ᵥ v = v 0 := by simp [dotProduct, bool_mul_eq11]
      rw [if_congr hiff rfl rfl, hov, hdot]
      cases u 0 <;> cases v 0 <;> simp
    simp only [sum_fin1_bool11, hZ]
    cases y 0 <;> cases x 0 <;> simp
  have hcomm_S : Gate.phaseT * phaseS = phaseS * Gate.phaseT := by
    apply Subtype.ext; ext y x
    simp only [Submonoid.coe_mul, Matrix.mul_apply, sum_fin1_bool11, ← phaseGate_pi_div_four,
      phaseGate_apply, phaseS_apply]
    cases y 0 <;> cases x 0 <;> simp [mul_comm]
  rcases pureState_fin1_stabilizer_cases hφ with h | h | h | h | h | h
  · rw [hsame _ h]
    have hT0 : pureState (actGate Gate.phaseT (zeroState 1)).vec = pureState (zeroState 1).vec := by
      have h1 := pauliExpect_actGate_phaseGate (Real.pi / 4) (zeroState 1)
      rw [phaseGate_pi_div_four, pauliExpect_zero1.1, pauliExpect_zero1.2.1,
        pauliExpect_zero1.2.2] at h1
      exact hfrom_exp _ _ (by rw [h1.1, pauliExpect_zero1.1])
        (by rw [h1.2.1, pauliExpect_zero1.2.1]; ring)
        (by rw [h1.2.2, pauliExpect_zero1.2.2]; ring)
    rw [stabilizerExtent_eq_of_pureState_eq hT0,
      (stabilizerExtent_eq_one_iff _).mpr (isStabilizerState_zeroState 1)]
    exact h1le
  · rw [hsame _ h]
    have hT1 : pureState (actGate Gate.phaseT one1State).vec = pureState one1State.vec := by
      have h1 := pauliExpect_actGate_phaseGate (Real.pi / 4) one1State
      rw [phaseGate_pi_div_four, pauliExpect_one1State.1, pauliExpect_one1State.2.1,
        pauliExpect_one1State.2.2] at h1
      exact hfrom_exp _ _ (by rw [h1.1, pauliExpect_one1State.1])
        (by rw [h1.2.1, pauliExpect_one1State.2.1]; ring)
        (by rw [h1.2.2, pauliExpect_one1State.2.2]; ring)
    rw [stabilizerExtent_eq_of_pureState_eq hT1,
      (stabilizerExtent_eq_one_iff _).mpr isStabilizerState_one1State]
    exact h1le
  · rw [hsame _ h, stabilizerExtent_phaseT_plusState]
  · rw [hsame _ h, minus1State_eq, ← actGate_mul, hcomm_Z, actGate_mul,
      stabilizerExtent_actGate_clifford (hermPauliGate_mem_cliffordGroup _ _),
      stabilizerExtent_phaseT_plusState]
  · rw [hsame _ h, plusI1State_eq, ← actGate_mul, hcomm_S, actGate_mul,
      stabilizerExtent_actGate_clifford phaseS_mem_cliffordGroup,
      stabilizerExtent_phaseT_plusState]
  · rw [hsame _ h, minusI1State_eq, plusI1State_eq, ← actGate_mul, hcomm_Z, actGate_mul,
      stabilizerExtent_actGate_clifford (hermPauliGate_mem_cliffordGroup _ _),
      ← actGate_mul, hcomm_S, actGate_mul,
      stabilizerExtent_actGate_clifford phaseS_mem_cliffordGroup,
      stabilizerExtent_phaseT_plusState]

private theorem stabilizerExtent_phaseT_maxEntangled :
    stabilizerExtent (actGate (tensorGate Gate.phaseT (1 : Gate 1)) (maxEntangledState 1)) =
      (Real.cos (Real.pi / 8))⁻¹ ^ 2 := by
  have heq : actGate (tensorGate Gate.phaseT (1 : Gate 1)) (maxEntangledState 1) =
      actGate Gate.cnot (tensorState (actGate Gate.phaseT plusState) (zeroState 1)) := by
    have hplus : ∀ x : Fin 1 → Bool, plusState.vec.ofLp x = ((Real.sqrt 2)⁻¹ : ℂ) := by
      intro x
      rw [plusState_eq_actGate, actGate_vec, unitaryEquiv_apply, zeroState_vec, mulVec,
        dotProduct, sum_fin1_bool11]
      have hne : (fun _ : Fin 1 => true) ≠ (fun _ : Fin 1 => false) :=
        fun h => by simpa using congrFun h 0
      simp only [ket_apply, hne, ↓reduceIte, mul_zero, add_zero, mul_one, Gate.hadamard_apply]
      cases x 0 <;> simp [Complex.ofReal_inv]
    have hTplus : ∀ x : Fin 1 → Bool,
        (actGate Gate.phaseT plusState).vec.ofLp x =
          (if x 0 then Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) else 1) *
            ((Real.sqrt 2)⁻¹ : ℂ) := by
      intro x
      rw [← phaseGate_pi_div_four, actGate_vec, unitaryEquiv_apply, mulVec, dotProduct,
        sum_fin1_bool11]
      simp only [phaseGate_apply, hplus]
      cases x 0 <;> simp
    ext y
    have hmax : ∀ z : Fin (1 + 1) → Bool,
        (maxEntangledState 1).vec.ofLp z =
          if z 0 = z 1 then ((Real.sqrt 2)⁻¹ : ℂ) else 0 := by
      intro z
      rw [maxEntangledState_apply, maxEntangled_apply]
      have hiff : (fstBits z = sndBits z) ↔ z 0 = z 1 := by
        constructor
        · intro h; exact congrFun h 0
        · intro h; funext i; rw [Fin.eq_zero i]; exact h
      have hcard : (Fintype.card (Fin 1 → Bool) : ℝ) = 2 := by simp
      rw [if_congr hiff rfl rfl, hcard, Complex.ofReal_inv]
    have hlhs : (actGate (tensorGate Gate.phaseT (1 : Gate 1)) (maxEntangledState 1)).vec.ofLp y =
        if y 0 = y 1 then
          (if y 0 then Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) else 1) *
            ((Real.sqrt 2)⁻¹ : ℂ)
        else 0 := by
      rw [← phaseGate_pi_div_four, actGate_vec, unitaryEquiv_apply, mulVec, dotProduct]
      rw [Finset.sum_eq_single y (fun w _ hw => by
        rw [tensorGate_coe, tensorMat_apply, phaseGate_apply, OneMemClass.coe_one, Matrix.one_apply]
        by_cases h0 : fstBits y 0 = fstBits w 0
        · have hsne : sndBits y ≠ sndBits w := by
            intro hs; apply hw; funext i; fin_cases i
            · exact h0.symm
            · exact (congrFun hs 0).symm
          rw [ite_eq_right hsne, mul_zero, zero_mul]
        · rw [ite_eq_right h0, zero_mul, zero_mul]) (by simp)]
      rw [tensorGate_coe, tensorMat_apply, phaseGate_apply, OneMemClass.coe_one, Matrix.one_apply,
        ite_eq_left rfl, ite_eq_left rfl, mul_one, hmax y]
      change (if y 0 then Complex.exp (Complex.I * ↑(Real.pi / 4)) else 1) *
        (if y 0 = y 1 then (↑√2)⁻¹ else 0) = _
      split_ifs <;> simp
    have hrhs : (actGate Gate.cnot (tensorState (actGate Gate.phaseT plusState)
        (zeroState 1))).vec.ofLp y =
        if y 0 = y 1 then
          (if y 0 then Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) else 1) *
            ((Real.sqrt 2)⁻¹ : ℂ)
        else 0 := by
      rw [actGate_vec, unitaryEquiv_apply, mulVec, dotProduct]
      let y' : Fin (1 + 1) → Bool := Function.update y 1 (y 1 ^^ y 0)
      rw [Finset.sum_eq_single y' (fun w _ hw => by
        rw [Gate.cnot_apply]
        have hne : y ≠ Function.update w 1 (w 1 ^^ w 0) := by
          intro h; apply hw; funext i; fin_cases i
          · have h0 := congrFun h 0; simpa [y'] using h0.symm
          · have h0 := congrFun h 0; have h1 := congrFun h 1
            simp only [Function.update_self] at h1
            have hw0 : y 0 = w 0 := by simpa using h0
            rw [← hw0] at h1
            change w 1 = (y 1 ^^ y 0)
            rw [h1]; cases y 0 <;> cases w 1 <;> rfl
        rw [ite_eq_right hne, zero_mul]) (by simp)]
      rw [Gate.cnot_apply]
      have hy' : y = Function.update y' 1 (y' 1 ^^ y' 0) := by
        funext i; fin_cases i
        · simp [y']
        · simp [y']
      rw [ite_eq_left hy', one_mul, tensorState_vec, tensorVec_apply, hTplus, zeroState_vec,
        ket_apply]
      have h0 : fstBits y' 0 = y 0 := by simp [fstBits_apply, y']
      have hsnd : (sndBits y' = fun _ => false) ↔ y 0 = y 1 := by
        constructor
        · intro h
          have h1 : y' 1 = false := congrFun h 0
          simp only [y', Function.update_self] at h1
          cases hy0 : y 0 <;> cases hy1 : y 1 <;> simp [hy0, hy1] at h1 ⊢
        · intro h; funext i; rw [Fin.eq_zero i]
          change y' 1 = false
          simp [y', h]
      rw [h0, if_congr hsnd rfl rfl]
      split_ifs <;> simp
    rw [hlhs, hrhs]
  rw [heq, stabilizerExtent_actGate_clifford cnot_mem_cliffordGroup, stabilizerExtent_tensor_zero,
    stabilizerExtent_phaseT_plusState]

private theorem stabilizerExtent_phaseT_tensor_one_le (φ : PureState (1 + 1))
    (hφ : IsStabilizerState φ) :
    stabilizerExtent (actGate (tensorGate Gate.phaseT (1 : Gate 1)) φ) ≤
      (Real.cos (Real.pi / 8))⁻¹ ^ 2 := by
  by_cases hloc : ∃ (a b : Fin 1 → Bool), (a ≠ 0 ∨ b ≠ 0) ∧
      |pauliExpect φ (Fin.append a 0) (Fin.append b 0)| = 1
  · -- Case 1: `φ` has a non-identity local stabilizer on qubit 0, so `φ` is a product state.
    rcases hloc with ⟨a, b, hne, habs⟩
    rcases (abs_pauliExpect_eq_one_iff φ (Fin.append a 0) (Fin.append b 0)).mp habs with ⟨s, hs⟩
    rcases exists_clifford_conj_eq_pauliZ_last s a b hne with ⟨C₁, hC₁, hconj⟩
    let sw : Gate (1 + 1) := wirePermGate (Equiv.swap (0 : Fin (1 + 1)) 1)
    have hsw_cliff : sw ∈ CliffordGroup (1 + 1) := wirePermGate_mem_cliffordGroup _
    have hsw_ap : ∀ u v : Fin (1 + 1) → Bool,
        sw.1 u v = if u 0 = v 1 ∧ u 1 = v 0 then 1 else 0 := by
      intro u v
      rw [show sw = wirePermGate (Equiv.swap (0 : Fin (1 + 1)) 1) from rfl, wirePermGate_apply]
      have hiff : (u = v ∘ (Equiv.swap (0 : Fin (1 + 1)) 1).symm) ↔ (u 0 = v 1 ∧ u 1 = v 0) := by
        constructor
        · intro h
          refine ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩
        · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> [simpa using h0; simpa using h1]
      rw [if_congr hiff rfl rfl]
    let φ₁ : PureState (1 + 1) := actGate (sw * tensorGate C₁ (1 : Gate 1)) φ
    have hφ₁_stab : IsStabilizerState φ₁ :=
      isStabilizerState_actGate_clifford
        (mul_mem hsw_cliff (tensorGate_mem_cliffordGroup hC₁ (one_mem _))) hφ
    have hZ1 : hermPauli 0 (Pi.single (Fin.last 1) true) *ᵥ φ₁.vec.ofLp = φ₁.vec.ofLp := by
      have hC1_conj : (tensorGate C₁ (1 : Gate 1)).1 *
          ((signVal s : ℂ) • hermPauli (Fin.append a 0) (Fin.append b 0)) *
          (tensorGate C₁ (1 : Gate 1)).1ᴴ =
          hermPauli (Fin.append 0 0) (Fin.append (Pi.single (Fin.last 0) true) 0) := by
        calc (tensorGate C₁ (1 : Gate 1)).1 *
              ((signVal s : ℂ) • hermPauli (Fin.append a 0) (Fin.append b 0)) *
              (tensorGate C₁ (1 : Gate 1)).1ᴴ
            = tensorMat (C₁.1 * ((signVal s : ℂ) • hermPauli a b) * C₁.1ᴴ)
                ((1 : Gate 1).1 * hermPauli 0 0 * (1 : Gate 1).1ᴴ) := by
              rw [hermPauli_append, ← tensorMat_smul_left, tensorGate_coe, tensorMat_conjTranspose,
                tensorMat_mul, tensorMat_mul]
          _ = tensorMat (hermPauli 0 (Pi.single (Fin.last 0) true)) (hermPauli 0 0) := by
              rw [hconj, OneMemClass.coe_one, Matrix.conjTranspose_one, Matrix.one_mul,
                Matrix.mul_one]
          _ = hermPauli (Fin.append 0 0) (Fin.append (Pi.single (Fin.last 0) true) 0) := by
              rw [hermPauli_append]
      have hsw_Z : sw.1 * hermPauli (Fin.append 0 0) (Fin.append (Pi.single (Fin.last 0) true) 0) *
          sw.1ᴴ = hermPauli 0 (Pi.single (Fin.last 1) true) := by
        ext y x
        have hsw_h : ∀ u v : Fin (1 + 1) → Bool,
            sw.1ᴴ u v = if u 0 = v 1 ∧ u 1 = v 0 then 1 else 0 := by
          intro u v; rw [conjTranspose_apply, hsw_ap]; split_ifs <;> simp_all
        let y' : Fin (1 + 1) → Bool := fun i => if i = 0 then y 1 else y 0
        let x' : Fin (1 + 1) → Bool := fun i => if i = 0 then x 1 else x 0
        rw [Matrix.mul_apply]
        rw [Finset.sum_eq_single x' (fun z _ hz => by
          rw [hsw_h]
          have hne' : ¬(z 0 = x 1 ∧ z 1 = x 0) := fun ⟨h0, h1⟩ => hz (by
            funext i; fin_cases i <;> [simpa [x'] using h0; simpa [x'] using h1])
          rw [ite_eq_right hne', mul_zero]) (by simp)]
        rw [hsw_h, ite_eq_left ⟨by simp [x'], by simp [x']⟩, mul_one, Matrix.mul_apply]
        rw [Finset.sum_eq_single y' (fun z _ hz => by
          rw [hsw_ap]
          have hne' : ¬(y 0 = z 1 ∧ y 1 = z 0) := fun ⟨h0, h1⟩ => hz (by
            funext i; fin_cases i <;> [simpa [y'] using h1.symm; simpa [y'] using h0.symm])
          rw [ite_eq_right hne', zero_mul]) (by simp)]
        rw [hsw_ap, ite_eq_left ⟨by simp [y'], by simp [y']⟩, one_mul, hermPauli_apply,
          hermPauli_apply]
        have h00 : Fin.append (0 : Fin 1 → Bool) (0 : Fin 1 → Bool) = 0 := by
          funext i; fin_cases i <;> rfl
        rw [h00, add_zero, add_zero, bitOverlapCount_zero_left, bitOverlapCount_zero_left,
          pow_zero, one_mul, one_mul]
        have hiff : (x' = y') ↔ x = y := by
          constructor
          · intro h; funext i; fin_cases i
            · simpa [x', y'] using congrFun h 1
            · simpa [x', y'] using congrFun h 0
          · intro h; subst h; rfl
        have hdot1 : Fin.append (Pi.single (Fin.last 0) true) (0 : Fin 1 → Bool) ⬝ᵥ x' = x 1 := by
          have hap0 : Fin.append (Pi.single (Fin.last 0) true) (0 : Fin 1 → Bool) 0 = true :=
            Fin.append_left _ _ (0 : Fin 1)
          have hap1 : Fin.append (Pi.single (Fin.last 0) true) (0 : Fin 1 → Bool) 1 = false :=
            Fin.append_right _ _ (0 : Fin 1)
          rw [dotProduct, Fin.sum_univ_two, hap0, hap1]
          simp [x', bool_mul_eq11, bool_add_eq11]
        have hdot2 : Pi.single (Fin.last 1) true ⬝ᵥ x = x 1 := by
          rw [pi_single_dotProduct]; rfl
        rw [if_congr hiff rfl rfl, hdot1, hdot2]
      let W : Gate (1 + 1) := sw * tensorGate C₁ (1 : Gate 1)
      have hW_conj : W.1 * ((signVal s : ℂ) • hermPauli (Fin.append a 0) (Fin.append b 0)) * W.1ᴴ =
          hermPauli 0 (Pi.single (Fin.last 1) true) := by
        calc W.1 * ((signVal s : ℂ) • hermPauli (Fin.append a 0) (Fin.append b 0)) * W.1ᴴ
            = sw.1 * ((tensorGate C₁ (1 : Gate 1)).1 *
                ((signVal s : ℂ) • hermPauli (Fin.append a 0) (Fin.append b 0)) *
                (tensorGate C₁ (1 : Gate 1)).1ᴴ) * sw.1ᴴ := by
              simp only [W, Submonoid.coe_mul, conjTranspose_mul, Matrix.mul_assoc]
          _ = hermPauli 0 (Pi.single (Fin.last 1) true) := by rw [hC1_conj, hsw_Z]
      have hWu : W.1ᴴ * W.1 = 1 := by
        simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp W.2
      rw [← hW_conj, show φ₁ = actGate W φ from rfl, actGate_vec, unitaryEquiv_apply]
      rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hWu, Matrix.mul_one,
        ← mulVec_mulVec, hs]
    rcases eq_tensorState_zero_of_stabilized_pauliZ_last φ₁ hZ1 with ⟨ψ₂, hψ₂⟩
    have hψ₂_stab : IsStabilizerState ψ₂ := by
      rw [isStabilizerState_iff_card_pauli]
      have hcard := (isStabilizerState_iff_card_pauli φ₁).mp hφ₁_stab
      rw [hψ₂, pauliStabCard_tensorState, pauliStabCard_zeroState] at hcard
      omega
    have hφ_prod : φ = tensorState (actGate C₁⁻¹ (zeroState 1)) ψ₂ := by
      have hsw_inv : sw * sw = 1 := by
        apply Subtype.ext; ext y x
        simp only [Submonoid.coe_mul, Matrix.mul_apply, OneMemClass.coe_one, Matrix.one_apply]
        let y' : Fin (1 + 1) → Bool := fun i => if i = 0 then y 1 else y 0
        rw [Finset.sum_eq_single y' (fun z _ hz => by
          rw [hsw_ap]
          have hne' : ¬(y 0 = z 1 ∧ y 1 = z 0) := fun ⟨h0, h1⟩ => hz (by
            funext i; fin_cases i <;> [simpa [y'] using h1.symm; simpa [y'] using h0.symm])
          rw [ite_eq_right hne', zero_mul]) (by simp)]
        rw [hsw_ap, ite_eq_left ⟨by simp [y'], by simp [y']⟩, one_mul, hsw_ap]
        have hiff : (y' 0 = x 1 ∧ y' 1 = x 0) ↔ y = x := by
          constructor
          · rintro ⟨h0, h1⟩; funext i; fin_cases i
            · simpa [y'] using h1
            · simpa [y'] using h0
          · intro h; subst h; simp [y']
        rw [if_congr hiff rfl rfl]
      have hsw_tensor : actGate sw (tensorState ψ₂ (zeroState 1)) =
          tensorState (zeroState 1) ψ₂ := by
        ext y
        rw [actGate_vec, unitaryEquiv_apply, mulVec, dotProduct]
        let y' : Fin (1 + 1) → Bool := fun i => if i = 0 then y 1 else y 0
        rw [Finset.sum_eq_single y' (fun z _ hz => by
          rw [hsw_ap]
          have hne' : ¬(y 0 = z 1 ∧ y 1 = z 0) := fun ⟨h0, h1⟩ => hz (by
            funext i; fin_cases i <;> [simpa [y'] using h1.symm; simpa [y'] using h0.symm])
          rw [ite_eq_right hne', zero_mul]) (by simp)]
        rw [hsw_ap, ite_eq_left ⟨by simp [y'], by simp [y']⟩, one_mul, tensorState_vec,
          tensorVec_apply, tensorState_vec, tensorVec_apply, mul_comm]
        have h1 : fstBits y' = sndBits y := funext fun i => by rw [Fin.eq_zero i]; rfl
        have h2 : sndBits y' = fstBits y := funext fun i => by rw [Fin.eq_zero i]; rfl
        rw [h1, h2]
      calc φ = actGate (tensorGate C₁⁻¹ (1 : Gate 1)) (actGate sw φ₁) := by
            simp only [φ₁, ← actGate_mul, ← mul_assoc]
            have : tensorGate C₁⁻¹ (1 : Gate 1) * sw * sw * tensorGate C₁ (1 : Gate 1) = 1 := by
              rw [mul_assoc (tensorGate C₁⁻¹ (1 : Gate 1)), hsw_inv, mul_one, tensorGate_mul,
                inv_mul_cancel, mul_one, tensorGate_one]
            rw [this, actGate_one]
        _ = actGate (tensorGate C₁⁻¹ (1 : Gate 1)) (tensorState (zeroState 1) ψ₂) := by
            rw [hψ₂, hsw_tensor]
        _ = tensorState (actGate C₁⁻¹ (zeroState 1)) ψ₂ := by
            rw [actGate_tensor, actGate_one]
    rw [hφ_prod, actGate_tensor, actGate_one]
    calc stabilizerExtent (tensorState (actGate Gate.phaseT (actGate C₁⁻¹ (zeroState 1))) ψ₂)
        ≤ stabilizerExtent (actGate Gate.phaseT (actGate C₁⁻¹ (zeroState 1))) *
            stabilizerExtent ψ₂ := stabilizerExtent_tensor_le _ _
      _ = stabilizerExtent (actGate Gate.phaseT (actGate C₁⁻¹ (zeroState 1))) := by
            rw [(stabilizerExtent_eq_one_iff _).mpr hψ₂_stab, mul_one]
      _ ≤ (Real.cos (Real.pi / 8))⁻¹ ^ 2 :=
            stabilizerExtent_phaseT_fin1_le
              (isStabilizerState_actGate_clifford (inv_mem hC₁) (isStabilizerState_zeroState 1))
  · -- Case 2: No local stabilizer on qubit 0, so `φ = choiState M` for some `M ∈ CliffordGroup 1`.
    push Not at hloc
    let M : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
      Matrix.of fun y x => (Real.sqrt 2 : ℂ) * φ.vec.ofLp (Fin.append y x)
    have hMM_tr : ∀ a b : Fin 1 → Bool,
        (M * Mᴴ * hermPauli a b).trace =
          (2 : ℂ) * (pauliExpect φ (Fin.append a 0) (Fin.append b 0) : ℂ) := by
      intro a b
      rw [← trace_pureState_mul_hermPauli_eq_ofReal, hermPauli_append, hermPauli_zero_zero]
      have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      have hMM : M * Mᴴ = (2 : ℂ) • Matrix.of (fun y₁ y₂ =>
          ∑ x : Fin 1 → Bool,
            pureState φ.vec (Fin.append y₁ x) (Fin.append y₂ x)) := by
        ext y₁ y₂
        simp only [M, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.smul_apply,
          smul_eq_mul, pureState_apply, star_mul', Complex.star_def, Complex.conj_ofReal,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        linear_combination (φ.vec.ofLp (Fin.append y₁ x) *
          (starRingEnd ℂ) (φ.vec.ofLp (Fin.append y₂ x))) * hs2
      rw [hMM, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      congr 1
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
      symm
      rw [(Fintype.sum_equiv (Fin.appendEquiv 1 1).symm
        (fun z : Fin (1 + 1) → Bool =>
          ∑ w : Fin (1 + 1) → Bool,
            pureState φ.vec z w * tensorMat (hermPauli a b) 1 w z)
        (fun p : (Fin 1 → Bool) × (Fin 1 → Bool) =>
          ∑ w : Fin (1 + 1) → Bool,
            pureState φ.vec (Fin.append p.1 p.2) w *
              tensorMat (hermPauli a b) 1 w (Fin.append p.1 p.2))
        fun z => by
          change _ = ∑ w, pureState φ.vec (Fin.append (fstBits z) (sndBits z)) w *
            tensorMat (hermPauli a b) 1 w (Fin.append (fstBits z) (sndBits z))
          rw [append_fstBits_sndBits]).trans (Fintype.sum_prod_type _)]
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      simp_rw [Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [(Fintype.sum_equiv (Fin.appendEquiv 1 1).symm
        (fun w : Fin (1 + 1) → Bool =>
          pureState φ.vec (Fin.append y₁ x) w *
            tensorMat (hermPauli a b) 1 w (Fin.append y₁ x))
        (fun q : (Fin 1 → Bool) × (Fin 1 → Bool) =>
          pureState φ.vec (Fin.append y₁ x) (Fin.append q.1 q.2) *
            tensorMat (hermPauli a b) 1 (Fin.append q.1 q.2) (Fin.append y₁ x))
        fun w => by
          change _ = pureState φ.vec _ (Fin.append (fstBits w) (sndBits w)) *
            tensorMat (hermPauli a b) 1 (Fin.append (fstBits w) (sndBits w)) _
          rw [append_fstBits_sndBits]).trans (Fintype.sum_prod_type _)]
      refine Finset.sum_congr rfl fun y₂ _ => ?_
      rw [Finset.sum_eq_single x (fun z _ hz => by
        rw [tensorMat_apply, fstBits_append, sndBits_append, fstBits_append, sndBits_append,
          Matrix.one_apply, ite_eq_right hz, mul_zero, mul_zero]) (by simp)]
      rw [tensorMat_apply, fstBits_append, sndBits_append, fstBits_append, sndBits_append,
        Matrix.one_apply, ite_eq_left rfl, mul_one]
    have hMM_eq_one : M * Mᴴ = 1 := by
      conv_lhs => rw [matrix_eq_pauli_expansion (M * Mᴴ)]
      simp_rw [hMM_tr]
      have hzero : ∀ a b : Fin 1 → Bool, (a ≠ 0 ∨ b ≠ 0) →
          pauliExpect φ (Fin.append a 0) (Fin.append b 0) = 0 := by
        intro a b hne
        rcases pauliExpect_mem_of_isStabilizerState hφ (Fin.append a 0) (Fin.append b 0) with
          h | h | h
        · exfalso; exact hloc a b hne (by rw [h]; norm_num)
        · exact h
        · exfalso; exact hloc a b hne (by rw [h]; norm_num)
      rw [Finset.sum_eq_single (0 : Fin 1 → Bool) (fun a _ ha =>
        Finset.sum_eq_zero fun b _ => by rw [hzero a b (Or.inl ha)]; simp) (by simp)]
      rw [Finset.sum_eq_single (0 : Fin 1 → Bool) (fun b _ hb => by
        rw [hzero 0 b (Or.inr hb)]; simp) (by simp)]
      have h00 : Fin.append (0 : Fin 1 → Bool) (0 : Fin 1 → Bool) = 0 := by
        funext i; fin_cases i <;> rfl
      rw [h00, pauliExpect_zero_zero, hermPauli_zero_zero, Complex.ofReal_one, mul_one, pow_one,
        smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
    let Mg : Gate 1 := ⟨M, Matrix.mem_unitaryGroup_iff.mpr hMM_eq_one⟩
    have hφ_choi : φ = choiState Mg := by
      ext z
      rw [choiState_eq_actGate, actGate_vec, unitaryEquiv_apply, mulVec, dotProduct]
      have hmax : ∀ w : Fin (1 + 1) → Bool,
          (maxEntangledState 1).vec.ofLp w =
            if fstBits w = sndBits w then ((Real.sqrt 2)⁻¹ : ℂ) else 0 := by
        intro w
        rw [maxEntangledState_apply, maxEntangled_apply]
        have hcard : (Fintype.card (Fin 1 → Bool) : ℝ) = 2 := by simp
        rw [hcard, Complex.ofReal_inv]
      let w₀ : Fin (1 + 1) → Bool := Fin.append (sndBits z) (sndBits z)
      rw [Finset.sum_eq_single w₀ (fun w _ hw => by
        rw [tensorGate_coe, tensorMat_apply, OneMemClass.coe_one, Matrix.one_apply, hmax w]
        by_cases hs : sndBits z = sndBits w
        · have hf : fstBits w ≠ sndBits w := by
            intro hfw; apply hw
            rw [← append_fstBits_sndBits w, hfw, ← hs]
          rw [ite_eq_right hf, mul_zero]
        · rw [ite_eq_right hs, mul_zero, zero_mul]) (by simp)]
      rw [tensorGate_coe, tensorMat_apply, OneMemClass.coe_one, Matrix.one_apply,
        fstBits_append, sndBits_append, ite_eq_left rfl, mul_one, hmax w₀,
        fstBits_append, sndBits_append, ite_eq_left rfl]
      change φ.vec.ofLp z = ((Real.sqrt 2 : ℂ) * φ.vec.ofLp (Fin.append (fstBits z) (sndBits z))) *
        ((Real.sqrt 2)⁻¹ : ℂ)
      rw [append_fstBits_sndBits, mul_comm (Real.sqrt 2 : ℂ), mul_assoc, ← Complex.ofReal_inv,
        ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (by norm_num))),
        Complex.ofReal_one, mul_one]
    have hMg_cliff : Mg ∈ CliffordGroup 1 := (isStabilizerState_choi_iff_clifford Mg).mp
      (hφ_choi ▸ hφ)
    -- `Mᵀ` is unitary and Clifford, and `choiState Mg = (I ⊗ Mᵀ) |Φ⁺⟩`.
    let MT : Gate 1 := ⟨Mg.1ᵀ, by
      rw [Matrix.mem_unitaryGroup_iff]
      change Mg.1ᵀ * (Mg.1ᵀ)ᴴ = 1
      have h1 : (Mg.1ᵀ)ᴴ = (Mg.1ᴴ)ᵀ := by ext y x; rfl
      have hu : Mg.1ᴴ * Mg.1 = 1 := by
        simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp Mg.2
      rw [h1, ← Matrix.transpose_mul, hu, Matrix.transpose_one]⟩
    have hMT_cliff : MT ∈ CliffordGroup 1 := by
      rw [mem_cliffordGroup_iff_conj]
      intro a b
      have hinv := (mem_cliffordGroup_iff_conj Mg⁻¹).mp (inv_mem hMg_cliff) a b
      rcases hinv with ⟨s, a', b', hconj⟩
      refine ⟨s ^^ (a ⬝ᵥ b) ^^ (a' ⬝ᵥ b'), a', b', ?_⟩
      change Mg.1ᵀ * hermPauli a b * (Mg.1ᵀ)ᴴ = _
      have h1 : (Mg.1ᵀ)ᴴ = (Mg.1ᴴ)ᵀ := by ext y x; rfl
      have hconj' : Mg.1ᴴ * hermPauli a b * Mg.1 = (signVal s : ℂ) • hermPauli a' b' := by
        have hinv_coe : (Mg⁻¹ : Gate 1).1 = Mg.1ᴴ := by
          change star Mg.1 = Mg.1ᴴ; exact Matrix.star_eq_conjTranspose Mg.1
        rw [hinv_coe, conjTranspose_conjTranspose] at hconj
        exact hconj
      have htr : Mg.1ᵀ * hermPauli a b * (Mg.1ᴴ)ᵀ =
          ((signVal (a ⬝ᵥ b) : ℂ) • (Mg.1ᴴ * hermPauli a b * Mg.1))ᵀ := by
        have hs2 : (signVal (a ⬝ᵥ b) : ℂ) * (signVal (a ⬝ᵥ b) : ℂ) = 1 := by
          exact_mod_cast signVal_mul_self (a ⬝ᵥ b)
        calc Mg.1ᵀ * hermPauli a b * (Mg.1ᴴ)ᵀ
            = (signVal (a ⬝ᵥ b) : ℂ) • (Mg.1ᵀ * (hermPauli a b)ᵀ * (Mg.1ᴴ)ᵀ) := by
              rw [hermPauli_transpose, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hs2, one_smul]
          _ = ((signVal (a ⬝ᵥ b) : ℂ) • (Mg.1ᴴ * hermPauli a b * Mg.1))ᵀ := by
              rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
                Matrix.mul_assoc]
      rw [h1, htr, hconj', smul_smul, Matrix.transpose_smul, hermPauli_transpose, smul_smul]
      congr 1
      have hx1 : (signVal (s ^^ (a ⬝ᵥ b) ^^ (a' ⬝ᵥ b')) : ℂ) =
          (signVal (s ^^ (a ⬝ᵥ b)) : ℂ) * (signVal (a' ⬝ᵥ b') : ℂ) := by
        exact_mod_cast signVal_xor _ _
      have hx2 : (signVal (s ^^ (a ⬝ᵥ b)) : ℂ) =
          (signVal s : ℂ) * (signVal (a ⬝ᵥ b) : ℂ) := by
        exact_mod_cast signVal_xor _ _
      rw [hx1, hx2]; ring
    have hchoi_MT : choiState Mg = actGate (tensorGate (1 : Gate 1) MT) (maxEntangledState 1) := by
      ext z
      rw [choiState_eq_actGate, actGate_vec, actGate_vec, unitaryEquiv_apply, unitaryEquiv_apply,
        mulVec, mulVec, dotProduct, dotProduct]
      have hmax : ∀ w : Fin (1 + 1) → Bool,
          (maxEntangledState 1).vec.ofLp w =
            if fstBits w = sndBits w then ((Real.sqrt 2)⁻¹ : ℂ) else 0 := by
        intro w
        rw [maxEntangledState_apply, maxEntangled_apply]
        have hcard : (Fintype.card (Fin 1 → Bool) : ℝ) = 2 := by simp
        rw [hcard, Complex.ofReal_inv]
      let wL : Fin (1 + 1) → Bool := Fin.append (sndBits z) (sndBits z)
      let wR : Fin (1 + 1) → Bool := Fin.append (fstBits z) (fstBits z)
      rw [Finset.sum_eq_single wL (fun w _ hw => by
        rw [tensorGate_coe, tensorMat_apply, OneMemClass.coe_one, Matrix.one_apply, hmax w]
        by_cases hs : sndBits z = sndBits w
        · have hf : fstBits w ≠ sndBits w := fun h => hw (by
            rw [← append_fstBits_sndBits w, h, ← hs])
          rw [ite_eq_right hf, mul_zero]
        · rw [ite_eq_right hs, mul_zero, zero_mul]) (by simp)]
      rw [Finset.sum_eq_single wR (fun w _ hw => by
        rw [tensorGate_coe, tensorMat_apply, OneMemClass.coe_one, Matrix.one_apply, hmax w]
        by_cases hf : fstBits z = fstBits w
        · have hs : fstBits w ≠ sndBits w := fun h => hw (by
            rw [← append_fstBits_sndBits w, ← h, ← hf])
          rw [ite_eq_right hs, mul_zero]
        · rw [ite_eq_right hf, zero_mul, zero_mul]) (by simp)]
      rw [tensorGate_coe, tensorGate_coe, tensorMat_apply, tensorMat_apply, OneMemClass.coe_one,
        Matrix.one_apply, Matrix.one_apply, fstBits_append, sndBits_append, fstBits_append,
        sndBits_append, ite_eq_left rfl, ite_eq_left rfl, mul_one, one_mul, hmax wL, hmax wR,
        fstBits_append, sndBits_append, fstBits_append, sndBits_append, ite_eq_left rfl,
        ite_eq_left rfl]
      rfl
    have hcomm : tensorGate Gate.phaseT (1 : Gate 1) * tensorGate (1 : Gate 1) MT =
        tensorGate (1 : Gate 1) MT * tensorGate Gate.phaseT (1 : Gate 1) := by
      rw [tensorGate_mul, tensorGate_mul, mul_one, one_mul, one_mul, mul_one]
    rw [hφ_choi, hchoi_MT, ← actGate_mul, hcomm, actGate_mul,
      stabilizerExtent_actGate_clifford (tensorGate_mem_cliffordGroup (one_mem _) hMT_cliff),
      stabilizerExtent_phaseT_maxEntangled]

/-- **Repaired Appendix B `T`-gate Lemma (`main.tex:928-934`)**:
for a single-qubit `T` gate, the amortized log stabilizer extent is
`ξ_log^A(T) = log_2((sec(π/8))²) = log_2(4 - 2√2)`. -/
theorem amortizedLogExtent_phaseT_eq :
    amortizedLogExtent Gate.phaseT = Real.logb 2 ((Real.cos (Real.pi / 8))⁻¹ ^ 2) := by
  rw [pro_str_amo_stab_extent, strictAmortizedLogExtent_eq_iSup_2n]
  have hle_all : ∀ φ : {φ : PureState (1 + 1) // IsStabilizerState φ},
      logStabilizerExtent (actGate (tensorGate Gate.phaseT (1 : Gate 1)) φ.1) ≤
        Real.logb 2 ((Real.cos (Real.pi / 8))⁻¹ ^ 2) := fun φ => by
    rw [logStabilizerExtent_eq]
    exact Real.logb_le_logb_of_le (by norm_num) (stabilizerExtent_pos _)
      (stabilizerExtent_phaseT_tensor_one_le φ.1 φ.2)
  refine le_antisymm (ciSup_le hle_all) ?_
  have hbdd : BddAbove (Set.range fun φ : {φ : PureState (1 + 1) // IsStabilizerState φ} =>
      logStabilizerExtent (actGate (tensorGate Gate.phaseT (1 : Gate 1)) φ.1)) :=
    ⟨_, by rintro _ ⟨φ, rfl⟩; exact hle_all φ⟩
  have hval : logStabilizerExtent (actGate (tensorGate Gate.phaseT (1 : Gate 1))
      (maxEntangledState 1)) = Real.logb 2 ((Real.cos (Real.pi / 8))⁻¹ ^ 2) := by
    rw [logStabilizerExtent_eq, stabilizerExtent_phaseT_maxEntangled]
  rw [← hval]
  exact le_ciSup hbdd ⟨maxEntangledState 1, isStabilizerState_maxEntangledState 1⟩

/-- **Case-1 Disproof of the literal unlogged formula in Appendix B (`main.tex:929`)**:
`main.tex:929` writes `ξ_log^A(T) = (sec(π/8))²`, omitting the base-2 logarithm. Since
`1 < (sec(π/8))² = 4 - 2√2 < 2`, we have `log_2((sec(π/8))²) < 1 < (sec(π/8))²`, so the
unlogged equality is false. -/
theorem amortizedLogExtent_phaseT_ne_sq_sec :
    amortizedLogExtent Gate.phaseT ≠ (Real.cos (Real.pi / 8))⁻¹ ^ 2 := by
  rw [amortizedLogExtent_phaseT_eq, sq_inv_cos_pi_div_eight]
  have hs2_gt : (1 : ℝ) < Real.sqrt 2 := by
    have := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 2)
    simpa using this
  have hs2_lt : Real.sqrt 2 < 3 / 2 := by
    have hlt : Real.sqrt 2 < Real.sqrt (9 / 4) :=
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h94 : Real.sqrt (9 / 4) = 3 / 2 := by
      rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith only [hlt, h94]
  have hgt1 : (1 : ℝ) < 4 - 2 * Real.sqrt 2 := by linarith only [hs2_lt]
  have hlt2 : 4 - 2 * Real.sqrt 2 < 2 := by linarith only [hs2_gt]
  have hlog_lt : Real.logb 2 (4 - 2 * Real.sqrt 2) < 1 := by
    have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by linarith) hlt2
    rwa [Real.logb_self_eq_one (by norm_num)] at h
  linarith only [hlog_lt, hgt1]

end Papers.arxiv_2409_06659
