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

import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Log Robustness of Magic and Amortized Log Robustness of Magic (Appendix B)

Formalizes the shared stabilizer post-selection lemmas, the robustness of magic `R(|ψ⟩)` and
log robustness of magic `log_2 R(|ψ⟩)` (`main.tex:847-853`), the amortized and strict amortized
log robustness of magic `R_log^A(U)` and `R̃_log^A(U)` (`main.tex:855-864`), and Proposition
`pro:str_amo_log_RoM` (`main.tex:866-877`) proving `R_log^A(U) = R̃_log^A(U)`.

## Main definitions

* `Papers.arxiv_2409_06659.IsStabProjDecomp`: finite real linear decomposition of a matrix into
  pure stabilizer projectors.
* `Papers.arxiv_2409_06659.robustnessOfMagic` and
  `Papers.arxiv_2409_06659.logRobustnessOfMagic`: `R(|ψ⟩)` and `log_2 R(|ψ⟩)` (`main.tex:847`).
* `Papers.arxiv_2409_06659.logRoMMagicMeasure`: `MagicMeasure` instance for `log_2 R`.
* `Papers.arxiv_2409_06659.amortizedLogRoM` and
  `Papers.arxiv_2409_06659.strictAmortizedLogRoM`: `R_log^A(U)` and `R̃_log^A(U)`.

## Main results

* `Papers.arxiv_2409_06659.proj_last_qubit_zero_stabilizer` and
  `Papers.arxiv_2409_06659.proj_zero_ancilla_stabilizer`: stabilizer closure under `|0^k⟩`
  ancilla post-selection.
* `Papers.arxiv_2409_06659.robustnessOfMagic_eq_one_iff`: faithfulness `R(|ψ⟩) = 1 ↔ |ψ⟩ ∈ Stab`.
* `Papers.arxiv_2409_06659.robustnessOfMagic_tensor_zero`: `|0^k⟩`-ancilla invariance.
* `Papers.arxiv_2409_06659.strictAmortizedLogRoM_attained`: `2n`-qubit stabilizer attainment.
* `Papers.arxiv_2409_06659.pro_str_amo_log_RoM`: Proposition `pro:str_amo_log_RoM`,
  `R_log^A(U) = R̃_log^A(U)`.
-/

public section

namespace Papers.arxiv_2409_06659

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped BigOperators ENNReal

private theorem bool_add_eq9 (a b : Bool) : a + b = (a ^^ b) := rfl
private theorem bool_mul_eq9 (a b : Bool) : a * b = (a && b) := rfl

local instance instNonemptyPureStateRoM {n : ℕ} : Nonempty (PureState n) :=
  ⟨zeroState n⟩

local instance instNonemptyStabilizerStateRoM {n : ℕ} :
    Nonempty {φ : PureState n // IsStabilizerState φ} :=
  ⟨⟨zeroState n, isStabilizerState_zeroState n⟩⟩

/-! ### Shared stabilizer post-selection lemmas -/

private theorem pauliStabCard_le_two_pow {n : ℕ} (ψ : PureState n) :
    pauliStabCard ψ ≤ 2 ^ n := by
  classical
  let S := Finset.univ.filter fun p : (Fin n → Bool) × (Fin n → Bool) =>
    |pauliExpect ψ p.1 p.2| = 1
  have hsum : ∑ p : (Fin n → Bool) × (Fin n → Bool), (pauliExpect ψ p.1 p.2) ^ 2 = (2 ^ n : ℝ) := by
    rw [Fintype.sum_prod_type]; exact sum_sq_pauliExpect ψ
  have hle : ∑ p ∈ S, (pauliExpect ψ p.1 p.2) ^ 2 ≤
      ∑ p : (Fin n → Bool) × (Fin n → Bool), (pauliExpect ψ p.1 p.2) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hSon : ∑ p ∈ S, (pauliExpect ψ p.1 p.2) ^ 2 = (S.card : ℝ) := by
    calc ∑ p ∈ S, (pauliExpect ψ p.1 p.2) ^ 2
        = ∑ _p ∈ S, (1 : ℝ) := Finset.sum_congr rfl fun p hp => by
            rw [← sq_abs, (Finset.mem_filter.mp hp).2, one_pow]
      _ = (S.card : ℝ) := by simp
  have hreal : (S.card : ℝ) ≤ (2 ^ n : ℝ) := by linarith
  rw [pauliStabCard_eq_card]
  exact_mod_cast hreal

private theorem isStabilizerState_castState {n m : ℕ} (h : n = m) {ψ : PureState n}
    (hψ : IsStabilizerState ψ) : IsStabilizerState (castState h ψ) := by
  subst h
  have heq : castState rfl ψ = ψ := by ext x; exact castState_apply rfl ψ x
  rwa [heq]

private theorem pauliExpect_stab_mul_closed {n : ℕ} (χ : PureState n)
    {a₁ b₁ a₂ b₂ : Fin n → Bool}
    (h1 : |pauliExpect χ a₁ b₁| = 1) (h2 : |pauliExpect χ a₂ b₂| = 1) :
    |pauliExpect χ (a₁ + a₂) (b₁ + b₂)| = 1 := by
  rcases (abs_pauliExpect_eq_one_iff χ a₁ b₁).mp h1 with ⟨s₁, hs₁⟩
  rcases (abs_pauliExpect_eq_one_iff χ a₂ b₂).mp h2 with ⟨s₂, hs₂⟩
  have hmul : (((signVal s₁ : ℂ) * (signVal s₂ : ℂ) * pauliMulPhase a₁ b₁ a₂ b₂) •
      hermPauli (a₁ + a₂) (b₁ + b₂)) *ᵥ χ.vec.ofLp = χ.vec.ofLp := by
    calc (((signVal s₁ : ℂ) * (signVal s₂ : ℂ) * pauliMulPhase a₁ b₁ a₂ b₂) •
          hermPauli (a₁ + a₂) (b₁ + b₂)) *ᵥ χ.vec.ofLp
        = (((signVal s₁ : ℂ) • hermPauli a₁ b₁) *
            ((signVal s₂ : ℂ) • hermPauli a₂ b₂)) *ᵥ χ.vec.ofLp := by
            rw [Matrix.smul_mul, Matrix.mul_smul, hermPauli_mul, smul_smul, smul_smul]
      _ = ((signVal s₁ : ℂ) • hermPauli a₁ b₁) *ᵥ
            (((signVal s₂ : ℂ) • hermPauli a₂ b₂) *ᵥ χ.vec.ofLp) := by
            rw [mulVec_mulVec]
      _ = χ.vec.ofLp := by rw [hs₂, hs₁]
  set c : ℂ := (signVal s₁ : ℂ) * (signVal s₂ : ℂ) * pauliMulPhase a₁ b₁ a₂ b₂
  have hc : ‖c‖ = 1 := by
    simp only [c, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_signVal, one_mul,
      norm_pauliMulPhase]
  have htr : c * (pureState χ.vec * hermPauli (a₁ + a₂) (b₁ + b₂)).trace = 1 := by
    rw [trace_pureState_mul_eq_inner]
    have hdot : c * (star χ.vec.ofLp ⬝ᵥ (hermPauli (a₁ + a₂) (b₁ + b₂) *ᵥ χ.vec.ofLp)) =
        star χ.vec.ofLp ⬝ᵥ ((c • hermPauli (a₁ + a₂) (b₁ + b₂)) *ᵥ χ.vec.ofLp) := by
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hdot, hmul]
    have hnorm := EuclideanSpace.norm_sq_eq χ.vec
    rw [χ.norm_eq_one, one_pow] at hnorm
    have h1 : star χ.vec.ofLp ⬝ᵥ χ.vec.ofLp =
        ((∑ x : Fin n → Bool, ‖χ.vec.ofLp x‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.star_def, Complex.conj_mul']
    rw [h1, ← hnorm, Complex.ofReal_one]
  have hnorm_eq := congrArg (‖·‖) htr
  rw [norm_mul, hc, one_mul, norm_trace_pureState_mul_hermPauli, norm_one] at hnorm_eq
  exact hnorm_eq

/-- Post-selecting the last qubit of an `(n + 1)`-qubit stabilizer state onto `|0⟩` produces
either the zero vector or a nonnegative scalar multiple (with norm `≤ 1`) of an `n`-qubit
stabilizer state. -/
theorem proj_last_qubit_zero_stabilizer {n : ℕ} {χ : PureState (n + 1)}
    (hχ : IsStabilizerState χ) :
    let v : Qubits n := WithLp.toLp 2 fun x => χ.vec.ofLp (Fin.append x (fun _ : Fin 1 => false))
    v = 0 ∨ ∃ φ : PureState n, IsStabilizerState φ ∧ v = (‖v‖ : ℂ) • φ.vec ∧ ‖v‖ ≤ 1 := by
  intro v
  let v₁ : Qubits n := WithLp.toLp 2 fun x => χ.vec.ofLp (Fin.append x (fun _ : Fin 1 => true))
  have hnorm_split : ‖v‖ ^ 2 + ‖v₁‖ ^ 2 = 1 := by
    have hχ1 := EuclideanSpace.norm_sq_eq χ.vec
    rw [χ.norm_eq_one, one_pow] at hχ1
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, hχ1]
    symm
    rw [(Fintype.sum_equiv (Fin.appendEquiv n 1).symm
      (fun x : Fin (n + 1) → Bool => ‖χ.vec.ofLp x‖ ^ 2)
      (fun p : (Fin n → Bool) × (Fin 1 → Bool) => ‖χ.vec.ofLp (Fin.append p.1 p.2)‖ ^ 2)
      fun x => by
        change ‖χ.vec.ofLp x‖ ^ 2 = ‖χ.vec.ofLp (Fin.append (fstBits x) (sndBits x))‖ ^ 2
        rw [append_fstBits_sndBits]).trans (Fintype.sum_prod_type _)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool)
      (fun b : Fin 1 → Bool => ‖χ.vec.ofLp (Fin.append u b)‖ ^ 2)
      (fun b : Bool => ‖χ.vec.ofLp (Fin.append u (fun _ => b))‖ ^ 2)
      fun b => by
        have hb : b = fun _ => b 0 := funext fun k => by rw [Fin.eq_zero k]
        conv_lhs => rw [hb]
        rfl]
    rw [Fintype.sum_bool, add_comm]
  have hv_le : ‖v‖ ≤ 1 := by
    have hsq : ‖v‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖v₁‖]
    nlinarith [norm_nonneg v]
  let Zlast : Fin (n + 1) → Bool := Pi.single (Fin.last n) true
  have hZexp : pauliExpect χ 0 Zlast = ‖v‖ ^ 2 - ‖v₁‖ ^ 2 := by
    rw [pauliExpect_eq_re_trace, trace_pureState_mul_eq_inner]
    have hmul : ∀ z : Fin (n + 1) → Bool,
        (hermPauli 0 Zlast *ᵥ χ.vec.ofLp) z =
          (signVal (z (Fin.last n)) : ℂ) * χ.vec.ofLp z := by
      intro z
      rw [mulVec, dotProduct, Finset.sum_eq_single z (fun w _ hw => by
        rw [hermPauli_apply, add_zero, ite_eq_right hw, zero_mul]) (by simp)]
      rw [hermPauli_apply, add_zero, ite_eq_left rfl, bitOverlapCount_zero_left, pow_zero, one_mul,
        show Zlast ⬝ᵥ z = z (Fin.last n) from by
          rw [show Zlast = Pi.single (Fin.last n) true from rfl, pi_single_dotProduct]]
    have hdotC : star χ.vec.ofLp ⬝ᵥ (hermPauli 0 Zlast *ᵥ χ.vec.ofLp) =
        ((‖v‖ ^ 2 - ‖v₁‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, hmul]
      have hterm : ∀ z : Fin (n + 1) → Bool,
          star (χ.vec.ofLp z) * ((signVal (z (Fin.last n)) : ℂ) * χ.vec.ofLp z) =
            ((signVal (z (Fin.last n)) * ‖χ.vec.ofLp z‖ ^ 2 : ℝ) : ℂ) := by
        intro z
        rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.conj_mul', ← Complex.star_def]
        ring
      simp_rw [hterm, ← Complex.ofReal_sum]
      congr 1
      rw [(Fintype.sum_equiv (Fin.appendEquiv n 1).symm
        (fun z : Fin (n + 1) → Bool => signVal (z (Fin.last n)) * ‖χ.vec.ofLp z‖ ^ 2)
        (fun p : (Fin n → Bool) × (Fin 1 → Bool) =>
          signVal ((Fin.append p.1 p.2) (Fin.last n)) * ‖χ.vec.ofLp (Fin.append p.1 p.2)‖ ^ 2)
        fun z => by
          change signVal (z (Fin.last n)) * ‖χ.vec.ofLp z‖ ^ 2 =
            signVal ((Fin.append (fstBits z) (sndBits z)) (Fin.last n)) *
              ‖χ.vec.ofLp (Fin.append (fstBits z) (sndBits z))‖ ^ 2
          rw [append_fstBits_sndBits]).trans (Fintype.sum_prod_type _)]
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool)
        (fun b : Fin 1 → Bool =>
          signVal ((Fin.append u b) (Fin.last n)) * ‖χ.vec.ofLp (Fin.append u b)‖ ^ 2)
        (fun b : Bool => signVal b * ‖χ.vec.ofLp (Fin.append u (fun _ => b))‖ ^ 2)
        fun b => by
          have hb : b = fun _ => b 0 := funext fun k => by rw [Fin.eq_zero k]
          have hlast : Fin.last n = Fin.natAdd n (0 : Fin 1) := Fin.ext (by simp)
          conv_lhs => rw [hb, hlast, Fin.append_right]
          rfl]
      rw [Fintype.sum_bool, signVal_true, signVal_false]
      change (-1) * ‖v₁.ofLp u‖ ^ 2 + 1 * ‖v.ofLp u‖ ^ 2 = ‖v.ofLp u‖ ^ 2 - ‖v₁.ofLp u‖ ^ 2
      ring
    rw [hdotC, Complex.ofReal_re]
  rcases pauliExpect_mem_of_isStabilizerState hχ 0 Zlast with hneg | hzero | hpos
  · left
    have h0 : ‖v‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  · right
    have hvsq : ‖v‖ ^ 2 = 1 / 2 := by linarith
    have hvpos : 0 < ‖v‖ := by
      rcases lt_or_eq_of_le (norm_nonneg v) with hlt | heq
      · exact hlt
      · rw [← heq] at hvsq; norm_num at hvsq
    let φvec : Qubits n := ((‖v‖⁻¹ : ℝ) : ℂ) • v
    have hφnorm : ‖φvec‖ = 1 := by
      simp only [φvec, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
        abs_of_pos hvpos, inv_mul_cancel₀ (ne_of_gt hvpos)]
    let φ : PureState n := ⟨φvec, hφnorm⟩
    have hv_eq : v = (‖v‖ : ℂ) • φ.vec := by
      simp only [φ, φvec, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt hvpos),
        Complex.ofReal_one, one_smul]
    refine ⟨φ, ?_, hv_eq, hv_le⟩
    rw [isStabilizerState_iff_card_pauli]
    classical
    let S := Finset.univ.filter fun p : (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool) =>
      |pauliExpect χ p.1 p.2| = 1
    have hScard : S.card = 2 ^ (n + 1) := by
      have h := (isStabilizerState_iff_card_pauli χ).mp hχ
      rwa [pauliStabCard_eq_card] at h
    let S₀ := S.filter fun p => p.1 (Fin.last n) = false
    let S₁ := S.filter fun p => p.1 (Fin.last n) = true
    have hS01 : S₀.card + S₁.card = S.card := by
      have hunion : S₀ ∪ S₁ = S := by
        ext p; simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter]
        cases p.1 (Fin.last n) <;> simp
      have hdisj : Disjoint S₀ S₁ :=
        Finset.disjoint_filter.mpr fun p _ h1 h2 => by rw [h1] at h2; exact Bool.noConfusion h2
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hS0_ge : 2 ^ n ≤ S₀.card := by
      by_cases h1 : S₁.Nonempty
      · rcases h1 with ⟨p₀, hp₀⟩
        have hp₀S : p₀ ∈ S := (Finset.mem_filter.mp hp₀).1
        have hp₀t : p₀.1 (Fin.last n) = true := (Finset.mem_filter.mp hp₀).2
        have h1le0 : S₁.card ≤ S₀.card := by
          refine Finset.card_le_card_of_injOn (fun p => (p.1 + p₀.1, p.2 + p₀.2)) ?_ ?_
          · intro p hp
            have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
            have hpt : p.1 (Fin.last n) = true := (Finset.mem_filter.mp hp).2
            simp only [S₀, S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨pauliExpect_stab_mul_closed χ (Finset.mem_filter.mp hpS).2
              (Finset.mem_filter.mp hp₀S).2, ?_⟩
            simp [Pi.add_apply, bool_add_eq9, hpt, hp₀t]
          · intro p _ q _ hpq
            have h1' := congrArg (fun x => x + p₀.1) (Prod.mk.inj hpq).1
            have h2' := congrArg (fun x => x + p₀.2) (Prod.mk.inj hpq).2
            simp only [Cslib.BitString.add_cancel_right] at h1' h2'
            exact Prod.ext h1' h2'
        have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at h1
        rw [h1, Finset.card_empty, add_zero] at hS01
        have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
        omega
    let Sφ := Finset.univ.filter fun q : (Fin n → Bool) × (Fin n → Bool) =>
      |pauliExpect φ q.1 q.2| = 1
    have hS0_le_Sφ : S₀.card ≤ Sφ.card := by
      refine Finset.card_le_card_of_injOn (fun p => (fstBits p.1, fstBits p.2)) ?_ ?_
      · intro p hp
        have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
        have hpf : p.1 (Fin.last n) = false := (Finset.mem_filter.mp hp).2
        have hpabs : |pauliExpect χ p.1 p.2| = 1 := (Finset.mem_filter.mp hpS).2
        rcases (abs_pauliExpect_eq_one_iff χ p.1 p.2).mp hpabs with ⟨s, hs⟩
        simp only [Sφ, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [abs_pauliExpect_eq_one_iff]
        refine ⟨s, ?_⟩
        funext x
        have hsnd_a : sndBits p.1 = 0 := by
          funext i; rw [Fin.eq_zero i, sndBits_apply]
          have hlast : Fin.natAdd n (0 : Fin 1) = Fin.last n := Fin.ext (by simp)
          rw [hlast, hpf]; rfl
        have hrow := congrFun hs (Fin.append x (fun _ : Fin 1 => false))
        have hact_v : (((signVal s : ℂ) • hermPauli p.1 p.2) *ᵥ χ.vec.ofLp)
            (Fin.append x (fun _ : Fin 1 => false)) =
            (((signVal s : ℂ) • hermPauli (fstBits p.1) (fstBits p.2)) *ᵥ v.ofLp) x := by
          rw [smul_mulVec, smul_mulVec, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
          congr 1
          rw [← append_fstBits_sndBits p.1, ← append_fstBits_sndBits p.2, hsnd_a,
            hermPauli_append, mulVec, mulVec, dotProduct, dotProduct]
          rw [(Fintype.sum_equiv (Fin.appendEquiv n 1).symm
            (fun w : Fin (n + 1) → Bool =>
              tensorMat (hermPauli (fstBits p.1) (fstBits p.2)) (hermPauli 0 (sndBits p.2))
                (Fin.append x (fun _ => false)) w * χ.vec.ofLp w)
            (fun q : (Fin n → Bool) × (Fin 1 → Bool) =>
              tensorMat (hermPauli (fstBits p.1) (fstBits p.2)) (hermPauli 0 (sndBits p.2))
                (Fin.append x (fun _ => false)) (Fin.append q.1 q.2) *
                χ.vec.ofLp (Fin.append q.1 q.2))
            fun w => by
              change _ = tensorMat _ _ _ (Fin.append (fstBits w) (sndBits w)) *
                χ.vec.ofLp (Fin.append (fstBits w) (sndBits w))
              rw [append_fstBits_sndBits]).trans (Fintype.sum_prod_type _)]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_eq_single (fun _ : Fin 1 => false) (fun b _ hb => by
            rw [tensorMat_apply, fstBits_append, sndBits_append, fstBits_append, sndBits_append]
            have h0 : hermPauli 0 (sndBits p.2) (fun _ : Fin 1 => false) b = 0 := by
              rw [hermPauli_apply, add_zero, ite_eq_right hb]
            rw [h0, mul_zero, zero_mul]) (by simp)]
          rw [tensorMat_apply, fstBits_append, sndBits_append, fstBits_append, sndBits_append]
          have h1 : hermPauli 0 (sndBits p.2) (fun _ : Fin 1 => false) (fun _ => false) = 1 := by
            rw [hermPauli_apply, add_zero, ite_eq_left rfl, bitOverlapCount_zero_left, pow_zero,
              one_mul]
            have hdot0 : sndBits p.2 ⬝ᵥ (fun _ : Fin 1 => false) = false := by
              simp [dotProduct, bool_mul_eq9]
            rw [hdot0, signVal_false, Complex.ofReal_one]
          rw [h1, mul_one, fstBits_append, fstBits_append]
        rw [hact_v] at hrow
        have hscaled := congrArg (((‖v‖⁻¹ : ℝ) : ℂ) * ·) hrow
        have hlhs : ((‖v‖⁻¹ : ℝ) : ℂ) *
            (((signVal s : ℂ) • hermPauli (fstBits p.1) (fstBits p.2)) *ᵥ v.ofLp) x =
            (((signVal s : ℂ) • hermPauli (fstBits p.1) (fstBits p.2)) *ᵥ φ.vec.ofLp) x := by
          have hφv : φ.vec.ofLp = ((‖v‖⁻¹ : ℝ) : ℂ) • v.ofLp := rfl
          rw [hφv, mulVec_smul, Pi.smul_apply, smul_eq_mul]
        rw [hlhs] at hscaled
        exact hscaled
      · intro p hp q hq hpq
        have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
        have hqS : q ∈ S := (Finset.mem_filter.mp hq).1
        have hpf : p.1 (Fin.last n) = false := (Finset.mem_filter.mp hp).2
        have hqf : q.1 (Fin.last n) = false := (Finset.mem_filter.mp hq).2
        have hfst1 : fstBits p.1 = fstBits q.1 := (Prod.mk.inj hpq).1
        have hfst2 : fstBits p.2 = fstBits q.2 := (Prod.mk.inj hpq).2
        have hsumS : |pauliExpect χ (p.1 + q.1) (p.2 + q.2)| = 1 :=
          pauliExpect_stab_mul_closed χ (Finset.mem_filter.mp hpS).2
            (Finset.mem_filter.mp hqS).2
        have ha0 : p.1 + q.1 = 0 := by
          funext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp [Pi.add_apply, bool_add_eq9, hpf, hqf]; rfl
          · have hj := congrFun hfst1 j
            simp only [fstBits_apply] at hj
            have hcast : Fin.castAdd 1 j = Fin.castSucc j := rfl
            rw [Pi.add_apply, bool_add_eq9, ← hcast, hj, Bool.xor_self]; rfl
        have hblast : p.2 (Fin.last n) = q.2 (Fin.last n) := by
          by_contra hne
          have hbZ : p.2 + q.2 = Zlast := by
            funext i
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp only [Pi.add_apply, bool_add_eq9, Zlast, Pi.single_eq_same]
              cases h1 : p.2 (Fin.last n) <;> cases h2 : q.2 (Fin.last n)
              · exact (hne (h1.trans h2.symm)).elim
              · rfl
              · rfl
              · exact (hne (h1.trans h2.symm)).elim
            · have hj := congrFun hfst2 j
              simp only [fstBits_apply] at hj
              have hcast : Fin.castAdd 1 j = Fin.castSucc j := rfl
              rw [Pi.add_apply, bool_add_eq9, ← hcast, hj, Bool.xor_self]
              change false = Zlast j.castSucc
              rw [show Zlast = Pi.single (Fin.last n) true from rfl,
                Pi.single_eq_of_ne (Fin.castSucc_ne_last j)]
              rfl
          rw [ha0, hbZ, hzero, abs_zero] at hsumS
          norm_num at hsumS
        refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
        · refine Fin.lastCases ?_ (fun j => ?_) i
          · rw [hpf, hqf]
          · exact congrFun hfst1 j
        · refine Fin.lastCases hblast (fun j => congrFun hfst2 j) i
    have hle_pow : pauliStabCard φ ≤ 2 ^ n := pauliStabCard_le_two_pow φ
    have hcard_eq : pauliStabCard φ = Sφ.card := pauliStabCard_eq_card φ
    omega
  · right
    have hZ : hermPauli 0 Zlast *ᵥ χ.vec.ofLp = χ.vec.ofLp := by
      have h := (pauliExpect_eq_signVal_iff χ false 0 Zlast).mp (by simpa using hpos)
      simpa using h
    rcases eq_tensorState_zero_of_stabilized_pauliZ_last χ hZ with ⟨φ, hφ⟩
    have hv_eq : v = φ.vec := by
      ext x
      change χ.vec.ofLp (Fin.append x (fun _ : Fin 1 => false)) = φ.vec.ofLp x
      rw [hφ, tensorState_vec, tensorVec_apply, fstBits_append, sndBits_append, zeroState_vec,
        ket_apply, ite_eq_left rfl, mul_one]
    have hφstab : IsStabilizerState φ := by
      rw [isStabilizerState_iff_card_pauli]
      have hcard := (isStabilizerState_iff_card_pauli χ).mp hχ
      rw [hφ, pauliStabCard_tensorState, pauliStabCard_zeroState] at hcard
      have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := by ring
      omega
    refine ⟨φ, hφstab, ?_, hv_le⟩
    rw [hv_eq, φ.norm_eq_one, Complex.ofReal_one, one_smul]

/-- Post-selecting the last `k` qubits of an `(n + k)`-qubit stabilizer state onto `|0^k⟩`
produces either the zero vector or a nonnegative scalar multiple (with norm `≤ 1`) of an
`n`-qubit stabilizer state. -/
theorem proj_zero_ancilla_stabilizer {n : ℕ} :
    ∀ (k : ℕ) {χ : PureState (n + k)}, IsStabilizerState χ →
      let v : Qubits n := WithLp.toLp 2 fun x => χ.vec.ofLp (Fin.append x (fun _ : Fin k => false))
      v = 0 ∨ ∃ φ : PureState n, IsStabilizerState φ ∧ v = (‖v‖ : ℂ) • φ.vec ∧ ‖v‖ ≤ 1 := by
  intro k
  induction k with
  | zero =>
    intro χ hχ v
    right
    have hv : v = χ.vec := by
      ext x
      change χ.vec.ofLp (Fin.append x (fun _ : Fin 0 => false)) = χ.vec.ofLp x
      exact congrArg χ.vec.ofLp (funext fun i => Fin.append_left x _ i)
    refine ⟨χ, hχ, ?_, by rw [hv, χ.norm_eq_one]⟩
    rw [hv, χ.norm_eq_one, Complex.ofReal_one, one_smul]
  | succ k ih =>
    intro χ hχ v
    let χ' : PureState ((n + k) + 1) := castState (Nat.add_assoc n k 1).symm χ
    have hχ' : IsStabilizerState χ' := isStabilizerState_castState _ hχ
    let w : Qubits (n + k) := WithLp.toLp 2 fun x =>
      χ'.vec.ofLp (Fin.append x (fun _ : Fin 1 => false))
    have hw_eval : ∀ x : Fin n → Bool,
        v.ofLp x = w.ofLp (Fin.append x (fun _ : Fin k => false)) := by
      intro x
      change χ.vec.ofLp (Fin.append x (fun _ : Fin (k + 1) => false)) =
        (castState (Nat.add_assoc n k 1).symm χ).vec.ofLp
          (Fin.append (Fin.append x (fun _ : Fin k => false)) (fun _ : Fin 1 => false))
      rw [castState_apply]
      refine congrArg χ.vec.ofLp (funext fun i => ?_)
      simp only [Function.comp_apply]
      refine Fin.addCases (fun a => ?_) (fun b => ?_) i
      · rw [Fin.append_left]
        have hcast : Fin.cast (Nat.add_assoc n k 1).symm (Fin.castAdd (k + 1) a) =
            Fin.castAdd 1 (Fin.castAdd k a) := Fin.ext rfl
        rw [hcast, Fin.append_left, Fin.append_left]
      · rw [Fin.append_right]
        refine Fin.lastCases ?_ (fun b' => ?_) b
        · have hcast : Fin.cast (Nat.add_assoc n k 1).symm (Fin.natAdd n (Fin.last k)) =
              Fin.natAdd (n + k) (0 : Fin 1) := Fin.ext (by simp)
          rw [hcast, Fin.append_right]
        · have hcast : Fin.cast (Nat.add_assoc n k 1).symm (Fin.natAdd n b'.castSucc) =
              Fin.castAdd 1 (Fin.natAdd n b') := Fin.ext (by simp)
          rw [hcast, Fin.append_left, Fin.append_right]
    rcases proj_last_qubit_zero_stabilizer hχ' with hw0 | ⟨φ₁, hφ₁, hw_eq, hw_le⟩
    · left
      change w = 0 at hw0
      ext x; rw [hw_eval x, hw0]; rfl
    · let u : Qubits n := WithLp.toLp 2 fun x =>
        φ₁.vec.ofLp (Fin.append x (fun _ : Fin k => false))
      change w = (‖w‖ : ℂ) • φ₁.vec at hw_eq
      change ‖w‖ ≤ 1 at hw_le
      have hv_smul : v = (‖w‖ : ℂ) • u := by
        ext x
        rw [hw_eval x]
        exact congrArg (fun z : Qubits (n + k) => z.ofLp (Fin.append x (fun _ => false))) hw_eq
      rcases ih hφ₁ with hu0 | ⟨φ₂, hφ₂, hu_eq, hu_le⟩
      · left
        change u = 0 at hu0
        rw [hv_smul, hu0, smul_zero]
      · right
        change u = (‖u‖ : ℂ) • φ₂.vec at hu_eq
        change ‖u‖ ≤ 1 at hu_le
        have hv_eq : v = ((‖w‖ * ‖u‖ : ℝ) : ℂ) • φ₂.vec := by
          conv_lhs => rw [hv_smul, hu_eq]
          rw [smul_smul, Complex.ofReal_mul]
        have hv_norm : ‖v‖ = ‖w‖ * ‖u‖ := by
          rw [hv_eq, norm_smul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (norm_nonneg w) (norm_nonneg u)), φ₂.norm_eq_one, mul_one]
        refine ⟨φ₂, hφ₂, by rw [hv_norm]; exact hv_eq, ?_⟩
        rw [hv_norm]
        nlinarith [norm_nonneg w, norm_nonneg u]

/-! ### Robustness of magic and log robustness of magic (Appendix B, `main.tex:847-853`) -/

/-- A finite real linear decomposition `ρ = ∑ i, q_i |s_i⟩⟨s_i|` into pure stabilizer state
projectors. -/
def IsStabProjDecomp {n : ℕ} (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (k : ℕ) (q : Fin k → ℝ) (s : Fin k → PureState n) : Prop :=
  (∀ i : Fin k, IsStabilizerState (s i)) ∧
    ρ = ∑ i : Fin k, (q i : ℂ) • pureState (s i).vec

/-- **Robustness of magic** `R(|ψ⟩)` of an `n`-qubit pure state (Appendix B, `main.tex:850`):
the minimum `ℓ₁`-norm `∑ |q_i|` over real stabilizer-projector decompositions of `|ψ⟩⟨ψ|`. -/
noncomputable def robustnessOfMagic {n : ℕ} (ψ : PureState n) : ℝ :=
  sInf { r : ℝ | ∃ (k : ℕ) (q : Fin k → ℝ) (s : Fin k → PureState n),
    IsStabProjDecomp (pureState ψ.vec) k q s ∧ r = ∑ i : Fin k, |q i| }

/-- **Log robustness of magic** `log_2 R(|ψ⟩)` (Appendix B, `main.tex:847-853`). -/
noncomputable def logRobustnessOfMagic {n : ℕ} (ψ : PureState n) : ℝ :=
  Real.logb 2 (robustnessOfMagic ψ)

/-! ### Combinators for `IsStabProjDecomp` and Pauli spanning -/

private theorem isStabProjDecomp_smul_real {n : ℕ} {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    {k : ℕ} {q : Fin k → ℝ} {s : Fin k → PureState n} (h : IsStabProjDecomp ρ k q s) (c : ℝ) :
    IsStabProjDecomp ((c : ℂ) • ρ) k (fun i => c * q i) s := by
  refine ⟨h.1, ?_⟩
  rw [h.2, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, Complex.ofReal_mul]

private theorem isStabProjDecomp_add {n : ℕ} {ρ₁ ρ₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    {k₁ k₂ : ℕ} {q₁ : Fin k₁ → ℝ} {s₁ : Fin k₁ → PureState n}
    {q₂ : Fin k₂ → ℝ} {s₂ : Fin k₂ → PureState n}
    (h₁ : IsStabProjDecomp ρ₁ k₁ q₁ s₁) (h₂ : IsStabProjDecomp ρ₂ k₂ q₂ s₂) :
    IsStabProjDecomp (ρ₁ + ρ₂) (k₁ + k₂) (Fin.append q₁ q₂) (Fin.append s₁ s₂) := by
  refine ⟨fun i => Fin.addCases (fun a => by simpa using h₁.1 a)
    (fun b => by simpa using h₂.1 b) i, ?_⟩
  rw [h₁.2, h₂.2, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => by simp
  · refine Finset.sum_congr rfl fun j _ => by simp

private theorem exists_isStabProjDecomp_sum {n : ℕ} {ι : Type*} (t : Finset ι)
    (M : ι → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (h : ∀ a ∈ t, ∃ k q s, IsStabProjDecomp (M a) k q s) :
    ∃ k q s, IsStabProjDecomp (∑ a ∈ t, M a) k q s := by
  classical
  induction t using Finset.induction with
  | empty =>
    refine ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, ?_⟩
    simp
  | insert a t ha ih =>
    rcases h a (Finset.mem_insert_self a t) with ⟨k₁, q₁, s₁, h₁⟩
    rcases ih (fun b hb => h b (Finset.mem_insert_of_mem hb)) with ⟨k₂, q₂, s₂, h₂⟩
    refine ⟨k₁ + k₂, Fin.append q₁ q₂, Fin.append s₁ s₂, ?_⟩
    rw [Finset.sum_insert ha]
    exact isStabProjDecomp_add h₁ h₂

private theorem isStabProjDecomp_tensor {n m : ℕ}
    {ρ₁ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    {ρ₂ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ}
    {k₁ k₂ : ℕ} {q₁ : Fin k₁ → ℝ} {s₁ : Fin k₁ → PureState n}
    {q₂ : Fin k₂ → ℝ} {s₂ : Fin k₂ → PureState m}
    (h₁ : IsStabProjDecomp ρ₁ k₁ q₁ s₁) (h₂ : IsStabProjDecomp ρ₂ k₂ q₂ s₂) :
    IsStabProjDecomp (tensorMat ρ₁ ρ₂) (k₁ * k₂)
      (fun idx => q₁ (finProdFinEquiv.symm idx).1 * q₂ (finProdFinEquiv.symm idx).2)
      (fun idx => tensorState (s₁ (finProdFinEquiv.symm idx).1)
        (s₂ (finProdFinEquiv.symm idx).2)) := by
  refine ⟨fun idx => isStabilizerState_tensorState (h₁.1 _) (h₂.1 _), ?_⟩
  rw [h₁.2, h₂.2]
  have hsum : tensorMat (∑ i : Fin k₁, (q₁ i : ℂ) • pureState (s₁ i).vec)
      (∑ j : Fin k₂, (q₂ j : ℂ) • pureState (s₂ j).vec) =
      ∑ i : Fin k₁, ∑ j : Fin k₂,
        (((q₁ i * q₂ j : ℝ) : ℂ) • pureState (tensorState (s₁ i) (s₂ j)).vec) := by
    ext y x
    rw [tensorMat_apply, Matrix.sum_apply, Matrix.sum_apply, Matrix.sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul, tensorState_vec, pureState_tensorVec,
      tensorMat_apply, Complex.ofReal_mul]
    ring
  rw [hsum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv finProdFinEquiv _ _ fun p => by simp

private theorem exists_hermPauli_fin1_stab_decomp (a b : Fin 1 → Bool) :
    ∃ k q s, IsStabProjDecomp (hermPauli a b) k q s := by
  have hpauli_expand : ∀ χ : PureState 1,
      pureState χ.vec = ((2 : ℂ)⁻¹) •
        (hermPauli (fun _ => false) (fun _ => false) +
          (pauliExpect χ (fun _ => false) (fun _ => true) : ℂ) •
            hermPauli (fun _ => false) (fun _ => true) +
          (pauliExpect χ (fun _ => true) (fun _ => false) : ℂ) •
            hermPauli (fun _ => true) (fun _ => false) +
          (pauliExpect χ (fun _ => true) (fun _ => true) : ℂ) •
            hermPauli (fun _ => true) (fun _ => true)) := by
    intro χ
    conv_lhs => rw [matrix_eq_pauli_expansion (pureState χ.vec)]
    have hsum1 : ∀ f : (Fin 1 → Bool) → Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ,
        ∑ u : Fin 1 → Bool, f u = f (fun _ => false) + f (fun _ => true) := fun f => by
      rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) f (fun b => f (fun _ => b)) fun u => by
        congr 1; funext i; rw [Fin.eq_zero i]; rfl]
      rw [Fintype.sum_bool, add_comm]
    have h00 : pauliExpect χ (fun _ => false) (fun _ => false) = 1 := pauliExpect_zero_zero χ
    simp only [pow_one, hsum1, trace_pureState_mul_hermPauli_eq_ofReal, h00,
      Complex.ofReal_one, one_smul, add_assoc]
  have h0 := hpauli_expand (zeroState 1)
  rw [pauliExpect_zero1.1, pauliExpect_zero1.2.1, pauliExpect_zero1.2.2] at h0
  simp only [Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul, add_zero] at h0
  have h1 := hpauli_expand one1State
  rw [pauliExpect_one1State.1, pauliExpect_one1State.2.1, pauliExpect_one1State.2.2] at h1
  simp only [Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero, zero_smul, add_zero] at h1
  have hp := hpauli_expand plusState
  rw [pauliExpect_plusState.1, pauliExpect_plusState.2.1, pauliExpect_plusState.2.2] at hp
  simp only [Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul, add_zero] at hp
  have hpi := hpauli_expand plusI1State
  rw [pauliExpect_plusI1State.1, pauliExpect_plusI1State.2.1, pauliExpect_plusI1State.2.2] at hpi
  simp only [Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul, add_zero] at hpi
  set I1 := hermPauli (fun _ : Fin 1 => false) (fun _ => false)
  set Z1 := hermPauli (fun _ : Fin 1 => false) (fun _ => true)
  set X1 := hermPauli (fun _ : Fin 1 => true) (fun _ => false)
  set Y1 := hermPauli (fun _ : Fin 1 => true) (fun _ => true)
  have hI : I1 = pureState (zeroState 1).vec + pureState one1State.vec := by
    rw [h0, h1, ← smul_add]
    have : I1 + Z1 + (I1 + (-1 : ℂ) • Z1) = (2 : ℂ) • I1 := by
      ext y x; simp [Matrix.add_apply, Matrix.smul_apply]; ring
    rw [this, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  have hZ : Z1 = pureState (zeroState 1).vec + (-1 : ℂ) • pureState one1State.vec := by
    rw [h0, h1, smul_comm (-1 : ℂ), ← smul_add]
    have : I1 + Z1 + (-1 : ℂ) • (I1 + (-1 : ℂ) • Z1) = (2 : ℂ) • Z1 := by
      ext y x; simp [Matrix.add_apply, Matrix.smul_apply]; ring
    rw [this, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  have hX : X1 = (2 : ℂ) • pureState plusState.vec + (-1 : ℂ) • pureState (zeroState 1).vec +
      (-1 : ℂ) • pureState one1State.vec := by
    rw [hp, smul_smul, mul_inv_cancel₀ (by norm_num), one_smul, hI]
    ext y x; simp [Matrix.add_apply]; ring
  have hY : Y1 = (2 : ℂ) • pureState plusI1State.vec + (-1 : ℂ) • pureState (zeroState 1).vec +
      (-1 : ℂ) • pureState one1State.vec := by
    rw [hpi, smul_smul, mul_inv_cancel₀ (by norm_num), one_smul, hI]
    ext y x; simp [Matrix.add_apply]; ring
  have hsingle : ∀ (χ : PureState 1), IsStabilizerState χ →
      IsStabProjDecomp (pureState χ.vec) 1 (fun _ => 1) (fun _ => χ) := fun χ hχ =>
    ⟨fun _ => hχ, by simp⟩
  have h0d := hsingle (zeroState 1) (isStabilizerState_zeroState 1)
  have h1d := hsingle one1State isStabilizerState_one1State
  have hpd := hsingle plusState isStabilizerState_plusState
  have hpid := hsingle plusI1State isStabilizerState_plusI1State
  have ha_eq : a = fun _ => a 0 := funext fun i => by rw [Fin.eq_zero i]
  have hb_eq : b = fun _ => b 0 := funext fun i => by rw [Fin.eq_zero i]
  rw [ha_eq, hb_eq]
  cases a 0 <;> cases b 0
  · exact ⟨_, _, _, hI ▸ isStabProjDecomp_add h0d h1d⟩
  · exact ⟨_, _, _, hZ ▸ isStabProjDecomp_add h0d
      (by simpa using isStabProjDecomp_smul_real h1d (-1))⟩
  · exact ⟨_, _, _, hX ▸ isStabProjDecomp_add
      (isStabProjDecomp_add (by simpa using isStabProjDecomp_smul_real hpd 2)
        (by simpa using isStabProjDecomp_smul_real h0d (-1)))
      (by simpa using isStabProjDecomp_smul_real h1d (-1))⟩
  · exact ⟨_, _, _, hY ▸ isStabProjDecomp_add
      (isStabProjDecomp_add (by simpa using isStabProjDecomp_smul_real hpid 2)
        (by simpa using isStabProjDecomp_smul_real h0d (-1)))
      (by simpa using isStabProjDecomp_smul_real h1d (-1))⟩

/-- Every `n`-qubit Hermitian Pauli string admits a real stabilizer-projector decomposition. -/
theorem exists_hermPauli_stab_decomp :
    ∀ {n : ℕ} (a b : Fin n → Bool), ∃ k q s, IsStabProjDecomp (hermPauli a b) k q s := by
  intro n
  induction n with
  | zero =>
    intro a b
    have ha : a = 0 := funext fun i => i.elim0
    have hb : b = 0 := funext fun i => i.elim0
    subst ha; subst hb
    refine ⟨1, fun _ => 1, fun _ => zeroState 0, fun _ => isStabilizerState_zeroState 0, ?_⟩
    simp only [Fin.sum_univ_one, Complex.ofReal_one, one_smul, hermPauli_zero_zero]
    ext y x
    have hy : y = (fun _ => false) := funext fun i => i.elim0
    have hx : x = (fun _ => false) := funext fun i => i.elim0
    subst hy; subst hx
    simp [pureState_apply, zeroState_vec, ket_apply]
  | succ n ih =>
    intro a b
    rcases ih (fstBits a) (fstBits b) with ⟨k₁, q₁, s₁, h₁⟩
    rcases exists_hermPauli_fin1_stab_decomp (sndBits a) (sndBits b) with ⟨k₂, q₂, s₂, h₂⟩
    have happ : hermPauli a b =
        tensorMat (hermPauli (fstBits a) (fstBits b)) (hermPauli (sndBits a) (sndBits b)) := by
      conv_lhs => rw [← append_fstBits_sndBits a, ← append_fstBits_sndBits b]
      exact hermPauli_append _ _ _ _
    have ht := isStabProjDecomp_tensor h₁ h₂
    rw [← happ] at ht
    exact ⟨_, _, _, ht⟩

/-- Every `n`-qubit pure state projector `|ψ⟩⟨ψ|` admits a finite real stabilizer-projector
decomposition. -/
theorem exists_pureState_stab_decomp {n : ℕ} (ψ : PureState n) :
    ∃ k q s, IsStabProjDecomp (pureState ψ.vec) k q s := by
  have hexp : pureState ψ.vec =
      ∑ p : (Fin n → Bool) × (Fin n → Bool),
        ((((2 ^ n : ℝ)⁻¹ * pauliExpect ψ p.1 p.2) : ℝ) : ℂ) • hermPauli p.1 p.2 := by
    conv_lhs => rw [matrix_eq_pauli_expansion (pureState ψ.vec)]
    rw [← Fintype.sum_prod_type', Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [trace_pureState_mul_hermPauli_eq_ofReal, smul_smul]
    congr 1; push_cast; rfl
  rw [hexp]
  refine exists_isStabProjDecomp_sum Finset.univ _ fun p _ => ?_
  rcases exists_hermPauli_stab_decomp p.1 p.2 with ⟨k, q, s, h⟩
  exact ⟨k, _, s, isStabProjDecomp_smul_real h ((2 ^ n : ℝ)⁻¹ * pauliExpect ψ p.1 p.2)⟩

/-! ### Lower bound, attainment, faithfulness, invariance, and submultiplicativity -/

theorem one_le_sum_abs_of_isStabProjDecomp {n : ℕ} {ψ : PureState n}
    {k : ℕ} {q : Fin k → ℝ} {s : Fin k → PureState n}
    (h : IsStabProjDecomp (pureState ψ.vec) k q s) :
    1 ≤ ∑ i : Fin k, |q i| := by
  have htr : (pureState ψ.vec).trace = ∑ i : Fin k, (q i : ℂ) := by
    rw [h.2, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.trace_smul, smul_eq_mul, trace_pureState, (s i).norm_eq_one]
    simp
  rw [trace_pureState, ψ.norm_eq_one, one_pow, Complex.ofReal_one, ← Complex.ofReal_sum] at htr
  have hre : (1 : ℝ) = ∑ i : Fin k, q i := by
    have := congrArg Complex.re htr; simpa using this
  calc (1 : ℝ) = ∑ i : Fin k, q i := hre
    _ ≤ ∑ i : Fin k, |q i| := Finset.sum_le_sum fun i _ => le_abs_self (q i)

theorem robustnessOfMagic_le_of_decomp {n : ℕ} {ψ : PureState n}
    {k : ℕ} {q : Fin k → ℝ} {s : Fin k → PureState n}
    (h : IsStabProjDecomp (pureState ψ.vec) k q s) :
    robustnessOfMagic ψ ≤ ∑ i : Fin k, |q i| := by
  refine csInf_le ⟨1, ?_⟩ ⟨k, q, s, h, rfl⟩
  rintro r ⟨k', q', s', h', rfl⟩
  exact one_le_sum_abs_of_isStabProjDecomp h'

theorem one_le_robustnessOfMagic {n : ℕ} (ψ : PureState n) :
    1 ≤ robustnessOfMagic ψ := by
  rcases exists_pureState_stab_decomp ψ with ⟨k, q, s, h⟩
  refine le_csInf ⟨∑ i, |q i|, k, q, s, h, rfl⟩ ?_
  rintro r ⟨k', q', s', h', rfl⟩
  exact one_le_sum_abs_of_isStabProjDecomp h'

theorem robustnessOfMagic_pos {n : ℕ} (ψ : PureState n) :
    0 < robustnessOfMagic ψ :=
  lt_of_lt_of_le zero_lt_one (one_le_robustnessOfMagic ψ)

theorem logRobustnessOfMagic_nonneg {n : ℕ} (ψ : PureState n) :
    0 ≤ logRobustnessOfMagic ψ :=
  Real.logb_nonneg (by norm_num) (one_le_robustnessOfMagic ψ)

/-- The infimum defining `robustnessOfMagic ψ` is attained by a finite stabilizer-projector
decomposition. -/
theorem exists_robustnessOfMagic_min {n : ℕ} (ψ : PureState n) :
    ∃ (k : ℕ) (q : Fin k → ℝ) (s : Fin k → PureState n),
      IsStabProjDecomp (pureState ψ.vec) k q s ∧
        robustnessOfMagic ψ = ∑ i : Fin k, |q i| := by
  classical
  let Pset : Set (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
    { ρ | ∃ χ : PureState n, IsStabilizerState χ ∧ ρ = pureState χ.vec }
  have hPfin : Pset.Finite := finite_stabilizerProjectors n
  let S : Finset (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := hPfin.toFinset
  let rep : S → PureState n := fun σ => ((hPfin.mem_toFinset).mp σ.2).choose
  have hrep_stab : ∀ σ : S, IsStabilizerState (rep σ) :=
    fun σ => ((hPfin.mem_toFinset).mp σ.2).choose_spec.1
  have hrep_eq : ∀ σ : S, pureState (rep σ).vec = σ.1 :=
    fun σ => ((hPfin.mem_toFinset).mp σ.2).choose_spec.2.symm
  -- Collapse any `IsStabProjDecomp` to a coefficient vector on `S` without increasing `ℓ₁`-norm.
  have hcollapse : ∀ {k : ℕ} {q : Fin k → ℝ} {s : Fin k → PureState n},
      IsStabProjDecomp (pureState ψ.vec) k q s →
      ∃ c : S → ℝ, (∑ σ : S, (c σ : ℂ) • σ.1 = pureState ψ.vec) ∧
        ∑ σ : S, |c σ| ≤ ∑ i : Fin k, |q i| := by
    intro k q s h
    let f : Fin k → S := fun i =>
      ⟨pureState (s i).vec, (hPfin.mem_toFinset).mpr ⟨s i, h.1 i, rfl⟩⟩
    let c : S → ℝ := fun σ => ∑ i ∈ Finset.univ.filter (fun i => f i = σ), q i
    refine ⟨c, ?_, ?_⟩
    · have hsum : ∑ σ : S, (c σ : ℂ) • σ.1 =
          ∑ σ : S, ∑ i ∈ Finset.univ.filter (fun i => f i = σ),
            (q i : ℂ) • pureState (s i).vec := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        simp only [c, Complex.ofReal_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hfi : pureState (s i).vec = σ.1 := congrArg Subtype.val (Finset.mem_filter.mp hi).2
        rw [hfi]
      rw [hsum, Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
      exact h.2.symm
    · calc ∑ σ : S, |c σ|
          ≤ ∑ σ : S, ∑ i ∈ Finset.univ.filter (fun i => f i = σ), |q i| :=
            Finset.sum_le_sum fun σ _ => Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin k, |q i| :=
            Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  -- Lift any coefficient vector on `S` to an `IsStabProjDecomp`.
  have hlift : ∀ c : S → ℝ, (∑ σ : S, (c σ : ℂ) • σ.1 = pureState ψ.vec) →
      ∃ (k : ℕ) (q : Fin k → ℝ) (s : Fin k → PureState n),
        IsStabProjDecomp (pureState ψ.vec) k q s ∧ ∑ i : Fin k, |q i| = ∑ σ : S, |c σ| := by
    intro c hc
    let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
    refine ⟨Fintype.card S, fun i => c (e.symm i), fun i => rep (e.symm i),
      ⟨fun i => hrep_stab _, ?_⟩, ?_⟩
    · rw [← hc]
      exact (Fintype.sum_equiv e (fun σ : S => (c σ : ℂ) • σ.1)
        (fun i => (c (e.symm i) : ℂ) • pureState (rep (e.symm i)).vec)
        fun σ => by simp [hrep_eq σ])
    · exact (Fintype.sum_equiv e (fun σ => |c σ|) (fun i => |c (e.symm i)|)
        fun σ => by simp).symm
  -- Minimize `∑ |c σ|` over a compact closed bounded slice of `S → ℝ`.
  rcases exists_pureState_stab_decomp ψ with ⟨k₀, q₀, s₀, h₀⟩
  rcases hcollapse h₀ with ⟨c₀, hc₀_eq, _⟩
  let r₀ : ℝ := ∑ σ : S, |c₀ σ|
  let K : Set (S → ℝ) :=
    { c | (∑ σ : S, (c σ : ℂ) • σ.1 = pureState ψ.vec) ∧ ∑ σ : S, |c σ| ≤ r₀ }
  have hK_ne : K.Nonempty := ⟨c₀, hc₀_eq, le_rfl⟩
  have hcont_mat : Continuous (fun c : S → ℝ => ∑ σ : S, (c σ : ℂ) • σ.1) := by
    fun_prop
  have hcont_l1 : Continuous (fun c : S → ℝ => ∑ σ : S, |c σ|) := by
    fun_prop
  have hK_closed : IsClosed K :=
    (isClosed_eq hcont_mat continuous_const).inter (isClosed_le hcont_l1 continuous_const)
  have hK_sub : K ⊆ Metric.closedBall (0 : S → ℝ) r₀ := by
    intro c hc
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
    intro σ
    rw [Real.norm_eq_abs]
    calc |c σ| ≤ ∑ τ : S, |c τ| :=
          Finset.single_le_sum (f := fun τ : S => |c τ|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ σ)
      _ ≤ r₀ := hc.2
  have hK_compact : IsCompact K := (isCompact_closedBall (0 : S → ℝ) r₀).of_isClosed_subset
    hK_closed hK_sub
  rcases hK_compact.exists_isMinOn hK_ne hcont_l1.continuousOn with ⟨cstar, hcstarK, hmin⟩
  rcases hlift cstar hcstarK.1 with ⟨k, q, s, hdecomp, hl1⟩
  refine ⟨k, q, s, hdecomp, le_antisymm (robustnessOfMagic_le_of_decomp hdecomp) ?_⟩
  rw [hl1]
  refine le_csInf ⟨∑ i, |q i|, k, q, s, hdecomp, rfl⟩ ?_
  rintro r ⟨k', q', s', h', rfl⟩
  rcases hcollapse h' with ⟨c', hc'_eq, hc'_le⟩
  by_cases hcr : ∑ σ : S, |c' σ| ≤ r₀
  · exact le_trans (hmin ⟨hc'_eq, hcr⟩) hc'_le
  · linarith [hcstarK.2]

/-- **Faithfulness of robustness of magic**: `R(|ψ⟩) = 1 ↔ |ψ⟩ ∈ Stab_n`. -/
theorem robustnessOfMagic_eq_one_iff {n : ℕ} (ψ : PureState n) :
    robustnessOfMagic ψ = 1 ↔ IsStabilizerState ψ := by
  constructor
  · intro h1
    rcases exists_robustnessOfMagic_min ψ with ⟨k, q, s, hdecomp, hmin⟩
    have hsum_abs : ∑ i : Fin k, |q i| = 1 := by linarith
    have htr : (pureState ψ.vec).trace = ∑ i : Fin k, (q i : ℂ) := by
      rw [hdecomp.2, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.trace_smul, smul_eq_mul, trace_pureState, (s i).norm_eq_one]; simp
    rw [trace_pureState, ψ.norm_eq_one, one_pow, Complex.ofReal_one, ← Complex.ofReal_sum] at htr
    have hsum_q : ∑ i : Fin k, q i = 1 := by
      have := congrArg Complex.re htr; simpa using this.symm
    have hq_nn : ∀ i : Fin k, 0 ≤ q i := by
      have hdiff0 : ∑ i : Fin k, (|q i| - q i) = 0 := by
        rw [Finset.sum_sub_distrib, hsum_abs, hsum_q, sub_self]
      intro i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        sub_nonneg.mpr (le_abs_self (q j))).mp hdiff0 i (Finset.mem_univ i)
      have habs : |q i| = q i := sub_eq_zero.mp hi
      linarith [abs_nonneg (q i)]
    -- Compute `1 = Tr(|ψ⟩⟨ψ|²) = ∑ q_i ‖⟨ψ|s_i⟩‖²`.
    have hoverlap : ∀ φ : PureState n,
        (pureState ψ.vec * pureState φ.vec).trace =
          ((‖@inner ℂ _ _ φ.vec ψ.vec‖ ^ 2 : ℝ) : ℂ) := by
      intro φ
      have h1' : (pureState ψ.vec * pureState φ.vec).trace =
          (@inner ℂ _ _ ψ.vec φ.vec) * (@inner ℂ _ _ φ.vec ψ.vec) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply,
          EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, Finset.sum_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [h1', mul_comm, ← inner_conj_symm ψ.vec φ.vec, Complex.mul_conj', Complex.ofReal_pow]
    have htr2 : (pureState ψ.vec * pureState ψ.vec).trace =
        ∑ i : Fin k, (q i : ℂ) * (pureState ψ.vec * pureState (s i).vec).trace := by
      conv_lhs => arg 1; arg 2; rw [hdecomp.2]
      rw [Finset.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have htr_lhs : (pureState ψ.vec * pureState ψ.vec).trace = 1 := by
      rw [hoverlap ψ, inner_self_eq_norm_sq_to_K, ψ.norm_eq_one]
      norm_num
    rw [htr_lhs] at htr2
    simp_rw [hoverlap, ← Complex.ofReal_mul, ← Complex.ofReal_sum] at htr2
    have hre2 : (1 : ℝ) = ∑ i : Fin k, q i * ‖@inner ℂ _ _ (s i).vec ψ.vec‖ ^ 2 := by
      exact_mod_cast htr2
    have hcs : ∀ i : Fin k, ‖@inner ℂ _ _ (s i).vec ψ.vec‖ ^ 2 ≤ 1 := fun i => by
      have hle : ‖@inner ℂ _ _ (s i).vec ψ.vec‖ ≤ 1 := by
        calc ‖@inner ℂ _ _ (s i).vec ψ.vec‖ ≤ ‖(s i).vec‖ * ‖ψ.vec‖ := norm_inner_le_norm _ _
          _ = 1 := by rw [(s i).norm_eq_one, ψ.norm_eq_one, mul_one]
      nlinarith [norm_nonneg (@inner ℂ _ _ (s i).vec ψ.vec)]
    have hdiff2 : ∑ i : Fin k, q i * (1 - ‖@inner ℂ _ _ (s i).vec ψ.vec‖ ^ 2) = 0 := by
      have : ∑ i : Fin k, q i * (1 - ‖@inner ℂ _ _ (s i).vec ψ.vec‖ ^ 2) =
          (∑ i : Fin k, q i) - ∑ i : Fin k, q i * ‖@inner ℂ _ _ (s i).vec ψ.vec‖ ^ 2 := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, hsum_q, ← hre2, sub_self]
    obtain ⟨i₀, hi₀pos⟩ : ∃ i₀ : Fin k, 0 < q i₀ := by
      by_contra hall; push Not at hall
      have h0 : ∑ i : Fin k, q i ≤ 0 := Finset.sum_nonpos fun i _ => hall i
      linarith
    have hzero_i₀ := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (hq_nn i) (sub_nonneg.mpr (hcs i))).mp hdiff2 i₀ (Finset.mem_univ i₀)
    have hinner_sq : ‖@inner ℂ _ _ (s i₀).vec ψ.vec‖ ^ 2 = 1 := by
      have := (mul_eq_zero.mp hzero_i₀).resolve_left (ne_of_gt hi₀pos)
      linarith
    set c : ℂ := @inner ℂ _ _ (s i₀).vec ψ.vec
    have hc : ‖c‖ = 1 := by nlinarith [norm_nonneg c]
    have hsub0 : ‖ψ.vec - c • (s i₀).vec‖ ^ 2 = 0 := by
      rw [norm_sub_sq (𝕜 := ℂ), ψ.norm_eq_one, norm_smul, hc, (s i₀).norm_eq_one,
        inner_smul_right, ← inner_conj_symm ψ.vec (s i₀).vec]
      change 1 ^ 2 - 2 * RCLike.re (c * starRingEnd ℂ c) + (1 * 1) ^ 2 = 0
      rw [Complex.mul_conj']
      simp [hc]; norm_num
    have hvec_eq : ψ.vec = c • (s i₀).vec :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub0))
    have hψ_eq : ψ = smulPhase c hc (s i₀) := by
      ext x; rw [smulPhase_vec]; exact congrArg (fun v => v.ofLp x) hvec_eq
    rw [hψ_eq]
    exact isStabilizerState_smulPhase hc (hdecomp.1 i₀)
  · intro hψ
    refine le_antisymm ?_ (one_le_robustnessOfMagic ψ)
    have hdecomp : IsStabProjDecomp (pureState ψ.vec) 1 (fun _ => 1) (fun _ => ψ) :=
      ⟨fun _ => hψ, by simp⟩
    have hle := robustnessOfMagic_le_of_decomp hdecomp
    simpa using hle

theorem logRobustnessOfMagic_eq_zero_iff {n : ℕ} (ψ : PureState n) :
    logRobustnessOfMagic ψ = 0 ↔ IsStabilizerState ψ := by
  rw [logRobustnessOfMagic, Real.logb_eq_zero]
  have hpos := robustnessOfMagic_pos ψ
  have h1 := one_le_robustnessOfMagic ψ
  constructor
  · intro h
    rcases h with h | h | h | h | h | h <;> try norm_num at h
    · linarith
    · exact (robustnessOfMagic_eq_one_iff ψ).mp h
    · linarith
  · intro hψ
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((robustnessOfMagic_eq_one_iff ψ).mpr hψ)))))

theorem robustnessOfMagic_eq_of_pureState_eq {n : ℕ} {ψ φ : PureState n}
    (h : pureState ψ.vec = pureState φ.vec) :
    robustnessOfMagic ψ = robustnessOfMagic φ := by
  simp only [robustnessOfMagic, h]

theorem pureState_actGate {n : ℕ} (U : Gate n) (ψ : PureState n) :
    pureState (actGate U ψ).vec = U.1 * pureState ψ.vec * U.1ᴴ := by
  ext y x
  simp only [pureState_apply, actGate_vec, unitaryEquiv_apply, Matrix.mul_apply,
    conjTranspose_apply, mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, star_sum, star_mul']
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

theorem robustnessOfMagic_actGate_clifford {n : ℕ} {C : Gate n} (hC : C ∈ CliffordGroup n)
    (ψ : PureState n) :
    robustnessOfMagic (actGate C ψ) = robustnessOfMagic ψ := by
  have hle : ∀ {D : Gate n}, D ∈ CliffordGroup n → ∀ χ : PureState n,
      robustnessOfMagic (actGate D χ) ≤ robustnessOfMagic χ := by
    intro D hD χ
    rcases exists_robustnessOfMagic_min χ with ⟨k, q, s, hdecomp, hmin⟩
    rw [hmin]
    refine robustnessOfMagic_le_of_decomp (k := k) (q := q) (s := fun i => actGate D (s i))
      ⟨fun i => isStabilizerState_actGate_clifford hD (hdecomp.1 i), ?_⟩
    rw [pureState_actGate, hdecomp.2, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, pureState_actGate]
  refine le_antisymm (hle hC ψ) ?_
  have hback := hle (inv_mem hC) (actGate C ψ)
  rwa [← actGate_mul, inv_mul_cancel, actGate_one] at hback

theorem robustnessOfMagic_castState {n m : ℕ} (h : n = m) (ψ : PureState n) :
    robustnessOfMagic (castState h ψ) = robustnessOfMagic ψ := by
  subst h
  have heq : castState rfl ψ = ψ := by ext x; exact castState_apply rfl ψ x
  rw [heq]

theorem robustnessOfMagic_tensor_le {n m : ℕ} (ψ : PureState n) (φ : PureState m) :
    robustnessOfMagic (tensorState ψ φ) ≤ robustnessOfMagic ψ * robustnessOfMagic φ := by
  rcases exists_robustnessOfMagic_min ψ with ⟨k₁, q₁, s₁, h₁, hm₁⟩
  rcases exists_robustnessOfMagic_min φ with ⟨k₂, q₂, s₂, h₂, hm₂⟩
  rw [hm₁, hm₂]
  have ht := isStabProjDecomp_tensor h₁ h₂
  rw [← pureState_tensorVec, ← tensorState_vec] at ht
  refine le_trans (robustnessOfMagic_le_of_decomp ht) ?_
  have hsum : (∑ idx : Fin (k₁ * k₂),
        |q₁ (finProdFinEquiv.symm idx).1 * q₂ (finProdFinEquiv.symm idx).2|) =
      (∑ i : Fin k₁, |q₁ i|) * (∑ j : Fin k₂, |q₂ j|) := by
    rw [Fintype.sum_equiv finProdFinEquiv.symm _
      (fun p : Fin k₁ × Fin k₂ => |q₁ p.1 * q₂ p.2|) (fun _ => rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => abs_mul _ _
  exact le_of_eq hsum

/-- `|0^k⟩`-ancilla invariance of robustness of magic: `R(|ψ⟩ ⊗ |0^k⟩) = R(|ψ⟩)`. -/
theorem robustnessOfMagic_tensor_zero {n k : ℕ} (ψ : PureState n) :
    robustnessOfMagic (tensorState ψ (zeroState k)) = robustnessOfMagic ψ := by
  refine le_antisymm ?_ ?_
  · calc robustnessOfMagic (tensorState ψ (zeroState k))
        ≤ robustnessOfMagic ψ * robustnessOfMagic (zeroState k) :=
          robustnessOfMagic_tensor_le ψ (zeroState k)
      _ = robustnessOfMagic ψ := by
          rw [(robustnessOfMagic_eq_one_iff _).mpr (isStabilizerState_zeroState k), mul_one]
  · rcases exists_robustnessOfMagic_min (tensorState ψ (zeroState k)) with
      ⟨m, q, s, hdecomp, hmin⟩
    rw [hmin]
    classical
    -- Post-select each stabilizer projector `|s_i⟩⟨s_i|` onto `|0^k⟩` on the last `k` qubits.
    let v : Fin m → Qubits n := fun i =>
      WithLp.toLp 2 fun x => (s i).vec.ofLp (Fin.append x (fun _ : Fin k => false))
    have hv_spec : ∀ i : Fin m,
        ∃ (r : ℝ) (φ : PureState n), 0 ≤ r ∧ r ≤ 1 ∧ IsStabilizerState φ ∧
          pureState (v i) = (r : ℂ) • pureState φ.vec := by
      intro i
      rcases proj_zero_ancilla_stabilizer k (hdecomp.1 i) with hv0 | ⟨φ, hφ, hveq, hvle⟩
      · refine ⟨0, zeroState n, le_rfl, zero_le_one, isStabilizerState_zeroState n, ?_⟩
        change pureState (v i) = (0 : ℂ) • pureState (zeroState n).vec
        rw [show v i = 0 from hv0]
        ext y x; simp [pureState_apply]
      · refine ⟨‖v i‖ ^ 2, φ, sq_nonneg _, by nlinarith [norm_nonneg (v i)], hφ, ?_⟩
        have hveq' : v i = (‖v i‖ : ℂ) • φ.vec := hveq
        ext y x
        conv_lhs => rw [hveq']
        simp only [pureState_apply, Matrix.smul_apply, smul_eq_mul, PiLp.smul_apply,
          Complex.star_def, map_mul, Complex.conj_ofReal, Complex.ofReal_pow]
        ring
    let r : Fin m → ℝ := fun i => (hv_spec i).choose
    let φ : Fin m → PureState n := fun i => (hv_spec i).choose_spec.choose
    have hr_nn : ∀ i, 0 ≤ r i := fun i => (hv_spec i).choose_spec.choose_spec.1
    have hr_le : ∀ i, r i ≤ 1 := fun i => (hv_spec i).choose_spec.choose_spec.2.1
    have hφ_stab : ∀ i, IsStabilizerState (φ i) :=
      fun i => (hv_spec i).choose_spec.choose_spec.2.2.1
    have hproj_eq : ∀ i, pureState (v i) = (r i : ℂ) • pureState (φ i).vec :=
      fun i => (hv_spec i).choose_spec.choose_spec.2.2.2
    have hdecomp_ψ : IsStabProjDecomp (pureState ψ.vec) m (fun i => q i * r i) φ := by
      refine ⟨hφ_stab, ?_⟩
      ext y x
      have hmat := congrArg (fun M : Matrix (Fin (n + k) → Bool) (Fin (n + k) → Bool) ℂ =>
        M (Fin.append y (fun _ : Fin k => false)) (Fin.append x (fun _ : Fin k => false)))
        hdecomp.2
      have hlhs : pureState (tensorState ψ (zeroState k)).vec
          (Fin.append y (fun _ => false)) (Fin.append x (fun _ => false)) =
          pureState ψ.vec y x := by
        simp [pureState_apply, tensorState_vec, tensorVec_apply, fstBits_append, sndBits_append,
          zeroState_vec, ket_apply]
      rw [hlhs] at hmat
      rw [hmat, Matrix.sum_apply, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
      have hpi : pureState (s i).vec (Fin.append y (fun _ => false))
          (Fin.append x (fun _ => false)) = pureState (v i) y x := by
        simp only [pureState_apply]; rfl
      rw [hpi, hproj_eq i, Matrix.smul_apply, smul_eq_mul]; ring
    calc robustnessOfMagic ψ ≤ ∑ i : Fin m, |q i * r i| :=
          robustnessOfMagic_le_of_decomp hdecomp_ψ
      _ ≤ ∑ i : Fin m, |q i| := Finset.sum_le_sum fun i _ => by
          rw [abs_mul, abs_of_nonneg (hr_nn i)]
          exact mul_le_of_le_one_right (abs_nonneg _) (hr_le i)

/-! ### `MagicMeasure` instance and amortized log robustness of magic (`main.tex:855-877`) -/

/-- The log robustness of magic `log_2 R(|ψ⟩)` packaged as a `MagicMeasure`. -/
noncomputable def logRoMMagicMeasure : MagicMeasure where
  val := logRobustnessOfMagic
  nonneg := logRobustnessOfMagic_nonneg
  eq_zero_iff := logRobustnessOfMagic_eq_zero_iff
  clifford_mono hC ψ := le_of_eq (by
    simp only [logRobustnessOfMagic, robustnessOfMagic_actGate_clifford hC])

/-- **Amortized log robustness of magic** `R_log^A(U)` (Appendix B, `main.tex:855-859`). -/
noncomputable def amortizedLogRoM {n : ℕ} (U : Gate n) : ℝ :=
  ⨆ m : ℕ, ⨆ φ : PureState (n + m),
    (logRobustnessOfMagic (actGate (tensorGate U (1 : Gate m)) φ) - logRobustnessOfMagic φ)

/-- **Strict amortized log robustness of magic** `R̃_log^A(U)` (Appendix B, `main.tex:860-863`). -/
noncomputable def strictAmortizedLogRoM {n : ℕ} (U : Gate n) : ℝ :=
  ⨆ m : ℕ, ⨆ φ : {φ : PureState (n + m) // IsStabilizerState φ},
    logRobustnessOfMagic (actGate (tensorGate U (1 : Gate m)) φ.1)

private theorem actGate_tensorGate_assoc_rom {n k m : ℕ} (U : Gate n)
    (φ : PureState ((n + k) + m)) :
    actGate (tensorGate (tensorGate U (1 : Gate k)) (1 : Gate m)) φ =
      castState (Nat.add_assoc n k m).symm
        (actGate (tensorGate U (1 : Gate (k + m))) (castState (Nat.add_assoc n k m) φ)) := by
  ext x
  simp only [actGate_vec, unitaryEquiv_apply, castState_apply, mulVec, dotProduct]
  let e : (Fin ((n + k) + m) → Bool) ≃ (Fin (n + (k + m)) → Bool) :=
    Equiv.arrowCongr (finCongr (Nat.add_assoc n k m)) (Equiv.refl Bool)
  refine Fintype.sum_equiv e _ _ fun w => ?_
  have hw : φ.vec.ofLp w = φ.vec.ofLp (e w ∘ Fin.cast (Nat.add_assoc n k m)) :=
    congrArg φ.vec.ofLp (funext fun i => by
      change w i = w (Fin.cast (Nat.add_assoc n k m).symm (Fin.cast (Nat.add_assoc n k m) i))
      congr 1)
  rw [hw]; congr 1
  simp only [tensorGate_coe, tensorMat_apply, OneMemClass.coe_one, Matrix.one_apply]
  have hf1 : fstBits (x ∘ Fin.cast (Nat.add_assoc n k m).symm) = fstBits (fstBits x) :=
    funext fun _ => rfl
  have hf2 : fstBits (e w) = fstBits (fstBits w) :=
    funext fun i => by
      change w (Fin.cast (Nat.add_assoc n k m).symm (Fin.castAdd (k + m) i)) =
        w (Fin.castAdd m (Fin.castAdd k i))
      congr 1
  have hsnd : (sndBits (x ∘ Fin.cast (Nat.add_assoc n k m).symm) = sndBits (e w)) ↔
      (sndBits (fstBits x) = sndBits (fstBits w) ∧ sndBits x = sndBits w) := by
    constructor
    · intro h
      refine ⟨funext fun i => ?_, funext fun i => ?_⟩
      · have hi := congrFun h (Fin.castAdd m i)
        simp only [sndBits_apply, fstBits_apply, Function.comp_apply, e, Equiv.arrowCongr_apply,
          Equiv.refl_apply, finCongr_symm, finCongr_apply] at hi ⊢
        convert hi using 2 <;> exact Fin.ext (by simp)
      · have hi := congrFun h (Fin.natAdd k i)
        simp only [sndBits_apply, Function.comp_apply, e, Equiv.arrowCongr_apply,
          Equiv.refl_apply, finCongr_symm, finCongr_apply] at hi ⊢
        convert hi using 2 <;> exact Fin.ext (by simp; omega)
    · rintro ⟨h1, h2⟩
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · have hj := congrFun h1 j
        simp only [sndBits_apply, fstBits_apply, Function.comp_apply, e, Equiv.arrowCongr_apply,
          Equiv.refl_apply, finCongr_symm, finCongr_apply] at hj ⊢
        convert hj using 2 <;> exact Fin.ext (by simp)
      · have hj := congrFun h2 j
        simp only [sndBits_apply, Function.comp_apply, e, Equiv.arrowCongr_apply,
          Equiv.refl_apply, finCongr_symm, finCongr_apply] at hj ⊢
        convert hj using 2 <;> exact Fin.ext (by simp; omega)
  rw [hf1, hf2, if_congr hsnd rfl rfl]
  split_ifs <;> simp_all

/-- For any `m : ℕ` and any `(n + m)`-qubit stabilizer state `|φ⟩`, there is a `2n`-qubit
stabilizer state `|ψ⟩` with the same output robustness of magic under `U ⊗ I`. -/
theorem exists_stabilizer_2n_eq_robustnessOfMagic {n m : ℕ} (U : Gate n)
    {φ : PureState (n + m)} (hφ : IsStabilizerState φ) :
    ∃ ψ : PureState (n + n), IsStabilizerState ψ ∧
      robustnessOfMagic (actGate (tensorGate U (1 : Gate m)) φ) =
        robustnessOfMagic (actGate (tensorGate U (1 : Gate n)) ψ) := by
  have hcast_act : ∀ {a b : ℕ} (h : a = b) (G : Gate a) (χ : PureState a),
      actGate (castGate h G) (castState h χ) = castState h (actGate G χ) := by
    intro a b h G χ; subst h
    have hG : castGate rfl G = G := by
      apply Subtype.ext; ext y x; rw [castGate_coe, castMat_apply]; rfl
    have hχ : ∀ χ₀ : PureState a, castState rfl χ₀ = χ₀ := fun χ₀ => by
      ext x; exact castState_apply rfl χ₀ x
    rw [hG, hχ, hχ]
  rcases le_total n m with hnm | hmn
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hnm
    rcases bipartite_stabilizer_factor n t φ hφ with ⟨V, hV, ψ, hψ, hfac⟩
    refine ⟨ψ, hψ, ?_⟩
    have hcomm : tensorGate (1 : Gate n) V * tensorGate U (1 : Gate (n + t)) =
        tensorGate U (1 : Gate (n + t)) * tensorGate (1 : Gate n) V := by
      rw [tensorGate_mul, tensorGate_mul, one_mul, mul_one, mul_one, one_mul]
    have hstep1 : robustnessOfMagic (actGate (tensorGate U (1 : Gate (n + t))) φ) =
        robustnessOfMagic (actGate (tensorGate U (1 : Gate (n + t)))
          (castState (Nat.add_assoc n n t) (tensorState ψ (zeroState t)))) := by
      rw [← robustnessOfMagic_actGate_clifford
        (tensorGate_mem_cliffordGroup (one_mem _) hV), ← actGate_mul, hcomm, actGate_mul, hfac]
    rw [hstep1]
    have hstep2 := actGate_tensorGate_assoc_rom (n := n) (k := n) (m := t) U
      (tensorState ψ (zeroState t))
    rw [actGate_tensor, actGate_one] at hstep2
    have hinv : actGate (tensorGate U (1 : Gate (n + t)))
        (castState (Nat.add_assoc n n t) (tensorState ψ (zeroState t))) =
        castState (Nat.add_assoc n n t)
          (tensorState (actGate (tensorGate U (1 : Gate n)) ψ) (zeroState t)) := by
      ext x
      have hx := congrArg (fun χ : PureState ((n + n) + t) =>
        χ.vec.ofLp (x ∘ Fin.cast (Nat.add_assoc n n t))) hstep2
      simp only [castState_apply] at hx ⊢
      convert hx.symm using 2
      funext i; simp only [Function.comp_apply]; congr 1
    rw [hinv, robustnessOfMagic_castState, robustnessOfMagic_tensor_zero]
  · obtain ⟨t, hn⟩ := Nat.exists_eq_add_of_le hmn
    have hdim : (n + m) + t = n + n := by omega
    let ψ : PureState (n + n) := castState hdim (tensorState φ (zeroState t))
    have hψ : IsStabilizerState ψ :=
      isStabilizerState_castState hdim
        (isStabilizerState_tensorState hφ (isStabilizerState_zeroState t))
    refine ⟨ψ, hψ, ?_⟩
    have h1 := actGate_tensorGate_assoc_rom (n := n) (k := m) (m := t) U
      (tensorState φ (zeroState t))
    rw [actGate_tensor, actGate_one] at h1
    have hUeq : tensorGate U (1 : Gate n) =
        castGate (congrArg (n + ·) hn.symm) (tensorGate U (1 : Gate (m + t))) := by
      apply Subtype.ext; ext y x
      simp only [tensorGate_coe, castGate_coe, castMat_apply, tensorMat_apply, OneMemClass.coe_one,
        Matrix.one_apply]
      have hf : ∀ u : Fin (n + n) → Bool,
          fstBits (u ∘ Fin.cast (congrArg (n + ·) hn.symm)) = fstBits u :=
        fun _ => funext fun _ => rfl
      have hs : (sndBits (y ∘ Fin.cast (congrArg (n + ·) hn.symm)) =
          sndBits (x ∘ Fin.cast (congrArg (n + ·) hn.symm))) ↔ sndBits y = sndBits x := by
        constructor
        · intro h; funext i
          have hi := congrFun h (Fin.cast hn i)
          simp only [sndBits_apply, Function.comp_apply] at hi ⊢
          convert hi using 2 <;> exact Fin.ext (by simp; omega)
        · intro h; funext i
          have hi := congrFun h (Fin.cast hn.symm i)
          simp only [sndBits_apply, Function.comp_apply] at hi ⊢
          convert hi using 2 <;> exact Fin.ext (by simp; omega)
      rw [hf y, hf x, if_congr hs rfl rfl]
    have hψ' : ψ = castState (congrArg (n + ·) hn.symm)
        (castState (Nat.add_assoc n m t) (tensorState φ (zeroState t))) := by
      ext x; simp only [ψ, castState_apply]
      exact congrArg (tensorState φ (zeroState t)).vec.ofLp (funext fun i => by
        simp only [Function.comp_apply]; congr 1)
    have hact : actGate (tensorGate U (1 : Gate n)) ψ =
        castState hdim (tensorState (actGate (tensorGate U (1 : Gate m)) φ) (zeroState t)) := by
      rw [hUeq, hψ', hcast_act]
      ext x
      have hx := congrArg (fun χ : PureState ((n + m) + t) =>
        χ.vec.ofLp (x ∘ Fin.cast hdim)) h1
      simp only [castState_apply] at hx ⊢
      convert hx.symm using 2
      funext i; simp only [Function.comp_apply]; congr 1
    rw [hact, robustnessOfMagic_castState, robustnessOfMagic_tensor_zero]

/-- For any `n`-qubit unitary `U`, the maximum of `R((U ⊗ I_m) |φ⟩)` over all stabilizer states
`|φ⟩ ∈ Stab_{n+m}` and all `m` is attained at a `2n`-qubit pure stabilizer state `|φ*⟩ ∈ Stab_{2n}`.
-/
theorem exists_max_robustnessOfMagic_stabilizer {n : ℕ} (U : Gate n) :
    ∃ φ : PureState (n + n), IsStabilizerState φ ∧
      ∀ (m : ℕ) (ψ : PureState (n + m)), IsStabilizerState ψ →
        robustnessOfMagic (actGate (tensorGate U (1 : Gate m)) ψ) ≤
          robustnessOfMagic (actGate (tensorGate U (1 : Gate n)) φ) := by
  classical
  let Pset := { ρ : Matrix (Fin (n + n) → Bool) (Fin (n + n) → Bool) ℂ |
    ∃ χ : PureState (n + n), IsStabilizerState χ ∧ ρ = pureState χ.vec }
  have hPfin : Pset.Finite := finite_stabilizerProjectors (n + n)
  let vals : Set ℝ := Set.range fun φ : {φ : PureState (n + n) // IsStabilizerState φ} =>
    robustnessOfMagic (actGate (tensorGate U (1 : Gate n)) φ.1)
  let g : Pset → ℝ := fun ρ =>
    robustnessOfMagic (actGate (tensorGate U (1 : Gate n)) ρ.2.choose)
  have hsub : vals ⊆ Set.range g := by
    rintro y ⟨⟨φ, hφ⟩, rfl⟩
    let ρ : Pset := ⟨pureState φ.vec, ⟨φ, hφ, rfl⟩⟩
    refine ⟨ρ, ?_⟩
    apply robustnessOfMagic_eq_of_pureState_eq
    rw [pureState_actGate, pureState_actGate, ← ρ.2.choose_spec.2]
  have : Finite Pset := hPfin.to_subtype
  have hfin : vals.Finite := (Set.finite_range g).subset hsub
  have hne : hfin.toFinset.Nonempty := by
    rw [Set.Finite.toFinset_nonempty]
    exact ⟨_, ⟨⟨zeroState (n + n), isStabilizerState_zeroState _⟩, rfl⟩⟩
  rcases Finset.exists_max_image hfin.toFinset id hne with ⟨y, hy, hmax⟩
  rw [Set.Finite.mem_toFinset] at hy
  rcases hy with ⟨⟨φ, hφ⟩, rfl⟩
  refine ⟨φ, hφ, fun m ψ hψ => ?_⟩
  rcases exists_stabilizer_2n_eq_robustnessOfMagic U hψ with ⟨ψ', hψ', heq⟩
  rw [heq]
  exact hmax _ ((Set.Finite.mem_toFinset hfin).mpr ⟨⟨ψ', hψ'⟩, rfl⟩)

/-- **Seddon–Campbell unitary channel bound (`main.tex:871-875`)**: for any `n`-qubit unitary `U`,
any `m : ℕ`, and any `(n + m)`-qubit pure state `|ψ⟩`,
`R((U ⊗ I_{2^m}) |ψ⟩) ≤ R(|ψ⟩) * max_{|φ⟩ ∈ Stab_{2n}} R((U ⊗ I_{2^n}) |φ⟩)`. -/
theorem robustnessOfMagic_actGate_tensor_one_le {n m : ℕ} (U : Gate n) (ψ : PureState (n + m))
    {φstar : PureState (n + n)}
    (hmax : ∀ (m' : ℕ) (χ : PureState (n + m')), IsStabilizerState χ →
      robustnessOfMagic (actGate (tensorGate U (1 : Gate m')) χ) ≤
        robustnessOfMagic (actGate (tensorGate U (1 : Gate n)) φstar)) :
    robustnessOfMagic (actGate (tensorGate U (1 : Gate m)) ψ) ≤
      robustnessOfMagic ψ * robustnessOfMagic (actGate (tensorGate U (1 : Gate n)) φstar) := by
  classical
  rcases exists_robustnessOfMagic_min ψ with ⟨k, q, s, hdecomp, hmin⟩
  let G : Gate (n + m) := tensorGate U (1 : Gate m)
  have hsub : ∀ j : Fin k, ∃ (k' : ℕ) (β : Fin k' → ℝ) (t : Fin k' → PureState (n + m)),
      IsStabProjDecomp (pureState (actGate G (s j)).vec) k' β t ∧
        ∑ i : Fin k', |β i| = robustnessOfMagic (actGate G (s j)) := fun j => by
    rcases exists_robustnessOfMagic_min (actGate G (s j)) with ⟨k', β, t, hd, hm⟩
    exact ⟨k', β, t, hd, hm.symm⟩
  -- Build a combined decomposition of `pureState (actGate G ψ).vec` and bound its `ℓ₁`-norm.
  have hcomb : ∀ t : Finset (Fin k),
      ∃ (k' : ℕ) (c : Fin k' → ℝ) (w : Fin k' → PureState (n + m)),
        IsStabProjDecomp (∑ j ∈ t, (q j : ℂ) • pureState (actGate G (s j)).vec) k' c w ∧
          ∑ i : Fin k', |c i| ≤ ∑ j ∈ t, |q j| * robustnessOfMagic (actGate G (s j)) := by
    intro t
    induction t using Finset.induction with
    | empty =>
      refine ⟨0, Fin.elim0, Fin.elim0, ⟨fun i => i.elim0, by simp⟩, by simp⟩
    | insert a t ha ih =>
      rcases hsub a with ⟨k₁, β₁, t₁, hd₁, hβ₁⟩
      rcases ih with ⟨k₂, c₂, w₂, hd₂, hc₂⟩
      have hd₁' := isStabProjDecomp_smul_real hd₁ (q a)
      refine ⟨k₁ + k₂, Fin.append (fun i => q a * β₁ i) c₂, Fin.append t₁ w₂, ?_, ?_⟩
      · rw [Finset.sum_insert ha]
        exact isStabProjDecomp_add hd₁' hd₂
      · rw [Fin.sum_univ_add, Finset.sum_insert ha]
        have h1 : (∑ i : Fin k₁, |Fin.append (fun i => q a * β₁ i) c₂ (Fin.castAdd k₂ i)|) =
            |q a| * robustnessOfMagic (actGate G (s a)) := by
          simp only [Fin.append_left, abs_mul, ← Finset.mul_sum, hβ₁]
        have h2 : (∑ i : Fin k₂, |Fin.append (fun i => q a * β₁ i) c₂ (Fin.natAdd k₁ i)|) =
            ∑ i : Fin k₂, |c₂ i| := by
          simp only [Fin.append_right]
        rw [h1, h2]; linarith
  rcases hcomb Finset.univ with ⟨k', c, w, hdecomp', hnorm'⟩
  have hGψ : pureState (actGate G ψ).vec =
      ∑ j : Fin k, (q j : ℂ) • pureState (actGate G (s j)).vec := by
    rw [pureState_actGate, hdecomp.2, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, pureState_actGate]
  rw [← hGψ] at hdecomp'
  calc robustnessOfMagic (actGate G ψ)
      ≤ ∑ i : Fin k', |c i| := robustnessOfMagic_le_of_decomp hdecomp'
    _ ≤ ∑ j : Fin k, |q j| * robustnessOfMagic (actGate G (s j)) := hnorm'
    _ ≤ ∑ j : Fin k, |q j| * robustnessOfMagic (actGate (tensorGate U (1 : Gate n)) φstar) :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hmax m (s j) (hdecomp.1 j)) (abs_nonneg _)
    _ = (∑ j : Fin k, |q j|) * robustnessOfMagic (actGate (tensorGate U (1 : Gate n)) φstar) := by
        rw [← Finset.sum_mul]
    _ = robustnessOfMagic ψ * robustnessOfMagic (actGate (tensorGate U (1 : Gate n)) φstar) := by
        rw [← hmin]

/-- Strict amortized log robustness of magic reduces to maximizing over `2n`-qubit pure
stabilizer states and is attained at some `|φ*⟩ ∈ Stab_{2n}`. -/
theorem strictAmortizedLogRoM_attained {n : ℕ} (U : Gate n) :
    ∃ φ : PureState (n + n), IsStabilizerState φ ∧
      strictAmortizedLogRoM U =
        logRobustnessOfMagic (actGate (tensorGate U (1 : Gate n)) φ) ∧
      ∀ (m : ℕ) (ψ : PureState (n + m)), IsStabilizerState ψ →
        logRobustnessOfMagic (actGate (tensorGate U (1 : Gate m)) ψ) ≤
          logRobustnessOfMagic (actGate (tensorGate U (1 : Gate n)) φ) := by
  rcases exists_max_robustnessOfMagic_stabilizer U with ⟨φ, hφ, hmax⟩
  have hlog_le : ∀ (m : ℕ) (ψ : PureState (n + m)), IsStabilizerState ψ →
      logRobustnessOfMagic (actGate (tensorGate U (1 : Gate m)) ψ) ≤
        logRobustnessOfMagic (actGate (tensorGate U (1 : Gate n)) φ) := fun m ψ hψ =>
    Real.logb_le_logb_of_le (by norm_num) (robustnessOfMagic_pos _) (hmax m ψ hψ)
  refine ⟨φ, hφ, le_antisymm ?_ ?_, hlog_le⟩
  · refine ciSup_le fun m => ciSup_le fun ψ => hlog_le m ψ.1 ψ.2
  · have hbdd_n : BddAbove (Set.range fun ψ : {ψ : PureState (n + n) // IsStabilizerState ψ} =>
        logRobustnessOfMagic (actGate (tensorGate U (1 : Gate n)) ψ.1)) :=
      ⟨_, by rintro _ ⟨ψ, rfl⟩; exact hlog_le n ψ.1 ψ.2⟩
    have hbdd_out : BddAbove (Set.range fun m : ℕ =>
        ⨆ ψ : {ψ : PureState (n + m) // IsStabilizerState ψ},
          logRobustnessOfMagic (actGate (tensorGate U (1 : Gate m)) ψ.1)) :=
      ⟨_, by rintro _ ⟨m, rfl⟩; exact ciSup_le fun ψ => hlog_le m ψ.1 ψ.2⟩
    exact le_trans (le_ciSup hbdd_n ⟨φ, hφ⟩) (le_ciSup hbdd_out n)

theorem strictAmortizedLogRoM_eq_iSup_2n {n : ℕ} (U : Gate n) :
    strictAmortizedLogRoM U =
      ⨆ φ : {φ : PureState (n + n) // IsStabilizerState φ},
        logRobustnessOfMagic (actGate (tensorGate U (1 : Gate n)) φ.1) := by
  rcases strictAmortizedLogRoM_attained U with ⟨φ, hφ, heq, hmax⟩
  rw [heq]
  have hbdd : BddAbove (Set.range fun ψ : {ψ : PureState (n + n) // IsStabilizerState ψ} =>
      logRobustnessOfMagic (actGate (tensorGate U (1 : Gate n)) ψ.1)) :=
    ⟨_, by rintro _ ⟨ψ, rfl⟩; exact hmax n ψ.1 ψ.2⟩
  exact le_antisymm (le_ciSup hbdd ⟨φ, hφ⟩) (ciSup_le fun ψ => hmax n ψ.1 ψ.2)

/-- **Proposition `pro:str_amo_log_RoM`** (`main.tex:866-877`): for every `n`-qubit unitary `U`,
the amortized log robustness of magic equals the strict amortized log robustness of magic:
`R_log^A(U) = R̃_log^A(U)`. -/
theorem pro_str_amo_log_RoM {n : ℕ} (U : Gate n) :
    amortizedLogRoM U = strictAmortizedLogRoM U := by
  rcases exists_max_robustnessOfMagic_stabilizer U with ⟨φstar, hφstar, hmax⟩
  have hdiff_le : ∀ (m : ℕ) (ψ : PureState (n + m)),
      logRobustnessOfMagic (actGate (tensorGate U (1 : Gate m)) ψ) - logRobustnessOfMagic ψ ≤
        logRobustnessOfMagic (actGate (tensorGate U (1 : Gate n)) φstar) := by
    intro m ψ
    have hmul := robustnessOfMagic_actGate_tensor_one_le U ψ hmax
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (robustnessOfMagic_pos _) hmul
    rw [Real.logb_mul (ne_of_gt (robustnessOfMagic_pos ψ))
      (ne_of_gt (robustnessOfMagic_pos _))] at hlog
    simp only [logRobustnessOfMagic] at hlog ⊢
    linarith
  have hbdd_m : ∀ m : ℕ, BddAbove (Set.range fun ψ : PureState (n + m) =>
      logRobustnessOfMagic (actGate (tensorGate U (1 : Gate m)) ψ) - logRobustnessOfMagic ψ) :=
    fun m => ⟨_, by rintro _ ⟨ψ, rfl⟩; exact hdiff_le m ψ⟩
  have hbdd_out : BddAbove (Set.range fun m : ℕ => ⨆ ψ : PureState (n + m),
      logRobustnessOfMagic (actGate (tensorGate U (1 : Gate m)) ψ) - logRobustnessOfMagic ψ) :=
    ⟨_, by rintro _ ⟨m, rfl⟩; exact ciSup_le fun ψ => hdiff_le m ψ⟩
  have hstrict_ge : logRobustnessOfMagic (actGate (tensorGate U (1 : Gate n)) φstar) ≤
      strictAmortizedLogRoM U := by
    have hbdd_sn : BddAbove (Set.range fun ψ : {ψ : PureState (n + n) // IsStabilizerState ψ} =>
        logRobustnessOfMagic (actGate (tensorGate U (1 : Gate n)) ψ.1)) :=
      ⟨_, by
        rintro _ ⟨ψ, rfl⟩
        exact Real.logb_le_logb_of_le (by norm_num) (robustnessOfMagic_pos _) (hmax n ψ.1 ψ.2)⟩
    have hbdd_sout : BddAbove (Set.range fun m : ℕ =>
        ⨆ ψ : {ψ : PureState (n + m) // IsStabilizerState ψ},
          logRobustnessOfMagic (actGate (tensorGate U (1 : Gate m)) ψ.1)) :=
      ⟨_, by
        rintro _ ⟨m, rfl⟩
        exact ciSup_le fun ψ =>
          Real.logb_le_logb_of_le (by norm_num) (robustnessOfMagic_pos _) (hmax m ψ.1 ψ.2)⟩
    exact le_trans (le_ciSup hbdd_sn ⟨φstar, hφstar⟩) (le_ciSup hbdd_sout n)
  refine le_antisymm ?_ ?_
  · exact le_trans (ciSup_le fun m => ciSup_le fun ψ => hdiff_le m ψ) hstrict_ge
  · refine ciSup_le fun m => ciSup_le fun φ => ?_
    have h0 : logRobustnessOfMagic φ.1 = 0 := (logRobustnessOfMagic_eq_zero_iff φ.1).mpr φ.2
    rw [← sub_zero (logRobustnessOfMagic _), ← h0]
    exact le_trans (le_ciSup (hbdd_m m) φ.1) (le_ciSup hbdd_out m)

/-- Real-valued `amortizedLogRoM U` agrees with `amortizedMagic logRoMMagicMeasure U` in `ℝ≥0∞`. -/
theorem ofReal_amortizedLogRoM_eq_amortizedMagic {n : ℕ} (U : Gate n) :
    ENNReal.ofReal (amortizedLogRoM U) = amortizedMagic logRoMMagicMeasure U := by
  rcases exists_max_robustnessOfMagic_stabilizer U with ⟨φstar, _, hmax⟩
  have hdiff_le : ∀ (m : ℕ) (ψ : PureState (n + m)),
      logRobustnessOfMagic (actGate (tensorGate U (1 : Gate m)) ψ) - logRobustnessOfMagic ψ ≤
        logRobustnessOfMagic (actGate (tensorGate U (1 : Gate n)) φstar) := by
    intro m ψ
    have hmul := robustnessOfMagic_actGate_tensor_one_le U ψ hmax
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (robustnessOfMagic_pos _) hmul
    rw [Real.logb_mul (ne_of_gt (robustnessOfMagic_pos ψ))
      (ne_of_gt (robustnessOfMagic_pos _))] at hlog
    simp only [logRobustnessOfMagic] at hlog ⊢
    linarith
  have hbdd_m : ∀ m : ℕ, BddAbove (Set.range fun ψ : PureState (n + m) =>
      logRobustnessOfMagic (actGate (tensorGate U (1 : Gate m)) ψ) - logRobustnessOfMagic ψ) :=
    fun m => ⟨_, by rintro _ ⟨ψ, rfl⟩; exact hdiff_le m ψ⟩
  have hbdd_out : BddAbove (Set.range fun m : ℕ => ⨆ ψ : PureState (n + m),
      logRobustnessOfMagic (actGate (tensorGate U (1 : Gate m)) ψ) - logRobustnessOfMagic ψ) :=
    ⟨_, by rintro _ ⟨m, rfl⟩; exact ciSup_le fun ψ => hdiff_le m ψ⟩
  have htop : amortizedMagic logRoMMagicMeasure U ≠ ⊤ := by
    let B : ℝ := logRobustnessOfMagic (actGate (tensorGate U (1 : Gate n)) φstar)
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := B)) ?_
    rw [amortizedMagic_eq_iSup]
    exact iSup_le fun m' => iSup_le fun ψ' => ENNReal.ofReal_le_ofReal (hdiff_le m' ψ')
  refine le_antisymm ?_ ?_
  · rw [amortizedLogRoM, ENNReal.ofReal_le_iff_le_toReal htop]
    refine ciSup_le fun m => ciSup_le fun ψ => ?_
    have h1 : ENNReal.ofReal (logRobustnessOfMagic (actGate (tensorGate U (1 : Gate m)) ψ) -
        logRobustnessOfMagic ψ) ≤ amortizedMagic logRoMMagicMeasure U := by
      rw [amortizedMagic_eq_iSup]
      exact le_iSup_of_le m (le_iSup_of_le ψ le_rfl)
    exact (ENNReal.ofReal_le_iff_le_toReal htop).mp h1
  · rw [amortizedMagic_eq_iSup]
    refine iSup_le fun m => iSup_le fun ψ => ?_
    exact ENNReal.ofReal_le_ofReal (le_trans (le_ciSup (hbdd_m m) ψ) (le_ciSup hbdd_out m))

end Papers.arxiv_2409_06659
