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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2409_06659.StabilizerTheory

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stabilizer Rényi Entropy and Core Properties

Definitions and foundational properties of the `α`-stabilizer Rényi entropy `M_α(|ψ⟩)`
(Eq. (1) of `arXiv:2409.06659`, originally introduced by Leone, Oliviero, and Hamma 2022) for all
`α ≥ 0`.

## Main definitions

* `Papers.arxiv_2409_06659.pauliProb`: the Pauli probability distribution
  `Ξ_P(|ψ⟩) = |⟨ψ| P |ψ⟩|^2 / 2^n`.
* `Papers.arxiv_2409_06659.pauliMoment`: the `2α`-th Pauli moment
  `R_α(|ψ⟩) = 2^{-n} ∑_P |⟨ψ| P |ψ⟩|^{2α}`.
* `Papers.arxiv_2409_06659.stabilizerRenyiEntropy`: the `α`-stabilizer Rényi entropy `M_α(|ψ⟩)`
  for all `α ≥ 0` (Eq. (1) for `α > 0, α ≠ 1`, and the standard Rényi limits at `α = 0` and
  `α = 1`).

## Main results

* `Papers.arxiv_2409_06659.stabilizerRenyiEntropy_nonneg` and
  `Papers.arxiv_2409_06659.stabilizerRenyiEntropy_eq_zero_iff`: nonnegativity and faithfulness
  (`M_α(|ψ⟩) = 0 ↔ IsStabilizerState ψ`) for all `α ≥ 0`.
* `Papers.arxiv_2409_06659.stabilizerRenyiEntropy_actGate_clifford` and
  `Papers.arxiv_2409_06659.stabilizerRenyiEntropy_tensorState`: Clifford invariance and
  additivity under tensor products for all `α ≥ 0`.
-/

public section

namespace Papers.arxiv_2409_06659

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped BigOperators ComplexConjugate

private theorem bool_zero_eq''' : (0 : Bool) = false := rfl
private theorem bool_add_eq''' (a b : Bool) : a + b = (a ^^ b) := rfl
private theorem bool_mul_eq''' (a b : Bool) : a * b = (a && b) := rfl

private theorem rpow_sub_one_mul_self {x α : ℝ} (hx : 0 < x) :
    x ^ (α - 1) * x = x ^ α := by
  calc x ^ (α - 1) * x = x ^ (α - 1) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = x ^ ((α - 1) + 1) := (Real.rpow_add hx (α - 1) 1).symm
    _ = x ^ α := by rw [sub_add_cancel]

private theorem logb_two_two : Real.logb 2 2 = 1 :=
  Real.logb_self_eq_one (by norm_num)

/-! ### Pauli probability distribution `Ξ_P` and moments `R_α` -/

/-- The Pauli probability distribution `Ξ_{P_{a, b}}(|ψ⟩) = |⟨ψ| P_{a, b} |ψ⟩|^2 / 2^n` from
`main.tex:517`. -/
noncomputable def pauliProb {n : ℕ} (ψ : PureState n) (a b : Fin n → Bool) : ℝ :=
  (pauliExpect ψ a b) ^ 2 / (2 ^ n : ℝ)

theorem pauliProb_eq {n : ℕ} (ψ : PureState n) (a b : Fin n → Bool) :
    pauliProb ψ a b = (pauliExpect ψ a b) ^ 2 / (2 ^ n : ℝ) := by rfl

theorem pauliProb_nonneg {n : ℕ} (ψ : PureState n) (a b : Fin n → Bool) :
    0 ≤ pauliProb ψ a b := by
  rw [pauliProb_eq]; positivity

theorem pauliProb_zero_zero {n : ℕ} (ψ : PureState n) :
    pauliProb ψ 0 0 = (2 ^ n : ℝ)⁻¹ := by
  rw [pauliProb_eq, pauliExpect_zero_zero, one_pow, one_div]

theorem pauliProb_le_inv_pow {n : ℕ} (ψ : PureState n) (a b : Fin n → Bool) :
    pauliProb ψ a b ≤ (2 ^ n : ℝ)⁻¹ := by
  rw [pauliProb_eq, div_eq_mul_inv]
  have hsq : (pauliExpect ψ a b) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    have h1 := abs_pauliExpect_le_one ψ a b
    have h0 := abs_nonneg (pauliExpect ψ a b)
    nlinarith
  have hinv : 0 ≤ (2 ^ n : ℝ)⁻¹ := by positivity
  nlinarith

theorem pauliProb_eq_inv_pow_iff {n : ℕ} (ψ : PureState n) (a b : Fin n → Bool) :
    pauliProb ψ a b = (2 ^ n : ℝ)⁻¹ ↔ |pauliExpect ψ a b| = 1 := by
  rw [pauliProb_eq]
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  constructor
  · intro h
    have hsq : (pauliExpect ψ a b) ^ 2 = 1 := by
      have hmul := congrArg (· * (2 ^ n : ℝ)) h
      rw [div_mul_cancel₀ _ (ne_of_gt hpos), inv_mul_cancel₀ (ne_of_gt hpos)] at hmul
      exact hmul
    rw [← sq_abs] at hsq
    have hnn := abs_nonneg (pauliExpect ψ a b)
    nlinarith
  · intro h
    rw [← sq_abs, h, one_pow, one_div]

theorem pauliProb_eq_zero_iff {n : ℕ} (ψ : PureState n) (a b : Fin n → Bool) :
    pauliProb ψ a b = 0 ↔ pauliExpect ψ a b = 0 := by
  rw [pauliProb_eq, div_eq_zero_iff]
  have hnz : (2 ^ n : ℝ) ≠ 0 := by positivity
  simp [hnz]

theorem sum_pauliProb_eq_one {n : ℕ} (ψ : PureState n) :
    (∑ a : Fin n → Bool, ∑ b : Fin n → Bool, pauliProb ψ a b) = 1 := by
  simp_rw [pauliProb_eq, ← Finset.sum_div]
  rw [sum_sq_pauliExpect, div_self (by positivity)]

theorem pauliProb_smulPhase {n : ℕ} (c : ℂ) (hc : ‖c‖ = 1) (ψ : PureState n)
    (a b : Fin n → Bool) :
    pauliProb (smulPhase c hc ψ) a b = pauliProb ψ a b := by
  rw [pauliProb_eq, pauliProb_eq, pauliExpect_smulPhase]

theorem pauliProb_tensorState {n m : ℕ} (ψ : PureState n) (φ : PureState m)
    (a₁ b₁ : Fin n → Bool) (a₂ b₂ : Fin m → Bool) :
    pauliProb (tensorState ψ φ) (Fin.append a₁ a₂) (Fin.append b₁ b₂) =
      pauliProb ψ a₁ b₁ * pauliProb φ a₂ b₂ := by
  rw [pauliProb_eq, pauliProb_eq, pauliProb_eq, pauliExpect_tensorState, mul_pow, pow_add,
    div_mul_div_comm]

theorem pauliProb_actGate_clifford {n : ℕ} {C : Gate n} (hC : C ∈ CliffordGroup n)
    (ψ : PureState n) (a b : Fin n → Bool) :
    pauliProb (actGate C ψ) a b =
      pauliProb ψ (cliffordPauliEquiv (inv_mem hC) (a, b)).1
        (cliffordPauliEquiv (inv_mem hC) (a, b)).2 := by
  rw [pauliProb_eq, pauliProb_eq, ← sq_abs, ← sq_abs (pauliExpect ψ _ _),
    pauliExpect_actGate_clifford hC ψ a b]

/-- The `2α`-th Pauli moment `R_α(|ψ⟩) = 2^{-n} ∑_{P ∈ P_n} |⟨ψ| P |ψ⟩|^{2α}` from
`main.tex:959-960`. -/
noncomputable def pauliMoment (α : ℝ) {n : ℕ} (ψ : PureState n) : ℝ :=
  (2 ^ n : ℝ)⁻¹ *
    ∑ a : Fin n → Bool, ∑ b : Fin n → Bool, |pauliExpect ψ a b| ^ (2 * α)

theorem pauliMoment_eq (α : ℝ) {n : ℕ} (ψ : PureState n) :
    pauliMoment α ψ =
      (2 ^ n : ℝ)⁻¹ *
        ∑ a : Fin n → Bool, ∑ b : Fin n → Bool, |pauliExpect ψ a b| ^ (2 * α) := by rfl

theorem pauliMoment_two_eq {n : ℕ} (ψ : PureState n) :
    pauliMoment 2 ψ =
      (2 ^ n : ℝ)⁻¹ * ∑ a : Fin n → Bool, ∑ b : Fin n → Bool, (pauliExpect ψ a b) ^ 4 := by
  rw [pauliMoment_eq]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [show (2 * (2 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    show |pauliExpect ψ a b| ^ 4 = ((|pauliExpect ψ a b| ^ 2) ^ 2) by ring, sq_abs]
  ring

theorem pauliMoment_pos (α : ℝ) {n : ℕ} (ψ : PureState n) : 0 < pauliMoment α ψ := by
  rw [pauliMoment_eq]
  refine mul_pos (by positivity) ?_
  have hterm : (0 : ℝ) < |pauliExpect ψ 0 0| ^ (2 * α) := by
    rw [pauliExpect_zero_zero, abs_one, Real.one_rpow]; norm_num
  have hle : |pauliExpect ψ 0 0| ^ (2 * α) ≤
      ∑ a : Fin n → Bool, ∑ b : Fin n → Bool, |pauliExpect ψ a b| ^ (2 * α) := by
    refine le_trans ?_ (Finset.single_le_sum (fun a _ =>
      Finset.sum_nonneg fun b _ => Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ 0))
    exact Finset.single_le_sum (fun b _ => Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ 0)
  linarith

theorem sum_pauliProb_rpow_eq (α : ℝ) {n : ℕ} (ψ : PureState n) :
    (∑ a : Fin n → Bool, ∑ b : Fin n → Bool, (pauliProb ψ a b) ^ α) =
      ((2 ^ n : ℝ) ^ (1 - α)) * pauliMoment α ψ := by
  rw [pauliMoment_eq, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [pauliProb_eq, Real.div_rpow (sq_nonneg _) (by positivity),
    ← sq_abs (pauliExpect ψ a b), ← Real.rpow_natCast |pauliExpect ψ a b| 2,
    ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat]
  have hpow : (2 ^ n : ℝ) ^ (1 - α) * (2 ^ n : ℝ)⁻¹ = ((2 ^ n : ℝ) ^ α)⁻¹ := by
    rw [Real.rpow_sub (by positivity), Real.rpow_one, div_mul_eq_mul_div,
      mul_inv_cancel₀ (by positivity), one_div]
  rw [hpow, div_eq_inv_mul]

theorem sum_pauliProb_rpow_pos (α : ℝ) {n : ℕ} (ψ : PureState n) :
    0 < ∑ a : Fin n → Bool, ∑ b : Fin n → Bool, (pauliProb ψ a b) ^ α := by
  rw [sum_pauliProb_rpow_eq α]
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (pauliMoment_pos α ψ)

/-! ### The `α`-stabilizer Rényi entropy `M_α(|ψ⟩)` -/

/-- The `α`-stabilizer Rényi entropy `M_α(|ψ⟩)` of an `n`-qubit pure state (Eq. (1) of
`arXiv:2409.06659` for `α > 0, α ≠ 1`, together with the standard Rényi limits at `α = 0` and
`α = 1`). -/
noncomputable def stabilizerRenyiEntropy (α : ℝ) {n : ℕ} (ψ : PureState n) : ℝ := by
  classical
  exact if α = 0 then
      Real.logb 2 ((Finset.univ.filter fun p : (Fin n → Bool) × (Fin n → Bool) =>
        pauliProb ψ p.1 p.2 ≠ 0).card : ℝ) - (n : ℝ)
    else if α = 1 then
      (- ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
          pauliProb ψ a b * Real.logb 2 (pauliProb ψ a b)) - (n : ℝ)
    else
      (1 / (1 - α)) * Real.logb 2
        (∑ a : Fin n → Bool, ∑ b : Fin n → Bool, (pauliProb ψ a b) ^ α) - (n : ℝ)

theorem stabilizerRenyiEntropy_zero {n : ℕ} (ψ : PureState n) :
    stabilizerRenyiEntropy 0 ψ = by
      classical
      exact Real.logb 2 ((Finset.univ.filter fun p : (Fin n → Bool) × (Fin n → Bool) =>
        pauliProb ψ p.1 p.2 ≠ 0).card : ℝ) - (n : ℝ) := by
  classical
  simp [stabilizerRenyiEntropy]

theorem stabilizerRenyiEntropy_one {n : ℕ} (ψ : PureState n) :
    stabilizerRenyiEntropy 1 ψ =
      (- ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
          pauliProb ψ a b * Real.logb 2 (pauliProb ψ a b)) - (n : ℝ) := by
  classical
  simp [stabilizerRenyiEntropy]

theorem stabilizerRenyiEntropy_eq_of_ne {α : ℝ} (h0 : α ≠ 0) (h1 : α ≠ 1) {n : ℕ}
    (ψ : PureState n) :
    stabilizerRenyiEntropy α ψ =
      (1 / (1 - α)) * Real.logb 2
        (∑ a : Fin n → Bool, ∑ b : Fin n → Bool, (pauliProb ψ a b) ^ α) - (n : ℝ) := by
  classical
  simp [stabilizerRenyiEntropy, h0, h1]

theorem stabilizerRenyiEntropy_eq_logb_pauliMoment {α : ℝ} (hα : 0 < α) (h1 : α ≠ 1) {n : ℕ}
    (ψ : PureState n) :
    stabilizerRenyiEntropy α ψ = (1 / (1 - α)) * Real.logb 2 (pauliMoment α ψ) := by
  rw [stabilizerRenyiEntropy_eq_of_ne (ne_of_gt hα) h1, sum_pauliProb_rpow_eq α,
    Real.logb_mul (ne_of_gt (Real.rpow_pos_of_pos (by positivity) _))
      (ne_of_gt (pauliMoment_pos α ψ))]
  have hlogpow : Real.logb 2 ((2 ^ n : ℝ) ^ (1 - α)) = (1 - α) * (n : ℝ) := by
    rw [Real.logb_rpow_eq_mul_logb_of_pos (by positivity), Real.logb_pow, logb_two_two, mul_one]
  rw [hlogpow, mul_add]
  have hsub : (1 - α : ℝ) ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  field_simp [hsub]
  ring

/-- For `α = 2`, the 2-stabilizer Rényi entropy is `M_2(|ψ⟩) = -log_2 R_2(|ψ⟩)`
(`main.tex:960`). -/
theorem stabilizerRenyiEntropy_two_eq {n : ℕ} (ψ : PureState n) :
    stabilizerRenyiEntropy 2 ψ = -Real.logb 2 (pauliMoment 2 ψ) := by
  rw [stabilizerRenyiEntropy_eq_logb_pauliMoment (by norm_num) (by norm_num)]
  ring

theorem stabilizerRenyiEntropy_smulPhase (α : ℝ) {n : ℕ} (c : ℂ) (hc : ‖c‖ = 1)
    (ψ : PureState n) :
    stabilizerRenyiEntropy α (smulPhase c hc ψ) = stabilizerRenyiEntropy α ψ := by
  classical
  simp only [stabilizerRenyiEntropy, pauliProb_smulPhase]

theorem stabilizerRenyiEntropy_castState (α : ℝ) {n m : ℕ} (h : n = m) (ψ : PureState n) :
    stabilizerRenyiEntropy α (castState h ψ) = stabilizerRenyiEntropy α ψ := by
  subst h
  have heq : castState rfl ψ = ψ := by ext x; exact castState_apply rfl ψ x
  rw [heq]

/-- **Clifford invariance** of `M_α` (Leone et al. 2022; `main.tex:517`): for all `α : ℝ` and
`C ∈ CliffordGroup n`, `M_α(C |ψ⟩) = M_α(|ψ⟩)`. -/
theorem stabilizerRenyiEntropy_actGate_clifford (α : ℝ) {n : ℕ} {C : Gate n}
    (hC : C ∈ CliffordGroup n) (ψ : PureState n) :
    stabilizerRenyiEntropy α (actGate C ψ) = stabilizerRenyiEntropy α ψ := by
  classical
  let e := cliffordPauliEquiv (inv_mem hC)
  have hprob : ∀ p : (Fin n → Bool) × (Fin n → Bool),
      pauliProb (actGate C ψ) p.1 p.2 = pauliProb ψ (e p).1 (e p).2 :=
    fun p => pauliProb_actGate_clifford hC ψ p.1 p.2
  by_cases h0 : α = 0
  · subst h0
    rw [stabilizerRenyiEntropy_zero, stabilizerRenyiEntropy_zero]
    congr 2
    refine congrArg Nat.cast (Finset.card_bij (fun p _ => e p) ?_ ?_ ?_)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rwa [← hprob p]
    · intro p _ q _ hpq; exact e.injective hpq
    · intro q hq
      refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      rwa [hprob (e.symm q), e.apply_symm_apply]
  · by_cases h1 : α = 1
    · subst h1
      rw [stabilizerRenyiEntropy_one, stabilizerRenyiEntropy_one]
      congr 2
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      exact Fintype.sum_equiv e _ _ fun p => by simp only [hprob p]
    · rw [stabilizerRenyiEntropy_eq_of_ne h0 h1, stabilizerRenyiEntropy_eq_of_ne h0 h1]
      congr 3
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      exact Fintype.sum_equiv e _ _ fun p => by simp only [hprob p]

/-- **Tensor-product additivity** of `M_α` (Leone et al. 2022; `main.tex:517`): for all `α ≥ 0`,
`M_α(|ψ⟩ ⊗ |φ⟩) = M_α(|ψ⟩) + M_α(|φ⟩)`. -/
theorem stabilizerRenyiEntropy_tensorState {α : ℝ} (hα : 0 ≤ α) {n m : ℕ}
    (ψ : PureState n) (φ : PureState m) :
    stabilizerRenyiEntropy α (tensorState ψ φ) =
      stabilizerRenyiEntropy α ψ + stabilizerRenyiEntropy α φ := by
  classical
  let e : ((Fin (n + m) → Bool) × (Fin (n + m) → Bool)) ≃
      (((Fin n → Bool) × (Fin n → Bool)) × ((Fin m → Bool) × (Fin m → Bool))) :=
    { toFun := fun p => ((fstBits p.1, fstBits p.2), (sndBits p.1, sndBits p.2))
      invFun := fun q => (Fin.append q.1.1 q.2.1, Fin.append q.1.2 q.2.2)
      left_inv := fun p => Prod.ext (append_fstBits_sndBits _) (append_fstBits_sndBits _)
      right_inv := fun q => Prod.ext (Prod.ext (fstBits_append _ _) (fstBits_append _ _))
        (Prod.ext (sndBits_append _ _) (sndBits_append _ _)) }
  have hprob : ∀ p : (Fin (n + m) → Bool) × (Fin (n + m) → Bool),
      pauliProb (tensorState ψ φ) p.1 p.2 =
        pauliProb ψ (e p).1.1 (e p).1.2 * pauliProb φ (e p).2.1 (e p).2.2 := by
    intro p
    conv_lhs => rw [← append_fstBits_sndBits p.1, ← append_fstBits_sndBits p.2]
    exact pauliProb_tensorState ψ φ _ _ _ _
  by_cases h0 : α = 0
  · subst h0
    rw [stabilizerRenyiEntropy_zero, stabilizerRenyiEntropy_zero, stabilizerRenyiEntropy_zero]
    let S₁ := Finset.univ.filter fun p : (Fin n → Bool) × (Fin n → Bool) => pauliProb ψ p.1 p.2 ≠ 0
    let S₂ := Finset.univ.filter fun p : (Fin m → Bool) × (Fin m → Bool) => pauliProb φ p.1 p.2 ≠ 0
    let S₁₂ := Finset.univ.filter fun p : (Fin (n + m) → Bool) × (Fin (n + m) → Bool) =>
      pauliProb (tensorState ψ φ) p.1 p.2 ≠ 0
    have hcard : S₁₂.card = S₁.card * S₂.card := by
      rw [← Finset.card_product]
      refine Finset.card_bij (fun p _ => e p) ?_ (fun _ _ _ _ h => e.injective h) ?_
      · intro p hp
        simp only [S₁₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [hprob p, mul_ne_zero_iff] at hp
        simp [S₁, S₂, hp.1, hp.2]
      · intro q hq
        refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
        simp only [Finset.mem_product, S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        simp only [S₁₂, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hprob (e.symm q), e.apply_symm_apply]
        exact mul_ne_zero hq.1 hq.2
    have hpos1 : (S₁.card : ℝ) ≠ 0 := by
      have hmem : ((0 : Fin n → Bool), (0 : Fin n → Bool)) ∈ S₁ := by
        simp [S₁, pauliProb_zero_zero]
      exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨_, hmem⟩)
    have hpos2 : (S₂.card : ℝ) ≠ 0 := by
      have hmem : ((0 : Fin m → Bool), (0 : Fin m → Bool)) ∈ S₂ := by
        simp [S₂, pauliProb_zero_zero]
      exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨_, hmem⟩)
    change Real.logb 2 (S₁₂.card : ℝ) - ((n + m : ℕ) : ℝ) =
      (Real.logb 2 (S₁.card : ℝ) - (n : ℝ)) + (Real.logb 2 (S₂.card : ℝ) - (m : ℝ))
    rw [hcard, Nat.cast_mul, Real.logb_mul hpos1 hpos2, Nat.cast_add]
    ring
  · by_cases h1 : α = 1
    · subst h1
      rw [stabilizerRenyiEntropy_one, stabilizerRenyiEntropy_one, stabilizerRenyiEntropy_one]
      have hsum :
          (∑ a : Fin (n + m) → Bool, ∑ b : Fin (n + m) → Bool,
              pauliProb (tensorState ψ φ) a b * Real.logb 2 (pauliProb (tensorState ψ φ) a b)) =
          (∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
              pauliProb ψ a b * Real.logb 2 (pauliProb ψ a b)) +
          (∑ a : Fin m → Bool, ∑ b : Fin m → Bool,
              pauliProb φ a b * Real.logb 2 (pauliProb φ a b)) := by
        rw [← Fintype.sum_prod_type']
        rw [Fintype.sum_equiv e _
          (fun q => pauliProb ψ q.1.1 q.1.2 * pauliProb φ q.2.1 q.2.2 *
            Real.logb 2 (pauliProb ψ q.1.1 q.1.2 * pauliProb φ q.2.1 q.2.2))
          (fun p => by rw [hprob p])]
        rw [Fintype.sum_prod_type]
        have hterm : ∀ x : (Fin n → Bool) × (Fin n → Bool),
            ∀ y : (Fin m → Bool) × (Fin m → Bool),
            pauliProb ψ x.1 x.2 * pauliProb φ y.1 y.2 *
              Real.logb 2 (pauliProb ψ x.1 x.2 * pauliProb φ y.1 y.2) =
            (pauliProb ψ x.1 x.2 * Real.logb 2 (pauliProb ψ x.1 x.2)) * pauliProb φ y.1 y.2 +
            pauliProb ψ x.1 x.2 * (pauliProb φ y.1 y.2 * Real.logb 2 (pauliProb φ y.1 y.2)) := by
          intro x y
          by_cases hx : pauliProb ψ x.1 x.2 = 0
          · simp [hx]
          · by_cases hy : pauliProb φ y.1 y.2 = 0
            · simp [hy]
            · rw [Real.logb_mul hx hy]; ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        have h1ψ : ∑ x : (Fin n → Bool) × (Fin n → Bool), pauliProb ψ x.1 x.2 = 1 := by
          rw [Fintype.sum_prod_type]; exact sum_pauliProb_eq_one ψ
        have h1φ : ∑ y : (Fin m → Bool) × (Fin m → Bool), pauliProb φ y.1 y.2 = 1 := by
          rw [Fintype.sum_prod_type]; exact sum_pauliProb_eq_one φ
        rw [h1ψ, h1φ, mul_one, one_mul, Fintype.sum_prod_type, Fintype.sum_prod_type]
      rw [hsum, Nat.cast_add]; ring
    · have _ : 0 < α := lt_of_le_of_ne hα (Ne.symm h0)
      rw [stabilizerRenyiEntropy_eq_of_ne h0 h1, stabilizerRenyiEntropy_eq_of_ne h0 h1,
        stabilizerRenyiEntropy_eq_of_ne h0 h1]
      have hsum :
          (∑ a : Fin (n + m) → Bool, ∑ b : Fin (n + m) → Bool,
              (pauliProb (tensorState ψ φ) a b) ^ α) =
          (∑ a : Fin n → Bool, ∑ b : Fin n → Bool, (pauliProb ψ a b) ^ α) *
          (∑ a : Fin m → Bool, ∑ b : Fin m → Bool, (pauliProb φ a b) ^ α) := by
        rw [← Fintype.sum_prod_type']
        rw [Fintype.sum_equiv e _
          (fun q => (pauliProb ψ q.1.1 q.1.2) ^ α * (pauliProb φ q.2.1 q.2.2) ^ α)
          (fun p => by
            rw [hprob p, Real.mul_rpow (pauliProb_nonneg ψ _ _) (pauliProb_nonneg φ _ _)])]
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, Fintype.sum_prod_type]
      rw [hsum, Real.logb_mul (ne_of_gt (sum_pauliProb_rpow_pos α ψ))
        (ne_of_gt (sum_pauliProb_rpow_pos α φ)), Nat.cast_add]
      ring

/-! ### Nonnegativity and faithfulness of `M_α` for all `α ≥ 0` -/

private theorem isStabilizerState_iff_pauliProb_dichotomy {n : ℕ} (ψ : PureState n) :
    IsStabilizerState ψ ↔
      ∀ a b : Fin n → Bool, pauliProb ψ a b = 0 ∨ pauliProb ψ a b = (2 ^ n : ℝ)⁻¹ := by
  constructor
  · intro hψ a b
    rcases pauliExpect_mem_of_isStabilizerState hψ a b with h | h | h
    · right; rw [pauliProb_eq_inv_pow_iff, h]; norm_num
    · left; rw [pauliProb_eq_zero_iff]; exact h
    · right; rw [pauliProb_eq_inv_pow_iff, h]; norm_num
  · intro hdich
    rw [isStabilizerState_iff_card_pauli]
    classical
    let S := Finset.univ.filter fun p : (Fin n → Bool) × (Fin n → Bool) =>
      |pauliExpect ψ p.1 p.2| = 1
    have hsum : (∑ p : (Fin n → Bool) × (Fin n → Bool), pauliProb ψ p.1 p.2) = 1 := by
      rw [Fintype.sum_prod_type]; exact sum_pauliProb_eq_one ψ
    have hsplit : (∑ p ∈ S, pauliProb ψ p.1 p.2) = 1 := by
      rw [← hsum]
      refine Finset.sum_subset (Finset.subset_univ _) fun p _ hpS => ?_
      rcases hdich p.1 p.2 with h0 | h1
      · exact h0
      · exfalso; apply hpS
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (pauliProb_eq_inv_pow_iff ψ p.1 p.2).mp h1
    have hSval : (∑ p ∈ S, pauliProb ψ p.1 p.2) = (S.card : ℝ) * (2 ^ n : ℝ)⁻¹ := by
      calc ∑ p ∈ S, pauliProb ψ p.1 p.2
          = ∑ _p ∈ S, (2 ^ n : ℝ)⁻¹ := Finset.sum_congr rfl fun p hp =>
              (pauliProb_eq_inv_pow_iff ψ p.1 p.2).mpr (Finset.mem_filter.mp hp).2
        _ = (S.card : ℝ) * (2 ^ n : ℝ)⁻¹ := by simp
    rw [hSval] at hsplit
    have hreal : (S.card : ℝ) = (2 ^ n : ℝ) := by
      have hpos : (2 ^ n : ℝ) ≠ 0 := by positivity
      calc (S.card : ℝ) = (S.card : ℝ) * (2 ^ n : ℝ)⁻¹ * (2 ^ n : ℝ) := by field_simp [hpos]
        _ = 1 * (2 ^ n : ℝ) := by rw [hsplit]
        _ = (2 ^ n : ℝ) := one_mul _
    rw [pauliStabCard_eq_card]
    exact_mod_cast hreal

/-- **Nonnegativity** of `M_α` for all `α ≥ 0` (`main.tex:517, 532`). -/
theorem stabilizerRenyiEntropy_nonneg {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (ψ : PureState n) :
    0 ≤ stabilizerRenyiEntropy α ψ := by
  classical
  by_cases h0 : α = 0
  · subst h0
    rw [stabilizerRenyiEntropy_zero]
    let S := Finset.univ.filter fun p : (Fin n → Bool) × (Fin n → Bool) => pauliProb ψ p.1 p.2 ≠ 0
    have hsum_le : (1 : ℝ) ≤ (S.card : ℝ) * (2 ^ n : ℝ)⁻¹ := by
      calc (1 : ℝ) = ∑ p : (Fin n → Bool) × (Fin n → Bool), pauliProb ψ p.1 p.2 := by
            rw [Fintype.sum_prod_type]; exact (sum_pauliProb_eq_one ψ).symm
        _ = ∑ p ∈ S, pauliProb ψ p.1 p.2 := by
            refine (Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_).symm
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp
            exact hp
        _ ≤ ∑ _p ∈ S, (2 ^ n : ℝ)⁻¹ :=
            Finset.sum_le_sum fun p _ => pauliProb_le_inv_pow ψ p.1 p.2
        _ = (S.card : ℝ) * (2 ^ n : ℝ)⁻¹ := by simp
    have hcard_ge : (2 ^ n : ℝ) ≤ (S.card : ℝ) := by
      have hpos : (0 : ℝ) < 2 ^ n := by positivity
      have := mul_le_mul_of_nonneg_right hsum_le (le_of_lt hpos)
      rw [one_mul, mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos), mul_one] at this
      exact this
    have hlog : (n : ℝ) ≤ Real.logb 2 (S.card : ℝ) := by
      calc (n : ℝ) = Real.logb 2 (2 ^ n : ℝ) := by rw [Real.logb_pow, logb_two_two, mul_one]
        _ ≤ Real.logb 2 (S.card : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by positivity)
            hcard_ge
    linarith
  · by_cases h1 : α = 1
    · subst h1
      rw [stabilizerRenyiEntropy_one]
      have hterm : ∀ a b : Fin n → Bool,
          pauliProb ψ a b * Real.logb 2 (pauliProb ψ a b) ≤ -(n : ℝ) * pauliProb ψ a b := by
        intro a b
        by_cases hp : pauliProb ψ a b = 0
        · simp [hp]
        · have hpos : 0 < pauliProb ψ a b := lt_of_le_of_ne (pauliProb_nonneg ψ a b) (Ne.symm hp)
          have hlog : Real.logb 2 (pauliProb ψ a b) ≤ -(n : ℝ) := by
            calc Real.logb 2 (pauliProb ψ a b)
                ≤ Real.logb 2 ((2 ^ n : ℝ)⁻¹) :=
                  Real.logb_le_logb_of_le (by norm_num) hpos (pauliProb_le_inv_pow ψ a b)
              _ = -(n : ℝ) := by rw [Real.logb_inv, Real.logb_pow, logb_two_two, mul_one]
          nlinarith
      have hsum : (∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
            pauliProb ψ a b * Real.logb 2 (pauliProb ψ a b)) ≤ -(n : ℝ) := by
        calc ∑ a, ∑ b, pauliProb ψ a b * Real.logb 2 (pauliProb ψ a b)
            ≤ ∑ a, ∑ b, -(n : ℝ) * pauliProb ψ a b :=
              Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hterm a b
          _ = -(n : ℝ) * ∑ a, ∑ b, pauliProb ψ a b := by simp_rw [← Finset.mul_sum]
          _ = -(n : ℝ) := by rw [sum_pauliProb_eq_one, mul_one]
      linarith
    · have hαpos : 0 < α := lt_of_le_of_ne hα (Ne.symm h0)
      rw [stabilizerRenyiEntropy_eq_of_ne h0 h1]
      rcases lt_or_gt_of_ne h1 with hlt | hgt
      · have hterm : ∀ a b : Fin n → Bool,
            ((2 ^ n : ℝ)⁻¹) ^ (α - 1) * pauliProb ψ a b ≤ (pauliProb ψ a b) ^ α := by
          intro a b
          by_cases hp : pauliProb ψ a b = 0
          · rw [hp, mul_zero, Real.zero_rpow (ne_of_gt hαpos)]
          · have hpos : 0 < pauliProb ψ a b := lt_of_le_of_ne (pauliProb_nonneg ψ a b) (Ne.symm hp)
            have hpow : ((2 ^ n : ℝ)⁻¹) ^ (α - 1) ≤ (pauliProb ψ a b) ^ (α - 1) := by
              have hinv : (pauliProb ψ a b) ^ (1 - α) ≤ ((2 ^ n : ℝ)⁻¹) ^ (1 - α) :=
                Real.rpow_le_rpow (le_of_lt hpos) (pauliProb_le_inv_pow ψ a b) (by linarith)
              rw [show α - 1 = -(1 - α) by ring, Real.rpow_neg (by positivity),
                Real.rpow_neg (le_of_lt hpos)]
              exact (inv_le_inv₀ (Real.rpow_pos_of_pos (by positivity) _)
                (Real.rpow_pos_of_pos hpos _)).mpr hinv
            calc ((2 ^ n : ℝ)⁻¹) ^ (α - 1) * pauliProb ψ a b
                ≤ (pauliProb ψ a b) ^ (α - 1) * pauliProb ψ a b :=
                  mul_le_mul_of_nonneg_right hpow (le_of_lt hpos)
              _ = (pauliProb ψ a b) ^ α := rpow_sub_one_mul_self hpos
        have hsum : (2 ^ n : ℝ) ^ (1 - α) ≤
            ∑ a : Fin n → Bool, ∑ b : Fin n → Bool, (pauliProb ψ a b) ^ α := by
          calc (2 ^ n : ℝ) ^ (1 - α)
              = ((2 ^ n : ℝ)⁻¹) ^ (α - 1) * ∑ a, ∑ b, pauliProb ψ a b := by
                rw [sum_pauliProb_eq_one, mul_one, Real.inv_rpow (by positivity),
                  ← Real.rpow_neg (by positivity), neg_sub]
            _ = ∑ a, ∑ b, ((2 ^ n : ℝ)⁻¹) ^ (α - 1) * pauliProb ψ a b := by
                simp_rw [Finset.mul_sum]
            _ ≤ ∑ a, ∑ b, (pauliProb ψ a b) ^ α :=
                Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hterm a b
        have hlog : (1 - α) * (n : ℝ) ≤
            Real.logb 2 (∑ a : Fin n → Bool, ∑ b : Fin n → Bool, (pauliProb ψ a b) ^ α) := by
          calc (1 - α) * (n : ℝ) = Real.logb 2 ((2 ^ n : ℝ) ^ (1 - α)) := by
                rw [Real.logb_rpow_eq_mul_logb_of_pos (by positivity), Real.logb_pow,
                  logb_two_two, mul_one]
            _ ≤ Real.logb 2 (∑ a, ∑ b, (pauliProb ψ a b) ^ α) :=
                Real.logb_le_logb_of_le (by norm_num) (Real.rpow_pos_of_pos (by positivity) _) hsum
        have hpos1 : 0 < 1 - α := by linarith
        have := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 1 / (1 - α) by positivity)
        rw [← mul_assoc, one_div_mul_cancel (ne_of_gt hpos1), one_mul] at this
        linarith
      · have hterm : ∀ a b : Fin n → Bool,
            (pauliProb ψ a b) ^ α ≤ ((2 ^ n : ℝ)⁻¹) ^ (α - 1) * pauliProb ψ a b := by
          intro a b
          by_cases hp : pauliProb ψ a b = 0
          · rw [hp, mul_zero, Real.zero_rpow (ne_of_gt hαpos)]
          · have hpos : 0 < pauliProb ψ a b := lt_of_le_of_ne (pauliProb_nonneg ψ a b) (Ne.symm hp)
            have hpow : (pauliProb ψ a b) ^ (α - 1) ≤ ((2 ^ n : ℝ)⁻¹) ^ (α - 1) :=
              Real.rpow_le_rpow (le_of_lt hpos) (pauliProb_le_inv_pow ψ a b) (by linarith)
            calc (pauliProb ψ a b) ^ α
                = (pauliProb ψ a b) ^ (α - 1) * pauliProb ψ a b :=
                  (rpow_sub_one_mul_self hpos).symm
              _ ≤ ((2 ^ n : ℝ)⁻¹) ^ (α - 1) * pauliProb ψ a b :=
                  mul_le_mul_of_nonneg_right hpow (le_of_lt hpos)
        have hsum : (∑ a : Fin n → Bool, ∑ b : Fin n → Bool, (pauliProb ψ a b) ^ α) ≤
            (2 ^ n : ℝ) ^ (1 - α) := by
          calc ∑ a, ∑ b, (pauliProb ψ a b) ^ α
              ≤ ∑ a, ∑ b, ((2 ^ n : ℝ)⁻¹) ^ (α - 1) * pauliProb ψ a b :=
                Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hterm a b
            _ = ((2 ^ n : ℝ)⁻¹) ^ (α - 1) * ∑ a, ∑ b, pauliProb ψ a b := by
                simp_rw [← Finset.mul_sum]
            _ = (2 ^ n : ℝ) ^ (1 - α) := by
                rw [sum_pauliProb_eq_one, mul_one, Real.inv_rpow (by positivity),
                  ← Real.rpow_neg (by positivity), neg_sub]
        have hlog : Real.logb 2 (∑ a : Fin n → Bool, ∑ b : Fin n → Bool, (pauliProb ψ a b) ^ α) ≤
            (1 - α) * (n : ℝ) := by
          calc Real.logb 2 (∑ a, ∑ b, (pauliProb ψ a b) ^ α)
              ≤ Real.logb 2 ((2 ^ n : ℝ) ^ (1 - α)) :=
                Real.logb_le_logb_of_le (by norm_num) (sum_pauliProb_rpow_pos α ψ) hsum
            _ = (1 - α) * (n : ℝ) := by
                rw [Real.logb_rpow_eq_mul_logb_of_pos (by positivity), Real.logb_pow,
                  logb_two_two, mul_one]
        have hneg1 : 1 - α < 0 := by linarith
        have := mul_le_mul_of_nonpos_left hlog (show 1 / (1 - α) ≤ 0 by
          rw [one_div]; exact inv_nonpos.mpr (le_of_lt hneg1))
        rw [← mul_assoc, one_div_mul_cancel (ne_of_lt hneg1), one_mul] at this
        linarith

/-- **Faithfulness** of `M_α` for all `α ≥ 0` (Leone et al. 2022; `main.tex:517, 532`):
`M_α(|ψ⟩) = 0 ↔ IsStabilizerState ψ`. -/
theorem stabilizerRenyiEntropy_eq_zero_iff {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (ψ : PureState n) :
    stabilizerRenyiEntropy α ψ = 0 ↔ IsStabilizerState ψ := by
  classical
  constructor
  · intro hzero
    rw [isStabilizerState_iff_pauliProb_dichotomy]
    intro a b
    by_contra hnot
    push Not at hnot
    have hpos : 0 < pauliProb ψ a b := lt_of_le_of_ne (pauliProb_nonneg ψ a b) (Ne.symm hnot.1)
    have hlt_inv : pauliProb ψ a b < (2 ^ n : ℝ)⁻¹ :=
      lt_of_le_of_ne (pauliProb_le_inv_pow ψ a b) hnot.2
    by_cases h0 : α = 0
    · subst h0
      rw [stabilizerRenyiEntropy_zero] at hzero
      let S := Finset.univ.filter fun p : (Fin n → Bool) × (Fin n → Bool) => pauliProb ψ p.1 p.2 ≠ 0
      have habS : (a, b) ∈ S := by simp [S, hnot.1]
      have hsum_lt : (1 : ℝ) < (S.card : ℝ) * (2 ^ n : ℝ)⁻¹ := by
        calc (1 : ℝ) = ∑ p : (Fin n → Bool) × (Fin n → Bool), pauliProb ψ p.1 p.2 := by
              rw [Fintype.sum_prod_type]; exact (sum_pauliProb_eq_one ψ).symm
          _ = ∑ p ∈ S, pauliProb ψ p.1 p.2 := by
              refine (Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_).symm
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp
              exact hp
          _ < ∑ _p ∈ S, (2 ^ n : ℝ)⁻¹ :=
              Finset.sum_lt_sum (fun p _ => pauliProb_le_inv_pow ψ p.1 p.2) ⟨(a, b), habS, hlt_inv⟩
          _ = (S.card : ℝ) * (2 ^ n : ℝ)⁻¹ := by simp
      have hcard_gt : (2 ^ n : ℝ) < (S.card : ℝ) := by
        have hpos2 : (0 : ℝ) < 2 ^ n := by positivity
        have := mul_lt_mul_of_pos_right hsum_lt hpos2
        rw [one_mul, mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos2), mul_one] at this
        exact this
      have hlog : (n : ℝ) < Real.logb 2 (S.card : ℝ) := by
        calc (n : ℝ) = Real.logb 2 (2 ^ n : ℝ) := by rw [Real.logb_pow, logb_two_two, mul_one]
          _ < Real.logb 2 (S.card : ℝ) :=
              Real.logb_lt_logb (by norm_num) (by positivity) hcard_gt
      change Real.logb 2 (S.card : ℝ) - (n : ℝ) = 0 at hzero
      linarith
    · by_cases h1 : α = 1
      · subst h1
        rw [stabilizerRenyiEntropy_one] at hzero
        have hle : ∀ p : (Fin n → Bool) × (Fin n → Bool),
            pauliProb ψ p.1 p.2 * Real.logb 2 (pauliProb ψ p.1 p.2) ≤
              -(n : ℝ) * pauliProb ψ p.1 p.2 := by
          intro p
          by_cases hp : pauliProb ψ p.1 p.2 = 0
          · simp [hp]
          · have hppos : 0 < pauliProb ψ p.1 p.2 :=
              lt_of_le_of_ne (pauliProb_nonneg ψ p.1 p.2) (Ne.symm hp)
            have hlog : Real.logb 2 (pauliProb ψ p.1 p.2) ≤ -(n : ℝ) := by
              calc Real.logb 2 (pauliProb ψ p.1 p.2)
                  ≤ Real.logb 2 ((2 ^ n : ℝ)⁻¹) :=
                    Real.logb_le_logb_of_le (by norm_num) hppos (pauliProb_le_inv_pow ψ p.1 p.2)
                _ = -(n : ℝ) := by rw [Real.logb_inv, Real.logb_pow, logb_two_two, mul_one]
            nlinarith
        have hlt_ab : pauliProb ψ a b * Real.logb 2 (pauliProb ψ a b) <
            -(n : ℝ) * pauliProb ψ a b := by
          have hlog : Real.logb 2 (pauliProb ψ a b) < -(n : ℝ) := by
            calc Real.logb 2 (pauliProb ψ a b)
                < Real.logb 2 ((2 ^ n : ℝ)⁻¹) :=
                  Real.logb_lt_logb (by norm_num) hpos hlt_inv
              _ = -(n : ℝ) := by rw [Real.logb_inv, Real.logb_pow, logb_two_two, mul_one]
          nlinarith
        have hsum_lt : (∑ a', ∑ b', pauliProb ψ a' b' * Real.logb 2 (pauliProb ψ a' b')) <
            -(n : ℝ) := by
          rw [← Fintype.sum_prod_type']
          calc ∑ p : (Fin n → Bool) × (Fin n → Bool),
                pauliProb ψ p.1 p.2 * Real.logb 2 (pauliProb ψ p.1 p.2)
              < ∑ p : (Fin n → Bool) × (Fin n → Bool), -(n : ℝ) * pauliProb ψ p.1 p.2 :=
                Finset.sum_lt_sum (fun p _ => hle p) ⟨(a, b), Finset.mem_univ _, hlt_ab⟩
            _ = -(n : ℝ) * ∑ p : (Fin n → Bool) × (Fin n → Bool), pauliProb ψ p.1 p.2 := by
                rw [← Finset.mul_sum]
            _ = -(n : ℝ) := by rw [Fintype.sum_prod_type, sum_pauliProb_eq_one, mul_one]
        linarith
      · have hαpos : 0 < α := lt_of_le_of_ne hα (Ne.symm h0)
        rw [stabilizerRenyiEntropy_eq_of_ne h0 h1] at hzero
        rcases lt_or_gt_of_ne h1 with hlt | hgt
        · have hle : ∀ p : (Fin n → Bool) × (Fin n → Bool),
              ((2 ^ n : ℝ)⁻¹) ^ (α - 1) * pauliProb ψ p.1 p.2 ≤ (pauliProb ψ p.1 p.2) ^ α := by
            intro p
            by_cases hp : pauliProb ψ p.1 p.2 = 0
            · rw [hp, mul_zero, Real.zero_rpow (ne_of_gt hαpos)]
            · have hppos : 0 < pauliProb ψ p.1 p.2 :=
                lt_of_le_of_ne (pauliProb_nonneg ψ p.1 p.2) (Ne.symm hp)
              have hinv : (pauliProb ψ p.1 p.2) ^ (1 - α) ≤ ((2 ^ n : ℝ)⁻¹) ^ (1 - α) :=
                Real.rpow_le_rpow (le_of_lt hppos) (pauliProb_le_inv_pow ψ p.1 p.2) (by linarith)
              have hpow : ((2 ^ n : ℝ)⁻¹) ^ (α - 1) ≤ (pauliProb ψ p.1 p.2) ^ (α - 1) := by
                rw [show α - 1 = -(1 - α) by ring, Real.rpow_neg (by positivity),
                  Real.rpow_neg (le_of_lt hppos)]
                exact (inv_le_inv₀ (Real.rpow_pos_of_pos (by positivity) _)
                  (Real.rpow_pos_of_pos hppos _)).mpr hinv
              calc ((2 ^ n : ℝ)⁻¹) ^ (α - 1) * pauliProb ψ p.1 p.2
                  ≤ (pauliProb ψ p.1 p.2) ^ (α - 1) * pauliProb ψ p.1 p.2 :=
                    mul_le_mul_of_nonneg_right hpow (le_of_lt hppos)
                _ = (pauliProb ψ p.1 p.2) ^ α := rpow_sub_one_mul_self hppos
          have hlt_ab : ((2 ^ n : ℝ)⁻¹) ^ (α - 1) * pauliProb ψ a b <
              (pauliProb ψ a b) ^ α := by
            have hinv : (pauliProb ψ a b) ^ (1 - α) < ((2 ^ n : ℝ)⁻¹) ^ (1 - α) :=
              Real.rpow_lt_rpow (le_of_lt hpos) hlt_inv (by linarith)
            have hpow : ((2 ^ n : ℝ)⁻¹) ^ (α - 1) < (pauliProb ψ a b) ^ (α - 1) := by
              rw [show α - 1 = -(1 - α) by ring, Real.rpow_neg (by positivity),
                Real.rpow_neg (le_of_lt hpos)]
              exact (inv_lt_inv₀ (Real.rpow_pos_of_pos (by positivity) _)
                (Real.rpow_pos_of_pos hpos _)).mpr hinv
            calc ((2 ^ n : ℝ)⁻¹) ^ (α - 1) * pauliProb ψ a b
                < (pauliProb ψ a b) ^ (α - 1) * pauliProb ψ a b :=
                  mul_lt_mul_of_pos_right hpow hpos
              _ = (pauliProb ψ a b) ^ α := rpow_sub_one_mul_self hpos
          have hsum_gt : (2 ^ n : ℝ) ^ (1 - α) <
              ∑ a', ∑ b', (pauliProb ψ a' b') ^ α := by
            rw [← Fintype.sum_prod_type']
            calc (2 ^ n : ℝ) ^ (1 - α)
                = ∑ p : (Fin n → Bool) × (Fin n → Bool),
                    ((2 ^ n : ℝ)⁻¹) ^ (α - 1) * pauliProb ψ p.1 p.2 := by
                  rw [← Finset.mul_sum, Fintype.sum_prod_type, sum_pauliProb_eq_one, mul_one,
                    Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_sub]
              _ < ∑ p : (Fin n → Bool) × (Fin n → Bool), (pauliProb ψ p.1 p.2) ^ α :=
                  Finset.sum_lt_sum (fun p _ => hle p) ⟨(a, b), Finset.mem_univ _, hlt_ab⟩
          have hlog : (1 - α) * (n : ℝ) <
              Real.logb 2 (∑ a', ∑ b', (pauliProb ψ a' b') ^ α) := by
            calc (1 - α) * (n : ℝ) = Real.logb 2 ((2 ^ n : ℝ) ^ (1 - α)) := by
                  rw [Real.logb_rpow_eq_mul_logb_of_pos (by positivity), Real.logb_pow,
                    logb_two_two, mul_one]
              _ < Real.logb 2 (∑ a', ∑ b', (pauliProb ψ a' b') ^ α) :=
                  Real.logb_lt_logb (by norm_num) (Real.rpow_pos_of_pos (by positivity) _) hsum_gt
          have hpos1 : 0 < 1 - α := by linarith
          have := mul_lt_mul_of_pos_left hlog (show 0 < 1 / (1 - α) by positivity)
          rw [← mul_assoc, one_div_mul_cancel (ne_of_gt hpos1), one_mul] at this
          linarith
        · have hle : ∀ p : (Fin n → Bool) × (Fin n → Bool),
              (pauliProb ψ p.1 p.2) ^ α ≤ ((2 ^ n : ℝ)⁻¹) ^ (α - 1) * pauliProb ψ p.1 p.2 := by
            intro p
            by_cases hp : pauliProb ψ p.1 p.2 = 0
            · rw [hp, mul_zero, Real.zero_rpow (ne_of_gt hαpos)]
            · have hppos : 0 < pauliProb ψ p.1 p.2 :=
                lt_of_le_of_ne (pauliProb_nonneg ψ p.1 p.2) (Ne.symm hp)
              have hpow : (pauliProb ψ p.1 p.2) ^ (α - 1) ≤ ((2 ^ n : ℝ)⁻¹) ^ (α - 1) :=
                Real.rpow_le_rpow (le_of_lt hppos) (pauliProb_le_inv_pow ψ p.1 p.2) (by linarith)
              calc (pauliProb ψ p.1 p.2) ^ α
                  = (pauliProb ψ p.1 p.2) ^ (α - 1) * pauliProb ψ p.1 p.2 :=
                    (rpow_sub_one_mul_self hppos).symm
                _ ≤ ((2 ^ n : ℝ)⁻¹) ^ (α - 1) * pauliProb ψ p.1 p.2 :=
                    mul_le_mul_of_nonneg_right hpow (le_of_lt hppos)
          have hlt_ab : (pauliProb ψ a b) ^ α <
              ((2 ^ n : ℝ)⁻¹) ^ (α - 1) * pauliProb ψ a b := by
            have hpow : (pauliProb ψ a b) ^ (α - 1) < ((2 ^ n : ℝ)⁻¹) ^ (α - 1) :=
              Real.rpow_lt_rpow (le_of_lt hpos) hlt_inv (by linarith)
            calc (pauliProb ψ a b) ^ α
                = (pauliProb ψ a b) ^ (α - 1) * pauliProb ψ a b :=
                  (rpow_sub_one_mul_self hpos).symm
              _ < ((2 ^ n : ℝ)⁻¹) ^ (α - 1) * pauliProb ψ a b :=
                  mul_lt_mul_of_pos_right hpow hpos
          have hsum_lt : (∑ a', ∑ b', (pauliProb ψ a' b') ^ α) < (2 ^ n : ℝ) ^ (1 - α) := by
            rw [← Fintype.sum_prod_type']
            calc ∑ p : (Fin n → Bool) × (Fin n → Bool), (pauliProb ψ p.1 p.2) ^ α
                < ∑ p : (Fin n → Bool) × (Fin n → Bool),
                    ((2 ^ n : ℝ)⁻¹) ^ (α - 1) * pauliProb ψ p.1 p.2 :=
                  Finset.sum_lt_sum (fun p _ => hle p) ⟨(a, b), Finset.mem_univ _, hlt_ab⟩
              _ = (2 ^ n : ℝ) ^ (1 - α) := by
                  rw [← Finset.mul_sum, Fintype.sum_prod_type, sum_pauliProb_eq_one, mul_one,
                    Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_sub]
          have hlog : Real.logb 2 (∑ a', ∑ b', (pauliProb ψ a' b') ^ α) < (1 - α) * (n : ℝ) := by
            calc Real.logb 2 (∑ a', ∑ b', (pauliProb ψ a' b') ^ α)
                < Real.logb 2 ((2 ^ n : ℝ) ^ (1 - α)) :=
                  Real.logb_lt_logb (by norm_num) (sum_pauliProb_rpow_pos α ψ) hsum_lt
              _ = (1 - α) * (n : ℝ) := by
                  rw [Real.logb_rpow_eq_mul_logb_of_pos (by positivity), Real.logb_pow,
                    logb_two_two, mul_one]
          have hneg1 : 1 - α < 0 := by linarith
          have := mul_lt_mul_of_neg_left hlog (show 1 / (1 - α) < 0 by
            rw [one_div]; exact inv_lt_zero.mpr hneg1)
          rw [← mul_assoc, one_div_mul_cancel (ne_of_lt hneg1), one_mul] at this
          linarith
  · intro hψ
    rcases (isStabilizerState_iff ψ).mp hψ with ⟨C, hC, c, hc, hvec⟩
    have heq : ψ = smulPhase c hc (actGate C (zeroState n)) := by
      ext y; simp only [smulPhase_vec, actGate_vec, zeroState_vec]
      exact congrArg (fun v : Qubits n => v.ofLp y) hvec
    rw [heq, stabilizerRenyiEntropy_smulPhase, stabilizerRenyiEntropy_actGate_clifford α hC]
    have hprob0 : ∀ a b : Fin n → Bool,
        pauliProb (zeroState n) a b = if a = 0 then (2 ^ n : ℝ)⁻¹ else 0 := by
      intro a b
      rw [pauliProb_eq]
      have hexp : pauliExpect (zeroState n) a b = if a = 0 then 1 else 0 := by
        rw [pauliExpect_eq_re_trace, zeroState_vec, trace_pureState_mul_eq_inner]
        have hmul : (hermPauli a b *ᵥ (ket (fun _ : Fin n => false)).ofLp) (fun _ => false) =
            if a = 0 then 1 else 0 := by
          rw [mulVec, dotProduct, Finset.sum_eq_single (fun _ => false) (fun z _ hz => by
            rw [ket_apply, ite_eq_right hz, mul_zero]) (by simp)]
          rw [ket_apply, ite_eq_left rfl, mul_one, hermPauli_apply]
          have hiff : ((fun _ : Fin n => false) = (fun _ => false) + a) ↔ a = 0 := by
            constructor
            · intro h; funext i; have := congrFun h i
              simpa [bool_add_eq''', bool_zero_eq'''] using this.symm
            · intro ha; rw [ha, add_zero]
          rw [if_congr hiff rfl rfl]
          by_cases ha : a = 0
          · subst ha
            have hdot : b ⬝ᵥ (fun _ : Fin n => false) = false := by
              simp [dotProduct, bool_mul_eq''']
            rw [ite_eq_left rfl, ite_eq_left rfl, bitOverlapCount_zero_left, pow_zero, one_mul,
              hdot, signVal_false, Complex.ofReal_one]
          · rw [ite_eq_right ha, ite_eq_right ha]
        rw [dotProduct, Finset.sum_eq_single (fun _ => false) (fun z _ hz => by
          simp [ket_apply, hz]) (by simp)]
        simp only [Pi.star_apply, ket_apply, ↓reduceIte, star_one, one_mul, hmul]
        split_ifs <;> simp
      rw [hexp]; split_ifs <;> simp [one_div]
    by_cases h0 : α = 0
    · subst h0
      rw [stabilizerRenyiEntropy_zero]
      have hfilt : (Finset.univ.filter fun p : (Fin n → Bool) × (Fin n → Bool) =>
          pauliProb (zeroState n) p.1 p.2 ≠ 0) =
          Finset.univ.image (fun b : Fin n → Bool => ((0 : Fin n → Bool), b)) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq,
          hprob0]
        by_cases ha : a = 0
        · subst ha; simp
        · simp [ha, Ne.symm ha]
      rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
        Finset.card_univ, Fintype.card_pi, Fintype.card_bool]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow,
        Nat.cast_ofNat, Real.logb_pow, logb_two_two, mul_one, sub_self]
    · by_cases h1 : α = 1
      · subst h1
        rw [stabilizerRenyiEntropy_one]
        simp_rw [hprob0]
        rw [Finset.sum_eq_single 0 (fun a _ ha => Finset.sum_eq_zero fun b _ => by simp [ha])
          (by simp)]
        simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
          Fintype.card_bool, Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
          Nat.cast_ofNat, Real.logb_inv, Real.logb_pow, logb_two_two, mul_one]
        have hnz : (2 ^ n : ℝ) ≠ 0 := by positivity
        field_simp [hnz]
        ring
      · have hαpos : 0 < α := lt_of_le_of_ne hα (Ne.symm h0)
        rw [stabilizerRenyiEntropy_eq_of_ne h0 h1]
        simp_rw [hprob0]
        rw [Finset.sum_eq_single 0 (fun a _ ha => Finset.sum_eq_zero fun b _ => by
          simp [ha, Real.zero_rpow (ne_of_gt hαpos)]) (by simp)]
        simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
          Fintype.card_bool, Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
          Nat.cast_ofNat]
        have hprod : (2 ^ n : ℝ) * ((2 ^ n : ℝ)⁻¹) ^ α = (2 ^ n : ℝ) ^ (1 - α) := by
          rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
          calc (2 ^ n : ℝ) * (2 ^ n : ℝ) ^ (-α)
              = (2 ^ n : ℝ) ^ (1 : ℝ) * (2 ^ n : ℝ) ^ (-α) := by rw [Real.rpow_one]
            _ = (2 ^ n : ℝ) ^ (1 + (-α)) := (Real.rpow_add (by positivity) 1 (-α)).symm
            _ = (2 ^ n : ℝ) ^ (1 - α) := by rw [sub_eq_add_neg]
        rw [hprod, Real.logb_rpow_eq_mul_logb_of_pos (by positivity), Real.logb_pow,
          logb_two_two, mul_one]
        have hsub : (1 - α : ℝ) ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
        field_simp [hsub]
        ring

end Papers.arxiv_2409_06659
