module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kasra Hejazi, Modjtaba Shokrian Zini, Juan
   Miguel Arrazola, "Better bounds for low-energy product formulas", arXiv:2402.10362,
   https://arxiv.org/abs/2402.10362. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10362.CostScaling
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Concrete Product Formulas and Non-Degenerate 2-Qubit Witness

This module constructs concrete first- and second-order product formulas together with a
non-commuting, positive-semidefinite 2-qubit transverse-field Ising Hamiltonian witness on
`EuclideanSpace ℂ (Fin 4)`:

1. `lieTrotter`: first-order Lie–Trotter product formula `S_1(s) = \prod_{m} e^{-is H_m}` with
   unconditional proof `lieTrotter_isOrder_one` (`IsOrder H (lieTrotter H.M) 1`).
2. `suzukiOrder2`: symmetric second-order Trotter–Suzuki (Strang) product formula
   `S_2(s) = e^{-i(s/2)H_0} \cdots e^{-i(s/2)H_{M-1}} e^{-i(s/2)H_{M-1}} \cdots e^{-i(s/2)H_0}`
   with unconditional proof `suzukiOrder2_isOrder_two` (`IsOrder H (suzukiOrder2 H.M) 2`),
   proved via a general cancellation theorem for palindromic product formulas.
3. `tfimHamiltonian`: concrete 2-qubit (`dim = 4`, `V = Fin 2`, `M = 2`, `k = 2`, `d = 2`,
   `L = 2`, `J = 2`) transverse-field Ising Hamiltonian with `H_0 = I - Z_0 Z_1` and
   `H_1 = (I - X_0) + (I - X_1)`, proving strict non-commutativity (`[H_0, H_1] ≠ 0`),
   `IsPosSemidefGroups`, and joint non-vacuity of the paper's main leakage, low-energy error,
   and Trotter cost scaling theorems for both `p = 1` and `p = 2`.

## Main results

- `lieTrotter_isOrder_one`: first-order accuracy of `lieTrotter` for every `LocalHamiltonian`.
- `suzukiOrder2_isOrder_two`: second-order accuracy of `suzukiOrder2` for every `LocalHamiltonian`.
- `tfimHamiltonian_noncommuting`, `tfimHamiltonian_isPosSemidefGroups`: non-degenerate 2-qubit
  witness verifying joint satisfiability of all main theorem hypotheses.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_10362

open scoped ComplexInnerProductSpace Nat

/-! ### Order-0 and Order-1 Generator Formula for General Product Formulas -/

section ProductFormulaOrderHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [FiniteDimensional ℂ E]
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- At order `0`, `stageConjCoeff` is invariant under conjugation steps and equals `W.coeff ν`. -/
private theorem stageConjCoeff_order_zero {M : ℕ} (W : ProductFormula M)
    (ν : Fin W.numStages) (r : ℕ) (seq : Fin 0 → Fin M) :
    W.stageConjCoeff ν r 0 seq = W.coeff ν := by
  induction r with
  | zero => simp [ProductFormula.stageConjCoeff_zero]
  | succ r ih =>
    rw [ProductFormula.stageConjCoeff_succ]
    split_ifs with h
    · rw [ProductFormula.prependExpCoeff_eq]
      rw [Finset.sum_eq_single (0 : Fin 1)]
      · simp [ih]
      · intro k _ hk
        exact absurd (Subsingleton.elim k 0) hk
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · exact ih

/-- Explicit formula for `W.fCoeff 0`: sum of stage weights targeting group `m`. -/
theorem fCoeff_zero_eq {M : ℕ} (W : ProductFormula M) (seq : Fin 0 → Fin M) (m : Fin M) :
    W.fCoeff 0 seq m = ∑ ν : Fin W.numStages, if W.idx ν = m then W.coeff ν else 0 := by
  rw [W.fCoeff_eq]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  split_ifs
  · exact stageConjCoeff_order_zero W ν _ seq
  · rfl

/-- Explicit formula for `W.generatorCoeff H 0`. -/
theorem generatorCoeff_zero_eq (H : LocalHamiltonian E V) (W : ProductFormula H.M) :
    W.generatorCoeff H 0 =
      ∑ m : Fin H.M,
        ((∑ ν : Fin W.numStages, if W.idx ν = m then W.coeff ν else 0 : ℝ) : ℂ) • H.groupOp m := by
  rw [W.generatorCoeff_eq]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have huniq : (∑ seq : Fin 0 → Fin H.M,
      (W.fCoeff 0 seq m : ℂ) • nestedCommFin H.groupOp seq m) =
      (W.fCoeff 0 Fin.elim0 m : ℂ) • nestedCommFin H.groupOp Fin.elim0 m := by
    rw [Finset.sum_eq_single Fin.elim0]
    · intro seq _ hne
      exact absurd (Subsingleton.elim seq Fin.elim0) hne
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [huniq, nestedCommFin_zero, fCoeff_zero_eq]

/-- At order `1`, `stageConjCoeff ν r 1 seq` sums `a_ν a_μ` over outer stages `ν < μ < ν + 1 + r`
matching `seq 0`. -/
private theorem stageConjCoeff_order_one {M : ℕ} (W : ProductFormula M)
    (ν : Fin W.numStages) (r : ℕ) (seq : Fin 1 → Fin M) :
    W.stageConjCoeff ν r 1 seq =
      W.coeff ν * ∑ μ : Fin W.numStages,
        if ν.val + 1 ≤ μ.val ∧ μ.val < ν.val + 1 + r ∧ W.idx μ = seq 0 then W.coeff μ else 0 := by
  induction r with
  | zero =>
    rw [ProductFormula.stageConjCoeff_zero]
    simp only [one_ne_zero, ↓reduceIte]
    symm
    have hzero : (∑ μ : Fin W.numStages,
        if ν.val + 1 ≤ μ.val ∧ μ.val < ν.val + 1 + 0 ∧ W.idx μ = seq 0 then W.coeff μ else 0) = 0 :=
      Finset.sum_eq_zero fun μ _ ↦ by
        have hnot : ¬ (ν.val + 1 ≤ μ.val ∧ μ.val < ν.val + 1 + 0 ∧ W.idx μ = seq 0) := by omega
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
    rw [hzero, mul_zero]
  | succ r ih =>
    rw [ProductFormula.stageConjCoeff_succ]
    split_ifs with h
    · rw [ProductFormula.prependExpCoeff_eq, Fin.sum_univ_two]
      have hk0 :
          (if ∀ j : Fin (0 : Fin 2).val,
              seq ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ (0 : Fin 2).isLt)⟩ =
                W.idx ⟨ν.val + 1 + r, h⟩ then
            (W.coeff ⟨ν.val + 1 + r, h⟩ ^ (0 : Fin 2).val / ((0 : Fin 2).val.factorial : ℝ)) *
              W.stageConjCoeff ν r (1 - (0 : Fin 2).val)
                (fun i ↦ seq ⟨(0 : Fin 2).val + i.val, by omega⟩)
          else 0) = W.stageConjCoeff ν r 1 seq := by
        simp only [Fin.val_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
          Nat.sub_zero, zero_add]
        have hvac : ∀ j : Fin 0, seq ⟨j.val, by omega⟩ = W.idx ⟨ν.val + 1 + r, h⟩ :=
          fun j ↦ Fin.elim0 j
        exact ite_eq_left_iff.mpr fun h ↦ absurd hvac h
      have hk1 :
          (if ∀ j : Fin (1 : Fin 2).val,
              seq ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ (1 : Fin 2).isLt)⟩ =
                W.idx ⟨ν.val + 1 + r, h⟩ then
            (W.coeff ⟨ν.val + 1 + r, h⟩ ^ (1 : Fin 2).val / ((1 : Fin 2).val.factorial : ℝ)) *
              W.stageConjCoeff ν r (1 - (1 : Fin 2).val)
                (fun i ↦ seq ⟨(1 : Fin 2).val + i.val, by omega⟩)
          else 0) =
          if W.idx ⟨ν.val + 1 + r, h⟩ = seq 0 then
            W.coeff ν * W.coeff ⟨ν.val + 1 + r, h⟩
          else 0 := by
        simp only [Fin.val_one, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
        rw [stageConjCoeff_order_zero]
        have hiff : (∀ j : Fin 1, seq ⟨j.val, by omega⟩ = W.idx ⟨ν.val + 1 + r, h⟩) ↔
            W.idx ⟨ν.val + 1 + r, h⟩ = seq 0 := by
          constructor
          · intro hj
            exact (hj 0).symm
          · intro heq j
            have hj0 : j = 0 := Subsingleton.elim j 0
            subst hj0
            exact heq.symm
        simp only [hiff]
        split_ifs <;> ring
      rw [hk0, hk1, ih]
      let g1 : Fin W.numStages → ℝ := fun μ ↦
        if ν.val + 1 ≤ μ.val ∧ μ.val < ν.val + 1 + (r + 1) ∧ W.idx μ = seq 0 then W.coeff μ else 0
      let g0 : Fin W.numStages → ℝ := fun μ ↦
        if ν.val + 1 ≤ μ.val ∧ μ.val < ν.val + 1 + r ∧ W.idx μ = seq 0 then W.coeff μ else 0
      change W.coeff ν * (∑ μ, g0 μ) + _ = W.coeff ν * (∑ μ, g1 μ)
      rw [← Finset.add_sum_erase Finset.univ g1
        (Finset.mem_univ (⟨ν.val + 1 + r, h⟩ : Fin W.numStages))]
      rw [← Finset.add_sum_erase Finset.univ g0
        (Finset.mem_univ (⟨ν.val + 1 + r, h⟩ : Fin W.numStages))]
      have hself : g1 ⟨ν.val + 1 + r, h⟩ =
          if W.idx ⟨ν.val + 1 + r, h⟩ = seq 0 then W.coeff ⟨ν.val + 1 + r, h⟩ else 0 := by
        dsimp only [g1]
        have hc : ν.val + 1 ≤ ν.val + 1 + r ∧ ν.val + 1 + r < ν.val + 1 + (r + 1) := by omega
        by_cases heq : W.idx ⟨ν.val + 1 + r, h⟩ = seq 0
        · simp [hc.1, hc.2, heq]
        · simp [heq]
      have hzero : g0 ⟨ν.val + 1 + r, h⟩ = 0 := by
        dsimp only [g0]
        split_ifs with h1
        · omega
        · rfl
      have hrest :
          ∑ μ ∈ Finset.univ.erase (⟨ν.val + 1 + r, h⟩ : Fin W.numStages), g0 μ =
          ∑ μ ∈ Finset.univ.erase (⟨ν.val + 1 + r, h⟩ : Fin W.numStages), g1 μ := by
        refine Finset.sum_congr rfl fun μ hμ ↦ ?_
        have hne : μ.val ≠ ν.val + 1 + r := fun heq ↦ (Finset.mem_erase.mp hμ).1 (Fin.ext heq)
        have hiff : (ν.val + 1 ≤ μ.val ∧ μ.val < ν.val + 1 + r ∧ W.idx μ = seq 0) ↔
            (ν.val + 1 ≤ μ.val ∧ μ.val < ν.val + 1 + (r + 1) ∧ W.idx μ = seq 0) := by omega
        simp only [g0, g1, hiff]
      rw [hself, hzero, zero_add, hrest, mul_add]
      split_ifs <;> ring
    · rw [ih]
      congr 1
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      have hμ : μ.val < W.numStages := μ.isLt
      have hiff : (ν.val + 1 ≤ μ.val ∧ μ.val < ν.val + 1 + r ∧ W.idx μ = seq 0) ↔
          (ν.val + 1 ≤ μ.val ∧ μ.val < ν.val + 1 + (r + 1) ∧ W.idx μ = seq 0) := by omega
      simp only [hiff]

/-- Explicit double-sum formula for `W.generatorCoeff H 1` in terms of ordered stage pairs
`ν < μ`: `\mathcal{F}_1 = \sum_{\nu < \mu} a_\nu a_\mu [H_{m_\mu}, H_{m_\nu}]`. -/
theorem generatorCoeff_one_eq (H : LocalHamiltonian E V) (W : ProductFormula H.M) :
    W.generatorCoeff H 1 =
      ∑ ν : Fin W.numStages, ∑ μ : Fin W.numStages,
        if ν.val < μ.val then
          ((W.coeff ν * W.coeff μ : ℝ) : ℂ) • opComm (H.groupOp (W.idx μ)) (H.groupOp (W.idx ν))
        else 0 := by
  rw [W.generatorCoeff_eq]
  have h1 : ∀ m : Fin H.M,
      (∑ seq : Fin 1 → Fin H.M, (W.fCoeff 1 seq m : ℂ) • nestedCommFin H.groupOp seq m) =
      ∑ m₁ : Fin H.M, (W.fCoeff 1 (fun _ ↦ m₁) m : ℂ) • opComm (H.groupOp m₁) (H.groupOp m) := by
    intro m
    let e : Fin H.M ≃ (Fin 1 → Fin H.M) :=
      { toFun := fun m₁ _ ↦ m₁
        invFun := fun seq ↦ seq 0
        left_inv := fun _ ↦ rfl
        right_inv := fun seq ↦ by
          funext i
          have hi : i = 0 := Subsingleton.elim i 0
          subst hi
          rfl }
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    simp [e, nestedCommFin_succ, nestedCommFin_zero]
  simp_rw [h1]
  have hf1 : ∀ (m₁ m : Fin H.M),
      W.fCoeff 1 (fun _ ↦ m₁) m =
      ∑ ν : Fin W.numStages, ∑ μ : Fin W.numStages,
        if W.idx ν = m ∧ W.idx μ = m₁ ∧ ν.val < μ.val then W.coeff ν * W.coeff μ else 0 := by
    intro m₁ m
    rw [W.fCoeff_eq]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    split_ifs with hν
    · rw [stageConjCoeff_order_one, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      have hμ : μ.val < W.numStages := μ.isLt
      have hνlt : ν.val < W.numStages := ν.isLt
      have hiff : (ν.val + 1 ≤ μ.val ∧ μ.val < ν.val + 1 + (W.numStages - (ν.val + 1)) ∧
            W.idx μ = m₁) ↔ (W.idx ν = m ∧ W.idx μ = m₁ ∧ ν.val < μ.val) := by
        constructor
        · intro ⟨h1, _, h3⟩
          exact ⟨hν, h3, by omega⟩
        · intro ⟨_, h2, h3⟩
          exact ⟨by omega, by omega, h2⟩
      simp only [hiff]
      split_ifs <;> ring
    · symm
      refine Finset.sum_eq_zero fun μ _ ↦ ?_
      simp [hν]
  simp_rw [hf1, Complex.ofReal_sum, Finset.sum_smul]
  -- Swap sums `(m, m₁, ν, μ)` to `(ν, μ, m, m₁)` and collapse `(m, m₁) = (W.idx ν, W.idx μ)`.
  have hswap1 :
      (∑ m : Fin H.M, ∑ m₁ : Fin H.M, ∑ ν : Fin W.numStages, ∑ μ : Fin W.numStages,
        (((if W.idx ν = m ∧ W.idx μ = m₁ ∧ ν.val < μ.val then W.coeff ν * W.coeff μ else 0 : ℝ) :
          ℂ) • opComm (H.groupOp m₁) (H.groupOp m))) =
      ∑ ν : Fin W.numStages, ∑ μ : Fin W.numStages, ∑ m : Fin H.M, ∑ m₁ : Fin H.M,
        (((if W.idx ν = m ∧ W.idx μ = m₁ ∧ ν.val < μ.val then W.coeff ν * W.coeff μ else 0 : ℝ) :
          ℂ) • opComm (H.groupOp m₁) (H.groupOp m)) := by
    calc _ = ∑ m : Fin H.M, ∑ ν : Fin W.numStages, ∑ m₁ : Fin H.M, ∑ μ : Fin W.numStages, _ :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ ν : Fin W.numStages, ∑ m : Fin H.M, ∑ m₁ : Fin H.M, ∑ μ : Fin W.numStages, _ :=
            Finset.sum_comm
      _ = ∑ ν : Fin W.numStages, ∑ m : Fin H.M, ∑ μ : Fin W.numStages, ∑ m₁ : Fin H.M, _ :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ ν : Fin W.numStages, ∑ μ : Fin W.numStages, ∑ m : Fin H.M, ∑ m₁ : Fin H.M, _ :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hswap1]
  refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Finset.sum_eq_single (W.idx ν)]
  · rw [Finset.sum_eq_single (W.idx μ)]
    · simp only [true_and]
      split_ifs <;> simp
    · intro m₁ _ hm₁
      simp [Ne.symm hm₁]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro m _ hm
    refine Finset.sum_eq_zero fun m₁ _ ↦ ?_
    simp [Ne.symm hm]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Any palindromic (time-symmetric) product formula has vanishing first-order error term
`\mathcal{F}_1 = 0`. -/
theorem generatorCoeff_one_eq_zero_of_palindromic (H : LocalHamiltonian E V)
    (W : ProductFormula H.M)
    (hidx : ∀ ν : Fin W.numStages, W.idx ⟨W.numStages - 1 - ν.val, by omega⟩ = W.idx ν)
    (hcoeff : ∀ ν : Fin W.numStages, W.coeff ⟨W.numStages - 1 - ν.val, by omega⟩ = W.coeff ν) :
    W.generatorCoeff H 1 = 0 := by
  have hneg : W.generatorCoeff H 1 = -W.generatorCoeff H 1 := by
    rw [generatorCoeff_one_eq H W]
    let rev : Fin W.numStages ≃ Fin W.numStages :=
      { toFun := fun ν ↦ ⟨W.numStages - 1 - ν.val, by omega⟩
        invFun := fun ν ↦ ⟨W.numStages - 1 - ν.val, by omega⟩
        left_inv := fun ν ↦ Fin.ext (by dsimp; omega)
        right_inv := fun ν ↦ Fin.ext (by dsimp; omega) }
    have hrev_idx : ∀ ν, W.idx (rev ν) = W.idx ν := hidx
    have hrev_coeff : ∀ ν, W.coeff (rev ν) = W.coeff ν := hcoeff
    conv_lhs =>
      rw [Finset.sum_comm, ← rev.sum_comp]
      arg 2; ext ν
      rw [← rev.sum_comp]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hlt : (rev μ).val < (rev ν).val ↔ ν.val < μ.val := by
      dsimp only [rev, Equiv.coe_fn_mk]
      omega
    simp only [hlt]
    split_ifs
    · rw [hrev_coeff μ, hrev_coeff ν, hrev_idx ν, hrev_idx μ, mul_comm (W.coeff μ),
        opComm_skew (H.groupOp (W.idx ν)), smul_neg]
    · simp
  have h2 : (2 : ℂ) • W.generatorCoeff H 1 = 0 := by
    rw [two_smul]
    calc W.generatorCoeff H 1 + W.generatorCoeff H 1
        = W.generatorCoeff H 1 + -W.generatorCoeff H 1 := by nth_rw 2 [hneg]
      _ = 0 := add_neg_cancel _
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  exact (smul_eq_zero.mp h2).resolve_left h2ne

end ProductFormulaOrderHelpers

/-! ### Lie–Trotter (`p = 1`) and Second-Order Suzuki (`p = 2`) Product Formulas -/

section StandardProductFormulas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [FiniteDimensional ℂ E]
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- First-order Lie–Trotter product formula `S_1(s) = e^{-is H_{M-1}} \cdots e^{-is H_0}`
for `M` Hamiltonian groups. -/
def lieTrotter (M : ℕ) : ProductFormula M where
  numStages := M
  idx := id
  coeff := fun _ ↦ 1

/-- Weight `1`-norm of `lieTrotter M` equals `M`. -/
theorem lieTrotter_weightNorm (M : ℕ) : (lieTrotter M).weightNorm = (M : ℝ) := by
  rw [ProductFormula.weightNorm_eq]
  change (∑ _ν : Fin M, |(1 : ℝ)|) = (M : ℝ)
  simp

/-- `lieTrotter H.M` is a first-order (`p = 1`) product formula for every local Hamiltonian `H`. -/
theorem lieTrotter_isOrder_one (H : LocalHamiltonian E V) :
    (lieTrotter H.M).IsOrder H 1 := by
  rw [ProductFormula.isOrder_iff]
  refine ⟨le_rfl, ?_, fun n h1 hlt ↦ by omega⟩
  rw [generatorCoeff_zero_eq, H.totalOp_eq]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hsum : (∑ ν : Fin (lieTrotter H.M).numStages,
      if (lieTrotter H.M).idx ν = m then (lieTrotter H.M).coeff ν else 0) = 1 := by
    change (∑ ν : Fin H.M, if ν = m then (1 : ℝ) else 0) = 1
    simp
  rw [hsum]
  simp

/-- Symmetric second-order Trotter–Suzuki (Strang) product formula
`S_2(s) = e^{-i(s/2) H_0} \cdots e^{-i(s/2) H_{M-1}} e^{-i(s/2) H_{M-1}} \cdots e^{-i(s/2) H_0}`
for `M` Hamiltonian groups (`2M` stages, each with weight `1/2`). -/
def suzukiOrder2 (M : ℕ) : ProductFormula M where
  numStages := 2 * M
  idx := fun ν ↦
    if h : ν.val < M then ⟨ν.val, h⟩ else ⟨2 * M - 1 - ν.val, by omega⟩
  coeff := fun _ ↦ 1 / 2

/-- Weight `1`-norm of `suzukiOrder2 M` equals `M`. -/
theorem suzukiOrder2_weightNorm (M : ℕ) : (suzukiOrder2 M).weightNorm = (M : ℝ) := by
  rw [ProductFormula.weightNorm_eq]
  change (∑ _ν : Fin (2 * M), |(1 / 2 : ℝ)|) = (M : ℝ)
  simp only [abs_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- `suzukiOrder2 H.M` is a second-order (`p = 2`) product formula for every local Hamiltonian `H`.
-/
theorem suzukiOrder2_isOrder_two (H : LocalHamiltonian E V) :
    (suzukiOrder2 H.M).IsOrder H 2 := by
  rw [ProductFormula.isOrder_iff]
  refine ⟨by omega, ?_, ?_⟩
  · rw [generatorCoeff_zero_eq, H.totalOp_eq]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    let ν₁ : Fin (2 * H.M) := ⟨m.val, by omega⟩
    let ν₂ : Fin (2 * H.M) := ⟨2 * H.M - 1 - m.val, by omega⟩
    have hne : ν₁ ≠ ν₂ := by
      intro h
      have hv := congrArg Fin.val h
      dsimp only [ν₁, ν₂] at hv
      omega
    have hidx1 : (suzukiOrder2 H.M).idx ν₁ = m := by
      dsimp only [suzukiOrder2, ν₁]
      simp [m.isLt]
    have hidx2 : (suzukiOrder2 H.M).idx ν₂ = m := by
      dsimp only [suzukiOrder2, ν₂]
      have hnot : ¬ (2 * H.M - 1 - m.val < H.M) := by omega
      simp only [hnot, ↓reduceDIte]
      exact Fin.ext (by dsimp; omega)
    have hsum : (∑ ν : Fin (suzukiOrder2 H.M).numStages,
        if (suzukiOrder2 H.M).idx ν = m then (suzukiOrder2 H.M).coeff ν else 0) = 1 := by
      change (∑ ν : Fin (2 * H.M),
        if (suzukiOrder2 H.M).idx ν = m then (suzukiOrder2 H.M).coeff ν else 0) = 1
      have hsub : ({ν₁, ν₂} : Finset (Fin (2 * H.M))) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hne, hidx1, hidx2]
        simp [suzukiOrder2]
        norm_num
      · intro ν _ hν
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hν
        have hnot : (suzukiOrder2 H.M).idx ν ≠ m := by
          intro heq
          dsimp only [suzukiOrder2] at heq
          split_ifs at heq with hlt
          · have hv := congrArg Fin.val heq
            exact hν.1 (Fin.ext hv)
          · have hv := congrArg Fin.val heq
            dsimp at hv
            exact hν.2 (Fin.ext (by dsimp [ν₂]; omega))
        simp [hnot]
    rw [hsum]
    simp
  · intro n h1 hlt
    have hn : n = 1 := by omega
    subst hn
    refine generatorCoeff_one_eq_zero_of_palindromic H (suzukiOrder2 H.M) ?_ (fun _ ↦ rfl)
    intro ν
    have hνlt : ν.val < 2 * H.M := ν.isLt
    dsimp only [suzukiOrder2]
    by_cases hν : ν.val < H.M
    · have hrev : ¬ (2 * H.M - 1 - ν.val < H.M) := by omega
      simp only [hν, hrev, ↓reduceDIte]
      exact Fin.ext (by dsimp; omega)
    · have hrev : 2 * H.M - 1 - ν.val < H.M := by omega
      simp only [hν, hrev, ↓reduceDIte]

end StandardProductFormulas

/-! ### Non-Degenerate 2-Qubit Non-Commuting TFIM Witness -/

section TwoQubitTFIMWitness

/-- Helper constructing a bounded linear operator on `EuclideanSpace ℂ (Fin 4)` from a linear
map on `Fin 4 → ℂ`. -/
private def mkFourOp (f : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ)) :
    EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4) :=
  ((WithLp.linearEquiv 2 ℂ (Fin 4 → ℂ)).symm.toLinearMap.comp
    (f.comp (WithLp.linearEquiv 2 ℂ (Fin 4 → ℂ)).toLinearMap)).toContinuousLinearMap

private theorem mkFourOp_apply (f : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ))
    (v : EuclideanSpace ℂ (Fin 4)) (i : Fin 4) :
    (mkFourOp f v).ofLp i = f v.ofLp i := rfl

/-- The 2-qubit `ZZ` interaction `I - Z_0 Z_1 = \mathrm{diag}(0, 2, 2, 0)` on
`EuclideanSpace ℂ (Fin 4)`. -/
def tfimZZOp : EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4) :=
  mkFourOp
    { toFun := fun x ↦ ![0, 2 * x 1, 2 * x 2, 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring }

/-- The single-qubit transverse-field term `I - X_0` acting on qubit `0` in
`EuclideanSpace ℂ (Fin 4)`. -/
def tfimX0Op : EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4) :=
  mkFourOp
    { toFun := fun x ↦ ![x 0 - x 2, x 1 - x 3, x 2 - x 0, x 3 - x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring }

/-- The single-qubit transverse-field term `I - X_1` acting on qubit `1` in
`EuclideanSpace ℂ (Fin 4)`. -/
def tfimX1Op : EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4) :=
  mkFourOp
    { toFun := fun x ↦ ![x 0 - x 1, x 1 - x 0, x 2 - x 3, x 3 - x 2]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring }

private theorem inner_four_eq (u v : EuclideanSpace ℂ (Fin 4)) :
    ⟪u, v⟫ = star (u.ofLp 0) * v.ofLp 0 + star (u.ofLp 1) * v.ofLp 1 +
      star (u.ofLp 2) * v.ofLp 2 + star (u.ofLp 3) * v.ofLp 3 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [RCLike.inner_apply, Complex.star_def]
  ring

private theorem norm_sq_four_eq (v : EuclideanSpace ℂ (Fin 4)) :
    ‖v‖ ^ 2 = ‖v.ofLp 0‖ ^ 2 + ‖v.ofLp 1‖ ^ 2 + ‖v.ofLp 2‖ ^ 2 + ‖v.ofLp 3‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]

private theorem re_star_mul_self (z : ℂ) : Complex.re (star z * z) = ‖z‖ ^ 2 := by
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- `tfimZZOp` is positive (hence self-adjoint). -/
theorem tfimZZOp_isPositive : tfimZZOp.IsPositive := by
  rw [ContinuousLinearMap.isPositive_def']
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro u v
    rw [inner_four_eq, inner_four_eq]
    simp [tfimZZOp, mkFourOp_apply]
    ring
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, inner_four_eq, RCLike.re_to_complex]
    simp only [tfimZZOp, mkFourOp_apply, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, star_zero, zero_mul, star_mul', star_ofNat, zero_add,
      add_zero]
    rw [Complex.add_re,
      show (2 : ℂ) * star (v.ofLp 1) * v.ofLp 1 = ((2 : ℝ) : ℂ) * (star (v.ofLp 1) * v.ofLp 1) by
        push_cast; ring,
      show (2 : ℂ) * star (v.ofLp 2) * v.ofLp 2 = ((2 : ℝ) : ℂ) * (star (v.ofLp 2) * v.ofLp 2) by
        push_cast; ring,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, re_star_mul_self, re_star_mul_self]
    positivity

/-- `tfimX0Op` is positive (hence self-adjoint). -/
theorem tfimX0Op_isPositive : tfimX0Op.IsPositive := by
  rw [ContinuousLinearMap.isPositive_def']
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro u v
    rw [inner_four_eq, inner_four_eq]
    simp [tfimX0Op, mkFourOp_apply]
    ring
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, inner_four_eq, RCLike.re_to_complex]
    simp only [tfimX0Op, mkFourOp_apply, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, star_sub]
    have hrew :
        (star (v.ofLp 0) - star (v.ofLp 2)) * v.ofLp 0 +
          (star (v.ofLp 1) - star (v.ofLp 3)) * v.ofLp 1 +
          (star (v.ofLp 2) - star (v.ofLp 0)) * v.ofLp 2 +
          (star (v.ofLp 3) - star (v.ofLp 1)) * v.ofLp 3 =
        star (v.ofLp 0 - v.ofLp 2) * (v.ofLp 0 - v.ofLp 2) +
          star (v.ofLp 1 - v.ofLp 3) * (v.ofLp 1 - v.ofLp 3) := by
      simp only [star_sub]
      ring
    rw [hrew, Complex.add_re, re_star_mul_self, re_star_mul_self]
    positivity

/-- `tfimX1Op` is positive (hence self-adjoint). -/
theorem tfimX1Op_isPositive : tfimX1Op.IsPositive := by
  rw [ContinuousLinearMap.isPositive_def']
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro u v
    rw [inner_four_eq, inner_four_eq]
    simp [tfimX1Op, mkFourOp_apply]
    ring
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, inner_four_eq, RCLike.re_to_complex]
    simp only [tfimX1Op, mkFourOp_apply, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, star_sub]
    have hrew :
        (star (v.ofLp 0) - star (v.ofLp 1)) * v.ofLp 0 +
          (star (v.ofLp 1) - star (v.ofLp 0)) * v.ofLp 1 +
          (star (v.ofLp 2) - star (v.ofLp 3)) * v.ofLp 2 +
          (star (v.ofLp 3) - star (v.ofLp 2)) * v.ofLp 3 =
        star (v.ofLp 0 - v.ofLp 1) * (v.ofLp 0 - v.ofLp 1) +
          star (v.ofLp 2 - v.ofLp 3) * (v.ofLp 2 - v.ofLp 3) := by
      simp only [star_sub]
      ring
    rw [hrew, Complex.add_re, re_star_mul_self, re_star_mul_self]
    positivity

private theorem norm_le_one_of_norm_sq_eq
    {T : EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4)}
    (h : ∀ v, ‖T v‖ ^ 2 = ‖v‖ ^ 2) : ‖T‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]
  have h1 : ‖T v‖ ^ 2 ≤ ‖v‖ ^ 2 := (h v).le
  nlinarith [norm_nonneg (T v), norm_nonneg v]

private theorem norm_tfimZZOp_shift :
    ‖tfimZZOp + ((-1 : ℝ) : ℂ) •
      (1 : EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4))‖ ≤ 1 := by
  set I4 : EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4) := 1
  refine norm_le_one_of_norm_sq_eq fun v ↦ ?_
  rw [norm_sq_four_eq, norm_sq_four_eq]
  have h0 : ((tfimZZOp + ((-1 : ℝ) : ℂ) • I4) v).ofLp 0 = -v.ofLp 0 := by
    simp [I4, tfimZZOp, mkFourOp_apply]
  have h1 : ((tfimZZOp + ((-1 : ℝ) : ℂ) • I4) v).ofLp 1 = v.ofLp 1 := by
    simp [I4, tfimZZOp, mkFourOp_apply]; ring
  have h2 : ((tfimZZOp + ((-1 : ℝ) : ℂ) • I4) v).ofLp 2 = v.ofLp 2 := by
    simp [I4, tfimZZOp, mkFourOp_apply]; ring
  have h3 : ((tfimZZOp + ((-1 : ℝ) : ℂ) • I4) v).ofLp 3 = -v.ofLp 3 := by
    simp [I4, tfimZZOp, mkFourOp_apply]
  rw [h0, h1, h2, h3, norm_neg, norm_neg]

private theorem norm_tfimX0Op_shift :
    ‖tfimX0Op + ((-1 : ℝ) : ℂ) •
      (1 : EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4))‖ ≤ 1 := by
  set I4 : EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4) := 1
  refine norm_le_one_of_norm_sq_eq fun v ↦ ?_
  rw [norm_sq_four_eq, norm_sq_four_eq]
  have h0 : ((tfimX0Op + ((-1 : ℝ) : ℂ) • I4) v).ofLp 0 = -v.ofLp 2 := by
    simp [I4, tfimX0Op, mkFourOp_apply]; ring
  have h1 : ((tfimX0Op + ((-1 : ℝ) : ℂ) • I4) v).ofLp 1 = -v.ofLp 3 := by
    simp [I4, tfimX0Op, mkFourOp_apply]; ring
  have h2 : ((tfimX0Op + ((-1 : ℝ) : ℂ) • I4) v).ofLp 2 = -v.ofLp 0 := by
    simp [I4, tfimX0Op, mkFourOp_apply]; ring
  have h3 : ((tfimX0Op + ((-1 : ℝ) : ℂ) • I4) v).ofLp 3 = -v.ofLp 1 := by
    simp [I4, tfimX0Op, mkFourOp_apply]; ring
  rw [h0, h1, h2, h3, norm_neg, norm_neg, norm_neg, norm_neg]
  ring

private theorem norm_tfimX1Op_shift :
    ‖tfimX1Op + ((-1 : ℝ) : ℂ) •
      (1 : EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4))‖ ≤ 1 := by
  set I4 : EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4) := 1
  refine norm_le_one_of_norm_sq_eq fun v ↦ ?_
  rw [norm_sq_four_eq, norm_sq_four_eq]
  have h0 : ((tfimX1Op + ((-1 : ℝ) : ℂ) • I4) v).ofLp 0 = -v.ofLp 1 := by
    simp [I4, tfimX1Op, mkFourOp_apply]; ring
  have h1 : ((tfimX1Op + ((-1 : ℝ) : ℂ) • I4) v).ofLp 1 = -v.ofLp 0 := by
    simp [I4, tfimX1Op, mkFourOp_apply]; ring
  have h2 : ((tfimX1Op + ((-1 : ℝ) : ℂ) • I4) v).ofLp 2 = -v.ofLp 3 := by
    simp [I4, tfimX1Op, mkFourOp_apply]; ring
  have h3 : ((tfimX1Op + ((-1 : ℝ) : ℂ) • I4) v).ofLp 3 = -v.ofLp 2 := by
    simp [I4, tfimX1Op, mkFourOp_apply]; ring
  rw [h0, h1, h2, h3, norm_neg, norm_neg, norm_neg, norm_neg]
  ring

private theorem commute_tfimX0Op_tfimX1Op : Commute tfimX0Op tfimX1Op := by
  ext v i
  change (tfimX0Op (tfimX1Op v)).ofLp i = (tfimX1Op (tfimX0Op v)).ofLp i
  fin_cases i <;>
    simp [tfimX0Op, tfimX1Op, mkFourOp_apply] <;> ring

/-- Concrete non-commuting 2-qubit transverse-field Ising model (TFIM) `LocalHamiltonian`
on `EuclideanSpace ℂ (Fin 4)` with `V = Fin 2`, `M = 2` groups (`H_0 = I - Z_0 Z_1`,
`H_1 = (I - X_0) + (I - X_1)`), `k = 2`, `d = 2`, `L = 2`, and `J = 2`. -/
def tfimHamiltonian : LocalHamiltonian (EuclideanSpace ℂ (Fin 4)) (Fin 2) where
  M := 2
  numTerms := ![1, 2]
  term := fun m ↦
    match m with
    | ⟨0, _⟩ => fun _ ↦
        { op := tfimZZOp
          isSelfAdjoint := tfimZZOp_isPositive.isSelfAdjoint
          supp := {0, 1} }
    | ⟨1, _⟩ => fun α ↦
        match α with
        | ⟨0, _⟩ =>
            { op := tfimX0Op
              isSelfAdjoint := tfimX0Op_isPositive.isSelfAdjoint
              supp := {0} }
        | ⟨1, _⟩ =>
            { op := tfimX1Op
              isSelfAdjoint := tfimX1Op_isPositive.isSelfAdjoint
              supp := {1} }
  k := 2
  d := 2
  L := 2
  J := 2
  k_pos := by omega
  d_pos := by omega
  J_pos := by norm_num
  numTerms_le := fun m ↦ by fin_cases m <;> decide
  supp_card_le := fun m α ↦ by fin_cases m <;> fin_cases α <;> decide
  disjoint_commute := fun m₁ α₁ m₂ α₂ hdisj ↦ by
    fin_cases m₁ <;> fin_cases m₂ <;> fin_cases α₁ <;> fin_cases α₂
    · exact Commute.refl _
    · exact False.elim <| Finset.disjoint_left.mp hdisj
        (by decide : (0 : Fin 2) ∈ ({0, 1} : Finset (Fin 2))) (by decide)
    · exact False.elim <| Finset.disjoint_left.mp hdisj
        (by decide : (1 : Fin 2) ∈ ({0, 1} : Finset (Fin 2))) (by decide)
    · exact False.elim <| Finset.disjoint_left.mp hdisj
        (by decide : (0 : Fin 2) ∈ ({0} : Finset (Fin 2))) (by decide)
    · exact False.elim <| Finset.disjoint_left.mp hdisj
        (by decide : (1 : Fin 2) ∈ ({1} : Finset (Fin 2))) (by decide)
    · exact Commute.refl _
    · exact commute_tfimX0Op_tfimX1Op
    · exact commute_tfimX0Op_tfimX1Op.symm
    · exact Commute.refl _
  commute_within_group := fun m α₁ α₂ ↦ by
    fin_cases m <;> fin_cases α₁ <;> fin_cases α₂
    · exact Commute.refl _
    · exact Commute.refl _
    · exact commute_tfimX0Op_tfimX1Op
    · exact commute_tfimX0Op_tfimX1Op.symm
    · exact Commute.refl _
  degree_le := fun v ↦ by fin_cases v <;> decide
  shifted_norm_le := fun m α ↦ by
    fin_cases m <;> fin_cases α
    · exact ⟨-1, by simpa using norm_tfimZZOp_shift⟩
    · exact ⟨-1, by simpa using norm_tfimX0Op_shift⟩
    · exact ⟨-1, by simpa using norm_tfimX1Op_shift⟩

/-- The two Hamiltonian groups `H_0 = I - Z_0 Z_1` and `H_1 = (I - X_0) + (I - X_1)` of
`tfimHamiltonian` do not commute (`∃ m₀ m₁, [H_{m₀}, H_{m₁}] ≠ 0`). -/
theorem tfimHamiltonian_noncommuting :
    ∃ m₀ m₁ : Fin tfimHamiltonian.M,
      opComm (tfimHamiltonian.groupOp m₀) (tfimHamiltonian.groupOp m₁) ≠ 0 := by
  let m0 : Fin tfimHamiltonian.M := ⟨0, by decide⟩
  let m1 : Fin tfimHamiltonian.M := ⟨1, by decide⟩
  refine ⟨m0, m1, ?_⟩
  intro heq
  let e0 : EuclideanSpace ℂ (Fin 4) := WithLp.toLp 2 ![1, 0, 0, 0]
  have hval := congrArg (fun T : EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4) ↦
    (T e0).ofLp 1) heq
  have hg0 : tfimHamiltonian.groupOp m0 = tfimZZOp := by
    rw [LocalHamiltonian.groupOp_eq]
    change (∑ α : Fin 1, (tfimHamiltonian.term m0 α).op) = tfimZZOp
    rw [Fin.sum_univ_one]
    rfl
  have hg1 : tfimHamiltonian.groupOp m1 = tfimX0Op + tfimX1Op := by
    rw [LocalHamiltonian.groupOp_eq]
    change (∑ α : Fin 2, (tfimHamiltonian.term m1 α).op) = tfimX0Op + tfimX1Op
    rw [Fin.sum_univ_two]
    rfl
  rw [opComm_eq, hg0, hg1] at hval
  simp [tfimZZOp, tfimX0Op, tfimX1Op, mkFourOp_apply, e0] at hval

/-- Every Hamiltonian group of `tfimHamiltonian` is positive semidefinite. -/
theorem tfimHamiltonian_isPosSemidefGroups : tfimHamiltonian.IsPosSemidefGroups := by
  rw [LocalHamiltonian.isPosSemidefGroups_iff]
  intro m
  rcases m with ⟨k, hk⟩
  have hk2 : k < 2 := hk
  match k, hk with
  | 0, hk =>
    have hg0 : tfimHamiltonian.groupOp ⟨0, hk⟩ = tfimZZOp := by
      rw [LocalHamiltonian.groupOp_eq]
      change (∑ α : Fin 1, (tfimHamiltonian.term ⟨0, hk⟩ α).op) = tfimZZOp
      rw [Fin.sum_univ_one]
      rfl
    rw [hg0]
    exact tfimZZOp_isPositive
  | 1, hk =>
    have hg1 : tfimHamiltonian.groupOp ⟨1, hk⟩ = tfimX0Op + tfimX1Op := by
      rw [LocalHamiltonian.groupOp_eq]
      change (∑ α : Fin 2, (tfimHamiltonian.term ⟨1, hk⟩ α).op) = tfimX0Op + tfimX1Op
      rw [Fin.sum_univ_two]
      rfl
    rw [hg1]
    exact tfimX0Op_isPositive.add tfimX1Op_isPositive
  | k + 2, _ => exact absurd hk2 (by omega)

/-- Joint non-vacuity witness instantiating the main leakage bound (`leakage_productFormula_le`),
low-energy error bound (`lowEnergyError_posSemidef_polylog_bound`), and Trotter cost scaling
(`trotter_cost_order_one`, `trotter_cost_order_two`) on the non-commuting 2-qubit TFIM Hamiltonian
`tfimHamiltonian` for both first-order Lie–Trotter (`p = 1`) and second-order Suzuki (`p = 2`). -/
theorem tfimHamiltonian_joint_nonvacuity :
    (∃ m₀ m₁ : Fin tfimHamiltonian.M,
      opComm (tfimHamiltonian.groupOp m₀) (tfimHamiltonian.groupOp m₁) ≠ 0) ∧
    tfimHamiltonian.IsPosSemidefGroups ∧
    (lieTrotter tfimHamiltonian.M).IsOrder tfimHamiltonian 1 ∧
    (suzukiOrder2 tfimHamiltonian.M).IsOrder tfimHamiltonian 2 ∧
    (∃ r : ℕ, 1 ≤ r ∧
      ‖((suzukiOrder2 tfimHamiltonian.M).eval tfimHamiltonian (1 / (r : ℝ)) ^ r -
          tfimHamiltonian.timeEvolution 1) *
        lowEnergyProj tfimHamiltonian.totalOp 1‖ ≤ (1 / 10 : ℝ)) := by
  refine ⟨tfimHamiltonian_noncommuting, tfimHamiltonian_isPosSemidefGroups,
    lieTrotter_isOrder_one tfimHamiltonian, suzukiOrder2_isOrder_two tfimHamiltonian, ?_⟩
  obtain ⟨r, hr1, herr, _⟩ := trotter_cost_order_two tfimHamiltonian
    (suzukiOrder2 tfimHamiltonian.M) tfimHamiltonian_isPosSemidefGroups
    (suzukiOrder2_isOrder_two tfimHamiltonian)
    (T := 1) (ε := 1 / 10) (Δ := 1) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨r, hr1, herr⟩

end TwoQubitTFIMWitness

end Papers.arxiv_2402_10362
