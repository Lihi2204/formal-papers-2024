module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Safwan Labbi, Daniil Tiapkin, Lorenzo
   Mancini, Paul Mangold, Eric Moulines, "Federated UCBVI: Communication-Efficient Federated
   Regret Minimization with Heterogeneous Agents", arXiv:2410.22908,
   https://arxiv.org/abs/2410.22908. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22908.OptimismAndPigeonhole

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regret Decomposition (Lemma D.3)

This module formalizes the regret decomposition **Lemma D.3** (`lem:rht_bound`) from
Appendix D.2 of `arXiv:2410.22908` on the master favorable event `masterEvent` (`G(δ)`).

## Main definitions

* `partialUpperCommonRegret` (`R̄^c_h(T)`): episode-and-agent averaged difference between the
  optimistic estimate `V̂_{t, h}` and the common-MDP policy value `V^{c, π_t}_h`.
* `regretATerm` (`A^T_h`), `regretBTerm` (`B^T_h`), `regretCTerm` (`C^T_h`), `regretUTerm`
  (`U^T_h`): the four components of the upper regret bound with the repaired pigeonhole split
  `K = max 2 M`.

## Main results

* `abs_agentValue_sub_commonValue_le_at`: per-horizon value-function heterogeneity bound
  `|V^{i, π}_h(s) - V^{c, π}_h(s)| ≤ (ε_p H + ε_r)(H - h)`.
* `partialUpperCommonRegret_le`: **Lemma D.3 (`lem:rht_bound`)** on `masterEvent`.
-/

public section

namespace Papers.arxiv_2410_22908

universe u v

open scoped BigOperators

section RegretDecomposition

variable {S : Type u} {A : Type v} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
  [DecidableEq S] [DecidableEq A] {H M T : ℕ}

/-! ### Value Heterogeneity at Arbitrary Horizon and Counter Upper Bound -/

omit [Nonempty S] [Nonempty A] [DecidableEq S] [DecidableEq A] in
/-- Per-horizon value difference between agent `i`'s MDP and the common MDP:
`|V^{i, π}_h(s) - V^{c, π}_h(s)| ≤ (ε_p H + ε_r) (H - h)`. -/
theorem abs_agentValue_sub_commonValue_le_at (E : FederatedMDP S A H M) (hM : 0 < M)
    (i : Fin M) (π : Policy S A H) (h : Fin (H + 1)) (s : S) :
    |(E.agentMDP i).valueFunc π h s - (E.commonMDP hM).valueFunc π h s| ≤
      E.epsP * (H : ℝ) * ((H - h.1 : ℕ) : ℝ) + E.epsR * ((H - h.1 : ℕ) : ℝ) := by
  induction h using Fin.reverseInduction generalizing s with
  | last =>
    rw [(E.agentMDP i).valueFunc_last, (E.commonMDP hM).valueFunc_last, sub_self, abs_zero]
    simp
  | cast j ih =>
    rw [(E.agentMDP i).valueFunc_castSucc, (E.commonMDP hM).valueFunc_castSucc,
      (E.agentMDP i).qFunc_eq_bellman, (E.commonMDP hM).qFunc_eq_bellman,
      E.agentMDP_reward, E.agentMDP_kernel, E.commonMDP_reward, E.commonMDP_kernel]
    let a := π j s
    have hsplit :
        E.agentReward i j s a +
            pmfExpect (E.agentKernel i j s a) ((E.agentMDP i).valueFunc π j.succ)
          - (E.commonReward j s a +
            pmfExpect (E.commonKernel j s a) ((E.commonMDP hM).valueFunc π j.succ)) =
        (E.agentReward i j s a - E.commonReward j s a) +
          (pmfExpect (E.agentKernel i j s a) ((E.commonMDP hM).valueFunc π j.succ) -
            pmfExpect (E.commonKernel j s a) ((E.commonMDP hM).valueFunc π j.succ)) +
          pmfExpect (E.agentKernel i j s a)
            (fun s' ↦ (E.agentMDP i).valueFunc π j.succ s' -
              (E.commonMDP hM).valueFunc π j.succ s') := by
      rw [pmfExpect_sub]; ring
    rw [hsplit]
    have hrew : |E.agentReward i j s a - E.commonReward j s a| ≤ E.epsR :=
      E.abs_agentReward_sub_commonReward_le hM i j s a
    have hker :
        |pmfExpect (E.agentKernel i j s a) ((E.commonMDP hM).valueFunc π j.succ) -
          pmfExpect (E.commonKernel j s a) ((E.commonMDP hM).valueFunc π j.succ)| ≤
        E.epsP * (H : ℝ) := by
      have habs := abs_pmfExpect_sub_le_mul_tv (E.agentKernel i j s a) (E.commonKernel j s a)
        (B := (H : ℝ)) (f := (E.commonMDP hM).valueFunc π j.succ) fun s' ↦
          ⟨(E.commonMDP hM).valueFunc_nonneg π j.succ s',
            (E.commonMDP hM).valueFunc_le_horizon π j.succ s'⟩
      have htv := E.tv_kernel_diff_le i j s a
      rw [pmfTVDist_comm] at htv
      have hmul := mul_le_mul_of_nonneg_left htv (Nat.cast_nonneg H)
      rw [mul_comm (H : ℝ) E.epsP] at hmul
      linarith only [habs, hmul]
    have hnext :
        |pmfExpect (E.agentKernel i j s a)
          (fun s' ↦ (E.agentMDP i).valueFunc π j.succ s' -
            (E.commonMDP hM).valueFunc π j.succ s')| ≤
        E.epsP * (H : ℝ) * ((H - j.succ.1 : ℕ) : ℝ) + E.epsR * ((H - j.succ.1 : ℕ) : ℝ) := by
      calc
        |pmfExpect (E.agentKernel i j s a) _|
            ≤ pmfExpect (E.agentKernel i j s a)
                (fun s' ↦ |(E.agentMDP i).valueFunc π j.succ s' -
                  (E.commonMDP hM).valueFunc π j.succ s'|) := by
              rw [pmfExpect_eq_sum]
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s' _ ↦ ?_)
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        _ ≤ pmfExpect (E.agentKernel i j s a)
              (fun _ ↦ E.epsP * (H : ℝ) * ((H - j.succ.1 : ℕ) : ℝ) +
                E.epsR * ((H - j.succ.1 : ℕ) : ℝ)) :=
            pmfExpect_mono _ fun s' ↦ ih s'
        _ = E.epsP * (H : ℝ) * ((H - j.succ.1 : ℕ) : ℝ) +
              E.epsR * ((H - j.succ.1 : ℕ) : ℝ) := pmfExpect_const _ _
    have hstep : ((H - j.castSucc.1 : ℕ) : ℝ) = ((H - j.succ.1 : ℕ) : ℝ) + 1 := by
      have hnat : H - j.castSucc.1 = (H - j.succ.1) + 1 := by
        simp only [Fin.val_castSucc, Fin.val_succ]; omega
      rw [hnat, Nat.cast_add, Nat.cast_one]
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
    rw [hstep]
    linarith only [hrew, hker, hnext]

/-- Every epoch-start global visit count `epGlobalCnt` is at most `M * T`. -/
theorem epGlobalCnt_le_mul (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (s₀ : Fin T → S) (initPolicy : Policy S A H)
    (ω : FedTape S A H M T) (t : Fin T) (h : Fin H) (s : S) (a : A) :
    epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h s a ≤ M * T := by
  have hinv := execAt_tapeInvariant E hH hM hT hδ0 hδ1 s₀ initPolicy ω
    (t.1 * (M * H)) (Nat.mul_le_mul_right _ (Nat.le_of_lt t.2))
  calc
    epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h s a
        ≤ (execAt E hH hM hT δ s₀ initPolicy (t.1 * (M * H)) ω).globalCnt h s a :=
      hinv.2.2.2.2.2.1 h s a
    _ = ∑ i : Fin M, (execAt E hH hM hT δ s₀ initPolicy (t.1 * (M * H)) ω).localCnt i h s a :=
      hinv.2.1 h s a
    _ ≤ ∑ _i : Fin M, t.1 := Finset.sum_le_sum fun i _ ↦
      (hinv.1 i h s a).trans_eq (slotsBefore_mul_eq hH hM t.1 i h)
    _ = M * t.1 := by simp [smul_eq_mul]
    _ ≤ M * T := Nat.mul_le_mul_left M (Nat.le_of_lt t.2)

/-! ### Partial Upper Common Regret and Terms `A^T_h`, `B^T_h`, `C^T_h`, `U^T_h` -/

/-- Partial upper common regret `R̄^c_h(T)` (Appendix D.2, `main.tex` L1776):
`(1 / M) ∑_{i, t} (V̂_{t, h}(s^i_{t, h}) - V^{c, π_t}_h(s^i_{t, h}))`. -/
@[expose] noncomputable def partialUpperCommonRegret (E : FederatedMDP S A H M)
    (hH : 0 < H) (hM : 0 < M) (hT : 0 < T) (δ : ℝ) (s₀ : Fin T → S)
    (initPolicy : Policy S A H) (ω : FedTape S A H M T) (h : Fin (H + 1)) : ℝ :=
  (∑ i : Fin M, ∑ t : Fin T,
    (epV E hH hM hT δ s₀ initPolicy ω t h
        (trajState E hH hM hT δ s₀ initPolicy ω t i h) -
      (E.commonMDP hM).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t) h
        (trajState E hH hM hT δ s₀ initPolicy ω t i h))) / (M : ℝ)

/-- First empirical-variance regret term `A^T_h` (Lemma D.3, with repaired split `K = max 2 M`). -/
@[expose] noncomputable def regretATerm (E : FederatedMDP S A H M)
    (hH : 0 < H) (hM : 0 < M) (hT : 0 < T) (δ : ℝ) (s₀ : Fin T → S)
    (initPolicy : Policy S A H) (ω : FedTape S A H M T) (h : Fin H) : ℝ :=
  let K := max 2 M
  Real.exp 1 *
    (∑ i : Fin M, ∑ t : Fin T,
      ∑ h' ∈ Finset.univ.filter (fun u : Fin H ↦ h.1 ≤ u.1),
        let s := trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc
        let a := trajAction E hH hM hT δ s₀ initPolicy ω t i h'
        let N := epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h' s a
        if K ≤ N then
          Real.sqrt (4 * betaStar (Fintype.card S) (Fintype.card A) H M T δ *
            pmfVar (epCommonEmpKernel E hH hM hT δ s₀ initPolicy ω t h' s a)
              ((E.commonMDP hM).optValueFunc h'.succ) / (N : ℝ))
        else 0) / (M : ℝ)

/-- Second empirical-variance regret term `B^T_h` (Lemma D.3, with repaired split `K = max 2 M`). -/
@[expose] noncomputable def regretBTerm (E : FederatedMDP S A H M)
    (hH : 0 < H) (hM : 0 < M) (hT : 0 < T) (δ : ℝ) (s₀ : Fin T → S)
    (initPolicy : Policy S A H) (ω : FedTape S A H M T) (h : Fin H) : ℝ :=
  let K := max 2 M
  Real.exp 1 *
    (∑ i : Fin M, ∑ t : Fin T,
      ∑ h' ∈ Finset.univ.filter (fun u : Fin H ↦ h.1 ≤ u.1),
        let s := trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc
        let a := trajAction E hH hM hT δ s₀ initPolicy ω t i h'
        let N := epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h' s a
        if K ≤ N then
          Real.sqrt (8 * betaStar (Fintype.card S) (Fintype.card A) H M T δ *
            pmfVar (epCommonEmpKernel E hH hM hT δ s₀ initPolicy ω t h' s a)
              (epV E hH hM hT δ s₀ initPolicy ω t h'.succ) / (N : ℝ))
        else 0) / (M : ℝ)

/-- Lower-order `1 / N̄` regret term `C^T_h` (Lemma D.3, with repaired bonus constants and split
`K = max 2 M`). -/
@[expose] noncomputable def regretCTerm (E : FederatedMDP S A H M)
    (hH : 0 < H) (hM : 0 < M) (hT : 0 < T) (δ : ℝ) (s₀ : Fin T → S)
    (initPolicy : Policy S A H) (ω : FedTape S A H M T) (h : Fin H) : ℝ :=
  let K := max 2 M
  Real.exp 1 *
    (∑ i : Fin M, ∑ t : Fin T,
      ∑ h' ∈ Finset.univ.filter (fun u : Fin H ↦ h.1 ≤ u.1),
        let s := trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc
        let a := trajAction E hH hM hT δ s₀ initPolicy ω t i h'
        let N := epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h' s a
        if K ≤ N then
          (40 * (H : ℝ) * betaCommon (Fintype.card S) (Fintype.card A) H δ N +
            49 * (H : ℝ) * betaStar (Fintype.card S) (Fintype.card A) H M T δ +
            3 * (H : ℝ) ^ 2 * (Fintype.card S : ℝ) *
              betaKL (Fintype.card S) (Fintype.card A) H δ N) / (N : ℝ)
        else 0) / (M : ℝ)

/-- Combined upper regret bound `U^T_h` (Lemma D.3, `lem:rht_bound`). -/
@[expose] noncomputable def regretUTerm (E : FederatedMDP S A H M)
    (hH : 0 < H) (hM : 0 < M) (hT : 0 < T) (δ : ℝ) (s₀ : Fin T → S)
    (initPolicy : Policy S A H) (ω : FedTape S A H M T) (h : Fin H) : ℝ :=
  regretATerm E hH hM hT δ s₀ initPolicy ω h +
  regretBTerm E hH hM hT δ s₀ initPolicy ω h +
  regretCTerm E hH hM hT δ s₀ initPolicy ω h +
  15 * Real.exp 1 * (T : ℝ) * (H : ℝ) ^ 2 * E.epsP +
  5 * Real.exp 1 * (T : ℝ) * (H : ℝ) * E.epsR +
  Real.exp 1 * Real.sqrt (8 * (H : ℝ) ^ 3 * (T : ℝ) * betaAzuma H δ / (M : ℝ)) +
  18 * Real.exp 1 * (H : ℝ) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ)

theorem partialUpperCommonRegret_eq (E : FederatedMDP S A H M)
    (hH : 0 < H) (hM : 0 < M) (hT : 0 < T) (δ : ℝ) (s₀ : Fin T → S)
    (initPolicy : Policy S A H) (ω : FedTape S A H M T) (h : Fin (H + 1)) :
    partialUpperCommonRegret E hH hM hT δ s₀ initPolicy ω h =
      (∑ i : Fin M, ∑ t : Fin T,
        (epV E hH hM hT δ s₀ initPolicy ω t h
            (trajState E hH hM hT δ s₀ initPolicy ω t i h) -
          (E.commonMDP hM).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t) h
            (trajState E hH hM hT δ s₀ initPolicy ω t i h))) / (M : ℝ) := rfl

theorem regretATerm_eq (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H) (ω : FedTape S A H M T) (h : Fin H) :
    regretATerm E hH hM hT δ s₀ initPolicy ω h =
      let K := max 2 M
      Real.exp 1 *
        (∑ i : Fin M, ∑ t : Fin T,
          ∑ h' ∈ Finset.univ.filter (fun u : Fin H ↦ h.1 ≤ u.1),
            let s := trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc
            let a := trajAction E hH hM hT δ s₀ initPolicy ω t i h'
            let N := epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h' s a
            if K ≤ N then
              Real.sqrt (4 * betaStar (Fintype.card S) (Fintype.card A) H M T δ *
                pmfVar (epCommonEmpKernel E hH hM hT δ s₀ initPolicy ω t h' s a)
                  ((E.commonMDP hM).optValueFunc h'.succ) / (N : ℝ))
            else 0) / (M : ℝ) := rfl

theorem regretBTerm_eq (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H) (ω : FedTape S A H M T) (h : Fin H) :
    regretBTerm E hH hM hT δ s₀ initPolicy ω h =
      let K := max 2 M
      Real.exp 1 *
        (∑ i : Fin M, ∑ t : Fin T,
          ∑ h' ∈ Finset.univ.filter (fun u : Fin H ↦ h.1 ≤ u.1),
            let s := trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc
            let a := trajAction E hH hM hT δ s₀ initPolicy ω t i h'
            let N := epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h' s a
            if K ≤ N then
              Real.sqrt (8 * betaStar (Fintype.card S) (Fintype.card A) H M T δ *
                pmfVar (epCommonEmpKernel E hH hM hT δ s₀ initPolicy ω t h' s a)
                  (epV E hH hM hT δ s₀ initPolicy ω t h'.succ) / (N : ℝ))
            else 0) / (M : ℝ) := rfl

theorem regretCTerm_zero_eq (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H) (ω : FedTape S A H M T) :
    regretCTerm E hH hM hT δ s₀ initPolicy ω ⟨0, hH⟩ =
      Real.exp 1 *
        (∑ i : Fin M, ∑ t : Fin T, ∑ h' : Fin H,
          let s := trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc
          let a := trajAction E hH hM hT δ s₀ initPolicy ω t i h'
          let N := epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h' s a
          if max 2 M ≤ N then
            (40 * (H : ℝ) * betaCommon (Fintype.card S) (Fintype.card A) H δ N +
              49 * (H : ℝ) * betaStar (Fintype.card S) (Fintype.card A) H M T δ +
              3 * (H : ℝ) ^ 2 * (Fintype.card S : ℝ) *
                betaKL (Fintype.card S) (Fintype.card A) H δ N) / (N : ℝ)
          else 0) / (M : ℝ) := by
  unfold regretCTerm
  have hfilt : Finset.univ.filter (fun u : Fin H ↦ (⟨0, hH⟩ : Fin H).1 ≤ u.1) = Finset.univ := by
    ext u; simp
  rw [hfilt]

theorem regretUTerm_nonneg (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (s₀ : Fin T → S) (initPolicy : Policy S A H)
    (ω : FedTape S A H M T) (h : Fin H) :
    0 ≤ regretUTerm E hH hM hT δ s₀ initPolicy ω h := by
  have hS : 0 < Fintype.card S := Fintype.card_pos
  have hA : 0 < Fintype.card A := Fintype.card_pos
  have hA_nn : 0 ≤ regretATerm E hH hM hT δ s₀ initPolicy ω h := by
    unfold regretATerm
    refine div_nonneg (mul_nonneg (Real.exp_pos 1).le ?_) (Nat.cast_nonneg M)
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ by dsimp only; split_ifs <;> positivity
  have hB_nn : 0 ≤ regretBTerm E hH hM hT δ s₀ initPolicy ω h := by
    unfold regretBTerm
    refine div_nonneg (mul_nonneg (Real.exp_pos 1).le ?_) (Nat.cast_nonneg M)
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ by dsimp only; split_ifs <;> positivity
  have hC_nn : 0 ≤ regretCTerm E hH hM hT δ s₀ initPolicy ω h := by
    unfold regretCTerm
    refine div_nonneg (mul_nonneg (Real.exp_pos 1).le ?_) (Nat.cast_nonneg M)
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun h' _ ↦ ?_
    dsimp only
    set N := epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h'
      (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
      (trajAction E hH hM hT δ s₀ initPolicy ω t i h')
    split_ifs
    · have h1' : 0 ≤ betaCommon (Fintype.card S) (Fintype.card A) H δ N :=
        le_trans zero_le_one (one_le_betaCommon hS hA hH hδ0 hδ1 N)
      have h2' : 0 ≤ betaStar (Fintype.card S) (Fintype.card A) H M T δ :=
        le_trans zero_le_one (one_le_betaStar hS hA hH hM hT hδ0 hδ1)
      have h3' : 0 ≤ betaKL (Fintype.card S) (Fintype.card A) H δ N :=
        le_trans zero_le_one (one_le_betaKL hS hA hH hδ0 hδ1 N)
      positivity
    · exact le_rfl
  have h4 : 0 ≤ 15 * Real.exp 1 * (T : ℝ) * (H : ℝ) ^ 2 * E.epsP := by
    have := E.epsP_nonneg; positivity
  have h5 : 0 ≤ 5 * Real.exp 1 * (T : ℝ) * (H : ℝ) * E.epsR := by
    have := E.epsR_nonneg; positivity
  have h6 : 0 ≤ Real.exp 1 * Real.sqrt (8 * (H : ℝ) ^ 3 * (T : ℝ) * betaAzuma H δ / (M : ℝ)) := by
    positivity
  have h7 : 0 ≤ 18 * Real.exp 1 * (H : ℝ) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) := by
    positivity
  unfold regretUTerm
  linarith only [hA_nn, hB_nn, hC_nn, h4, h5, h6, h7]

theorem regretUTerm_le_zero (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (s₀ : Fin T → S) (initPolicy : Policy S A H)
    (ω : FedTape S A H M T) (h : Fin H) :
    regretUTerm E hH hM hT δ s₀ initPolicy ω h ≤
      regretUTerm E hH hM hT δ s₀ initPolicy ω ⟨0, hH⟩ := by
  have hS : 0 < Fintype.card S := Fintype.card_pos
  have hA : 0 < Fintype.card A := Fintype.card_pos
  have hsub : Finset.univ.filter (fun u : Fin H ↦ h.1 ≤ u.1) ⊆
      Finset.univ.filter (fun u : Fin H ↦ (⟨0, hH⟩ : Fin H).1 ≤ u.1) := by
    intro u _; simp
  have hA_le : regretATerm E hH hM hT δ s₀ initPolicy ω h ≤
      regretATerm E hH hM hT δ s₀ initPolicy ω ⟨0, hH⟩ := by
    unfold regretATerm
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 1).le)
      (Nat.cast_nonneg M)
    exact Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by dsimp only; split_ifs <;> positivity
  have hB_le : regretBTerm E hH hM hT δ s₀ initPolicy ω h ≤
      regretBTerm E hH hM hT δ s₀ initPolicy ω ⟨0, hH⟩ := by
    unfold regretBTerm
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 1).le)
      (Nat.cast_nonneg M)
    exact Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by dsimp only; split_ifs <;> positivity
  have hC_le : regretCTerm E hH hM hT δ s₀ initPolicy ω h ≤
      regretCTerm E hH hM hT δ s₀ initPolicy ω ⟨0, hH⟩ := by
    unfold regretCTerm
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 1).le)
      (Nat.cast_nonneg M)
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun t _ ↦
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun h' _ _ ↦ ?_
    dsimp only
    set N := epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h'
      (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
      (trajAction E hH hM hT δ s₀ initPolicy ω t i h')
    split_ifs
    · have h1' : 0 ≤ betaCommon (Fintype.card S) (Fintype.card A) H δ N :=
        le_trans zero_le_one (one_le_betaCommon hS hA hH hδ0 hδ1 N)
      have h2' : 0 ≤ betaStar (Fintype.card S) (Fintype.card A) H M T δ :=
        le_trans zero_le_one (one_le_betaStar hS hA hH hM hT hδ0 hδ1)
      have h3' : 0 ≤ betaKL (Fintype.card S) (Fintype.card A) H δ N :=
        le_trans zero_le_one (one_le_betaKL hS hA hH hδ0 hδ1 N)
      positivity
    · exact le_rfl
  unfold regretUTerm
  linarith only [hA_le, hB_le, hC_le]

/-! ### Lemma D.3 (`lem:rht_bound`): Partial Upper Common Regret Bound -/

/-- One-step pointwise regret recurrence on `masterEvent`: for every `(t, i, h)`,
`δ^i_{t, h} ≤ (1 + 1 / H) δ^i_{t, h+1} + (1 + 1 / H) ζ^i_{t, h} + c^i_{t, h}`. -/
private theorem pointwise_regret_step (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M)
    (hT : 0 < T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (s₀ : Fin T → S) (initPolicy : Policy S A H)
    {ω : FedTape S A H M T} (hω : ω ∈ masterEvent E hH hM hT δ s₀ initPolicy)
    (t : Fin T) (i : Fin M) (h : Fin H) :
    let K := max 2 M
    let s := trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc
    let a := trajAction E hH hM hT δ s₀ initPolicy ω t i h
    let N := epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h s a
    let δCur := epV E hH hM hT δ s₀ initPolicy ω t h.castSucc s -
      (E.commonMDP hM).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.castSucc s
    let δNext := epV E hH hM hT δ s₀ initPolicy ω t h.succ
        (trajState E hH hM hT δ s₀ initPolicy ω t i h.succ) -
      (E.commonMDP hM).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.succ
        (trajState E hH hM hT δ s₀ initPolicy ω t i h.succ)
    δCur ≤ (1 + 1 / (H : ℝ)) * δNext +
      (1 + 1 / (H : ℝ)) * zetaTerm E hH hM hT δ s₀ initPolicy ω t i h +
      if K ≤ N then
        5 * E.epsR + 15 * (H : ℝ) * E.epsP +
          Real.sqrt (4 * betaStar (Fintype.card S) (Fintype.card A) H M T δ *
            pmfVar (epCommonEmpKernel E hH hM hT δ s₀ initPolicy ω t h s a)
              ((E.commonMDP hM).optValueFunc h.succ) / (N : ℝ)) +
          Real.sqrt (8 * betaStar (Fintype.card S) (Fintype.card A) H M T δ *
            pmfVar (epCommonEmpKernel E hH hM hT δ s₀ initPolicy ω t h s a)
              (epV E hH hM hT δ s₀ initPolicy ω t h.succ) / (N : ℝ)) +
          (40 * (H : ℝ) * betaCommon (Fintype.card S) (Fintype.card A) H δ N +
            49 * (H : ℝ) * betaStar (Fintype.card S) (Fintype.card A) H M T δ +
            3 * (H : ℝ) ^ 2 * (Fintype.card S : ℝ) *
              betaKL (Fintype.card S) (Fintype.card A) H δ N) / (N : ℝ)
      else 3 * (H : ℝ) := by
  intro K s a N δCur δNext
  have hkl : ω ∈ eventKL E hH hM hT δ s₀ initPolicy := hω.1.1.1.1.1
  have hcom : ω ∈ eventCommon E hH hM hT δ s₀ initPolicy := hω.1.1.1.1.2
  have hstar : ω ∈ eventStar E hH hM hT δ s₀ initPolicy := hω.1.1.1.2
  have hopt : ω ∈ eventOptimism E hH hM hT δ s₀ initPolicy :=
    masterEvent_subset_eventOptimism E hH hM hT hδ0 hδ1 s₀ initPolicy hω
  have hS : 0 < Fintype.card S := Fintype.card_pos
  have hA : 0 < Fintype.card A := Fintype.card_pos
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hinvH_le : 1 / (H : ℝ) ≤ 1 := (div_le_one hHpos).mpr hH1
  have hinvH_nn : 0 ≤ 1 / (H : ℝ) := by positivity
  have hinv := execAt_tapeInvariant E hH hM hT hδ0 hδ1 s₀ initPolicy ω
    (t.1 * (M * H)) (Nat.mul_le_mul_right _ (Nat.le_of_lt t.2))
  set Vhat : S → ℝ := epV E hH hM hT δ s₀ initPolicy ω t h.succ
  set Vpi : S → ℝ := (E.commonMDP hM).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.succ
  set Vstar : S → ℝ := (E.commonMDP hM).optValueFunc h.succ
  set Pi : PMF S := E.agentKernel i h s a
  have hVhat_bdd : ∀ x, 0 ≤ Vhat x ∧ Vhat x ≤ (H : ℝ) :=
    fun x ↦ hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.succ x
  have hVpi_bdd : ∀ x, 0 ≤ Vpi x ∧ Vpi x ≤ (H : ℝ) :=
    fun x ↦ ⟨(E.commonMDP hM).valueFunc_nonneg _ _ _, (E.commonMDP hM).valueFunc_le_horizon _ _ _⟩
  have hVstar_bdd : ∀ x, 0 ≤ Vstar x ∧ Vstar x ≤ (H : ℝ) :=
    fun x ↦ ⟨(E.commonMDP hM).optValueFunc_nonneg _ _, (E.commonMDP hM).optValueFunc_le_horizon _ _⟩
  have hzeta_eq : δNext + zetaTerm E hH hM hT δ s₀ initPolicy ω t i h =
      pmfExpect Pi (fun x ↦ Vhat x - Vpi x) := by
    rw [zetaTerm_eq]; dsimp only [δNext, Pi, Vhat, Vpi, s, a]; ring
  split_ifs with hK
  · -- Case `K ≤ N` (so `2 ≤ N`).
    have hN2 : 2 ≤ N := (le_max_left 2 M).trans hK
    have hNpos : 0 < N := by omega
    have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
    set Phat : PMF S := epEmpKernel E hH hM hT δ s₀ initPolicy ω t h s a
    set PhatC : PMF S := epCommonEmpKernel E hH hM hT δ s₀ initPolicy ω t h s a
    set Pc : PMF S := E.commonKernel h s a
    set bStar : ℝ := betaStar (Fintype.card S) (Fintype.card A) H M T δ
    set bCom : ℝ := betaCommon (Fintype.card S) (Fintype.card A) H δ N
    set bKL : ℝ := betaKL (Fintype.card S) (Fintype.card A) H δ N
    have hbStar_pos : 0 < bStar :=
      lt_of_lt_of_le zero_lt_one (one_le_betaStar hS hA hH hM hT hδ0 hδ1)
    have hbCom_pos : 0 < bCom :=
      lt_of_lt_of_le zero_lt_one (one_le_betaCommon hS hA hH hδ0 hδ1 N)
    have hbKL_pos : 0 < bKL :=
      lt_of_lt_of_le zero_lt_one (one_le_betaKL hS hA hH hδ0 hδ1 N)
    have hN_sum : ∑ j : Fin M, epLocalCnt E hH hM hT δ s₀ initPolicy ω t j h s a = N :=
      (hinv.2.2.2.2.2.2.2.1 h s a).symm
    have hQ_upd : epQ E hH hM hT δ s₀ initPolicy ω t =
        fedQUpdate E T δ (epLocalCnt E hH hM hT δ s₀ initPolicy ω t)
          (execAt E hH hM hT δ s₀ initPolicy (t.1 * (M * H)) ω).epochGlobalTransCnt :=
      hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hV_upd : epV E hH hM hT δ s₀ initPolicy ω t =
        fedVUpdate E T δ (epLocalCnt E hH hM hT δ s₀ initPolicy ω t)
          (execAt E hH hM hT δ s₀ initPolicy (t.1 * (M * H)) ω).epochGlobalTransCnt :=
      hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hV_eq_Q : epV E hH hM hT δ s₀ initPolicy ω t h.castSucc s =
        epQ E hH hM hT δ s₀ initPolicy ω t h s a :=
      (hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h s).symm
    have hQ_le : epQ E hH hM hT δ s₀ initPolicy ω t h s a ≤
        (∑ j : Fin M, (epLocalCnt E hH hM hT δ s₀ initPolicy ω t j h s a : ℝ) *
          E.agentReward j h s a) / (N : ℝ) +
        pmfExpect Phat Vhat +
        fedBonus (Fintype.card S) (Fintype.card A) H M T δ N (pmfVar Phat Vhat) := by
      rw [hQ_upd]
      have hmin := fedQUpdate_eq_min_of_two_le E T δ
        (epLocalCnt E hH hM hT δ s₀ initPolicy ω t)
        (execAt E hH hM hT δ s₀ initPolicy (t.1 * (M * H)) ω).epochGlobalTransCnt h s a
        (hN_sum.symm ▸ hN2)
      dsimp only at hmin
      rw [hmin, hN_sum, ← hV_upd]
      exact min_le_left _ _
    have hrew_le : (∑ j : Fin M, (epLocalCnt E hH hM hT δ s₀ initPolicy ω t j h s a : ℝ) *
          E.agentReward j h s a) / (N : ℝ) - E.commonReward h s a ≤ E.epsR := by
      have hsumR : ∑ j : Fin M,
          (epLocalCnt E hH hM hT δ s₀ initPolicy ω t j h s a : ℝ) = (N : ℝ) := by
        exact_mod_cast hN_sum
      have hnum : ∑ j : Fin M, (epLocalCnt E hH hM hT δ s₀ initPolicy ω t j h s a : ℝ) *
            E.agentReward j h s a ≤ (E.commonReward h s a + E.epsR) * (N : ℝ) := by
        calc
          ∑ j : Fin M, (epLocalCnt E hH hM hT δ s₀ initPolicy ω t j h s a : ℝ) *
                E.agentReward j h s a
              ≤ ∑ j : Fin M, (epLocalCnt E hH hM hT δ s₀ initPolicy ω t j h s a : ℝ) *
                  (E.commonReward h s a + E.epsR) := by
                refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
                have habs := E.abs_agentReward_sub_commonReward_le hM j h s a
                rw [abs_le] at habs; linarith only [habs.2]
          _ = (E.commonReward h s a + E.epsR) * (N : ℝ) := by
                rw [← Finset.sum_mul, hsumR, mul_comm]
      have hdiv := (div_le_iff₀ hNposR).mpr hnum
      linarith only [hdiv]
    have hVpi_bell : (E.commonMDP hM).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t)
          h.castSucc s = E.commonReward h s a + pmfExpect Pc Vpi := by
      rw [(E.commonMDP hM).valueFunc_castSucc, (E.commonMDP hM).qFunc_eq_bellman,
        E.commonMDP_reward, E.commonMDP_kernel]
      rfl
    -- Decompose `δCur` into Terms A, B, C, D, `ζ + δNext`, and bonus.
    set TermA : ℝ := pmfExpect Phat Vhat - pmfExpect PhatC Vhat
    set TermB : ℝ := pmfExpect PhatC (fun x ↦ Vhat x - Vstar x) -
      pmfExpect Pc (fun x ↦ Vhat x - Vstar x)
    set TermC : ℝ := pmfExpect PhatC Vstar - pmfExpect Pc Vstar
    set TermD : ℝ := pmfExpect Pc (fun x ↦ Vhat x - Vpi x) -
      pmfExpect Pi (fun x ↦ Vhat x - Vpi x)
    have hdecomp : δCur ≤ E.epsR + TermA + TermB + TermC + TermD +
        (δNext + zetaTerm E hH hM hT δ s₀ initPolicy ω t i h) +
        fedBonus (Fintype.card S) (Fintype.card A) H M T δ N (pmfVar Phat Vhat) := by
      have hid : pmfExpect Phat Vhat - pmfExpect Pc Vpi =
          TermA + TermB + TermC + TermD + pmfExpect Pi (fun x ↦ Vhat x - Vpi x) := by
        dsimp only [TermA, TermB, TermC, TermD]
        rw [pmfExpect_sub, pmfExpect_sub, pmfExpect_sub, pmfExpect_sub]; ring
      dsimp only [δCur]
      rw [hV_eq_Q, hVpi_bell, hzeta_eq]
      linarith only [hQ_le, hrew_le, hid]
    -- Bound Term A via `eventCommon`.
    have htv_com : pmfTVDist Phat PhatC ≤ (9 / 8 : ℝ) * E.epsP + 11 * bCom / (N : ℝ) :=
      hcom t h s a hNpos
    have hTermA : TermA ≤ (9 / 8 : ℝ) * (H : ℝ) * E.epsP + 11 * (H : ℝ) * bCom / (N : ℝ) := by
      have habs := abs_pmfExpect_sub_le_mul_tv Phat PhatC (B := (H : ℝ)) (f := Vhat) hVhat_bdd
      have hmul := mul_le_mul_of_nonneg_left htv_com hHpos.le
      have heq : (H : ℝ) * ((9 / 8 : ℝ) * E.epsP + 11 * bCom / (N : ℝ)) =
          (9 / 8 : ℝ) * (H : ℝ) * E.epsP + 11 * (H : ℝ) * bCom / (N : ℝ) := by ring
      rw [abs_le] at habs; dsimp only [TermA]; linarith only [habs.2, hmul, heq]
    -- Bound Term D via `E.tv_kernel_diff_le`.
    have hTermD : TermD ≤ 2 * (H : ℝ) * E.epsP := by
      let g : S → ℝ := fun x ↦ Vhat x - Vpi x + (H : ℝ)
      have hg_bdd : ∀ x, 0 ≤ g x ∧ g x ≤ 2 * (H : ℝ) := fun x ↦ by
        dsimp only [g]; constructor <;> linarith only [(hVhat_bdd x).1, (hVhat_bdd x).2,
          (hVpi_bdd x).1, (hVpi_bdd x).2]
      have habs := abs_pmfExpect_sub_le_mul_tv Pc Pi (B := 2 * (H : ℝ)) (f := g) hg_bdd
      have hshift : pmfExpect Pc g - pmfExpect Pi g = TermD := by
        dsimp only [g, TermD]
        rw [pmfExpect_add, pmfExpect_add, pmfExpect_const, pmfExpect_const]; ring
      have htv : pmfTVDist Pc Pi ≤ E.epsP := E.tv_kernel_diff_le i h s a
      have hmul := mul_le_mul_of_nonneg_left htv (by positivity : (0 : ℝ) ≤ 2 * (H : ℝ))
      rw [hshift, abs_le] at habs; linarith only [habs.2, hmul]
    -- Bound Term B by splitting `Vhat - Vstar = f⁺ - f⁻`.
    have hTermB : TermB ≤ (1 / (H : ℝ)) * (TermD + δNext +
          zetaTerm E hH hM hT δ s₀ initPolicy ω t i h) +
        4 * E.epsR + 6 * (H : ℝ) * E.epsP +
        3 * (H : ℝ) ^ 2 * (Fintype.card S : ℝ) * bKL / (N : ℝ) := by
      set cH : ℝ := (2 * E.epsR + 3 * E.epsP * (H : ℝ)) * ((H - h.succ.1 : ℕ) : ℝ)
      have hcH_nn : 0 ≤ cH := by
        have := E.epsR_nonneg; have := E.epsP_nonneg; positivity
      have hcH_div : cH / (H : ℝ) ≤ 2 * E.epsR + 3 * (H : ℝ) * E.epsP := by
        rw [div_le_iff₀ hHpos]
        have hrem : ((H - h.succ.1 : ℕ) : ℝ) ≤ (H : ℝ) := by
          exact_mod_cast Nat.sub_le H h.succ.1
        have hhet : 0 ≤ 2 * E.epsR + 3 * E.epsP * (H : ℝ) := by
          have := E.epsR_nonneg; have := E.epsP_nonneg; positivity
        have hmul := mul_le_mul_of_nonneg_left hrem hhet
        dsimp only [cH]; linarith only [hmul]
      let fPos : S → ℝ := fun x ↦ max (Vhat x - Vstar x) 0
      let fNeg : S → ℝ := fun x ↦ max (Vstar x - Vhat x) 0
      have hf_eq : ∀ x, Vhat x - Vstar x = fPos x - fNeg x := fun x ↦ by
        dsimp only [fPos, fNeg]
        rcases le_total (Vstar x) (Vhat x) with hle | hle
        · rw [max_eq_left (by linarith only [hle]), max_eq_right (by linarith only [hle]), sub_zero]
        · rw [max_eq_right (by linarith only [hle]), max_eq_left (by linarith only [hle])]; ring
      have hTermB_split : TermB = (pmfExpect PhatC fPos - pmfExpect Pc fPos) -
          (pmfExpect PhatC fNeg - pmfExpect Pc fNeg) := by
        dsimp only [TermB]
        have hf_fun : (fun x ↦ Vhat x - Vstar x) = (fun x ↦ fPos x - fNeg x) := funext hf_eq
        rw [hf_fun, pmfExpect_sub, pmfExpect_sub]
        ring
      have hkl_pair := hkl t h s a hNpos
      have hfPos_part : pmfExpect PhatC fPos - pmfExpect Pc fPos ≤
          (1 / (H : ℝ)) * pmfExpect Pc fPos +
            2 * (H : ℝ) ^ 2 * (Fintype.card S : ℝ) * bKL / (N : ℝ) := by
        have h1 := pmfExpect_sub_le_of_kl_bound hkl_pair.1 hH1 hkl_pair.2
          (f := fPos) (fun x ↦ le_max_right _ _)
          (fun x ↦ max_le (by linarith only [(hVhat_bdd x).2, (hVstar_bdd x).1]) hHpos.le)
        have heq : 2 * (H : ℝ) ^ 2 * ((Fintype.card S : ℝ) * bKL / (N : ℝ)) =
            2 * (H : ℝ) ^ 2 * (Fintype.card S : ℝ) * bKL / (N : ℝ) := by ring
        linarith only [h1, heq]
      have hfNeg_le_cH : ∀ x, fNeg x ≤ cH := fun x ↦ by
        have hox := (hopt t).1 h.succ x
        exact max_le (by dsimp only [Vstar, Vhat, cH]; linarith only [hox]) hcH_nn
      have hfNeg_le_H : ∀ x, fNeg x ≤ (H : ℝ) := fun x ↦
        max_le (by linarith only [(hVstar_bdd x).2, (hVhat_bdd x).1]) hHpos.le
      have hPc_fPos : pmfExpect Pc fPos ≤ pmfExpect Pc (fun x ↦ Vhat x - Vpi x) + cH := by
        calc
          pmfExpect Pc fPos
              ≤ pmfExpect Pc (fun x ↦ Vhat x - Vpi x + cH) := by
                refine pmfExpect_mono Pc fun x ↦ ?_
                have hopt_le := (E.commonMDP hM).valueFunc_le_optValueFunc
                  (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.succ x
                have hfx := hf_eq x
                have hfn := hfNeg_le_cH x
                linarith only [hopt_le, hfx, hfn]
          _ = pmfExpect Pc (fun x ↦ Vhat x - Vpi x) + cH := by
                rw [pmfExpect_add, pmfExpect_const]
      have hfNeg_part : -(pmfExpect PhatC fNeg - pmfExpect Pc fNeg) ≤
          cH / (H : ℝ) + (H : ℝ) ^ 2 * (Fintype.card S : ℝ) * bKL / (N : ℝ) := by
        set Bneg : ℝ := min cH (H : ℝ)
        have hBneg_nn : 0 ≤ Bneg := le_min hcH_nn hHpos.le
        have habs := abs_pmfExpect_sub_le_mul_tv PhatC Pc (B := Bneg) (f := fNeg)
          fun x ↦ ⟨le_max_right _ _, le_min (hfNeg_le_cH x) (hfNeg_le_H x)⟩
        have hl1 := pmfL1Dist_le_of_kl_bound hkl_pair.1 hkl_pair.2
        have htv_eq : pmfTVDist PhatC Pc = (1 / 2 : ℝ) * pmfL1Dist PhatC Pc := by
          rw [pmfTVDist_eq_half_l1]; ring
        have hBneg_sq : Bneg ^ 2 ≤ cH * (H : ℝ) := by
          have h1 : Bneg ≤ cH := min_le_left _ _
          have h2 : Bneg ≤ (H : ℝ) := min_le_right _ _
          nlinarith only [hBneg_nn, h1, h2]
        set Xb : ℝ := (Fintype.card S : ℝ) * bKL / (N : ℝ)
        have hXb_nn : 0 ≤ Xb := by positivity
        have hrad : (Bneg / 2) * Real.sqrt (2 * Xb) ≤ cH / (H : ℝ) + (H : ℝ) ^ 2 * Xb := by
          have hsq : ((Bneg / 2) * Real.sqrt (2 * Xb)) ^ 2 ≤
              (cH / (H : ℝ) + (H : ℝ) ^ 2 * Xb) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * Xb)]
            have h1 : (Bneg / 2) ^ 2 * (2 * Xb) = (1 / 2 : ℝ) * Bneg ^ 2 * Xb := by ring
            have h2 : (1 / 2 : ℝ) * Bneg ^ 2 * Xb ≤ (1 / 2 : ℝ) * (cH * (H : ℝ)) * Xb := by
              nlinarith only [hBneg_sq, hXb_nn]
            have h3 : (1 / 2 : ℝ) * (cH * (H : ℝ)) * Xb =
                (1 / 2 : ℝ) * ((cH / (H : ℝ)) * ((H : ℝ) ^ 2 * Xb)) := by
              field_simp [hHpos.ne']
            have h4 : 0 ≤ (cH / (H : ℝ)) * ((H : ℝ) ^ 2 * Xb) := by positivity
            have h5 : 0 ≤ (cH / (H : ℝ) - (H : ℝ) ^ 2 * Xb) ^ 2 := sq_nonneg _
            nlinarith only [h1, h2, h3, h4, h5]
          have hlhs_nn : 0 ≤ (Bneg / 2) * Real.sqrt (2 * Xb) := by positivity
          have hrhs_nn : 0 ≤ cH / (H : ℝ) + (H : ℝ) ^ 2 * Xb := by positivity
          exact (Real.sqrt_sq hlhs_nn).symm.trans_le
            ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hrhs_nn))
        have hmul1 : Bneg * pmfTVDist PhatC Pc ≤ (Bneg / 2) * Real.sqrt (2 * Xb) := by
          rw [htv_eq]
          have : Bneg * ((1 / 2 : ℝ) * pmfL1Dist PhatC Pc) = (Bneg / 2) * pmfL1Dist PhatC Pc := by
            ring
          rw [this]; exact mul_le_mul_of_nonneg_left hl1 (by positivity)
        have hXb_eq : (H : ℝ) ^ 2 * Xb = (H : ℝ) ^ 2 * (Fintype.card S : ℝ) * bKL / (N : ℝ) := by
          dsimp only [Xb]; ring
        rw [abs_le] at habs
        linarith only [habs.1, hmul1, hrad, hXb_eq]
      have hPc_eq : pmfExpect Pc (fun x ↦ Vhat x - Vpi x) =
          TermD + δNext + zetaTerm E hH hM hT δ s₀ initPolicy ω t i h := by
        dsimp only [TermD]; linarith only [hzeta_eq]
      have hdiv_Pc : (1 / (H : ℝ)) * pmfExpect Pc fPos ≤
          (1 / (H : ℝ)) * (TermD + δNext + zetaTerm E hH hM hT δ s₀ initPolicy ω t i h) +
            cH / (H : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hPc_fPos hinvH_nn
        rw [hPc_eq] at hmul
        have hring : (1 / (H : ℝ)) * (TermD + δNext +
              zetaTerm E hH hM hT δ s₀ initPolicy ω t i h + cH) =
            (1 / (H : ℝ)) * (TermD + δNext + zetaTerm E hH hM hT δ s₀ initPolicy ω t i h) +
              cH / (H : ℝ) := by ring
        linarith only [hmul, hring]
      have hkl3 : 2 * (H : ℝ) ^ 2 * (Fintype.card S : ℝ) * bKL / (N : ℝ) +
            (H : ℝ) ^ 2 * (Fintype.card S : ℝ) * bKL / (N : ℝ) =
          3 * (H : ℝ) ^ 2 * (Fintype.card S : ℝ) * bKL / (N : ℝ) := by ring
      linarith only [hTermB_split, hfPos_part, hdiv_Pc, hfNeg_part, hcH_div, hkl3]
    -- Bound Term C via `eventStar`.
    have hinvN : 1 / ((N : ℝ) - 1) ≤ 2 / (N : ℝ) := by
      have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      have hNm1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith only [hN2R]
      rw [div_le_div_iff₀ hNm1 hNposR]; linarith only [hN2R]
    have hTermC : TermC ≤ Real.sqrt (4 * bStar * pmfVar PhatC Vstar / (N : ℝ)) +
        5 * (H : ℝ) * bStar / (N : ℝ) := by
      have hst := hstar t h s a hN2
      rw [abs_le] at hst
      have hsq : Real.sqrt (2 * pmfVar PhatC Vstar * bStar / ((N : ℝ) - 1)) ≤
          Real.sqrt (4 * bStar * pmfVar PhatC Vstar / (N : ℝ)) := by
        refine Real.sqrt_le_sqrt ?_
        have hnn : 0 ≤ 2 * pmfVar PhatC Vstar * bStar :=
          mul_nonneg (mul_nonneg (by norm_num) (pmfVar_nonneg _ _)) hbStar_pos.le
        have h1 : 2 * pmfVar PhatC Vstar * bStar / ((N : ℝ) - 1) =
            (2 * pmfVar PhatC Vstar * bStar) * (1 / ((N : ℝ) - 1)) := by ring
        have h2 : 4 * bStar * pmfVar PhatC Vstar / (N : ℝ) =
            (2 * pmfVar PhatC Vstar * bStar) * (2 / (N : ℝ)) := by ring
        rw [h1, h2]; exact mul_le_mul_of_nonneg_left hinvN hnn
      have hlin : 7 * (H : ℝ) * bStar / (3 * ((N : ℝ) - 1)) ≤ 5 * (H : ℝ) * bStar / (N : ℝ) := by
        have hnn : 0 ≤ 7 * (H : ℝ) * bStar / 3 := by positivity
        have h1 : 7 * (H : ℝ) * bStar / (3 * ((N : ℝ) - 1)) =
            (7 * (H : ℝ) * bStar / 3) * (1 / ((N : ℝ) - 1)) := by
          rw [div_mul_div_comm, mul_one]
        have h2 : (7 * (H : ℝ) * bStar / 3) * (2 / (N : ℝ)) =
            (14 / 3 : ℝ) * ((H : ℝ) * bStar / (N : ℝ)) := by ring
        have h3 : 5 * (H : ℝ) * bStar / (N : ℝ) = 5 * ((H : ℝ) * bStar / (N : ℝ)) := by ring
        have h4 := mul_le_mul_of_nonneg_left hinvN hnn
        have h5 : 0 ≤ (H : ℝ) * bStar / (N : ℝ) := by positivity
        linarith only [h1, h2, h3, h4, h5]
      dsimp only [TermC, PhatC, Pc, Vstar, bStar, N] at hsq hlin ⊢
      linarith only [hst.2, hsq, hlin]
    -- Bound exploration bonus via `pmfVar_le_add_three_mul_tv` + `eventCommon` + AM-GM.
    have hBonus : fedBonus (Fintype.card S) (Fintype.card A) H M T δ N (pmfVar Phat Vhat) ≤
        Real.sqrt (8 * bStar * pmfVar PhatC Vhat / (N : ℝ)) +
        3 * (H : ℝ) * E.epsP + 44 * (H : ℝ) * bStar / (N : ℝ) +
        29 * (H : ℝ) * bCom / (N : ℝ) := by
      have hbon : fedBonus (Fintype.card S) (Fintype.card A) H M T δ N (pmfVar Phat Vhat) =
          (28 * bStar * (H : ℝ) + 17 * (H : ℝ) * bCom) / (N : ℝ) +
            Real.sqrt (8 * bStar * pmfVar Phat Vhat / (N : ℝ)) :=
        fedBonus_eq_of_two_le (Fintype.card S) (Fintype.card A) H M T δ hN2 (pmfVar Phat Vhat)
      have hvar_tr : pmfVar Phat Vhat ≤
          pmfVar PhatC Vhat + 3 * (H : ℝ) ^ 2 * pmfTVDist Phat PhatC := by
        rw [pmfTVDist_comm]
        exact pmfVar_le_add_three_mul_tv PhatC Phat hHpos.le
          (fun x ↦ (hVhat_bdd x).1) (fun x ↦ (hVhat_bdd x).2)
      have hrad_le : 8 * bStar * pmfVar Phat Vhat / (N : ℝ) ≤
          8 * bStar * pmfVar PhatC Vhat / (N : ℝ) +
            (27 * ((H : ℝ) * E.epsP) * ((H : ℝ) * bStar / (N : ℝ)) +
              264 * ((H : ℝ) * bStar / (N : ℝ)) * ((H : ℝ) * bCom / (N : ℝ))) := by
        have h1 : 8 * bStar / (N : ℝ) * pmfVar Phat Vhat ≤
            8 * bStar / (N : ℝ) * (pmfVar PhatC Vhat +
              3 * (H : ℝ) ^ 2 * ((9 / 8 : ℝ) * E.epsP + 11 * bCom / (N : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact hvar_tr.trans
            (add_le_add le_rfl (mul_le_mul_of_nonneg_left htv_com (by positivity)))
        have hlhs : 8 * bStar * pmfVar Phat Vhat / (N : ℝ) =
            8 * bStar / (N : ℝ) * pmfVar Phat Vhat := by ring
        have hrhs : 8 * bStar / (N : ℝ) * (pmfVar PhatC Vhat +
              3 * (H : ℝ) ^ 2 * ((9 / 8 : ℝ) * E.epsP + 11 * bCom / (N : ℝ))) =
            8 * bStar * pmfVar PhatC Vhat / (N : ℝ) +
              (27 * ((H : ℝ) * E.epsP) * ((H : ℝ) * bStar / (N : ℝ)) +
                264 * ((H : ℝ) * bStar / (N : ℝ)) * ((H : ℝ) * bCom / (N : ℝ))) := by ring
        linarith only [h1, hlhs, hrhs]
      have ha_nn : 0 ≤ 8 * bStar * pmfVar PhatC Vhat / (N : ℝ) :=
        div_nonneg (mul_nonneg (by positivity) (pmfVar_nonneg _ _)) hNposR.le
      have hu_nn : 0 ≤ 27 * ((H : ℝ) * E.epsP) * ((H : ℝ) * bStar / (N : ℝ)) := by
        have := E.epsP_nonneg; positivity
      have hv_nn : 0 ≤ 264 * ((H : ℝ) * bStar / (N : ℝ)) * ((H : ℝ) * bCom / (N : ℝ)) := by
        positivity
      have hamgm1 : Real.sqrt (27 * ((H : ℝ) * E.epsP) * ((H : ℝ) * bStar / (N : ℝ))) ≤
          3 * ((H : ℝ) * E.epsP) + 5 * ((H : ℝ) * bStar / (N : ℝ)) := by
        have hsq : 27 * ((H : ℝ) * E.epsP) * ((H : ℝ) * bStar / (N : ℝ)) ≤
            (3 * ((H : ℝ) * E.epsP) + 5 * ((H : ℝ) * bStar / (N : ℝ))) ^ 2 := by
          have hnn := sq_nonneg (3 * ((H : ℝ) * E.epsP) - 5 * ((H : ℝ) * bStar / (N : ℝ)))
          have hp : 0 ≤ ((H : ℝ) * E.epsP) * ((H : ℝ) * bStar / (N : ℝ)) := by
            have := E.epsP_nonneg; positivity
          nlinarith only [hnn, hp]
        exact (Real.sqrt_le_sqrt hsq).trans_eq
          (Real.sqrt_sq (by have := E.epsP_nonneg; positivity))
      have hamgm2 : Real.sqrt (264 * ((H : ℝ) * bStar / (N : ℝ)) * ((H : ℝ) * bCom / (N : ℝ))) ≤
          11 * ((H : ℝ) * bStar / (N : ℝ)) + 12 * ((H : ℝ) * bCom / (N : ℝ)) := by
        have hsq : 264 * ((H : ℝ) * bStar / (N : ℝ)) * ((H : ℝ) * bCom / (N : ℝ)) ≤
            (11 * ((H : ℝ) * bStar / (N : ℝ)) + 12 * ((H : ℝ) * bCom / (N : ℝ))) ^ 2 := by
          have hnn := sq_nonneg (11 * ((H : ℝ) * bStar / (N : ℝ)) -
            12 * ((H : ℝ) * bCom / (N : ℝ)))
          nlinarith only [hnn]
        exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
      have hs1 := (Real.sqrt_le_sqrt hrad_le).trans
        (sqrt_add_le_sqrt_add_sqrt ha_nn (add_nonneg hu_nn hv_nn))
      have hs2 := sqrt_add_le_sqrt_add_sqrt hu_nn hv_nn
      have hbon_split : (28 * bStar * (H : ℝ) + 17 * (H : ℝ) * bCom) / (N : ℝ) =
          28 * ((H : ℝ) * bStar / (N : ℝ)) + 17 * ((H : ℝ) * bCom / (N : ℝ)) := by ring
      have h44 : 44 * (H : ℝ) * bStar / (N : ℝ) = 44 * ((H : ℝ) * bStar / (N : ℝ)) := by ring
      have h29 : 29 * (H : ℝ) * bCom / (N : ℝ) = 29 * ((H : ℝ) * bCom / (N : ℝ)) := by ring
      rw [hbon, hbon_split, h44, h29]
      linarith only [hs1, hs2, hamgm1, hamgm2]
    -- Combine Terms A, B, C, D, and Bonus.
    have hD_extra : (1 + 1 / (H : ℝ)) * TermD ≤ 4 * (H : ℝ) * E.epsP := by
      have h1 : 0 ≤ 1 + 1 / (H : ℝ) := by positivity
      have h2 : 1 + 1 / (H : ℝ) ≤ 2 := by linarith only [hinvH_le]
      have h3 : (1 + 1 / (H : ℝ)) * TermD ≤ (1 + 1 / (H : ℝ)) * (2 * (H : ℝ) * E.epsP) :=
        mul_le_mul_of_nonneg_left hTermD h1
      have h4 : 0 ≤ 2 * (H : ℝ) * E.epsP := by have := E.epsP_nonneg; positivity
      nlinarith only [h2, h3, h4]
    have hepsP_nn : 0 ≤ (H : ℝ) * E.epsP := by have := E.epsP_nonneg; positivity
    have hfrac_sum : (40 * (H : ℝ) * bCom + 49 * (H : ℝ) * bStar +
          3 * (H : ℝ) ^ 2 * (Fintype.card S : ℝ) * bKL) / (N : ℝ) =
        (11 * (H : ℝ) * bCom / (N : ℝ) + 29 * (H : ℝ) * bCom / (N : ℝ)) +
        (5 * (H : ℝ) * bStar / (N : ℝ) + 44 * (H : ℝ) * bStar / (N : ℝ)) +
        3 * (H : ℝ) ^ 2 * (Fintype.card S : ℝ) * bKL / (N : ℝ) := by ring
    rw [hfrac_sum]
    have hzeta_mul : (1 + 1 / (H : ℝ)) * δNext +
          (1 + 1 / (H : ℝ)) * zetaTerm E hH hM hT δ s₀ initPolicy ω t i h =
        (δNext + zetaTerm E hH hM hT δ s₀ initPolicy ω t i h) +
          (1 / (H : ℝ)) * (δNext + zetaTerm E hH hM hT δ s₀ initPolicy ω t i h) := by ring
    have hB_exp : (1 / (H : ℝ)) * (TermD + δNext +
          zetaTerm E hH hM hT δ s₀ initPolicy ω t i h) =
        (1 / (H : ℝ)) * TermD +
          (1 / (H : ℝ)) * (δNext + zetaTerm E hH hM hT δ s₀ initPolicy ω t i h) := by ring
    have hD_exp : (1 + 1 / (H : ℝ)) * TermD = TermD + (1 / (H : ℝ)) * TermD := by ring
    linarith only [hdecomp, hTermA, hTermB, hTermC, hBonus, hD_extra, hepsP_nn,
      hzeta_mul, hB_exp, hD_exp]
  · -- Case `N < K`: `δCur ≤ H` and `(1 + 1 / H)(δNext + ζ) ≥ -2 H`.
    have hcur_le : δCur ≤ (H : ℝ) := by
      have hv1 := (hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.castSucc s).2
      have hv2 := (E.commonMDP hM).valueFunc_nonneg
        (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.castSucc s
      dsimp only [δCur]; rw [epV_eq]; linarith only [hv1, hv2]
    have hsum_ge : -(H : ℝ) ≤ δNext + zetaTerm E hH hM hT δ s₀ initPolicy ω t i h := by
      rw [hzeta_eq]
      calc
        -(H : ℝ) = pmfExpect Pi (fun _ ↦ -(H : ℝ)) := (pmfExpect_const Pi _).symm
        _ ≤ pmfExpect Pi (fun x ↦ Vhat x - Vpi x) :=
          pmfExpect_mono Pi fun x ↦ by linarith only [(hVhat_bdd x).1, (hVpi_bdd x).2]
    have h1inv_pos : 0 ≤ 1 + 1 / (H : ℝ) := by positivity
    have h1inv_le : 1 + 1 / (H : ℝ) ≤ 2 := by linarith only [hinvH_le]
    have hmul_ge : -(2 * (H : ℝ)) ≤
        (1 + 1 / (H : ℝ)) * (δNext + zetaTerm E hH hM hT δ s₀ initPolicy ω t i h) := by
      have h1 := mul_le_mul_of_nonneg_left hsum_ge h1inv_pos
      nlinarith only [h1, h1inv_le, hHpos]
    have hdist : (1 + 1 / (H : ℝ)) * δNext +
          (1 + 1 / (H : ℝ)) * zetaTerm E hH hM hT δ s₀ initPolicy ω t i h =
        (1 + 1 / (H : ℝ)) * (δNext + zetaTerm E hH hM hT δ s₀ initPolicy ω t i h) := by ring
    linarith only [hcur_le, hmul_ge, hdist]

/-- **Lemma D.3 (`lem:rht_bound`)**: On `masterEvent`, for every starting horizon `h : Fin H`,
`partialUpperCommonRegret ω h.castSucc ≤ regretUTerm ω h`. -/
theorem partialUpperCommonRegret_le (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M)
    (hT : 0 < T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (s₀ : Fin T → S) (initPolicy : Policy S A H)
    {ω : FedTape S A H M T} (hω : ω ∈ masterEvent E hH hM hT δ s₀ initPolicy) (h : Fin H) :
    partialUpperCommonRegret E hH hM hT δ s₀ initPolicy ω h.castSucc ≤
      regretUTerm E hH hM hT δ s₀ initPolicy ω h := by
  have hcnt : ω ∈ eventCount E hH hM hT δ s₀ initPolicy := hω.1.2
  have haz : ω ∈ eventAzuma E hH hM hT δ s₀ initPolicy := hω.2
  have hS : 0 < Fintype.card S := Fintype.card_pos
  have hA : 0 < Fintype.card A := Fintype.card_pos
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let K : ℕ := max 2 M
  let stepC : Fin M → Fin T → Fin H → ℝ := fun i t h' ↦
    let s := trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc
    let a := trajAction E hH hM hT δ s₀ initPolicy ω t i h'
    let N := epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h' s a
    if K ≤ N then
      5 * E.epsR + 15 * (H : ℝ) * E.epsP +
        Real.sqrt (4 * betaStar (Fintype.card S) (Fintype.card A) H M T δ *
          pmfVar (epCommonEmpKernel E hH hM hT δ s₀ initPolicy ω t h' s a)
            ((E.commonMDP hM).optValueFunc h'.succ) / (N : ℝ)) +
        Real.sqrt (8 * betaStar (Fintype.card S) (Fintype.card A) H M T δ *
          pmfVar (epCommonEmpKernel E hH hM hT δ s₀ initPolicy ω t h' s a)
            (epV E hH hM hT δ s₀ initPolicy ω t h'.succ) / (N : ℝ)) +
        (40 * (H : ℝ) * betaCommon (Fintype.card S) (Fintype.card A) H δ N +
          49 * (H : ℝ) * betaStar (Fintype.card S) (Fintype.card A) H M T δ +
          3 * (H : ℝ) ^ 2 * (Fintype.card S : ℝ) *
            betaKL (Fintype.card S) (Fintype.card A) H δ N) / (N : ℝ)
    else 3 * (H : ℝ)
  have hstepC_nn : ∀ i t h', 0 ≤ stepC i t h' := fun i t h' ↦ by
    dsimp only [stepC]
    set N := epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h'
      (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
      (trajAction E hH hM hT δ s₀ initPolicy ω t i h')
    split_ifs
    · have h1 := le_trans zero_le_one (one_le_betaCommon hS hA hH hδ0 hδ1 N)
      have h2 := le_trans zero_le_one (one_le_betaStar hS hA hH hM hT hδ0 hδ1)
      have h3 := le_trans zero_le_one (one_le_betaKL hS hA hH hδ0 hδ1 N)
      have h4 := E.epsR_nonneg; have h5 := E.epsP_nonneg
      positivity
    · positivity
  -- Unroll the pointwise recursion by backward induction on `h₀ : Fin (H + 1)`.
  have hunroll : ∀ (i : Fin M) (t : Fin T) (h₀ : Fin (H + 1)),
      epV E hH hM hT δ s₀ initPolicy ω t h₀
          (trajState E hH hM hT δ s₀ initPolicy ω t i h₀) -
        (E.commonMDP hM).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t) h₀
          (trajState E hH hM hT δ s₀ initPolicy ω t i h₀) ≤
      (∑ h' ∈ Finset.univ.filter (fun u : Fin H ↦ h₀.1 ≤ u.1),
        (1 + 1 / (H : ℝ)) ^ (h'.1 - h₀.1 + 1) *
          zetaTerm E hH hM hT δ s₀ initPolicy ω t i h') +
      (∑ h' ∈ Finset.univ.filter (fun u : Fin H ↦ h₀.1 ≤ u.1),
        (1 + 1 / (H : ℝ)) ^ (h'.1 - h₀.1) * stepC i t h') := by
    intro i t h₀
    induction h₀ using Fin.reverseInduction with
    | last =>
      have hinv := execAt_tapeInvariant E hH hM hT hδ0 hδ1 s₀ initPolicy ω
        (t.1 * (M * H)) (Nat.mul_le_mul_right _ (Nat.le_of_lt t.2))
      have hv0 : epV E hH hM hT δ s₀ initPolicy ω t (Fin.last H)
          (trajState E hH hM hT δ s₀ initPolicy ω t i (Fin.last H)) = 0 :=
        hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _
      have hfilt : Finset.univ.filter (fun u : Fin H ↦ (Fin.last H).1 ≤ u.1) = ∅ := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last,
          Finset.notMem_empty, iff_false, not_le]; exact u.2
      rw [hv0, (E.commonMDP hM).valueFunc_last, sub_self, hfilt, Finset.sum_empty,
        Finset.sum_empty, add_zero]
    | cast j ih =>
      have hpt := pointwise_regret_step E hH hM hT hδ0 hδ1 s₀ initPolicy hω t i j
      dsimp only at hpt
      have h1nn : 0 ≤ 1 + 1 / (H : ℝ) := by positivity
      have hmul_ih := mul_le_mul_of_nonneg_left ih h1nn
      have hsplit : Finset.univ.filter (fun u : Fin H ↦ j.castSucc.1 ≤ u.1) =
          insert j (Finset.univ.filter (fun u : Fin H ↦ j.succ.1 ≤ u.1)) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]
        omega
      have hj_not : j ∉ Finset.univ.filter (fun u : Fin H ↦ j.succ.1 ≤ u.1) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]; omega
      have hzeta_sum :
          (1 + 1 / (H : ℝ)) * zetaTerm E hH hM hT δ s₀ initPolicy ω t i j +
            (1 + 1 / (H : ℝ)) * ∑ h' ∈ Finset.univ.filter (fun u : Fin H ↦ j.succ.1 ≤ u.1),
              (1 + 1 / (H : ℝ)) ^ (h'.1 - j.succ.1 + 1) *
                zetaTerm E hH hM hT δ s₀ initPolicy ω t i h' =
          ∑ h' ∈ Finset.univ.filter (fun u : Fin H ↦ j.castSucc.1 ≤ u.1),
            (1 + 1 / (H : ℝ)) ^ (h'.1 - j.castSucc.1 + 1) *
              zetaTerm E hH hM hT δ s₀ initPolicy ω t i h' := by
        rw [hsplit, Finset.sum_insert hj_not, Finset.mul_sum]
        have hhead : (1 + 1 / (H : ℝ)) ^ (j.1 - j.castSucc.1 + 1) = 1 + 1 / (H : ℝ) := by
          simp
        rw [hhead]
        congr 1
        refine Finset.sum_congr rfl fun h' hh' ↦ ?_
        have hge : j.1 + 1 ≤ h'.1 := by
          simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ] using hh'
        have hexp : h'.1 - j.castSucc.1 + 1 = (h'.1 - j.succ.1 + 1) + 1 := by
          simp only [Fin.val_castSucc, Fin.val_succ]; omega
        rw [hexp, pow_succ']; ring
      have hc_sum :
          stepC i t j +
            (1 + 1 / (H : ℝ)) * ∑ h' ∈ Finset.univ.filter (fun u : Fin H ↦ j.succ.1 ≤ u.1),
              (1 + 1 / (H : ℝ)) ^ (h'.1 - j.succ.1) * stepC i t h' =
          ∑ h' ∈ Finset.univ.filter (fun u : Fin H ↦ j.castSucc.1 ≤ u.1),
            (1 + 1 / (H : ℝ)) ^ (h'.1 - j.castSucc.1) * stepC i t h' := by
        rw [hsplit, Finset.sum_insert hj_not, Finset.mul_sum]
        have hhead : (1 + 1 / (H : ℝ)) ^ (j.1 - j.castSucc.1) * stepC i t j = stepC i t j := by
          simp
        rw [hhead]
        congr 1
        refine Finset.sum_congr rfl fun h' hh' ↦ ?_
        have hge : j.1 + 1 ≤ h'.1 := by
          simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ] using hh'
        have hexp : h'.1 - j.castSucc.1 = (h'.1 - j.succ.1) + 1 := by
          simp only [Fin.val_castSucc, Fin.val_succ]; omega
        rw [hexp, pow_succ']; ring
      change _ ≤ _
      linarith only [hpt, hmul_ih, hzeta_sum, hc_sum]
  -- Bound the `stepC` weights by `e` and sum over `(i, t)`.
  have hsum_main :
      (∑ i : Fin M, ∑ t : Fin T,
        (epV E hH hM hT δ s₀ initPolicy ω t h.castSucc
            (trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc) -
          (E.commonMDP hM).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.castSucc
            (trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc))) ≤
      (∑ i : Fin M, ∑ t : Fin T, ∑ h' ∈ Finset.univ.filter (fun u : Fin H ↦ h.1 ≤ u.1),
        (1 + 1 / (H : ℝ)) ^ (h'.1 - h.1 + 1) *
          zetaTerm E hH hM hT δ s₀ initPolicy ω t i h') +
      Real.exp 1 * (∑ i : Fin M, ∑ t : Fin T,
        ∑ h' ∈ Finset.univ.filter (fun u : Fin H ↦ h.1 ≤ u.1), stepC i t h') := by
    have h1 : ∀ i t,
        epV E hH hM hT δ s₀ initPolicy ω t h.castSucc
            (trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc) -
          (E.commonMDP hM).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.castSucc
            (trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc) ≤
        (∑ h' ∈ Finset.univ.filter (fun u : Fin H ↦ h.1 ≤ u.1),
          (1 + 1 / (H : ℝ)) ^ (h'.1 - h.1 + 1) *
            zetaTerm E hH hM hT δ s₀ initPolicy ω t i h') +
        Real.exp 1 * ∑ h' ∈ Finset.univ.filter (fun u : Fin H ↦ h.1 ≤ u.1), stepC i t h' := by
      intro i t
      have hu := hunroll i t h.castSucc
      have hc_le : ∑ h' ∈ Finset.univ.filter (fun u : Fin H ↦ h.1 ≤ u.1),
            (1 + 1 / (H : ℝ)) ^ (h'.1 - h.1) * stepC i t h' ≤
          Real.exp 1 * ∑ h' ∈ Finset.univ.filter (fun u : Fin H ↦ h.1 ≤ u.1), stepC i t h' := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun h' _ ↦
          mul_le_mul_of_nonneg_right (one_add_inv_pow_le_exp hH (by omega)) (hstepC_nn i t h')
      simpa only [Fin.val_castSucc] using hu.trans (add_le_add le_rfl hc_le)
    calc
      ∑ i : Fin M, ∑ t : Fin T, _
          ≤ ∑ i : Fin M, ∑ t : Fin T,
              ((∑ h' ∈ Finset.univ.filter (fun u : Fin H ↦ h.1 ≤ u.1),
                  (1 + 1 / (H : ℝ)) ^ (h'.1 - h.1 + 1) *
                    zetaTerm E hH hM hT δ s₀ initPolicy ω t i h') +
                Real.exp 1 * ∑ h' ∈ Finset.univ.filter (fun u : Fin H ↦ h.1 ≤ u.1),
                  stepC i t h') :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun t _ ↦ h1 i t
      _ = _ := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  -- Bound the Azuma term.
  have haz_div : (∑ i : Fin M, ∑ t : Fin T,
        ∑ h' ∈ Finset.univ.filter (fun u : Fin H ↦ h.1 ≤ u.1),
          (1 + 1 / (H : ℝ)) ^ (h'.1 - h.1 + 1) *
            zetaTerm E hH hM hT δ s₀ initPolicy ω t i h') / (M : ℝ) ≤
      Real.exp 1 * Real.sqrt (8 * (H : ℝ) ^ 3 * (T : ℝ) * betaAzuma H δ / (M : ℝ)) := by
    rw [Finset.sum_comm]
    have h1 := (haz h).1
    have hdiv := div_le_div_of_nonneg_right h1 hMpos.le
    have heq : Real.sqrt (8 * (Real.exp 1) ^ 2 * (H : ℝ) ^ 2 *
          ((T : ℝ) * (H : ℝ) * (M : ℝ)) * betaAzuma H δ) / (M : ℝ) =
        Real.exp 1 * Real.sqrt (8 * (H : ℝ) ^ 3 * (T : ℝ) * betaAzuma H δ / (M : ℝ)) := by
      have hba : 0 ≤ betaAzuma H δ := le_trans zero_le_one (one_le_betaAzuma hH hδ0 hδ1)
      have hrad : 8 * (Real.exp 1) ^ 2 * (H : ℝ) ^ 2 *
            ((T : ℝ) * (H : ℝ) * (M : ℝ)) * betaAzuma H δ =
          ((Real.exp 1) * (M : ℝ)) ^ 2 *
            (8 * (H : ℝ) ^ 3 * (T : ℝ) * betaAzuma H δ / (M : ℝ)) := by
        field_simp [hMpos.ne']
      rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      field_simp [hMpos.ne']
    linarith only [hdiv, heq]
  -- Decompose `∑ stepC` into A, B, C, heterogeneity, and small-count terms.
  have hstepC_split : ∀ i t h',
      stepC i t h' ≤
        (5 * E.epsR + 15 * (H : ℝ) * E.epsP) +
        (if epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h'
            (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
            (trajAction E hH hM hT δ s₀ initPolicy ω t i h') < K then 3 * (H : ℝ) else 0) +
        (if K ≤ epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h'
            (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
            (trajAction E hH hM hT δ s₀ initPolicy ω t i h') then
          Real.sqrt (4 * betaStar (Fintype.card S) (Fintype.card A) H M T δ *
            pmfVar (epCommonEmpKernel E hH hM hT δ s₀ initPolicy ω t h'
              (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
              (trajAction E hH hM hT δ s₀ initPolicy ω t i h'))
              ((E.commonMDP hM).optValueFunc h'.succ) /
            (epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h'
              (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
              (trajAction E hH hM hT δ s₀ initPolicy ω t i h') : ℝ))
        else 0) +
        (if K ≤ epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h'
            (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
            (trajAction E hH hM hT δ s₀ initPolicy ω t i h') then
          Real.sqrt (8 * betaStar (Fintype.card S) (Fintype.card A) H M T δ *
            pmfVar (epCommonEmpKernel E hH hM hT δ s₀ initPolicy ω t h'
              (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
              (trajAction E hH hM hT δ s₀ initPolicy ω t i h'))
              (epV E hH hM hT δ s₀ initPolicy ω t h'.succ) /
            (epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h'
              (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
              (trajAction E hH hM hT δ s₀ initPolicy ω t i h') : ℝ))
        else 0) +
        (if K ≤ epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h'
            (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
            (trajAction E hH hM hT δ s₀ initPolicy ω t i h') then
          (40 * (H : ℝ) * betaCommon (Fintype.card S) (Fintype.card A) H δ
              (epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h'
                (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
                (trajAction E hH hM hT δ s₀ initPolicy ω t i h')) +
            49 * (H : ℝ) * betaStar (Fintype.card S) (Fintype.card A) H M T δ +
            3 * (H : ℝ) ^ 2 * (Fintype.card S : ℝ) *
              betaKL (Fintype.card S) (Fintype.card A) H δ
                (epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h'
                  (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
                  (trajAction E hH hM hT δ s₀ initPolicy ω t i h'))) /
            (epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h'
              (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
              (trajAction E hH hM hT δ s₀ initPolicy ω t i h') : ℝ)
        else 0) := by
    intro i t h'
    dsimp only [stepC]
    by_cases hK : K ≤ epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h'
        (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
        (trajAction E hH hM hT δ s₀ initPolicy ω t i h')
    · have hnotlt : ¬ epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h'
          (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
          (trajAction E hH hM hT δ s₀ initPolicy ω t i h') < K := not_lt.mpr hK
      simp only [hK, hnotlt, ↓reduceIte]; linarith
    · have hlt : epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h'
          (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
          (trajAction E hH hM hT δ s₀ initPolicy ω t i h') < K := not_le.mp hK
      simp only [hK, hlt, ↓reduceIte]
      have h1 := E.epsR_nonneg; have h2 := E.epsP_nonneg
      linarith [mul_nonneg hHpos.le h2]
  -- Bound the constant heterogeneity sum.
  have hhet_sum : Real.exp 1 *
      (∑ _i : Fin M, ∑ _t : Fin T,
        ∑ _h' ∈ Finset.univ.filter (fun u : Fin H ↦ h.1 ≤ u.1),
          (5 * E.epsR + 15 * (H : ℝ) * E.epsP)) / (M : ℝ) ≤
      15 * Real.exp 1 * (T : ℝ) * (H : ℝ) ^ 2 * E.epsP +
        5 * Real.exp 1 * (T : ℝ) * (H : ℝ) * E.epsR := by
    have hcard_le : ((Finset.univ.filter (fun u : Fin H ↦ h.1 ≤ u.1)).card : ℝ) ≤ (H : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)
    have hnn : 0 ≤ 5 * E.epsR + 15 * (H : ℝ) * E.epsP := by
      have := E.epsR_nonneg; have := E.epsP_nonneg; positivity
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hstep : Real.exp 1 * ((M : ℝ) * ((T : ℝ) *
          (((Finset.univ.filter (fun u : Fin H ↦ h.1 ≤ u.1)).card : ℝ) *
            (5 * E.epsR + 15 * (H : ℝ) * E.epsP)))) / (M : ℝ) ≤
        Real.exp 1 * ((M : ℝ) * ((T : ℝ) *
          ((H : ℝ) * (5 * E.epsR + 15 * (H : ℝ) * E.epsP)))) / (M : ℝ) := by
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 1).le) hMpos.le
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg T)) hMpos.le
      exact mul_le_mul_of_nonneg_right hcard_le hnn
    have hcancel : Real.exp 1 * ((M : ℝ) * ((T : ℝ) *
          ((H : ℝ) * (5 * E.epsR + 15 * (H : ℝ) * E.epsP)))) / (M : ℝ) =
        15 * Real.exp 1 * (T : ℝ) * (H : ℝ) ^ 2 * E.epsP +
          5 * Real.exp 1 * (T : ℝ) * (H : ℝ) * E.epsR := by
      field_simp [hMpos.ne']; ring
    linarith only [hstep, hcancel]
  -- Bound the small-count sum via `pigeonhole_bounds.3` and `K ≤ 2 M`.
  have hsmall_sum : Real.exp 1 *
      (∑ i : Fin M, ∑ t : Fin T,
        ∑ h' ∈ Finset.univ.filter (fun u : Fin H ↦ h.1 ≤ u.1),
          if epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h'
              (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
              (trajAction E hH hM hT δ s₀ initPolicy ω t i h') < K then 3 * (H : ℝ) else 0) /
        (M : ℝ) ≤
      18 * Real.exp 1 * (H : ℝ) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) := by
    have hpig := (pigeonhole_bounds E hH hM hT hδ0 hδ1 s₀ initPolicy hcnt).2.2
    dsimp only at hpig
    have hle_all : ∑ i : Fin M, ∑ t : Fin T,
          ∑ h' ∈ Finset.univ.filter (fun u : Fin H ↦ h.1 ≤ u.1),
            (if epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h'
                (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
                (trajAction E hH hM hT δ s₀ initPolicy ω t i h') < K then 3 * (H : ℝ) else 0) ≤
        3 * (H : ℝ) * ∑ i : Fin M, ∑ t : Fin T, ∑ h' : Fin H,
          if epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h'
              (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
              (trajAction E hH hM hT δ s₀ initPolicy ω t i h') < K then (1 : ℝ) else 0 := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun t _ ↦ ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ ↦ by split_ifs <;> positivity) |>.trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun h' _ ↦ by split_ifs <;> ring
    have hK_le : (K : ℝ) ≤ 2 * (M : ℝ) := by
      have : K ≤ 2 * M := max_le (by omega) (by omega)
      exact_mod_cast this
    have hmul : Real.exp 1 * (3 * (H : ℝ) *
          (3 * (K : ℝ) * (H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ))) / (M : ℝ) ≤
        18 * Real.exp 1 * (H : ℝ) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) := by
      rw [div_le_iff₀ hMpos]
      have hfactor : Real.exp 1 * (3 * (H : ℝ) *
            (3 * (K : ℝ) * (H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ))) =
          (K : ℝ) * (9 * Real.exp 1 * (H : ℝ) ^ 2 * (Fintype.card S : ℝ) *
            (Fintype.card A : ℝ)) := by ring
      have hrhs : 18 * Real.exp 1 * (H : ℝ) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
            (M : ℝ) =
          (2 * (M : ℝ)) * (9 * Real.exp 1 * (H : ℝ) ^ 2 * (Fintype.card S : ℝ) *
            (Fintype.card A : ℝ)) := by ring
      rw [hfactor, hrhs]
      exact mul_le_mul_of_nonneg_right hK_le (by positivity)
    have hcomb : Real.exp 1 * (∑ i : Fin M, ∑ t : Fin T,
          ∑ h' ∈ Finset.univ.filter (fun u : Fin H ↦ h.1 ≤ u.1),
            if epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h'
                (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
                (trajAction E hH hM hT δ s₀ initPolicy ω t i h') < K then 3 * (H : ℝ) else 0) /
          (M : ℝ) ≤
        Real.exp 1 * (3 * (H : ℝ) *
          (3 * (K : ℝ) * (H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ))) / (M : ℝ) := by
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 1).le) hMpos.le
      exact hle_all.trans (mul_le_mul_of_nonneg_left hpig (by positivity))
    exact hcomb.trans hmul
  -- Combine all sums!
  have hsumC_le : Real.exp 1 *
      (∑ i : Fin M, ∑ t : Fin T,
        ∑ h' ∈ Finset.univ.filter (fun u : Fin H ↦ h.1 ≤ u.1), stepC i t h') / (M : ℝ) ≤
      regretATerm E hH hM hT δ s₀ initPolicy ω h +
      regretBTerm E hH hM hT δ s₀ initPolicy ω h +
      regretCTerm E hH hM hT δ s₀ initPolicy ω h +
      15 * Real.exp 1 * (T : ℝ) * (H : ℝ) ^ 2 * E.epsP +
      5 * Real.exp 1 * (T : ℝ) * (H : ℝ) * E.epsR +
      18 * Real.exp 1 * (H : ℝ) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) := by
    have hsum_step : ∑ i : Fin M, ∑ t : Fin T,
          ∑ h' ∈ Finset.univ.filter (fun u : Fin H ↦ h.1 ≤ u.1), stepC i t h' ≤
        (∑ _i : Fin M, ∑ _t : Fin T,
          ∑ _h' ∈ Finset.univ.filter (fun u : Fin H ↦ h.1 ≤ u.1),
            (5 * E.epsR + 15 * (H : ℝ) * E.epsP)) +
        (∑ i : Fin M, ∑ t : Fin T,
          ∑ h' ∈ Finset.univ.filter (fun u : Fin H ↦ h.1 ≤ u.1),
            if epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h'
                (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
                (trajAction E hH hM hT δ s₀ initPolicy ω t i h') < K then 3 * (H : ℝ) else 0) +
        (∑ i : Fin M, ∑ t : Fin T,
          ∑ h' ∈ Finset.univ.filter (fun u : Fin H ↦ h.1 ≤ u.1),
            if K ≤ epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h'
                (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
                (trajAction E hH hM hT δ s₀ initPolicy ω t i h') then
              Real.sqrt (4 * betaStar (Fintype.card S) (Fintype.card A) H M T δ *
                pmfVar (epCommonEmpKernel E hH hM hT δ s₀ initPolicy ω t h'
                  (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
                  (trajAction E hH hM hT δ s₀ initPolicy ω t i h'))
                  ((E.commonMDP hM).optValueFunc h'.succ) /
                (epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h'
                  (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
                  (trajAction E hH hM hT δ s₀ initPolicy ω t i h') : ℝ))
            else 0) +
        (∑ i : Fin M, ∑ t : Fin T,
          ∑ h' ∈ Finset.univ.filter (fun u : Fin H ↦ h.1 ≤ u.1),
            if K ≤ epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h'
                (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
                (trajAction E hH hM hT δ s₀ initPolicy ω t i h') then
              Real.sqrt (8 * betaStar (Fintype.card S) (Fintype.card A) H M T δ *
                pmfVar (epCommonEmpKernel E hH hM hT δ s₀ initPolicy ω t h'
                  (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
                  (trajAction E hH hM hT δ s₀ initPolicy ω t i h'))
                  (epV E hH hM hT δ s₀ initPolicy ω t h'.succ) /
                (epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h'
                  (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
                  (trajAction E hH hM hT δ s₀ initPolicy ω t i h') : ℝ))
            else 0) +
        (∑ i : Fin M, ∑ t : Fin T,
          ∑ h' ∈ Finset.univ.filter (fun u : Fin H ↦ h.1 ≤ u.1),
            if K ≤ epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h'
                (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
                (trajAction E hH hM hT δ s₀ initPolicy ω t i h') then
              (40 * (H : ℝ) * betaCommon (Fintype.card S) (Fintype.card A) H δ
                  (epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h'
                    (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
                    (trajAction E hH hM hT δ s₀ initPolicy ω t i h')) +
                49 * (H : ℝ) * betaStar (Fintype.card S) (Fintype.card A) H M T δ +
                3 * (H : ℝ) ^ 2 * (Fintype.card S : ℝ) *
                  betaKL (Fintype.card S) (Fintype.card A) H δ
                    (epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h'
                      (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
                      (trajAction E hH hM hT δ s₀ initPolicy ω t i h'))) /
                (epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h'
                  (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
                  (trajAction E hH hM hT δ s₀ initPolicy ω t i h') : ℝ)
            else 0) := by
      have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
        Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦
          Finset.sum_le_sum fun h' (_ : h' ∈ Finset.univ.filter (fun u : Fin H ↦ h.1 ≤ u.1)) ↦
            hstepC_split i t h'
      simpa only [Finset.sum_add_distrib] using h
    have hmul_div := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsum_step (Real.exp_pos 1).le) hMpos.le
    rw [mul_add, mul_add, mul_add, mul_add, add_div, add_div, add_div, add_div] at hmul_div
    have hA_eq : Real.exp 1 *
        (∑ i : Fin M, ∑ t : Fin T,
          ∑ h' ∈ Finset.univ.filter (fun u : Fin H ↦ h.1 ≤ u.1),
            if K ≤ epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h'
                (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
                (trajAction E hH hM hT δ s₀ initPolicy ω t i h') then
              Real.sqrt (4 * betaStar (Fintype.card S) (Fintype.card A) H M T δ *
                pmfVar (epCommonEmpKernel E hH hM hT δ s₀ initPolicy ω t h'
                  (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
                  (trajAction E hH hM hT δ s₀ initPolicy ω t i h'))
                  ((E.commonMDP hM).optValueFunc h'.succ) /
                (epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h'
                  (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
                  (trajAction E hH hM hT δ s₀ initPolicy ω t i h') : ℝ))
            else 0) / (M : ℝ) =
        regretATerm E hH hM hT δ s₀ initPolicy ω h := rfl
    have hB_eq : Real.exp 1 *
        (∑ i : Fin M, ∑ t : Fin T,
          ∑ h' ∈ Finset.univ.filter (fun u : Fin H ↦ h.1 ≤ u.1),
            if K ≤ epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h'
                (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
                (trajAction E hH hM hT δ s₀ initPolicy ω t i h') then
              Real.sqrt (8 * betaStar (Fintype.card S) (Fintype.card A) H M T δ *
                pmfVar (epCommonEmpKernel E hH hM hT δ s₀ initPolicy ω t h'
                  (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
                  (trajAction E hH hM hT δ s₀ initPolicy ω t i h'))
                  (epV E hH hM hT δ s₀ initPolicy ω t h'.succ) /
                (epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h'
                  (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
                  (trajAction E hH hM hT δ s₀ initPolicy ω t i h') : ℝ))
            else 0) / (M : ℝ) =
        regretBTerm E hH hM hT δ s₀ initPolicy ω h := rfl
    have hC_eq : Real.exp 1 *
        (∑ i : Fin M, ∑ t : Fin T,
          ∑ h' ∈ Finset.univ.filter (fun u : Fin H ↦ h.1 ≤ u.1),
            if K ≤ epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h'
                (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
                (trajAction E hH hM hT δ s₀ initPolicy ω t i h') then
              (40 * (H : ℝ) * betaCommon (Fintype.card S) (Fintype.card A) H δ
                  (epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h'
                    (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
                    (trajAction E hH hM hT δ s₀ initPolicy ω t i h')) +
                49 * (H : ℝ) * betaStar (Fintype.card S) (Fintype.card A) H M T δ +
                3 * (H : ℝ) ^ 2 * (Fintype.card S : ℝ) *
                  betaKL (Fintype.card S) (Fintype.card A) H δ
                    (epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h'
                      (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
                      (trajAction E hH hM hT δ s₀ initPolicy ω t i h'))) /
                (epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h'
                  (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
                  (trajAction E hH hM hT δ s₀ initPolicy ω t i h') : ℝ)
            else 0) / (M : ℝ) =
        regretCTerm E hH hM hT δ s₀ initPolicy ω h := rfl
    rw [hA_eq, hB_eq, hC_eq] at hmul_div
    linarith only [hmul_div, hhet_sum, hsmall_sum]
  have hmain_div := div_le_div_of_nonneg_right hsum_main hMpos.le
  rw [add_div] at hmain_div
  unfold partialUpperCommonRegret regretUTerm
  linarith only [hmain_div, haz_div, hsumC_le]


end RegretDecomposition

end Papers.arxiv_2410_22908
