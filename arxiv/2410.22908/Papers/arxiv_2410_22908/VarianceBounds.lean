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

public import Papers.arxiv_2410_22908.RegretDecomposition

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cumulative Empirical Variance Bounds (Lemma D.5)

This module formalizes **Lemma D.5** (`lem:bound_sum_variance`) from Appendix D.2 of
`arXiv:2410.22908`, bounding the episode-and-agent averaged empirical variances of both the optimal
common value function `V^{c, ⋆}` and the optimistic server value estimates `V̂_{t, h+1}` on
`masterEvent` (`G(δ)`).

## Main results

* `sum_var_opt_le`: cumulative empirical variance bound for `V^{c, ⋆}`.
* `sum_var_est_le`: cumulative empirical variance bound for `V̂_{t, h+1}`.
-/

public section

namespace Papers.arxiv_2410_22908

universe u v

open scoped BigOperators

section VarianceBounds

variable {S : Type u} {A : Type v} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
  [DecidableEq S] [DecidableEq A] {H M T : ℕ}

/-! ### Lemma D.5 (`lem:bound_sum_variance`): Cumulative Empirical Variance Bounds -/

private noncomputable def cumEmpVarSum (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M)
    (hT : 0 < T) (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H) (ω : FedTape S A H M T)
    (f : Fin T → Fin H → S → ℝ) : ℝ :=
  (∑ i : Fin M, ∑ t : Fin T, ∑ h : Fin H,
    let s := trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc
    let a := trajAction E hH hM hT δ s₀ initPolicy ω t i h
    if max 2 M ≤ epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h s a then
      pmfVar (epCommonEmpKernel E hH hM hT δ s₀ initPolicy ω t h s a) (f t h)
    else 0) / (M : ℝ)

/-- Shared core of **Lemma D.5 (`lem:bound_sum_variance`)** for a horizon-indexed family of
functions `f : Fin T → Fin H → S → ℝ` bounded in `[0, H]` satisfying
`|f t h s' - V^{i, π_t}_{h+1}(s')| ≤ C_p H² ε_p + C_r H ε_r + (V̂ - V^{c, π_t})`. -/
private theorem sum_var_common_core (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M)
    (hT : 0 < T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (s₀ : Fin T → S) (initPolicy : Policy S A H)
    {ω : FedTape S A H M T} (hω : ω ∈ masterEvent E hH hM hT δ s₀ initPolicy)
    (f : Fin T → Fin H → S → ℝ) (Cp Cr : ℝ)
    (hf_bdd : ∀ t h s', 0 ≤ f t h s' ∧ f t h s' ≤ (H : ℝ))
    (hf_diff : ∀ t i h s',
      |f t h s' - (E.agentMDP i).valueFunc
          (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.succ s'| ≤
        Cp * E.epsP * (H : ℝ) ^ 2 + Cr * E.epsR * (H : ℝ) +
          (epV E hH hM hT δ s₀ initPolicy ω t h.succ s' -
            (E.commonMDP hM).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.succ s')) :
    cumEmpVarSum E hH hM hT δ s₀ initPolicy ω f ≤
      2 * (H : ℝ) ^ 2 * (T : ℝ) +
      2 * (H : ℝ) ^ 2 * regretUTerm E hH hM hT δ s₀ initPolicy ω ⟨0, hH⟩ +
      (6 + 2 * Cp) * (H : ℝ) ^ 4 * (T : ℝ) * E.epsP +
      (2 * Cr) * (H : ℝ) ^ 3 * (T : ℝ) * E.epsR +
      49 * (H : ℝ) ^ 3 * betaMax (Fintype.card S) (Fintype.card A) H M T δ *
        (Fintype.card S : ℝ) * Real.sqrt ((Fintype.card A : ℝ) * (T : ℝ) / (M : ℝ)) := by
  let K := max 2 M
  let B := betaMax (Fintype.card S) (Fintype.card A) H M T δ
  change (∑ i : Fin M, ∑ t : Fin T, ∑ h : Fin H,
    let s := trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc
    let a := trajAction E hH hM hT δ s₀ initPolicy ω t i h
    if K ≤ epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h s a then
      pmfVar (epCommonEmpKernel E hH hM hT δ s₀ initPolicy ω t h s a) (f t h)
    else 0) / (M : ℝ) ≤ _
  have hkl : ω ∈ eventKL E hH hM hT δ s₀ initPolicy := hω.1.1.1.1.1
  have hvar : ω ∈ eventVar E hH hM hT δ s₀ initPolicy := hω.1.1.2
  have hcnt : ω ∈ eventCount E hH hM hT δ s₀ initPolicy := hω.1.2
  have haz : ω ∈ eventAzuma E hH hM hT δ s₀ initPolicy := hω.2
  have hS : 0 < Fintype.card S := Fintype.card_pos
  have hA : 0 < Fintype.card A := Fintype.card_pos
  have hS1 : (1 : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast hS
  have hA1 : (1 : ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast hA
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hB1 : 1 ≤ B := one_le_betaMax hM hT δ
  have hsqrtB_le : Real.sqrt B ≤ B := by
    have hsq : B ≤ B ^ 2 := by nlinarith only [hB1]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by linarith only [hB1]))
  have hsqrtA1 : 1 ≤ Real.sqrt (Fintype.card A : ℝ) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (Fintype.card A : ℝ) := Real.sqrt_le_sqrt hA1
  have hsqrtH_le : Real.sqrt (H : ℝ) ≤ (H : ℝ) := by
    have hsq : (H : ℝ) ≤ (H : ℝ) ^ 2 := by nlinarith only [hH1]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hHpos.le)
  -- Pointwise decomposition into Terms X, Y, Z.
  have hpt : ∀ (i : Fin M) (t : Fin T) (h : Fin H),
      let s := trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc
      let a := trajAction E hH hM hT δ s₀ initPolicy ω t i h
      let N := epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h s a
      (if K ≤ N then pmfVar (epCommonEmpKernel E hH hM hT δ s₀ initPolicy ω t h s a) (f t h)
        else 0) ≤
      (6 * (H : ℝ) ^ 2 * E.epsP +
        3 * (H : ℝ) ^ 2 * Real.sqrt (2 * (Fintype.card S : ℝ) * B) *
          (if K ≤ N then (1 : ℝ) / Real.sqrt (N : ℝ) else 0)) +
      2 * pmfVar (E.agentKernel i h s a)
        ((E.agentMDP i).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.succ) +
      2 * (H : ℝ) * (Cp * E.epsP * (H : ℝ) ^ 2 + Cr * E.epsR * (H : ℝ) +
        zetaTerm E hH hM hT δ s₀ initPolicy ω t i h +
        (epV E hH hM hT δ s₀ initPolicy ω t h.succ
            (trajState E hH hM hT δ s₀ initPolicy ω t i h.succ) -
          (E.commonMDP hM).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.succ
            (trajState E hH hM hT δ s₀ initPolicy ω t i h.succ))) := by
    intro i t h s a N
    have hZ_nn : 0 ≤ pmfExpect (E.agentKernel i h s a)
        (fun s' ↦ |f t h s' - (E.agentMDP i).valueFunc
          (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.succ s'|) :=
      pmfExpect_nonneg _ fun _ ↦ abs_nonneg _
    have hZ_le : pmfExpect (E.agentKernel i h s a)
          (fun s' ↦ |f t h s' - (E.agentMDP i).valueFunc
            (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.succ s'|) ≤
        Cp * E.epsP * (H : ℝ) ^ 2 + Cr * E.epsR * (H : ℝ) +
          zetaTerm E hH hM hT δ s₀ initPolicy ω t i h +
          (epV E hH hM hT δ s₀ initPolicy ω t h.succ
              (trajState E hH hM hT δ s₀ initPolicy ω t i h.succ) -
            (E.commonMDP hM).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.succ
              (trajState E hH hM hT δ s₀ initPolicy ω t i h.succ)) := by
      calc
        pmfExpect (E.agentKernel i h s a) _
            ≤ pmfExpect (E.agentKernel i h s a)
                (fun s' ↦ (Cp * E.epsP * (H : ℝ) ^ 2 + Cr * E.epsR * (H : ℝ)) +
                  (epV E hH hM hT δ s₀ initPolicy ω t h.succ s' -
                    (E.commonMDP hM).valueFunc
                      (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.succ s')) :=
              pmfExpect_mono _ fun s' ↦ by linarith only [hf_diff t i h s']
        _ = (Cp * E.epsP * (H : ℝ) ^ 2 + Cr * E.epsR * (H : ℝ)) +
              pmfExpect (E.agentKernel i h s a)
                (fun s' ↦ epV E hH hM hT δ s₀ initPolicy ω t h.succ s' -
                  (E.commonMDP hM).valueFunc
                    (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.succ s') := by
              rw [pmfExpect_add, pmfExpect_const]
        _ = _ := by rw [zetaTerm_eq]; dsimp only [s, a]; ring
    split_ifs with hK
    · have hNpos : 0 < N := lt_of_lt_of_le (by norm_num) ((le_max_left 2 M).trans hK)
      have hNle : N ≤ M * T := epGlobalCnt_le_mul E hH hM hT hδ0 hδ1 s₀ initPolicy ω t h s a
      have hkl_p := hkl t h s a hNpos
      have h1 := pmfVar_le_add_three_mul_l1 (E.agentKernel i h s a)
        (epCommonEmpKernel E hH hM hT δ s₀ initPolicy ω t h s a) hHpos.le
        (fun x ↦ (hf_bdd t h x).1) (fun x ↦ (hf_bdd t h x).2)
      have hl1_tri : pmfL1Dist (E.agentKernel i h s a)
            (epCommonEmpKernel E hH hM hT δ s₀ initPolicy ω t h s a) ≤
          2 * E.epsP +
            Real.sqrt (2 * (Fintype.card S : ℝ) * B) * ((1 : ℝ) / Real.sqrt (N : ℝ)) := by
        have htri : pmfL1Dist (E.agentKernel i h s a)
              (epCommonEmpKernel E hH hM hT δ s₀ initPolicy ω t h s a) ≤
            pmfL1Dist (E.agentKernel i h s a) (E.commonKernel h s a) +
              pmfL1Dist (epCommonEmpKernel E hH hM hT δ s₀ initPolicy ω t h s a)
                (E.commonKernel h s a) := by
          rw [pmfL1Dist_comm (epCommonEmpKernel _ _ _ _ _ _ _ _ _ _ _ _)]
          exact pmfL1Dist_triangle _ (E.commonKernel h s a) _
        have hhet : pmfL1Dist (E.agentKernel i h s a) (E.commonKernel h s a) ≤ 2 * E.epsP := by
          rw [pmfL1Dist_comm]; exact E.l1_kernel_diff_le_two_mul i h s a
        have hkl_l1 := pmfL1Dist_le_of_kl_bound hkl_p.1 hkl_p.2
        have hbkl_le : betaKL (Fintype.card S) (Fintype.card A) H δ N ≤ B :=
          betaKL_le_betaMax (Fintype.card S) (Fintype.card A) H M T δ hNle
        have hsqrt_le : Real.sqrt (2 * ((Fintype.card S : ℝ) *
              betaKL (Fintype.card S) (Fintype.card A) H δ N / (N : ℝ))) ≤
            Real.sqrt (2 * (Fintype.card S : ℝ) * B) * ((1 : ℝ) / Real.sqrt (N : ℝ)) := by
          have h1 : 2 * ((Fintype.card S : ℝ) *
                betaKL (Fintype.card S) (Fintype.card A) H δ N / (N : ℝ)) ≤
              (2 * (Fintype.card S : ℝ) * B) / (N : ℝ) := by
            rw [show 2 * ((Fintype.card S : ℝ) *
                  betaKL (Fintype.card S) (Fintype.card A) H δ N / (N : ℝ)) =
                (2 * (Fintype.card S : ℝ) *
                  betaKL (Fintype.card S) (Fintype.card A) H δ N) / (N : ℝ) by ring]
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hbkl_le (by positivity)) (Nat.cast_nonneg N)
          calc
            Real.sqrt _ ≤ Real.sqrt ((2 * (Fintype.card S : ℝ) * B) / (N : ℝ)) :=
              Real.sqrt_le_sqrt h1
            _ = Real.sqrt (2 * (Fintype.card S : ℝ) * B) / Real.sqrt (N : ℝ) :=
              Real.sqrt_div (by positivity) _
            _ = Real.sqrt (2 * (Fintype.card S : ℝ) * B) * ((1 : ℝ) / Real.sqrt (N : ℝ)) := by
              ring
        linarith only [htri, hhet, hkl_l1, hsqrt_le]
      have h2 := pmfVar_le_two_mul_add_two_mul (E.agentKernel i h s a)
        (f := f t h)
        (g := (E.agentMDP i).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.succ)
        (fun x ↦ (hf_bdd t h x).1) (fun x ↦ (hf_bdd t h x).2)
        (fun x ↦ (E.agentMDP i).valueFunc_nonneg _ _ x)
        (fun x ↦ (E.agentMDP i).valueFunc_le_horizon _ _ x)
      have hX_mul : 3 * (H : ℝ) ^ 2 * pmfL1Dist (E.agentKernel i h s a)
            (epCommonEmpKernel E hH hM hT δ s₀ initPolicy ω t h s a) ≤
          6 * (H : ℝ) ^ 2 * E.epsP +
            3 * (H : ℝ) ^ 2 * Real.sqrt (2 * (Fintype.card S : ℝ) * B) *
              ((1 : ℝ) / Real.sqrt (N : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_left hl1_tri (by positivity : (0 : ℝ) ≤ 3 * (H : ℝ) ^ 2)
        linarith only [hm]
      have hZ_mul : 2 * (H : ℝ) * pmfExpect (E.agentKernel i h s a)
            (fun s' ↦ |f t h s' - (E.agentMDP i).valueFunc
              (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.succ s'|) ≤
          2 * (H : ℝ) * (Cp * E.epsP * (H : ℝ) ^ 2 + Cr * E.epsR * (H : ℝ) +
            zetaTerm E hH hM hT δ s₀ initPolicy ω t i h +
            (epV E hH hM hT δ s₀ initPolicy ω t h.succ
                (trajState E hH hM hT δ s₀ initPolicy ω t i h.succ) -
              (E.commonMDP hM).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.succ
                (trajState E hH hM hT δ s₀ initPolicy ω t i h.succ))) :=
        mul_le_mul_of_nonneg_left hZ_le (by positivity)
      linarith only [h1, h2, hX_mul, hZ_mul]
    · have h1 : 0 ≤ 6 * (H : ℝ) ^ 2 * E.epsP := by have := E.epsP_nonneg; positivity
      have h2 : 0 ≤ 2 * pmfVar (E.agentKernel i h s a)
          ((E.agentMDP i).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.succ) :=
        mul_nonneg (by norm_num) (pmfVar_nonneg _ _)
      have h3 : 0 ≤ 2 * (H : ℝ) * (Cp * E.epsP * (H : ℝ) ^ 2 + Cr * E.epsR * (H : ℝ) +
          zetaTerm E hH hM hT δ s₀ initPolicy ω t i h +
          (epV E hH hM hT δ s₀ initPolicy ω t h.succ
              (trajState E hH hM hT δ s₀ initPolicy ω t i h.succ) -
            (E.commonMDP hM).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.succ
              (trajState E hH hM hT δ s₀ initPolicy ω t i h.succ))) :=
        mul_nonneg (by positivity) (hZ_nn.trans hZ_le)
      simp only [mul_zero, add_zero]
      linarith only [h1, h2, h3]
  -- Bound Term X via `pigeonhole_bounds.2`.
  have hTermX : (∑ i : Fin M, ∑ t : Fin T, ∑ h : Fin H,
        (6 * (H : ℝ) ^ 2 * E.epsP +
          3 * (H : ℝ) ^ 2 * Real.sqrt (2 * (Fintype.card S : ℝ) * B) *
            (if K ≤ epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h
                (trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc)
                (trajAction E hH hM hT δ s₀ initPolicy ω t i h)
              then (1 : ℝ) / Real.sqrt (epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h
                (trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc)
                (trajAction E hH hM hT δ s₀ initPolicy ω t i h) : ℝ) else 0))) / (M : ℝ) ≤
      6 * (H : ℝ) ^ 4 * (T : ℝ) * E.epsP +
        34 * (H : ℝ) ^ 3 * B * (Fintype.card S : ℝ) *
          Real.sqrt ((Fintype.card A : ℝ) * (T : ℝ) / (M : ℝ)) := by
    simp_rw [Finset.sum_add_distrib]
    rw [add_div]
    have hX1 : (∑ _i : Fin M, ∑ _t : Fin T, ∑ _h : Fin H, 6 * (H : ℝ) ^ 2 * E.epsP) / (M : ℝ) ≤
        6 * (H : ℝ) ^ 4 * (T : ℝ) * E.epsP := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have heq : (M : ℝ) * ((T : ℝ) * ((H : ℝ) * (6 * (H : ℝ) ^ 2 * E.epsP))) / (M : ℝ) =
          6 * (H : ℝ) ^ 3 * (T : ℝ) * E.epsP := by field_simp [hMpos.ne']
      have hH34 : (H : ℝ) ^ 3 ≤ (H : ℝ) ^ 4 := by
        rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hH1
      have hnn : 0 ≤ 6 * (T : ℝ) * E.epsP := by have := E.epsP_nonneg; positivity
      rw [heq]
      have hm := mul_le_mul_of_nonneg_right hH34 hnn
      linarith only [hm]
    have hX2 : (∑ i : Fin M, ∑ t : Fin T, ∑ h : Fin H,
          3 * (H : ℝ) ^ 2 * Real.sqrt (2 * (Fintype.card S : ℝ) * B) *
            (if K ≤ epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h
                (trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc)
                (trajAction E hH hM hT δ s₀ initPolicy ω t i h)
              then (1 : ℝ) / Real.sqrt (epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h
                (trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc)
                (trajAction E hH hM hT δ s₀ initPolicy ω t i h) : ℝ) else 0)) / (M : ℝ) ≤
        34 * (H : ℝ) ^ 3 * B * (Fintype.card S : ℝ) *
          Real.sqrt ((Fintype.card A : ℝ) * (T : ℝ) / (M : ℝ)) := by
      simp_rw [← Finset.mul_sum]
      have hpig := (pigeonhole_bounds E hH hM hT hδ0 hδ1 s₀ initPolicy hcnt).2.1
      dsimp only at hpig
      have h1 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpig (by positivity :
          (0 : ℝ) ≤ 3 * (H : ℝ) ^ 2 * Real.sqrt (2 * (Fintype.card S : ℝ) * B))) hMpos.le
      have h24 : 24 * Real.sqrt 2 ≤ (34 : ℝ) := by
        have hsq : (24 * Real.sqrt 2) ^ 2 ≤ (34 : ℝ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        exact (Real.sqrt_sq (by positivity)).symm.trans_le
          ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by norm_num)))
      have hrew : 3 * (H : ℝ) ^ 2 * Real.sqrt (2 * (Fintype.card S : ℝ) * B) *
            (8 * (H : ℝ) * Real.sqrt ((Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
              (M : ℝ) * (T : ℝ))) / (M : ℝ) =
          (24 * Real.sqrt 2) * (H : ℝ) ^ 3 * Real.sqrt B * (Fintype.card S : ℝ) *
            Real.sqrt ((Fintype.card A : ℝ) * (T : ℝ) / (M : ℝ)) := by
        have hrad1 : Real.sqrt (2 * (Fintype.card S : ℝ) * B) =
            Real.sqrt 2 * Real.sqrt (Fintype.card S : ℝ) * Real.sqrt B := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
        have hrad2 : Real.sqrt ((Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
              (M : ℝ) * (T : ℝ)) =
            Real.sqrt (Fintype.card S : ℝ) * (M : ℝ) *
              Real.sqrt ((Fintype.card A : ℝ) * (T : ℝ) / (M : ℝ)) := by
          have heq : (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (M : ℝ) * (T : ℝ) =
              ((Fintype.card S : ℝ) * (M : ℝ) ^ 2) *
                ((Fintype.card A : ℝ) * (T : ℝ) / (M : ℝ)) := by
            field_simp [hMpos.ne']
          rw [heq, Real.sqrt_mul (by positivity), Real.sqrt_mul (Nat.cast_nonneg _),
            Real.sqrt_sq hMpos.le]
        rw [hrad1, hrad2]
        have hsqS : Real.sqrt (Fintype.card S : ℝ) * Real.sqrt (Fintype.card S : ℝ) =
            (Fintype.card S : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
        field_simp [hMpos.ne']
        nlinarith only [hsqS]
      have h3 : (24 * Real.sqrt 2) * (H : ℝ) ^ 3 * Real.sqrt B * (Fintype.card S : ℝ) *
            Real.sqrt ((Fintype.card A : ℝ) * (T : ℝ) / (M : ℝ)) ≤
          34 * (H : ℝ) ^ 3 * B * (Fintype.card S : ℝ) *
            Real.sqrt ((Fintype.card A : ℝ) * (T : ℝ) / (M : ℝ)) := by
        have hm1 : 24 * Real.sqrt 2 * Real.sqrt B ≤ 34 * B :=
          mul_le_mul h24 hsqrtB_le (Real.sqrt_nonneg _) (by norm_num)
        have hnn : 0 ≤ (H : ℝ) ^ 3 * (Fintype.card S : ℝ) *
            Real.sqrt ((Fintype.card A : ℝ) * (T : ℝ) / (M : ℝ)) := by positivity
        nlinarith only [hm1, hnn]
      linarith only [h1, hrew, h3]
    exact add_le_add hX1 hX2
  -- Bound Term Y via `eventVar`.
  have hTermY : (∑ i : Fin M, ∑ t : Fin T, ∑ h : Fin H,
        2 * pmfVar (E.agentKernel i h
          (trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc)
          (trajAction E hH hM hT δ s₀ initPolicy ω t i h))
          ((E.agentMDP i).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.succ)) / (M : ℝ) ≤
      2 * (H : ℝ) ^ 2 * (T : ℝ) +
        9 * (H : ℝ) ^ 3 * B * (Fintype.card S : ℝ) *
          Real.sqrt ((Fintype.card A : ℝ) * (T : ℝ) / (M : ℝ)) := by
    have hv := hvar ⟨T - 1, by omega⟩
    have hfilt : Finset.univ.filter (fun t' : Fin T ↦ t'.1 ≤ (⟨T - 1, by omega⟩ : Fin T).1) =
        Finset.univ := by
      ext t'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
    have hTsub : (⟨T - 1, by omega⟩ : Fin T).1 + 1 = T := by dsimp; omega
    rw [hfilt, hTsub] at hv
    have hswap : ∑ i : Fin M, ∑ t : Fin T, ∑ h : Fin H,
          2 * pmfVar (E.agentKernel i h
            (trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc)
            (trajAction E hH hM hT δ s₀ initPolicy ω t i h))
            ((E.agentMDP i).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.succ) =
        2 * ∑ t : Fin T, ∑ i : Fin M, ∑ h : Fin H,
          pmfVar (E.agentKernel i h
            (trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc)
            (trajAction E hH hM hT δ s₀ initPolicy ω t i h))
            ((E.agentMDP i).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.succ) := by
      rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
    rw [hswap]
    have hdiv := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hv (by norm_num : (0 : ℝ) ≤ 2)) hMpos.le
    have hbvar_le : betaVar M δ T ≤ B :=
      betaVar_le_betaMax (Fintype.card S) (Fintype.card A) H M T δ
    have hY1 : 2 * Real.sqrt (2 * (H : ℝ) ^ 5 * (M : ℝ) * (T : ℝ) * betaVar M δ T) / (M : ℝ) ≤
        3 * (H : ℝ) ^ 3 * B * (Fintype.card S : ℝ) *
          Real.sqrt ((Fintype.card A : ℝ) * (T : ℝ) / (M : ℝ)) := by
      have hsq :
          (2 * Real.sqrt (2 * (H : ℝ) ^ 5 * (M : ℝ) * (T : ℝ) * betaVar M δ T) / (M : ℝ)) ^ 2 ≤
          (3 * (H : ℝ) ^ 3 * B * (Fintype.card S : ℝ) *
            Real.sqrt ((Fintype.card A : ℝ) * (T : ℝ) / (M : ℝ))) ^ 2 := by
        have hbv0 : 0 ≤ betaVar M δ T := le_trans zero_le_one (one_le_betaVar hδ0 hδ1 T)
        rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
        have hlhs : 2 ^ 2 * (2 * (H : ℝ) ^ 5 * (M : ℝ) * (T : ℝ) * betaVar M δ T) / (M : ℝ) ^ 2 =
            8 * (H : ℝ) ^ 5 * betaVar M δ T * ((T : ℝ) / (M : ℝ)) := by
          field_simp [hMpos.ne']; ring
        have hrhs : (3 * (H : ℝ) ^ 3 * B * (Fintype.card S : ℝ)) ^ 2 *
              ((Fintype.card A : ℝ) * (T : ℝ) / (M : ℝ)) =
            9 * (H : ℝ) ^ 6 * B ^ 2 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) *
              ((T : ℝ) / (M : ℝ)) := by ring
        rw [hlhs, hrhs]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hH56 : (H : ℝ) ^ 5 ≤ (H : ℝ) ^ 6 := by
          rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hH1
        have hBB2 : betaVar M δ T ≤ B ^ 2 := hbvar_le.trans (by nlinarith only [hB1])
        have hSA : (1 : ℝ) ≤ (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) := by
          have hS2 : (1 : ℝ) ≤ (Fintype.card S : ℝ) ^ 2 := by nlinarith only [hS1]
          nlinarith only [hS2, hA1]
        have hm1 : 8 * (H : ℝ) ^ 5 * betaVar M δ T ≤ 9 * (H : ℝ) ^ 6 * B ^ 2 := by
          have h56 : (H : ℝ) ^ 5 * betaVar M δ T ≤ (H : ℝ) ^ 6 * B ^ 2 :=
            mul_le_mul hH56 hBB2 hbv0 (by positivity)
          have hnn : 0 ≤ (H : ℝ) ^ 6 * B ^ 2 := by positivity
          linarith only [h56, hnn]
        have hm2 := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ 9 * (H : ℝ) ^ 6 * B ^ 2) hSA
        linarith only [hm1, hm2]
      exact (Real.sqrt_sq (by positivity)).symm.trans_le
        ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity)))
    have hY2 : 2 * (3 * (H : ℝ) ^ 3 * betaVar M δ T) / (M : ℝ) ≤
        6 * (H : ℝ) ^ 3 * B * (Fintype.card S : ℝ) *
          Real.sqrt ((Fintype.card A : ℝ) * (T : ℝ) / (M : ℝ)) := by
      have hinvM : 1 / (M : ℝ) ≤ Real.sqrt ((Fintype.card A : ℝ) * (T : ℝ) / (M : ℝ)) := by
        have hsq : (1 / (M : ℝ)) ^ 2 ≤ (Fintype.card A : ℝ) * (T : ℝ) / (M : ℝ) := by
          rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) hMpos]
          have hAT : (1 : ℝ) ≤ (Fintype.card A : ℝ) * (T : ℝ) := by nlinarith only [hA1, hT1]
          nlinarith only [hM1, hAT]
        exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq)
      have h1 : 2 * (3 * (H : ℝ) ^ 3 * betaVar M δ T) / (M : ℝ) =
          (6 * (H : ℝ) ^ 3 * betaVar M δ T) * (1 / (M : ℝ)) := by ring
      have h2 : 6 * (H : ℝ) ^ 3 * betaVar M δ T ≤
          6 * (H : ℝ) ^ 3 * B * (Fintype.card S : ℝ) := by
        have hBS : betaVar M δ T ≤ B * (Fintype.card S : ℝ) :=
          hbvar_le.trans (by nlinarith only [hB1, hS1])
        rw [mul_assoc (6 * (H : ℝ) ^ 3)]
        exact mul_le_mul_of_nonneg_left hBS (by positivity)
      rw [h1]
      exact mul_le_mul h2 hinvM (by positivity) (by positivity)
    have hY3 : 2 * ((H : ℝ) ^ 2 * (M : ℝ) * (T : ℝ)) / (M : ℝ) = 2 * (H : ℝ) ^ 2 * (T : ℝ) := by
      field_simp [hMpos.ne']
    simp only [mul_add, add_div] at hdiv
    linarith only [hdiv, hY1, hY2, hY3]
  -- Bound Term Z via `eventAzuma` (unweighted) and `partialUpperCommonRegret_le`.
  have hTermZ : (∑ i : Fin M, ∑ t : Fin T, ∑ h : Fin H,
        2 * (H : ℝ) * (Cp * E.epsP * (H : ℝ) ^ 2 + Cr * E.epsR * (H : ℝ) +
          zetaTerm E hH hM hT δ s₀ initPolicy ω t i h +
          (epV E hH hM hT δ s₀ initPolicy ω t h.succ
              (trajState E hH hM hT δ s₀ initPolicy ω t i h.succ) -
            (E.commonMDP hM).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.succ
              (trajState E hH hM hT δ s₀ initPolicy ω t i h.succ)))) / (M : ℝ) ≤
      2 * Cp * (H : ℝ) ^ 4 * (T : ℝ) * E.epsP +
      2 * Cr * (H : ℝ) ^ 3 * (T : ℝ) * E.epsR +
      6 * (H : ℝ) ^ 3 * B * (Fintype.card S : ℝ) *
        Real.sqrt ((Fintype.card A : ℝ) * (T : ℝ) / (M : ℝ)) +
      2 * (H : ℝ) ^ 2 * regretUTerm E hH hM hT δ s₀ initPolicy ω ⟨0, hH⟩ := by
    have hsplit : ∀ i t h,
        2 * (H : ℝ) * (Cp * E.epsP * (H : ℝ) ^ 2 + Cr * E.epsR * (H : ℝ) +
            zetaTerm E hH hM hT δ s₀ initPolicy ω t i h +
            (epV E hH hM hT δ s₀ initPolicy ω t h.succ
                (trajState E hH hM hT δ s₀ initPolicy ω t i h.succ) -
              (E.commonMDP hM).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.succ
                (trajState E hH hM hT δ s₀ initPolicy ω t i h.succ))) =
          2 * (H : ℝ) * (Cp * E.epsP * (H : ℝ) ^ 2 + Cr * E.epsR * (H : ℝ)) +
          2 * (H : ℝ) * zetaTerm E hH hM hT δ s₀ initPolicy ω t i h +
          2 * (H : ℝ) * (epV E hH hM hT δ s₀ initPolicy ω t h.succ
              (trajState E hH hM hT δ s₀ initPolicy ω t i h.succ) -
            (E.commonMDP hM).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.succ
              (trajState E hH hM hT δ s₀ initPolicy ω t i h.succ)) := fun _ _ _ ↦ by ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [add_div, add_div]
    have hZ1 : (∑ _i : Fin M, ∑ _t : Fin T, ∑ _h : Fin H,
          2 * (H : ℝ) * (Cp * E.epsP * (H : ℝ) ^ 2 + Cr * E.epsR * (H : ℝ))) / (M : ℝ) =
        2 * Cp * (H : ℝ) ^ 4 * (T : ℝ) * E.epsP + 2 * Cr * (H : ℝ) ^ 3 * (T : ℝ) * E.epsR := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hMpos.ne']
    have hZ2 : (∑ i : Fin M, ∑ t : Fin T, ∑ h : Fin H,
          2 * (H : ℝ) * zetaTerm E hH hM hT δ s₀ initPolicy ω t i h) / (M : ℝ) ≤
        6 * (H : ℝ) ^ 3 * B * (Fintype.card S : ℝ) *
          Real.sqrt ((Fintype.card A : ℝ) * (T : ℝ) / (M : ℝ)) := by
      simp_rw [← Finset.mul_sum]
      have haz0 := (haz ⟨0, hH⟩).2
      have hfilt :
          Finset.univ.filter (fun u : Fin H ↦ (⟨0, hH⟩ : Fin H).1 ≤ u.1) = Finset.univ := by
        ext u; simp
      rw [hfilt] at haz0
      rw [Finset.sum_comm]
      have h1 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left haz0 (by positivity : (0 : ℝ) ≤ 2 * (H : ℝ))) hMpos.le
      have hba_le : betaAzuma H δ ≤ B :=
        betaAzuma_le_betaMax (Fintype.card S) (Fintype.card A) H M T δ
      have hsq : (2 * (H : ℝ) * Real.sqrt (8 * (H : ℝ) ^ 2 *
              ((T : ℝ) * (H : ℝ) * (M : ℝ)) * betaAzuma H δ) / (M : ℝ)) ^ 2 ≤
          (6 * (H : ℝ) ^ 3 * B * (Fintype.card S : ℝ) *
            Real.sqrt ((Fintype.card A : ℝ) * (T : ℝ) / (M : ℝ))) ^ 2 := by
        have hba0 : 0 ≤ betaAzuma H δ := le_trans zero_le_one (one_le_betaAzuma hH hδ0 hδ1)
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), mul_pow,
          Real.sq_sqrt (by positivity)]
        have hlhs : 2 ^ 2 * (H : ℝ) ^ 2 * (8 * (H : ℝ) ^ 2 *
              ((T : ℝ) * (H : ℝ) * (M : ℝ)) * betaAzuma H δ) / (M : ℝ) ^ 2 =
            32 * (H : ℝ) ^ 5 * betaAzuma H δ * ((T : ℝ) / (M : ℝ)) := by
          field_simp [hMpos.ne']; ring
        have hrhs : (6 * (H : ℝ) ^ 3 * B * (Fintype.card S : ℝ)) ^ 2 *
              ((Fintype.card A : ℝ) * (T : ℝ) / (M : ℝ)) =
            36 * (H : ℝ) ^ 6 * B ^ 2 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) *
              ((T : ℝ) / (M : ℝ)) := by ring
        rw [hlhs, hrhs]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hH56 : (H : ℝ) ^ 5 ≤ (H : ℝ) ^ 6 := by
          rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hH1
        have hBB2 : betaAzuma H δ ≤ B ^ 2 := hba_le.trans (by nlinarith only [hB1])
        have hSA : (1 : ℝ) ≤ (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) := by
          have hS2 : (1 : ℝ) ≤ (Fintype.card S : ℝ) ^ 2 := by nlinarith only [hS1]
          nlinarith only [hS2, hA1]
        have hm1 : 32 * (H : ℝ) ^ 5 * betaAzuma H δ ≤ 36 * (H : ℝ) ^ 6 * B ^ 2 := by
          have h56 : (H : ℝ) ^ 5 * betaAzuma H δ ≤ (H : ℝ) ^ 6 * B ^ 2 :=
            mul_le_mul hH56 hBB2 hba0 (by positivity)
          have hnn : 0 ≤ (H : ℝ) ^ 6 * B ^ 2 := by positivity
          linarith only [h56, hnn]
        have hm2 := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ 36 * (H : ℝ) ^ 6 * B ^ 2) hSA
        linarith only [hm1, hm2]
      have h2 := (Real.sqrt_sq (by positivity)).symm.trans_le
        ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity)))
      exact h1.trans h2
    have hZ3 : (∑ i : Fin M, ∑ t : Fin T, ∑ h : Fin H,
          2 * (H : ℝ) * (epV E hH hM hT δ s₀ initPolicy ω t h.succ
              (trajState E hH hM hT δ s₀ initPolicy ω t i h.succ) -
            (E.commonMDP hM).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.succ
              (trajState E hH hM hT δ s₀ initPolicy ω t i h.succ))) / (M : ℝ) ≤
        2 * (H : ℝ) ^ 2 * regretUTerm E hH hM hT δ s₀ initPolicy ω ⟨0, hH⟩ := by
      simp_rw [← Finset.mul_sum]
      have hswap : (∑ i : Fin M, ∑ t : Fin T, ∑ h : Fin H,
            (epV E hH hM hT δ s₀ initPolicy ω t h.succ
                (trajState E hH hM hT δ s₀ initPolicy ω t i h.succ) -
              (E.commonMDP hM).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.succ
                (trajState E hH hM hT δ s₀ initPolicy ω t i h.succ))) / (M : ℝ) =
          ∑ h : Fin H, partialUpperCommonRegret E hH hM hT δ s₀ initPolicy ω h.succ := by
        simp_rw [partialUpperCommonRegret_eq]
        rw [← Finset.sum_div]
        congr 1
        calc
          ∑ i : Fin M, ∑ t : Fin T, ∑ h : Fin H, _
              = ∑ i : Fin M, ∑ h : Fin H, ∑ t : Fin T, _ :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ h : Fin H, ∑ i : Fin M, ∑ t : Fin T, _ := Finset.sum_comm
      have hper_h : ∀ h : Fin H,
          partialUpperCommonRegret E hH hM hT δ s₀ initPolicy ω h.succ ≤
            regretUTerm E hH hM hT δ s₀ initPolicy ω ⟨0, hH⟩ := by
        intro h
        by_cases hlast : h.1 + 1 < H
        · let hNext : Fin H := ⟨h.1 + 1, hlast⟩
          have heq : h.succ = hNext.castSucc := Fin.ext rfl
          rw [heq]
          exact (partialUpperCommonRegret_le E hH hM hT hδ0 hδ1 s₀ initPolicy hω hNext).trans
            (regretUTerm_le_zero E hH hM hT hδ0 hδ1 s₀ initPolicy ω hNext)
        · have heq : h.succ = Fin.last H :=
            Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega)
          rw [heq]
          have hzero : partialUpperCommonRegret E hH hM hT δ s₀ initPolicy ω (Fin.last H) = 0 := by
            rw [partialUpperCommonRegret_eq]
            have h0 : ∀ (i : Fin M) (t : Fin T),
                epV E hH hM hT δ s₀ initPolicy ω t (Fin.last H)
                    (trajState E hH hM hT δ s₀ initPolicy ω t i (Fin.last H)) -
                  (E.commonMDP hM).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t) (Fin.last H)
                    (trajState E hH hM hT δ s₀ initPolicy ω t i (Fin.last H)) = 0 := by
              intro i t
              have hinv := execAt_tapeInvariant E hH hM hT hδ0 hδ1 s₀ initPolicy ω
                (t.1 * (M * H)) (Nat.mul_le_mul_right _ (Nat.le_of_lt t.2))
              have hv := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                (trajState E hH hM hT δ s₀ initPolicy ω t i (Fin.last H))
              have hv' : epV E hH hM hT δ s₀ initPolicy ω t (Fin.last H)
                  (trajState E hH hM hT δ s₀ initPolicy ω t i (Fin.last H)) = 0 := hv
              rw [hv', (E.commonMDP hM).valueFunc_last, sub_self]
            simp_rw [h0]; simp
          rw [hzero]
          exact regretUTerm_nonneg E hH hM hT hδ0 hδ1 s₀ initPolicy ω ⟨0, hH⟩
      rw [mul_div_assoc, hswap]
      calc
        2 * (H : ℝ) * ∑ h : Fin H, partialUpperCommonRegret E hH hM hT δ s₀ initPolicy ω h.succ
            ≤ 2 * (H : ℝ) * ∑ _h : Fin H, regretUTerm E hH hM hT δ s₀ initPolicy ω ⟨0, hH⟩ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ ↦ hper_h h) (by positivity)
        _ = 2 * (H : ℝ) ^ 2 * regretUTerm E hH hM hT δ s₀ initPolicy ω ⟨0, hH⟩ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    linarith only [hZ1, hZ2, hZ3]
  -- Sum `hpt` over `(i, t, h)` and divide by `M`.
  have hsum_all := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦
      Finset.sum_le_sum fun h (_ : h ∈ Finset.univ) ↦ hpt i t h
  simp only [Finset.sum_add_distrib] at hsum_all
  have hdiv_all := div_le_div_of_nonneg_right hsum_all hMpos.le
  rw [add_div, add_div] at hdiv_all
  simp_rw [Finset.sum_add_distrib] at hTermX
  have hcp_dist : 6 * (H : ℝ) ^ 4 * (T : ℝ) * E.epsP + 2 * Cp * (H : ℝ) ^ 4 * (T : ℝ) * E.epsP =
      (6 + 2 * Cp) * (H : ℝ) ^ 4 * (T : ℝ) * E.epsP := by ring
  linarith only [hdiv_all, hTermX, hTermY, hTermZ, hcp_dist]

/-- **Lemma D.5 (`lem:bound_sum_variance`, first inequality)**: Cumulative empirical variance of
`V^{c, ⋆}` on `masterEvent`. -/
theorem sum_var_opt_le (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (s₀ : Fin T → S) (initPolicy : Policy S A H)
    {ω : FedTape S A H M T} (hω : ω ∈ masterEvent E hH hM hT δ s₀ initPolicy) :
    let K := max 2 M
    let B := betaMax (Fintype.card S) (Fintype.card A) H M T δ
    (∑ i : Fin M, ∑ t : Fin T, ∑ h : Fin H,
      let s := trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc
      let a := trajAction E hH hM hT δ s₀ initPolicy ω t i h
      if K ≤ epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h s a then
        pmfVar (epCommonEmpKernel E hH hM hT δ s₀ initPolicy ω t h s a)
          ((E.commonMDP hM).optValueFunc h.succ)
      else 0) / (M : ℝ) ≤
      2 * (H : ℝ) ^ 2 * (T : ℝ) +
      2 * (H : ℝ) ^ 2 * regretUTerm E hH hM hT δ s₀ initPolicy ω ⟨0, hH⟩ +
      14 * (H : ℝ) ^ 4 * (T : ℝ) * E.epsP +
      6 * (H : ℝ) ^ 3 * (T : ℝ) * E.epsR +
      49 * (H : ℝ) ^ 3 * B * (Fintype.card S : ℝ) *
        Real.sqrt ((Fintype.card A : ℝ) * (T : ℝ) / (M : ℝ)) := by
  have hopt := masterEvent_subset_eventOptimism E hH hM hT hδ0 hδ1 s₀ initPolicy hω
  have hcore := sum_var_common_core E hH hM hT hδ0 hδ1 s₀ initPolicy hω
    (fun _ h ↦ (E.commonMDP hM).optValueFunc h.succ) 4 3
    (fun _ h x ↦ ⟨(E.commonMDP hM).optValueFunc_nonneg h.succ x,
      (E.commonMDP hM).optValueFunc_le_horizon h.succ x⟩)
    (fun t i h x ↦ by
      have h1 := abs_agentValue_sub_commonValue_le_at E hM i
        (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.succ x
      have h2 := (hopt t).1 h.succ x
      have h3 := (E.commonMDP hM).valueFunc_le_optValueFunc
        (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.succ x
      have hrem : ((H - h.succ.1 : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.sub_le H h.succ.1
      have hHnn : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
      have hp0 := E.epsP_nonneg; have hr0 := E.epsR_nonneg
      have htri : |(E.commonMDP hM).optValueFunc h.succ x -
            (E.agentMDP i).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.succ x| ≤
          |(E.agentMDP i).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.succ x -
            (E.commonMDP hM).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.succ x| +
          ((E.commonMDP hM).optValueFunc h.succ x -
            (E.commonMDP hM).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.succ x) := by
        have hab := abs_sub_le ((E.commonMDP hM).optValueFunc h.succ x)
          ((E.commonMDP hM).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.succ x)
          ((E.agentMDP i).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.succ x)
        rw [abs_of_nonneg (sub_nonneg.mpr h3),
          abs_sub_comm ((E.commonMDP hM).valueFunc _ _ _)] at hab
        linarith only [hab]
      have hmul1 : E.epsP * (H : ℝ) * ((H - h.succ.1 : ℕ) : ℝ) ≤ E.epsP * (H : ℝ) ^ 2 := by
        rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_left hrem (mul_nonneg hp0 hHnn)
      have hmul2 : E.epsR * ((H - h.succ.1 : ℕ) : ℝ) ≤ E.epsR * (H : ℝ) :=
        mul_le_mul_of_nonneg_left hrem hr0
      have hmul3 : (2 * E.epsR + 3 * E.epsP * (H : ℝ)) * ((H - h.succ.1 : ℕ) : ℝ) ≤
          2 * E.epsR * (H : ℝ) + 3 * E.epsP * (H : ℝ) ^ 2 := by
        calc
          (2 * E.epsR + 3 * E.epsP * (H : ℝ)) * ((H - h.succ.1 : ℕ) : ℝ)
              ≤ (2 * E.epsR + 3 * E.epsP * (H : ℝ)) * (H : ℝ) :=
            mul_le_mul_of_nonneg_left hrem (by positivity)
          _ = 2 * E.epsR * (H : ℝ) + 3 * E.epsP * (H : ℝ) ^ 2 := by ring
      linarith only [htri, h1, h2, hmul1, hmul2, hmul3])
  simpa only [cumEmpVarSum, show (6 + 2 * 4 : ℝ) = 14 by norm_num,
    show (2 * 3 : ℝ) = 6 by norm_num] using hcore

/-- **Lemma D.5 (`lem:bound_sum_variance`, second inequality)**: Cumulative empirical variance of
`V̂_{t, h+1}` on `masterEvent`. -/
theorem sum_var_est_le (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (s₀ : Fin T → S) (initPolicy : Policy S A H)
    {ω : FedTape S A H M T} (hω : ω ∈ masterEvent E hH hM hT δ s₀ initPolicy) :
    let K := max 2 M
    let B := betaMax (Fintype.card S) (Fintype.card A) H M T δ
    (∑ i : Fin M, ∑ t : Fin T, ∑ h : Fin H,
      let s := trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc
      let a := trajAction E hH hM hT δ s₀ initPolicy ω t i h
      if K ≤ epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h s a then
        pmfVar (epCommonEmpKernel E hH hM hT δ s₀ initPolicy ω t h s a)
          (epV E hH hM hT δ s₀ initPolicy ω t h.succ)
      else 0) / (M : ℝ) ≤
      2 * (H : ℝ) ^ 2 * (T : ℝ) +
      2 * (H : ℝ) ^ 2 * regretUTerm E hH hM hT δ s₀ initPolicy ω ⟨0, hH⟩ +
      20 * (H : ℝ) ^ 4 * (T : ℝ) * E.epsP +
      10 * (H : ℝ) ^ 3 * (T : ℝ) * E.epsR +
      49 * (H : ℝ) ^ 3 * B * (Fintype.card S : ℝ) *
        Real.sqrt ((Fintype.card A : ℝ) * (T : ℝ) / (M : ℝ)) := by
  have hopt := masterEvent_subset_eventOptimism E hH hM hT hδ0 hδ1 s₀ initPolicy hω
  have hcore := sum_var_common_core E hH hM hT hδ0 hδ1 s₀ initPolicy hω
    (fun t h ↦ epV E hH hM hT δ s₀ initPolicy ω t h.succ) 7 5
    (fun t h x ↦ by
      have hinv := execAt_tapeInvariant E hH hM hT hδ0 hδ1 s₀ initPolicy ω
        (t.1 * (M * H)) (Nat.mul_le_mul_right _ (Nat.le_of_lt t.2))
      exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.succ x)
    (fun t i h x ↦ by
      have h1 := abs_agentValue_sub_commonValue_le_at E hM i
        (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.succ x
      have h2 := (hopt t).1 h.succ x
      have h3 := (E.commonMDP hM).valueFunc_le_optValueFunc
        (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.succ x
      set cH : ℝ := (2 * E.epsR + 3 * E.epsP * (H : ℝ)) * ((H - h.succ.1 : ℕ) : ℝ)
      have hrem : ((H - h.succ.1 : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.sub_le H h.succ.1
      have hHnn : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
      have hp0 := E.epsP_nonneg; have hr0 := E.epsR_nonneg
      have hcH_nn : 0 ≤ cH := by dsimp only [cH]; positivity
      have hdiff_ge : -cH ≤ epV E hH hM hT δ s₀ initPolicy ω t h.succ x -
          (E.commonMDP hM).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.succ x := by
        dsimp only [cH]; linarith only [h2, h3]
      have habs_v : |epV E hH hM hT δ s₀ initPolicy ω t h.succ x -
            (E.commonMDP hM).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.succ x| ≤
          (epV E hH hM hT δ s₀ initPolicy ω t h.succ x -
            (E.commonMDP hM).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.succ x) +
          2 * cH := by
        rw [abs_le]; constructor <;> linarith only [hdiff_ge, hcH_nn]
      have htri : |epV E hH hM hT δ s₀ initPolicy ω t h.succ x -
            (E.agentMDP i).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.succ x| ≤
          |(E.agentMDP i).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.succ x -
            (E.commonMDP hM).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.succ x| +
          |epV E hH hM hT δ s₀ initPolicy ω t h.succ x -
            (E.commonMDP hM).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.succ x| := by
        have hab := abs_sub_le (epV E hH hM hT δ s₀ initPolicy ω t h.succ x)
          ((E.commonMDP hM).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.succ x)
          ((E.agentMDP i).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.succ x)
        rw [abs_sub_comm ((E.commonMDP hM).valueFunc _ _ _)] at hab
        linarith only [hab]
      have hmul1 : E.epsP * (H : ℝ) * ((H - h.succ.1 : ℕ) : ℝ) ≤ E.epsP * (H : ℝ) ^ 2 := by
        rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_left hrem (mul_nonneg hp0 hHnn)
      have hmul2 : E.epsR * ((H - h.succ.1 : ℕ) : ℝ) ≤ E.epsR * (H : ℝ) :=
        mul_le_mul_of_nonneg_left hrem hr0
      have hmul3 : cH ≤ 2 * E.epsR * (H : ℝ) + 3 * E.epsP * (H : ℝ) ^ 2 := by
        calc
          cH ≤ (2 * E.epsR + 3 * E.epsP * (H : ℝ)) * (H : ℝ) :=
            mul_le_mul_of_nonneg_left hrem (by positivity)
          _ = 2 * E.epsR * (H : ℝ) + 3 * E.epsP * (H : ℝ) ^ 2 := by ring
      linarith only [htri, h1, habs_v, hmul1, hmul2, hmul3])
  simpa only [cumEmpVarSum, show (6 + 2 * 7 : ℝ) = 20 by norm_num,
    show (2 * 5 : ℝ) = 10 by norm_num] using hcore

end VarianceBounds

end Papers.arxiv_2410_22908
