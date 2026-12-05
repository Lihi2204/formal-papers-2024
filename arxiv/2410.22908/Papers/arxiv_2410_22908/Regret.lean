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

public import Papers.arxiv_2410_22908.VarianceBounds

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regret Bound of Fed-UCBVI (Lemma D.6 and Theorem 4.1)

This module completes the regret analysis of `Fed-UCBVI` from Section 4 and Appendix D.3 of
`arXiv:2410.22908`, proving **Lemma D.6** (`lem:bound_abc_terms`), **Theorem 4.1** (`thm:regret`),
and a concrete non-degenerate heterogeneous joint non-vacuity witness instantiating both
Theorem 4.1 and Lemma 4.1 simultaneously.

## Main results

* `regret_abc_bounds`: **Lemma D.6 (`lem:bound_abc_terms`)**, bounding `A^T_0`, `B^T_0`, and
  `C^T_0` on `masterEvent`.
* `fedUCBVI_regret_bound_on_masterEvent`: deterministic regret bound on `masterEvent`.
* `fedUCBVI_regret_bound`: **Theorem 4.1 (`thm:regret`)**, proving that with probability at least
  `1 - δ`, the federated regret satisfies
  `R(T) = Õ(√(H³ |S| |A| T / M) + H³ |S|² |A| + T H (H ε_p + ε_r))` with explicit constants.
* `fedUCBVI_joint_nonvacuity`: concrete 2-state, 2-action, 2-agent heterogeneous `FederatedMDP`
  witness simultaneously instantiating `fedUCBVI_regret_bound` and `commComplexity_bound`.
-/

public section

namespace Papers.arxiv_2410_22908

universe u v

open scoped BigOperators ENNReal
open MeasureTheory

section MainRegret

variable {S : Type u} {A : Type v} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
  [DecidableEq S] [DecidableEq A] {H M T : ℕ}

/-! ### Lemma D.6 (`lem:bound_abc_terms`): Bounds on `A^T_0`, `B^T_0`, and `C^T_0` -/

/-- Shared Cauchy–Schwarz + AM–GM reduction used for both `A^T_0` and `B^T_0` in Lemma D.6. -/
private theorem regret_var_term_le (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M)
    (hT : 0 < T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (s₀ : Fin T → S) (initPolicy : Policy S A H)
    {ω : FedTape S A H M T} (hω : ω ∈ masterEvent E hH hM hT δ s₀ initPolicy)
    (c α : ℝ) (hc : 0 < c) (hα : 0 < α) (hcα : 4 * c ≤ α ^ 2)
    (f : Fin T → Fin H → S → ℝ) (Cp Cr : ℝ) (hCp : 0 ≤ Cp) (hCr : 0 ≤ Cr)
    (hvar_sum :
      let K := max 2 M
      let B := betaMax (Fintype.card S) (Fintype.card A) H M T δ
      (∑ i : Fin M, ∑ t : Fin T, ∑ h : Fin H,
        let s := trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc
        let a := trajAction E hH hM hT δ s₀ initPolicy ω t i h
        if K ≤ epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h s a then
          pmfVar (epCommonEmpKernel E hH hM hT δ s₀ initPolicy ω t h s a) (f t h)
        else 0) / (M : ℝ) ≤
        2 * (H : ℝ) ^ 2 * (T : ℝ) +
        2 * (H : ℝ) ^ 2 * regretUTerm E hH hM hT δ s₀ initPolicy ω ⟨0, hH⟩ +
        Cp * (H : ℝ) ^ 4 * (T : ℝ) * E.epsP +
        Cr * (H : ℝ) ^ 3 * (T : ℝ) * E.epsR +
        49 * (H : ℝ) ^ 3 * B * (Fintype.card S : ℝ) *
          Real.sqrt ((Fintype.card A : ℝ) * (T : ℝ) / (M : ℝ))) :
    let K := max 2 M
    let B := betaMax (Fintype.card S) (Fintype.card A) H M T δ
    let U0 := regretUTerm E hH hM hT δ s₀ initPolicy ω ⟨0, hH⟩
    Real.exp 1 *
      (∑ i : Fin M, ∑ t : Fin T,
        ∑ h' ∈ Finset.univ.filter (fun u : Fin H ↦ (⟨0, hH⟩ : Fin H).1 ≤ u.1),
          let s := trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc
          let a := trajAction E hH hM hT δ s₀ initPolicy ω t i h'
          let N := epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h' s a
          if K ≤ N then
            Real.sqrt (c * betaStar (Fintype.card S) (Fintype.card A) H M T δ *
              pmfVar (epCommonEmpKernel E hH hM hT δ s₀ initPolicy ω t h' s a) (f t h') /
                (N : ℝ))
          else 0) / (M : ℝ) ≤
      (9 * α) * Real.exp 1 * B *
        Real.sqrt ((H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (T : ℝ) / (M : ℝ)) +
      (2 * α) * Real.exp 1 * B *
        Real.sqrt ((H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * U0 / (M : ℝ)) +
      Real.exp 1 * B * (T : ℝ) * (H : ℝ) *
        ((α * Cp) * (H : ℝ) * E.epsP + (α * Cr) * E.epsR) +
      (8 * α) * Real.exp 1 * B ^ 2 * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 2 *
        (Fintype.card A : ℝ) := by
  intro K B U0
  have hcnt : ω ∈ eventCount E hH hM hT δ s₀ initPolicy := hω.1.2
  have hS : 0 < Fintype.card S := Fintype.card_pos
  have hA : 0 < Fintype.card A := Fintype.card_pos
  have hS1 : (1 : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast hS
  have hA1 : (1 : ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast hA
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hB1 : 1 ≤ B := one_le_betaMax hM hT δ
  have hU0_nn : 0 ≤ U0 := regretUTerm_nonneg E hH hM hT hδ0 hδ1 s₀ initPolicy ω ⟨0, hH⟩
  have hfilt : Finset.univ.filter (fun u : Fin H ↦ (⟨0, hH⟩ : Fin H).1 ≤ u.1) = Finset.univ := by
    ext u; simp
  rw [hfilt]
  set Svar : ℝ :=
    (∑ i : Fin M, ∑ t : Fin T, ∑ h : Fin H,
      let s := trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc
      let a := trajAction E hH hM hT δ s₀ initPolicy ω t i h
      if K ≤ epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h s a then
        pmfVar (epCommonEmpKernel E hH hM hT δ s₀ initPolicy ω t h s a) (f t h)
      else 0) / (M : ℝ)
  have hSvar_nn : 0 ≤ Svar := by
    dsimp only [Svar]
    refine div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ ?_) hMpos.le
    split_ifs
    · exact pmfVar_nonneg _ _
    · exact le_rfl
  -- Step 1: Cauchy–Schwarz over `(i, t, h)` + `pigeonhole_bounds.1`.
  have hcs_bound :
      Real.exp 1 *
        (∑ i : Fin M, ∑ t : Fin T, ∑ h : Fin H,
          let s := trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc
          let a := trajAction E hH hM hT δ s₀ initPolicy ω t i h
          let N := epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h s a
          if K ≤ N then
            Real.sqrt (c * betaStar (Fintype.card S) (Fintype.card A) H M T δ *
              pmfVar (epCommonEmpKernel E hH hM hT δ s₀ initPolicy ω t h s a) (f t h) /
                (N : ℝ))
          else 0) / (M : ℝ) ≤
      α * Real.exp 1 * B *
        Real.sqrt ((H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * Svar / (M : ℝ)) := by
    let g1 : Fin M × Fin T × Fin H → ℝ := fun ⟨i, t, h⟩ ↦
      let s := trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc
      let a := trajAction E hH hM hT δ s₀ initPolicy ω t i h
      if K ≤ epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h s a then
        Real.sqrt (pmfVar (epCommonEmpKernel E hH hM hT δ s₀ initPolicy ω t h s a) (f t h))
      else 0
    let g2 : Fin M × Fin T × Fin H → ℝ := fun ⟨i, t, h⟩ ↦
      let s := trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc
      let a := trajAction E hH hM hT δ s₀ initPolicy ω t i h
      let N := epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h s a
      if K ≤ N then
        Real.sqrt (c * betaStar (Fintype.card S) (Fintype.card A) H M T δ / (N : ℝ))
      else 0
    have hprod : ∑ i : Fin M, ∑ t : Fin T, ∑ h : Fin H,
          (let s := trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc
           let a := trajAction E hH hM hT δ s₀ initPolicy ω t i h
           let N := epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h s a
           if K ≤ N then
             Real.sqrt (c * betaStar (Fintype.card S) (Fintype.card A) H M T δ *
               pmfVar (epCommonEmpKernel E hH hM hT δ s₀ initPolicy ω t h s a) (f t h) /
                 (N : ℝ))
           else 0) =
        ∑ idx : Fin M × Fin T × Fin H, g1 idx * g2 idx := by
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦
        Finset.sum_congr rfl fun h _ ↦ ?_
      dsimp only [g1, g2]
      split_ifs
      · rw [← Real.sqrt_mul (pmfVar_nonneg _ _)]; congr 1; ring
      · ring
    have hsum1 : ∑ idx : Fin M × Fin T × Fin H, (g1 idx) ^ 2 = (M : ℝ) * Svar := by
      simp_rw [Fintype.sum_prod_type]
      have hsq : ∀ (i : Fin M) (t : Fin T) (h : Fin H),
          (g1 ⟨i, t, h⟩) ^ 2 =
            let s := trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc
            let a := trajAction E hH hM hT δ s₀ initPolicy ω t i h
            if K ≤ epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h s a then
              pmfVar (epCommonEmpKernel E hH hM hT δ s₀ initPolicy ω t h s a) (f t h)
            else 0 := fun i t h ↦ by
        dsimp only [g1]
        split_ifs
        · exact Real.sq_sqrt (pmfVar_nonneg _ _)
        · norm_num
      simp_rw [hsq]
      dsimp only [Svar]
      field_simp [hMpos.ne']
    have hsum2 : ∑ idx : Fin M × Fin T × Fin H, (g2 idx) ^ 2 ≤
        α ^ 2 * B ^ 2 * (H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) := by
      simp_rw [Fintype.sum_prod_type]
      have hbStar_nn : 0 ≤ betaStar (Fintype.card S) (Fintype.card A) H M T δ :=
        le_trans zero_le_one (one_le_betaStar hS hA hH hM hT hδ0 hδ1)
      have hsq : ∀ (i : Fin M) (t : Fin T) (h : Fin H),
          (g2 ⟨i, t, h⟩) ^ 2 =
            c * betaStar (Fintype.card S) (Fintype.card A) H M T δ *
              (if K ≤ epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h
                  (trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc)
                  (trajAction E hH hM hT δ s₀ initPolicy ω t i h) then
                (1 : ℝ) / (epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h
                  (trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc)
                  (trajAction E hH hM hT δ s₀ initPolicy ω t i h) : ℝ)
              else 0) := fun i t h ↦ by
        dsimp only [g2]
        split_ifs
        · rw [Real.sq_sqrt (by positivity)]; ring
        · ring
      simp_rw [hsq, ← Finset.mul_sum]
      have hpig := (pigeonhole_bounds E hH hM hT hδ0 hδ1 s₀ initPolicy hcnt).1
      dsimp only at hpig
      have hbStar_le : betaStar (Fintype.card S) (Fintype.card A) H M T δ ≤ B :=
        betaStar_le_betaMax (Fintype.card S) (Fintype.card A) H M T δ
      have hlog_le : Real.log (Real.exp 1 * (M : ℝ) * (T : ℝ)) ≤ B :=
        log_exp_mul_le_betaMax (Fintype.card S) (Fintype.card A) H M T δ
      have hlog_nn : 0 ≤ Real.log (Real.exp 1 * (M : ℝ) * (T : ℝ)) := by
        refine Real.log_nonneg ?_
        have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
        have hMT : (1 : ℝ) ≤ (M : ℝ) * (T : ℝ) := by nlinarith only [hM1, hT1]
        nlinarith only [hMT, Real.one_le_exp zero_le_one]
      calc
        c * betaStar (Fintype.card S) (Fintype.card A) H M T δ * _
            ≤ (c * B) * (4 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) * B) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hbStar_le hc.le) ?_
                (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
                  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity) (by positivity)
              exact hpig.trans (mul_le_mul_of_nonneg_left hlog_le (by positivity))
        _ = (4 * c) * (B ^ 2 * (H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ)) := by ring
        _ ≤ α ^ 2 * (B ^ 2 * (H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ)) :=
              mul_le_mul_of_nonneg_right hcα (by positivity)
        _ = α ^ 2 * B ^ 2 * (H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) := by ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ g1 g2
    have hcs_le : (∑ idx : Fin M × Fin T × Fin H, g1 idx * g2 idx) ^ 2 ≤
        ((M : ℝ) * Svar) *
          (α ^ 2 * B ^ 2 * (H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ)) := by
      rw [hsum1] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_left hsum2 (mul_nonneg hMpos.le hSvar_nn))
    have hprod_nn : 0 ≤ ∑ idx : Fin M × Fin T × Fin H, g1 idx * g2 idx :=
      Finset.sum_nonneg fun idx _ ↦ mul_nonneg
        (by dsimp only [g1]; split_ifs <;> positivity)
        (by dsimp only [g2]; split_ifs <;> positivity)
    have hsqrt_cs : ∑ idx : Fin M × Fin T × Fin H, g1 idx * g2 idx ≤
        α * B * (M : ℝ) *
          Real.sqrt ((H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * Svar / (M : ℝ)) := by
      have heq : ((M : ℝ) * Svar) *
            (α ^ 2 * B ^ 2 * (H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ)) =
          (α * B * (M : ℝ)) ^ 2 *
            ((H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * Svar / (M : ℝ)) := by
        field_simp [hMpos.ne']
      calc
        ∑ idx, g1 idx * g2 idx
            = Real.sqrt ((∑ idx, g1 idx * g2 idx) ^ 2) := (Real.sqrt_sq hprod_nn).symm
        _ ≤ Real.sqrt ((α * B * (M : ℝ)) ^ 2 *
              ((H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * Svar / (M : ℝ))) :=
            Real.sqrt_le_sqrt (heq ▸ hcs_le)
        _ = α * B * (M : ℝ) *
              Real.sqrt ((H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
                Svar / (M : ℝ)) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    rw [hprod]
    have hdiv := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsqrt_cs (Real.exp_pos 1).le) hMpos.le
    have hcancel : Real.exp 1 * (α * B * (M : ℝ) *
          Real.sqrt ((H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * Svar / (M : ℝ))) /
          (M : ℝ) =
        α * Real.exp 1 * B *
          Real.sqrt ((H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * Svar / (M : ℝ)) := by
      field_simp [hMpos.ne']
    linarith only [hdiv, hcancel]
  -- Step 2: plug in `hvar_sum` and split the square root into 4 additive pieces.
  set kMSA : ℝ := (H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) / (M : ℝ)
  have hkMSA_nn : 0 ≤ kMSA := by positivity
  set t1 : ℝ := kMSA * (2 * (H : ℝ) ^ 2 * (T : ℝ))
  set t2 : ℝ := kMSA * (2 * (H : ℝ) ^ 2 * U0)
  set t3 : ℝ := kMSA * (Cp * (H : ℝ) ^ 4 * (T : ℝ) * E.epsP + Cr * (H : ℝ) ^ 3 * (T : ℝ) * E.epsR)
  set t4 : ℝ := kMSA * (49 * (H : ℝ) ^ 3 * B * (Fintype.card S : ℝ) *
    Real.sqrt ((Fintype.card A : ℝ) * (T : ℝ) / (M : ℝ)))
  have ht1_nn : 0 ≤ t1 := by positivity
  have ht2_nn : 0 ≤ t2 := by positivity
  have ht3_nn : 0 ≤ t3 := by
    have := E.epsP_nonneg; have := E.epsR_nonneg; positivity
  have ht4_nn : 0 ≤ t4 := by positivity
  have hrad_split : (H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * Svar / (M : ℝ) ≤
      (t1 + t2) + (t3 + t4) := by
    have h1 : (H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * Svar / (M : ℝ) =
        kMSA * Svar := by dsimp only [kMSA]; ring
    have h2 : kMSA * Svar ≤ kMSA * (2 * (H : ℝ) ^ 2 * (T : ℝ) + 2 * (H : ℝ) ^ 2 * U0 +
        Cp * (H : ℝ) ^ 4 * (T : ℝ) * E.epsP + Cr * (H : ℝ) ^ 3 * (T : ℝ) * E.epsR +
        49 * (H : ℝ) ^ 3 * B * (Fintype.card S : ℝ) *
          Real.sqrt ((Fintype.card A : ℝ) * (T : ℝ) / (M : ℝ))) :=
      mul_le_mul_of_nonneg_left hvar_sum hkMSA_nn
    have h3 : kMSA * (2 * (H : ℝ) ^ 2 * (T : ℝ) + 2 * (H : ℝ) ^ 2 * U0 +
        Cp * (H : ℝ) ^ 4 * (T : ℝ) * E.epsP + Cr * (H : ℝ) ^ 3 * (T : ℝ) * E.epsR +
        49 * (H : ℝ) ^ 3 * B * (Fintype.card S : ℝ) *
          Real.sqrt ((Fintype.card A : ℝ) * (T : ℝ) / (M : ℝ))) = (t1 + t2) + (t3 + t4) := by
      dsimp only [t1, t2, t3, t4]; ring
    linarith only [h1, h2, h3]
  have hsqrt_split :
      Real.sqrt ((H : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * Svar / (M : ℝ)) ≤
        Real.sqrt t1 + Real.sqrt t2 + Real.sqrt t3 + Real.sqrt t4 := by
    have hs0 := (Real.sqrt_le_sqrt hrad_split).trans
      (sqrt_add_le_sqrt_add_sqrt (add_nonneg ht1_nn ht2_nn) (add_nonneg ht3_nn ht4_nn))
    have hs1 := sqrt_add_le_sqrt_add_sqrt ht1_nn ht2_nn
    have hs2 := sqrt_add_le_sqrt_add_sqrt ht3_nn ht4_nn
    linarith only [hs0, hs1, hs2]
  -- Bound each of the 4 square roots.
  have hst1 : Real.sqrt t1 ≤
      2 * Real.sqrt ((H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
        (T : ℝ) / (M : ℝ)) := by
    have h1 : t1 ≤ 4 * ((H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
        (T : ℝ) / (M : ℝ)) := by
      have heq : t1 = 2 * ((H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
          (T : ℝ) / (M : ℝ)) := by dsimp only [t1, kMSA]; ring
      have hnn : 0 ≤ (H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
          (T : ℝ) / (M : ℝ) := by positivity
      linarith only [heq, hnn]
    calc
      Real.sqrt t1 ≤ Real.sqrt (2 ^ 2 * ((H : ℝ) ^ 3 * (Fintype.card S : ℝ) *
            (Fintype.card A : ℝ) * (T : ℝ) / (M : ℝ))) :=
          Real.sqrt_le_sqrt (by linarith only [h1])
      _ = 2 * Real.sqrt ((H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
            (T : ℝ) / (M : ℝ)) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
  have hst2 : Real.sqrt t2 ≤
      2 * Real.sqrt ((H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
        U0 / (M : ℝ)) := by
    have h1 : t2 ≤ 4 * ((H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
        U0 / (M : ℝ)) := by
      have heq : t2 = 2 * ((H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
          U0 / (M : ℝ)) := by dsimp only [t2, kMSA]; ring
      have hnn : 0 ≤ (H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
          U0 / (M : ℝ) := by positivity
      linarith only [heq, hnn]
    calc
      Real.sqrt t2 ≤ Real.sqrt (2 ^ 2 * ((H : ℝ) ^ 3 * (Fintype.card S : ℝ) *
            (Fintype.card A : ℝ) * U0 / (M : ℝ))) :=
          Real.sqrt_le_sqrt (by linarith only [h1])
      _ = 2 * Real.sqrt ((H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
            U0 / (M : ℝ)) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
  have hst3 : Real.sqrt t3 ≤
      (H : ℝ) ^ 3 * B * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) +
        (T : ℝ) * (H : ℝ) * (Cp * (H : ℝ) * E.epsP + Cr * E.epsR) := by
    set u : ℝ := (H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) / (M : ℝ)
    set v : ℝ := (T : ℝ) * (H : ℝ) * (Cp * (H : ℝ) * E.epsP + Cr * E.epsR)
    have hu_nn : 0 ≤ u := by positivity
    have hv_nn : 0 ≤ v := by have := E.epsP_nonneg; have := E.epsR_nonneg; positivity
    have ht3_eq : t3 = u * v := by dsimp only [t3, kMSA, u, v]; ring
    have hsq : t3 ≤ (u + v) ^ 2 := by
      rw [ht3_eq]; nlinarith only [hu_nn, hv_nn]
    have hrad : Real.sqrt t3 ≤ u + v :=
      (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (add_nonneg hu_nn hv_nn))
    have hu_le : u ≤ (H : ℝ) ^ 3 * B * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) := by
      have hdiv : u ≤ (H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) :=
        div_le_self (by positivity) hM1
      have hBS : (1 : ℝ) ≤ B * (Fintype.card S : ℝ) := by nlinarith only [hB1, hS1]
      have hnn : 0 ≤ (H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) := by positivity
      have hmul : (H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * 1 ≤
          (H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (B * (Fintype.card S : ℝ)) :=
        mul_le_mul_of_nonneg_left hBS hnn
      linarith only [hdiv, hmul]
    linarith only [hrad, hu_le]
  have hst4 : Real.sqrt t4 ≤
      7 * Real.sqrt ((H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
        (T : ℝ) / (M : ℝ)) +
      7 * ((H : ℝ) ^ 3 * B * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ)) := by
    set X : ℝ := Real.sqrt ((H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
      (T : ℝ) / (M : ℝ))
    set Y : ℝ := (H : ℝ) ^ 3 * B * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ)
    have hX_nn : 0 ≤ X := Real.sqrt_nonneg _
    have hY_nn : 0 ≤ Y := by positivity
    have hX_eq : X = Real.sqrt ((H : ℝ) ^ 3 * (Fintype.card S : ℝ)) *
        Real.sqrt ((Fintype.card A : ℝ) * (T : ℝ) / (M : ℝ)) := by
      dsimp only [X]
      have h1 : (H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (T : ℝ) / (M : ℝ) =
          ((H : ℝ) ^ 3 * (Fintype.card S : ℝ)) * ((Fintype.card A : ℝ) * (T : ℝ) / (M : ℝ)) := by
        ring
      rw [h1, Real.sqrt_mul (by positivity)]
    have hH_le_sq : (H : ℝ) ≤ Real.sqrt ((H : ℝ) ^ 3 * (Fintype.card S : ℝ)) := by
      have hsq : (H : ℝ) ^ 2 ≤ (H : ℝ) ^ 3 * (Fintype.card S : ℝ) := by
        have hH23 : (H : ℝ) ^ 2 ≤ (H : ℝ) ^ 3 := by nlinarith only [hH1]
        nlinarith only [hH23, hS1]
      exact (Real.sqrt_sq (Nat.cast_nonneg H)).symm.trans_le (Real.sqrt_le_sqrt hsq)
    have ht4_le_XY : t4 ≤ 49 * (X * Y) := by
      have ht4_div : t4 ≤ 49 * ((H : ℝ) * Real.sqrt ((Fintype.card A : ℝ) * (T : ℝ) / (M : ℝ))) *
          Y := by
        have heq : t4 = (49 * ((H : ℝ) * Real.sqrt ((Fintype.card A : ℝ) * (T : ℝ) / (M : ℝ))) *
            Y) / (M : ℝ) := by dsimp only [t4, kMSA, Y]; ring
        rw [heq]
        exact div_le_self (by positivity) hM1
      have hmul : (H : ℝ) * Real.sqrt ((Fintype.card A : ℝ) * (T : ℝ) / (M : ℝ)) ≤ X := by
        rw [hX_eq]
        exact mul_le_mul_of_nonneg_right hH_le_sq (Real.sqrt_nonneg _)
      have hmul2 : 49 * ((H : ℝ) * Real.sqrt ((Fintype.card A : ℝ) * (T : ℝ) / (M : ℝ))) * Y ≤
          49 * X * Y :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul (by norm_num)) hY_nn
      linarith only [ht4_div, hmul2]
    have hsq : t4 ≤ (7 * X + 7 * Y) ^ 2 := by nlinarith only [ht4_le_XY, hX_nn, hY_nn]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hsum4 : Real.sqrt t1 + Real.sqrt t2 + Real.sqrt t3 + Real.sqrt t4 ≤
      9 * Real.sqrt ((H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
        (T : ℝ) / (M : ℝ)) +
      2 * Real.sqrt ((H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * U0 / (M : ℝ)) +
      (T : ℝ) * (H : ℝ) * (Cp * (H : ℝ) * E.epsP + Cr * E.epsR) +
      8 * ((H : ℝ) ^ 3 * B * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ)) := by
    linarith only [hst1, hst2, hst3, hst4]
  have hcomb := mul_le_mul_of_nonneg_left (hsqrt_split.trans hsum4)
    (by positivity : (0 : ℝ) ≤ α * Real.exp 1 * B)
  have hfinal := hcs_bound.trans hcomb
  have hdist : α * Real.exp 1 * B *
        (9 * Real.sqrt ((H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
          (T : ℝ) / (M : ℝ)) +
        2 * Real.sqrt ((H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
          U0 / (M : ℝ)) +
        (T : ℝ) * (H : ℝ) * (Cp * (H : ℝ) * E.epsP + Cr * E.epsR) +
        8 * ((H : ℝ) ^ 3 * B * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ))) =
      (9 * α) * Real.exp 1 * B *
        Real.sqrt ((H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
          (T : ℝ) / (M : ℝ)) +
      (2 * α) * Real.exp 1 * B *
        Real.sqrt ((H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * U0 / (M : ℝ)) +
      Real.exp 1 * B * (T : ℝ) * (H : ℝ) *
        ((α * Cp) * (H : ℝ) * E.epsP + (α * Cr) * E.epsR) +
      (8 * α) * Real.exp 1 * B ^ 2 * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 2 *
        (Fintype.card A : ℝ) := by ring
  linarith only [hfinal, hdist]

/-- **Lemma D.6 (`lem:bound_abc_terms`)**: Bounds on `A^T_0`, `B^T_0`, and `C^T_0` on
`masterEvent`. -/
theorem regret_abc_bounds (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (s₀ : Fin T → S) (initPolicy : Policy S A H)
    {ω : FedTape S A H M T} (hω : ω ∈ masterEvent E hH hM hT δ s₀ initPolicy) :
    let B := betaMax (Fintype.card S) (Fintype.card A) H M T δ
    let U0 := regretUTerm E hH hM hT δ s₀ initPolicy ω ⟨0, hH⟩
    (regretATerm E hH hM hT δ s₀ initPolicy ω ⟨0, hH⟩ ≤
      36 * Real.exp 1 * B *
        Real.sqrt ((H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (T : ℝ) / (M : ℝ)) +
      8 * Real.exp 1 * B *
        Real.sqrt ((H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * U0 / (M : ℝ)) +
      Real.exp 1 * B * (T : ℝ) * (H : ℝ) * (56 * (H : ℝ) * E.epsP + 24 * E.epsR) +
      32 * Real.exp 1 * B ^ 2 * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ)) ∧
    (regretBTerm E hH hM hT δ s₀ initPolicy ω ⟨0, hH⟩ ≤
      54 * Real.exp 1 * B *
        Real.sqrt ((H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (T : ℝ) / (M : ℝ)) +
      12 * Real.exp 1 * B *
        Real.sqrt ((H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * U0 / (M : ℝ)) +
      Real.exp 1 * B * (T : ℝ) * (H : ℝ) * (120 * (H : ℝ) * E.epsP + 60 * E.epsR) +
      48 * Real.exp 1 * B ^ 2 * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ)) ∧
    (regretCTerm E hH hM hT δ s₀ initPolicy ω ⟨0, hH⟩ ≤
      368 * Real.exp 1 * B ^ 2 * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 2 *
        (Fintype.card A : ℝ)) := by
  intro B U0
  refine ⟨?_, ?_, ?_⟩
  · -- Term `A^T_0`.
    have hA := regret_var_term_le E hH hM hT hδ0 hδ1 s₀ initPolicy hω 4 4 (by norm_num)
      (by norm_num) (by norm_num) (fun _ h ↦ (E.commonMDP hM).optValueFunc h.succ) 14 6
      (by norm_num) (by norm_num) (sum_var_opt_le E hH hM hT hδ0 hδ1 s₀ initPolicy hω)
    rw [regretATerm_eq]
    simpa only [show (9 * 4 : ℝ) = 36 by norm_num, show (2 * 4 : ℝ) = 8 by norm_num,
      show (4 * 14 : ℝ) = 56 by norm_num, show (4 * 6 : ℝ) = 24 by norm_num,
      show (8 * 4 : ℝ) = 32 by norm_num] using hA
  · -- Term `B^T_0`.
    have hB := regret_var_term_le E hH hM hT hδ0 hδ1 s₀ initPolicy hω 8 6 (by norm_num)
      (by norm_num) (by norm_num) (fun t h ↦ epV E hH hM hT δ s₀ initPolicy ω t h.succ) 20 10
      (by norm_num) (by norm_num) (sum_var_est_le E hH hM hT hδ0 hδ1 s₀ initPolicy hω)
    rw [regretBTerm_eq]
    simpa only [show (9 * 6 : ℝ) = 54 by norm_num, show (2 * 6 : ℝ) = 12 by norm_num,
      show (6 * 20 : ℝ) = 120 by norm_num, show (6 * 10 : ℝ) = 60 by norm_num,
      show (8 * 6 : ℝ) = 48 by norm_num] using hB
  · -- Term `C^T_0`.
    have hcnt : ω ∈ eventCount E hH hM hT δ s₀ initPolicy := hω.1.2
    have hS : 0 < Fintype.card S := Fintype.card_pos
    have hS1 : (1 : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast hS
    have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hB1 : 1 ≤ B := one_le_betaMax hM hT δ
    rw [regretCTerm_zero_eq]
    dsimp only
    set K : ℕ := max 2 M
    have hpt : ∀ (i : Fin M) (t : Fin T) (h : Fin H),
        let s := trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc
        let a := trajAction E hH hM hT δ s₀ initPolicy ω t i h
        let N := epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h s a
        (if K ≤ N then
          (40 * (H : ℝ) * betaCommon (Fintype.card S) (Fintype.card A) H δ N +
            49 * (H : ℝ) * betaStar (Fintype.card S) (Fintype.card A) H M T δ +
            3 * (H : ℝ) ^ 2 * (Fintype.card S : ℝ) *
              betaKL (Fintype.card S) (Fintype.card A) H δ N) / (N : ℝ)
        else 0) ≤
        92 * (H : ℝ) ^ 2 * (Fintype.card S : ℝ) * B *
          (if K ≤ N then (1 : ℝ) / (N : ℝ) else 0) := by
      intro i t h s a N
      split_ifs with hK
      · have hNle : N ≤ M * T := epGlobalCnt_le_mul E hH hM hT hδ0 hδ1 s₀ initPolicy ω t h s a
        have hbC := betaCommon_le_betaMax (Fintype.card S) (Fintype.card A) H M T δ hNle
        have hbS := betaStar_le_betaMax (Fintype.card S) (Fintype.card A) H M T δ
        have hbK := betaKL_le_betaMax (Fintype.card S) (Fintype.card A) H M T δ hNle
        have hH_le_H2S : (H : ℝ) ≤ (H : ℝ) ^ 2 * (Fintype.card S : ℝ) := by
          have hH2 : (H : ℝ) ≤ (H : ℝ) ^ 2 := by nlinarith only [hH1]
          nlinarith only [hH2, hS1]
        have hnum : 40 * (H : ℝ) * betaCommon (Fintype.card S) (Fintype.card A) H δ N +
              49 * (H : ℝ) * betaStar (Fintype.card S) (Fintype.card A) H M T δ +
              3 * (H : ℝ) ^ 2 * (Fintype.card S : ℝ) *
                betaKL (Fintype.card S) (Fintype.card A) H δ N ≤
            92 * (H : ℝ) ^ 2 * (Fintype.card S : ℝ) * B := by
          have h1 : 40 * (H : ℝ) * betaCommon (Fintype.card S) (Fintype.card A) H δ N ≤
              40 * ((H : ℝ) ^ 2 * (Fintype.card S : ℝ)) * B := by
            have hbC_nn : 0 ≤ betaCommon (Fintype.card S) (Fintype.card A) H δ N :=
              le_trans zero_le_one (one_le_betaCommon hS Fintype.card_pos hH hδ0 hδ1 N)
            have hm := mul_le_mul hH_le_H2S hbC hbC_nn (by positivity)
            linarith only [hm]
          have h2 : 49 * (H : ℝ) * betaStar (Fintype.card S) (Fintype.card A) H M T δ ≤
              49 * ((H : ℝ) ^ 2 * (Fintype.card S : ℝ)) * B := by
            have hbS_nn : 0 ≤ betaStar (Fintype.card S) (Fintype.card A) H M T δ :=
              le_trans zero_le_one (one_le_betaStar hS Fintype.card_pos hH hM hT hδ0 hδ1)
            have hm := mul_le_mul hH_le_H2S hbS hbS_nn (by positivity)
            linarith only [hm]
          have h3 : 3 * (H : ℝ) ^ 2 * (Fintype.card S : ℝ) *
                betaKL (Fintype.card S) (Fintype.card A) H δ N ≤
              3 * ((H : ℝ) ^ 2 * (Fintype.card S : ℝ)) * B := by
            have hm := mul_le_mul_of_nonneg_left hbK (by positivity :
              (0 : ℝ) ≤ 3 * (H : ℝ) ^ 2 * (Fintype.card S : ℝ))
            linarith only [hm]
          linarith only [h1, h2, h3]
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right hnum (Nat.cast_nonneg N)
      · simp
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦
        Finset.sum_le_sum fun h (_ : h ∈ Finset.univ) ↦ hpt i t h
    simp_rw [← Finset.mul_sum] at hsum
    have hpig := (pigeonhole_bounds E hH hM hT hδ0 hδ1 s₀ initPolicy hcnt).1
    dsimp only at hpig
    have hlog_le : Real.log (Real.exp 1 * (M : ℝ) * (T : ℝ)) ≤ B :=
      log_exp_mul_le_betaMax (Fintype.card S) (Fintype.card A) H M T δ
    have h1 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (hsum.trans (mul_le_mul_of_nonneg_left
          (hpig.trans (mul_le_mul_of_nonneg_left hlog_le (by positivity))) (by positivity)))
        (Real.exp_pos 1).le)
      hMpos.le
    have h2 : Real.exp 1 * (92 * (H : ℝ) ^ 2 * (Fintype.card S : ℝ) * B *
          (4 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) * B)) / (M : ℝ) ≤
        368 * Real.exp 1 * B ^ 2 * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 2 *
          (Fintype.card A : ℝ) := by
      have heq : Real.exp 1 * (92 * (H : ℝ) ^ 2 * (Fintype.card S : ℝ) * B *
            (4 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) * B)) =
          368 * Real.exp 1 * B ^ 2 * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 2 *
            (Fintype.card A : ℝ) := by ring
      rw [heq]
      exact div_le_self (by positivity) hM1
    exact h1.trans h2

/-! ### Theorem 4.1 (`thm:regret`): Federated Regret Bound of `Fed-UCBVI` -/

/-- At step `h = 0` of every episode `t`, every agent `i` starts at the initial state `s₀ t`. -/
theorem trajState_zero (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H) (ω : FedTape S A H M T)
    (t : Fin T) (i : Fin M) :
    trajState E hH hM hT δ s₀ initPolicy ω t i 0 = s₀ t := by
  have h0 : (0 : Fin (H + 1)) = (⟨0, hH⟩ : Fin H).castSucc := Fin.ext rfl
  rw [h0, ← currentStateAt_stepIdx E hH hM hT δ s₀ initPolicy ω t i ⟨0, hH⟩, currentStateAt_eq]
  have hmod : stepIdx H M t.1 i.1 0 % H = 0 := by
    have := stepIdx_mod (H := H) (M := M) (t := t.1) (i := i.1) hH
    simpa using this
  have hdiv : stepIdx H M t.1 i.1 0 / (M * H) = t.1 :=
    stepIdx_div_mul hH hM t.1 i.2 hH
  simp only [hmod, hdiv, ↓reduceIte, t.2, ↓reduceDIte, Fin.eta]

/-- Deterministic regret bound of `Fed-UCBVI` on the master favorable event `masterEvent`
(`G(δ)`). -/
theorem fedUCBVI_regret_bound_on_masterEvent (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M)
    (hT : 0 < T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (s₀ : Fin T → S) (initPolicy : Policy S A H)
    {ω : FedTape S A H M T} (hω : ω ∈ masterEvent E hH hM hT δ s₀ initPolicy) :
    let B := betaMax (Fintype.card S) (Fintype.card A) H M T δ
    E.federatedRegret T (fun t _ ↦ s₀ t) (epPolicy E hH hM hT δ s₀ initPolicy ω) ≤
      186 * Real.exp 1 * B *
        Real.sqrt ((H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (T : ℝ) / (M : ℝ)) +
      1332 * (Real.exp 1) ^ 2 * B ^ 2 * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 2 *
        (Fintype.card A : ℝ) +
      Real.exp 1 * B * (T : ℝ) * (H : ℝ) * (387 * (H : ℝ) * E.epsP + 182 * E.epsR) := by
  intro B
  have hS : 0 < Fintype.card S := Fintype.card_pos
  have hA : 0 < Fintype.card A := Fintype.card_pos
  have hS1 : (1 : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast hS
  have hA1 : (1 : ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast hA
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hB1 : 1 ≤ B := one_le_betaMax hM hT δ
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  set U0 : ℝ := regretUTerm E hH hM hT δ s₀ initPolicy ω ⟨0, hH⟩
  have hU0_nn : 0 ≤ U0 := regretUTerm_nonneg E hH hM hT hδ0 hδ1 s₀ initPolicy ω ⟨0, hH⟩
  have habc := regret_abc_bounds E hH hM hT hδ0 hδ1 s₀ initPolicy hω
  dsimp only at habc
  -- Step 1: bound the Azuma and small-count terms in `U0`.
  have haz_le : Real.exp 1 * Real.sqrt (8 * (H : ℝ) ^ 3 * (T : ℝ) * betaAzuma H δ / (M : ℝ)) ≤
      3 * Real.exp 1 * B *
        Real.sqrt ((H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
          (T : ℝ) / (M : ℝ)) := by
    have hba_le : betaAzuma H δ ≤ B :=
      betaAzuma_le_betaMax (Fintype.card S) (Fintype.card A) H M T δ
    have hsq : 8 * (H : ℝ) ^ 3 * (T : ℝ) * betaAzuma H δ / (M : ℝ) ≤
        (3 * B) ^ 2 * ((H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
          (T : ℝ) / (M : ℝ)) := by
      have hba_nn : 0 ≤ betaAzuma H δ := le_trans zero_le_one (one_le_betaAzuma hH hδ0 hδ1)
      have hBB2 : betaAzuma H δ ≤ B ^ 2 := hba_le.trans (by nlinarith only [hB1])
      have hSA : (1 : ℝ) ≤ (Fintype.card S : ℝ) * (Fintype.card A : ℝ) := by
        nlinarith only [hS1, hA1]
      have h89 : 8 * betaAzuma H δ ≤ 9 * B ^ 2 * ((Fintype.card S : ℝ) * (Fintype.card A : ℝ)) := by
        have h1 : 8 * betaAzuma H δ ≤ 9 * B ^ 2 := by nlinarith only [hBB2, hba_nn]
        nlinarith only [h1, hSA, hB1]
      have hlhs : 8 * (H : ℝ) ^ 3 * (T : ℝ) * betaAzuma H δ / (M : ℝ) =
          (8 * betaAzuma H δ) * ((H : ℝ) ^ 3 * (T : ℝ) / (M : ℝ)) := by ring
      have hrhs : (3 * B) ^ 2 * ((H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
            (T : ℝ) / (M : ℝ)) =
          (9 * B ^ 2 * ((Fintype.card S : ℝ) * (Fintype.card A : ℝ))) *
            ((H : ℝ) ^ 3 * (T : ℝ) / (M : ℝ)) := by ring
      rw [hlhs, hrhs]
      exact mul_le_mul_of_nonneg_right h89 (by positivity)
    have hrad : Real.sqrt (8 * (H : ℝ) ^ 3 * (T : ℝ) * betaAzuma H δ / (M : ℝ)) ≤
        3 * B * Real.sqrt ((H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
          (T : ℝ) / (M : ℝ)) := by
      calc
        Real.sqrt _ ≤ Real.sqrt ((3 * B) ^ 2 * ((H : ℝ) ^ 3 * (Fintype.card S : ℝ) *
              (Fintype.card A : ℝ) * (T : ℝ) / (M : ℝ))) := Real.sqrt_le_sqrt hsq
        _ = 3 * B * Real.sqrt ((H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
              (T : ℝ) / (M : ℝ)) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hrad (Real.exp_pos 1).le
    linarith only [hmul]
  have hsmall_le : 18 * Real.exp 1 * (H : ℝ) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) ≤
      18 * Real.exp 1 * B ^ 2 * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) := by
    have hfac : (1 : ℝ) ≤ B ^ 2 * (H : ℝ) * (Fintype.card S : ℝ) := by
      have hB2 : (1 : ℝ) ≤ B ^ 2 := by nlinarith only [hB1]
      have hBH : (1 : ℝ) ≤ B ^ 2 * (H : ℝ) := by nlinarith only [hB2, hH1]
      nlinarith only [hBH, hS1]
    have hnn : 0 ≤ 18 * Real.exp 1 * (H : ℝ) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) := by
      positivity
    have hmul := mul_le_mul_of_nonneg_left hfac hnn
    linarith only [hmul]
  have hhet_u0 : 15 * Real.exp 1 * (T : ℝ) * (H : ℝ) ^ 2 * E.epsP +
        5 * Real.exp 1 * (T : ℝ) * (H : ℝ) * E.epsR ≤
      Real.exp 1 * B * (T : ℝ) * (H : ℝ) * (15 * (H : ℝ) * E.epsP + 5 * E.epsR) := by
    have hnn : 0 ≤ Real.exp 1 * (T : ℝ) * (H : ℝ) * (15 * (H : ℝ) * E.epsP + 5 * E.epsR) := by
      have := E.epsP_nonneg; have := E.epsR_nonneg; positivity
    have hmul := mul_le_mul_of_nonneg_right hB1 hnn
    linarith only [hmul]
  -- Step 2: quadratic/linear-sqrt bound on `U0`.
  have hquad : U0 ≤
      20 * Real.exp 1 * B *
        Real.sqrt ((H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * U0 / (M : ℝ)) +
      93 * Real.exp 1 * B *
        Real.sqrt ((H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (T : ℝ) / (M : ℝ)) +
      466 * Real.exp 1 * B ^ 2 * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) +
      Real.exp 1 * B * (T : ℝ) * (H : ℝ) * (191 * (H : ℝ) * E.epsP + 89 * E.epsR) := by
    have hUdef : U0 = regretATerm E hH hM hT δ s₀ initPolicy ω ⟨0, hH⟩ +
        regretBTerm E hH hM hT δ s₀ initPolicy ω ⟨0, hH⟩ +
        regretCTerm E hH hM hT δ s₀ initPolicy ω ⟨0, hH⟩ +
        15 * Real.exp 1 * (T : ℝ) * (H : ℝ) ^ 2 * E.epsP +
        5 * Real.exp 1 * (T : ℝ) * (H : ℝ) * E.epsR +
        Real.exp 1 * Real.sqrt (8 * (H : ℝ) ^ 3 * (T : ℝ) * betaAzuma H δ / (M : ℝ)) +
        18 * Real.exp 1 * (H : ℝ) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) := rfl
    linarith only [hUdef, habc.1, habc.2.1, habc.2.2, haz_le, hsmall_le, hhet_u0]
  have hamgm_U0 : 20 * Real.exp 1 * B *
        Real.sqrt ((H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * U0 / (M : ℝ)) ≤
      U0 / 2 +
        200 * (Real.exp 1) ^ 2 * B ^ 2 * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 2 *
          (Fintype.card A : ℝ) := by
    set R : ℝ := Real.sqrt ((H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) / (M : ℝ))
    have hsplit : Real.sqrt ((H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
          U0 / (M : ℝ)) = R * Real.sqrt U0 := by
      have heq : (H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * U0 / (M : ℝ) =
          ((H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) / (M : ℝ)) * U0 := by ring
      rw [heq, Real.sqrt_mul (by positivity)]
    rw [hsplit]
    have hsq : 0 ≤ (Real.sqrt U0 - 20 * Real.exp 1 * B * R) ^ 2 := sq_nonneg _
    have hU_sq : Real.sqrt U0 ^ 2 = U0 := Real.sq_sqrt hU0_nn
    have hR_sq : R ^ 2 = (H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) / (M : ℝ) :=
      Real.sq_sqrt (by positivity)
    have h1 : 20 * Real.exp 1 * B * (R * Real.sqrt U0) ≤
        U0 / 2 + 200 * (Real.exp 1) ^ 2 * B ^ 2 *
          ((H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) / (M : ℝ)) := by
      have hexp : (Real.sqrt U0 - 20 * Real.exp 1 * B * R) ^ 2 =
          Real.sqrt U0 ^ 2 - 40 * Real.exp 1 * B * (R * Real.sqrt U0) +
            400 * (Real.exp 1) ^ 2 * B ^ 2 * R ^ 2 := by ring
      rw [hU_sq, hR_sq] at hexp
      linarith only [hsq, hexp]
    have h2 : (H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) / (M : ℝ) ≤
        (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) := by
      have hdiv := div_le_self (by positivity :
        (0 : ℝ) ≤ (H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ)) hM1
      have hnn : 0 ≤ (H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hS1 hnn
      linarith only [hdiv, hmul]
    have h3 : 200 * (Real.exp 1) ^ 2 * B ^ 2 *
          ((H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) / (M : ℝ)) ≤
        200 * (Real.exp 1) ^ 2 * B ^ 2 * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 2 *
          (Fintype.card A : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left h2 (by positivity :
        (0 : ℝ) ≤ 200 * (Real.exp 1) ^ 2 * B ^ 2)
      linarith only [hm]
    linarith only [h1, h3]
  have he_le_e2 : Real.exp 1 ≤ (Real.exp 1) ^ 2 := by nlinarith only [he1]
  have h466 : 932 * Real.exp 1 * B ^ 2 * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 2 *
        (Fintype.card A : ℝ) ≤
      932 * (Real.exp 1) ^ 2 * B ^ 2 * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 2 *
        (Fintype.card A : ℝ) := by
    have hm := mul_le_mul_of_nonneg_right he_le_e2
      (by positivity : (0 : ℝ) ≤ 932 * B ^ 2 * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 2 *
        (Fintype.card A : ℝ))
    linarith only [hm]
  have hU0_bound : U0 ≤
      186 * Real.exp 1 * B *
        Real.sqrt ((H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (T : ℝ) / (M : ℝ)) +
      1332 * (Real.exp 1) ^ 2 * B ^ 2 * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 2 *
        (Fintype.card A : ℝ) +
      Real.exp 1 * B * (T : ℝ) * (H : ℝ) * (382 * (H : ℝ) * E.epsP + 178 * E.epsR) := by
    linarith only [hquad, hamgm_U0, h466]
  -- Step 3: combine `federatedRegret_le_commonRegret_add`, `eventOptimism`, and Lemma D.3.
  have hred := E.federatedRegret_le_commonRegret_add hM T (fun t _ ↦ s₀ t)
    (epPolicy E hH hM hT δ s₀ initPolicy ω)
  have hopt := masterEvent_subset_eventOptimism E hH hM hT hδ0 hδ1 s₀ initPolicy hω
  have hcom_le : E.commonRegret hM T (fun t _ ↦ s₀ t) (epPolicy E hH hM hT δ s₀ initPolicy ω) ≤
      partialUpperCommonRegret E hH hM hT δ s₀ initPolicy ω 0 +
        3 * (T : ℝ) * E.epsP * (H : ℝ) ^ 2 + 2 * (T : ℝ) * E.epsR * (H : ℝ) := by
    rw [E.commonRegret_eq, partialUpperCommonRegret_eq]
    rw [Finset.sum_comm]
    have hterm : ∀ (i : Fin M) (t : Fin T),
        (E.commonMDP hM).optValueFunc 0 (s₀ t) -
          (E.commonMDP hM).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t) 0 (s₀ t) ≤
        (epV E hH hM hT δ s₀ initPolicy ω t 0
            (trajState E hH hM hT δ s₀ initPolicy ω t i 0) -
          (E.commonMDP hM).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t) 0
            (trajState E hH hM hT δ s₀ initPolicy ω t i 0)) +
          (3 * E.epsP * (H : ℝ) ^ 2 + 2 * E.epsR * (H : ℝ)) := by
      intro i t
      rw [trajState_zero]
      have ho := (hopt t).1 0 (s₀ t)
      simp only [Fin.val_zero, Nat.sub_zero] at ho
      linarith only [ho]
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦ hterm i t
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    have hdiv := div_le_div_of_nonneg_right hsum hMpos.le
    rw [add_div] at hdiv
    have hcancel :
        ((M : ℝ) * ((T : ℝ) * (3 * E.epsP * (H : ℝ) ^ 2)) +
          (M : ℝ) * ((T : ℝ) * (2 * E.epsR * (H : ℝ)))) / (M : ℝ) =
        3 * (T : ℝ) * E.epsP * (H : ℝ) ^ 2 + 2 * (T : ℝ) * E.epsR * (H : ℝ) := by
      rw [add_div, mul_div_cancel_left₀ _ hMpos.ne', mul_div_cancel_left₀ _ hMpos.ne']; ring
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith only [hdiv, hcancel]
  have hrht : partialUpperCommonRegret E hH hM hT δ s₀ initPolicy ω 0 ≤ U0 := by
    have h0 : (0 : Fin (H + 1)) = (⟨0, hH⟩ : Fin H).castSucc := Fin.ext rfl
    rw [h0]
    exact partialUpperCommonRegret_le E hH hM hT hδ0 hδ1 s₀ initPolicy hω ⟨0, hH⟩
  have hextra : 5 * (T : ℝ) * E.epsP * (H : ℝ) ^ 2 + 4 * (T : ℝ) * E.epsR * (H : ℝ) ≤
      Real.exp 1 * B * (T : ℝ) * (H : ℝ) * (5 * (H : ℝ) * E.epsP + 4 * E.epsR) := by
    have heB : 1 ≤ Real.exp 1 * B := by nlinarith only [he1, hB1]
    have hnn : 0 ≤ (T : ℝ) * (H : ℝ) * (5 * (H : ℝ) * E.epsP + 4 * E.epsR) := by
      have := E.epsP_nonneg; have := E.epsR_nonneg; positivity
    have hmul := mul_le_mul_of_nonneg_right heB hnn
    linarith only [hmul]
  linarith only [hred, hcom_le, hrht, hU0_bound, hextra]

/-- **Theorem 4.1 (`thm:regret`)**: With probability at least `1 - δ` (in `ℝ≥0∞`), the federated
regret `R(T)` of `Fed-UCBVI` satisfies
`R(T) ≤ 186 e β^{max} √(H³ |S| |A| T / M) + 1332 e² (β^{max})² H³ |S|² |A| +
e β^{max} T H (387 H ε_p + 182 ε_r)`. -/
theorem fedUCBVI_regret_bound (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (s₀ : Fin T → S) (initPolicy : Policy S A H) :
    let B := betaMax (Fintype.card S) (Fintype.card A) H M T δ
    1 - ENNReal.ofReal δ ≤
      tapeMeasure E T {ω |
        E.federatedRegret T (fun t _ ↦ s₀ t) (epPolicy E hH hM hT δ s₀ initPolicy ω) ≤
          186 * Real.exp 1 * B *
            Real.sqrt ((H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
              (T : ℝ) / (M : ℝ)) +
          1332 * (Real.exp 1) ^ 2 * B ^ 2 * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 2 *
            (Fintype.card A : ℝ) +
          Real.exp 1 * B * (T : ℝ) * (H : ℝ) * (387 * (H : ℝ) * E.epsP + 182 * E.epsR)} := by
  intro B
  refine (masterEvent_prob E hH hM hT hδ0 hδ1 s₀ initPolicy).trans (measure_mono ?_)
  intro ω hω
  exact fedUCBVI_regret_bound_on_masterEvent E hH hM hT hδ0 hδ1 s₀ initPolicy hω

/-- Real-valued probability form of **Theorem 4.1 (`thm:regret`)**. -/
theorem fedUCBVI_regret_bound_real (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M)
    (hT : 0 < T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (s₀ : Fin T → S) (initPolicy : Policy S A H) :
    let B := betaMax (Fintype.card S) (Fintype.card A) H M T δ
    1 - δ ≤
      (tapeMeasure E T).real {ω |
        E.federatedRegret T (fun t _ ↦ s₀ t) (epPolicy E hH hM hT δ s₀ initPolicy ω) ≤
          186 * Real.exp 1 * B *
            Real.sqrt ((H : ℝ) ^ 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
              (T : ℝ) / (M : ℝ)) +
          1332 * (Real.exp 1) ^ 2 * B ^ 2 * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 2 *
            (Fintype.card A : ℝ) +
          Real.exp 1 * B * (T : ℝ) * (H : ℝ) * (387 * (H : ℝ) * E.epsP + 182 * E.epsR)} := by
  intro B
  have h := fedUCBVI_regret_bound E hH hM hT hδ0 hδ1 s₀ initPolicy
  have h1 : 1 - ENNReal.ofReal δ = ENNReal.ofReal (1 - δ) := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 hδ0.le]
  rw [h1] at h
  have h2 := ENNReal.toReal_mono (measure_ne_top _ _) h
  rwa [ENNReal.toReal_ofReal (by linarith only [hδ1])] at h2

end MainRegret

/-! ### Joint Non-Vacuity Witness (Theorem 4.1 + Lemma 4.1 on a Heterogeneous MDP) -/

/-- **Joint Non-Vacuity Witness**: There exists a concrete, non-degenerate, genuinely heterogeneous
2-state (`Bool`), 2-action (`Bool`), 2-agent (`M = 2`), horizon-2 (`H = 2`), 2-episode (`T = 2`)
federated MDP with `ε_p = 1 / 10`, `ε_r = 1 / 10`, `δ = 1 / 2` (satisfying
`E.agentKernel 0 ≠ E.agentKernel 1` and `E.agentReward 0 ≠ E.agentReward 1`) on which both the
regret bound (**Theorem 4.1**) and communication complexity bound (**Lemma 4.1**) hold jointly with
probability at least `1 / 2 > 0`. -/
theorem fedUCBVI_joint_nonvacuity :
    ∃ (E : FederatedMDP Bool Bool 2 2) (s₀ : Fin 2 → Bool) (initPolicy : Policy Bool Bool 2),
      E.epsP = 1 / 10 ∧
      E.epsR = 1 / 10 ∧
      E.agentKernel 0 ≠ E.agentKernel 1 ∧
      E.agentReward 0 ≠ E.agentReward 1 ∧
      let B := betaMax (Fintype.card Bool) (Fintype.card Bool) 2 2 2 (1 / 2)
      let ν := syncThreshold (Fintype.card Bool) (Fintype.card Bool) 2 2 2 E.epsP (1 / 2)
      (1 / 2 : ℝ) ≤
        (tapeMeasure E 2).real {ω |
          E.federatedRegret 2 (fun t _ ↦ s₀ t)
              (epPolicy E (by norm_num) (by norm_num) (by norm_num) (1 / 2) s₀ initPolicy ω) ≤
            186 * Real.exp 1 * B *
              Real.sqrt ((2 : ℝ) ^ 3 * (Fintype.card Bool : ℝ) * (Fintype.card Bool : ℝ) *
                (2 : ℝ) / (2 : ℝ)) +
            1332 * (Real.exp 1) ^ 2 * B ^ 2 * (2 : ℝ) ^ 3 * (Fintype.card Bool : ℝ) ^ 2 *
              (Fintype.card Bool : ℝ) +
            Real.exp 1 * B * (2 : ℝ) * (2 : ℝ) * (387 * (2 : ℝ) * E.epsP + 182 * E.epsR) ∧
          (commCount E (by norm_num) (by norm_num) (by norm_num) (1 / 2) s₀ initPolicy ω : ℝ) ≤
            (2 : ℝ) * (Fintype.card Bool : ℝ) * (Fintype.card Bool : ℝ) * (2 : ℝ) *
              (2 + Real.log ν / Real.log 2) +
            (Fintype.card Bool : ℝ) * (Fintype.card Bool : ℝ) * (2 : ℝ) *
              max 0 (Real.log ((2 : ℝ) * (2 : ℝ) / ν) / Real.log (8 / 7))} := by
  let E : FederatedMDP Bool Bool 2 2 :=
    { commonKernel := fun _ s a ↦ PMF.pure (s != a)
      indivKernel := fun i _ _ _ ↦ PMF.pure (i.1 = 0)
      epsP := 1 / 10
      epsP_nonneg := by norm_num
      epsP_lt_one := by norm_num
      agentReward := fun i _ s _ ↦
        if i.1 = 0 then (if s then 1 / 2 else 2 / 5) else (if s then 3 / 5 else 1 / 2)
      agentReward_nonneg := fun i _ s _ ↦ by split_ifs <;> norm_num
      agentReward_le_one := fun i _ s _ ↦ by split_ifs <;> norm_num
      epsR := 1 / 10
      epsR_nonneg := by norm_num
      epsR_lt_one := by norm_num
      reward_heterogeneity := fun i j _ s _ ↦ by
        fin_cases i <;> fin_cases j <;> cases s <;> norm_num }
  let s₀ : Fin 2 → Bool := fun t ↦ t.1 = 0
  let initPolicy : Policy Bool Bool 2 := fun _ s ↦ s
  refine ⟨E, s₀, initPolicy, rfl, rfl, ?_, ?_, ?_⟩
  · intro heq
    have hval := congrArg (fun f ↦ (f 0 true true true).toReal) heq
    have h0 : (E.agentKernel 0 0 true true true).toReal = 1 / 10 := by
      rw [E.agentKernel_toReal]
      simp [E, PMF.pure_apply]
    have h1 : (E.agentKernel 1 0 true true true).toReal = 0 := by
      rw [E.agentKernel_toReal]
      simp [E, PMF.pure_apply]
    linarith only [hval, h0, h1]
  · intro heq
    have hval := congrArg (fun f ↦ f 0 true true) heq
    norm_num [E] at hval
  · have hprob := masterEvent_prob_real E (hH := by norm_num) (hM := by norm_num)
      (hT := by norm_num) (δ := 1 / 2) (by norm_num) (by norm_num) s₀ initPolicy
    have hsub : masterEvent E (by norm_num) (by norm_num) (by norm_num) (1 / 2) s₀ initPolicy ⊆
        {ω |
          E.federatedRegret 2 (fun t _ ↦ s₀ t)
              (epPolicy E (by norm_num) (by norm_num) (by norm_num) (1 / 2) s₀ initPolicy ω) ≤
            186 * Real.exp 1 *
              betaMax (Fintype.card Bool) (Fintype.card Bool) 2 2 2 (1 / 2) *
              Real.sqrt ((2 : ℝ) ^ 3 * (Fintype.card Bool : ℝ) * (Fintype.card Bool : ℝ) *
                (2 : ℝ) / (2 : ℝ)) +
            1332 * (Real.exp 1) ^ 2 *
              betaMax (Fintype.card Bool) (Fintype.card Bool) 2 2 2 (1 / 2) ^ 2 *
              (2 : ℝ) ^ 3 * (Fintype.card Bool : ℝ) ^ 2 * (Fintype.card Bool : ℝ) +
            Real.exp 1 * betaMax (Fintype.card Bool) (Fintype.card Bool) 2 2 2 (1 / 2) *
              (2 : ℝ) * (2 : ℝ) * (387 * (2 : ℝ) * E.epsP + 182 * E.epsR) ∧
          (commCount E (by norm_num) (by norm_num) (by norm_num) (1 / 2) s₀ initPolicy ω : ℝ) ≤
            (2 : ℝ) * (Fintype.card Bool : ℝ) * (Fintype.card Bool : ℝ) * (2 : ℝ) *
              (2 + Real.log (syncThreshold (Fintype.card Bool) (Fintype.card Bool)
                2 2 2 E.epsP (1 / 2)) / Real.log 2) +
            (Fintype.card Bool : ℝ) * (Fintype.card Bool : ℝ) * (2 : ℝ) *
              max 0 (Real.log ((2 : ℝ) * (2 : ℝ) /
                syncThreshold (Fintype.card Bool) (Fintype.card Bool) 2 2 2 E.epsP (1 / 2)) /
                Real.log (8 / 7))} := by
      intro ω hω
      exact ⟨fedUCBVI_regret_bound_on_masterEvent E (by norm_num) (by norm_num) (by norm_num)
          (δ := 1 / 2) (by norm_num) (by norm_num) s₀ initPolicy hω,
        commCount_le_of_eventCount E (by norm_num) (by norm_num) (by norm_num)
          (δ := 1 / 2) (by norm_num) (by norm_num) s₀ initPolicy hω.1.2⟩
    have hmono : (tapeMeasure E 2).real
          (masterEvent E (by norm_num) (by norm_num) (by norm_num) (1 / 2) s₀ initPolicy) ≤
        (tapeMeasure E 2).real _ :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    linarith only [hprob, hmono]

end Papers.arxiv_2410_22908
