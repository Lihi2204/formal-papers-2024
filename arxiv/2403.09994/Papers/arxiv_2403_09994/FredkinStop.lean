module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Yirka, "Even quantum advice is
   unlikely to solve PP", arXiv:2403.09994 (v2), https://arxiv.org/abs/2403.09994, DOI:
   https://doi.org/10.4086/toc.2025.v021a007. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09994.FredkinStopBranch

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fredkin Random-Stopping Telescoping Soundness and Honest Completeness

Builds on `Papers.arxiv_2403_09994.FredkinStopBranch` to prove the two headline Stage-1 theorems
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. `Stage1Layout.eval_codes_telescope`: for any family of `H`-local operators `M_tot`, fresh-test
   failure probability telescopes over `T = 2 ^ L.L_T` rounds to `≤ (C / T) * ‖Φ₀‖ ^ 2` directly
   on the projected post-Stage-1 accepted vector `V_acc`.
2. `Stage1Layout.eval_codes_honest`: if a single local round keeps `tensor2 Φ₀ |0⟩` within `η` of
   `tensor2 Φ₀ α` for a unit auxiliary state `α`, then `1 - 2 * T * η ≤ ‖V_acc‖ ^ 2`.
-/

public section

namespace Papers.arxiv_2403_09994

open Cslib Cslib.Quantum Cslib.Quantum.GateCode Finset
open PaperLib PaperLib.Computability.Quantum
open _root_.Turing.MultiTapeTM (ofBits)

namespace Stage1Layout

variable (L : Stage1Layout)

private lemma norm_smul_sqrt_inv_pow {W : ℕ} (k : ℕ) (u : Qubits W) :
    ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k • u‖ ^ 2 = ((2 : ℝ) ^ k)⁻¹ * ‖u‖ ^ 2 := by
  rw [norm_smul, mul_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    inv_pow, inv_pow, ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt (by norm_num)]

/-- **Fredkin random-stopping telescoping disturbance bound**: if every fresh active round `r < T`
satisfies `∑ c, ‖M_tot c Ψ - Ψ‖ ^ 2 ≤ C * (‖Ψ‖ ^ 2 - ‖stepOp r Ψ‖ ^ 2)` on states with zeroed
`aux_r`, then the post-Stage-1 projected state `V_acc` satisfies
`∑ c, ‖M_tot c V_acc - V_acc‖ ^ 2 ≤ (C / T) * ‖Φ₀‖ ^ 2`. -/
theorem eval_codes_telescope {inactRevGs testLocalGs : List GateCode}
    (hinact_cl : IsClassical L.W_tot inactRevGs)
    (htest : ∀ g ∈ testLocalGs, WellFormed (L.W_H + L.W_aux) g)
    (bg₀ : Fin L.W_tot → Bool)
    (hbg₀ : ∀ w : Fin L.W_tot, L.dummyBase ≤ w.val → bg₀ w = false)
    (hinact_sem : ∀ (tBits : Fin L.L_T → Bool) (zH : Fin L.W_H → Bool),
      classicalRun inactRevGs (glue L.eH zH (glue L.eT tBits bg₀)) =
        glue L.eH zH (glue L.eInact
          (fun t : Fin L.T ↦ decide (ofBits (List.ofFn tBits) ≤ t.val))
          (glue L.eT tBits bg₀)))
    (Φ₀ : Qubits L.W_H)
    {ι : Type*} [Fintype ι] (M : ι → Qubits L.W_H →ₗ[ℂ] Qubits L.W_H)
    (M_tot : ι → Qubits L.W_tot →ₗ[ℂ] Qubits L.W_tot)
    (hM : ∀ c bg Φ, M_tot c (embedState L.eH bg Φ) = embedState L.eH bg (M c Φ))
    (C : ℝ) (hC : 0 ≤ C)
    (hstep_bound : ∀ (r : ℕ) (hr : r < L.T) (Ψ : Qubits L.W_tot),
      (∀ y : Fin L.W_tot → Bool, Ψ.ofLp y ≠ 0 →
        ∀ j : Fin L.W_aux, y ⟨L.auxBase + r * L.W_aux + j.val, L.aux_lt hr j.2⟩ = false) →
      ∑ c : ι, ‖M_tot c Ψ - Ψ‖ ^ 2 ≤ C * (‖Ψ‖ ^ 2 - ‖L.stepOp testLocalGs r hr Ψ‖ ^ 2)) :
    let V_acc := projOutcomes (fun y : Fin L.W_tot → Bool ↦ y ⟨L.advW, L.h8⟩ = true)
      (Circuit.eval (Circuit.ofCodes L.W_tot (L.codes inactRevGs testLocalGs))
        (embedState L.eH bg₀ Φ₀))
    ∑ c : ι, ‖M_tot c V_acc - V_acc‖ ^ 2 ≤ (C / (L.T : ℝ)) * ‖Φ₀‖ ^ 2 := by
  intro V_acc
  have h1 := L.h1; have h2 := L.h2; have h3 := L.h3; have h4 := L.h4
  have h5 := L.h5; have h6 := L.h6; have h7 := L.h7; have h8 := L.h8
  have hha := L.hBase_le_auxBase; have hda := L.dummyBase_le_auxBase
  have htW := L.tBase_le_W_tot; have hta := L.tBase_le_auxBase
  have hT_eq : L.T = 2 ^ L.L_T := rfl
  have hV_acc_eq := L.eval_codes_branch hinact_cl htest bg₀ hbg₀ hinact_sem Φ₀
  have hΦ_supp := L.stepState_supp testLocalGs htest bg₀ hbg₀ Φ₀
  have hsingle_c (c : ι) :
      ‖M_tot c V_acc - V_acc‖ ^ 2 =
        (L.T : ℝ)⁻¹ * ∑ r : Fin L.T,
          ‖M_tot c (L.stepState testLocalGs bg₀ Φ₀ r.val) -
            L.stepState testLocalGs bg₀ Φ₀ r.val‖ ^ 2 := by
    have hdiff :
        M_tot c V_acc - V_acc =
          ∑ tBits : Fin L.L_T → Bool,
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ L.L_T •
              Circuit.eval (Circuit.ofCodes L.W_tot (L.branchExtCodes testLocalGs tBits))
                (M_tot c (L.stepState testLocalGs bg₀ Φ₀ (ofBits (List.ofFn tBits))) -
                  L.stepState testLocalGs bg₀ Φ₀ (ofBits (List.ofFn tBits))) := by
      dsimp only [V_acc]
      rw [hV_acc_eq, map_sum, ← Finset.sum_sub_distrib]
      refine sum_congr rfl fun tBits _ ↦ ?_
      rw [map_smul, ← smul_sub, eval_ofCodes_comm_of_embed L.eH (M c) (M_tot c) (hM c)
        (L.wellFormed_branchExtCodes testLocalGs htest tBits)
        (L.disjH_branchExtCodes testLocalGs tBits), ← map_sub]
    have hM_pres_t (r : ℕ) (hr : r ≤ L.T) :
        ∀ y, (M_tot c (L.stepState testLocalGs bg₀ Φ₀ r) -
            L.stepState testLocalGs bg₀ Φ₀ r).ofLp y ≠ 0 →
          ∀ i : Fin L.L_T, y ⟨L.tBase + i.val, by have := i.2; omega⟩ = false := by
      have hM_t (z : Fin L.W_tot → Bool)
          (hz : (M_tot c (L.stepState testLocalGs bg₀ Φ₀ r)).ofLp z ≠ 0) (i : Fin L.L_T) :
          z ⟨L.tBase + i.val, by have := i.2; omega⟩ = false := by
        have hP : projOutcomes (fun y : Fin L.W_tot → Bool ↦
              y ⟨L.tBase + i.val, by have := i.2; omega⟩ = false)
            (M_tot c (L.stepState testLocalGs bg₀ Φ₀ r)) =
            M_tot c (L.stepState testLocalGs bg₀ Φ₀ r) := by
          have hcomm : ∀ v : Qubits L.W_tot,
              projOutcomes (fun y : Fin L.W_tot → Bool ↦
                y ⟨L.tBase + i.val, by have := i.2; omega⟩ = false) (M_tot c v) =
              M_tot c (projOutcomes (fun y : Fin L.W_tot → Bool ↦
                y ⟨L.tBase + i.val, by have := i.2; omega⟩ = false) v) := by
            intro v; rw [← sum_smul_ket v, map_sum, map_sum, map_sum, map_sum]
            refine sum_congr rfl fun y _ ↦ ?_
            rw [map_smul, map_smul, map_smul, map_smul]
            have hky : ket y = embedState L.eH y (ket (y ∘ L.eH)) := by
              rw [embedState_ket]; congr 1; funext q
              by_cases hq : ∃ j, L.eH j = q
              · obtain ⟨j, rfl⟩ := hq; rw [glue_apply_emb]; rfl
              · push Not at hq; rw [glue_of_not L.eH _ _ hq]
            have hpe (u : Qubits L.W_H) :
                projOutcomes (fun w : Fin L.W_tot → Bool ↦
                    w ⟨L.tBase + i.val, by have := i.2; omega⟩ = false) (embedState L.eH y u) =
                  if y ⟨L.tBase + i.val, by have := i.2; omega⟩ = false then
                    embedState L.eH y u else 0 := by
              ext w
              by_cases hb : y ⟨L.tBase + i.val, by have := i.2; omega⟩ = false
              · rw [ite_eq_left hb, projOutcomes_apply, embedState_apply]
                by_cases ha : AgreeOff L.eH w y
                · have hnot : ∀ j : Fin L.W_H,
                      L.eH j ≠ ⟨L.tBase + i.val, by have := i.2; omega⟩ := fun j hj ↦ by
                    have := j.2; have hval := congrArg Fin.val hj
                    rw [eH_apply_val] at hval; dsimp at hval; omega
                  rw [ha _ hnot, ite_eq_left hb, ite_eq_left ha]
                · simp [ha]
              · rw [ite_eq_right hb, projOutcomes_apply, embedState_apply]
                by_cases ha : AgreeOff L.eH w y
                · have hnot : ∀ j : Fin L.W_H,
                      L.eH j ≠ ⟨L.tBase + i.val, by have := i.2; omega⟩ := fun j hj ↦ by
                    have := j.2; have hval := congrArg Fin.val hj
                    rw [eH_apply_val] at hval; dsimp at hval; omega
                  rw [ha _ hnot, ite_eq_right hb]; rfl
                · simp [ha]
            rw [hky, hM c, hpe, hpe]
            by_cases hb : y ⟨L.tBase + i.val, by have := i.2; omega⟩ = false
            · rw [ite_eq_left hb, ite_eq_left hb, hM c]
            · rw [ite_eq_right hb, ite_eq_right hb, map_zero]
          rw [hcomm]; congr 1; ext y; simp only [projOutcomes_apply]
          by_cases h0 : (L.stepState testLocalGs bg₀ Φ₀ r).ofLp y = 0
          · simp [h0]
          · simp [hΦ_supp r hr y h0 ⟨L.tBase + i.val, by have := i.2; omega⟩
              (by dsimp; omega) (Or.inl (by have := i.2; dsimp; omega))]
        rw [← hP, projOutcomes_apply] at hz; by_contra hne; exact hz (by simp [hne])
      intro y hy i
      by_contra hne
      have h1' : (M_tot c (L.stepState testLocalGs bg₀ Φ₀ r)).ofLp y = 0 := by
        by_contra hnz; exact hne (hM_t y hnz i)
      have h2' : (L.stepState testLocalGs bg₀ Φ₀ r).ofLp y = 0 := by
        by_contra hnz
        exact hne (hΦ_supp r hr y hnz ⟨L.tBase + i.val, by have := i.2; omega⟩
          (by dsimp; omega) (Or.inl (by have := i.2; dsimp; omega)))
      exact hy (by simp [h1', h2'])
    have hT_r : (L.T : ℝ) = (2 : ℝ) ^ L.L_T := by rw [hT_eq]; push_cast; rfl
    rw [hdiff, norm_sum_disjoint_block_sq (base := L.tBase) (len := L.L_T) (by omega), hT_r]
    · simp_rw [norm_smul_sqrt_inv_pow, LinearIsometryEquiv.norm_map, ← Finset.mul_sum]
      congr 1
      refine Fintype.sum_equiv (BitString.equivFin L.L_T) _ _ fun tBits ↦ ?_
      rw [Turing.MultiTapeTM.ofBits_ofFn]
    · intro tBits y hy
      have hnz : (Circuit.eval (Circuit.ofCodes L.W_tot (L.branchExtCodes testLocalGs tBits))
          (M_tot c (L.stepState testLocalGs bg₀ Φ₀ (ofBits (List.ofFn tBits))) -
            L.stepState testLocalGs bg₀ Φ₀ (ofBits (List.ofFn tBits)))).ofLp y ≠ 0 := by
        intro h0; exact hy (by simp only [WithLp.ofLp_smul, Pi.smul_apply, h0, smul_zero])
      have htStar_le : ofBits (List.ofFn tBits) ≤ L.T := by
        rw [Turing.MultiTapeTM.ofBits_ofFn]; exact (BitString.equivFin L.L_T tBits).2.le
      exact L.tSupp_branchExtCodes testLocalGs htest tBits _ (hM_pres_t _ htStar_le) y hnz
  simp_rw [hsingle_c, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have htel :
      ∑ r : Fin L.T,
          (‖L.stepState testLocalGs bg₀ Φ₀ r.val‖ ^ 2 -
            ‖L.stepState testLocalGs bg₀ Φ₀ (r.val + 1)‖ ^ 2) =
        ‖L.stepState testLocalGs bg₀ Φ₀ 0‖ ^ 2 - ‖L.stepState testLocalGs bg₀ Φ₀ L.T‖ ^ 2 := by
    have hgen : ∀ m,
        ∑ r : Fin m,
            (‖L.stepState testLocalGs bg₀ Φ₀ r.val‖ ^ 2 -
              ‖L.stepState testLocalGs bg₀ Φ₀ (r.val + 1)‖ ^ 2) =
          ‖L.stepState testLocalGs bg₀ Φ₀ 0‖ ^ 2 - ‖L.stepState testLocalGs bg₀ Φ₀ m‖ ^ 2 := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih]; ring
    exact hgen L.T
  have hstep_all (r : Fin L.T) :
      ∑ c : ι, ‖M_tot c (L.stepState testLocalGs bg₀ Φ₀ r.val) -
          L.stepState testLocalGs bg₀ Φ₀ r.val‖ ^ 2 ≤
        C * (‖L.stepState testLocalGs bg₀ Φ₀ r.val‖ ^ 2 -
          ‖L.stepState testLocalGs bg₀ Φ₀ (r.val + 1)‖ ^ 2) := by
    rw [L.stepState_succ testLocalGs bg₀ Φ₀ r.2]
    refine hstep_bound r.val r.2 (L.stepState testLocalGs bg₀ Φ₀ r.val) fun y hy j ↦ ?_
    exact hΦ_supp r.val r.2.le y hy
      ⟨L.auxBase + r.val * L.W_aux + j.val, L.aux_lt r.2 j.2⟩
      (by dsimp; omega) (Or.inr (by dsimp; omega))
  calc
    (L.T : ℝ)⁻¹ * ∑ r : Fin L.T,
        ∑ c : ι, ‖M_tot c (L.stepState testLocalGs bg₀ Φ₀ r.val) -
          L.stepState testLocalGs bg₀ Φ₀ r.val‖ ^ 2
      ≤ (L.T : ℝ)⁻¹ * ∑ r : Fin L.T,
          C * (‖L.stepState testLocalGs bg₀ Φ₀ r.val‖ ^ 2 -
            ‖L.stepState testLocalGs bg₀ Φ₀ (r.val + 1)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ hstep_all r) (by positivity)
    _ = (C / (L.T : ℝ)) * (‖L.stepState testLocalGs bg₀ Φ₀ 0‖ ^ 2 -
          ‖L.stepState testLocalGs bg₀ Φ₀ L.T‖ ^ 2) := by
        rw [← Finset.mul_sum, htel, div_eq_mul_inv]; ring
    _ ≤ (C / (L.T : ℝ)) * ‖L.stepState testLocalGs bg₀ Φ₀ 0‖ ^ 2 := by
        have : 0 ≤ C / (L.T : ℝ) := by positivity
        nlinarith [sq_nonneg ‖L.stepState testLocalGs bg₀ Φ₀ L.T‖]
    _ = (C / (L.T : ℝ)) * ‖Φ₀‖ ^ 2 := by
        rw [stepState_zero, LinearIsometry.norm_map]

/-- **Fredkin random-stopping honest-advice completeness bound**: if `‖Φ₀‖ = 1` and a single local
round maps `tensor2 Φ₀ |0⟩` within distance `η` of `tensor2 Φ₀ α` for some unit `α : Qubits W_aux`,
then Stage 1 accepts with squared norm at least `1 - 2 * T * η`. -/
theorem eval_codes_honest {inactRevGs testLocalGs : List GateCode}
    (hinact_cl : IsClassical L.W_tot inactRevGs)
    (htest : ∀ g ∈ testLocalGs, WellFormed (L.W_H + L.W_aux) g)
    (bg₀ : Fin L.W_tot → Bool)
    (hbg₀ : ∀ w : Fin L.W_tot, L.dummyBase ≤ w.val → bg₀ w = false)
    (hinact_sem : ∀ (tBits : Fin L.L_T → Bool) (zH : Fin L.W_H → Bool),
      classicalRun inactRevGs (glue L.eH zH (glue L.eT tBits bg₀)) =
        glue L.eH zH (glue L.eInact
          (fun t : Fin L.T ↦ decide (ofBits (List.ofFn tBits) ≤ t.val))
          (glue L.eT tBits bg₀)))
    {Φ₀ : Qubits L.W_H} (hΦ₀ : ‖Φ₀‖ = 1)
    (α : Qubits L.W_aux) (hα : ‖α‖ = 1) {η : ℝ} (hη : 0 ≤ η)
    (hloc :
      ‖projOutcomes (fun y : Fin (L.W_H + L.W_aux) → Bool ↦
            y ⟨L.W_H + L.okOff, by have := L.hok; omega⟩ = true)
          (Circuit.eval (Circuit.ofCodes (L.W_H + L.W_aux) testLocalGs)
            (tensor2 Φ₀ (ket fun _ : Fin L.W_aux ↦ false))) -
        tensor2 Φ₀ α‖ ≤ η) :
    1 - 2 * (L.T : ℝ) * η ≤
      ‖projOutcomes (fun y : Fin L.W_tot → Bool ↦ y ⟨L.advW, L.h8⟩ = true)
        (Circuit.eval (Circuit.ofCodes L.W_tot (L.codes inactRevGs testLocalGs))
          (embedState L.eH bg₀ Φ₀))‖ ^ 2 := by
  have h1 := L.h1; have h2 := L.h2; have h3 := L.h3; have h4 := L.h4
  have h5 := L.h5; have h6 := L.h6; have h7 := L.h7; have h8 := L.h8
  have hha := L.hBase_le_auxBase; have hda := L.dummyBase_le_auxBase
  have htW := L.tBase_le_W_tot; have hta := L.tBase_le_auxBase
  have hT_eq : L.T = 2 ^ L.L_T := rfl; have hok := L.hok
  have hV_acc_eq := L.eval_codes_branch hinact_cl htest bg₀ hbg₀ hinact_sem Φ₀
  have hΦ_supp := L.stepState_supp testLocalGs htest bg₀ hbg₀ Φ₀
  have hT_r : (L.T : ℝ) = (2 : ℝ) ^ L.L_T := by rw [hT_eq]; push_cast; rfl
  have hV_norm :
      ‖projOutcomes (fun y : Fin L.W_tot → Bool ↦ y ⟨L.advW, L.h8⟩ = true)
          (Circuit.eval (Circuit.ofCodes L.W_tot (L.codes inactRevGs testLocalGs))
            (embedState L.eH bg₀ Φ₀))‖ ^ 2 =
        (L.T : ℝ)⁻¹ * ∑ r : Fin L.T, ‖L.stepState testLocalGs bg₀ Φ₀ r.val‖ ^ 2 := by
    rw [hV_acc_eq, norm_sum_disjoint_block_sq (base := L.tBase) (len := L.L_T) (by omega), hT_r]
    · simp_rw [norm_smul_sqrt_inv_pow, LinearIsometryEquiv.norm_map, ← Finset.mul_sum]
      congr 1
      refine Fintype.sum_equiv (BitString.equivFin L.L_T) _ _ fun tBits ↦ ?_
      rw [Turing.MultiTapeTM.ofBits_ofFn]
    · intro tBits y hy
      have hnz : (Circuit.eval (Circuit.ofCodes L.W_tot (L.branchExtCodes testLocalGs tBits))
          (L.stepState testLocalGs bg₀ Φ₀ (ofBits (List.ofFn tBits)))).ofLp y ≠ 0 := by
        intro h0; exact hy (by simp [h0])
      have htStar_le : ofBits (List.ofFn tBits) ≤ L.T := by
        rw [Turing.MultiTapeTM.ofBits_ofFn]; exact (BitString.equivFin L.L_T tBits).2.le
      exact L.tSupp_branchExtCodes testLocalGs htest tBits _ (fun z hz i ↦
        hΦ_supp _ htStar_le z hz ⟨L.tBase + i.val, by have := i.2; omega⟩
          (by dsimp; omega) (Or.inl (by have := i.2; dsimp; omega))) y hnz
  let bgTuple (r : ℕ) (u : Fin r → (Fin L.W_aux → Bool)) : Fin L.W_tot → Bool :=
    fun q ↦
      if hq : L.auxBase ≤ q.val ∧ q.val < L.auxBase + r * L.W_aux then
        if hW : 0 < L.W_aux then
          u ⟨(q.val - L.auxBase) / L.W_aux, (Nat.div_lt_iff_lt_mul hW).mpr (by omega)⟩
            ⟨(q.val - L.auxBase) % L.W_aux, Nat.mod_lt _ hW⟩
        else bg₀ q
      else bg₀ q
  let honestRef (r : ℕ) : Qubits L.W_tot :=
    ∑ u : Fin r → (Fin L.W_aux → Bool),
      (∏ t : Fin r, α.ofLp (u t)) • embedState L.eH (bgTuple r u) Φ₀
  have hbgTuple_aux (r : ℕ) (hr : r ≤ L.T) (u : Fin r → (Fin L.W_aux → Bool))
      (t : Fin r) (j : Fin L.W_aux) :
      bgTuple r u (L.eAux t.val (by omega) j) = u t j := by
    have hW : 0 < L.W_aux := Nat.lt_of_le_of_lt (Nat.zero_le _) hok
    have hval : (L.eAux t.val (by omega) j).val = L.auxBase + t.val * L.W_aux + j.val := by
      simp
    have hlt : t.val * L.W_aux + j.val < r * L.W_aux := by
      have : (t.val + 1) * L.W_aux ≤ r * L.W_aux := Nat.mul_le_mul_right L.W_aux t.2
      rw [Nat.add_mul, Nat.one_mul] at this; have := j.2; omega
    dsimp only [bgTuple]
    rw [dite_eq_left (by rw [hval]; omega), dite_eq_left hW]
    have hsub : (L.eAux t.val (by omega) j).val - L.auxBase = j.val + L.W_aux * t.val := by
      rw [hval, mul_comm]; omega
    have ht_eq : (⟨((L.eAux t.val (by omega) j).val - L.auxBase) / L.W_aux,
        (Nat.div_lt_iff_lt_mul hW).mpr (by rw [hval]; omega)⟩ : Fin r) = t :=
      Fin.ext (by
        simp only [hsub, Nat.add_mul_div_left _ _ hW, Nat.div_eq_of_lt j.2, zero_add])
    have hj_eq : (⟨((L.eAux t.val (by omega) j).val - L.auxBase) % L.W_aux,
        Nat.mod_lt _ hW⟩ : Fin L.W_aux) = j :=
      Fin.ext (by simp only [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2])
    rw [ht_eq, hj_eq]
  have hbgTuple_off (r : ℕ) (u : Fin r → (Fin L.W_aux → Bool))
      (q : Fin L.W_tot) (hq : q.val < L.auxBase ∨ L.auxBase + r * L.W_aux ≤ q.val) :
      bgTuple r u q = bg₀ q := by
    dsimp only [bgTuple]; rw [dite_eq_right (by omega)]
  have href0 : honestRef 0 = L.stepState testLocalGs bg₀ Φ₀ 0 := by
    dsimp only [honestRef]
    rw [Fintype.sum_unique, Finset.univ_eq_empty, Finset.prod_empty, one_smul, stepState_zero]
    have hbg0 : ∀ u : Fin 0 → (Fin L.W_aux → Bool), bgTuple 0 u = bg₀ :=
      fun u ↦ funext fun q ↦ hbgTuple_off 0 u q (by omega)
    rw [hbg0]
  have hprod_sum (r : ℕ) :
      ∑ u : Fin r → (Fin L.W_aux → Bool), ‖∏ t : Fin r, α.ofLp (u t)‖ ^ 2 = 1 := by
    have hαsum : ∑ b : Fin L.W_aux → Bool, ‖α.ofLp b‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hα, one_pow]
    induction r with
    | zero => rw [Fintype.sum_unique, Finset.univ_eq_empty, Finset.prod_empty]; simp
    | succ r ih =>
      let sp : (Fin (r + 1) → (Fin L.W_aux → Bool)) ≃
          (Fin r → (Fin L.W_aux → Bool)) × (Fin L.W_aux → Bool) :=
        { toFun := fun u ↦ (fun t ↦ u t.castSucc, u (Fin.last r))
          invFun := fun p t ↦ Fin.lastCases p.2 p.1 t
          left_inv := fun u ↦ funext fun t ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) t
          right_inv := fun ⟨u, b⟩ ↦ Prod.ext (funext fun _ ↦ by simp) (by simp) }
      rw [← Equiv.sum_comp sp.symm, Fintype.sum_prod_type]
      have hterm (u : Fin r → (Fin L.W_aux → Bool)) (b : Fin L.W_aux → Bool) :
          ‖∏ t : Fin (r + 1), α.ofLp (sp.symm (u, b) t)‖ ^ 2 =
            ‖∏ t : Fin r, α.ofLp (u t)‖ ^ 2 * ‖α.ofLp b‖ ^ 2 := by
        rw [Fin.prod_univ_castSucc, norm_mul, mul_pow]
        have h1 : (∏ t : Fin r, α.ofLp (sp.symm (u, b) t.castSucc)) = ∏ t : Fin r, α.ofLp (u t) :=
          Finset.prod_congr rfl fun t _ ↦ by simp [sp]
        have h2 : sp.symm (u, b) (Fin.last r) = b := by simp [sp]
        rw [h1, h2]
      simp_rw [hterm, ← Finset.mul_sum, hαsum, mul_one]
      exact ih
  have href_norm (r : ℕ) (hr : r ≤ L.T) : ‖honestRef r‖ = 1 := by
    have hsq : ‖honestRef r‖ ^ 2 = 1 := by
      have hdisj : ∀ {u₁ u₂ : Fin r → (Fin L.W_aux → Bool)}, u₁ ≠ u₂ →
          ∃ q : Fin L.W_tot, (∀ i : Fin L.W_H, L.eH i ≠ q) ∧ bgTuple r u₁ q ≠ bgTuple r u₂ q := by
        intro u₁ u₂ hne
        have hex : ∃ t : Fin r, u₁ t ≠ u₂ t := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        obtain ⟨t, ht⟩ := hex
        have hexj : ∃ j : Fin L.W_aux, u₁ t j ≠ u₂ t j := by
          by_contra hall; push Not at hall; exact ht (funext hall)
        obtain ⟨j, hj⟩ := hexj
        refine ⟨L.eAux t.val (by omega) j, fun i hi ↦ ?_, ?_⟩
        · have := i.2; have := congrArg Fin.val hi; simp at this; omega
        · rw [hbgTuple_aux r hr u₁ t j, hbgTuple_aux r hr u₂ t j]; exact hj
      have hrew : honestRef r = ∑ u : Fin r → (Fin L.W_aux → Bool),
          embedState L.eH (bgTuple r u) ((∏ t : Fin r, α.ofLp (u t)) • Φ₀) := by
        dsimp only [honestRef]; refine sum_congr rfl fun u _ ↦ (map_smul _ _ _).symm
      rw [hrew, norm_sum_embedState_sq _ hdisj]
      simp_rw [norm_smul, hΦ₀, mul_one]; exact hprod_sum r
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hsq
  have hstep_ref (r : ℕ) (hr : r < L.T) :
      ‖L.stepOp testLocalGs r hr (honestRef r) - honestRef (r + 1)‖ ≤ η := by
    let stepLoc : Qubits (L.W_H + L.W_aux) →ₗ[ℂ] Qubits (L.W_H + L.W_aux) :=
      projOutcomes (fun y : Fin (L.W_H + L.W_aux) → Bool ↦
          y ⟨L.W_H + L.okOff, by omega⟩ = true) ∘ₗ
        (Circuit.eval (Circuit.ofCodes (L.W_H + L.W_aux) testLocalGs)).toLinearMap
    have hstep_emb (bg : Fin L.W_tot → Bool) (v : Qubits (L.W_H + L.W_aux)) :
        L.stepOp testLocalGs r hr (embedState (L.eRound r hr) bg v) =
          embedState (L.eRound r hr) bg (stepLoc v) := by
      rw [stepOp_apply, L.roundU_apply_embedState htest hr]
      have hloc_ap : ∀ w, stepLoc w = projOutcomes (fun y : Fin (L.W_H + L.W_aux) → Bool ↦
          y ⟨L.W_H + L.okOff, by omega⟩ = true)
          (Circuit.eval (Circuit.ofCodes (L.W_H + L.W_aux) testLocalGs) w) := fun _ ↦ rfl
      rw [hloc_ap]; ext y; simp only [projOutcomes_apply, embedState_apply]
      by_cases ha : AgreeOff (L.eRound r hr) y bg
      · have heq : (⟨L.auxBase + r * L.W_aux + L.okOff, L.aux_lt hr hok⟩ : Fin L.W_tot) =
            L.eRound r hr ⟨L.W_H + L.okOff, by omega⟩ :=
          Fin.ext (by rw [L.eRound_apply_val_of_ge hr (by dsimp; omega)]; dsimp; omega)
        rw [heq]
        change (if (y ∘ L.eRound r hr) ⟨L.W_H + L.okOff, _⟩ = true then _ else _) = _
        split_ifs <;> simp
      · simp [ha]
    have href_r_eq :
        honestRef r =
          ∑ u : Fin r → (Fin L.W_aux → Bool),
            embedState (L.eRound r hr) (bgTuple r u)
              ((∏ t : Fin r, α.ofLp (u t)) • tensor2 Φ₀ (ket fun _ : Fin L.W_aux ↦ false)) := by
      dsimp only [honestRef]
      refine sum_congr rfl fun u _ ↦ ?_
      rw [map_smul]; congr 1; rw [tensor2_ket_zero]
      ext z; simp only [embedState_apply]
      have hiff : AgreeOff L.eH z (bgTuple r u) ↔
          AgreeOff (L.eRound r hr) z (bgTuple r u) ∧
            AgreeOff (blockEmb 0 (by omega : 0 + L.W_H ≤ L.W_H + L.W_aux)) (z ∘ L.eRound r hr)
              (fun _ ↦ false) := by
        constructor
        · intro ha
          refine ⟨fun q hq ↦ ha q fun i hi ↦ hq ⟨i.val, by omega⟩ (Fin.ext (by
            have hval := congrArg Fin.val hi
            rw [eH_apply_val] at hval; rw [L.eRound_apply_val_of_lt hr i.2]; dsimp; omega)),
            fun i hi ↦ ?_⟩
          have hge : L.W_H ≤ i.val := by
            by_contra hlt; push Not at hlt; exact hi ⟨i.val, hlt⟩ (Fin.ext (by simp))
          change z (L.eRound r hr i) = false
          have heR_val : (L.eRound r hr i).val = L.auxBase + r * L.W_aux + (i.val - L.W_H) :=
            L.eRound_apply_val_of_ge hr hge
          have hnotH : ∀ j : Fin L.W_H, L.eH j ≠ L.eRound r hr i := fun j hj ↦ by
            have hval := congrArg Fin.val hj
            rw [heR_val, eH_apply_val] at hval
            have := j.2; omega
          rw [ha _ hnotH, hbgTuple_off r u _ (Or.inr (by rw [heR_val]; omega)),
            hbg₀ _ (by rw [heR_val]; omega)]
        · rintro ⟨ha1, ha2⟩ q hq
          by_cases hqa : L.auxBase + r * L.W_aux ≤ q.val ∧ q.val < L.auxBase + r * L.W_aux + L.W_aux
          · have heq : q = L.eRound r hr ⟨L.W_H + (q.val - (L.auxBase + r * L.W_aux)), by omega⟩ :=
              Fin.ext (by rw [L.eRound_apply_val_of_ge hr (by dsimp; omega)]; dsimp; omega)
            rw [heq]
            have h0 := ha2 ⟨L.W_H + (q.val - (L.auxBase + r * L.W_aux)), by omega⟩ fun j hj ↦ by
              have := j.2; have := congrArg Fin.val hj; simp at this; omega
            rw [hbgTuple_off r u _ (Or.inr (by rw [← heq]; omega)),
              hbg₀ _ (by rw [← heq]; omega)]
            exact h0
          · exact ha1 q fun i hi ↦ by
              have hval := congrArg Fin.val hi
              by_cases hiH : i.val < L.W_H
              · rw [L.eRound_apply_val_of_lt hr hiH] at hval
                exact hq ⟨i.val, hiH⟩ (Fin.ext (by rw [eH_apply_val]; dsimp; omega))
              · rw [L.eRound_apply_val_of_ge hr (not_lt.mp hiH)] at hval
                have := i.2; omega
      by_cases h1' : AgreeOff L.eH z (bgTuple r u)
      · obtain ⟨h2', h3'⟩ := hiff.mp h1'
        simp only [h1', h2', h3', ↓reduceIte]
        exact congrArg Φ₀.ofLp (funext fun i ↦ congrArg z (Fin.ext (by
          rw [eH_apply_val, L.eRound_apply_val_of_lt hr i.2]; simp)))
      · rw [ite_eq_right h1']
        by_cases h2' : AgreeOff (L.eRound r hr) z (bgTuple r u)
        · have h3' : ¬ AgreeOff (blockEmb 0 (by omega : 0 + L.W_H ≤ L.W_H + L.W_aux))
              (z ∘ L.eRound r hr) (fun _ ↦ false) := fun h3' ↦ h1' (hiff.mpr ⟨h2', h3'⟩)
          simp [h2', h3']
        · simp [h2']
    have href_succ_eq :
        honestRef (r + 1) =
          ∑ u : Fin r → (Fin L.W_aux → Bool),
            embedState (L.eRound r hr) (bgTuple r u)
              ((∏ t : Fin r, α.ofLp (u t)) • tensor2 Φ₀ α) := by
      let splitU : (Fin (r + 1) → (Fin L.W_aux → Bool)) ≃
          (Fin r → (Fin L.W_aux → Bool)) × (Fin L.W_aux → Bool) :=
        { toFun := fun u ↦ (fun t ↦ u t.castSucc, u (Fin.last r))
          invFun := fun p t ↦ Fin.lastCases p.2 p.1 t
          left_inv := fun u ↦ funext fun t ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) t
          right_inv := fun ⟨u, b⟩ ↦ Prod.ext (funext fun _ ↦ by simp) (by simp) }
      have hbg_eq (u : Fin r → (Fin L.W_aux → Bool)) (b : Fin L.W_aux → Bool) (q : Fin L.W_tot)
          (hqa : ¬ (L.auxBase + r * L.W_aux ≤ q.val ∧ q.val < L.auxBase + r * L.W_aux + L.W_aux)) :
          bgTuple r u q = bgTuple (r + 1) (splitU.symm (u, b)) q := by
        by_cases hlt : L.auxBase ≤ q.val ∧ q.val < L.auxBase + r * L.W_aux
        · have hW : 0 < L.W_aux := Nat.lt_of_le_of_lt (Nat.zero_le _) hok
          let t : Fin r := ⟨(q.val - L.auxBase) / L.W_aux,
            (Nat.div_lt_iff_lt_mul hW).mpr (by omega)⟩
          let j : Fin L.W_aux := ⟨(q.val - L.auxBase) % L.W_aux, Nat.mod_lt _ hW⟩
          have hqeq : q = L.eAux t.val (by omega) j := Fin.ext (by
            simp only [eAux_apply_val, t, j]
            have hdm := Nat.div_add_mod (q.val - L.auxBase) L.W_aux
            rw [mul_comm] at hdm; omega)
          rw [hqeq, hbgTuple_aux r hr.le u t j]
          have haux2 := hbgTuple_aux (r + 1) hr (splitU.symm (u, b)) t.castSucc j
          rw [show L.eAux t.castSucc.val (by omega) j = L.eAux t.val (by omega) j from rfl] at haux2
          rw [haux2]; simp [splitU]
        · rw [hbgTuple_off r u q (by omega),
            hbgTuple_off (r + 1) _ q (by
              have : (r + 1) * L.W_aux = r * L.W_aux + L.W_aux := by ring
              omega)]
      dsimp only [honestRef]
      rw [← Equiv.sum_comp splitU.symm, Fintype.sum_prod_type]
      refine sum_congr rfl fun u _ ↦ ?_
      ext z
      rw [WithLp.ofLp_sum, Finset.sum_apply, embedState_apply]
      by_cases ha : AgreeOff (L.eRound r hr) z (bgTuple r u)
      · rw [ite_eq_left ha]
        let b₀ : Fin L.W_aux → Bool := fun j ↦ z (L.eAux r hr j)
        rw [sum_eq_single b₀ (fun b _ hne ↦ ?_) (by simp)]
        · have hagr : AgreeOff L.eH z (bgTuple (r + 1) (splitU.symm (u, b₀))) := by
            intro q hq
            by_cases hqa :
                L.auxBase + r * L.W_aux ≤ q.val ∧ q.val < L.auxBase + r * L.W_aux + L.W_aux
            · have heq : q = L.eAux r hr ⟨q.val - (L.auxBase + r * L.W_aux), by omega⟩ :=
                Fin.ext (by simp; omega)
              rw [heq]
              have haux := hbgTuple_aux (r + 1) hr (splitU.symm (u, b₀)) (Fin.last r)
                ⟨q.val - (L.auxBase + r * L.W_aux), by omega⟩
              rw [show L.eAux (Fin.last r).val (by omega) _ = L.eAux r hr _ from rfl] at haux
              rw [haux]; simp [splitU, b₀]
            · have hnotR : ∀ i, L.eRound r hr i ≠ q := fun i hi ↦ by
                have hval := congrArg Fin.val hi
                by_cases hiH : i.val < L.W_H
                · rw [L.eRound_apply_val_of_lt hr hiH] at hval
                  exact hq ⟨i.val, hiH⟩ (Fin.ext (by rw [eH_apply_val]; dsimp; omega))
                · rw [L.eRound_apply_val_of_ge hr (not_lt.mp hiH)] at hval
                  have := i.2; omega
              rw [ha q hnotR, hbg_eq u b₀ q hqa]
          simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, embedState_apply, hagr,
            ↓reduceIte, Fin.prod_univ_castSucc, tensor2_apply]
          have h1' : (∏ t : Fin r, α.ofLp (splitU.symm (u, b₀) t.castSucc)) =
              ∏ t : Fin r, α.ofLp (u t) := Finset.prod_congr rfl fun _ _ ↦ by simp [splitU]
          have h2' : α.ofLp (splitU.symm (u, b₀) (Fin.last r)) =
              α.ofLp (fun j : Fin L.W_aux ↦ (z ∘ L.eRound r hr) ⟨L.W_H + j.val, by omega⟩) := by
            simp only [splitU, Equiv.coe_fn_symm_mk, Fin.lastCases_last]
            exact congrArg α.ofLp (funext fun j ↦ congrArg z (Fin.ext (by
              rw [eAux_apply_val, L.eRound_apply_val_of_ge hr (by dsimp; omega)]; dsimp; omega)))
          have h3' : Φ₀.ofLp (z ∘ L.eH) =
              Φ₀.ofLp (fun i : Fin L.W_H ↦ (z ∘ L.eRound r hr) ⟨i.val, by omega⟩) :=
            congrArg Φ₀.ofLp (funext fun i ↦ congrArg z (Fin.ext (by
              rw [eH_apply_val, L.eRound_apply_val_of_lt hr i.2])))
          rw [h1', h2', h3']; ring
        · have hnot : ¬ AgreeOff L.eH z (bgTuple (r + 1) (splitU.symm (u, b))) := by
            intro hagr; apply hne; funext j
            have hq_notH : ∀ i : Fin L.W_H, L.eH i ≠ L.eAux r hr j := fun i hi ↦ by
              have := i.2; have := congrArg Fin.val hi; simp at this; omega
            have hval := hagr (L.eAux r hr j) hq_notH
            have haux := hbgTuple_aux (r + 1) hr (splitU.symm (u, b)) (Fin.last r) j
            rw [show L.eAux (Fin.last r).val (by omega) j = L.eAux r hr j from rfl] at haux
            rw [haux] at hval; simpa [splitU, b₀] using hval.symm
          simp [embedState_apply, hnot]
      · rw [ite_eq_right ha]
        refine sum_eq_zero fun b _ ↦ ?_
        have hnot : ¬ AgreeOff L.eH z (bgTuple (r + 1) (splitU.symm (u, b))) := by
          intro hagr; apply ha; intro q hq
          have hnotH : ∀ i : Fin L.W_H, L.eH i ≠ q := fun i hi ↦
            hq ⟨i.val, by omega⟩ (Fin.ext (by
              have hval := congrArg Fin.val hi
              rw [eH_apply_val] at hval; rw [L.eRound_apply_val_of_lt hr i.2]; dsimp; omega))
          have hqa :
              ¬ (L.auxBase + r * L.W_aux ≤ q.val ∧ q.val < L.auxBase + r * L.W_aux + L.W_aux) :=
            fun h ↦ hq ⟨L.W_H + (q.val - (L.auxBase + r * L.W_aux)), by omega⟩
              (Fin.ext (by rw [L.eRound_apply_val_of_ge hr (by dsimp; omega)]; dsimp; omega))
          rw [hagr q hnotH, ← hbg_eq u b q hqa]
        simp [embedState_apply, hnot]
    have hdisj : ∀ {u₁ u₂ : Fin r → (Fin L.W_aux → Bool)}, u₁ ≠ u₂ →
        ∃ q : Fin L.W_tot, (∀ i : Fin (L.W_H + L.W_aux), L.eRound r hr i ≠ q) ∧
          bgTuple r u₁ q ≠ bgTuple r u₂ q := by
      intro u₁ u₂ hne
      have hex : ∃ t : Fin r, u₁ t ≠ u₂ t := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨t, ht⟩ := hex
      have hexj : ∃ j : Fin L.W_aux, u₁ t j ≠ u₂ t j := by
        by_contra hall; push Not at hall; exact ht (funext hall)
      obtain ⟨j, hj⟩ := hexj
      refine ⟨L.eAux t.val (by omega) j, fun i hi ↦ ?_, ?_⟩
      · have hval := congrArg Fin.val hi
        rw [eAux_apply_val] at hval
        have ht_le : (t.val + 1) * L.W_aux ≤ r * L.W_aux := Nat.mul_le_mul_right L.W_aux t.2
        rw [Nat.add_mul, Nat.one_mul] at ht_le
        have := j.2
        by_cases hiH : i.val < L.W_H
        · rw [L.eRound_apply_val_of_lt hr hiH] at hval; omega
        · rw [L.eRound_apply_val_of_ge hr (not_lt.mp hiH)] at hval; omega
      · rw [hbgTuple_aux r hr.le u₁ t j, hbgTuple_aux r hr.le u₂ t j]; exact hj
    have hsq : ‖L.stepOp testLocalGs r hr (honestRef r) - honestRef (r + 1)‖ ^ 2 ≤ η ^ 2 := by
      rw [href_r_eq, href_succ_eq, map_sum, ← Finset.sum_sub_distrib]
      have hterm (u : Fin r → (Fin L.W_aux → Bool)) :
          L.stepOp testLocalGs r hr (embedState (L.eRound r hr) (bgTuple r u)
              ((∏ t : Fin r, α.ofLp (u t)) • tensor2 Φ₀ (ket fun _ : Fin L.W_aux ↦ false))) -
            embedState (L.eRound r hr) (bgTuple r u)
              ((∏ t : Fin r, α.ofLp (u t)) • tensor2 Φ₀ α) =
            embedState (L.eRound r hr) (bgTuple r u)
              ((∏ t : Fin r, α.ofLp (u t)) •
                (stepLoc (tensor2 Φ₀ (ket fun _ : Fin L.W_aux ↦ false)) - tensor2 Φ₀ α)) := by
        rw [hstep_emb, ← map_sub, map_smul, ← smul_sub]
      simp_rw [hterm]
      rw [norm_sum_embedState_sq _ hdisj]
      simp_rw [norm_smul, mul_pow, ← Finset.sum_mul, hprod_sum r, one_mul]
      exact (sq_le_sq₀ (norm_nonneg _) hη).mpr hloc
    exact (sq_le_sq₀ (norm_nonneg _) hη).mp hsq
  have hdist : ∀ r ≤ L.T, ‖L.stepState testLocalGs bg₀ Φ₀ r - honestRef r‖ ≤ (r : ℝ) * η := by
    intro r hr; induction r with
    | zero => rw [href0, sub_self, norm_zero]; simp
    | succ r ih =>
      have hrT : r < L.T := by omega
      rw [L.stepState_succ testLocalGs bg₀ Φ₀ hrT]
      have hcon (v : Qubits L.W_tot) : ‖L.stepOp testLocalGs r hrT v‖ ≤ ‖v‖ := by
        change ‖projOutcomes (fun y : Fin L.W_tot → Bool ↦
            y ⟨L.auxBase + r * L.W_aux + L.okOff, L.aux_lt hrT hok⟩ = true)
            (L.roundU testLocalGs r v)‖ ≤ ‖v‖
        have hsq : ‖projOutcomes (fun y : Fin L.W_tot → Bool ↦
              y ⟨L.auxBase + r * L.W_aux + L.okOff, L.aux_lt hrT hok⟩ = true)
              (L.roundU testLocalGs r v)‖ ^ 2 ≤
            ‖L.roundU testLocalGs r v‖ ^ 2 := by
          rw [norm_projOutcomes_sq, ← measureProb_univ (L.roundU testLocalGs r v)]
          exact measureProb_le_measureProb_univ _ _
        exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).trans_eq
          (LinearIsometryEquiv.norm_map _ _)
      calc
        ‖L.stepOp testLocalGs r hrT (L.stepState testLocalGs bg₀ Φ₀ r) - honestRef (r + 1)‖
          = ‖L.stepOp testLocalGs r hrT (L.stepState testLocalGs bg₀ Φ₀ r - honestRef r) +
              (L.stepOp testLocalGs r hrT (honestRef r) - honestRef (r + 1))‖ := by
            rw [map_sub, sub_add_sub_cancel]
        _ ≤ ‖L.stepOp testLocalGs r hrT (L.stepState testLocalGs bg₀ Φ₀ r - honestRef r)‖ +
              ‖L.stepOp testLocalGs r hrT (honestRef r) - honestRef (r + 1)‖ := norm_add_le _ _
        _ ≤ ‖L.stepState testLocalGs bg₀ Φ₀ r - honestRef r‖ + η :=
            add_le_add (hcon _) (hstep_ref r hrT)
        _ ≤ (r : ℝ) * η + η := add_le_add (ih hrT.le) le_rfl
        _ = ((r + 1 : ℕ) : ℝ) * η := by push_cast; ring
  have hterm_ge (r : Fin L.T) :
      1 - 2 * (L.T : ℝ) * η ≤ ‖L.stepState testLocalGs bg₀ Φ₀ r.val‖ ^ 2 := by
    set d := ‖L.stepState testLocalGs bg₀ Φ₀ r.val - honestRef r.val‖
    have hd_le : d ≤ (L.T : ℝ) * η :=
      (hdist r.val r.2.le).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast r.2.le) hη)
    have htri : 1 - d ≤ ‖L.stepState testLocalGs bg₀ Φ₀ r.val‖ := by
      have h1' : ‖honestRef r.val‖ ≤ ‖L.stepState testLocalGs bg₀ Φ₀ r.val‖ + d := by
        calc
          ‖honestRef r.val‖ =
              ‖L.stepState testLocalGs bg₀ Φ₀ r.val -
                (L.stepState testLocalGs bg₀ Φ₀ r.val - honestRef r.val)‖ := by
            rw [sub_sub_cancel]
          _ ≤ ‖L.stepState testLocalGs bg₀ Φ₀ r.val‖ + d := norm_sub_le _ _
      rw [href_norm r.val r.2.le] at h1'; linarith
    have hsq_ge : 1 - 2 * d ≤ ‖L.stepState testLocalGs bg₀ Φ₀ r.val‖ ^ 2 := by
      by_cases hd1 : d ≤ 1
      · nlinarith [sq_nonneg d]
      · nlinarith [sq_nonneg ‖L.stepState testLocalGs bg₀ Φ₀ r.val‖]
    linarith
  rw [hV_norm]
  calc
    1 - 2 * (L.T : ℝ) * η
      = (L.T : ℝ)⁻¹ * ∑ _r : Fin L.T, (1 - 2 * (L.T : ℝ) * η) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hT_ne : (L.T : ℝ) ≠ 0 := by have := L.T_pos; positivity
        field_simp [hT_ne]
    _ ≤ (L.T : ℝ)⁻¹ * ∑ r : Fin L.T, ‖L.stepState testLocalGs bg₀ Φ₀ r.val‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ hterm_ge r) (by positivity)

/-- Lift a local `(W_H + W_aux)`-qubit per-round soundness bound on `Φ : Qubits L.W_H` directly to
arbitrary `Ψ : Qubits L.W_tot` supported on zeroed `aux_r`, matching the hypothesis of
`Stage1Layout.eval_codes_telescope`. -/
theorem lift_local_step_bound {testLocalGs : List GateCode}
    (htest : ∀ g ∈ testLocalGs, WellFormed (L.W_H + L.W_aux) g)
    {ι : Type*} [Fintype ι] (M : ι → Qubits L.W_H →ₗ[ℂ] Qubits L.W_H)
    (M_tot : ι → Qubits L.W_tot →ₗ[ℂ] Qubits L.W_tot)
    (hM : ∀ c bg Φ, M_tot c (embedState L.eH bg Φ) = embedState L.eH bg (M c Φ))
    (C : ℝ)
    (hloc : ∀ Φ : Qubits L.W_H,
      ∑ c : ι, ‖M c Φ - Φ‖ ^ 2 ≤
        C * (‖Φ‖ ^ 2 -
          ‖projOutcomes (fun y : Fin (L.W_H + L.W_aux) → Bool ↦
              y ⟨L.W_H + L.okOff, by have := L.hok; omega⟩ = true)
            (Circuit.eval (Circuit.ofCodes (L.W_H + L.W_aux) testLocalGs)
              (tensor2 Φ (ket fun _ : Fin L.W_aux ↦ false)))‖ ^ 2)) :
    ∀ (r : ℕ) (hr : r < L.T) (Ψ : Qubits L.W_tot),
      (∀ y : Fin L.W_tot → Bool, Ψ.ofLp y ≠ 0 →
        ∀ j : Fin L.W_aux, y ⟨L.auxBase + r * L.W_aux + j.val, L.aux_lt hr j.2⟩ = false) →
      ∑ c : ι, ‖M_tot c Ψ - Ψ‖ ^ 2 ≤ C * (‖Ψ‖ ^ 2 - ‖L.stepOp testLocalGs r hr Ψ‖ ^ 2) := by
  classical
  intro r hr Ψ hΨ_supp
  have hha := L.hBase_le_auxBase; have hok := L.hok
  let stepLoc : Qubits (L.W_H + L.W_aux) →ₗ[ℂ] Qubits (L.W_H + L.W_aux) :=
    projOutcomes (fun y : Fin (L.W_H + L.W_aux) → Bool ↦
        y ⟨L.W_H + L.okOff, by omega⟩ = true) ∘ₗ
      (Circuit.eval (Circuit.ofCodes (L.W_H + L.W_aux) testLocalGs)).toLinearMap
  have hstep_emb (bg : Fin L.W_tot → Bool) (v : Qubits (L.W_H + L.W_aux)) :
      L.stepOp testLocalGs r hr (embedState (L.eRound r hr) bg v) =
        embedState (L.eRound r hr) bg (stepLoc v) := by
    rw [stepOp_apply, L.roundU_apply_embedState htest hr]
    have hloc_ap : ∀ w, stepLoc w = projOutcomes (fun y : Fin (L.W_H + L.W_aux) → Bool ↦
        y ⟨L.W_H + L.okOff, by omega⟩ = true)
        (Circuit.eval (Circuit.ofCodes (L.W_H + L.W_aux) testLocalGs) w) := fun _ ↦ rfl
    rw [hloc_ap]; ext y; simp only [projOutcomes_apply, embedState_apply]
    by_cases ha : AgreeOff (L.eRound r hr) y bg
    · have heq : (⟨L.auxBase + r * L.W_aux + L.okOff, L.aux_lt hr hok⟩ : Fin L.W_tot) =
          L.eRound r hr ⟨L.W_H + L.okOff, by omega⟩ :=
        Fin.ext (by rw [L.eRound_apply_val_of_ge hr (by dsimp; omega)]; dsimp; omega)
      rw [heq]
      change (if (y ∘ L.eRound r hr) ⟨L.W_H + L.okOff, _⟩ = true then _ else _) = _
      split_ifs <;> simp
    · simp [ha]
  let Env :=
    { bg : Fin L.W_tot → Bool // ∀ i : Fin (L.W_H + L.W_aux), bg (L.eRound r hr i) = false }
  have hdisj : ∀ {e₁ e₂ : Env}, e₁ ≠ e₂ →
      ∃ q : Fin L.W_tot, (∀ i : Fin (L.W_H + L.W_aux), L.eRound r hr i ≠ q) ∧ e₁.1 q ≠ e₂.1 q := by
    intro e₁ e₂ hne
    have hne1 : e₁.1 ≠ e₂.1 := fun h ↦ hne (Subtype.ext h)
    have hex : ∃ q, e₁.1 q ≠ e₂.1 q := by
      by_contra hall; push Not at hall; exact hne1 (funext hall)
    obtain ⟨q, hq⟩ := hex
    refine ⟨q, fun i hi ↦ ?_, hq⟩
    subst hi; exact hq ((e₁.2 i).trans (e₂.2 i).symm)
  have hemb_eq (e : Env) (u : Qubits L.W_H) :
      embedState (L.eRound r hr) e.1 (tensor2 u (ket fun _ : Fin L.W_aux ↦ false)) =
        embedState L.eH e.1 u := by
    rw [tensor2_ket_zero]; ext z; simp only [embedState_apply]
    have hiff : AgreeOff L.eH z e.1 ↔
        AgreeOff (L.eRound r hr) z e.1 ∧
          AgreeOff (blockEmb 0 (by omega : 0 + L.W_H ≤ L.W_H + L.W_aux)) (z ∘ L.eRound r hr)
            (fun _ ↦ false) := by
      constructor
      · intro ha
        refine ⟨fun q hq ↦ ha q fun i hi ↦ hq ⟨i.val, by omega⟩ (Fin.ext (by
          have hval := congrArg Fin.val hi
          rw [eH_apply_val] at hval; rw [L.eRound_apply_val_of_lt hr i.2]; dsimp; omega)),
          fun i hi ↦ ?_⟩
        have hge : L.W_H ≤ i.val := by
          by_contra hlt; push Not at hlt; exact hi ⟨i.val, hlt⟩ (Fin.ext (by simp))
        change z (L.eRound r hr i) = false
        have hnotH : ∀ j : Fin L.W_H, L.eH j ≠ L.eRound r hr i := fun j hj ↦ by
          have hval := congrArg Fin.val hj
          rw [eH_apply_val, L.eRound_apply_val_of_ge hr hge] at hval
          have := j.2; omega
        rw [ha _ hnotH, e.2 i]
      · rintro ⟨ha1, ha2⟩ q hq
        by_cases hqa : L.auxBase + r * L.W_aux ≤ q.val ∧ q.val < L.auxBase + r * L.W_aux + L.W_aux
        · have heq : q = L.eRound r hr ⟨L.W_H + (q.val - (L.auxBase + r * L.W_aux)), by omega⟩ :=
            Fin.ext (by rw [L.eRound_apply_val_of_ge hr (by dsimp; omega)]; dsimp; omega)
          rw [heq, e.2]
          exact ha2 ⟨L.W_H + (q.val - (L.auxBase + r * L.W_aux)), by omega⟩ fun j hj ↦ by
            have := j.2; have := congrArg Fin.val hj; simp at this; omega
        · exact ha1 q fun i hi ↦ by
            have hval := congrArg Fin.val hi
            by_cases hiH : i.val < L.W_H
            · rw [L.eRound_apply_val_of_lt hr hiH] at hval
              exact hq ⟨i.val, hiH⟩ (Fin.ext (by rw [eH_apply_val]; dsimp; omega))
            · rw [L.eRound_apply_val_of_ge hr (not_lt.mp hiH)] at hval
              have := i.2; omega
    by_cases h1' : AgreeOff L.eH z e.1
    · obtain ⟨h2', h3'⟩ := hiff.mp h1'
      simp only [h1', h2', h3', ↓reduceIte]
      exact congrArg u.ofLp (funext fun i ↦ congrArg z (Fin.ext (by
        rw [eH_apply_val, L.eRound_apply_val_of_lt hr i.2]; simp)))
    · rw [ite_eq_right h1']
      by_cases h2' : AgreeOff (L.eRound r hr) z e.1
      · have h3' : ¬ AgreeOff (blockEmb 0 (by omega : 0 + L.W_H ≤ L.W_H + L.W_aux))
            (z ∘ L.eRound r hr) (fun _ ↦ false) := fun h3' ↦ h1' (hiff.mpr ⟨h2', h3'⟩)
        simp [h2', h3']
      · simp [h2']
  let Φ_e (e : Env) : Qubits L.W_H := WithLp.toLp 2 fun zH ↦ Ψ.ofLp (glue L.eH zH e.1)
  have hΨ_eq : Ψ = ∑ e : Env, embedState (L.eRound r hr) e.1
      (tensor2 (Φ_e e) (ket fun _ : Fin L.W_aux ↦ false)) := by
    ext y
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    let e₀ : Env :=
      ⟨fun q ↦ if ∃ i : Fin (L.W_H + L.W_aux), L.eRound r hr i = q then false else y q,
       fun i ↦ ite_eq_left ⟨i, rfl⟩⟩
    have ha₀ : AgreeOff (L.eRound r hr) y e₀.1 := fun q hq ↦ by
      dsimp only [e₀]; rw [ite_eq_right (by push Not; exact hq)]
    rw [Finset.sum_eq_single e₀ (fun e _ hne ↦ by
      rw [embedState_apply]
      have hna : ¬ AgreeOff (L.eRound r hr) y e.1 := fun ha ↦ by
        obtain ⟨q, hq_off, hq_ne⟩ := hdisj hne
        exact hq_ne ((ha q hq_off).symm.trans (ha₀ q hq_off))
      simp [hna]) (by simp)]
    rw [hemb_eq e₀, embedState_apply]
    by_cases haux0 : ∀ j : Fin L.W_aux,
        y ⟨L.auxBase + r * L.W_aux + j.val, L.aux_lt hr j.2⟩ = false
    · have hagrH : AgreeOff L.eH y e₀.1 := fun q hq ↦ by
        dsimp only [e₀]
        by_cases hex : ∃ i : Fin (L.W_H + L.W_aux), L.eRound r hr i = q
        · obtain ⟨i, rfl⟩ := hex
          rw [ite_eq_left ⟨i, rfl⟩]
          have hge : L.W_H ≤ i.val := by
            by_contra hlt; push Not at hlt
            exact hq ⟨i.val, hlt⟩ (Fin.ext (by rw [eH_apply_val, L.eRound_apply_val_of_lt hr hlt]))
          have hqeq : L.eRound r hr i =
              ⟨L.auxBase + r * L.W_aux + (i.val - L.W_H), L.aux_lt hr (by omega)⟩ :=
            Fin.ext (L.eRound_apply_val_of_ge hr hge)
          rw [hqeq]; exact haux0 ⟨i.val - L.W_H, by omega⟩
        · rw [ite_eq_right hex]
      rw [ite_eq_left hagrH]
      dsimp only [Φ_e]; rw [WithLp.ofLp_toLp]
      exact congrArg Ψ.ofLp (funext fun q ↦ by
        by_cases hq : ∃ j : Fin L.W_H, L.eH j = q
        · obtain ⟨j, rfl⟩ := hq; rw [glue_apply_emb]; rfl
        · push Not at hq; rw [glue_of_not L.eH _ _ hq, ← hagrH q hq])
    · push Not at haux0
      obtain ⟨j, hj⟩ := haux0
      have hΨ0 : Ψ.ofLp y = 0 := by by_contra hnz; exact hj (hΨ_supp y hnz j)
      have hna : ¬ AgreeOff L.eH y e₀.1 := fun ha ↦ by
        have hnotH : ∀ i : Fin L.W_H, L.eH i ≠
            ⟨L.auxBase + r * L.W_aux + j.val, L.aux_lt hr j.2⟩ := fun i hi ↦ by
          have := i.2; have hval := congrArg Fin.val hi
          rw [eH_apply_val] at hval; dsimp at hval; omega
        have heq := ha _ hnotH
        have hex : ∃ i : Fin (L.W_H + L.W_aux), L.eRound r hr i =
            ⟨L.auxBase + r * L.W_aux + j.val, L.aux_lt hr j.2⟩ :=
          ⟨⟨L.W_H + j.val, by omega⟩,
            Fin.ext (by rw [L.eRound_apply_val_of_ge hr (by dsimp; omega)]; dsimp; omega)⟩
        dsimp only [e₀] at heq; rw [ite_eq_left hex] at heq; exact hj heq
      rw [hΨ0, ite_eq_right hna]
  have hnorm_Ψ : ‖Ψ‖ ^ 2 = ∑ e : Env, ‖Φ_e e‖ ^ 2 := by
    conv_lhs => rw [hΨ_eq]
    rw [norm_sum_embedState_sq _ hdisj]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [tensor2_ket_zero, LinearIsometry.norm_map]
  have hnorm_step : ‖L.stepOp testLocalGs r hr Ψ‖ ^ 2 =
      ∑ e : Env, ‖stepLoc (tensor2 (Φ_e e) (ket fun _ : Fin L.W_aux ↦ false))‖ ^ 2 := by
    conv_lhs => rw [hΨ_eq, map_sum]
    simp_rw [hstep_emb]
    exact norm_sum_embedState_sq _ hdisj _
  have hnorm_M (c : ι) : ‖M_tot c Ψ - Ψ‖ ^ 2 = ∑ e : Env, ‖M c (Φ_e e) - Φ_e e‖ ^ 2 := by
    have hdiff : M_tot c Ψ - Ψ = ∑ e : Env, embedState (L.eRound r hr) e.1
        (tensor2 (M c (Φ_e e) - Φ_e e) (ket fun _ : Fin L.W_aux ↦ false)) := by
      conv_lhs => rw [hΨ_eq, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [hemb_eq e, hemb_eq e, hM c, ← map_sub]
    rw [hdiff, norm_sum_embedState_sq _ hdisj]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [tensor2_ket_zero, LinearIsometry.norm_map]
  simp_rw [hnorm_M]
  rw [Finset.sum_comm, hnorm_Ψ, hnorm_step, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun e _ ↦ hloc (Φ_e e)

end Stage1Layout

end Papers.arxiv_2403_09994
