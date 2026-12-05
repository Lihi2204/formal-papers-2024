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

public import Papers.arxiv_2403_09994.Stage1Test

import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits

/-!
# Branch Decomposition of the Fredkin Random-Stopping Stage-1 Circuit

Establishes the exact branch factorization of `Stage1Layout.codes` over the random stopping time
`tBits : Fin L.L_T → Bool`, showing that on each branch `t* = ofBits tBits` the projected
post-Stage-1
state equals an `H`-disjoint unitary `branchExtCodes tBits` applied to the active-step state
`stepState testLocalGs bg₀ Φ₀ t*`, proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2403_09994

open Cslib Cslib.Quantum Cslib.Quantum.GateCode Finset
open PaperLib PaperLib.Computability.Quantum
open _root_.Turing.MultiTapeTM (ofBits)

namespace Stage1Layout

variable (L : Stage1Layout)

/-- Support invariant of `stepState`: every wire `≥ dummyBase` outside `aux_{< r}` is `false`. -/
theorem stepState_supp (testLocalGs : List GateCode)
    (htest : ∀ g ∈ testLocalGs, WellFormed (L.W_H + L.W_aux) g)
    (bg₀ : Fin L.W_tot → Bool)
    (hbg₀ : ∀ w : Fin L.W_tot, L.dummyBase ≤ w.val → bg₀ w = false)
    (Φ₀ : Qubits L.W_H) :
    ∀ r ≤ L.T, ∀ y : Fin L.W_tot → Bool, (L.stepState testLocalGs bg₀ Φ₀ r).ofLp y ≠ 0 →
      ∀ w : Fin L.W_tot, L.dummyBase ≤ w.val →
        (w.val < L.auxBase ∨ L.auxBase + r * L.W_aux ≤ w.val) → y w = false := by
  have h1 := L.h1; have h2 := L.h2; have h3 := L.h3; have h4 := L.h4
  intro r hr; induction r with
  | zero =>
    intro y hy w hw _
    rw [stepState_zero, embedState_apply] at hy
    have ha : AgreeOff L.eH y bg₀ := by by_contra h; exact hy (by simp [h])
    rw [ha w fun i hi ↦ by have := i.2; have := congrArg Fin.val hi; simp at this; omega]
    exact hbg₀ w hw
  | succ r ih =>
    have hrT : r < L.T := by omega
    intro y hy w hw hnot_aux
    rw [L.stepState_succ testLocalGs bg₀ Φ₀ hrT] at hy
    have hproj_nz : (L.roundU testLocalGs r (L.stepState testLocalGs bg₀ Φ₀ r)).ofLp y ≠ 0 := by
      rw [stepOp_apply, projOutcomes_apply] at hy
      split_ifs at hy with hp
      · exact hy
      · exact absurd rfl hy
    refine support_eval_ofCodes_of_invariant (L.wellFormed_round testLocalGs htest hrT)
      (P := fun z : Fin L.W_tot → Bool ↦ z w = false)
      (fun g hg z b ht ↦ by
        obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
        have hwf₀ := htest g₀ hg₀
        have htg : target g₀ < L.W_H + L.W_aux := by
          rcases g₀ with ⟨_ | _, t, cs⟩
          · exact hwf₀.2.2 t (List.mem_cons_self ..)
          · exact hwf₀.1
        have hne : w ≠ ⟨target (relabelGate (roundMap L.hBase L.auxBase L.W_H L.W_aux r) g₀),
            ht⟩ := by
          intro h; have hval := congrArg Fin.val h
          dsimp only at hval; rw [relabelGate_target] at hval
          by_cases hlt : target g₀ < L.W_H
          · rw [roundMap_of_lt hlt] at hval; omega
          · rw [roundMap_of_ge (not_lt.mp hlt)] at hval
            have hstep : r * L.W_aux + (target g₀ - L.W_H) < (r + 1) * L.W_aux := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            omega
        rw [Function.update_of_ne hne])
      (fun z hz ↦ ih (by omega) z hz w hw (by
        rcases hnot_aux with hlt | hge
        · exact Or.inl hlt
        · refine Or.inr ?_
          have : r * L.W_aux ≤ (r + 1) * L.W_aux := Nat.mul_le_mul_right L.W_aux (Nat.le_succ r)
          omega))
      y hproj_nz

/-- Active round (`inact_r = false`): Fredkin blocks vanish and `passOrCodes` reduces to CNOT. -/
theorem eval_roundCodes_false (testLocalGs : List GateCode)
    (htest : ∀ g ∈ testLocalGs, WellFormed (L.W_H + L.W_aux) g)
    {r : ℕ} (hr : r < L.T) (Ψ : Qubits L.W_tot)
    (hsupp : ∀ z, Ψ.ofLp z ≠ 0 → z ⟨L.inactBase + r, by
      have := L.inactBase_le_W_tot; omega⟩ = false) :
    Circuit.eval (Circuit.ofCodes L.W_tot (L.roundCodes testLocalGs r)) Ψ =
      Circuit.eval (Circuit.ofCodes L.W_tot (L.activeCodes testLocalGs r)) Ψ := by
  have h1 := L.h1; have h2 := L.h2; have h3 := L.h3; have h4 := L.h4
  have h5 := L.h5; have h6 := L.h6; have h7 := L.h7; have h8 := L.h8
  have hha := L.hBase_le_auxBase; have hda := L.dummyBase_le_auxBase
  have haW := L.auxBase_lt_W_tot; have hiW := L.inactBase_le_W_tot
  have hpW := L.passBase_le_W_tot; have hap := L.aux_lt_passBase hr L.hok
  have hr' : r < 2 ^ L.L_T := hr
  have hfr_cl : IsClassical L.W_tot (fredkinBlockCodes (L.inactBase +
    r) L.hBase L.dummyBase L.W_H) :=
    isClassical_fredkinBlockCodes (by omega) (by omega) (by omega) (Or.inl h1)
      (Or.inr (by omega)) (Or.inr (by omega))
  have hpo_cl : IsClassical L.W_tot
      (passOrCodes (L.inactBase + r) (L.auxBase + r * L.W_aux + L.okOff) (L.passBase + r)) :=
    isClassical_passOrCodes (by omega) (L.aux_lt hr L.hok) (by omega)
      (by omega) (by omega) (by omega)
  have hcnot_cl : IsClassical L.W_tot [(false, L.passBase + r, [L.auxBase + r * L.W_aux +
    L.okOff])] := by
    simp only [IsClassical, List.mem_singleton, forall_eq]
    exact ⟨trivial, by simp, by simp; omega,
      by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
         exact ⟨by omega, L.aux_lt hr L.hok⟩⟩
  have hfr_id (u : Qubits L.W_tot)
      (hu : ∀ z, u.ofLp z ≠ 0 → z ⟨L.inactBase + r, by omega⟩ = false) :
      Circuit.eval (Circuit.ofCodes L.W_tot
        (fredkinBlockCodes (L.inactBase + r) L.hBase L.dummyBase L.W_H)) u = u := by
    rw [← sum_smul_ket u, map_sum]
    refine sum_congr rfl fun z _ ↦ ?_
    by_cases hzu : u.ofLp z = 0
    · simp [hzu]
    · rw [map_smul, Circuit.eval_ofCodes_ket hfr_cl]
      congr 2; refine funext_readBit fun p ↦ ?_
      rw [readBit_classicalRun_fredkinBlockCodes (by omega) (by omega) (Or.inl h1)
        (Or.inr (by omega)) (Or.inr (by omega)), readBit_of_lt _ (by omega), hu z hzu]; rfl
  have hpo_eq (u : Qubits L.W_tot)
      (hu : ∀ z, u.ofLp z ≠ 0 → z ⟨L.inactBase + r, by omega⟩ = false) :
      Circuit.eval (Circuit.ofCodes L.W_tot
          (passOrCodes (L.inactBase + r) (L.auxBase + r * L.W_aux + L.okOff) (L.passBase + r))) u =
        Circuit.eval (Circuit.ofCodes L.W_tot
          [(false, L.passBase + r, [L.auxBase + r * L.W_aux + L.okOff])]) u := by
    rw [← sum_smul_ket u, map_sum, map_sum]
    refine sum_congr rfl fun z _ ↦ ?_
    by_cases hzu : u.ofLp z = 0
    · simp [hzu]
    · rw [map_smul, map_smul, Circuit.eval_ofCodes_ket hpo_cl, Circuit.eval_ofCodes_ket hcnot_cl]
      congr 2; refine funext_readBit fun p ↦ ?_
      have hzr : readBit z (L.inactBase + r) = false := by
        rw [readBit_of_lt _ (by omega)]; exact hu z hzu
      rw [readBit_classicalRun_passOrCodes (by omega) (L.aux_lt hr L.hok) (by omega)
        (by omega) (by omega) (by omega), classicalRun_cons, classicalRun_nil,
        readBit_classicalStep, hzr]
      simp only [target_mk, controls_mk, List.all_cons, List.all_nil, Bool.and_true,
        Bool.false_or, show L.passBase + r < L.W_tot by omega, and_true]
      by_cases hp : p = L.passBase + r
      · subst hp; rw [readBit_of_lt _ (by omega)]; simp
      · simp [hp]
  have hmid_supp : ∀ z, (L.roundU testLocalGs r Ψ).ofLp z ≠ 0 →
      z ⟨L.inactBase + r, by omega⟩ = false :=
    support_eval_ofCodes_of_invariant (L.wellFormed_round testLocalGs htest hr)
      (fun g hg z b ht ↦ by
        obtain ⟨g₀, -, rfl⟩ := List.mem_map.mp hg
        have hne : (⟨L.inactBase + r, by omega⟩ : Fin L.W_tot) ≠
            ⟨target (relabelGate (roundMap L.hBase L.auxBase L.W_H L.W_aux r) g₀), ht⟩ := by
          intro h; have hval := congrArg Fin.val h
          dsimp only at hval; rw [relabelGate_target] at hval
          by_cases hlt : target g₀ < L.W_H
          · rw [roundMap_of_lt hlt] at hval; omega
          · rw [roundMap_of_ge (not_lt.mp hlt)] at hval; omega
        rw [Function.update_of_ne hne]) hsupp
  rw [L.eval_roundCodes_eq, L.eval_activeCodes_eq, Circuit.ofCodes_append, Circuit.ofCodes_append,
    Quantum.Circuit.eval_append, Quantum.Circuit.eval_append, hfr_id Ψ hsupp]
  change Circuit.eval _ (Circuit.eval _ (L.roundU testLocalGs r Ψ)) = _
  rw [hfr_id _ hmid_supp, hpo_eq _ hmid_supp]

/-- Stopped round (`inact_r = true`): Fredkin conjugation redirects `testLocalGs` onto `H_dummy`
and `passOrCodes` sets `pass_r` unconditionally. -/
theorem eval_roundCodes_true (testLocalGs : List GateCode)
    (htest : ∀ g ∈ testLocalGs, WellFormed (L.W_H + L.W_aux) g)
    {r : ℕ} (hr : r < L.T) (Ψ : Qubits L.W_tot)
    (hsupp : ∀ z, Ψ.ofLp z ≠ 0 → z ⟨L.inactBase + r, by
      have := L.inactBase_le_W_tot; omega⟩ = true) :
    Circuit.eval (Circuit.ofCodes L.W_tot (L.roundCodes testLocalGs r)) Ψ =
      Circuit.eval (Circuit.ofCodes L.W_tot (L.dummyCodes testLocalGs r)) Ψ := by
  have h1 := L.h1; have h2 := L.h2; have h3 := L.h3; have h4 := L.h4
  have h5 := L.h5; have h6 := L.h6; have h7 := L.h7; have h8 := L.h8
  have hha := L.hBase_le_auxBase; have hda := L.dummyBase_le_auxBase
  have hdW := L.dummyBase_le_W_tot; have haW := L.auxBase_lt_W_tot
  have hiW := L.inactBase_le_W_tot; have hpW := L.passBase_le_W_tot
  have hap := L.aux_lt_passBase hr L.hok
  have hr' : r < 2 ^ L.L_T := hr
  have hfr_cl : IsClassical L.W_tot (fredkinBlockCodes (L.inactBase +
    r) L.hBase L.dummyBase L.W_H) :=
    isClassical_fredkinBlockCodes (by omega) (by omega) (by omega) (Or.inl h1)
      (Or.inr (by omega)) (Or.inr (by omega))
  have hpo_cl : IsClassical L.W_tot
      (passOrCodes (L.inactBase + r) (L.auxBase + r * L.W_aux + L.okOff) (L.passBase + r)) :=
    isClassical_passOrCodes (by omega) (L.aux_lt hr L.hok) (by omega)
      (by omega) (by omega) (by omega)
  have hnot_cl : IsClassical L.W_tot [(false, L.passBase + r, [])] := by
    simp only [IsClassical, List.mem_singleton, forall_eq]
    exact ⟨trivial, by simp, by simp, by simp; omega⟩
  let swapHD (z : Fin L.W_tot → Bool) : Fin L.W_tot → Bool := fun q ↦
    if h1q : L.hBase ≤ q.val ∧ q.val < L.hBase + L.W_H then
      z ⟨L.dummyBase + (q.val - L.hBase), by omega⟩
    else if h2q : L.dummyBase ≤ q.val ∧ q.val < L.dummyBase + L.W_H then
      z ⟨L.hBase + (q.val - L.dummyBase), by omega⟩
    else z q
  have hswap_invol (z : Fin L.W_tot → Bool) : swapHD (swapHD z) = z := by
    funext q; dsimp only [swapHD]
    by_cases ha : L.hBase ≤ q.val ∧ q.val < L.hBase + L.W_H
    · rw [dite_eq_left ha, dite_eq_right (by omega), dite_eq_left (by omega)]
      congr 1; exact Fin.ext (by dsimp; omega)
    · by_cases hb : L.dummyBase ≤ q.val ∧ q.val < L.dummyBase + L.W_H
      · rw [dite_eq_right ha, dite_eq_left hb, dite_eq_left (by omega)]
        congr 1; exact Fin.ext (by dsimp; omega)
      · rw [dite_eq_right ha, dite_eq_right hb, dite_eq_right ha, dite_eq_right hb]
  have hfr_swap (z : Fin L.W_tot → Bool) (hz : z ⟨L.inactBase + r, by omega⟩ = true) :
      classicalRun (fredkinBlockCodes (L.inactBase + r) L.hBase L.dummyBase L.W_H) z =
        swapHD z := by
    refine funext_readBit fun p ↦ ?_
    rw [readBit_classicalRun_fredkinBlockCodes (by omega) (by omega) (Or.inl h1)
      (Or.inr (by omega)) (Or.inr (by omega)), readBit_of_lt _ (by omega), hz, ite_eq_left rfl]
    by_cases hp : p < L.W_tot
    · rw [readBit_of_lt (swapHD z) hp]; dsimp only [swapHD]
      split_ifs <;> rw [readBit_of_lt _ (by omega)]
    · rw [readBit_of_le _ (not_lt.mp hp), ite_eq_right (by omega), ite_eq_right (by omega),
        readBit_of_le _ (not_lt.mp hp)]
  have hconj_ket (z : Fin L.W_tot → Bool) (hz : z ⟨L.inactBase + r, by omega⟩ = true) :
      Circuit.eval (Circuit.ofCodes L.W_tot
          (fredkinBlockCodes (L.inactBase + r) L.hBase L.dummyBase L.W_H ++
            testLocalGs.map (relabelGate (roundMap L.hBase L.auxBase L.W_H L.W_aux r)) ++
            fredkinBlockCodes (L.inactBase + r) L.hBase L.dummyBase L.W_H)) (ket z) =
        Circuit.eval (Circuit.ofCodes L.W_tot (testLocalGs.map (relabelGate (L.dummyMap r))))
          (ket z) := by
    have hofR : Circuit.ofCodes L.W_tot
          (testLocalGs.map (relabelGate (roundMap L.hBase L.auxBase L.W_H L.W_aux r))) =
        (Circuit.ofCodes (L.W_H + L.W_aux) testLocalGs).mapWires (L.eRound r hr) :=
      ofCodes_map_relabelGate (L.eRound r hr) (fun _ ↦ rfl) htest
    have hofD : Circuit.ofCodes L.W_tot (testLocalGs.map (relabelGate (L.dummyMap r))) =
        (Circuit.ofCodes (L.W_H + L.W_aux) testLocalGs).mapWires (L.eDummyRound r hr) :=
      ofCodes_map_relabelGate (L.eDummyRound r hr) (fun _ ↦ rfl) htest
    have hswap_glue (u : Fin (L.W_H + L.W_aux) → Bool) :
        swapHD (glue (L.eDummyRound r hr) u z) = glue (L.eRound r hr) u (swapHD z) := by
      funext q; dsimp only [swapHD]
      by_cases ha : L.hBase ≤ q.val ∧ q.val < L.hBase + L.W_H
      · rw [dite_eq_left ha]
        have h1' : (⟨L.dummyBase + (q.val - L.hBase), by omega⟩ : Fin L.W_tot) =
            L.eDummyRound r hr ⟨q.val - L.hBase, by omega⟩ :=
          Fin.ext (by rw [L.eDummyRound_apply_val_of_lt hr (by dsimp; omega)])
        have h2' : q = L.eRound r hr ⟨q.val - L.hBase, by omega⟩ :=
          Fin.ext (by rw [L.eRound_apply_val_of_lt hr (by dsimp; omega)]; dsimp; omega)
        rw [h1', glue_apply_emb]; conv_rhs => rw [h2', glue_apply_emb]
      · by_cases hb : L.dummyBase ≤ q.val ∧ q.val < L.dummyBase + L.W_H
        · rw [dite_eq_right ha, dite_eq_left hb]
          have hnot1 : ∀ i, L.eDummyRound r hr i ≠ ⟨L.hBase + (q.val - L.dummyBase), by omega⟩ := by
            intro i hi; have hval := congrArg Fin.val hi
            by_cases hiH : i.val < L.W_H
            · rw [L.eDummyRound_apply_val_of_lt hr hiH] at hval; dsimp at hval; omega
            · rw [L.eDummyRound_apply_val_of_ge hr (not_lt.mp hiH)] at hval; dsimp at hval; omega
          have hnot2 : ∀ i, L.eRound r hr i ≠ q := by
            intro i hi; have hval := congrArg Fin.val hi
            by_cases hiH : i.val < L.W_H
            · rw [L.eRound_apply_val_of_lt hr hiH] at hval; omega
            · rw [L.eRound_apply_val_of_ge hr (not_lt.mp hiH)] at hval; omega
          rw [glue_of_not _ _ _ hnot1, glue_of_not _ _ _ hnot2, dite_eq_right ha, dite_eq_left hb]
        · rw [dite_eq_right ha, dite_eq_right hb]
          by_cases hc : L.auxBase + r * L.W_aux ≤ q.val ∧ q.val < L.auxBase + r * L.W_aux + L.W_aux
          · have h1' : q = L.eDummyRound r hr ⟨L.W_H + (q.val - (L.auxBase + r * L.W_aux)),
                by omega⟩ :=
              Fin.ext (by rw [L.eDummyRound_apply_val_of_ge hr (by dsimp; omega)]; dsimp; omega)
            have h2' : q = L.eRound r hr ⟨L.W_H + (q.val - (L.auxBase + r * L.W_aux)),
                by omega⟩ :=
              Fin.ext (by rw [L.eRound_apply_val_of_ge hr (by dsimp; omega)]; dsimp; omega)
            conv_lhs => rw [h1', glue_apply_emb]
            conv_rhs => rw [h2', glue_apply_emb]
          · have hnot1 : ∀ i, L.eDummyRound r hr i ≠ q := by
              intro i hi; have hval := congrArg Fin.val hi
              by_cases hiH : i.val < L.W_H
              · rw [L.eDummyRound_apply_val_of_lt hr hiH] at hval; omega
              · rw [L.eDummyRound_apply_val_of_ge hr (not_lt.mp hiH)] at hval; have := i.2; omega
            have hnot2 : ∀ i, L.eRound r hr i ≠ q := by
              intro i hi; have hval := congrArg Fin.val hi
              by_cases hiH : i.val < L.W_H
              · rw [L.eRound_apply_val_of_lt hr hiH] at hval; omega
              · rw [L.eRound_apply_val_of_ge hr (not_lt.mp hiH)] at hval; have := i.2; omega
            rw [glue_of_not _ _ _ hnot1, glue_of_not _ _ _ hnot2, dite_eq_right ha,
              dite_eq_right hb]
    have hkz : ket z = embedState (L.eDummyRound r hr) z (ket (z ∘ L.eDummyRound r hr)) := by
      rw [embedState_ket]; congr 1; funext q
      by_cases hq : ∃ i, L.eDummyRound r hr i = q
      · obtain ⟨i, rfl⟩ := hq; rw [glue_apply_emb]; rfl
      · push Not at hq; rw [glue_of_not _ _ _ hq]
    have hfr_emb (w : Qubits (L.W_H + L.W_aux)) :
        Circuit.eval (Circuit.ofCodes L.W_tot
            (fredkinBlockCodes (L.inactBase + r) L.hBase L.dummyBase L.W_H))
            (embedState (L.eRound r hr) (swapHD z) w) =
          embedState (L.eDummyRound r hr) z w := by
      rw [← sum_smul_ket w, map_sum, map_sum, map_sum]
      refine sum_congr rfl fun u _ ↦ ?_
      rw [map_smul, map_smul, map_smul, embedState_ket, embedState_ket,
        Circuit.eval_ofCodes_ket hfr_cl]
      congr 2
      have hin : glue (L.eRound r hr) u (swapHD z) ⟨L.inactBase + r, by omega⟩ = true := by
        rw [glue_of_not _ _ _ fun i hi ↦ by
          have hval := congrArg Fin.val hi
          by_cases hiH : i.val < L.W_H
          · rw [L.eRound_apply_val_of_lt hr hiH] at hval; dsimp at hval; omega
          · rw [L.eRound_apply_val_of_ge hr (not_lt.mp hiH)] at hval; dsimp at hval; omega]
        dsimp only [swapHD]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
        exact hz
      rw [hfr_swap _ hin, ← hswap_glue u, hswap_invol]
    rw [Circuit.ofCodes_append, Circuit.ofCodes_append, Quantum.Circuit.eval_append,
      Quantum.Circuit.eval_append, Circuit.eval_ofCodes_ket hfr_cl, hfr_swap z hz]
    have hket_sw : ket (swapHD z) =
        embedState (L.eRound r hr) (swapHD z) (ket (z ∘ L.eDummyRound r hr)) := by
      rw [embedState_ket, ← hswap_glue]; congr 2
      funext q; by_cases hq : ∃ i, L.eDummyRound r hr i = q
      · obtain ⟨i, rfl⟩ := hq; rw [glue_apply_emb]; rfl
      · push Not at hq; rw [glue_of_not _ _ _ hq]
    rw [hket_sw, hofR, Circuit.eval_mapWires_embedState, hfr_emb, hkz, hofD,
      Circuit.eval_mapWires_embedState]
  have hconj_all :
      Circuit.eval (Circuit.ofCodes L.W_tot
          (fredkinBlockCodes (L.inactBase + r) L.hBase L.dummyBase L.W_H ++
            testLocalGs.map (relabelGate (roundMap L.hBase L.auxBase L.W_H L.W_aux r)) ++
            fredkinBlockCodes (L.inactBase + r) L.hBase L.dummyBase L.W_H)) Ψ =
        Circuit.eval
          (Circuit.ofCodes L.W_tot (testLocalGs.map (relabelGate (L.dummyMap r)))) Ψ := by
    rw [← sum_smul_ket Ψ, map_sum, map_sum]
    refine sum_congr rfl fun z _ ↦ ?_
    by_cases h : Ψ.ofLp z = 0 <;> [simp [h]; rw [map_smul, map_smul, hconj_ket z (hsupp z h)]]
  have hmid_supp : ∀ z,
      (Circuit.eval (Circuit.ofCodes L.W_tot (testLocalGs.map (relabelGate (L.dummyMap r)))) Ψ).ofLp
          z ≠ 0 → z ⟨L.inactBase + r, by omega⟩ = true :=
    support_eval_ofCodes_of_invariant (L.wellFormed_dummy testLocalGs htest hr)
      (fun g hg z b ht ↦ by
        obtain ⟨g₀, -, rfl⟩ := List.mem_map.mp hg
        have hne : (⟨L.inactBase + r, by omega⟩ : Fin L.W_tot) ≠
            ⟨target (relabelGate (L.dummyMap r) g₀), ht⟩ := by
          intro h; have hval := congrArg Fin.val h
          dsimp only at hval; rw [relabelGate_target] at hval
          by_cases hlt : target g₀ < L.W_H
          · rw [L.dummyMap_of_lt hlt] at hval; omega
          · rw [L.dummyMap_of_ge (not_lt.mp hlt)] at hval; omega
        rw [Function.update_of_ne hne]) hsupp
  have hpo_true (u : Qubits L.W_tot)
      (hu : ∀ z, u.ofLp z ≠ 0 → z ⟨L.inactBase + r, by omega⟩ = true) :
      Circuit.eval (Circuit.ofCodes L.W_tot
          (passOrCodes (L.inactBase + r) (L.auxBase + r * L.W_aux + L.okOff) (L.passBase + r))) u =
        Circuit.eval (Circuit.ofCodes L.W_tot [(false, L.passBase + r, [])]) u := by
    rw [← sum_smul_ket u, map_sum, map_sum]
    refine sum_congr rfl fun z _ ↦ ?_
    by_cases hzu : u.ofLp z = 0
    · simp [hzu]
    · rw [map_smul, map_smul, Circuit.eval_ofCodes_ket hpo_cl, Circuit.eval_ofCodes_ket hnot_cl]
      congr 2; refine funext_readBit fun p ↦ ?_
      have hzr : readBit z (L.inactBase + r) = true := by
        rw [readBit_of_lt _ (by omega)]; exact hu z hzu
      rw [readBit_classicalRun_passOrCodes (by omega) (L.aux_lt hr L.hok) (by omega)
        (by omega) (by omega) (by omega), classicalRun_cons, classicalRun_nil,
        readBit_classicalStep, hzr]
      simp only [target_mk, controls_mk, List.all_nil, Bool.true_or,
        show L.passBase + r < L.W_tot by omega, and_true]
      by_cases hp : p = L.passBase + r
      · subst hp; rw [readBit_of_lt _ (by omega)]; simp
      · simp [hp]
  rw [L.eval_roundCodes_eq, L.eval_dummyCodes_eq, hconj_all, hpo_true _ hmid_supp]

theorem tSupp_branchExtCodes (testLocalGs : List GateCode)
    (htest : ∀ g ∈ testLocalGs, WellFormed (L.W_H + L.W_aux) g)
    (tBits : Fin L.L_T → Bool) (u : Qubits L.W_tot)
    (hu : ∀ y, u.ofLp y ≠ 0 → ∀ i : Fin L.L_T, y ⟨L.tBase + i.val, by
      have := L.tBase_le_W_tot; have := i.2; omega⟩ = false) :
    ∀ y, (Circuit.eval (Circuit.ofCodes L.W_tot (L.branchExtCodes testLocalGs tBits)) u).ofLp y ≠
      0 →
      ∀ i : Fin L.L_T, y ⟨L.tBase + i.val, by
        have := L.tBase_le_W_tot; have := i.2; omega⟩ = tBits i := by
  have h2 := L.h2; have h3 := L.h3; have h4 := L.h4; have h5 := L.h5
  have h6 := L.h6; have h7 := L.h7; have h8 := L.h8
  have htW := L.tBase_le_W_tot; have hiW := L.inactBase_le_W_tot; have hpW := L.passBase_le_W_tot
  have hta := L.tBase_le_auxBase; have htp := L.tBase_le_passBase
  have hpa := L.passBase_le_advW; have hT_eq : L.T = 2 ^ L.L_T := rfl
  set tStar := ofBits (List.ofFn tBits)
  have htStar : tStar < L.T := by
    dsimp only [tStar]; rw [Turing.MultiTapeTM.ofBits_ofFn]
    exact (BitString.equivFin L.L_T tBits).2
  let preT := (List.range tStar).map fun r ↦
    ((false, L.passBase + r, [L.auxBase + r * L.W_aux + L.okOff]) : GateCode)
  let postT := xorInCodes L.inactBase (List.ofFn fun t : Fin L.T ↦ decide (tStar ≤ t.val)) ++
    (((List.range (L.T - tStar)).map (tStar + ·)).flatMap (L.dummyCodes testLocalGs)) ++
    andChainCodes L.passBase L.andBase L.advW L.T
  have hpreT_wf : ∀ g ∈ preT, WellFormed L.W_tot g := fun g hg ↦ by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg; have := List.mem_range.mp hr
    have hap := L.aux_lt_passBase (r := r) (by omega) L.hok
    exact ⟨by simp, by simp; omega,
      by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
         exact ⟨by omega, L.aux_lt (r := r) (by omega) L.hok⟩⟩
  have hpostT_wf : ∀ g ∈ postT, WellFormed L.W_tot g := fun g hg ↦ by
    dsimp only [postT] at hg; simp only [List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_range] at hg
    rcases hg with ((hg | ⟨r, ⟨j, hj, rfl⟩, hg⟩) | hg)
    · exact (isClassical_xorInCodes (by simp; omega) g hg).2
    · rcases List.mem_append.mp hg with hg | hg
      · exact L.wellFormed_dummy testLocalGs htest (by omega) g hg
      · rw [List.mem_singleton] at hg; subst hg; exact ⟨by simp, by simp, by simp; omega⟩
    · exact (isClassical_andChainCodes h6 h7 h8 g hg).2
  have h1' : ∀ y, (Circuit.eval (Circuit.ofCodes L.W_tot preT) u).ofLp y ≠ 0 →
      ∀ i : Fin L.L_T, y ⟨L.tBase + i.val, by have := i.2; omega⟩ = false :=
    support_eval_ofCodes_of_invariant hpreT_wf
      (P := fun y : Fin L.W_tot → Bool ↦
        ∀ i : Fin L.L_T, y ⟨L.tBase + i.val, by have := i.2; omega⟩ = false)
      (fun g hg y val ht ↦ by
        refine forall_congr' fun i ↦ ?_
        obtain ⟨r, -, rfl⟩ := List.mem_map.mp hg
        have hne : (⟨L.tBase + i.val, by have := i.2; omega⟩ : Fin L.W_tot) ≠
            ⟨L.passBase + r, ht⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; have := i.2; omega
        rw [Function.update_of_ne hne]) hu
  have hxor_cl : IsClassical L.W_tot (xorInCodes L.tBase (List.ofFn tBits)) :=
    isClassical_xorInCodes (by simp; omega)
  have hxor_inv (z : Fin L.W_tot → Bool) :
      classicalRun (xorInCodes L.tBase (List.ofFn tBits))
        (classicalRun (xorInCodes L.tBase (List.ofFn tBits)) z) = z := by
    refine funext_readBit fun c ↦ ?_
    rw [readBit_classicalRun_xorInCodes (by simp; omega),
      readBit_classicalRun_xorInCodes (by simp; omega)]
    cases readBit z c <;> cases (if L.tBase ≤ c ∧ c < L.tBase + (List.ofFn tBits).length then
      (List.ofFn tBits).getD (c - L.tBase) false else false) <;> rfl
  have h2' : ∀ y, (Circuit.eval (Circuit.ofCodes L.W_tot (xorInCodes L.tBase (List.ofFn tBits)))
        (Circuit.eval (Circuit.ofCodes L.W_tot preT) u)).ofLp y ≠ 0 →
      ∀ i : Fin L.L_T, y ⟨L.tBase + i.val, by have := i.2; omega⟩ = tBits i := by
    intro y hy i
    rw [eval_ofCodes_apply_of_invol hxor_cl hxor_inv] at hy
    have h0 := h1' _ hy i
    have hrb := readBit_fin (classicalRun (xorInCodes L.tBase (List.ofFn tBits)) y)
      ⟨L.tBase + i.val, by have := i.2; omega⟩
    rw [h0, readBit_classicalRun_xorInCodes (by simp; omega),
      readBit_of_lt _ (by have := i.2; omega), ite_eq_left (by simp)] at hrb
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, Nat.add_sub_cancel_left,
      i.2, ↓reduceDIte, Option.getD_some] at hrb
    cases hy' : y ⟨L.tBase + i.val, by have := i.2; omega⟩ <;>
      cases ht' : tBits i <;> simp [hy', ht'] at hrb ⊢
  have h3' := support_eval_ofCodes_of_invariant hpostT_wf
    (P := fun y : Fin L.W_tot → Bool ↦
      ∀ i : Fin L.L_T, y ⟨L.tBase + i.val, by have := i.2; omega⟩ = tBits i)
    (fun g hg y val ht ↦ by
      refine forall_congr' fun i ↦ ?_
      have hi := i.2
      have hne : (⟨L.tBase + i.val, by omega⟩ : Fin L.W_tot) ≠ ⟨target g, ht⟩ := by
        intro h; have hval := congrArg Fin.val h; dsimp at hval
        dsimp only [postT] at hg; simp only [List.mem_append, List.mem_flatMap, List.mem_map,
          List.mem_range] at hg
        rcases hg with ((hg | ⟨r, -, hg⟩) | hg)
        · obtain ⟨j, _, rfl⟩ := mem_xorInCodes hg; simp at hval; omega
        · rcases List.mem_append.mp hg with hg | hg
          · obtain ⟨g₀, -, rfl⟩ := List.mem_map.mp hg
            rw [relabelGate_target] at hval
            by_cases hlt : target g₀ < L.W_H
            · rw [L.dummyMap_of_lt hlt] at hval; omega
            · rw [L.dummyMap_of_ge (not_lt.mp hlt)] at hval; omega
          · rw [List.mem_singleton] at hg; subst hg; simp at hval; omega
        · cases hT0 : L.T with
          | zero => have := L.T_pos; omega
          | succ k =>
            rw [hT0, andChainCodes_succ] at hg
            simp only [List.mem_append, List.mem_singleton, List.mem_map] at hg
            rcases hg with ((rfl | ⟨t, -, rfl⟩) | rfl) <;> (simp at hval; omega)
      rw [Function.update_of_ne hne]) h2'
  have hsplit_eq : L.branchExtCodes testLocalGs tBits =
      preT ++ xorInCodes L.tBase (List.ofFn tBits) ++ postT :=
    L.branchExtCodes_eq_split testLocalGs tBits
  intro y hy
  rw [hsplit_eq, Circuit.ofCodes_append, Circuit.ofCodes_append, Quantum.Circuit.eval_append,
    Quantum.Circuit.eval_append] at hy
  exact h3' y hy

/-- **Exact branch factorization of `Stage1Layout.codes`**: projecting `stage1StopCodes` onto
`advW = true` splits cleanly over `tBits : Fin L.L_T → Bool` as
`((√2)⁻¹)^L_T • eval (branchExtCodes tBits) (stepState (ofBits tBits))`. -/
theorem eval_codes_branch {inactRevGs testLocalGs : List GateCode}
    (hinact_cl : IsClassical L.W_tot inactRevGs)
    (htest : ∀ g ∈ testLocalGs, WellFormed (L.W_H + L.W_aux) g)
    (bg₀ : Fin L.W_tot → Bool)
    (hbg₀ : ∀ w : Fin L.W_tot, L.dummyBase ≤ w.val → bg₀ w = false)
    (hinact_sem : ∀ (tBits : Fin L.L_T → Bool) (zH : Fin L.W_H → Bool),
      classicalRun inactRevGs (glue L.eH zH (glue L.eT tBits bg₀)) =
        glue L.eH zH (glue L.eInact
          (fun t : Fin L.T ↦ decide (ofBits (List.ofFn tBits) ≤ t.val))
          (glue L.eT tBits bg₀)))
    (Φ₀ : Qubits L.W_H) :
    projOutcomes (fun y : Fin L.W_tot → Bool ↦ y ⟨L.advW, L.h8⟩ = true)
        (Circuit.eval (Circuit.ofCodes L.W_tot (L.codes inactRevGs testLocalGs))
          (embedState L.eH bg₀ Φ₀)) =
      ∑ tBits : Fin L.L_T → Bool,
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ L.L_T •
          Circuit.eval (Circuit.ofCodes L.W_tot (L.branchExtCodes testLocalGs tBits))
            (L.stepState testLocalGs bg₀ Φ₀ (ofBits (List.ofFn tBits))) := by
  have h1 := L.h1; have h2 := L.h2; have h3 := L.h3; have h4 := L.h4_T
  have h5 := L.h5_T; have h6 := L.h6_T; have h7 := L.h7_T; have h8 := L.h8
  have hha := L.hBase_le_auxBase; have hda := L.dummyBase_le_auxBase
  have hdW := L.dummyBase_le_W_tot; have hdp := L.dummyBase_le_passBase
  have hhp := L.hBase_le_passBase; have hta := L.tBase_le_auxBase
  have htp := L.tBase_le_passBase; have hip := L.inactBase_le_passBase
  have htW := L.tBase_le_W_tot; have hiW := L.inactBase_le_W_tot
  have hpW := L.passBase_le_W_tot; have haW := L.auxBase_lt_W_tot
  have hpa := L.passBase_le_advW; have haa := L.auxBase_le_advW
  have hap0 := L.auxBase_le_passBase
  have hhad_emb :
      Circuit.eval (Circuit.ofCodes L.W_tot (hadamardCodes L.tBase L.L_T))
        (embedState L.eH bg₀ Φ₀) =
        ∑ tBits : Fin L.L_T → Bool,
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ L.L_T • embedState L.eH (glue L.eT tBits bg₀) Φ₀ := by
    rw [← sum_smul_ket Φ₀, map_sum, map_sum]
    have hket (zH : Fin L.W_H → Bool) :
        Circuit.eval (Circuit.ofCodes L.W_tot (hadamardCodes L.tBase L.L_T))
            (embedState L.eH bg₀ (ket zH)) =
          ∑ tBits : Fin L.L_T → Bool,
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ L.L_T • embedState L.eH (glue L.eT tBits bg₀) (ket zH)
              := by
      rw [embedState_ket, eval_hadamardCodes_ket (by omega)]
      · refine sum_congr rfl fun tBits _ ↦ ?_
        rw [embedState_ket]; congr 2; funext q
        change glue L.eT tBits (glue L.eH zH bg₀) q = _
        by_cases hq1 : ∃ i : Fin L.L_T, L.eT i = q
        · obtain ⟨i, rfl⟩ := hq1
          rw [glue_apply_emb, glue_of_not L.eH _ _ fun j hj ↦ by
            have := j.2; have := congrArg Fin.val hj; simp at this; omega, glue_apply_emb]
        · push Not at hq1; rw [glue_of_not L.eT _ _ hq1]
          by_cases hq2 : ∃ j : Fin L.W_H, L.eH j = q
          · obtain ⟨j, rfl⟩ := hq2; rw [glue_apply_emb, glue_apply_emb]
          · push Not at hq2; rw [glue_of_not L.eH _ _ hq2, glue_of_not L.eH _ _ hq2,
              glue_of_not L.eT _ _ hq1]
      · intro i
        rw [glue_of_not L.eH _ _ fun j hj ↦ by
          have := j.2; have := congrArg Fin.val hj; simp at this; omega]
        exact hbg₀ _ (by simp only [blockEmb_apply_val]; omega)
    simp_rw [map_smul, hket, smul_sum]; rw [Finset.sum_comm]
    refine sum_congr rfl fun tBits _ ↦ ?_
    rw [map_sum, smul_sum]
    refine sum_congr rfl fun zH _ ↦ by rw [map_smul, smul_comm]
  rw [L.eval_codes_eq, hhad_emb, map_sum, map_sum, map_sum, map_sum]
  refine sum_congr rfl fun tBits _ ↦ ?_
  rw [map_smul, map_smul, map_smul, map_smul]; congr 1
  set tStar := ofBits (List.ofFn tBits)
  have htStar : tStar < L.T := by
    dsimp only [tStar]; rw [Turing.MultiTapeTM.ofBits_ofFn]
    exact (BitString.equivFin L.L_T tBits).2
  let flipCodes : List GateCode :=
    xorInCodes L.tBase (List.ofFn tBits) ++
    xorInCodes L.inactBase (List.ofFn fun t : Fin L.T ↦ decide (tStar ≤ t.val))
  have hflip_cl : IsClassical L.W_tot flipCodes :=
    IsClassical.append.mpr ⟨isClassical_xorInCodes (by simp; omega),
      isClassical_xorInCodes (by simp; omega)⟩
  have hflip_inv (y : Fin L.W_tot →
    Bool) : classicalRun flipCodes (classicalRun flipCodes y) = y := by
    refine funext_readBit fun c ↦ ?_
    rw [classicalRun_append, classicalRun_append,
      readBit_classicalRun_xorInCodes (by simp; omega),
      readBit_classicalRun_xorInCodes (by simp; omega),
      readBit_classicalRun_xorInCodes (by simp; omega),
      readBit_classicalRun_xorInCodes (by simp; omega)]
    cases readBit y c <;>
    cases (if L.tBase ≤ c ∧ c < L.tBase + (List.ofFn tBits).length then
      (List.ofFn tBits).getD (c - L.tBase) false else false) <;>
    cases (if L.inactBase ≤ c ∧ c < L.inactBase +
        (List.ofFn fun t : Fin L.T ↦ decide (tStar ≤ t.val)).length then
      (List.ofFn fun t : Fin L.T ↦ decide (tStar ≤
        t.val)).getD (c - L.inactBase) false else false) <;>
      rfl
  have hinact_eq :
      Circuit.eval (Circuit.ofCodes L.W_tot inactRevGs) (embedState L.eH (glue L.eT tBits bg₀) Φ₀) =
        Circuit.eval (Circuit.ofCodes L.W_tot flipCodes) (L.stepState testLocalGs bg₀ Φ₀ 0) := by
    rw [stepState_zero, ← sum_smul_ket Φ₀, map_sum, map_sum, map_sum, map_sum]
    refine sum_congr rfl fun zH _ ↦ ?_
    rw [map_smul, map_smul, map_smul, map_smul, embedState_ket, embedState_ket,
      Circuit.eval_ofCodes_ket hinact_cl, Circuit.eval_ofCodes_ket hflip_cl, hinact_sem tBits zH]
    congr 2; refine funext_readBit fun c ↦ ?_
    rw [classicalRun_append, readBit_classicalRun_xorInCodes (by simp; omega),
      readBit_classicalRun_xorInCodes (by simp; omega)]
    by_cases hcT : L.tBase ≤ c ∧ c < L.tBase + L.L_T
    · have hnotH : ∀ i : Fin L.W_H, L.eH i ≠ ⟨c, by omega⟩ := fun i hi ↦ by
        have := i.2; have := congrArg Fin.val hi; simp at this; omega
      have hnotIn : ∀ i : Fin L.T, L.eInact i ≠ ⟨c, by omega⟩ := fun i hi ↦ by
        have := i.2; have := congrArg Fin.val hi; simp at this; omega
      have heT : (⟨c, by omega⟩ : Fin L.W_tot) = L.eT ⟨c - L.tBase, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [readBit_of_lt _ (by omega), glue_of_not L.eH _ _ hnotH, glue_of_not L.eInact _ _ hnotIn,
        heT, glue_apply_emb, readBit_of_lt _ (by omega), glue_of_not L.eH _ _ hnotH,
        hbg₀ ⟨c, by omega⟩ (by dsimp; omega), ite_eq_left (by simp; omega),
        ite_eq_right (by simp; omega)]
      simp [List.getD_eq_getElem?_getD, show c - L.tBase < L.L_T by omega]
    · by_cases hcI : L.inactBase ≤ c ∧ c < L.inactBase + L.T
      · have hnotH : ∀ i : Fin L.W_H, L.eH i ≠ ⟨c, by omega⟩ := fun i hi ↦ by
          have := i.2; have := congrArg Fin.val hi; simp at this; omega
        have heI : (⟨c, by omega⟩ : Fin L.W_tot) = L.eInact ⟨c - L.inactBase, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [readBit_of_lt _ (by omega), glue_of_not L.eH _ _ hnotH, heI, glue_apply_emb,
          readBit_of_lt _ (by omega), glue_of_not L.eH _ _ hnotH,
          hbg₀ ⟨c, by omega⟩ (by dsimp; omega),
          ite_eq_right (by simp; omega), ite_eq_left (by simp; omega)]
        simp [List.getD_eq_getElem?_getD, show c - L.inactBase < L.T by omega, tStar]
      · rw [ite_eq_right (by simp; omega), ite_eq_right (by simp; omega), Bool.xor_false,
          Bool.xor_false]
        by_cases hcW : c < L.W_tot
        · rw [readBit_of_lt _ hcW, readBit_of_lt _ hcW]
          by_cases hcH : ∃ i : Fin L.W_H, L.eH i = ⟨c, hcW⟩
          · obtain ⟨i, hi⟩ := hcH; rw [← hi, glue_apply_emb, glue_apply_emb]
          · push Not at hcH
            have hnotT : ∀ i : Fin L.L_T, L.eT i ≠ ⟨c, hcW⟩ := fun i hi ↦ by
              have := i.2; have := congrArg Fin.val hi; simp at this; omega
            have hnotI : ∀ i : Fin L.T, L.eInact i ≠ ⟨c, hcW⟩ := fun i hi ↦ by
              have := i.2; have := congrArg Fin.val hi; simp at this; omega
            rw [glue_of_not L.eH _ _ hcH, glue_of_not L.eH _ _ hcH, glue_of_not L.eInact _ _ hnotI,
              glue_of_not L.eT _ _ hnotT]
        · rw [readBit_of_le _ (not_lt.mp hcW), readBit_of_le _ (not_lt.mp hcW)]
  have hflip_comm (gs : List GateCode) (hgs : ∀ g ∈ gs, WellFormed L.W_tot g)
      (hdisj : ∀ g ∈ gs, ∀ w ∈ g.2.1 :: g.2.2,
        (w < L.tBase ∨ L.tBase + L.L_T ≤ w) ∧ (w < L.inactBase ∨ L.inactBase + L.T ≤ w))
      (v : Qubits L.W_tot) :
      Circuit.eval (Circuit.ofCodes L.W_tot gs)
        (Circuit.eval (Circuit.ofCodes L.W_tot flipCodes) v) =
        Circuit.eval (Circuit.ofCodes L.W_tot flipCodes)
          (Circuit.eval (Circuit.ofCodes L.W_tot gs) v) := by
    have hnot_one (q : ℕ) (hq : q < L.W_tot)
        (hdisjq : ∀ g ∈ gs, ∀ w ∈ g.2.1 :: g.2.2, w ≠ q) (u' : Qubits L.W_tot) :
        Circuit.eval (Circuit.ofCodes L.W_tot gs)
            (Circuit.eval (Circuit.ofCodes L.W_tot [(false, q, [])]) u') =
          Circuit.eval (Circuit.ofCodes L.W_tot [(false, q, [])])
            (Circuit.eval (Circuit.ofCodes L.W_tot gs) u') := by
      let eQ : Fin 1 ↪ Fin L.W_tot := ⟨fun _ ↦ ⟨q, hq⟩, fun a b _ ↦ Subsingleton.elim a b⟩
      refine (eval_ofCodes_comm_of_embed eQ
        (Circuit.eval (Circuit.ofCodes 1 [(false, 0, [])])).toLinearMap
        (Circuit.eval (Circuit.ofCodes L.W_tot [(false, q, [])])).toLinearMap
        (fun bg φ ↦ by
          have hmap : [(false, 0, [])].map (relabelGate fun _ ↦ q) = [(false, q, [])] := by
            simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
            exact Prod.ext (relabelGate_fst _ _) (Prod.ext (relabelGate_target _ _)
              (by simp [relabelGate_controls]))
          have hof : Circuit.ofCodes L.W_tot [(false, q, [])] =
              (Circuit.ofCodes 1 [(false, 0, [])]).mapWires eQ := by
            rw [← hmap]
            exact ofCodes_map_relabelGate eQ (f := fun _ ↦ q) (fun _ ↦ rfl) (by simp [WellFormed])
          change Circuit.eval _ _ = embedState _ _ (Circuit.eval _ _)
          rw [hof, Circuit.eval_mapWires_embedState])
        hgs (fun g hg w hw _ ↦ (hdisjq g hg w hw).symm) u').symm
    have hcomm_list (xs : List GateCode) (hxs_cl : IsClassical L.W_tot xs)
        (hxs_not : ∀ g ∈ xs, g.2.2 = [] ∧ (L.tBase ≤ g.2.1 ∧ g.2.1 < L.tBase + L.L_T ∨
          L.inactBase ≤ g.2.1 ∧ g.2.1 < L.inactBase + L.T)) (u : Qubits L.W_tot) :
        Circuit.eval (Circuit.ofCodes L.W_tot gs) (Circuit.eval (Circuit.ofCodes L.W_tot xs) u) =
          Circuit.eval (Circuit.ofCodes L.W_tot xs) (Circuit.eval (Circuit.ofCodes L.W_tot gs) u)
            := by
      induction xs generalizing u with
      | nil => simp
      | cons g₀ xs ih =>
        have hcons : g₀ :: xs = [g₀] ++ xs := rfl
        obtain ⟨hcs0, hq0⟩ := hxs_not g₀ (List.mem_cons_self ..)
        have hg0_cl := hxs_cl g₀ (List.mem_cons_self ..)
        rcases g₀ with ⟨_ | _, q, cs⟩
        · dsimp at hcs0 hq0; subst hcs0
          rw [hcons, Circuit.ofCodes_append, Quantum.Circuit.eval_append,
            Quantum.Circuit.eval_append, ih (fun g hg ↦ hxs_cl g (List.mem_cons_of_mem _ hg))
              (fun g hg ↦ hxs_not g (List.mem_cons_of_mem _ hg)),
            hnot_one q (hg0_cl.2.2.2 q (List.mem_cons_self ..)) (fun g hg w hw ↦ by
              have := hdisj g hg w hw; rcases hq0 with h | h <;> omega)]
        · cases hg0_cl.1
    refine hcomm_list flipCodes hflip_cl (fun g hg ↦ ?_) v
    rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨j, hj, rfl⟩ := mem_xorInCodes hg
      simp only [List.length_ofFn] at hj; exact ⟨rfl, Or.inl (by dsimp; omega)⟩
    · obtain ⟨j, hj, rfl⟩ := mem_xorInCodes hg
      simp only [List.length_ofFn] at hj; exact ⟨rfl, Or.inr (by dsimp; omega)⟩
  have hprefix_eval : ∀ k ≤ tStar,
      Circuit.eval (Circuit.ofCodes L.W_tot ((List.range k).flatMap (L.roundCodes testLocalGs)))
          (Circuit.eval (Circuit.ofCodes L.W_tot flipCodes) (L.stepState testLocalGs bg₀ Φ₀ 0)) =
        Circuit.eval (Circuit.ofCodes L.W_tot flipCodes)
          (Circuit.eval
            (Circuit.ofCodes L.W_tot ((List.range k).flatMap (L.activeCodes testLocalGs)))
            (L.stepState testLocalGs bg₀ Φ₀ 0)) ∧
      (∀ z, (Circuit.eval (Circuit.ofCodes L.W_tot
          ((List.range k).flatMap (L.activeCodes testLocalGs)))
          (L.stepState testLocalGs bg₀ Φ₀ 0)).ofLp z ≠ 0 →
        ∀ w : Fin L.W_tot, (L.tBase ≤ w.val ∧ w.val < L.inactBase + L.T) ∨
          (L.passBase + k ≤ w.val ∧ w.val ≤ L.advW) → z w = false) := by
    intro k hk; induction k with
    | zero =>
      refine ⟨by simp, fun z hz w hw ↦ ?_⟩
      simp only [List.range_zero, List.flatMap_nil, Circuit.ofCodes_nil, Circuit.eval_nil] at hz
      exact L.stepState_supp testLocalGs htest bg₀ hbg₀ Φ₀ 0 (Nat.zero_le L.T) z hz w
        (by omega) (by omega)
    | succ k ih =>
      obtain ⟨ih_eq, ih_supp⟩ := ih (by omega)
      have hact_wf : ∀ g ∈ L.activeCodes testLocalGs k, WellFormed L.W_tot g := fun g hg ↦ by
        rcases List.mem_append.mp hg with hg | hg
        · exact L.wellFormed_round testLocalGs htest (by omega) g hg
        · rw [List.mem_singleton] at hg; subst hg
          have hap := L.aux_lt_passBase (r := k) (by omega) L.hok
          exact ⟨by simp, by simp; omega,
            by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
               exact ⟨by omega, L.aux_lt (r := k) (by omega) L.hok⟩⟩
      have hact_disj : ∀ g ∈ L.activeCodes testLocalGs k, ∀ w ∈ g.2.1 :: g.2.2,
          (w < L.tBase ∨ L.tBase + L.L_T ≤ w) ∧ (w < L.inactBase ∨ L.inactBase + L.T ≤ w) := by
        intro g hg w hw
        rcases List.mem_append.mp hg with hg | hg
        · obtain ⟨g₀, -, rfl⟩ := List.mem_map.mp hg
          simp only [relabelGate_target, relabelGate_controls, List.mem_cons, List.mem_map] at hw
          rcases hw with rfl | ⟨c, -, rfl⟩
          · by_cases hlt : target g₀ < L.W_H
            · rw [roundMap_of_lt hlt]; omega
            · rw [roundMap_of_ge (not_lt.mp hlt)]; omega
          · by_cases hlt : c < L.W_H
            · rw [roundMap_of_lt hlt]; omega
            · rw [roundMap_of_ge (not_lt.mp hlt)]; omega
        · rw [List.mem_singleton] at hg; subst hg
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl <;> omega
      have hinact_false : ∀ z,
          (Circuit.eval (Circuit.ofCodes L.W_tot flipCodes)
            (Circuit.eval (Circuit.ofCodes L.W_tot
              ((List.range k).flatMap (L.activeCodes testLocalGs)))
              (L.stepState testLocalGs bg₀ Φ₀ 0))).ofLp z ≠ 0 →
          z ⟨L.inactBase + k, by omega⟩ = false := by
        intro z hz
        rw [eval_ofCodes_apply_of_invol hflip_cl hflip_inv] at hz
        have h0 := ih_supp _ hz ⟨L.inactBase + k, by omega⟩ (Or.inl (by dsimp; omega))
        have hrb := readBit_fin (classicalRun flipCodes z) ⟨L.inactBase + k, by omega⟩
        rw [h0, classicalRun_append, readBit_classicalRun_xorInCodes (by simp; omega),
          readBit_classicalRun_xorInCodes (by simp; omega),
          ite_eq_right (by simp; omega), ite_eq_left (by simp; omega), Bool.xor_false,
          readBit_of_lt _ (by omega)] at hrb
        simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn,
          show L.inactBase + k - L.inactBase = k by omega, show k < L.T by omega, ↓reduceDIte,
          Option.getD_some, show ¬ tStar ≤ k by omega, decide_false, Bool.xor_false] at hrb
        exact hrb
      refine ⟨?_, ?_⟩
      · rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
          List.flatMap_append, List.flatMap_singleton,
          Circuit.ofCodes_append (gs := (List.range k).flatMap (L.roundCodes testLocalGs)),
          Circuit.ofCodes_append (gs := (List.range k).flatMap (L.activeCodes testLocalGs)),
          Quantum.Circuit.eval_append, Quantum.Circuit.eval_append,
          ih_eq, L.eval_roundCodes_false testLocalGs htest (by omega) _ hinact_false,
          hflip_comm (L.activeCodes testLocalGs k) hact_wf hact_disj]
      · intro z hz w hw
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
          Circuit.ofCodes_append, Quantum.Circuit.eval_append] at hz
        exact support_eval_ofCodes_of_invariant hact_wf
          (P := fun y : Fin L.W_tot → Bool ↦ y w = false)
          (fun g hg y b ht ↦ by
            have hne : w ≠ ⟨target g, ht⟩ := by
              intro h; have hval := congrArg Fin.val h
              rcases List.mem_append.mp hg with hg | hg
              · obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
                have hwf₀ := htest g₀ hg₀
                have htg : target g₀ < L.W_H + L.W_aux := by
                  rcases g₀ with ⟨_ | _, t, cs⟩ <;>
                    [exact hwf₀.2.2 t (List.mem_cons_self ..); exact hwf₀.1]
                dsimp only at hval; rw [relabelGate_target] at hval
                by_cases hlt : target g₀ < L.W_H
                · rw [roundMap_of_lt hlt] at hval; rcases hw with hw | hw <;> omega
                · rw [roundMap_of_ge (not_lt.mp hlt)] at hval
                  have hap := L.aux_lt_passBase (r := k) (by omega)
                    (show target g₀ - L.W_H < L.W_aux by omega)
                  rcases hw with hw | hw <;> omega
              · rw [List.mem_singleton] at hg; subst hg
                simp only [target_mk] at hval; rcases hw with hw | hw <;> omega
            rw [Function.update_of_ne hne])
          (fun y hy ↦ ih_supp y hy w (by
            rcases hw with hw | hw <;> [exact Or.inl hw; exact Or.inr (by omega)])) z hz
  have hsuffix_eval : ∀ m (hm : m ≤ L.T - tStar),
      let u₀ := Circuit.eval (Circuit.ofCodes L.W_tot flipCodes)
        (Circuit.eval (Circuit.ofCodes L.W_tot
          ((List.range tStar).flatMap (L.activeCodes testLocalGs)))
          (L.stepState testLocalGs bg₀ Φ₀ 0))
      Circuit.eval (Circuit.ofCodes L.W_tot
          (((List.range m).map (tStar + ·)).flatMap (L.roundCodes testLocalGs))) u₀ =
        Circuit.eval (Circuit.ofCodes L.W_tot
          (((List.range m).map (tStar + ·)).flatMap (L.dummyCodes testLocalGs))) u₀ ∧
      (∀ z, (Circuit.eval (Circuit.ofCodes L.W_tot
          (((List.range m).map (tStar + ·)).flatMap (L.dummyCodes testLocalGs))) u₀).ofLp z ≠ 0 →
        (∀ j (hj : j < L.T - tStar), z ⟨L.inactBase + (tStar + j), by omega⟩ = true) ∧
        (∀ j (hj : j < m), z ⟨L.passBase + (tStar + j), by omega⟩ = true) ∧
        (∀ j, m ≤ j → ∀ (hj : j < L.T - tStar), z ⟨L.passBase + (tStar + j), by omega⟩ = false) ∧
        (∀ w : Fin L.W_tot, L.andBase ≤ w.val → w.val ≤ L.advW → z w = false)) := by
    have hu₀_supp : ∀ z,
        (Circuit.eval (Circuit.ofCodes L.W_tot flipCodes)
          (Circuit.eval (Circuit.ofCodes L.W_tot
            ((List.range tStar).flatMap (L.activeCodes testLocalGs)))
            (L.stepState testLocalGs bg₀ Φ₀ 0))).ofLp z ≠ 0 →
        (∀ j (hj : j < L.T - tStar), z ⟨L.inactBase + (tStar + j), by omega⟩ = true) ∧
        (∀ j (hj : j < L.T - tStar), z ⟨L.passBase + (tStar + j), by omega⟩ = false) ∧
        (∀ w : Fin L.W_tot, L.andBase ≤ w.val → w.val ≤ L.advW → z w = false) := by
      intro z hz
      rw [eval_ofCodes_apply_of_invol hflip_cl hflip_inv] at hz
      have hp_supp := (hprefix_eval tStar le_rfl).2 _ hz
      refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, fun w hw1 hw2 ↦ ?_⟩
      · have h0 := hp_supp ⟨L.inactBase + (tStar + j), by omega⟩ (Or.inl (by dsimp; omega))
        have hrb := readBit_fin (classicalRun flipCodes z) ⟨L.inactBase + (tStar + j), by omega⟩
        rw [h0, classicalRun_append, readBit_classicalRun_xorInCodes (by simp; omega),
          readBit_classicalRun_xorInCodes (by simp; omega),
          ite_eq_right (by simp; omega), ite_eq_left (by simp; omega), Bool.xor_false,
          readBit_of_lt _ (by omega)] at hrb
        simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn,
          show L.inactBase + (tStar + j) - L.inactBase = tStar + j by omega,
          show tStar + j < L.T by omega, ↓reduceDIte, Option.getD_some,
          show tStar ≤ tStar + j by omega, decide_true] at hrb
        cases hz' : z ⟨L.inactBase + (tStar + j), by omega⟩ <;> simp [hz'] at hrb; rfl
      · have h0 := hp_supp ⟨L.passBase + (tStar + j), by omega⟩ (Or.inr (by dsimp; omega))
        have hrb := readBit_fin (classicalRun flipCodes z) ⟨L.passBase + (tStar + j), by omega⟩
        rw [h0, classicalRun_append, readBit_classicalRun_xorInCodes (by simp; omega),
          readBit_classicalRun_xorInCodes (by simp; omega),
          ite_eq_right (by simp; omega), ite_eq_right (by simp; omega), Bool.xor_false,
          Bool.xor_false, readBit_of_lt _ (by omega)] at hrb
        exact hrb
      · have h0 := hp_supp w (Or.inr (by omega))
        have hrb := readBit_fin (classicalRun flipCodes z) w
        rw [h0, classicalRun_append, readBit_classicalRun_xorInCodes (by simp; omega),
          readBit_classicalRun_xorInCodes (by simp; omega),
          ite_eq_right (by simp; omega), ite_eq_right (by simp; omega), Bool.xor_false,
          Bool.xor_false, readBit_of_lt _ w.2] at hrb
        exact hrb
    intro m hm; induction m with
    | zero =>
      refine ⟨by simp, fun z hz ↦ ?_⟩
      obtain ⟨h1', h2', h3'⟩ := hu₀_supp z (by simpa using hz)
      exact ⟨h1', fun j hj ↦ by omega, fun j _ hj ↦ h2' j hj, h3'⟩
    | succ m ih =>
      obtain ⟨ih_eq, ih_supp⟩ := ih (by omega)
      set prev := Circuit.eval (Circuit.ofCodes L.W_tot
        (((List.range m).map (tStar + ·)).flatMap (L.dummyCodes testLocalGs)))
        (Circuit.eval (Circuit.ofCodes L.W_tot flipCodes)
          (Circuit.eval (Circuit.ofCodes L.W_tot
            ((List.range tStar).flatMap (L.activeCodes testLocalGs)))
            (L.stepState testLocalGs bg₀ Φ₀ 0)))
      have hd_wf : ∀ g ∈ L.dummyCodes testLocalGs (tStar + m), WellFormed L.W_tot g := fun g hg ↦ by
        rcases List.mem_append.mp hg with hg | hg
        · exact L.wellFormed_dummy testLocalGs htest (by omega) g hg
        · rw [List.mem_singleton] at hg; subst hg; exact ⟨by simp, by simp, by simp; omega⟩
      have hne_target (w : ℕ) (hw1 : w < L.dummyBase ∨ L.dummyBase + L.W_H ≤ w)
          (hw2 : w < L.auxBase + (tStar + m) * L.W_aux ∨
            L.auxBase + (tStar + m) * L.W_aux + L.W_aux ≤ w)
          (hw3 : w ≠ L.passBase + (tStar + m)) :
          ∀ g ∈ L.dummyCodes testLocalGs (tStar + m), target g ≠ w := by
        intro g hg
        rcases List.mem_append.mp hg with hg | hg
        · obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
          have hwf₀ := htest g₀ hg₀
          have htg : target g₀ < L.W_H + L.W_aux := by
            rcases g₀ with ⟨_ | _, t, cs⟩ <;>
              [exact hwf₀.2.2 t (List.mem_cons_self ..); exact hwf₀.1]
          rw [relabelGate_target]
          by_cases hlt : target g₀ < L.W_H
          · rw [L.dummyMap_of_lt hlt]; omega
          · rw [L.dummyMap_of_ge (not_lt.mp hlt)]; omega
        · rw [List.mem_singleton] at hg; subst hg; exact hw3.symm
      have haux_end : (tStar + m + 1) * L.W_aux ≤ L.T * L.W_aux :=
        Nat.mul_le_mul_right L.W_aux (by omega)
      rw [Nat.add_mul, Nat.one_mul] at haux_end
      have haux_p : L.auxBase + (tStar + m) * L.W_aux + L.W_aux ≤ L.passBase := by omega
      refine ⟨?_, ?_⟩
      · rw [List.range_succ, List.map_append, List.map_singleton, List.flatMap_append,
          List.flatMap_singleton, List.flatMap_append, List.flatMap_singleton,
          Circuit.ofCodes_append (gs :=
            ((List.range m).map (tStar + ·)).flatMap (L.roundCodes testLocalGs)),
          Circuit.ofCodes_append (gs :=
            ((List.range m).map (tStar + ·)).flatMap (L.dummyCodes testLocalGs)),
          Quantum.Circuit.eval_append, Quantum.Circuit.eval_append, ih_eq,
          L.eval_roundCodes_true testLocalGs htest (by omega) prev
            fun z hz ↦ (ih_supp z hz).1 m (by omega)]
      · intro z hz
        rw [List.range_succ, List.map_append, List.map_singleton, List.flatMap_append,
          List.flatMap_singleton,
          Circuit.ofCodes_append (gs :=
            ((List.range m).map (tStar + ·)).flatMap (L.dummyCodes testLocalGs)),
          Quantum.Circuit.eval_append] at hz
        have hpres (w : Fin L.W_tot) (b0 : Bool)
            (hne : ∀ g ∈ L.dummyCodes testLocalGs (tStar + m), target g ≠ w.val)
            (hprev : ∀ y, prev.ofLp y ≠ 0 → y w = b0) : z w = b0 :=
          support_eval_ofCodes_of_invariant hd_wf
            (fun g hg y b ht ↦ by
              rw [Function.update_of_ne (fun h ↦ hne g hg (congrArg Fin.val h).symm)]) hprev z hz
        refine ⟨fun j hj ↦ hpres ⟨L.inactBase + (tStar + j), by omega⟩ true
            (hne_target (L.inactBase + (tStar + j)) (Or.inr (by omega)) (Or.inl (by omega))
              (by omega))
            (fun y hy ↦ (ih_supp y hy).1 j hj),
          fun j hj ↦ ?_,
          fun j hj1 hj2 ↦ hpres ⟨L.passBase + (tStar + j), by omega⟩ false
            (hne_target (L.passBase + (tStar + j)) (Or.inr (by omega)) (Or.inr (by omega))
              (by omega))
            (fun y hy ↦ (ih_supp y hy).2.2.1 j (by omega) hj2),
          fun w hw1 hw2 ↦ hpres w false
            (hne_target w.val (Or.inr (by omega)) (Or.inr (by omega)) (by omega))
            (fun y hy ↦ (ih_supp y hy).2.2.2 w hw1 hw2)⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | hj_eq
        · exact hpres ⟨L.passBase + (tStar + j), by omega⟩ true
            (hne_target (L.passBase + (tStar + j)) (Or.inr (by omega)) (Or.inr (by omega))
              (by omega))
            (fun y hy ↦ (ih_supp y hy).2.1 j hlt)
        · rw [show (⟨L.passBase + (tStar + j), by omega⟩ : Fin L.W_tot) =
              ⟨L.passBase + (tStar + m), by omega⟩ from Fin.ext (by dsimp; omega)]
          rw [L.eval_dummyCodes_eq] at hz
          have hnot_cl : IsClassical L.W_tot [(false, L.passBase + (tStar + m), [])] := by
            simp only [IsClassical, List.mem_singleton, forall_eq]
            exact ⟨trivial, by simp, by simp, by simp; omega⟩
          have hnot_run (y : Fin L.W_tot → Bool) :
              classicalRun [(false, L.passBase + (tStar + m), [])] y =
                Function.update y ⟨L.passBase + (tStar + m), by omega⟩
                  (!y ⟨L.passBase + (tStar + m), by omega⟩) := by
            refine funext_readBit fun c ↦ ?_
            rw [classicalRun_cons, classicalRun_nil, readBit_classicalStep]
            simp only [target_mk, controls_mk, List.all_nil, Bool.and_true,
              show L.passBase + (tStar + m) < L.W_tot by omega]
            by_cases hc : c = L.passBase + (tStar + m)
            · subst hc
              rw [readBit_of_lt (Function.update _ _ _) (by omega), Function.update_self,
                readBit_of_lt y (by omega)]
              cases y ⟨L.passBase + (tStar + m), by omega⟩ <;> simp
            · simp only [hc, false_and, decide_false, Bool.xor_false]
              by_cases hcW : c < L.W_tot
              · rw [readBit_of_lt _ hcW, readBit_of_lt _ hcW,
                  Function.update_of_ne fun h ↦ hc (congrArg Fin.val h)]
              · rw [readBit_of_le _ (not_lt.mp hcW), readBit_of_le _ (not_lt.mp hcW)]
          have hnot_inv (y : Fin L.W_tot → Bool) :
              classicalRun [(false, L.passBase + (tStar + m), [])]
                (classicalRun [(false, L.passBase + (tStar + m), [])] y) = y := by
            rw [hnot_run, hnot_run]; funext q
            by_cases hq : q = ⟨L.passBase + (tStar + m), by omega⟩ <;> simp [hq]
          rw [eval_ofCodes_apply_of_invol hnot_cl hnot_inv, hnot_run] at hz
          have hzf := support_eval_ofCodes_of_invariant
            (L.wellFormed_dummy testLocalGs htest (by omega))
            (P := fun y : Fin L.W_tot → Bool ↦
              y ⟨L.passBase + (tStar + m), by omega⟩ = false)
            (fun g hg y b ht ↦ by
              obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
              have hwf₀ := htest g₀ hg₀
              have htg : target g₀ < L.W_H + L.W_aux := by
                rcases g₀ with ⟨_ | _, t, cs⟩ <;>
                  [exact hwf₀.2.2 t (List.mem_cons_self ..); exact hwf₀.1]
              have hne : (⟨L.passBase + (tStar + m), by omega⟩ :
                  Fin L.W_tot) ≠ ⟨target (relabelGate (L.dummyMap (tStar + m)) g₀), ht⟩ := by
                intro h; have hval := congrArg Fin.val h
                dsimp only at hval; rw [relabelGate_target] at hval
                by_cases hlt : target g₀ < L.W_H
                · rw [L.dummyMap_of_lt hlt] at hval; omega
                · rw [L.dummyMap_of_ge (not_lt.mp hlt)] at hval
                  have hap := L.aux_lt_passBase (r := tStar + m) (by omega)
                    (show target g₀ - L.W_H < L.W_aux by omega)
                  omega
              rw [Function.update_of_ne hne])
            (fun y hy ↦ (ih_supp y hy).2.2.1 m le_rfl (by omega)) _ hz
          simpa only [Function.update_self, Bool.not_eq_false'] using hzf
  -- Commute active projections `pass_{< k} = true` to `eval (copyPassCodes k) (stepState k)`:
  have hcopy_comm : ∀ k (hk : k ≤ tStar),
      projOutcomes (fun y : Fin L.W_tot → Bool ↦
          ∀ r : Fin k, y ⟨L.passBase + r.val, by have := r.2; omega⟩ = true)
          (Circuit.eval (Circuit.ofCodes L.W_tot
            ((List.range k).flatMap (L.activeCodes testLocalGs)))
            (L.stepState testLocalGs bg₀ Φ₀ 0)) =
        Circuit.eval (Circuit.ofCodes L.W_tot ((List.range k).map fun r ↦
            ((false, L.passBase + r, [L.auxBase + r * L.W_aux + L.okOff]) : GateCode)))
          (L.stepState testLocalGs bg₀ Φ₀ k) := by
    intro k hk; induction k with
    | zero =>
      simp only [List.range_zero, List.flatMap_nil, List.map_nil, Circuit.ofCodes_nil,
        Circuit.eval_nil]
      ext y; simp [projOutcomes_apply]
    | succ k ih =>
      have hkT : k < L.T := by omega
      set copyK := (List.range k).map fun r ↦
        ((false, L.passBase + r, [L.auxBase + r * L.W_aux + L.okOff]) : GateCode)
      have hcnot_cl : IsClassical L.W_tot [(false, L.passBase + k, [L.auxBase + k * L.W_aux +
        L.okOff])] := by
        simp only [IsClassical, List.mem_singleton, forall_eq]
        have hap := L.aux_lt_passBase hkT L.hok
        exact ⟨trivial, by simp, by simp; omega,
          by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
             exact ⟨by omega, L.aux_lt hkT L.hok⟩⟩
      have hcopyK_wf : ∀ g ∈ copyK, WellFormed L.W_tot g := fun g hg ↦ by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg; have := List.mem_range.mp hr
        have hap := L.aux_lt_passBase (r := r) (by omega) L.hok
        exact ⟨by simp, by simp; omega,
          by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
             exact ⟨by omega, L.aux_lt (r := r) (by omega) L.hok⟩⟩
      have hact_wf : ∀ g ∈ L.activeCodes testLocalGs k, WellFormed L.W_tot g := fun g hg ↦ by
        rcases List.mem_append.mp hg with hg | hg
        · exact L.wellFormed_round testLocalGs htest hkT g hg
        · rw [List.mem_singleton] at hg; subst hg; exact (hcnot_cl _ (List.mem_cons_self ..)).2
      have hsplit_proj :
          projOutcomes (fun y : Fin L.W_tot → Bool ↦
              ∀ r : Fin (k + 1), y ⟨L.passBase + r.val, by have := r.2; omega⟩ = true) =
            projOutcomes (fun y : Fin L.W_tot → Bool ↦
              y ⟨L.passBase + k, by omega⟩ = true) ∘ₗ
            projOutcomes (fun y : Fin L.W_tot → Bool ↦
              ∀ r : Fin k, y ⟨L.passBase + r.val, by have := r.2; omega⟩ = true) := by
        apply LinearMap.ext; intro v; ext y
        simp only [LinearMap.comp_apply, projOutcomes_apply]
        have hiff : (∀ r : Fin (k + 1), y ⟨L.passBase + r.val, by have := r.2; omega⟩ = true) ↔
            (y ⟨L.passBase + k, by omega⟩ = true ∧
              ∀ r : Fin k, y ⟨L.passBase + r.val, by have := r.2; omega⟩ = true) := by
          constructor
          · intro h; exact ⟨h ⟨k, Nat.lt_succ_self k⟩, fun r ↦ h ⟨r.val, by omega⟩⟩
          · rintro ⟨hk', hr'⟩ r
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ r.2) with hlt | heq
            · exact hr' ⟨r.val, hlt⟩
            · rw [show (⟨L.passBase + r.val, by have := r.2; omega⟩ : Fin L.W_tot) =
                ⟨L.passBase + k, by omega⟩ from Fin.ext (by dsimp; omega)]
              exact hk'
        by_cases h1' : y ⟨L.passBase + k, by omega⟩ = true <;>
        by_cases h2' : ∀ r : Fin k, y ⟨L.passBase + r.val, by have := r.2; omega⟩ = true <;>
          simp [hiff, h1', h2']
      have hcomm_prev := projOutcomes_eval_ofCodes_comm hact_wf
        (P := fun y : Fin L.W_tot → Bool ↦
          ∀ r : Fin k, y ⟨L.passBase + r.val, by have := r.2; omega⟩ = true)
        (fun g hg y b ht ↦ by
          refine forall_congr' fun r ↦ ?_
          have hne : (⟨L.passBase + r.val, by have := r.2; omega⟩ : Fin L.W_tot) ≠
              ⟨target g, ht⟩ := by
            intro h; have hval := congrArg Fin.val h
            rcases List.mem_append.mp hg with hg | hg
            · obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
              have hwf₀ := htest g₀ hg₀
              have htg : target g₀ < L.W_H + L.W_aux := by
                rcases g₀ with ⟨_ | _, t, cs⟩ <;>
                  [exact hwf₀.2.2 t (List.mem_cons_self ..); exact hwf₀.1]
              dsimp only at hval; rw [relabelGate_target] at hval; have := r.2
              by_cases hlt : target g₀ < L.W_H
              · rw [roundMap_of_lt hlt] at hval; omega
              · rw [roundMap_of_ge (not_lt.mp hlt)] at hval
                have hap := L.aux_lt_passBase hkT (show target g₀ - L.W_H < L.W_aux by omega)
                omega
            · rw [List.mem_singleton] at hg; subst hg; simp at hval; have := r.2; omega
          rw [Function.update_of_ne hne])
      have hcopyK_comm_round :
          L.roundU testLocalGs k
              (Circuit.eval (Circuit.ofCodes L.W_tot copyK) (L.stepState testLocalGs bg₀ Φ₀ k)) =
            Circuit.eval (Circuit.ofCodes L.W_tot copyK)
              (L.roundU testLocalGs k (L.stepState testLocalGs bg₀ Φ₀ k)) := by
        change (L.roundU testLocalGs k).toLinearMap
            (Circuit.eval (Circuit.ofCodes L.W_tot copyK) (L.stepState testLocalGs bg₀ Φ₀ k)) =
          Circuit.eval (Circuit.ofCodes L.W_tot copyK)
            ((L.roundU testLocalGs k).toLinearMap (L.stepState testLocalGs bg₀ Φ₀ k))
        exact eval_ofCodes_comm_of_embed (L.eRound k hkT)
          (Circuit.eval (Circuit.ofCodes (L.W_H + L.W_aux) testLocalGs)).toLinearMap
          (L.roundU testLocalGs k).toLinearMap
          (fun bg φ ↦ L.roundU_apply_embedState htest hkT bg φ)
          hcopyK_wf
          (fun g hg w hw i hEq ↦ by
            obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg; have hrk := List.mem_range.mp hr
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            have hi := i.2
            have haux_le : (r + 1) * L.W_aux ≤ k * L.W_aux :=
              Nat.mul_le_mul_right L.W_aux (by omega)
            rw [Nat.add_mul, Nat.one_mul] at haux_le
            rcases hw with rfl | rfl
            · by_cases hlt : i.val < L.W_H
              · rw [L.eRound_apply_val_of_lt hkT hlt] at hEq; omega
              · rw [L.eRound_apply_val_of_ge hkT (not_lt.mp hlt)] at hEq
                have hap := L.aux_lt_passBase hkT (show i.val - L.W_H < L.W_aux by omega); omega
            · have hok := L.hok
              by_cases hlt : i.val < L.W_H
              · rw [L.eRound_apply_val_of_lt hkT hlt] at hEq; omega
              · rw [L.eRound_apply_val_of_ge hkT (not_lt.mp hlt)] at hEq; omega)
          (L.stepState testLocalGs bg₀ Φ₀ k)
      have hcnot_proj (u : Qubits L.W_tot)
          (hu : ∀ y, u.ofLp y ≠ 0 →
            y ⟨L.passBase + k, by omega⟩ = false) :
          projOutcomes (fun y : Fin L.W_tot → Bool ↦
              y ⟨L.passBase + k, by omega⟩ = true)
              (Circuit.eval (Circuit.ofCodes L.W_tot
                [(false, L.passBase + k, [L.auxBase + k * L.W_aux + L.okOff])]) u) =
            Circuit.eval (Circuit.ofCodes L.W_tot
                [(false, L.passBase + k, [L.auxBase + k * L.W_aux + L.okOff])])
              (projOutcomes (fun y : Fin L.W_tot → Bool ↦
                y ⟨L.auxBase + k * L.W_aux + L.okOff, L.aux_lt hkT L.hok⟩ = true) u) := by
        rw [← sum_smul_ket u, map_sum, map_sum, map_sum, map_sum]
        refine sum_congr rfl fun y _ ↦ ?_
        by_cases hy : u.ofLp y = 0
        · simp [hy]
        · rw [map_smul, map_smul, map_smul, map_smul, Circuit.eval_ofCodes_ket hcnot_cl]
          have hrun : classicalRun [(false, L.passBase + k, [L.auxBase + k * L.W_aux +
            L.okOff])] y =
              Function.update y ⟨L.passBase + k, by omega⟩
                (y ⟨L.auxBase + k * L.W_aux + L.okOff, L.aux_lt hkT L.hok⟩) := by
            refine funext_readBit fun c ↦ ?_
            rw [classicalRun_cons, classicalRun_nil, readBit_classicalStep]
            simp only [target_mk, controls_mk, List.all_cons, List.all_nil, Bool.and_true,
              show L.passBase + k < L.W_tot by omega, and_true,
              readBit_of_lt _ (L.aux_lt hkT L.hok)]
            by_cases hc : c = L.passBase + k
            · subst hc
              rw [readBit_of_lt (Function.update _ _ _) (by omega), Function.update_self,
                readBit_of_lt y (by omega), hu y hy, Bool.false_xor]
              simp
            · simp only [hc, decide_false, Bool.false_and, Bool.xor_false]
              by_cases hcW : c < L.W_tot
              · rw [readBit_of_lt _ hcW, readBit_of_lt _ hcW,
                  Function.update_of_ne fun h ↦ hc (congrArg Fin.val h)]
              · rw [readBit_of_le _ (not_lt.mp hcW), readBit_of_le _ (not_lt.mp hcW)]
          rw [hrun, projOutcomes_ket_eq, projOutcomes_ket_eq, Function.update_self]
          cases hb : y ⟨L.auxBase + k * L.W_aux + L.okOff, L.aux_lt hkT L.hok⟩
          · simp
          · simp [Circuit.eval_ofCodes_ket hcnot_cl, hrun, hb]
      have hpassk_zero : ∀ y,
          (Circuit.eval (Circuit.ofCodes L.W_tot copyK)
            (L.roundU testLocalGs k (L.stepState testLocalGs bg₀ Φ₀ k))).ofLp y ≠ 0 →
          y ⟨L.passBase + k, by omega⟩ = false := by
        have hround_p0 :=
          support_eval_ofCodes_of_invariant (L.wellFormed_round testLocalGs htest hkT)
          (P := fun z : Fin L.W_tot → Bool ↦
            z ⟨L.passBase + k, by omega⟩ = false)
          (fun g hg z b ht ↦ by
            obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
            have hwf₀ := htest g₀ hg₀
            have htg : target g₀ < L.W_H + L.W_aux := by
              rcases g₀ with ⟨_ | _, t, cs⟩ <;>
                [exact hwf₀.2.2 t (List.mem_cons_self ..); exact hwf₀.1]
            have hne : (⟨L.passBase + k, by omega⟩ : Fin L.W_tot) ≠
                ⟨target (relabelGate (roundMap L.hBase L.auxBase L.W_H L.W_aux k) g₀), ht⟩ := by
              intro h; have hval := congrArg Fin.val h
              dsimp only at hval; rw [relabelGate_target] at hval
              by_cases hlt : target g₀ < L.W_H
              · rw [roundMap_of_lt hlt] at hval; omega
              · rw [roundMap_of_ge (not_lt.mp hlt)] at hval
                have hap := L.aux_lt_passBase hkT (show target g₀ - L.W_H < L.W_aux by omega)
                omega
            rw [Function.update_of_ne hne])
          (fun z hz ↦ L.stepState_supp testLocalGs htest bg₀ hbg₀ Φ₀ k (by omega) z hz
            ⟨L.passBase + k, by omega⟩ (by dsimp; omega) (Or.inr (by
              have : k * L.W_aux ≤ L.T * L.W_aux := Nat.mul_le_mul_right L.W_aux (by omega)
              dsimp; omega)))
        exact support_eval_ofCodes_of_invariant hcopyK_wf
          (fun g hg z b ht ↦ by
            obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg; have := List.mem_range.mp hr
            have hne : (⟨L.passBase + k, by omega⟩ : Fin L.W_tot) ≠
                ⟨L.passBase + r, ht⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
            rw [Function.update_of_ne hne]) hround_p0
      have hcopyK_proj := projOutcomes_eval_ofCodes_comm hcopyK_wf
        (P := fun y : Fin L.W_tot → Bool ↦
          y ⟨L.auxBase + k * L.W_aux + L.okOff, L.aux_lt hkT L.hok⟩ = true)
        (fun g hg y b ht ↦ by
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg; have := List.mem_range.mp hr
          have hap := L.aux_lt_passBase hkT L.hok
          have hne : (⟨L.auxBase + k * L.W_aux + L.okOff, L.aux_lt hkT L.hok⟩ : Fin L.W_tot) ≠
              ⟨L.passBase + r, ht⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
          rw [Function.update_of_ne hne])
            (L.roundU testLocalGs k (L.stepState testLocalGs bg₀ Φ₀ k))
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.map_append,
        List.map_singleton, Circuit.ofCodes_append, Circuit.ofCodes_append,
        Quantum.Circuit.eval_append, Quantum.Circuit.eval_append, hsplit_proj,
        LinearMap.comp_apply, hcomm_prev, ih (by omega), L.eval_activeCodes_eq]
      change projOutcomes (fun y : Fin L.W_tot → Bool ↦
          y ⟨L.passBase + k, by omega⟩ = true)
          (Circuit.eval (Circuit.ofCodes L.W_tot [(false, L.passBase + k, [L.auxBase + k * L.W_aux +
            L.okOff])])
            (L.roundU testLocalGs k
              (Circuit.eval (Circuit.ofCodes L.W_tot copyK) (L.stepState testLocalGs bg₀ Φ₀ k)))) =
                _
      rw [hcopyK_comm_round, hcnot_proj _ hpassk_zero, hcopyK_proj,
        L.stepState_succ testLocalGs bg₀ Φ₀ hkT]
      rfl
  -- Combine `inact`, `prefix`, `suffix`, `andChain`, and `proj(advW = true)`:
  have hrange_split : List.range L.T =
      List.range tStar ++ (List.range (L.T - tStar)).map (tStar + ·) := by
    apply List.ext_getElem (by simp; omega)
    intro i hi1 hi2; rw [List.getElem_range]
    by_cases h : i < tStar
    · rw [List.getElem_append_left (by simp; omega), List.getElem_range]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_range, List.getElem_map, List.getElem_range]; omega
  change projOutcomes (fun y : Fin L.W_tot → Bool ↦ y ⟨L.advW, h8⟩ = true)
      (Circuit.eval (Circuit.ofCodes L.W_tot (andChainCodes L.passBase L.andBase L.advW L.T))
        (Circuit.eval
          (Circuit.ofCodes L.W_tot ((List.range L.T).flatMap (L.roundCodes testLocalGs)))
          (Circuit.eval (Circuit.ofCodes L.W_tot inactRevGs)
            (embedState L.eH (glue L.eT tBits bg₀) Φ₀)))) = _
  rw [hinact_eq, hrange_split, List.flatMap_append, Circuit.ofCodes_append,
    Quantum.Circuit.eval_append, (hprefix_eval tStar le_rfl).1,
    (hsuffix_eval (L.T - tStar) le_rfl).1]
  set preAnd := Circuit.eval (Circuit.ofCodes L.W_tot
      (((List.range (L.T - tStar)).map (tStar + ·)).flatMap (L.dummyCodes testLocalGs)))
    (Circuit.eval (Circuit.ofCodes L.W_tot flipCodes)
      (Circuit.eval (Circuit.ofCodes L.W_tot
        ((List.range tStar).flatMap (L.activeCodes testLocalGs)))
        (L.stepState testLocalGs bg₀ Φ₀ 0)))
  have hand_cl : IsClassical L.W_tot (andChainCodes L.passBase L.andBase L.advW L.T) :=
    isClassical_andChainCodes h6 h7 h8
  have hpreAnd_supp := (hsuffix_eval (L.T - tStar) le_rfl).2
  have hand_proj :
      projOutcomes (fun y : Fin L.W_tot → Bool ↦ y ⟨L.advW, h8⟩ = true)
          (Circuit.eval (Circuit.ofCodes L.W_tot (andChainCodes L.passBase L.andBase L.advW L.T))
            preAnd) =
        Circuit.eval (Circuit.ofCodes L.W_tot (andChainCodes L.passBase L.andBase L.advW L.T))
          (projOutcomes (fun y : Fin L.W_tot → Bool ↦
            ∀ r : Fin tStar, y ⟨L.passBase + r.val, by have := r.2; omega⟩ = true)
            preAnd) := by
    rw [← sum_smul_ket preAnd, map_sum, map_sum, map_sum, map_sum]
    refine sum_congr rfl fun y _ ↦ ?_
    by_cases hy : preAnd.ofLp y = 0
    · simp [hy]
    · rw [map_smul, map_smul, map_smul, map_smul, Circuit.eval_ofCodes_ket hand_cl,
        projOutcomes_ket_eq, projOutcomes_ket_eq]
      have hscr : ∀ w, L.andBase ≤ w → w ≤ L.advW → readBit y w = false := fun w hw1 hw2 ↦ by
        rw [readBit_of_lt _ (by omega)]; exact (hpreAnd_supp y hy).2.2.2 ⟨w, by omega⟩ hw1 hw2
      have hadv_val : readBit (classicalRun (andChainCodes L.passBase L.andBase L.advW L.T) y)
          L.advW = decide (∀ t < L.T, readBit y (L.passBase + t) = true) :=
        readBit_classicalRun_andChainCodes_advW h6 h7 h8 hscr
      rw [readBit_of_lt _ h8] at hadv_val
      have hiff : (classicalRun (andChainCodes L.passBase L.andBase L.advW L.T) y ⟨L.advW, h8⟩ =
            true) ↔
          (∀ r : Fin tStar, y ⟨L.passBase + r.val, by have := r.2; omega⟩ = true) := by
        rw [hadv_val, decide_eq_true_iff]
        constructor
        · intro h r
          simpa [readBit_of_lt _ (show L.passBase + r.val < L.W_tot by have := r.2; omega)]
            using h r.val (by have := r.2; omega)
        · intro h t ht
          rw [readBit_of_lt _ (by omega)]
          by_cases hlt : t < tStar
          · exact h ⟨t, hlt⟩
          · have h1' := (hpreAnd_supp y hy).2.1 (t - tStar) (by omega)
            simpa [show tStar + (t - tStar) = t by omega] using h1'
      by_cases hP : ∀ r : Fin tStar, y ⟨L.passBase + r.val, by have := r.2; omega⟩ = true
      · rw [ite_eq_left (hiff.mpr hP), ite_eq_left hP, Circuit.eval_ofCodes_ket hand_cl]
      · rw [ite_eq_right (mt hiff.mp hP), ite_eq_right hP, map_zero]
  rw [hand_proj]
  have hsufD_wf : ∀ g ∈ ((List.range (L.T - tStar)).map (tStar +
    ·)).flatMap (L.dummyCodes testLocalGs),
      WellFormed L.W_tot g := fun g hg ↦ by
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hg
    obtain ⟨r, ⟨j, hj, rfl⟩, hg⟩ := hg
    rcases List.mem_append.mp hg with hg | hg
    · exact L.wellFormed_dummy testLocalGs htest (by omega) g hg
    · rw [List.mem_singleton] at hg; subst hg; exact ⟨by simp, by simp, by simp; omega⟩
  have hcomm_suf := projOutcomes_eval_ofCodes_comm hsufD_wf
    (P := fun y : Fin L.W_tot → Bool ↦
      ∀ r : Fin tStar, y ⟨L.passBase + r.val, by have := r.2; omega⟩ = true)
    (fun g hg y b ht ↦ by
      refine forall_congr' fun r ↦ ?_
      have hne : (⟨L.passBase + r.val, by have := r.2; omega⟩ : Fin L.W_tot) ≠
          ⟨target g, ht⟩ := by
        intro h; have hval := congrArg Fin.val h
        simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hg
        obtain ⟨s, ⟨j, hj, rfl⟩, hg⟩ := hg
        rcases List.mem_append.mp hg with hg | hg
        · obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
          have hwf₀ := htest g₀ hg₀
          have htg : target g₀ < L.W_H + L.W_aux := by
            rcases g₀ with ⟨_ | _, t, cs⟩ <;>
              [exact hwf₀.2.2 t (List.mem_cons_self ..); exact hwf₀.1]
          dsimp only at hval; rw [relabelGate_target] at hval
          by_cases hlt : target g₀ < L.W_H
          · rw [L.dummyMap_of_lt hlt] at hval; omega
          · rw [L.dummyMap_of_ge (not_lt.mp hlt)] at hval
            have hap := L.aux_lt_passBase (r := tStar + j) (by omega)
              (show target g₀ - L.W_H < L.W_aux by omega)
            omega
        · rw [List.mem_singleton] at hg; subst hg; simp at hval; have := r.2; omega
      rw [Function.update_of_ne hne])
  have hcomm_fl := projOutcomes_eval_ofCodes_comm (fun g hg ↦ (hflip_cl g hg).2)
    (P := fun y : Fin L.W_tot → Bool ↦
      ∀ r : Fin tStar, y ⟨L.passBase + r.val, by have := r.2; omega⟩ = true)
    (fun g hg y b ht ↦ by
      refine forall_congr' fun r ↦ ?_
      have hne : (⟨L.passBase + r.val, by have := r.2; omega⟩ : Fin L.W_tot) ≠
          ⟨target g, ht⟩ := by
        intro h; have hval := congrArg Fin.val h
        rcases List.mem_append.mp hg with hg | hg <;>
        · obtain ⟨j, hj, rfl⟩ := mem_xorInCodes hg
          simp only [List.length_ofFn, target_mk] at hj hval; omega
      rw [Function.update_of_ne hne])
  dsimp only [preAnd]
  rw [hcomm_suf, hcomm_fl, hcopy_comm tStar le_rfl, L.eval_branchExtCodes_eq]

end Stage1Layout

end Papers.arxiv_2403_09994
