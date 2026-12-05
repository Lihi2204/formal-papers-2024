module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Samir Datta, Salman Faris, Asif
   Khan, "Revisiting Tree Canonization using polynomials", arXiv:2408.10338,
   https://arxiv.org/abs/2408.10338. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_10338.FormulaEvalLogSpaceBase

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredBind
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredLoop
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import Mathlib.Tactic.Linarith

/-!
# LogSpace Sub-routines for Balanced Arithmetic Formula DFS (§2)

This module proves deterministic logarithmic-space computability (`ComputableInSpace`) for all
sub-routines of the capped balanced Ben-Or–Cleve `3 × 3` matrix DFS transition (`splitNodeCap`,
`taskNumChildrenCap`, `taskChildCap`, `revBase6`, `followPathCap`, `mat3Mod`, `mat3MulMod`,
`elemMatMod`, `leafTaskMatModCap`, and `dfsStepSafe`).
-/

public section

namespace Papers.arxiv_2408_10338

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace Cslib.Complexity

/-! ### Part 1: LogSpace Compilation of the Balanced DFS Sub-routines -/

private theorem length_encEvalTask_le :
    ∃ c : ℕ, ∀ t : EvalTask, (encEvalTask t).length ≤
      c * ((encNat t.kind).length + (encNat t.u).length +
        (encOption encNat t.hole).length + (encNat t.i).length + (encNat t.j).length + 1) := by
  let encA := encPair (encPair encNat encNat)
    (encPair (encOption encNat) (encPair encBool (encPair encNat (encPair encNat encBool))))
  have hid : ComputableInSpace (fun x => x) encA encA fun x => (encA x).length :=
    of_inO (ComputableInO.of_eq (f := id) fun _ => rfl)
  have hmk := encEvalTask_mk_budget (fst' (fst' hid)) (snd' (fst' hid))
    (fst' (snd' hid)) (fst' (snd' (snd' hid)))
    (fst' (snd' (snd' (snd' hid)))) (fst' (snd' (snd' (snd' (snd' hid)))))
    (snd' (snd' (snd' (snd' (snd' hid)))))
  obtain ⟨c, hc⟩ := hmk.length_le
  refine ⟨16 * c + 16, fun t => ?_⟩
  have h := hc ((t.kind, t.u), (t.hole, (t.b, (t.i, (t.j, t.neg)))))
  have h1 : (encBool t.b).length = 1 := by simp
  have h2 : (encBool t.neg).length = 1 := by simp
  dsimp only [encA] at h
  simp only [length_encPair, h1, h2] at h
  nlinarith

/-- LogSpace bound helper `length_encMat3Nat_le`. -/
theorem length_encMat3Nat_le :
    ∃ c : ℕ, ∀ M : Mat3Nat, (encMat3Nat M).length ≤
      c * ((encNat M.a00).length + (encNat M.a01).length + (encNat M.a02).length +
        (encNat M.a10).length + (encNat M.a11).length + (encNat M.a12).length +
        (encNat M.a20).length + (encNat M.a21).length + (encNat M.a22).length + 1) := by
  let encRow := encPair encNat (encPair encNat encNat)
  let encA := encPair encRow (encPair encRow encRow)
  have hid : ComputableInSpace (fun x => x) encA encA fun x => (encA x).length :=
    of_inO (ComputableInO.of_eq (f := id) fun _ => rfl)
  have hr0 := fst' hid
  have hr1 := fst' (snd' hid)
  have hr2 := snd' (snd' hid)
  have hmk := encMat3Nat_mk_budget
    (fst' hr0) (fst' (snd' hr0)) (snd' (snd' hr0))
    (fst' hr1) (fst' (snd' hr1)) (snd' (snd' hr1))
    (fst' hr2) (fst' (snd' hr2)) (snd' (snd' hr2))
  obtain ⟨c, hc⟩ := hmk.length_le
  refine ⟨16 * c + 16, fun M => ?_⟩
  have h := hc ((M.a00, (M.a01, M.a02)), ((M.a10, (M.a11, M.a12)), (M.a20, (M.a21, M.a22))))
  dsimp only [encA, encRow] at h
  simp only [length_encPair] at h
  nlinarith

/-- LogSpace bound helper `length_encDFSState_le`. -/
theorem length_encDFSState_le :
    ∃ c : ℕ, ∀ s : DFSState, (encDFSState s).length ≤
      c * ((encNat s.path).length + (encMat3Nat s.acc).length + 1) := by
  let encA := encPair encNat (encPair encBool encMat3Nat)
  have hid : ComputableInSpace (fun x => x) encA encA fun x => (encA x).length :=
    of_inO (ComputableInO.of_eq (f := id) fun _ => rfl)
  have hmk := encDFSState_mk_budget (fst' hid) (fst' (snd' hid)) (snd' (snd' hid))
  obtain ⟨c, hc⟩ := hmk.length_le
  refine ⟨8 * c + 8, fun s => ?_⟩
  have h := hc (s.path, (s.goingUp, s.acc))
  have hb : (encBool s.goingUp).length = 1 := by simp
  dsimp only [encA] at h
  simp only [length_encPair, hb] at h
  nlinarith

private theorem splitStepCap_inSpace :
    ComputableInSpace
      (fun q : ((ℕ × ℕ) × Option ℕ) × List FormulaNode => splitStepCap q.2 q.1.1.1 q.1.2 q.1.1.2)
      (encPair (encPair (encPair encNat encNat) (encOption encNat)) encFormula) (encOption encNat)
      fun q => (encPair (encPair encNat encNat) (encOption encNat) q.1).length +
        Nat.log2 (encFormula q.2).length := by
  let encS := encPair (encPair encNat encNat) (encOption encNat)
  have hlogQ : (fun q : ((ℕ × ℕ) × Option ℕ) × List FormulaNode =>
      Nat.log2 (encPair encS encFormula q).length) ≼
      fun q => (encS q.1).length + Nat.log2 (encFormula q.2).length :=
    ⟨4, fun q => by have := log2_encPair_le encS encFormula q; dsimp only; omega⟩
  have hreg : ComputableInSpace (fun q : ((ℕ × ℕ) × Option ℕ) × List FormulaNode => q.1)
      (encPair encS encFormula) encS
      fun q => (encS q.1).length + Nat.log2 (encFormula q.2).length :=
    computableInLogSpace_to_inSpace (ComputableInLogSpace.fst encS encFormula) hlogQ
      ⟨1, fun _ => by dsimp only; omega⟩
  have hu := fst' (fst' hreg)
  have hcur := snd' (fst' hreg)
  have hh := snd' hreg
  have hcomp : ∀ {f : ℕ × List FormulaNode → ℕ},
      ComputableInSpace f (encPair encNat encFormula) encNat
        (fun p => (encNat p.1).length + Nat.log2 (encFormula p.2).length) →
      ∀ {idx : ((ℕ × ℕ) × Option ℕ) × List FormulaNode → ℕ},
      ComputableInSpace idx (encPair encS encFormula) encNat
        (fun q => (encS q.1).length + Nat.log2 (encFormula q.2).length) →
      ComputableInSpace (fun q => f (idx q, q.2)) (encPair encS encFormula) encNat
        (fun q => (encS q.1).length + Nat.log2 (encFormula q.2).length) := by
    intro f hf idx hidx
    exact (ComputableInSpace.bindWith
      (Sg := fun q => (encS q.1).length + Nat.log2 (encFormula q.2).length) hidx
      ((hf.comp_logSpace_context
        (f := fun r : ℕ × (((ℕ × ℕ) × Option ℕ) × List FormulaNode) => (r.1, r.2.2))
        (S := fun q => 2 * (encS q.1).length + Nat.log2 (encFormula q.2).length + 2)
        (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
          ((ComputableInLogSpace.snd _ _).comp' (ComputableInLogSpace.snd _ _)))
        ⟨1, fun _ => by dsimp only; omega⟩
        (fun q => log2_encPair_le encS encFormula q)).weaken
        ⟨4, fun _ => by dsimp only; omega⟩)).weaken
      ⟨6, fun q => by have := log2_encPair_le encS encFormula q; dsimp only; omega⟩
  have hop := hcomp nodeOpCap_inSpace hcur
  have hl := budget_natSucc hcur
  have hr := hcomp nodeRightCap_inSpace hcur
  have hls := hcomp nodeSubSizeCap_inSpace hl
  have hrs := hcomp nodeSubSizeCap_inSpace hr
  have hus := hcomp nodeSubSizeCap_inSpace hu
  have hv := budget_optionGetD 0 hh
  have hvs := hcomp nodeSubSizeCap_inSpace hv
  have hseg := budget_natSub hus hvs
  have hc := budget_ite (budget_natLt hv hr) hl hr
  have hcs := hcomp nodeSubSizeCap_inSpace hc
  have hnoneBranch := budget_ite (budget_finite (encC := encBool) Bool.not (budget_natLt hls hrs))
    (budget_ite (budget_natLt hus (budget_natMul (budget_const 2) hls))
      (budget_optionSome hl) (budget_const none))
    (budget_ite (budget_natLt hus (budget_natMul (budget_const 2) hrs))
      (budget_optionSome hr) (budget_const none))
  have hsomeBranch := budget_ite (budget_natEq hcur hv) (budget_const none)
    (budget_ite (budget_natLt hseg (budget_natMul (budget_const 2) (budget_natSub hcs hvs)))
      (budget_optionSome hc) (budget_const none))
  have hopInt := budget_boolOr (budget_boolOr (budget_natEq hop (budget_const 1))
    (budget_natEq hop (budget_const 2))) (budget_natEq hop (budget_const 3))
  refine (budget_ite hopInt (budget_ite (budget_optionIsSome hh) hsomeBranch hnoneBranch)
    (budget_const none)).of_enc_eq fun q => ?_
  simp only [splitStepCap_apply]
  by_cases h123 : nodeOpCap q.2 q.1.1.2 = 1 ∨ nodeOpCap q.2 q.1.1.2 = 2 ∨
      nodeOpCap q.2 q.1.1.2 = 3
  · have h123b : ((decide (nodeOpCap q.2 q.1.1.2 = 1) || decide (nodeOpCap q.2 q.1.1.2 = 2)) ||
        decide (nodeOpCap q.2 q.1.1.2 = 3)) = true := by
      rcases h123 with h | h | h <;> simp [h]
    simp only [h123, h123b, ↓reduceIte]
    cases q.1.2 with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      by_cases hge : nodeSubSizeCap q.2 (q.1.1.2 + 1) ≥
        nodeSubSizeCap q.2 (nodeRightCap q.2 q.1.1.2)
      · have hnotlt : ¬nodeSubSizeCap q.2 (q.1.1.2 + 1) <
            nodeSubSizeCap q.2 (nodeRightCap q.2 q.1.1.2) := by omega
        simp only [hge, hnotlt, decide_false, Bool.not_false, ↓reduceIte]
        by_cases hgt : 2 * nodeSubSizeCap q.2 (q.1.1.2 + 1) > nodeSubSizeCap q.2 q.1.1.1 <;>
          simp [hgt]
      · have hlt : nodeSubSizeCap q.2 (q.1.1.2 + 1) <
            nodeSubSizeCap q.2 (nodeRightCap q.2 q.1.1.2) := by omega
        simp only [hge, hlt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hgt : 2 * nodeSubSizeCap q.2 (nodeRightCap q.2 q.1.1.2) >
            nodeSubSizeCap q.2 q.1.1.1 <;> simp [hgt]
    | some v =>
      simp only [Option.isSome_some, Option.getD_some, ↓reduceIte]
      by_cases heq : q.1.1.2 = v
      · simp [heq]
      · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hside : v < nodeRightCap q.2 q.1.1.2 <;> simp [hside]
  · have h123b : ((decide (nodeOpCap q.2 q.1.1.2 = 1) || decide (nodeOpCap q.2 q.1.1.2 = 2)) ||
        decide (nodeOpCap q.2 q.1.1.2 = 3)) = false := by
      have ha : nodeOpCap q.2 q.1.1.2 ≠ 1 := fun e => h123 (Or.inl e)
      have hb : nodeOpCap q.2 q.1.1.2 ≠ 2 := fun e => h123 (Or.inr (Or.inl e))
      have hc' : nodeOpCap q.2 q.1.1.2 ≠ 3 := fun e => h123 (Or.inr (Or.inr e))
      simp [ha, hb, hc']
    simp [h123, h123b]

private theorem splitNodeCap_inSpace :
    ComputableInSpace
      (fun p : (ℕ × Option ℕ) × List FormulaNode => splitNodeCap p.2 p.1.1 p.1.2)
      (encPair (encPair encNat (encOption encNat)) encFormula) encNat
      fun p => (encPair encNat (encOption encNat) p.1).length +
        Nat.log2 (encFormula p.2).length := by
  let encU := encPair encNat (encOption encNat)
  let encP := encPair encU encFormula
  obtain ⟨cl, hcl⟩ := formulaLen_inSpace.length_le
  let step : (ℕ × ℕ) × ((ℕ × Option ℕ) × List FormulaNode) → Option (ℕ × ℕ) := fun q =>
    if 0 < q.1.1 then
      match splitStepCap q.2.2 q.2.1.1 q.2.1.2 q.1.2 with
      | none => some (0, q.1.2)
      | some nxt => some (q.1.1 - 1, nxt)
    else none
  have hstep : ComputableInSpace step (encPair (encPair encNat encNat) encP)
      (encOption (encPair encNat encNat))
      fun q => (encPair encNat encNat q.1).length +
        ((encU q.2.1).length + Nat.log2 (encFormula q.2.2).length) := by
    have hlogQ : (fun q : (ℕ × ℕ) × ((ℕ × Option ℕ) × List FormulaNode) =>
        Nat.log2 (encPair (encPair encNat encNat) encP q).length) ≼
        fun q => (encPair encNat encNat q.1).length +
          ((encU q.2.1).length + Nat.log2 (encFormula q.2.2).length) :=
      ⟨4, fun q => by
        have h1 := log2_encPair_le (encPair encNat encNat) encP q
        have h2 := log2_encPair_le encU encFormula q.2
        dsimp only [encP] at h1 h2 ⊢; omega⟩
    have hreg : ComputableInSpace (fun q : (ℕ × ℕ) × ((ℕ × Option ℕ) × List FormulaNode) => q.1)
        (encPair (encPair encNat encNat) encP) (encPair encNat encNat)
        fun q => (encPair encNat encNat q.1).length +
          ((encU q.2.1).length + Nat.log2 (encFormula q.2.2).length) :=
      computableInLogSpace_to_inSpace (ComputableInLogSpace.fst _ _) hlogQ
        ⟨1, fun _ => by dsimp only; omega⟩
    have hfuel := fst' hreg
    have hcur := snd' hreg
    have hnxt : ComputableInSpace
        (fun q : (ℕ × ℕ) × ((ℕ × Option ℕ) × List FormulaNode) =>
          splitStepCap q.2.2 q.2.1.1 q.2.1.2 q.1.2)
        (encPair (encPair encNat encNat) encP) (encOption encNat)
        fun q => (encPair encNat encNat q.1).length +
          ((encU q.2.1).length + Nat.log2 (encFormula q.2.2).length) :=
      (splitStepCap_inSpace.comp_logSpace_context
        (f := fun q : (ℕ × ℕ) × ((ℕ × Option ℕ) × List FormulaNode) =>
          (((q.2.1.1, q.1.2), q.2.1.2), q.2.2))
        (S := fun p => 2 * (encU p.1).length + Nat.log2 (encFormula p.2).length + 2)
        (ComputableInLogSpace.pair
          (ComputableInLogSpace.pair
            (ComputableInLogSpace.pair
              ((ComputableInLogSpace.fst encNat _).comp'
                ((ComputableInLogSpace.fst encU encFormula).comp' (ComputableInLogSpace.snd _ _)))
              ((ComputableInLogSpace.snd encNat encNat).comp' (ComputableInLogSpace.fst _ _)))
            ((ComputableInLogSpace.snd encNat _).comp'
              ((ComputableInLogSpace.fst encU encFormula).comp' (ComputableInLogSpace.snd _ _))))
          ((ComputableInLogSpace.snd encU encFormula).comp' (ComputableInLogSpace.snd _ _)))
        ⟨4, fun q => by
          dsimp only [encU, encP]
          simp only [length_encPair]
          omega⟩
        (fun p => log2_encPair_le encU encFormula p)).weaken
        ⟨6, fun _ => by dsimp only; omega⟩
    refine (budget_ite (budget_natLt (budget_const 0) hfuel)
      (budget_ite (budget_optionIsSome hnxt)
        (budget_optionSome (budget_prod (budget_natPred hfuel) (budget_optionGetD 0 hnxt)))
        (budget_optionSome (budget_prod (budget_const 0) hcur)))
      (budget_const none)).of_enc_eq fun q => ?_
    simp only [step]
    by_cases h : 0 < q.1.1
    · simp only [h, decide_true, ↓reduceIte]
      cases splitStepCap q.2.2 q.2.1.1 q.2.1.2 q.1.2 <;> simp
    · simp [h]
  have hlogP : (fun p : (ℕ × Option ℕ) × List FormulaNode => Nat.log2 (encP p).length) ≼
      fun p => (encU p.1).length + Nat.log2 (encFormula p.2).length :=
    ⟨4, fun p => by have := log2_encPair_le encU encFormula p; dsimp only [encP]; omega⟩
  have hlen : ComputableInSpace (fun p : (ℕ × Option ℕ) × List FormulaNode => p.2.length)
      encP encNat fun p => (encU p.1).length + Nat.log2 (encFormula p.2).length :=
    computableInLogSpace_to_inSpace
      (formulaLen_inSpace.computableInLogSpace.comp' (ComputableInLogSpace.snd encU encFormula))
      hlogP ⟨cl, fun p => by have := hcl p.2; dsimp only; nlinarith⟩
  have hu : ComputableInSpace (fun p : (ℕ × Option ℕ) × List FormulaNode => p.1.1)
      encP encNat fun p => (encU p.1).length + Nat.log2 (encFormula p.2).length :=
    computableInLogSpace_to_inSpace
      ((ComputableInLogSpace.fst encNat _).comp' (ComputableInLogSpace.fst encU encFormula))
      hlogP ⟨1, fun p => by dsimp only [encU]; simp only [length_encPair]; omega⟩
  have hinit : ComputableInSpace
      (fun p : (ℕ × Option ℕ) × List FormulaNode => (p.2.length, p.1.1)) encP
      (encPair encNat encNat)
      fun p => (encU p.1).length + Nat.log2 (encFormula p.2).length :=
    budget_prod hlen hu
  let Inv (p : (ℕ × Option ℕ) × List FormulaNode) (m : ℕ) (st : ℕ × ℕ) : Prop :=
    m = st.1 ∧ st.1 ≤ p.2.length ∧
    splitWalkCap p.2 p.1.1 p.1.2 st.1 st.2 = splitWalkCap p.2 p.1.1 p.1.2 p.2.length p.1.1 ∧
    st.2 ≤ p.1.1 + (p.2.length - st.1) + (p.2.length + 1)
  have hloop := ComputableInSpace.loopWith_of_invariant
    (Inv := Inv) (step := step) (init := fun p => (p.2.length, p.1.1))
    (f := fun p => (0, splitWalkCap p.2 p.1.1 p.1.2 p.2.length p.1.1))
    (S := fun p => (encU p.1).length + Nat.log2 (encFormula p.2).length)
    (B := fun p => (4 * cl + 12) * ((encU p.1).length + Nat.log2 (encFormula p.2).length + 1))
    hinit hstep
    (fun p => ⟨p.2.length, rfl, le_rfl, rfl, by omega⟩)
    (fun p m st st' ⟨hm, hle, hwalk, hbd⟩ hst => by
      simp only [step] at hst
      by_cases hpos : 0 < st.1
      · simp only [hpos, ↓reduceIte] at hst
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        rw [hk] at hwalk
        simp only [splitWalkCap_succ] at hwalk
        cases hsp : splitStepCap p.2 p.1.1 p.1.2 st.2 with
        | none =>
          simp only [hsp, Option.some.injEq] at hst hwalk
          subst hst
          exact ⟨0, by omega, rfl, Nat.zero_le _, hwalk, by omega⟩
        | some nxt =>
          simp only [hsp, Option.some.injEq] at hst hwalk
          subst hst
          have hnxt := splitStepCap_le hsp
          refine ⟨st.1 - 1, by omega, rfl, by omega, ?_, by omega⟩
          rwa [show st.1 - 1 = k by omega]
      · simp [hpos] at hst)
    (fun p m st ⟨_, _, hwalk, _⟩ hstop => by
      simp only [step] at hstop
      have h0 : st.1 = 0 := by
        by_contra hne
        have hpos : 0 < st.1 := Nat.pos_of_ne_zero hne
        simp only [hpos, ↓reduceIte] at hstop
        cases hsp : splitStepCap p.2 p.1.1 p.1.2 st.2 <;> simp [hsp] at hstop
      rw [h0] at hwalk
      exact Prod.ext h0 hwalk)
    (fun p m st ⟨_, hle, _, hbd⟩ => by
      have h1 : (encNat st.1).length ≤ cl * (Nat.log2 (encFormula p.2).length + 1) :=
        (length_encNat_mono hle).trans (hcl p.2)
      have h2 : st.2 ≤ p.1.1 + 2 * p.2.length + 1 := by omega
      have h3 : (encNat st.2).length ≤ (encNat p.1.1).length + (encNat p.2.length).length + 4 := by
        have hle_max : st.2 ≤ 4 * (max p.1.1 p.2.length + 1) := by omega
        have h4 := length_encNat_mono hle_max
        have hmul4 : (encNat (4 * (max p.1.1 p.2.length + 1))).length ≤
            (encNat (max p.1.1 p.2.length + 1)).length + 2 := by
          have : (encNat (4 * (max p.1.1 p.2.length + 1))).length =
              (4 * (max p.1.1 p.2.length + 1)).size := by
            simp [encNat_apply, Nat.size_eq_bits_len]
          have : (encNat (max p.1.1 p.2.length + 1)).length =
              (max p.1.1 p.2.length + 1).size := by
            simp [encNat_apply, Nat.size_eq_bits_len]
          have hpow : 4 * (max p.1.1 p.2.length + 1) <
              2 ^ ((max p.1.1 p.2.length + 1).size + 2) := by
            have := Nat.lt_size_self (max p.1.1 p.2.length + 1)
            rw [pow_add]; omega
          have := Nat.size_le.mpr hpow
          omega
        have hsucc : (encNat (max p.1.1 p.2.length + 1)).length ≤
            (encNat (max p.1.1 p.2.length)).length + 1 := by
          have hpow : max p.1.1 p.2.length + 1 < 2 ^ ((max p.1.1 p.2.length).size + 1) := by
            have := Nat.lt_size_self (max p.1.1 p.2.length)
            rw [pow_succ]; omega
          simpa [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le.mpr hpow
        have hmax : (encNat (max p.1.1 p.2.length)).length ≤
            (encNat p.1.1).length + (encNat p.2.length).length := by
          rcases le_total p.1.1 p.2.length with h | h
          · rw [max_eq_right h]; omega
          · rw [max_eq_left h]; omega
        omega
      have hu_le : (encNat p.1.1).length ≤ (encU p.1).length := by
        dsimp only [encU]; simp only [length_encPair]; omega
      have hlen_bd := hcl p.2
      dsimp only
      simp only [length_encPair]
      nlinarith)
  have hwalk : ComputableInSpace
      (fun p : (ℕ × Option ℕ) × List FormulaNode => splitWalkCap p.2 p.1.1 p.1.2 p.2.length p.1.1)
      encP encNat fun p => (encU p.1).length + Nat.log2 (encFormula p.2).length :=
    (snd' hloop).weaken ⟨4 * cl + 20, fun p => by
      have hlog := log2_encPair_le encU encFormula p
      dsimp only [encP]; nlinarith⟩
  have hlen1 := budget_natSucc hlen
  refine (budget_ite (budget_natLt hwalk hlen1) hwalk hlen1).of_enc_eq fun p => ?_
  rw [splitNodeCap_apply]
  by_cases h : splitWalkCap p.2 p.1.1 p.1.2 p.2.length p.1.1 < p.2.length + 1
  · simp [h, Nat.min_eq_left h.le]
  · simp [h, Nat.min_eq_right (Nat.le_of_not_lt h)]

private theorem taskNumChildrenCap_inSpace :
    ComputableInSpace (fun p : EvalTask × List FormulaNode => taskNumChildrenCap p.2 p.1)
      (encPair encEvalTask encFormula) encNat
      fun p => (encEvalTask p.1).length + Nat.log2 (encFormula p.2).length := by
  have hlogP : (fun p : EvalTask × List FormulaNode =>
      Nat.log2 (encPair encEvalTask encFormula p).length) ≼
      fun p => (encEvalTask p.1).length + Nat.log2 (encFormula p.2).length :=
    ⟨4, fun p => by have := log2_encPair_le encEvalTask encFormula p; dsimp only; omega⟩
  have ht : ComputableInSpace (fun p : EvalTask × List FormulaNode => p.1)
      (encPair encEvalTask encFormula) encEvalTask
      fun p => (encEvalTask p.1).length + Nat.log2 (encFormula p.2).length :=
    computableInLogSpace_to_inSpace (ComputableInLogSpace.fst _ _) hlogP
      ⟨1, fun _ => by dsimp only; omega⟩
  have hkind := encEvalTask_kind_budget ht
  have hu := encEvalTask_u_budget ht
  have hhole := encEvalTask_hole_budget ht
  have hop : ComputableInSpace (fun p : EvalTask × List FormulaNode => nodeOpCap p.2 p.1.u)
      (encPair encEvalTask encFormula) encNat
      fun p => (encEvalTask p.1).length + Nat.log2 (encFormula p.2).length :=
    (nodeOpCap_inSpace.comp_logSpace_context
      (f := fun p : EvalTask × List FormulaNode => (p.1.u, p.2))
      (S := fun F => Nat.log2 (encFormula F).length)
      (ComputableInLogSpace.pair
        (encEvalTask_u_logSpace.comp' (ComputableInLogSpace.fst _ _))
        (ComputableInLogSpace.snd _ _))
      ⟨1, fun p => by
        have := encEvalTask_u_length_le p.1
        dsimp only; omega⟩
      (fun _ => le_rfl)).weaken ⟨2, fun _ => by dsimp only; omega⟩
  have hsplit : ComputableInSpace
      (fun p : EvalTask × List FormulaNode => splitNodeCap p.2 p.1.u p.1.hole)
      (encPair encEvalTask encFormula) encNat
      fun p => (encEvalTask p.1).length + Nat.log2 (encFormula p.2).length :=
    (splitNodeCap_inSpace.comp_logSpace_context
      (f := fun p : EvalTask × List FormulaNode => ((p.1.u, p.1.hole), p.2))
      (S := fun F => Nat.log2 (encFormula F).length)
      (ComputableInLogSpace.pair
        (ComputableInLogSpace.pair
          (encEvalTask_u_logSpace.comp' (ComputableInLogSpace.fst _ _))
          (encEvalTask_hole_logSpace.comp' (ComputableInLogSpace.fst _ _)))
        (ComputableInLogSpace.snd _ _))
      ⟨4, fun p => by
        have h1 := encEvalTask_u_length_le p.1
        have h2 := encEvalTask_hole_length_le p.1
        dsimp only; simp only [length_encPair]; omega⟩
      (fun _ => le_rfl)).weaken ⟨4, fun _ => by dsimp only; omega⟩
  have hholeEq := budget_boolAnd (budget_optionIsSome hhole)
    (budget_natEq (budget_optionGetD 0 hhole) hu)
  have h04 := budget_boolOr (budget_natEq hop (budget_const 0)) (budget_natEq hop (budget_const 4))
  have hres : ComputableInSpace _ (encPair encEvalTask encFormula) encNat
      fun p => (encEvalTask p.1).length + Nat.log2 (encFormula p.2).length :=
    budget_ite (budget_natEq hkind (budget_const 0))
      (budget_ite hholeEq (budget_const 0)
        (budget_ite h04 (budget_const 0)
          (budget_ite (budget_natEq hsplit hu) (budget_const 1) (budget_const 5))))
      (budget_ite (budget_natEq hkind (budget_const 1)) (budget_const 2)
        (budget_ite (budget_natEq hop (budget_const 3)) (budget_const 4) (budget_const 2)))
  refine hres.of_enc_eq fun p => ?_
  simp only [taskNumChildrenCap_apply]
  by_cases hk0 : p.1.kind = 0
  · simp only [hk0, decide_true, ↓reduceIte]
    cases hh : p.1.hole with
    | none =>
      simp only [Option.isSome_none, Bool.false_and, Bool.false_eq_true, reduceCtorEq, ↓reduceIte]
      by_cases h0 : nodeOpCap p.2 p.1.u = 0 ∨ nodeOpCap p.2 p.1.u = 4
      · rcases h0 with h | h <;> simp [h]
      · have ha : nodeOpCap p.2 p.1.u ≠ 0 := fun e => h0 (Or.inl e)
        have hb : nodeOpCap p.2 p.1.u ≠ 4 := fun e => h0 (Or.inr e)
        simp only [ha, hb, decide_false, Bool.or_self, Bool.false_eq_true, or_self, ↓reduceIte]
        by_cases hs : splitNodeCap p.2 p.1.u none = p.1.u <;> simp [hs]
    | some v =>
      simp only [Option.isSome_some, Option.getD_some, Bool.true_and, Option.some.injEq]
      by_cases hv : v = p.1.u
      · simp [hv]
      · simp only [hv, decide_false, ↓reduceIte]
        by_cases h0 : nodeOpCap p.2 p.1.u = 0 ∨ nodeOpCap p.2 p.1.u = 4
        · rcases h0 with h | h <;> simp [h]
        · have ha : nodeOpCap p.2 p.1.u ≠ 0 := fun e => h0 (Or.inl e)
          have hb : nodeOpCap p.2 p.1.u ≠ 4 := fun e => h0 (Or.inr e)
          simp only [ha, hb, decide_false, Bool.or_self, Bool.false_eq_true, or_self, ↓reduceIte]
          by_cases hs : splitNodeCap p.2 p.1.u (some v) = p.1.u <;> simp [hs]
  · simp only [hk0, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hk1 : p.1.kind = 1
    · simp [hk1]
    · simp only [hk1, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : nodeOpCap p.2 p.1.u = 3 <;> simp [h3]

private theorem taskChildCap_inSpace :
    ComputableInSpace
      (fun p : (EvalTask × ℕ) × List FormulaNode => taskChildCap p.2 p.1.1 p.1.2)
      (encPair (encPair encEvalTask encNat) encFormula) encEvalTask
      fun p => (encPair encEvalTask encNat p.1).length + Nat.log2 (encFormula p.2).length := by
  let encS := encPair encEvalTask encNat
  obtain ⟨cl, hcl⟩ := formulaLen_inSpace.length_le
  have hlogP : (fun p : (EvalTask × ℕ) × List FormulaNode =>
      Nat.log2 (encPair encS encFormula p).length) ≼
      fun p => (encS p.1).length + Nat.log2 (encFormula p.2).length :=
    ⟨4, fun p => by have := log2_encPair_le encS encFormula p; dsimp only; omega⟩
  have hreg : ComputableInSpace (fun p : (EvalTask × ℕ) × List FormulaNode => p.1)
      (encPair encS encFormula) encS
      fun p => (encS p.1).length + Nat.log2 (encFormula p.2).length :=
    computableInLogSpace_to_inSpace (ComputableInLogSpace.fst _ _) hlogP
      ⟨1, fun _ => by dsimp only; omega⟩
  have hlen : ComputableInSpace (fun p : (EvalTask × ℕ) × List FormulaNode => p.2.length)
      (encPair encS encFormula) encNat
      fun p => (encS p.1).length + Nat.log2 (encFormula p.2).length :=
    computableInLogSpace_to_inSpace
      (formulaLen_inSpace.computableInLogSpace.comp' (ComputableInLogSpace.snd _ _)) hlogP
      ⟨cl, fun p => by have := hcl p.2; dsimp only; nlinarith⟩
  have ht := fst' hreg
  have hc := snd' hreg
  have hkind := encEvalTask_kind_budget ht
  have hu := encEvalTask_u_budget ht
  have hhole := encEvalTask_hole_budget ht
  have hb := encEvalTask_b_budget ht
  have hi := encEvalTask_i_budget ht
  have hj := encEvalTask_j_budget ht
  have hneg := encEvalTask_neg_budget ht
  have hnotNeg := budget_finite (encC := encBool) Bool.not hneg
  have hk3 := budget_natSub (budget_natSub (budget_const 3) hi) hj
  have hop : ComputableInSpace (fun p : (EvalTask × ℕ) × List FormulaNode => nodeOpCap p.2 p.1.1.u)
      (encPair encS encFormula) encNat
      fun p => (encS p.1).length + Nat.log2 (encFormula p.2).length :=
    (nodeOpCap_inSpace.comp_logSpace_context
      (f := fun p : (EvalTask × ℕ) × List FormulaNode => (p.1.1.u, p.2))
      (S := fun F => Nat.log2 (encFormula F).length)
      (ComputableInLogSpace.pair
        (encEvalTask_u_logSpace.comp'
          ((ComputableInLogSpace.fst encEvalTask encNat).comp' (ComputableInLogSpace.fst _ _)))
        (ComputableInLogSpace.snd _ _))
      ⟨1, fun p => by
        have h1 := encEvalTask_u_length_le p.1.1
        dsimp only [encS]; simp only [length_encPair]; omega⟩
      (fun _ => le_rfl)).weaken ⟨2, fun _ => by dsimp only [encS]; omega⟩
  have hrc : ComputableInSpace
      (fun p : (EvalTask × ℕ) × List FormulaNode => nodeRightCap p.2 p.1.1.u)
      (encPair encS encFormula) encNat
      fun p => (encS p.1).length + Nat.log2 (encFormula p.2).length :=
    (nodeRightCap_inSpace.comp_logSpace_context
      (f := fun p : (EvalTask × ℕ) × List FormulaNode => (p.1.1.u, p.2))
      (S := fun F => Nat.log2 (encFormula F).length)
      (ComputableInLogSpace.pair
        (encEvalTask_u_logSpace.comp'
          ((ComputableInLogSpace.fst encEvalTask encNat).comp' (ComputableInLogSpace.fst _ _)))
        (ComputableInLogSpace.snd _ _))
      ⟨1, fun p => by
        have h1 := encEvalTask_u_length_le p.1.1
        dsimp only [encS]; simp only [length_encPair]; omega⟩
      (fun _ => le_rfl)).weaken ⟨2, fun _ => by dsimp only [encS]; omega⟩
  have hsplit : ComputableInSpace
      (fun p : (EvalTask × ℕ) × List FormulaNode => splitNodeCap p.2 p.1.1.u p.1.1.hole)
      (encPair encS encFormula) encNat
      fun p => (encS p.1).length + Nat.log2 (encFormula p.2).length :=
    (splitNodeCap_inSpace.comp_logSpace_context
      (f := fun p : (EvalTask × ℕ) × List FormulaNode => ((p.1.1.u, p.1.1.hole), p.2))
      (S := fun F => Nat.log2 (encFormula F).length)
      (ComputableInLogSpace.pair
        (ComputableInLogSpace.pair
          (encEvalTask_u_logSpace.comp'
            ((ComputableInLogSpace.fst encEvalTask encNat).comp' (ComputableInLogSpace.fst _ _)))
          (encEvalTask_hole_logSpace.comp'
            ((ComputableInLogSpace.fst encEvalTask encNat).comp' (ComputableInLogSpace.fst _ _))))
        (ComputableInLogSpace.snd _ _))
      ⟨4, fun p => by
        have h1 := encEvalTask_u_length_le p.1.1
        have h2 := encEvalTask_hole_length_le p.1.1
        dsimp only [encS]; simp only [length_encPair]; omega⟩
      (fun _ => le_rfl)).weaken ⟨4, fun _ => by dsimp only [encS]; omega⟩
  have hsomeP := budget_optionSome hsplit
  have hk0_eq := encEvalTask_mk_budget (budget_const 2) hu hhole hb hi hj hneg
  have hk0_0 := encEvalTask_mk_budget (budget_const 0) hu hsomeP (budget_const false) hi hj hneg
  have hk0_1 := encEvalTask_mk_budget (budget_const 1) hu hsomeP (budget_const false) hi hk3 hneg
  have hk0_2 := encEvalTask_mk_budget (budget_const 2) hsplit hhole hb hk3 hj (budget_const false)
  have hk0_3 := encEvalTask_mk_budget (budget_const 1) hu hsomeP (budget_const false) hi hk3 hnotNeg
  have hk0_4 := encEvalTask_mk_budget (budget_const 2) hsplit hhole hb hk3 hj (budget_const true)
  have hk0_branch := budget_ite (budget_natEq hsplit hu) hk0_eq
    (budget_ite (budget_natEq hc (budget_const 0)) hk0_0
      (budget_ite (budget_natEq hc (budget_const 1)) hk0_1
        (budget_ite (budget_natEq hc (budget_const 2)) hk0_2
          (budget_ite (budget_natEq hc (budget_const 3)) hk0_3 hk0_4))))
  have hk1_branch := budget_ite (budget_natEq hc (budget_const 0))
    (encEvalTask_mk_budget (budget_const 0) hu hhole (budget_const true) hi hj hneg)
    (encEvalTask_mk_budget (budget_const 0) hu hhole (budget_const false) hi hj hnotNeg)
  have hu1 := budget_natSucc hu
  have hlen1 := budget_natSucc hlen
  have hl := budget_ite (budget_natLt hu1 hlen1) hu1 hlen1
  have hv := budget_optionGetD 0 hhole
  have hisSome := budget_optionIsSome hhole
  have hltR := budget_natLt hv hrc
  have hhL := budget_ite (budget_boolAnd hisSome hltR) hhole (budget_const none)
  have hhR := budget_ite (budget_boolAnd hisSome (budget_finite (encC := encBool) Bool.not hltR))
    hhole (budget_const none)
  have hop1_branch := budget_ite (budget_natEq hc (budget_const 0))
    (encEvalTask_mk_budget (budget_const 0) hl hhL hb hi hj hneg)
    (encEvalTask_mk_budget (budget_const 0) hrc hhR hb hi hj hneg)
  have hop2_branch := budget_ite (budget_natEq hc (budget_const 0))
    (encEvalTask_mk_budget (budget_const 0) hl hhL hb hi hj hneg)
    (encEvalTask_mk_budget (budget_const 0) hrc hhR hb hi hj hnotNeg)
  have hop3_branch := budget_ite (budget_natEq hc (budget_const 0))
    (encEvalTask_mk_budget (budget_const 0) hl hhL hb hi hk3 hneg)
    (budget_ite (budget_natEq hc (budget_const 1))
      (encEvalTask_mk_budget (budget_const 0) hrc hhR hb hk3 hj (budget_const false))
      (budget_ite (budget_natEq hc (budget_const 2))
        (encEvalTask_mk_budget (budget_const 0) hl hhL hb hi hk3 hnotNeg)
        (encEvalTask_mk_budget (budget_const 0) hrc hhR hb hk3 hj (budget_const true))))
  have hk2_branch := budget_ite (budget_natEq hop (budget_const 1)) hop1_branch
    (budget_ite (budget_natEq hop (budget_const 2)) hop2_branch hop3_branch)
  refine (budget_ite (budget_natEq hkind (budget_const 0)) hk0_branch
    (budget_ite (budget_natEq hkind (budget_const 1)) hk1_branch hk2_branch)).of_enc_eq fun p => ?_
  congr 1
  simp only [taskChildCap_apply, thirdIdx_eq]
  by_cases hk0 : p.1.1.kind = 0
  · simp only [hk0, decide_true, ↓reduceIte]
    by_cases hs : splitNodeCap p.2 p.1.1.u p.1.1.hole = p.1.1.u
    · simp [hs]
    · simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte]
      rcases p.1.2 with _ | _ | _ | _ | c <;> simp
  · simp only [hk0, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hk1 : p.1.1.kind = 1
    · simp only [hk1, decide_true, ↓reduceIte]
      rcases p.1.2 with _ | c <;> simp
    · simp only [hk1, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hl_eq : (if decide (p.1.1.u + 1 < p.2.length + 1) = true then p.1.1.u + 1
          else p.2.length + 1) = min (p.1.1.u + 1) (p.2.length + 1) := by
        by_cases h : p.1.1.u + 1 < p.2.length + 1
        · simp [h, Nat.min_eq_left h.le]
        · simp [h, Nat.min_eq_right (Nat.le_of_not_lt h)]
      have hhL_eq : (if (p.1.1.hole.isSome && decide (p.1.1.hole.getD 0 < nodeRightCap p.2 p.1.1.u))
          = true then p.1.1.hole else none) =
          match p.1.1.hole with
          | some v => if v < nodeRightCap p.2 p.1.1.u then some v else none
          | none => none := by
        cases p.1.1.hole with
        | none => simp
        | some v => by_cases h : v < nodeRightCap p.2 p.1.1.u <;> simp [h]
      have hhR_eq : (if (p.1.1.hole.isSome &&
            !decide (p.1.1.hole.getD 0 < nodeRightCap p.2 p.1.1.u))
          = true then p.1.1.hole else none) =
          match p.1.1.hole with
          | some v => if v < nodeRightCap p.2 p.1.1.u then none else some v
          | none => none := by
        cases p.1.1.hole with
        | none => simp
        | some v => by_cases h : v < nodeRightCap p.2 p.1.1.u <;> simp [h]
      by_cases h1 : nodeOpCap p.2 p.1.1.u = 1
      · simp only [h1, decide_true, ↓reduceIte, hl_eq, hhL_eq, hhR_eq]
        rcases p.1.2 with _ | c <;> simp only [Nat.succ_ne_zero, decide_true, decide_false,
          Bool.false_eq_true, ↓reduceIte] <;> rfl
      · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : nodeOpCap p.2 p.1.1.u = 2
        · simp only [h2, decide_true, ↓reduceIte, hl_eq, hhL_eq, hhR_eq]
          rcases p.1.2 with _ | c <;> simp only [Nat.succ_ne_zero, decide_true, decide_false,
            Bool.false_eq_true, ↓reduceIte] <;> rfl
        · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte, hl_eq, hhL_eq, hhR_eq]
          rcases p.1.2 with _ | _ | _ | c <;>
            simp only [Nat.succ_ne_zero, Nat.reduceAdd, Nat.reduceEqDiff, decide_true, decide_false,
              Bool.false_eq_true, ↓reduceIte] <;> rfl

/-! ### Part 2: Base-6 Path Reversal, `followPathCap`, Matrix Ops, and `dfsStepSafe` -/

private def revBase6Aux : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, rev, len => (rev, len)
  | q + 1, rev, len => revBase6Aux ((q + 1) / 6) (6 * rev + (q + 1) % 6) (len + 1)
termination_by q => q
decreasing_by omega

private def revBase6 (p : ℕ) : ℕ × ℕ := revBase6Aux p 0 0

private def applyRevDigits (F : List FormulaNode) : ℕ → ℕ → EvalTask → EvalTask
  | 0, _, t => t
  | len + 1, rev, t => applyRevDigits F len (rev / 6) (taskChildCap F t (rev % 6 - 1))

private theorem applyRevDigits_revBase6Aux (F : List FormulaNode) :
    ∀ p rev len t,
      applyRevDigits F (revBase6Aux p rev len).2 (revBase6Aux p rev len).1 t =
        applyRevDigits F len rev ((pathDigits p).foldl (taskChildCap F) t) := by
  intro p
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro rev len t
    cases p with
    | zero => simp [revBase6Aux, pathDigits_zero]
    | succ q =>
      rw [revBase6Aux, pathDigits_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [ih ((q + 1) / 6) (by omega) (6 * rev + (q + 1) % 6) (len + 1) t]
      simp only [applyRevDigits]
      have hdiv : (6 * rev + (q + 1) % 6) / 6 = rev := by omega
      have hmod : (6 * rev + (q + 1) % 6) % 6 = (q + 1) % 6 := by omega
      rw [hdiv, hmod]

private theorem applyRevDigits_revBase6 (F : List FormulaNode) (p : ℕ) :
    applyRevDigits F (revBase6 p).2 (revBase6 p).1 rootTask = followPathCap F rootTask p := by
  simpa [revBase6, followPathCap_apply, applyRevDigits] using
    applyRevDigits_revBase6Aux F p 0 0 rootTask

private theorem pow_six_le_encNat_bound {x p : ℕ} (hx : x ≤ 6 * p + 1) :
    (encNat x).length ≤ (encNat p).length + 3 := by
  have h1 := length_encNat_mono hx
  have hlt : 6 * p + 1 < 2 ^ (p.size + 3) := by
    have hp := Nat.lt_size_self p
    have hpow : 2 ^ (p.size + 3) = 8 * 2 ^ p.size := by rw [pow_add]; ring
    omega
  have hsz : (6 * p + 1).size ≤ p.size + 3 := Nat.size_le.mpr hlt
  have hlen1 : (encNat (6 * p + 1)).length = (6 * p + 1).size := by
    simp [encNat_apply, Nat.size_eq_bits_len]
  have hlen2 : (encNat p).length = p.size := by
    simp [encNat_apply, Nat.size_eq_bits_len]
  omega

private theorem le_six_pow (n : ℕ) : n ≤ 6 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    have : 1 ≤ 6 ^ n := Nat.one_le_pow n 6 (by omega)
    omega

private theorem revBase6_inSpace :
    ComputableInSpace revBase6 encNat (encPair encNat encNat) fun p => (encNat p).length := by
  let step : ((ℕ × ℕ) × ℕ) × ℕ → Option ((ℕ × ℕ) × ℕ) := fun s =>
    if 0 < s.1.1.1 then
      some ((s.1.1.1 / 6, 6 * s.1.1.2 + s.1.1.1 % 6), s.1.2 + 1)
    else none
  let encSt := encPair (encPair encNat encNat) encNat
  have hstep : ComputableInSpace step (encPair encSt encNat) (encOption encSt)
      fun s => (encSt s.1).length + (encNat s.2).length := by
    have hlogS : (fun s : ((ℕ × ℕ) × ℕ) × ℕ => Nat.log2 (encPair encSt encNat s).length) ≼
        fun s => (encSt s.1).length + (encNat s.2).length :=
      ⟨4, fun s => by
        have h1 := log2_encPair_le encSt encNat s
        have h2 := Nat.log2_le_self (encNat s.2).length
        dsimp only; omega⟩
    have hreg : ComputableInSpace (fun s : ((ℕ × ℕ) × ℕ) × ℕ => s.1) (encPair encSt encNat) encSt
        fun s => (encSt s.1).length + (encNat s.2).length :=
      computableInLogSpace_to_inSpace (ComputableInLogSpace.fst _ _) hlogS
        ⟨1, fun _ => by dsimp only; omega⟩
    have hq := fst' (fst' hreg)
    have hrev := snd' (fst' hreg)
    have hlen := snd' hreg
    refine (budget_ite (budget_natLt (budget_const 0) hq)
      (budget_optionSome (budget_prod
        (budget_prod (budget_natDiv hq (budget_const 6))
          (budget_natAdd (budget_natMul (budget_const 6) hrev) (budget_natMod hq (budget_const 6))))
        (budget_natSucc hlen)))
      (budget_const (encB := encOption encSt) none)).of_enc_eq fun s => by
      by_cases h : 0 < s.1.1.1 <;> simp [step, h, encSt]
  have hinit : ComputableInSpace (fun p : ℕ => ((p, 0), 0)) encNat encSt
      fun p => (encNat p).length := by
    have hid : ComputableInSpace (fun p : ℕ => p) encNat encNat fun p => (encNat p).length :=
      of_inO (ComputableInO.of_eq (f := id) fun _ => rfl)
    exact budget_prod (budget_prod hid (budget_const 0)) (budget_const 0)
  let Inv (p : ℕ) (m : ℕ) (st : (ℕ × ℕ) × ℕ) : Prop :=
    m = st.1.1 ∧ st.1.1 ≤ p ∧ st.1.2 < 6 ^ st.2 ∧ st.1.1 * 6 ^ st.2 ≤ p ∧
    6 ^ st.2 ≤ 6 * p + 1 ∧ revBase6Aux st.1.1 st.1.2 st.2 = revBase6 p
  have hloop := ComputableInSpace.loopWith_of_invariant (Inv := Inv) (step := step)
    (init := fun p => ((p, 0), 0))
    (f := fun p => ((0, (revBase6 p).1), (revBase6 p).2))
    (S := fun p => (encNat p).length)
    (B := fun p => 24 * ((encNat p).length + 1))
    hinit hstep
    (fun p => ⟨p, rfl, le_rfl, by simp, by simp, by simp, rfl⟩)
    (fun p m st st' ⟨hm, hqle, hrevlt, hprod, hpow, haux⟩ hst => by
      simp only [step] at hst
      by_cases hpos : 0 < st.1.1
      · simp only [hpos, ↓reduceIte, Option.some.injEq] at hst
        subst hst
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        rw [hk, revBase6Aux] at haux
        refine ⟨st.1.1 / 6, by omega, rfl, (Nat.div_le_self _ _).trans hqle, ?_, ?_, ?_, ?_⟩
        · rw [pow_succ']
          have : st.1.1 % 6 < 6 := Nat.mod_lt _ (by omega)
          nlinarith
        · rw [pow_succ']
          have h1 : st.1.1 / 6 * 6 ≤ st.1.1 := Nat.div_mul_le_self _ _
          calc st.1.1 / 6 * (6 * 6 ^ st.2) = (st.1.1 / 6 * 6) * 6 ^ st.2 := by ring
            _ ≤ st.1.1 * 6 ^ st.2 := Nat.mul_le_mul_right _ h1
            _ ≤ p := hprod
        · rw [pow_succ']
          have h1 : 6 ^ st.2 ≤ st.1.1 * 6 ^ st.2 := Nat.le_mul_of_pos_left _ hpos
          omega
        · rwa [hk]
      · simp [hpos] at hst)
    (fun p m st ⟨_, _, _, _, _, haux⟩ hstop => by
      simp only [step] at hstop
      have h0 : st.1.1 = 0 := by
        by_contra hne; simp [Nat.pos_of_ne_zero hne] at hstop
      rcases st with ⟨⟨a, b⟩, c⟩
      dsimp only at h0 haux
      subst h0
      rw [revBase6Aux] at haux
      have h1 : b = (revBase6 p).1 := congrArg Prod.fst haux
      have h2 : c = (revBase6 p).2 := congrArg Prod.snd haux
      rw [h1, h2])
    (fun p m st ⟨_, hqle, hrevlt, _, hpow, _⟩ => by
      have h1 : (encNat st.1.1).length ≤ (encNat p).length := length_encNat_mono hqle
      have h2 : (encNat st.1.2).length ≤ (encNat p).length + 3 :=
        pow_six_le_encNat_bound (by omega)
      have h3 : (encNat st.2).length ≤ (encNat p).length + 3 :=
        pow_six_le_encNat_bound ((le_six_pow st.2).trans hpow)
      dsimp only [encSt]
      simp only [length_encPair]
      omega)
  exact (budget_prod (snd' (fst' hloop)) (snd' hloop)).weaken ⟨30, fun p => by
    have := Nat.log2_le_self (encNat p).length
    dsimp only; omega⟩

private theorem followPathCap_inSpace :
    ComputableInSpace (fun p : ℕ × List FormulaNode => followPathCap p.2 rootTask p.1)
      (encPair encNat encFormula) encEvalTask
      fun p => (encNat p.1).length + Nat.log2 (encFormula p.2).length := by
  let encSt := encPair (encPair encNat encNat) encEvalTask
  let encP := encPair encNat encFormula
  obtain ⟨cl, hcl⟩ := formulaLen_inSpace.length_le
  obtain ⟨ct, hct⟩ := length_encEvalTask_le
  obtain ⟨cr, hcr⟩ := revBase6_inSpace.length_le
  let step : ((ℕ × ℕ) × EvalTask) × (ℕ × List FormulaNode) → Option ((ℕ × ℕ) × EvalTask) :=
    fun q =>
      if 0 < q.1.1.2 then
        some ((q.1.1.1 / 6, q.1.1.2 - 1), taskChildCap q.2.2 q.1.2 (q.1.1.1 % 6 - 1))
      else if 0 < q.1.1.1 then
        some ((0, 0), q.1.2)
      else none
  have hstep : ComputableInSpace step (encPair encSt encP) (encOption encSt)
      fun q => (encSt q.1).length + ((encNat q.2.1).length +
        Nat.log2 (encFormula q.2.2).length) := by
    have hlogQ : (fun q : ((ℕ × ℕ) × EvalTask) × (ℕ × List FormulaNode) =>
        Nat.log2 (encPair encSt encP q).length) ≼
        fun q => (encSt q.1).length + ((encNat q.2.1).length +
          Nat.log2 (encFormula q.2.2).length) :=
      ⟨4, fun q => by
        have h1 := log2_encPair_le encSt encP q
        have h2 := log2_encPair_le encNat encFormula q.2
        dsimp only [encP] at h1 h2 ⊢; omega⟩
    have hreg : ComputableInSpace (fun q : ((ℕ × ℕ) × EvalTask) × (ℕ × List FormulaNode) => q.1)
        (encPair encSt encP) encSt
        fun q => (encSt q.1).length + ((encNat q.2.1).length +
          Nat.log2 (encFormula q.2.2).length) :=
      computableInLogSpace_to_inSpace (ComputableInLogSpace.fst _ _) hlogQ
        ⟨1, fun _ => by dsimp only; omega⟩
    have hrev := fst' (fst' hreg)
    have hlen := snd' (fst' hreg)
    have ht := snd' hreg
    have hdigit := budget_natPred (budget_natMod hrev (budget_const 6))
    have hchild : ComputableInSpace
        (fun q : ((ℕ × ℕ) × EvalTask) × (ℕ × List FormulaNode) =>
          taskChildCap q.2.2 q.1.2 (q.1.1.1 % 6 - 1))
        (encPair encSt encP) encEvalTask
        fun q => (encSt q.1).length + ((encNat q.2.1).length +
          Nat.log2 (encFormula q.2.2).length) :=
      (ComputableInSpace.bindWith
        (Sg := fun q => (encSt q.1).length +
          ((encNat q.2.1).length + Nat.log2 (encFormula q.2.2).length)) hdigit
        ((taskChildCap_inSpace.comp_logSpace_context
          (f := fun r : ℕ × (((ℕ × ℕ) × EvalTask) × (ℕ × List FormulaNode)) =>
            ((r.2.1.2, r.1), r.2.2.2))
          (S := fun q => 2 * (encSt q.1).length +
            (2 * (encNat q.2.1).length + Nat.log2 (encFormula q.2.2).length) + 4)
          (ComputableInLogSpace.pair
            (ComputableInLogSpace.pair
              ((ComputableInLogSpace.snd (encPair encNat encNat) encEvalTask).comp'
                ((ComputableInLogSpace.fst encSt encP).comp' (ComputableInLogSpace.snd _ _)))
              (ComputableInLogSpace.fst _ _))
            ((ComputableInLogSpace.snd encNat encFormula).comp'
              ((ComputableInLogSpace.snd encSt encP).comp' (ComputableInLogSpace.snd _ _))))
          ⟨4, fun r => by
            dsimp only [encSt]
            simp only [length_encPair]
            omega⟩
          (fun q => by
            have h1 := log2_encPair_le encSt encP q
            have h2 := log2_encPair_le encNat encFormula q.2
            dsimp only [encP] at h1 h2 ⊢; omega)).weaken ⟨6, fun _ => by dsimp only; omega⟩)).weaken
        ⟨12, fun q => by
          have h1 := log2_encPair_le encSt encP q
          have h2 := log2_encPair_le encNat encFormula q.2
          dsimp only [encP] at h1 h2 ⊢; omega⟩
    refine (budget_ite (budget_natLt (budget_const 0) hlen)
      (budget_optionSome (budget_prod
        (budget_prod (budget_natDiv hrev (budget_const 6)) (budget_natPred hlen)) hchild))
      (budget_ite (budget_natLt (budget_const 0) hrev)
        (budget_optionSome (budget_prod (budget_const (0, 0)) ht))
        (budget_const (encB := encOption encSt) none))).of_enc_eq fun q => by
      by_cases h1 : 0 < q.1.1.2
      · simp [step, h1, encSt]
      · by_cases h2 : 0 < q.1.1.1 <;> simp [step, h1, h2, encSt]
  have hlogP : (fun p : ℕ × List FormulaNode => Nat.log2 (encP p).length) ≼
      fun p => (encNat p.1).length + Nat.log2 (encFormula p.2).length :=
    ⟨4, fun p => by have := log2_encPair_le encNat encFormula p; dsimp only [encP]; omega⟩
  have hp : ComputableInSpace (fun p : ℕ × List FormulaNode => p.1) encP encNat
      fun p => (encNat p.1).length + Nat.log2 (encFormula p.2).length :=
    computableInLogSpace_to_inSpace (ComputableInLogSpace.fst encNat encFormula) hlogP
      ⟨1, fun _ => by dsimp only; omega⟩
  have hinit : ComputableInSpace (fun p : ℕ × List FormulaNode => (revBase6 p.1, rootTask))
      encP encSt fun p => (encNat p.1).length + Nat.log2 (encFormula p.2).length :=
    budget_prod (budget_comp_linear revBase6_inSpace hp) (budget_const rootTask)
  let Inv (p : ℕ × List FormulaNode) (m : ℕ) (st : (ℕ × ℕ) × EvalTask) : Prop :=
    m = st.1.2 + (if 0 < st.1.1 then 1 else 0) ∧
    st.1.1 ≤ (revBase6 p.1).1 ∧ st.1.2 ≤ (revBase6 p.1).2 ∧
    TaskBounded p.2 st.2 ∧
    applyRevDigits p.2 st.1.2 st.1.1 st.2 = followPathCap p.2 rootTask p.1
  have hloop := ComputableInSpace.loopWith_of_invariant (Inv := Inv) (step := step)
    (init := fun p => (revBase6 p.1, rootTask))
    (f := fun p => ((0, 0), followPathCap p.2 rootTask p.1))
    (S := fun p => (encNat p.1).length + Nat.log2 (encFormula p.2).length)
    (B := fun p => (8 * cr + 16 * ct * (cl + 4) + 60) *
      ((encNat p.1).length + Nat.log2 (encFormula p.2).length + 1))
    hinit hstep
    (fun p => ⟨(revBase6 p.1).2 + (if 0 < (revBase6 p.1).1 then 1 else 0),
      rfl, le_rfl, le_rfl, taskBounded_rootTask p.2, applyRevDigits_revBase6 p.2 p.1⟩)
    (fun p m st st' ⟨hm, hrevle, hlenle, htb, happ⟩ hst => by
      simp only [step] at hst
      by_cases hpos : 0 < st.1.2
      · simp only [hpos, ↓reduceIte, Option.some.injEq] at hst
        subst hst
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        rw [hk, applyRevDigits] at happ
        refine ⟨(st.1.2 - 1) + (if 0 < st.1.1 / 6 then 1 else 0), ?_, rfl,
          (Nat.div_le_self _ _).trans hrevle, by dsimp only; omega, taskChildCap_bounds htb _, ?_⟩
        · rw [hm]
          by_cases h1 : 0 < st.1.1 / 6
          · have h2 : 0 < st.1.1 := by omega
            simp [h1, h2]; omega
          · by_cases h2 : 0 < st.1.1 <;> simp [h1, h2]; omega
        · rwa [show st.1.2 - 1 = k by omega]
      · simp only [hpos, ↓reduceIte] at hst
        by_cases hrpos : 0 < st.1.1
        · simp only [hrpos, ↓reduceIte, Option.some.injEq] at hst
          subst hst
          have h0 : st.1.2 = 0 := by omega
          rw [h0] at happ
          exact ⟨0, by simp [hrpos, hm, h0], rfl, Nat.zero_le _, Nat.zero_le _, htb, happ⟩
        · simp [hrpos] at hst)
    (fun p m st ⟨_, _, _, _, happ⟩ hstop => by
      simp only [step] at hstop
      have h0 : st.1.2 = 0 := by
        by_contra hne; simp [Nat.pos_of_ne_zero hne] at hstop
      have hr0 : st.1.1 = 0 := by
        by_contra hne; simp [h0, Nat.pos_of_ne_zero hne] at hstop
      rw [h0] at happ
      exact Prod.ext (Prod.ext hr0 h0) happ)
    (fun p m st ⟨_, hrevle, hlenle, ⟨hk, hi, hj, hu, hh⟩, _⟩ => by
      have hr_bd := hcr p.1
      simp only [length_encPair] at hr_bd
      have h1 : (encNat st.1.1).length ≤ (encNat (revBase6 p.1).1).length :=
        length_encNat_mono hrevle
      have h2 : (encNat st.1.2).length ≤ (encNat (revBase6 p.1).2).length :=
        length_encNat_mono hlenle
      have hlen1 : (encNat (p.2.length + 1)).length ≤ (encNat p.2.length).length + 1 := by
        have hpow : p.2.length + 1 < 2 ^ (p.2.length.size + 1) := by
          have := Nat.lt_size_self p.2.length; rw [pow_succ]; omega
        simpa [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le.mpr hpow
      have hfl : (encNat p.2.length).length ≤ cl * (Nat.log2 (encFormula p.2).length + 1) := hcl p.2
      have hku : (encNat st.2.kind).length ≤ 2 :=
        (length_encNat_mono hk).trans (by decide)
      have hiu : (encNat st.2.i).length ≤ 2 :=
        (length_encNat_mono hi).trans (by decide)
      have hju : (encNat st.2.j).length ≤ 2 :=
        (length_encNat_mono hj).trans (by decide)
      have huu : (encNat st.2.u).length ≤ (encNat p.2.length).length + 1 :=
        (length_encNat_mono hu).trans hlen1
      have hhu : (encOption encNat st.2.hole).length ≤ (encNat p.2.length).length + 2 := by
        cases h : st.2.hole with
        | none => simp
        | some v =>
          have hv := length_encNat_mono (hh v h)
          simp only [encOption_some, List.length_cons]
          omega
      have ht_bd := hct st.2
      have ht_le : (encEvalTask st.2).length ≤
          ct * (2 * cl * (Nat.log2 (encFormula p.2).length + 1) + 10) := by
        refine ht_bd.trans (Nat.mul_le_mul_left ct ?_)
        nlinarith
      have hnn1 : 0 ≤ ct * cl := Nat.zero_le _
      have hnn2 : 0 ≤ ct * (Nat.log2 (encFormula p.2).length + 1) := Nat.zero_le _
      have hnn3 : 0 ≤ ct * cl * (encNat p.1).length := Nat.zero_le _
      dsimp only [encSt]
      simp only [length_encPair]
      nlinarith)
  exact (snd' hloop).weaken ⟨8 * cr + 16 * ct * (cl + 4) + 70, fun p => by
    have hlog := log2_encPair_le encNat encFormula p
    dsimp only [encP]; nlinarith⟩

private theorem mat3MulMod_inSpace :
    ComputableInSpace
      (fun p : (Mat3Nat × Mat3Nat) × ℕ => mat3MulMod p.2 p.1.1 p.1.2)
      (encPair (encPair encMat3Nat encMat3Nat) encNat) encMat3Nat
      fun p => (encPair (encPair encMat3Nat encMat3Nat) encNat p).length := by
  let encA := encPair (encPair encMat3Nat encMat3Nat) encNat
  have hid : ComputableInSpace (fun x => x) encA encA fun x => (encA x).length :=
    of_inO (ComputableInO.of_eq (f := id) fun _ => rfl)
  have hA := fst' (fst' hid)
  have hB := snd' (fst' hid)
  have hm := snd' hid
  have dot {fa0 fa1 fa2 fb0 fb1 fb2 : (Mat3Nat × Mat3Nat) × ℕ → ℕ}
      (a0 : ComputableInSpace fa0 encA encNat fun x => (encA x).length)
      (a1 : ComputableInSpace fa1 encA encNat fun x => (encA x).length)
      (a2 : ComputableInSpace fa2 encA encNat fun x => (encA x).length)
      (b0 : ComputableInSpace fb0 encA encNat fun x => (encA x).length)
      (b1 : ComputableInSpace fb1 encA encNat fun x => (encA x).length)
      (b2 : ComputableInSpace fb2 encA encNat fun x => (encA x).length) :=
    budget_natMod
      (budget_natAdd (budget_natAdd (budget_natMul a0 b0) (budget_natMul a1 b1))
        (budget_natMul a2 b2)) hm
  have a00 := encMat3Nat_a00_budget hA; have a01 := encMat3Nat_a01_budget hA
  have a02 := encMat3Nat_a02_budget hA; have a10 := encMat3Nat_a10_budget hA
  have a11 := encMat3Nat_a11_budget hA; have a12 := encMat3Nat_a12_budget hA
  have a20 := encMat3Nat_a20_budget hA; have a21 := encMat3Nat_a21_budget hA
  have a22 := encMat3Nat_a22_budget hA
  have b00 := encMat3Nat_a00_budget hB; have b01 := encMat3Nat_a01_budget hB
  have b02 := encMat3Nat_a02_budget hB; have b10 := encMat3Nat_a10_budget hB
  have b11 := encMat3Nat_a11_budget hB; have b12 := encMat3Nat_a12_budget hB
  have b20 := encMat3Nat_a20_budget hB; have b21 := encMat3Nat_a21_budget hB
  have b22 := encMat3Nat_a22_budget hB
  exact (encMat3Nat_mk_budget
    (dot a00 a01 a02 b00 b10 b20) (dot a00 a01 a02 b01 b11 b21) (dot a00 a01 a02 b02 b12 b22)
    (dot a10 a11 a12 b00 b10 b20) (dot a10 a11 a12 b01 b11 b21) (dot a10 a11 a12 b02 b12 b22)
    (dot a20 a21 a22 b00 b10 b20) (dot a20 a21 a22 b01 b11 b21) (dot a20 a21 a22 b02 b12 b22)
  ).of_enc_eq fun _ => rfl

/-- LogSpace bound helper `mat3Mod_inSpace`. -/
theorem mat3Mod_inSpace :
    ComputableInSpace (fun p : ℕ × Mat3Nat => mat3Mod p.1 p.2)
      (encPair encNat encMat3Nat) encMat3Nat
      fun p => (encPair encNat encMat3Nat p).length := by
  let encA := encPair encNat encMat3Nat
  have hid : ComputableInSpace (fun x => x) encA encA fun x => (encA x).length :=
    of_inO (ComputableInO.of_eq (f := id) fun _ => rfl)
  have hm := fst' hid
  have hM := snd' hid
  exact (encMat3Nat_mk_budget
    (budget_natMod (encMat3Nat_a00_budget hM) hm)
    (budget_natMod (encMat3Nat_a01_budget hM) hm)
    (budget_natMod (encMat3Nat_a02_budget hM) hm)
    (budget_natMod (encMat3Nat_a10_budget hM) hm)
    (budget_natMod (encMat3Nat_a11_budget hM) hm)
    (budget_natMod (encMat3Nat_a12_budget hM) hm)
    (budget_natMod (encMat3Nat_a20_budget hM) hm)
    (budget_natMod (encMat3Nat_a21_budget hM) hm)
    (budget_natMod (encMat3Nat_a22_budget hM) hm)).of_enc_eq fun _ => rfl

private theorem elemMatMod_inSpace :
    ComputableInSpace
      (fun p : ((ℕ × ℕ) × (ℕ × Bool)) × ℕ => elemMatMod p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair (encPair encNat encNat) (encPair encNat encBool)) encNat) encMat3Nat
      fun p =>
        (encPair (encPair (encPair encNat encNat) (encPair encNat encBool)) encNat p).length := by
  let encA := encPair (encPair (encPair encNat encNat) (encPair encNat encBool)) encNat
  have hid : ComputableInSpace (fun x => x) encA encA fun x => (encA x).length :=
    of_inO (ComputableInO.of_eq (f := id) fun _ => rfl)
  have hm := fst' (fst' (fst' hid))
  have hi := snd' (fst' (fst' hid))
  have hj := fst' (snd' (fst' hid))
  have hneg := snd' (snd' (fst' hid))
  have hv := snd' hid
  have hr := budget_natMod hv hm
  have hval := budget_ite hneg
    (budget_ite (budget_natEq hr (budget_const 0)) (budget_const 0) (budget_natSub hm hr)) hr
  have h1 := budget_natMod (budget_const 1) hm
  have entry (r c : ℕ) :=
    budget_ite (budget_boolAnd (budget_natEq hi (budget_const r))
      (budget_natEq hj (budget_const c)))
      hval (budget_const 0)
  refine (encMat3Nat_mk_budget
    h1 (entry 0 1) (entry 0 2)
    (entry 1 0) h1 (entry 1 2)
    (entry 2 0) (entry 2 1) h1).of_enc_eq fun p => ?_
  congr 1
  have hval_eq :
      (if p.1.2.2 = true then
          if decide (p.2 % p.1.1.1 = 0) = true then 0 else p.1.1.1 - p.2 % p.1.1.1
        else p.2 % p.1.1.1) =
      (if p.1.2.2 = true then (p.1.1.1 -
        p.2 % p.1.1.1) % p.1.1.1 else p.2 % p.1.1.1) % p.1.1.1 := by
    cases p.1.2.2
    · simp
    · simp only [↓reduceIte, decide_eq_true_eq]
      rcases Nat.eq_zero_or_pos p.1.1.1 with hm0 | hmpos
      · simp [hm0]
      · have hlt : p.2 % p.1.1.1 < p.1.1.1 := Nat.mod_lt _ hmpos
        by_cases hr0 : p.2 % p.1.1.1 = 0
        · simp [hr0]
        · simp only [hr0, ↓reduceIte]
          have hsub : p.1.1.1 - p.2 % p.1.1.1 < p.1.1.1 := by omega
          rw [Nat.mod_eq_of_lt hsub, Nat.mod_eq_of_lt hsub]
  have hentry (r c : ℕ) :
      (if (decide (p.1.1.2 = r) && decide (p.1.2.1 = c)) = true then
        if p.1.2.2 = true then if decide (p.2 % p.1.1.1 = 0) =
          true then 0 else p.1.1.1 - p.2 % p.1.1.1
        else p.2 % p.1.1.1
      else 0) =
      (if p.1.1.2 = r ∧ p.1.2.1 = c then
        if p.1.2.2 = true then (p.1.1.1 - p.2 % p.1.1.1) % p.1.1.1 else p.2 % p.1.1.1
      else 0) % p.1.1.1 := by
    by_cases h : p.1.1.2 = r ∧ p.1.2.1 = c
    · simp only [h, decide_true, Bool.and_self, ↓reduceIte]
      exact hval_eq
    · have hb : (decide (p.1.1.2 = r) && decide (p.1.2.1 = c)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        by_cases h1 : p.1.1.2 = r
        · exact Or.inr fun h2 => h ⟨h1, h2⟩
        · exact Or.inl h1
      simp [h, hb]
  ext <;> simp only [elemMatMod_eq, mat3Mod_eq, elemMat_eq]
  · exact (hentry 0 1).symm
  · exact (hentry 0 2).symm
  · exact (hentry 1 0).symm
  · exact (hentry 1 2).symm
  · exact (hentry 2 0).symm
  · exact (hentry 2 1).symm

private theorem leafTaskMatModCap_inSpace :
    ComputableInSpace
      (fun p : (EvalTask × ℕ) × List FormulaNode => leafTaskMatModCap p.1.2 p.2 p.1.1)
      (encPair (encPair encEvalTask encNat) encFormula) encMat3Nat
      fun p => (encPair encEvalTask encNat p.1).length + Nat.log2 (encFormula p.2).length := by
  let encS := encPair encEvalTask encNat
  have hlogP : (fun p : (EvalTask × ℕ) × List FormulaNode =>
      Nat.log2 (encPair encS encFormula p).length) ≼
      fun p => (encS p.1).length + Nat.log2 (encFormula p.2).length :=
    ⟨4, fun p => by have := log2_encPair_le encS encFormula p; dsimp only; omega⟩
  have hreg : ComputableInSpace (fun p : (EvalTask × ℕ) × List FormulaNode => p.1)
      (encPair encS encFormula) encS
      fun p => (encS p.1).length + Nat.log2 (encFormula p.2).length :=
    computableInLogSpace_to_inSpace (ComputableInLogSpace.fst _ _) hlogP
      ⟨1, fun _ => by dsimp only; omega⟩
  have ht := fst' hreg
  have hm := snd' hreg
  have hu := encEvalTask_u_budget ht
  have hhole := encEvalTask_hole_budget ht
  have hb := encEvalTask_b_budget ht
  have hi := encEvalTask_i_budget ht
  have hj := encEvalTask_j_budget ht
  have hneg := encEvalTask_neg_budget ht
  have hnotNeg := budget_finite (encC := encBool) Bool.not hneg
  have hop : ComputableInSpace (fun p : (EvalTask × ℕ) × List FormulaNode => nodeOpCap p.2 p.1.1.u)
      (encPair encS encFormula) encNat
      fun p => (encS p.1).length + Nat.log2 (encFormula p.2).length :=
    (nodeOpCap_inSpace.comp_logSpace_context
      (f := fun p : (EvalTask × ℕ) × List FormulaNode => (p.1.1.u, p.2))
      (S := fun F => Nat.log2 (encFormula F).length)
      (ComputableInLogSpace.pair
        (encEvalTask_u_logSpace.comp'
          ((ComputableInLogSpace.fst encEvalTask encNat).comp' (ComputableInLogSpace.fst _ _)))
        (ComputableInLogSpace.snd _ _))
      ⟨1, fun p => by
        have h1 := encEvalTask_u_length_le p.1.1
        dsimp only [encS]; simp only [length_encPair]; omega⟩
      (fun _ => le_rfl)).weaken ⟨2, fun _ => by dsimp only [encS]; omega⟩
  have hval : ComputableInSpace
      (fun p : (EvalTask × ℕ) × List FormulaNode => nodeValMod p.1.2 p.2 p.1.1.u)
      (encPair encS encFormula) encNat
      fun p => (encS p.1).length + Nat.log2 (encFormula p.2).length :=
    (nodeValMod_inSpace.comp_logSpace_context
      (f := fun p : (EvalTask × ℕ) × List FormulaNode => ((p.1.2, p.1.1.u), p.2))
      (S := fun F => Nat.log2 (encFormula F).length)
      (ComputableInLogSpace.pair
        (ComputableInLogSpace.pair
          ((ComputableInLogSpace.snd encEvalTask encNat).comp' (ComputableInLogSpace.fst _ _))
          (encEvalTask_u_logSpace.comp'
            ((ComputableInLogSpace.fst encEvalTask encNat).comp' (ComputableInLogSpace.fst _ _))))
        (ComputableInLogSpace.snd _ _))
      ⟨4, fun p => by
        have h1 := encEvalTask_u_length_le p.1.1
        dsimp only [encS]; simp only [length_encPair]; omega⟩
      (fun _ => le_rfl)).weaken ⟨4, fun _ => by dsimp only [encS]; omega⟩
  have hholeEq := budget_boolAnd (budget_optionIsSome hhole)
    (budget_natEq (budget_optionGetD 0 hhole) hu)
  have hholeMat := budget_comp_linear elemMatMod_inSpace
    (budget_prod (budget_prod (budget_prod hm hi) (budget_prod hj hneg))
      (budget_ite hb (budget_const 1) (budget_const 0)))
  have hposMat := budget_comp_linear elemMatMod_inSpace
    (budget_prod (budget_prod (budget_prod hm hi) (budget_prod hj hneg)) hval)
  have hnegMat := budget_comp_linear elemMatMod_inSpace
    (budget_prod (budget_prod (budget_prod hm hi) (budget_prod hj hnotNeg)) hval)
  refine (budget_ite hholeEq hholeMat
    (budget_ite (budget_natEq hop (budget_const 0)) hposMat hnegMat)).of_enc_eq fun p => ?_
  simp only [leafTaskMatModCap_apply]
  cases hh : p.1.1.hole with
  | none =>
    simp only [Option.isSome_none, Bool.false_and, Bool.false_eq_true, reduceCtorEq, ↓reduceIte]
    by_cases h0 : nodeOpCap p.2 p.1.1.u = 0 <;> simp [h0]
  | some v =>
    simp only [Option.isSome_some, Option.getD_some, Bool.true_and, Option.some.injEq]
    by_cases hv : v = p.1.1.u
    · simp [hv]
    · simp only [hv, decide_false, ↓reduceIte]
      by_cases h0 : nodeOpCap p.2 p.1.1.u = 0 <;> simp [h0]

/-- LogSpace bound helper `dfsStepSafe_inSpace`. -/
theorem dfsStepSafe_inSpace :
    ComputableInSpace
      (fun q : DFSState × (ℕ × List FormulaNode) => dfsStepSafe q.2.1 q.2.2 q.1)
      (encPair encDFSState (encPair encNat encFormula)) (encOption encDFSState)
      fun q => (encDFSState q.1).length +
        ((encNat q.2.1).length + Nat.log2 (encFormula q.2.2).length) := by
  let encP := encPair encNat encFormula
  let S : DFSState × (ℕ × List FormulaNode) → ℕ :=
    fun q => (encDFSState q.1).length + ((encNat q.2.1).length + Nat.log2 (encFormula q.2.2).length)
  have hlogQ : (fun q : DFSState × (ℕ × List FormulaNode) =>
      Nat.log2 (encPair encDFSState encP q).length) ≼ S :=
    ⟨4, fun q => by
      have h1 := log2_encPair_le encDFSState encP q
      have h2 := log2_encPair_le encNat encFormula q.2
      dsimp only [encP, S] at h1 h2 ⊢; omega⟩
  have hs : ComputableInSpace (fun q : DFSState × (ℕ × List FormulaNode) => q.1)
      (encPair encDFSState encP) encDFSState S :=
    computableInLogSpace_to_inSpace (ComputableInLogSpace.fst _ _) hlogQ
      ⟨1, fun _ => by dsimp only [S]; omega⟩
  have hm : ComputableInSpace (fun q : DFSState × (ℕ × List FormulaNode) => q.2.1)
      (encPair encDFSState encP) encNat S :=
    computableInLogSpace_to_inSpace
      ((ComputableInLogSpace.fst encNat encFormula).comp' (ComputableInLogSpace.snd _ _)) hlogQ
      ⟨1, fun _ => by dsimp only [S]; omega⟩
  have hvalid : ComputableInSpace
      (fun q : DFSState × (ℕ × List FormulaNode) => isValidPreorderFormulaBool q.2.2)
      (encPair encDFSState encP) encBool S :=
    computableInLogSpace_to_inSpace
      (isValidPreorderFormulaBool_inSpace.computableInLogSpace.comp'
        ((ComputableInLogSpace.snd encNat encFormula).comp' (ComputableInLogSpace.snd _ _)))
      hlogQ ⟨1, fun _ => by simp⟩
  have hpath := encDFSState_path_budget hs
  have hup := encDFSState_goingUp_budget hs
  have hacc := encDFSState_acc_budget hs
  have hparPath := budget_natDiv hpath (budget_const 6)
  have hc := budget_natPred (budget_natMod hpath (budget_const 6))
  have hfollow : ∀ {idx : DFSState × (ℕ × List FormulaNode) → ℕ},
      ComputableInSpace idx (encPair encDFSState encP) encNat S →
      ComputableInSpace (fun q => followPathCap q.2.2 rootTask (idx q))
        (encPair encDFSState encP) encEvalTask S := by
    intro idx hidx
    exact (ComputableInSpace.bindWith (Sg := S) hidx
      ((followPathCap_inSpace.comp_logSpace_context
        (f := fun r : ℕ × (DFSState × (ℕ × List FormulaNode)) => (r.1, r.2.2.2))
        (S := fun q => 2 * S q + 4)
        (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
          ((ComputableInLogSpace.snd encNat encFormula).comp'
            ((ComputableInLogSpace.snd encDFSState encP).comp' (ComputableInLogSpace.snd _ _))))
        ⟨1, fun _ => by dsimp only [S]; omega⟩
        (fun q => by
          have h1 := log2_encPair_le encDFSState encP q
          have h2 := log2_encPair_le encNat encFormula q.2
          dsimp only [encP, S] at h1 h2 ⊢; omega)).weaken ⟨4,
            fun _ => by dsimp only [S]; omega⟩)).weaken
      ⟨10, fun q => by
        have h1 := log2_encPair_le encDFSState encP q
        have h2 := log2_encPair_le encNat encFormula q.2
        dsimp only [encP, S] at h1 h2 ⊢; omega⟩
  have hnumCh : ∀ {task : DFSState × (ℕ × List FormulaNode) → EvalTask},
      ComputableInSpace task (encPair encDFSState encP) encEvalTask S →
      ComputableInSpace (fun q => taskNumChildrenCap q.2.2 (task q))
        (encPair encDFSState encP) encNat S := by
    intro task htask
    exact (ComputableInSpace.bindWith (Sg := S) htask
      ((taskNumChildrenCap_inSpace.comp_logSpace_context
        (f := fun r : EvalTask × (DFSState × (ℕ × List FormulaNode)) => (r.1, r.2.2.2))
        (S := fun q => 2 * S q + 4)
        (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
          ((ComputableInLogSpace.snd encNat encFormula).comp'
            ((ComputableInLogSpace.snd encDFSState encP).comp' (ComputableInLogSpace.snd _ _))))
        ⟨1, fun _ => by dsimp only [S]; omega⟩
        (fun q => by
          have h1 := log2_encPair_le encDFSState encP q
          have h2 := log2_encPair_le encNat encFormula q.2
          dsimp only [encP, S] at h1 h2 ⊢; omega)).weaken ⟨4,
            fun _ => by dsimp only [S]; omega⟩)).weaken
      ⟨10, fun q => by
        have h1 := log2_encPair_le encDFSState encP q
        have h2 := log2_encPair_le encNat encFormula q.2
        dsimp only [encP, S] at h1 h2 ⊢; omega⟩
  have hparTask := hfollow hparPath
  have hcurTask := hfollow hpath
  have hparNC := hnumCh hparTask
  have hcurNC := hnumCh hcurTask
  have hleafMat : ComputableInSpace
      (fun q : DFSState × (ℕ × List FormulaNode) =>
        leafTaskMatModCap q.2.1 q.2.2 (followPathCap q.2.2 rootTask q.1.path))
      (encPair encDFSState encP) encMat3Nat S :=
    (ComputableInSpace.bindWith (Sg := S) (budget_prod hcurTask hm)
      ((leafTaskMatModCap_inSpace.comp_logSpace_context
        (f := fun r : (EvalTask × ℕ) × (DFSState × (ℕ × List FormulaNode)) => (r.1, r.2.2.2))
        (S := fun q => 2 * S q + 4)
        (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
          ((ComputableInLogSpace.snd encNat encFormula).comp'
            ((ComputableInLogSpace.snd encDFSState encP).comp' (ComputableInLogSpace.snd _ _))))
        ⟨1, fun _ => by dsimp only [S]; omega⟩
        (fun q => by
          have h1 := log2_encPair_le encDFSState encP q
          have h2 := log2_encPair_le encNat encFormula q.2
          dsimp only [encP, S] at h1 h2 ⊢; omega)).weaken ⟨4,
            fun _ => by dsimp only [S]; omega⟩)).weaken
      ⟨10, fun q => by
        have h1 := log2_encPair_le encDFSState encP q
        have h2 := log2_encPair_le encNat encFormula q.2
        dsimp only [encP, S] at h1 h2 ⊢; omega⟩
  have hmulAcc := budget_comp_linear mat3MulMod_inSpace
    (budget_prod (budget_prod hacc hleafMat) hm)
  have hupBranch := budget_ite (budget_natEq hpath (budget_const 0)) (budget_const none)
    (budget_ite (budget_natLt (budget_natSucc hc) hparNC)
      (budget_optionSome (encDFSState_mk_budget
        (budget_natAdd (budget_natMul (budget_const 6) hparPath)
          (budget_natAdd hc (budget_const 2)))
        (budget_const false) hacc))
      (budget_optionSome (encDFSState_mk_budget hparPath (budget_const true) hacc)))
  have hdownBranch := budget_ite (budget_natEq hcurNC (budget_const 0))
    (budget_optionSome (encDFSState_mk_budget hpath (budget_const true) hmulAcc))
    (budget_optionSome (encDFSState_mk_budget
      (budget_natSucc (budget_natMul (budget_const 6) hpath)) (budget_const false) hacc))
  have hguard := budget_boolAnd (budget_natLt (budget_const 0) hm) hvalid
  refine (budget_ite hguard (budget_ite hup hupBranch hdownBranch)
    (budget_const none)).of_enc_eq fun q => ?_
  simp only [dfsStepSafe_apply]
  by_cases hg : 0 < q.2.1 ∧ isValidPreorderFormulaBool q.2.2 = true
  · simp only [hg, decide_true, Bool.and_self, ↓reduceIte]
    by_cases hu : q.1.goingUp = true
    · simp only [hu, ↓reduceIte]
      by_cases h0 : q.1.path = 0
      · simp [h0]
      · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : q.1.path % 6 - 1 + 1 <
            taskNumChildrenCap q.2.2 (followPathCap q.2.2 rootTask (q.1.path / 6)) <;>
          simp [hlt]
    · have hu' : q.1.goingUp = false := Bool.eq_false_iff.mpr hu
      simp only [hu', Bool.false_eq_true, ↓reduceIte]
      by_cases h0 : taskNumChildrenCap q.2.2 (followPathCap q.2.2 rootTask q.1.path) = 0 <;>
        simp [h0]
  · have hgb : (decide (0 < q.2.1) && isValidPreorderFormulaBool q.2.2) = false := by
      cases hv : isValidPreorderFormulaBool q.2.2
      · simp
      · have : ¬0 < q.2.1 := fun h => hg ⟨h, hv⟩
        simp [this]
    simp [hg, hgb]


end Papers.arxiv_2408_10338
