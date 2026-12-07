module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Arnaud Durand, and
   Juha Kontinen, "A New Characterization of $\mathrm{FAC}^{0}$ via Discrete Ordinary
   Differential Equations", lipics-mfcs-2024-10, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2024.10. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import «Papers».lipics_mfcs_2024_10.DlogtimeLeafHeader

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dlogtime Leaf Combinators & Slot Primitives (`DlogtimeLeafOps`)

Implements and verifies reusable `TMBlock leafK` primitives for the Barrington–Immerman–Straubing
backward compiler:
- Lifting `TMBlock mtK → TMBlock leafK` (`projTapes`, `mergeTapes`, `liftTMBlock`).
- Canonical single-cell flag combinators on `lfOutF` (`flagSym`, `flipOutF`, `clearOutF`,
  `notOutF`, `seqAndOutF`, `seqOrOutF`, `allCheckList`, `anyCheckList`, `flagToOutF`).
- Slot extraction (`extractSlot`), binary constant comparison (`checkBinConstEq`), argument
  equality (`checkArgEq`), and power-of-two bound test (`checkLtTwoPowTape`).
-/

public section

namespace Papers.lipics_mfcs_2024_10

open Finset

namespace TMBlock

/-! ### Uniqueness Helpers and Lifting `TMBlock mtK → TMBlock leafK` -/

theorem IsBinTape.eq {f₁ f₂ : ℤ → RATMSym} {w x : ℕ}
    (h₁ : IsBinTape f₁ w x) (h₂ : IsBinTape f₂ w x) : f₁ = f₂ := by
  funext z
  by_cases hlt0 : z < 0
  · exact (h₁.2.1 z (Or.inl hlt0)).trans (h₂.2.1 z (Or.inl hlt0)).symm
  · lift z to ℕ using (not_lt.mp hlt0)
    by_cases hzw : z < w
    · have hb := (bitOf_eq_isBinTape h₁ hzw).symm.trans (bitOf_eq_isBinTape h₂ hzw)
      rcases h₁.1 z hzw with h1 | h1 <;> rcases h₂.1 z hzw with h2 | h2 <;> simp_all
    · have hle : (w : ℤ) ≤ z := Int.ofNat_le.mpr (not_lt.mp hzw)
      exact (h₁.2.1 z (Or.inr hle)).trans (h₂.2.1 z (Or.inr hle)).symm

/-- Project the first `mtK` work tapes (and index tape) out of `RATMTapes leafK`. -/
@[expose] def projTapes (ts : RATMTapes leafK) : RATMTapes mtK where
  workTapes i := ts.workTapes (toLeaf i)
  workHeads i := ts.workHeads (toLeaf i)
  idxTape := ts.idxTape
  idxHead := ts.idxHead

/-- Merge updated `mtK` tapes back into `RATMTapes leafK`, leaving tapes `≥ mtK` unchanged. -/
@[expose] def mergeTapes (ts : RATMTapes leafK) (mt : RATMTapes mtK) : RATMTapes leafK where
  workTapes j := if hj : j.1 < mtK then mt.workTapes ⟨j.1, hj⟩ else ts.workTapes j
  workHeads j := if hj : j.1 < mtK then mt.workHeads ⟨j.1, hj⟩ else ts.workHeads j
  idxTape := mt.idxTape
  idxHead := mt.idxHead

@[simp] theorem mergeTapes_projTapes (ts : RATMTapes leafK) :
    mergeTapes ts (projTapes ts) = ts := by
  rcases ts with ⟨wt, wh, it, ih⟩
  ext j z
  · by_cases hj : j.1 < mtK <;> simp [mergeTapes, projTapes]
  · by_cases hj : j.1 < mtK <;> simp [mergeTapes, projTapes]
  · rfl
  · rfl

theorem mergeTapes_setWorkTape_toLeaf (ts : RATMTapes leafK) (i : Fin mtK)
    (f : ℤ → RATMSym) (hd : ℤ) :
    mergeTapes ts (setWorkTape (projTapes ts) i f hd) = setWorkTape ts (toLeaf i) f hd := by
  ext j z
  · by_cases hj : j.1 < mtK
    · by_cases hji : j = toLeaf i
      · subst hji; simp [mergeTapes, setWorkTape]
      · have hij' : (⟨j.1, hj⟩ : Fin mtK) ≠ i :=
          fun h ↦ hji (Fin.ext (by simpa [toLeaf] using congrArg Fin.val h))
        simp [mergeTapes, projTapes, toLeaf, hj, hji, Function.update_of_ne hij', setWorkTape]
    · have hji : j ≠ toLeaf i := fun h ↦ hj (by subst h; exact i.isLt)
      simp [mergeTapes, hj, hji, setWorkTape]
  · by_cases hj : j.1 < mtK
    · by_cases hji : j = toLeaf i
      · subst hji; simp [mergeTapes, setWorkTape]
      · have hij' : (⟨j.1, hj⟩ : Fin mtK) ≠ i :=
          fun h ↦ hji (Fin.ext (by simpa [toLeaf] using congrArg Fin.val h))
        simp [mergeTapes, projTapes, toLeaf, hj, hji, Function.update_of_ne hij', setWorkTape]
    · have hji : j ≠ toLeaf i := fun h ↦ hj (by subst h; exact i.isLt)
      simp [mergeTapes, hj, hji, setWorkTape]
  · rfl
  · rfl

/-- Lift a `TMBlock mtK` subroutine to `TMBlock leafK` preserving work tapes `j ≥ mtK`. -/
@[expose] def liftTMBlock (A : TMBlock mtK) : TMBlock leafK where
  numStates := A.numStates
  step s inpSym ws ix :=
    let mtWs : Fin mtK → RATMSym := fun i ↦ ws (toLeaf i)
    let (s', wa, ia) := A.step s inpSym mtWs ix
    (s', fun j ↦ if hj : j.1 < mtK then wa ⟨j.1, hj⟩ else (ws j, .stay), ia)

private theorem liftTMBlock_stepCfg (A : TMBlock mtK) (inp : ℕ → RATMSym) (t : ℕ)
    (base : RATMTapes leafK) (cfg : RATMConfig (A.numStates + 1) mtK) :
    (liftTMBlock A).stepCfg inp t ⟨cfg.state, mergeTapes base cfg.tapes⟩ =
      let cfg' := A.stepCfg inp t cfg
      ⟨cfg'.state, mergeTapes base cfg'.tapes⟩ := by
  dsimp only [TMBlock.stepCfg, liftTMBlock]
  by_cases hs : cfg.state.1 < A.numStates
  · simp only [hs, ↓reduceDIte]
    have hws : (fun i : Fin mtK ↦
        (mergeTapes base cfg.tapes).workTapes (toLeaf i)
          ((mergeTapes base cfg.tapes).workHeads (toLeaf i))) =
        fun i : Fin mtK ↦ cfg.tapes.workTapes i (cfg.tapes.workHeads i) := by
      funext i; simp [mergeTapes, i.isLt]
    rw [hws]
    ext j z
    · rfl
    · by_cases hj : j.1 < mtK
      · simp [mergeTapes, hj]
      · simp only [mergeTapes, hj, ↓reduceDIte]
        by_cases hzh : z = base.workHeads j <;> simp [Function.update, hzh]
    · by_cases hj : j.1 < mtK
      · simp [mergeTapes, hj]
      · simp [mergeTapes, hj, TapeMove.delta]
    · rfl
    · rfl
  · simp only [hs, ↓reduceDIte]

private theorem liftTMBlock_runCfg (A : TMBlock mtK) (inp : ℕ → RATMSym) :
    ∀ steps t₀ (base : RATMTapes leafK) (cfg : RATMConfig (A.numStates + 1) mtK),
      (liftTMBlock A).runCfg inp t₀ steps ⟨cfg.state, mergeTapes base cfg.tapes⟩ =
        let cfg' := A.runCfg inp t₀ steps cfg
        ⟨cfg'.state, mergeTapes base cfg'.tapes⟩
  | 0, _, _, _ => rfl
  | steps + 1, t₀, base, cfg => by
      dsimp only [TMBlock.runCfg]
      rw [liftTMBlock_stepCfg, liftTMBlock_runCfg A inp steps (t₀ + 1) base]

theorem haltsAt_liftTMBlock {A : TMBlock mtK} {inp : ℕ → RATMSym} {t₀ s : ℕ}
    {ts : RATMTapes leafK} {mt' : RATMTapes mtK}
    (h : A.HaltsAt inp t₀ (projTapes ts) s mt') :
    (liftTMBlock A).HaltsAt inp t₀ ts s (mergeTapes ts mt') := by
  have hrun := liftTMBlock_runCfg A inp s t₀ ts ⟨0, projTapes ts⟩
  dsimp only at hrun
  rw [mergeTapes_projTapes] at hrun
  refine ⟨?_, fun k hk ↦ ?_⟩
  · have hrun' : (liftTMBlock A).runCfg inp t₀ s ⟨(0 : Fin ((liftTMBlock A).numStates + 1)), ts⟩ =
        ⟨(A.runCfg inp t₀ s ⟨0, projTapes ts⟩).state,
          mergeTapes ts (A.runCfg inp t₀ s ⟨0, projTapes ts⟩).tapes⟩ := hrun
    rw [hrun', h.1]; rfl
  · have hk' := liftTMBlock_runCfg A inp k t₀ ts ⟨0, projTapes ts⟩
    dsimp only at hk'
    rw [mergeTapes_projTapes] at hk'
    have hk'' : (liftTMBlock A).runCfg inp t₀ k ⟨(0 : Fin ((liftTMBlock A).numStates + 1)), ts⟩ =
        ⟨(A.runCfg inp t₀ k ⟨0, projTapes ts⟩).state,
          mergeTapes ts (A.runCfg inp t₀ k ⟨0, projTapes ts⟩).tapes⟩ := hk'
    rw [hk'']
    exact h.2 k hk

theorem haltsWith_liftTMBlock {A : TMBlock mtK} {inp : ℕ → RATMSym} {t₀ b : ℕ}
    {ts : RATMTapes leafK} {mt' : RATMTapes mtK}
    (h : A.HaltsWith inp t₀ (projTapes ts) b mt') :
    (liftTMBlock A).HaltsWith inp t₀ ts b (mergeTapes ts mt') :=
  let ⟨s, hs, ha⟩ := h; ⟨s, hs, haltsAt_liftTMBlock ha⟩

/-! ### Canonical Flag Tapes and Boolean Combinators on `lfOutF` -/

/-- Canonical single-cell flag tape encoding `ok : Bool` (`.blank` at `0` iff `ok = true`). -/
@[expose] def flagSym (ok : Bool) : ℤ → RATMSym :=
  fun z ↦ if z = 0 ∧ !ok then .one else .blank

@[simp] theorem flagSym_true : flagSym true = fun _ ↦ .blank := by
  funext z; simp [flagSym]

theorem isBlankTape_flagSym_true : IsBlankTape (flagSym true) := by
  intro z; simp [flagSym]

theorem isFlagTape_flagSym (ok : Bool) : IsFlagTape (flagSym ok) ok := by
  refine ⟨fun z hz ↦ by simp [flagSym, hz], ?_, ?_⟩
  · cases ok <;> simp [flagSym]
  · cases ok <;> simp [flagSym]

theorem isFlagTape_eq_flagSym {f : ℤ → RATMSym} {ok : Bool} (h : IsFlagTape f ok) :
    f = flagSym ok := by
  funext z
  by_cases hz : z = 0
  · subst hz; cases ok
    · rcases h.2.2 with h0 | h0
      · exfalso; have := h.2.1.mp h0; cases this
      · simp [flagSym, h0]
    · simp [flagSym, h.2.1.mpr rfl]
  · simp [flagSym, hz, h.1 z hz]

theorem setWorkTape_lfOutF_true (ts : RATMTapes leafK)
    (hout : IsBlankTape (ts.workTapes lfOutF)) (hohd : ts.workHeads lfOutF = 0) :
    setWorkTape ts lfOutF (flagSym true) 0 = ts :=
  setWorkTape_blank_eq ts lfOutF (flagSym true) isBlankTape_flagSym_true hout hohd

/-- Flip the boolean flag stored on `lfOutF` (`flagSym ok` ↦ `flagSym (!ok)`). -/
@[expose] def flipOutF : TMBlock leafK :=
  workAct lfOutF (fun _ s ↦ (if s = .blank then .one else .blank, .stay))

/-- Clear `lfOutF` back to blank (`flagSym ok` ↦ `flagSym true`). -/
@[expose] def clearOutF : TMBlock leafK :=
  workWrite lfOutF .blank .stay

/-- Negate a boolean block `A` producing `flagSym ok` on `lfOutF`. -/
@[expose] def notOutF (A : TMBlock leafK) : TMBlock leafK :=
  seq A flipOutF

/-- Short-circuiting conjunction of two flag-producing blocks sharing `lfOutF`. -/
@[expose] def seqAndOutF (A B : TMBlock leafK) : TMBlock leafK :=
  seq A (ifElse (fun _ ws _ ↦ decide (ws lfOutF = .blank)) B (noop leafK))

/-- Short-circuiting disjunction of two flag-producing blocks sharing `lfOutF`. -/
@[expose] def seqOrOutF (A B : TMBlock leafK) : TMBlock leafK :=
  seq A (ifElse (fun _ ws _ ↦ decide (ws lfOutF = .blank)) (noop leafK) (seq clearOutF B))

/-- Conjunction of a list of flag-producing blocks sharing `lfOutF`. -/
@[expose] def allCheckList : List (TMBlock leafK) → TMBlock leafK
  | [] => noop leafK
  | [A] => A
  | A :: rest => seqAndOutF A (allCheckList rest)

/-- Disjunction of a list of flag-producing blocks sharing `lfOutF`. -/
@[expose] def anyCheckList : List (TMBlock leafK) → TMBlock leafK
  | [] => workWrite lfOutF .one .stay
  | [A] => A
  | A :: rest => seqOrOutF A (anyCheckList rest)

private theorem haltsWith_workAct {k : ℕ} (i : Fin k)
    (fn : RATMSym → RATMSym → RATMSym × TapeMove)
    (inp : ℕ → RATMSym) (t₀ : ℕ) (ts : RATMTapes k) :
    let res := fn (inp (readIdxAddr (t₀ + 1) ts.idxTape)) (ts.workTapes i (ts.workHeads i))
    (workAct i fn).HaltsWith inp t₀ ts 1
      (setWorkTape ts i
        (Function.update (ts.workTapes i) (ts.workHeads i) res.1)
        (ts.workHeads i + res.2.delta)) :=
  ⟨1, le_rfl, haltsAt_workAct i fn inp t₀ ts⟩

theorem haltsWith_flipOutF (inp : ℕ → RATMSym) (t₀ : ℕ) (ts : RATMTapes leafK) (ok : Bool) :
    flipOutF.HaltsWith inp t₀ (setWorkTape ts lfOutF (flagSym ok) 0) 1
      (setWorkTape ts lfOutF (flagSym (!ok)) 0) := by
  have ha := haltsWith_workAct lfOutF
    (fun _ s ↦ (if s = .blank then .one else .blank, .stay))
    inp t₀ (setWorkTape ts lfOutF (flagSym ok) 0)
  dsimp only [flipOutF] at *
  rw [setWorkTape_overwrite] at ha
  have heq : Function.update (flagSym ok) 0
      (if flagSym ok 0 = RATMSym.blank then RATMSym.one else RATMSym.blank) = flagSym (!ok) := by
    funext z; by_cases hz : z = 0 <;> cases ok <;> simp [flagSym, hz]
  simpa [setWorkTape, TapeMove.delta, heq] using ha

theorem haltsWith_clearOutF (inp : ℕ → RATMSym) (t₀ : ℕ) (ts : RATMTapes leafK) (ok : Bool) :
    clearOutF.HaltsWith inp t₀ (setWorkTape ts lfOutF (flagSym ok) 0) 1
      (setWorkTape ts lfOutF (flagSym true) 0) := by
  have ha := haltsWith_workAct lfOutF (fun _ _ ↦ (.blank, .stay))
    inp t₀ (setWorkTape ts lfOutF (flagSym ok) 0)
  dsimp only [clearOutF, workWrite] at *
  rw [setWorkTape_overwrite] at ha
  have heq : Function.update (flagSym ok) 0 RATMSym.blank = flagSym true := by
    funext z; by_cases hz : z = 0 <;> cases ok <;> simp [flagSym, hz]
  simpa [setWorkTape, TapeMove.delta, heq] using ha

theorem haltsWith_notOutF {A : TMBlock leafK} {inp : ℕ → RATMSym} {t₀ bdA : ℕ}
    {ts : RATMTapes leafK} {bA : Bool}
    (hA : A.HaltsWith inp t₀ ts bdA (setWorkTape ts lfOutF (flagSym bA) 0)) :
    (notOutF A).HaltsWith inp t₀ ts (bdA + 1) (setWorkTape ts lfOutF (flagSym (!bA)) 0) :=
  haltsWith_seq_any hA (fun t₁ ↦ haltsWith_flipOutF inp t₁ ts bA)

theorem haltsWith_seqAndOutF {A B : TMBlock leafK} {inp : ℕ → RATMSym} {t₀ bdA bdB : ℕ}
    {ts : RATMTapes leafK} {bA bB : Bool}
    (hout : IsBlankTape (ts.workTapes lfOutF)) (hohd : ts.workHeads lfOutF = 0)
    (hA : A.HaltsWith inp t₀ ts bdA (setWorkTape ts lfOutF (flagSym bA) 0))
    (hB : ∀ t₁, B.HaltsWith inp t₁ ts bdB (setWorkTape ts lfOutF (flagSym bB) 0)) :
    (seqAndOutF A B).HaltsWith inp t₀ ts (bdA + bdB + 2)
      (setWorkTape ts lfOutF (flagSym (bA && bB)) 0) := by
  have hif : ∀ s₁ ≤ bdA, A.HaltsAt inp t₀ ts s₁ (setWorkTape ts lfOutF (flagSym bA) 0) →
      (ifElse (fun _ ws _ ↦ decide (ws lfOutF = .blank)) B (noop leafK)).HaltsWith inp
        (t₀ + s₁) (setWorkTape ts lfOutF (flagSym bA) 0) (1 + bdB)
        (setWorkTape ts lfOutF (flagSym (bA && bB)) 0) := fun s₁ _ _ ↦ by
    cases bA
    · have hcond : (fun _ (ws : Fin leafK → RATMSym) _ ↦ decide (ws lfOutF = .blank))
          (inp (readIdxAddr (t₀ + s₁ + 1) (setWorkTape ts lfOutF (flagSym false) 0).idxTape))
          (fun i ↦ (setWorkTape ts lfOutF (flagSym false) 0).workTapes i
            ((setWorkTape ts lfOutF (flagSym false) 0).workHeads i))
          ((setWorkTape ts lfOutF (flagSym false) 0).idxTape
            (setWorkTape ts lfOutF (flagSym false) 0).idxHead) = false := by
        simp [setWorkTape, flagSym]
      exact haltsWith_mono (haltsWith_ifElse_false hcond (haltsWith_noop inp (t₀ + s₁ + 1) _))
        (by omega)
    · have hcond : (fun _ (ws : Fin leafK → RATMSym) _ ↦ decide (ws lfOutF = .blank))
          (inp (readIdxAddr (t₀ + s₁ + 1) (setWorkTape ts lfOutF (flagSym true) 0).idxTape))
          (fun i ↦ (setWorkTape ts lfOutF (flagSym true) 0).workTapes i
            ((setWorkTape ts lfOutF (flagSym true) 0).workHeads i))
          ((setWorkTape ts lfOutF (flagSym true) 0).idxTape
            (setWorkTape ts lfOutF (flagSym true) 0).idxHead) = true := by
        simp [setWorkTape]
      have htb := setWorkTape_lfOutF_true ts hout hohd
      have hB' := hB (t₀ + s₁ + 1)
      nth_rw 1 [← htb] at hB'
      simpa [Bool.true_and] using haltsWith_ifElse_true
        (cond := fun _ ws _ ↦ decide (ws lfOutF = .blank)) (B := noop leafK) hcond hB'
  exact haltsWith_mono (haltsWith_seq_of hA hif) (by omega)

theorem haltsWith_seqOrOutF {A B : TMBlock leafK} {inp : ℕ → RATMSym} {t₀ bdA bdB : ℕ}
    {ts : RATMTapes leafK} {bA bB : Bool}
    (hout : IsBlankTape (ts.workTapes lfOutF)) (hohd : ts.workHeads lfOutF = 0)
    (hA : A.HaltsWith inp t₀ ts bdA (setWorkTape ts lfOutF (flagSym bA) 0))
    (hB : ∀ t₁, B.HaltsWith inp t₁ ts bdB (setWorkTape ts lfOutF (flagSym bB) 0)) :
    (seqOrOutF A B).HaltsWith inp t₀ ts (bdA + bdB + 3)
      (setWorkTape ts lfOutF (flagSym (bA || bB)) 0) := by
  have hif : ∀ s₁ ≤ bdA, A.HaltsAt inp t₀ ts s₁ (setWorkTape ts lfOutF (flagSym bA) 0) →
      (ifElse (fun _ ws _ ↦ decide (ws lfOutF = .blank)) (noop leafK) (seq clearOutF B)).HaltsWith
        inp (t₀ + s₁) (setWorkTape ts lfOutF (flagSym bA) 0) (2 + bdB)
        (setWorkTape ts lfOutF (flagSym (bA || bB)) 0) := fun s₁ _ _ ↦ by
    cases bA
    · have hcond : (fun _ (ws : Fin leafK → RATMSym) _ ↦ decide (ws lfOutF = .blank))
          (inp (readIdxAddr (t₀ + s₁ + 1) (setWorkTape ts lfOutF (flagSym false) 0).idxTape))
          (fun i ↦ (setWorkTape ts lfOutF (flagSym false) 0).workTapes i
            ((setWorkTape ts lfOutF (flagSym false) 0).workHeads i))
          ((setWorkTape ts lfOutF (flagSym false) 0).idxTape
            (setWorkTape ts lfOutF (flagSym false) 0).idxHead) = false := by
        simp [setWorkTape, flagSym]
      have hclr := haltsWith_clearOutF inp (t₀ + s₁ + 1) ts false
      rw [setWorkTape_lfOutF_true ts hout hohd] at hclr
      have hseq := haltsWith_seq_any hclr (fun t₂ ↦ hB t₂)
      simpa [Bool.false_or] using haltsWith_mono (haltsWith_ifElse_false hcond hseq) (by omega)
    · have hcond : (fun _ (ws : Fin leafK → RATMSym) _ ↦ decide (ws lfOutF = .blank))
          (inp (readIdxAddr (t₀ + s₁ + 1) (setWorkTape ts lfOutF (flagSym true) 0).idxTape))
          (fun i ↦ (setWorkTape ts lfOutF (flagSym true) 0).workTapes i
            ((setWorkTape ts lfOutF (flagSym true) 0).workHeads i))
          ((setWorkTape ts lfOutF (flagSym true) 0).idxTape
            (setWorkTape ts lfOutF (flagSym true) 0).idxHead) = true := by
        simp [setWorkTape]
      simpa [Bool.true_or] using
        haltsWith_mono (haltsWith_ifElse_true hcond (haltsWith_noop inp (t₀ + s₁ + 1) _)) (by omega)
  exact haltsWith_mono (haltsWith_seq_of hA hif) (by omega)

theorem haltsWith_allCheckList (inp : ℕ → RATMSym) (ts : RATMTapes leafK)
    (hout : IsBlankTape (ts.workTapes lfOutF)) (hohd : ts.workHeads lfOutF = 0) :
    ∀ (items : List (TMBlock leafK × Bool)) (bd : ℕ) (t₀ : ℕ),
      (∀ p ∈ items, ∀ t, p.1.HaltsWith inp t ts bd (setWorkTape ts lfOutF (flagSym p.2) 0)) →
      (allCheckList (items.map Prod.fst)).HaltsWith inp t₀ ts (items.length * (bd + 2))
        (setWorkTape ts lfOutF (flagSym (items.all Prod.snd)) 0)
  | [], bd, t₀, _ => by
      dsimp only [List.map, List.all_nil, allCheckList]
      rw [setWorkTape_lfOutF_true ts hout hohd]
      simpa using haltsWith_noop inp t₀ ts
  | [(A, bA)], bd, t₀, h => by
      have hA := h (A, bA) (by simp) t₀
      exact haltsWith_mono (by simpa [allCheckList] using hA) (by simp)
  | (A, bA) :: (B, bB) :: rest, bd, t₀, h => by
      have hA := h (A, bA) (by simp) t₀
      have ih := haltsWith_allCheckList inp ts hout hohd ((B, bB) :: rest) bd
      have hB : ∀ t₁, (allCheckList (List.map Prod.fst ((B, bB) :: rest))).HaltsWith inp t₁ ts
          (((B, bB) :: rest).length * (bd + 2))
          (setWorkTape ts lfOutF (flagSym (((B, bB) :: rest).all Prod.snd)) 0) :=
        fun t₁ ↦ ih t₁ fun p hp ↦ h p (List.mem_cons_of_mem _ hp)
      have hseq := haltsWith_seqAndOutF hout hohd hA hB
      exact haltsWith_mono (by simpa [allCheckList, List.all_cons] using hseq)
        (by simp; ring_nf; omega)

theorem haltsWith_anyCheckList (inp : ℕ → RATMSym) (ts : RATMTapes leafK)
    (hout : IsBlankTape (ts.workTapes lfOutF)) (hohd : ts.workHeads lfOutF = 0) :
    ∀ (items : List (TMBlock leafK × Bool)) (bd : ℕ) (t₀ : ℕ),
      (∀ p ∈ items, ∀ t, p.1.HaltsWith inp t ts bd (setWorkTape ts lfOutF (flagSym p.2) 0)) →
      (anyCheckList (items.map Prod.fst)).HaltsWith inp t₀ ts (items.length * (bd + 3) + 1)
        (setWorkTape ts lfOutF (flagSym (items.any Prod.snd)) 0)
  | [], bd, t₀, _ => by
      have ha := haltsWith_workAct lfOutF (fun _ _ ↦ (.one, .stay)) inp t₀ ts
      dsimp only [List.map, anyCheckList, workWrite] at *
      have heq : Function.update (ts.workTapes lfOutF) 0 RATMSym.one = flagSym false := by
        funext z; by_cases hz : z = 0 <;> simp [flagSym, hz, hout z]
      have h0 : (anyCheckList ([] : List (TMBlock leafK))).HaltsWith inp t₀ ts 1
          (setWorkTape ts lfOutF (flagSym false) 0) := by
        simpa [anyCheckList, workWrite, setWorkTape, hohd, TapeMove.delta, heq] using ha
      exact haltsWith_mono h0 (by simp)
  | [(A, bA)], bd, t₀, h => by
      have hA := h (A, bA) (by simp) t₀
      exact haltsWith_mono (by simpa [anyCheckList] using hA) (by simp; omega)
  | (A, bA) :: (B, bB) :: rest, bd, t₀, h => by
      have hA := h (A, bA) (by simp) t₀
      have ih := haltsWith_anyCheckList inp ts hout hohd ((B, bB) :: rest) bd
      have hB : ∀ t₁, (anyCheckList (List.map Prod.fst ((B, bB) :: rest))).HaltsWith inp t₁ ts
          (((B, bB) :: rest).length * (bd + 3) + 1)
          (setWorkTape ts lfOutF (flagSym (((B, bB) :: rest).any Prod.snd)) 0) :=
        fun t₁ ↦ ih t₁ fun p hp ↦ h p (List.mem_cons_of_mem _ hp)
      have hseq := haltsWith_seqOrOutF hout hohd hA hB
      exact haltsWith_mono (by simpa [anyCheckList, List.any_cons] using hseq)
        (by simp; ring_nf; omega)

/-- Transfer flag stored in cell `0` of `src` (`src ≠ lfOutF`, blank elsewhere) onto `lfOutF`
using predicate `accept`, clearing `src 0` back to `.blank`. -/
@[expose] def flagToOutF (src : Fin leafK) (accept : RATMSym → Bool) : TMBlock leafK :=
  act (fun _ ws ix ↦
    (fun l ↦
      if l = src then (.blank, .stay)
      else if l = lfOutF then (if accept (ws src) then .blank else .one, .stay)
      else (ws l, .stay), (ix, .stay)))

theorem haltsWith_flagToOutF {src : Fin leafK} (hne : src ≠ lfOutF)
    (accept : RATMSym → Bool) (inp : ℕ → RATMSym) (t₀ : ℕ) (ts : RATMTapes leafK)
    (sym : RATMSym)
    (hsrc_b : IsBlankTape (ts.workTapes src)) (hsrc_h : ts.workHeads src = 0)
    (hout : IsBlankTape (ts.workTapes lfOutF)) (hohd : ts.workHeads lfOutF = 0) :
    (flagToOutF src accept).HaltsWith inp t₀
      (setWorkTape ts src (Function.update (ts.workTapes src) 0 sym) 0) 1
      (setWorkTape ts lfOutF (flagSym (accept sym)) 0) := by
  have ha := haltsWith_act
    (fun _ ws ix ↦
      (fun l ↦
        if l = src then (.blank, .stay)
        else if l = lfOutF then (if accept (ws src) then .blank else .one, .stay)
        else (ws l, .stay), (ix, .stay)))
    inp t₀ (setWorkTape ts src (Function.update (ts.workTapes src) 0 sym) 0)
  dsimp only [flagToOutF] at *
  simp only [apply_ite Prod.fst, apply_ite Prod.snd, apply_ite TapeMove.delta] at ha
  let ts' := setWorkTape ts src (Function.update (ts.workTapes src) 0 sym) 0
  have heq :
      { workTapes := fun i ↦
          Function.update (ts'.workTapes i) (ts'.workHeads i)
            (if i = src then RATMSym.blank
             else if i = lfOutF then
               if accept (ts'.workTapes src (ts'.workHeads src))
               then RATMSym.blank else RATMSym.one
             else ts'.workTapes i (ts'.workHeads i))
        workHeads := fun i ↦ ts'.workHeads i +
          (if i = src then TapeMove.stay.delta
           else if i = lfOutF then TapeMove.stay.delta else TapeMove.stay.delta)
        idxTape := Function.update ts'.idxTape ts'.idxHead (ts'.idxTape ts'.idxHead)
        idxHead := ts'.idxHead + TapeMove.stay.delta : RATMTapes leafK } =
      setWorkTape ts lfOutF (flagSym (accept sym)) 0 := by
    ext j z
    · by_cases hj1 : j = src
      · rw [hj1]
        have heq0 : Function.update (Function.update (ts.workTapes src) 0 sym) 0 RATMSym.blank =
            ts.workTapes src := by
          funext w
          by_cases hw : w = 0
          · subst hw; simp [hsrc_b 0]
          · simp [hw]
        simp [ts', setWorkTape, hne, heq0]
      · by_cases hj2 : j = lfOutF
        · rw [hj2]
          simp only [ts', setWorkTape, hne.symm, ↓reduceIte, Function.update_of_ne hne.symm,
            Function.update_self, hohd]
          by_cases hz : z = 0
          · subst hz; cases accept sym <;> simp [flagSym]
          · simp [flagSym, hz, hout z]
        · have hwk : ts'.workHeads j = ts.workHeads j := by simp [ts', setWorkTape, hj1]
          have hwt : ts'.workTapes j = ts.workTapes j := by simp [ts', setWorkTape, hj1]
          simp only [hj1, hj2, ↓reduceIte]
          rw [hwk, hwt, Function.update_eq_self]
          simp [setWorkTape, hj2]
    · by_cases hj1 : j = src
      · simp [ts', setWorkTape, hj1, hne, hsrc_h, TapeMove.delta]
      · by_cases hj2 : j = lfOutF
        · simp [ts', setWorkTape, hj2, hne.symm, hohd, TapeMove.delta]
        · simp [ts', setWorkTape, hj1, hj2, TapeMove.delta]
    · simp [ts', setWorkTape]
    · simp [ts', setWorkTape, TapeMove.delta]
  rwa [heq] at ha

/-! ### Slot Extraction, Constant Comparison, and Power-of-Two Tests -/

/-- Extract the `slotIdx`-th `B`-bit chunk from `lfA` (`useB = false`) or `lfB` (`useB = true`)
into blank `dst`, using `lfIdA, lfTmp1` and `lfUB = 1^B`. -/
@[expose] def extractSlot (useB : Bool) (slotIdx : ℕ) (dst : Fin leafK) : TMBlock leafK :=
  let src := if useB then lfB else lfA
  seq (writeBinConst lfIdA slotIdx (max 1 (binLen slotIdx)))
    (extractBinChunk src lfIdA lfTmp1 lfUB dst)

theorem lt_two_pow_max_one_binLen (c : ℕ) : c < 2 ^ max 1 (binLen c) :=
  lt_of_lt_of_le (lt_two_pow_binLen c) (Nat.pow_le_pow_right (by decide) (le_max_right _ _))

theorem haltsWith_extractSlot {dst : Fin leafK}
    (hdA : dst ≠ lfA) (hdB : dst ≠ lfB) (hdId : dst ≠ lfIdA)
    (hdT1 : dst ≠ lfTmp1) (hdUB : dst ≠ lfUB)
    (useB : Bool) (slotIdx : ℕ) (inp : ℕ → RATMSym) (t₀ wA B a' b' : ℕ)
    (hB : 1 ≤ B) (ts : RATMTapes leafK)
    (hA : IsBinTape (ts.workTapes lfA) wA a') (hAhd : ts.workHeads lfA = 0)
    (hB_t : IsBinTape (ts.workTapes lfB) wA b') (hBhd : ts.workHeads lfB = 0)
    (hUB : IsUnaryTape (ts.workTapes lfUB) B) (hUBhd : ts.workHeads lfUB = 0)
    (hIdA_b : IsBlankTape (ts.workTapes lfIdA)) (hIdA_h : ts.workHeads lfIdA = 0)
    (hT1_b : IsBlankTape (ts.workTapes lfTmp1)) (hT1_h : ts.workHeads lfTmp1 = 0)
    (hdst_b : IsBlankTape (ts.workTapes dst)) (hdst_h : ts.workHeads dst = 0) :
    ∃ f_d, IsBinTape f_d B (binChunk (if useB then b' else a') B slotIdx) ∧
      (extractSlot useB slotIdx dst).HaltsWith inp t₀ ts
        (25 * wA + 22 * B + 21 * max 1 (binLen slotIdx) + 47)
        (setWorkTape ts dst f_d 0) := by
  let src := if useB then lfB else lfA
  have hsm : src ≠ lfIdA := by cases useB <;> decide
  have hsf : src ≠ lfTmp1 := by cases useB <;> decide
  have hsu : src ≠ lfUB := by cases useB <;> decide
  have hsd : src ≠ dst := by cases useB <;> [exact hdA.symm; exact hdB.symm]
  have hmf : lfIdA ≠ lfTmp1 := by decide
  have hmu : lfIdA ≠ lfUB := by decide
  have hmd : lfIdA ≠ dst := hdId.symm
  have hfu : lfTmp1 ≠ lfUB := by decide
  have hfd : lfTmp1 ≠ dst := hdT1.symm
  have hud : lfUB ≠ dst := hdUB.symm
  have hsrc : IsBinTape (ts.workTapes src) wA (if useB then b' else a') := by
    cases useB <;> simpa [src] using ‹_›
  have hshd : ts.workHeads src = 0 := by cases useB <;> simpa [src] using ‹_›
  obtain ⟨f_m, hf_m, ha1⟩ := haltsWith_writeBinConst lfIdA slotIdx (max 1 (binLen slotIdx))
    (lt_two_pow_max_one_binLen slotIdx) inp t₀ ts hIdA_b hIdA_h
  obtain ⟨f_d, f_clr0, hf_d, hf_clr0, ha2_0⟩ := haltsWith_extractBinChunk
    hsm hsf hsu hsd hmf hmu hmd hfu hfd hud inp t₀ wA (if useB then b' else a')
    (max 1 (binLen slotIdx)) slotIdx B hB (setWorkTape ts lfIdA f_m 0)
    (by simpa [setWorkTape, hsm] using hsrc) (by simp [setWorkTape, hsm, hshd])
    (by simpa [setWorkTape] using hf_m) (by simp [setWorkTape])
    (by simpa [setWorkTape, hmf.symm] using hT1_b) (by simp [setWorkTape, hmf.symm, hT1_h])
    (by simpa [setWorkTape, hmu.symm] using hUB) (by simp [setWorkTape, hmu.symm, hUBhd])
    (by simpa [setWorkTape, hmd.symm] using hdst_b) (by simp [setWorkTape, hmd.symm, hdst_h])
  have ha2 : ∀ s₁ ≤ 3 * max 1 (binLen slotIdx) + 5,
      (writeBinConst lfIdA slotIdx (max 1 (binLen slotIdx))).HaltsAt inp t₀ ts s₁
        (setWorkTape ts lfIdA f_m 0) →
      (extractBinChunk src lfIdA lfTmp1 lfUB dst).HaltsWith inp (t₀ + s₁)
        (setWorkTape ts lfIdA f_m 0)
        (25 * wA + 22 * B + 18 * max 1 (binLen slotIdx) + 42)
        (setWorkTape ts dst f_d 0) := fun s₁ _ _ ↦ by
    obtain ⟨f_d', f_clr', hf_d', hf_clr', ha2'⟩ := haltsWith_extractBinChunk
      hsm hsf hsu hsd hmf hmu hmd hfu hfd hud inp (t₀ + s₁) wA (if useB then b' else a')
      (max 1 (binLen slotIdx)) slotIdx B hB (setWorkTape ts lfIdA f_m 0)
      (by simpa [setWorkTape, hsm] using hsrc) (by simp [setWorkTape, hsm, hshd])
      (by simpa [setWorkTape] using hf_m) (by simp [setWorkTape])
      (by simpa [setWorkTape, hmf.symm] using hT1_b) (by simp [setWorkTape, hmf.symm, hT1_h])
      (by simpa [setWorkTape, hmu.symm] using hUB) (by simp [setWorkTape, hmu.symm, hUBhd])
      (by simpa [setWorkTape, hmd.symm] using hdst_b) (by simp [setWorkTape, hmd.symm, hdst_h])
    have hfd_eq : f_d' = f_d := hf_d'.eq hf_d
    have hclr_eq : setWorkTape (setWorkTape (setWorkTape ts lfIdA f_m 0) lfIdA f_clr' 0)
        dst f_d' 0 = setWorkTape ts dst f_d 0 := by
      rw [setWorkTape_overwrite,
        setWorkTape_blank_eq ts lfIdA f_clr' hf_clr' hIdA_b hIdA_h, hfd_eq]
    rwa [hclr_eq] at ha2'
  exact ⟨f_d, hf_d, haltsWith_mono (haltsWith_seq_of ha1 ha2) (by omega)⟩

/-- Check `val = c` where `src` holds `IsBinTape _ w val`, storing `flagSym (decide (val = c))`
on `lfOutF` and cleaning all scratch. -/
@[expose] def checkBinConstEq (src : Fin leafK) (c : ℕ) : TMBlock leafK :=
  seq (writeBinConst lfTmp1 c (max 1 (binLen c)))
    (seq (workBinCmp src lfTmp1 lfCmpF)
      (seq (flagToOutF lfCmpF (fun s ↦ decide (s = .blank)))
        (clearWork lfTmp1)))

theorem haltsWith_checkBinConstEq {src : Fin leafK}
    (hsT1 : src ≠ lfTmp1) (hsC : src ≠ lfCmpF) (_hsO : src ≠ lfOutF)
    (c : ℕ) (inp : ℕ → RATMSym) (t₀ w val : ℕ) (ts : RATMTapes leafK)
    (hsrc : IsBinTape (ts.workTapes src) w val) (hshd : ts.workHeads src = 0)
    (hT1_b : IsBlankTape (ts.workTapes lfTmp1)) (hT1_h : ts.workHeads lfTmp1 = 0)
    (hCmp_b : IsBlankTape (ts.workTapes lfCmpF)) (hCmp_h : ts.workHeads lfCmpF = 0)
    (hout : IsBlankTape (ts.workTapes lfOutF)) (hohd : ts.workHeads lfOutF = 0) :
    (checkBinConstEq src c).HaltsWith inp t₀ ts
      (2 * max w (max 1 (binLen c)) + 2 * w + 9 * max 1 (binLen c) + 22)
      (setWorkTape ts lfOutF (flagSym (decide (val = c))) 0) := by
  let k := max 1 (binLen c)
  obtain ⟨f_c, hf_c, ha1⟩ := haltsWith_writeBinConst lfTmp1 c k (lt_two_pow_max_one_binLen c)
    inp t₀ ts hT1_b hT1_h
  have h12 : src ≠ lfTmp1 := hsT1
  have h13 : src ≠ lfCmpF := hsC
  have h23 : lfTmp1 ≠ lfCmpF := by decide
  have hCO : lfCmpF ≠ lfOutF := by decide
  have hT1O : lfTmp1 ≠ lfOutF := by decide
  have ha2 : ∀ t₁, (workBinCmp src lfTmp1 lfCmpF).HaltsWith inp t₁
      (setWorkTape ts lfTmp1 f_c 0) (2 * max w k + 2 * w + 2 * k + 11)
      (setWorkTape (setWorkTape ts lfTmp1 f_c 0) lfCmpF
        (Function.update ((setWorkTape ts lfTmp1 f_c 0).workTapes lfCmpF) 0 (cmpSym val c)) 0) :=
    fun t₁ ↦ haltsWith_workBinCmp h12 h13 h23 inp t₁ w k val c (setWorkTape ts lfTmp1 f_c 0)
      (by simpa [setWorkTape, h12] using hsrc) (by simp [setWorkTape, h12, hshd])
      (by simpa [setWorkTape] using hf_c) (by simp [setWorkTape])
      (by simpa [setWorkTape, h23.symm] using hCmp_b) (by simp [setWorkTape, h23.symm, hCmp_h])
  have ha3 : ∀ t₂, (flagToOutF lfCmpF (fun s ↦ decide (s = .blank))).HaltsWith inp t₂
      (setWorkTape (setWorkTape ts lfTmp1 f_c 0) lfCmpF
        (Function.update ((setWorkTape ts lfTmp1 f_c 0).workTapes lfCmpF) 0 (cmpSym val c)) 0) 1
      (setWorkTape (setWorkTape ts lfTmp1 f_c 0) lfOutF
        (flagSym (decide (cmpSym val c = .blank))) 0) :=
    fun t₂ ↦ haltsWith_flagToOutF hCO _ inp t₂ (setWorkTape ts lfTmp1 f_c 0) (cmpSym val c)
      (by simp [setWorkTape, h23.symm, hCmp_b]) (by simp [setWorkTape, h23.symm, hCmp_h])
      (by simp [setWorkTape, hT1O.symm, hout]) (by simp [setWorkTape, hT1O.symm, hohd])
  have hcmp_eq : decide (cmpSym val c = .blank) = decide (val = c) := by
    by_cases h : val = c <;> simp [cmpSym, h]; split_ifs <;> simp
  have ha4 : ∀ t₃, (clearWork lfTmp1).HaltsWith inp t₃
      (setWorkTape (setWorkTape ts lfTmp1 f_c 0) lfOutF
        (flagSym (decide (cmpSym val c = .blank))) 0) (4 * k + 5)
      (setWorkTape ts lfOutF (flagSym (decide (val = c))) 0) := fun t₃ ↦ by
    have hc := haltsWith_clearBin lfTmp1 inp t₃ k c
      (setWorkTape ts lfOutF (flagSym (decide (val = c))) 0) f_c hf_c
      (by simp [setWorkTape, hT1O, hT1_b]) (by simp [setWorkTape, hT1O, hT1_h])
    rw [setWorkTape_comm hT1O.symm] at hc
    rwa [hcmp_eq]
  exact haltsWith_mono (haltsWith_seq_any ha1 fun t₁ ↦
    haltsWith_seq_any (ha2 t₁) fun t₂ ↦ haltsWith_seq_any (ha3 t₂) fun t₃ ↦ ha4 t₃) (by omega)

/-- Compare `a'` and `b'` on `lfA` and `lfB` for equality onto `lfOutF`. -/
@[expose] def checkArgEq : TMBlock leafK :=
  seq (workBinCmp lfA lfB lfCmpF) (flagToOutF lfCmpF (fun s ↦ decide (s = .blank)))

theorem haltsWith_checkArgEq (inp : ℕ → RATMSym) (t₀ wA a' b' : ℕ) (ts : RATMTapes leafK)
    (hA : IsBinTape (ts.workTapes lfA) wA a') (hAhd : ts.workHeads lfA = 0)
    (hB : IsBinTape (ts.workTapes lfB) wA b') (hBhd : ts.workHeads lfB = 0)
    (hCmp_b : IsBlankTape (ts.workTapes lfCmpF)) (hCmp_h : ts.workHeads lfCmpF = 0)
    (hout : IsBlankTape (ts.workTapes lfOutF)) (hohd : ts.workHeads lfOutF = 0) :
    checkArgEq.HaltsWith inp t₀ ts (6 * wA + 12)
      (setWorkTape ts lfOutF (flagSym (decide (a' = b'))) 0) := by
  have ha1 := haltsWith_workBinCmp (by decide : lfA ≠ lfB) (by decide : lfA ≠ lfCmpF)
    (by decide : lfB ≠ lfCmpF) inp t₀ wA wA a' b' ts hA hAhd hB hBhd hCmp_b hCmp_h
  have ha2 : ∀ t₁, (flagToOutF lfCmpF (fun s ↦ decide (s = .blank))).HaltsWith inp t₁
      (setWorkTape ts lfCmpF (Function.update (ts.workTapes lfCmpF) 0 (cmpSym a' b')) 0) 1
      (setWorkTape ts lfOutF (flagSym (decide (a' = b'))) 0) := fun t₁ ↦ by
    have hcmp_eq : decide (cmpSym a' b' = .blank) = decide (a' = b') := by
      by_cases h : a' = b' <;> simp [cmpSym, h]; split_ifs <;> simp
    have hf := haltsWith_flagToOutF (by decide : lfCmpF ≠ lfOutF)
      (fun s ↦ decide (s = .blank)) inp t₁ ts (cmpSym a' b') hCmp_b hCmp_h hout hohd
    rwa [hcmp_eq] at hf
  exact haltsWith_mono (haltsWith_seq_any ha1 ha2) (by omega)

private theorem isBinTape_lt_two_pow_iff {f : ℤ → RATMSym} {W val L : ℕ}
    (hf : IsBinTape f W val) :
    val < 2 ^ L ↔ ∀ j : ℕ, min L W ≤ j → j < W → f j = .zero := by
  constructor
  · intro hlt j hj_ge hj_lt
    have hLW : L < W := by omega
    have hj_geL : L ≤ j := by simpa [min_eq_left hLW.le] using hj_ge
    rcases hf.1 j hj_lt with h0 | h1
    · exact h0
    · exfalso
      have hterm : 2 ^ j ≤ val := by
        calc 2 ^ j = (if f j = .one then 1 else 0) * 2 ^ j := by simp [h1]
          _ ≤ ∑ i ∈ Finset.range W, (if f (i : ℤ) = .one then 1 else 0) * 2 ^ i :=
              Finset.single_le_sum (f := fun i : ℕ ↦ (if f (i : ℤ) = .one then 1 else 0) * 2 ^ i)
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hj_lt)
          _ = val := hf.2.2
      have hpow : 2 ^ L ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj_geL
      omega
  · intro hzero
    by_cases hWL : W ≤ L
    · exact lt_of_lt_of_le (isBinTape_lt hf) (Nat.pow_le_pow_right (by decide) hWL)
    · have hLW : L < W := Nat.lt_of_not_le hWL
      have hval : val = ∑ i ∈ Finset.range L, (if f i = .one then 1 else 0) * 2 ^ i := by
        rw [← hf.2.2, ← Finset.sum_range_add_sum_Ico _ hLW.le]
        have hsum0 : ∑ i ∈ Finset.Ico L W, (if f i = .one then 1 else 0) * 2 ^ i = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            rw [Finset.mem_Ico] at hi
            have hfi := hzero i (by simpa [min_eq_left hLW.le] using hi.1) hi.2
            simp [hfi]
        omega
      rw [hval]
      exact sum_two_pow_lt L _ (fun i _ ↦ by split_ifs <;> omega)

private theorem haltsWith_scanZeroToBlank {k : ℕ} (src : Fin k) (inp : ℕ → RATMSym)
    (W val r₀ : ℕ) (hr₀ : r₀ ≤ W) (ts : RATMTapes k)
    (hsrc : IsBinTape (ts.workTapes src) W val) :
    ∃ r_end : ℕ, r₀ ≤ r_end ∧ r_end ≤ W ∧
      (r_end = W ↔ ∀ j : ℕ, r₀ ≤ j → j < W → ts.workTapes src j = .zero) ∧
      (if r_end = W then ts.workTapes src r_end = .blank else ts.workTapes src r_end = .one) ∧
      ∀ t₁, (whileLoop (fun _ ws _ ↦ decide (ws src = .zero)) (workMoveRight src)).HaltsAt
        inp t₁ (setWorkTape ts src (ts.workTapes src) r₀) (2 * (r_end - r₀) + 1)
        (setWorkTape ts src (ts.workTapes src) r_end) := by
  classical
  let P : Prop := ∃ j : ℕ, r₀ ≤ j ∧ j < W ∧ ts.workTapes src j ≠ .zero
  let r_end : ℕ := if h : P then Nat.find h else W
  have hr_ge : r₀ ≤ r_end := by
    by_cases h : P
    · simp only [r_end, h, ↓reduceDIte]; exact (Nat.find_spec h).1
    · simp only [r_end, h, ↓reduceDIte]; exact hr₀
  have hr_le : r_end ≤ W := by
    by_cases h : P
    · simp only [r_end, h, ↓reduceDIte]; exact (Nat.find_spec h).2.1.le
    · simp only [r_end, h, ↓reduceDIte, le_refl]
  have hzero : ∀ j : ℕ, r₀ ≤ j → j < r_end → ts.workTapes src j = .zero := by
    intro j hj1 hj2
    by_cases h : P
    · simp only [r_end, h, ↓reduceDIte] at hj2
      by_contra hne
      exact Nat.find_min h hj2 ⟨hj1, lt_of_lt_of_le hj2 (Nat.find_spec h).2.1.le, hne⟩
    · simp only [r_end, h, ↓reduceDIte] at hj2
      by_contra hne
      exact h ⟨j, hj1, hj2, hne⟩
  have hiff : r_end = W ↔ ∀ j : ℕ, r₀ ≤ j → j < W → ts.workTapes src j = .zero := by
    constructor
    · intro heq j hj1 hj2; exact hzero j hj1 (heq ▸ hj2)
    · intro hall
      by_cases h : P
      · exfalso; rcases h with ⟨j, hj1, hj2, hne⟩; exact hne (hall j hj1 hj2)
      · simp [r_end, h]
  have hstop : if r_end = W then ts.workTapes src r_end = .blank
      else ts.workTapes src r_end = .one := by
    by_cases h : P
    · have hspec := Nat.find_spec h
      have hneW : r_end ≠ W := by
        simp only [r_end, h, ↓reduceDIte, ne_eq]
        exact hspec.2.1.ne
      simp only [r_end, h, ↓reduceDIte, hspec.2.1.ne, ↓reduceIte]
      rcases hsrc.1 (Nat.find h) hspec.2.1 with h0 | h1
      · exact absurd h0 hspec.2.2
      · exact h1
    · have heqW : r_end = W := by simp [r_end, h]
      simp [heqW, hsrc.2.1 (W : ℤ) (Or.inr le_rfl)]
  refine ⟨r_end, hr_ge, hr_le, hiff, hstop, fun t₁ ↦ ?_⟩
  have hloop : ∀ m r t, r₀ ≤ r → r + m = r_end →
      (whileLoop (fun _ ws _ ↦ decide (ws src = .zero)) (workMoveRight src)).HaltsAt
        inp t (setWorkTape ts src (ts.workTapes src) r) (2 * m + 1)
        (setWorkTape ts src (ts.workTapes src) r_end) := by
    intro m
    induction m with
    | zero =>
        intro r t _ hrm
        have hr_eq : r = r_end := by omega
        subst hr_eq
        have hcond : (fun _ (ws : Fin k → RATMSym) _ ↦ decide (ws src = .zero))
            (inp (readIdxAddr (t + 1) (setWorkTape ts src (ts.workTapes src) r_end).idxTape))
            (fun i ↦ (setWorkTape ts src (ts.workTapes src) r_end).workTapes i
              ((setWorkTape ts src (ts.workTapes src) r_end).workHeads i))
            ((setWorkTape ts src (ts.workTapes src) r_end).idxTape
              (setWorkTape ts src (ts.workTapes src) r_end).idxHead) = false := by
          simp only [setWorkTape, Function.update_self, decide_eq_false_iff_not]
          split_ifs at hstop <;> simp [hstop]
        exact haltsAt_whileLoop_false hcond
    | succ m ih =>
        intro r t hr_ge' hrm
        have hcond : (fun _ (ws : Fin k → RATMSym) _ ↦ decide (ws src = .zero))
            (inp (readIdxAddr (t + 1) (setWorkTape ts src (ts.workTapes src) r).idxTape))
            (fun i ↦ (setWorkTape ts src (ts.workTapes src) r).workTapes i
              ((setWorkTape ts src (ts.workTapes src) r).workHeads i))
            ((setWorkTape ts src (ts.workTapes src) r).idxTape
              (setWorkTape ts src (ts.workTapes src) r).idxHead) = true := by
          have hz : ts.workTapes src (r : ℤ) = .zero := hzero r hr_ge' (by omega)
          simp [setWorkTape, hz]
        dsimp only [workMoveRight]
        change (whileLoop (fun _ ws _ ↦ decide (ws src = .zero))
            (workAct src fun _ sym ↦ (sym, .right))).HaltsAt
          inp t (setWorkTape ts src (ts.workTapes src) r) (2 * (m + 1) + 1)
          (setWorkTape ts src (ts.workTapes src) r_end)
        have hmv' : (workAct src fun _ sym ↦ (sym, .right)).HaltsAt inp (t + 1)
            (setWorkTape ts src (ts.workTapes src) r) 1
            (setWorkTape ts src (ts.workTapes src) ((r + 1 : ℕ) : ℤ)) := by
          have h0 := haltsAt_workAct src (fun _ sym ↦ (sym, .right)) inp (t + 1)
            (setWorkTape ts src (ts.workTapes src) r)
          have hhead :
              (setWorkTape ts src (ts.workTapes src) (r : ℤ)).workHeads src +
                TapeMove.right.delta = ((r + 1 : ℕ) : ℤ) := by
            simp [setWorkTape, TapeMove.delta]
          have heq' :
              setWorkTape (setWorkTape ts src (ts.workTapes src) (r : ℤ)) src
                (Function.update ((setWorkTape ts src (ts.workTapes src) (r : ℤ)).workTapes src)
                  ((setWorkTape ts src (ts.workTapes src) (r : ℤ)).workHeads src)
                  ((setWorkTape ts src (ts.workTapes src) (r : ℤ)).workTapes src
                    ((setWorkTape ts src (ts.workTapes src) (r : ℤ)).workHeads src)))
                ((setWorkTape ts src (ts.workTapes src) (r : ℤ)).workHeads src +
                  TapeMove.right.delta) =
              setWorkTape ts src (ts.workTapes src) ((r + 1 : ℕ) : ℤ) := by
            rw [setWorkTape_overwrite, hhead]
            simp only [setWorkTape, Function.update_self, Function.update_eq_self]
          simpa [heq', TapeMove.delta] using h0
        have hnext := ih (r + 1) (t + 1 + 1) (by omega) (by omega)
        have hres := haltsAt_whileLoop_step hcond hmv' hnext
        simpa [show 1 + 1 + (2 * m + 1) = 2 * (m + 1) + 1 by omega] using hres
  exact hloop (r_end - r₀) r₀ t₁ le_rfl (by omega)

/-- Check `val < 2 ^ (mult * (binLen n + 2))` on binary tape `src` (`src ∉ {lfULen, lfTmp1,
lfOutF}`), writing `flagSym ok` onto `lfOutF` and cleaning `lfTmp1`. -/
@[expose] def checkLtTwoPowTape (src : Fin leafK) (mult : ℕ) : TMBlock leafK :=
  seq (buildLinearUnary lfULen lfTmp1 (2 * mult) mult)
    (seq (advanceByUOrEnd lfTmp1 src)
      (seq (whileLoop (fun _ ws _ ↦ decide (ws src = .zero)) (workMoveRight src))
        (seq (ifElse (fun _ ws _ ↦ decide (ws src = .blank))
            (noop leafK) (workWrite lfOutF .one .stay))
          (seq (rewindAnyWork src) (clearWork lfTmp1)))))

theorem haltsWith_checkLtTwoPowTape {src : Fin leafK}
    (_hsUL : src ≠ lfULen) (hsT1 : src ≠ lfTmp1) (hsO : src ≠ lfOutF)
    (mult : ℕ) (inp : ℕ → RATMSym) (t₀ W val n : ℕ) (ts : RATMTapes leafK)
    (hsrc : IsBinTape (ts.workTapes src) W val) (hshd : ts.workHeads src = 0)
    (hUL : IsUnaryTape (ts.workTapes lfULen) (binLen n)) (hULhd : ts.workHeads lfULen = 0)
    (hT1_b : IsBlankTape (ts.workTapes lfTmp1)) (hT1_h : ts.workHeads lfTmp1 = 0)
    (hout : IsBlankTape (ts.workTapes lfOutF)) (hohd : ts.workHeads lfOutF = 0) :
    (checkLtTwoPowTape src mult).HaltsWith inp t₀ ts
      (16 * (mult + 1) ^ 2 * (binLen n + 2) + 4 * W + 30)
      (setWorkTape ts lfOutF (flagSym (decide (val < 2 ^ (mult * (binLen n + 2))))) 0) := by
  let L := mult * (binLen n + 2)
  have hL_eq : 2 * mult + mult * binLen n = L := by ring
  obtain ⟨f_uL, hf_uL, ha1⟩ := haltsWith_buildLinearUnary (by decide : lfULen ≠ lfTmp1)
    inp t₀ (2 * mult) mult (binLen n) ts (fun j hj ↦ by simp [hUL.1 j hj])
    (hUL.2 (-1) (Or.inl (by decide))) (hUL.2 (binLen n : ℤ) (Or.inr le_rfl)) hULhd hT1_b hT1_h
  rw [hL_eq, setWorkTape_swap_unchanged (by decide : lfTmp1 ≠ lfULen) ts f_uL 0 hULhd] at ha1
  rw [hL_eq] at hf_uL
  let ts1 := setWorkTape ts lfTmp1 f_uL 0
  have ha2 : ∀ t₁, (advanceByUOrEnd lfTmp1 src).HaltsWith inp t₁ ts1 (4 * L + 6)
      (setWorkTape ts1 src (ts.workTapes src) (min L W : ℕ)) := fun t₁ ↦ by
    have h := haltsWith_advanceByUOrEnd hsT1.symm inp t₁ L 0 W val (Nat.zero_le W) ts1
      (by simpa [ts1] using hf_uL) (by simp [ts1])
      (by simpa [ts1, hsT1] using hsrc) (by simp [ts1, hsT1, hshd])
    rw [setWorkTape_swap_unchanged hsT1 ts1 _ (min (0 + L) W : ℕ) (by simp [ts1])] at h
    simpa [ts1, hsT1] using h
  let r₀ := min L W
  obtain ⟨r_end, hr_ge, hr_le, hiff, hstop, ha3⟩ := haltsWith_scanZeroToBlank src inp W val r₀
    (min_le_right L W) ts1 (by simpa [ts1, hsT1] using hsrc)
  have hok_iff : r_end = W ↔ val < 2 ^ L := by
    rw [hiff, isBinTape_lt_two_pow_iff hsrc]; simp [ts1, hsT1, r₀]
  have hts1_src : ts1.workTapes src = ts.workTapes src := by simp [ts1, hsT1]
  rw [hts1_src] at hstop
  have hT1O : lfTmp1 ≠ lfOutF := by decide
  let ok := decide (val < 2 ^ L)
  have ha4 : ∀ t₃,
      (ifElse (fun _ ws _ ↦ decide (ws src = .blank))
          (noop leafK) (workWrite lfOutF .one .stay)).HaltsWith
        inp t₃ (setWorkTape ts1 src (ts.workTapes src) r_end) 2
        (setWorkTape (setWorkTape ts1 src (ts.workTapes src) r_end) lfOutF (flagSym ok) 0) := by
    intro t₃
    by_cases hlt : val < 2 ^ L
    · have hrW : r_end = W := hok_iff.mpr hlt
      have hb : ts.workTapes src r_end = .blank := by simpa [hrW] using hstop
      have hcond : (fun _ (ws : Fin leafK → RATMSym) _ ↦ decide (ws src = .blank))
          (inp (readIdxAddr (t₃ + 1) (setWorkTape ts1 src (ts.workTapes src) r_end).idxTape))
          (fun i ↦ (setWorkTape ts1 src (ts.workTapes src) r_end).workTapes i
            ((setWorkTape ts1 src (ts.workTapes src) r_end).workHeads i))
          ((setWorkTape ts1 src (ts.workTapes src) r_end).idxTape
            (setWorkTape ts1 src (ts.workTapes src) r_end).idxHead) = true := by
        simp [setWorkTape, hb]
      have hno := haltsWith_ifElse_true (cond := fun _ ws _ ↦ decide (ws src = .blank))
        (B := workWrite lfOutF .one .stay) hcond
        (haltsWith_noop inp (t₃ + 1) (setWorkTape ts1 src (ts.workTapes src) r_end))
      have heq_t : setWorkTape (setWorkTape ts1 src (ts.workTapes src) r_end) lfOutF
          (flagSym ok) 0 = setWorkTape ts1 src (ts.workTapes src) r_end := by
        have hok_t : ok = true := by simp [ok, hlt]
        rw [hok_t]
        exact setWorkTape_blank_eq _ lfOutF (flagSym true) isBlankTape_flagSym_true
          (by simp [setWorkTape, hsO.symm, ts1, hT1O.symm, hout])
          (by simp [setWorkTape, hsO.symm, ts1, hT1O.symm, hohd])
      rw [heq_t]
      exact haltsWith_mono hno (by omega)
    · have hneW : r_end ≠ W := fun h ↦ hlt (hok_iff.mp h)
      have hb : ts.workTapes src r_end = .one := by simpa [hneW] using hstop
      have hcond : (fun _ (ws : Fin leafK → RATMSym) _ ↦ decide (ws src = .blank))
          (inp (readIdxAddr (t₃ + 1) (setWorkTape ts1 src (ts.workTapes src) r_end).idxTape))
          (fun i ↦ (setWorkTape ts1 src (ts.workTapes src) r_end).workTapes i
            ((setWorkTape ts1 src (ts.workTapes src) r_end).workHeads i))
          ((setWorkTape ts1 src (ts.workTapes src) r_end).idxTape
            (setWorkTape ts1 src (ts.workTapes src) r_end).idxHead) = false := by
        simp [setWorkTape, hb]
      have hwr := haltsWith_workAct lfOutF (fun _ _ ↦ (.one, .stay)) inp (t₃ + 1)
        (setWorkTape ts1 src (ts.workTapes src) r_end)
      dsimp only [workWrite] at *
      have hok_f : ok = false := by simp [ok, hlt]
      have heq_f : setWorkTape (setWorkTape ts1 src (ts.workTapes src) r_end) lfOutF
          (Function.update
            ((setWorkTape ts1 src (ts.workTapes src) r_end).workTapes lfOutF)
            ((setWorkTape ts1 src (ts.workTapes src) r_end).workHeads lfOutF) RATMSym.one)
          ((setWorkTape ts1 src (ts.workTapes src) r_end).workHeads lfOutF + TapeMove.stay.delta) =
          setWorkTape (setWorkTape ts1 src (ts.workTapes src) r_end) lfOutF (flagSym ok) 0 := by
        have ht_out : (setWorkTape ts1 src (ts.workTapes src) r_end).workTapes lfOutF =
            ts.workTapes lfOutF := by simp [setWorkTape, hsO.symm, ts1, hT1O.symm]
        have hh_out : (setWorkTape ts1 src (ts.workTapes src) r_end).workHeads lfOutF = 0 := by
          simp [setWorkTape, hsO.symm, ts1, hT1O.symm, hohd]
        have hf_eq : Function.update (ts.workTapes lfOutF) 0 RATMSym.one = flagSym ok := by
          funext z; by_cases hz : z = 0 <;> simp [hz, hok_f, flagSym, hout z]
        simp [ht_out, hh_out, TapeMove.delta, hf_eq]
      rw [heq_f] at hwr
      exact haltsWith_ifElse_false (cond := fun _ ws _ ↦ decide (ws src = .blank))
        (A := noop leafK) hcond hwr
  have ha5 : ∀ t₄, (rewindAnyWork src).HaltsWith inp t₄
      (setWorkTape (setWorkTape ts1 src (ts.workTapes src) r_end) lfOutF (flagSym ok) 0)
      (2 * W + 5) (setWorkTape ts1 lfOutF (flagSym ok) 0) := fun t₄ ↦ by
    have hnb : ∀ j : ℕ, j < W → ts.workTapes src j ≠ .blank := fun j hj ↦ by
      rcases hsrc.1 j hj with h | h <;> simp [h]
    have hrw := haltsWith_rewindAnyWork src inp t₄ W r_end hr_le
      (setWorkTape (setWorkTape ts1 src (ts.workTapes src) r_end) lfOutF (flagSym ok) 0)
      (fun j hj ↦ by simp [setWorkTape, hsO, hnb j hj])
      (by simp [setWorkTape, hsO, hsrc.2.1 (-1) (Or.inl (by decide))])
      (by simp [setWorkTape, hsO, hsrc.2.1 (W : ℤ) (Or.inr le_rfl)])
      (by simp [setWorkTape, hsO])
    have heq5 : setWorkTape
        (setWorkTape (setWorkTape ts1 src (ts.workTapes src) r_end) lfOutF (flagSym ok) 0)
        src (ts.workTapes src) 0 = setWorkTape ts1 lfOutF (flagSym ok) 0 := by
      rw [setWorkTape_comm hsO.symm, setWorkTape_overwrite]
      have hs1_eq : setWorkTape (setWorkTape ts1 src (ts.workTapes src) 0) lfOutF (flagSym ok) 0 =
          setWorkTape ts1 lfOutF (flagSym ok) 0 := by
        congr 1
        ext j z
        · by_cases hj : j = src <;> simp [hj, setWorkTape, ts1, hsT1]
        · by_cases hj : j = src <;> simp [hj, setWorkTape, ts1, hsT1, hshd]
        · rfl
        · rfl
      exact hs1_eq
    have heq5' :
        setWorkTape (setWorkTape (setWorkTape ts1 src (ts.workTapes src) r_end)
            lfOutF (flagSym ok) 0)
          src ((setWorkTape (setWorkTape ts1 src (ts.workTapes src) r_end) lfOutF
            (flagSym ok) 0).workTapes src) 0 =
          setWorkTape ts1 lfOutF (flagSym ok) 0 := by
      have htp : (setWorkTape (setWorkTape ts1 src (ts.workTapes src) r_end) lfOutF
          (flagSym ok) 0).workTapes src = ts.workTapes src := by
        simp [setWorkTape, hsO]
      rw [htp]
      exact heq5
    rwa [heq5'] at hrw
  have ha6 : ∀ t₅, (clearWork lfTmp1).HaltsWith inp t₅ (setWorkTape ts1 lfOutF (flagSym ok) 0)
      (4 * L + 5) (setWorkTape ts lfOutF (flagSym ok) 0) := fun t₅ ↦ by
    have hc := haltsWith_clearUnary lfTmp1 inp t₅ L
      (setWorkTape ts lfOutF (flagSym ok) 0) f_uL hf_uL
      (by simp [setWorkTape, hT1O, hT1_b]) (by simp [setWorkTape, hT1O, hT1_h])
    rwa [setWorkTape_comm hT1O.symm] at hc
  have ha3' : ∀ t₂,
      (whileLoop (fun _ ws _ ↦ decide (ws src = .zero)) (workMoveRight src)).HaltsWith
        inp t₂ (setWorkTape ts1 src (ts.workTapes src) r₀) (2 * (r_end - r₀) + 1)
        (setWorkTape ts1 src (ts.workTapes src) r_end) := fun t₂ ↦ by
    refine ⟨_, le_rfl, ?_⟩
    simpa [ts1, hsT1] using ha3 t₂
  have hall := haltsWith_seq_any ha1 fun t₁ ↦
    haltsWith_seq_any (ha2 t₁) fun t₂ ↦
      haltsWith_seq_any (ha3' t₂) fun t₃ ↦
        haltsWith_seq_any (ha4 t₃) fun t₄ ↦
          haltsWith_seq_any (ha5 t₄) ha6
  dsimp only [checkLtTwoPowTape]
  refine haltsWith_mono hall ?_
  have hlin : 4 * (2 * mult) + 5 + mult * (4 * L + 6 * binLen n + 10) + 8 * L ≤
      16 * (mult + 1) ^ 2 * (binLen n + 2) := by
    have : L = mult * (binLen n + 2) := rfl
    nlinarith
  omega

end TMBlock

end Papers.lipics_mfcs_2024_10
