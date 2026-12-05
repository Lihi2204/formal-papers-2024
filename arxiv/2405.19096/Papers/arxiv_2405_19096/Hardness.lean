module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Borgwardt, Filippo De Bortoli,
   Patrick Koopmann, "The Precise Complexity of Reasoning in $\mathcal{ALC}$ with
   $\omega$-Admissible Concrete Domains (Extended Version)", arXiv:2405.19096,
   https://arxiv.org/abs/2405.19096. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Alternating
public import Papers.arxiv_2405_19096.SyntaxPolyTime
public import Papers.arxiv_2405_19096.UpperBound

import CslibFrontier.Computability.Complexity.Classes.Alternation.SpaceGame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Space
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import Mathlib.Tactic.Linarith

/-!
# `EXP`-Hardness and `EXP`-Completeness of Consistency in $\mathcal{ALC}(\mathfrak{D})$

This module proves `EXP`-hardness of ontology consistency in pure $\mathcal{ALC}$ (and hence in
$\mathcal{ALC}(\mathfrak{D})$ over any concrete domain $\mathfrak{D}$) by a polynomial-time
many-one reduction from `APSPACE` using `Cslib.Complexity.APSPACE_eq_EXP`, and combines it with
`consistent_mem_EXP` to obtain **Theorem 1** (`thm:consistency-exptime`, `main.tex:665-670`).

The reduction `atmToOntology` uses zero concrete-domain restrictions and zero features, encoding
configurations of a polynomial-space alternating Turing machine (within work-tape window `[-S, S]`)
using pure $\mathcal{ALC}$ concept names and two roles `r₀ = 0` (`false` branch) and `r₁ = 1`
(`true` branch).

## Main definitions

* `atmToOntology`: pure-$\mathcal{ALC}$ polynomial-time reduction from a space-bounded
  `MultiTapeATM` on input word `w` to ontology consistency.

## Main results

* `consistent_polyTimeHard_EXP`: `PolyTimeHard @EXP (encOntology v) (Consistent D)` for every
  concrete domain `D`.
* `theorem_consistency_exptime`: **Theorem 1** (`thm:consistency-exptime`, `main.tex:665-670`),
  `PolyTimeComplete @EXP (encOntology v) (Consistent D)` for every `IsExpTimeOmegaAdmissible`
  concrete domain `D`.
-/

open FirstOrder FirstOrder.Language Cslib.Logic Cslib.Complexity Turing Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

public section

namespace Papers.arxiv_2405_19096

/-! ### Pure-$\mathcal{ALC}$ Encoding of Polynomial-Space Alternating Turing Machines -/

section ATMReduction

private def optBoolCode : Option Bool → ℕ
  | none => 0
  | some false => 1
  | some true => 2

private theorem optBoolCode_lt (s : Option Bool) : optBoolCode s < 3 := by
  cases s with
  | none => decide
  | some b => cases b <;> decide

private theorem optBoolCode_injective : Function.Injective optBoolCode := by
  intro a b h
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> simp [optBoolCode] at h ⊢

private def outCode (word : List Bool) : Fin 3 :=
  if word = [] then 0 else if word = [true] then 1 else 2

private def nextOutCode (o : Fin 3) (emit : Option Bool) : Fin 3 :=
  match emit with
  | none => o
  | some true => if o == 0 then 1 else 2
  | some false => 2

private theorem outCode_append (word : List Bool) (emit : Option Bool) :
    outCode (word ++ emit.toList) = nextOutCode (outCode word) emit := by
  cases emit with
  | none => simp [nextOutCode]
  | some b =>
    cases b
    · simp only [Option.toList_some, outCode, nextOutCode]
      cases word with
      | nil => simp
      | cons x xs => simp
    · simp only [Option.toList_some, outCode, nextOutCode]
      cases word with
      | nil => simp
      | cons x xs =>
        by_cases h1 : x :: xs = [true]
        · rw [h1]; decide
        · simp [h1]

private theorem outCode_eq_one_iff {word : List Bool} : outCode word = 1 ↔ word = [true] := by
  unfold outCode
  split_ifs with h1 h2
  · subst h1; decide
  · simp [h2]
  · simp [h2]

private def inputSymAt (w : List Bool) (i : ℕ) : Option Bool :=
  if i == 0 then none else w[i - 1]?

private theorem inputSymAt_eq_cfg {k : ℕ} {State : Type} {w : List Bool}
    (c : Cfg k Bool State w) :
    inputSymAt w c.inputPos.val = c.inputSymbol := by
  unfold inputSymAt
  by_cases h0 : c.inputPos.val = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte]
    exact (inputSymbol_eq_none_of_boundary (Or.inl h0)).symm
  · simp only [beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : c.inputPos.val - 1 < w.length
    · rw [List.getElem?_eq_getElem hlt]
      exact (inputSymbolInner (c.inputPos.val - 1) (by omega) hlt).symm
    · have hright : c.inputPos.val = w.length + 1 := by
        have := c.inputPos.isLt
        omega
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)]
      exact (inputSymbol_eq_none_of_boundary (Or.inr hright)).symm

private def moveInPosNat (n i : ℕ) (dir : SignType) : ℕ :=
  match dir with
  | .neg => i - 1
  | .zero => i
  | .pos => min (i + 1) (n + 1)

private theorem moveInPosNat_eq {n : ℕ} (pos : Fin (n + 2)) (dir : SignType) :
    moveInPosNat n pos.val dir = (moveInputPos pos dir).val := by
  have h := val_moveInputPos_eq pos dir
  have hlt := pos.isLt
  cases dir <;> simp only [moveInPosNat, SignType.cast] at h ⊢ <;> omega

private def moveWorkPosNat (W p : ℕ) (dir : SignType) : ℕ :=
  match dir with
  | .neg => p - 1
  | .zero => p
  | .pos => min (p + 1) (W - 1)

/-! #### Disjoint Atom ID Scheme (mod 8) -/

private def aInit : ℕ := 0

private def aState {State : Type} [Fintype State]
    (eSt : State ≃ Fin (Fintype.card State)) (q : Option State) : ℕ :=
  8 * (match q with | none => 0 | some s => (eSt s).val + 1) + 1

private def aOut (o : Fin 3) : ℕ := 8 * o.val + 2

private def aInPos (i : ℕ) : ℕ := 8 * i + 3

private def aInSym (s : Option Bool) : ℕ := 8 * optBoolCode s + 4

private def aSym {k : ℕ} (t : Fin k) (s : Option Bool) : ℕ :=
  8 * (t.val * 3 + optBoolCode s) + 5

private def aHead {k : ℕ} (W : ℕ) (t : Fin k) (p : ℕ) : ℕ :=
  8 * (t.val * W + p) + 6

private def aCell {k : ℕ} (W : ℕ) (t : Fin k) (p : ℕ) (s : Option Bool) : ℕ :=
  8 * ((t.val * W + p) * 3 + optBoolCode s) + 7

private def roleOfBool (b : Bool) : ℕ := if b then 1 else 0

private def optBoolList : List (Option Bool) := [none, some false, some true]

private theorem mem_optBoolList (s : Option Bool) : s ∈ optBoolList := by
  rcases s with _ | (_ | _) <;> simp [optBoolList]

private def condConcept {L : Language.{0, 0}} {k : ℕ} {State : Type} [Fintype State]
    (eSt : State ≃ Fin (Fintype.card State))
    (q : State) (inSym : Option Bool) (workSyms : Fin k → Option Bool) : Concept L :=
  bigAnd (Concept.atom (aState eSt (some q)) :: Concept.atom (aInSym inSym) ::
    (List.finRange k).map fun t => Concept.atom (aSym t (workSyms t)))

private theorem mem_evalConcept_bigAnd {L : Language.{0, 0}} {D : Type*} [L.Structure D]
    (I : Interpretation D) (cs : List (Concept L)) (d : I.Dom) :
    d ∈ evalConcept I (bigAnd cs) ↔ ∀ C ∈ cs, d ∈ evalConcept I C := by
  induction cs with
  | nil => simp
  | cons C rest ih =>
    cases rest with
    | nil => simp
    | cons C₂ rest' =>
      rw [bigAnd_cons_cons, evalConcept_and, Set.mem_inter_iff, ih]
      simp

private theorem mem_evalConcept_condConcept {L : Language.{0, 0}} {k : ℕ} {State : Type}
    [Fintype State] (eSt : State ≃ Fin (Fintype.card State)) {D : Type*} [L.Structure D]
    (I : Interpretation D) (q : State) (inSym : Option Bool) (workSyms : Fin k → Option Bool)
    (d : I.Dom) :
    d ∈ evalConcept I (condConcept (L := L) eSt q inSym workSyms) ↔
      d ∈ I.interpConcept (aState eSt (some q)) ∧
      d ∈ I.interpConcept (aInSym inSym) ∧
      ∀ t : Fin k, d ∈ I.interpConcept (aSym t (workSyms t)) := by
  unfold condConcept
  rw [mem_evalConcept_bigAnd]
  simp only [List.mem_cons, List.mem_map, List.mem_finRange, true_and, forall_eq_or_imp,
    evalConcept_atom]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun t => by simpa [evalConcept_atom] using h3 _ ⟨t, rfl⟩⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, by rintro _ ⟨t, rfl⟩; simpa [evalConcept_atom] using h3 t⟩

/-! #### Modular GCI Families of `atmToOntology` -/

private noncomputable def atmAllTuples (k : ℕ) (State : Type) [Fintype State] :
    List (State × Option Bool × (Fin k → Option Bool)) :=
  (Finset.univ : Finset (State × Option Bool × (Fin k → Option Bool))).toList

private def atmInitGCIs {L : Language.{0, 0}} {k : ℕ} {State : Type} [Fintype State]
    (eSt : State ≃ Fin (Fintype.card State)) (atm : MultiTapeATM k Bool State)
    (S W : ℕ) : List (GCI L) :=
  [ ⟨.atom aInit, .atom (aState eSt (some atm.toPTM.initial))⟩,
    ⟨.atom aInit, .atom (aOut 0)⟩,
    ⟨.atom aInit, .atom (aInPos 1)⟩ ] ++
  (List.finRange k).map (fun t => ⟨.atom aInit, .atom (aHead W t S)⟩) ++
  (List.finRange k).flatMap (fun t =>
    (List.range W).map fun p => ⟨.atom aInit, .atom (aCell W t p none)⟩)

private def atmHaltGCIs {L : Language.{0, 0}} {State : Type} [Fintype State]
    (eSt : State ≃ Fin (Fintype.card State)) : List (GCI L) :=
  [ ⟨.and (.atom (aState eSt none)) (.atom (aOut 0)), .neg .top⟩,
    ⟨.and (.atom (aState eSt none)) (.atom (aOut 2)), .neg .top⟩ ]

private def atmReadInGCIs {L : Language.{0, 0}} (w : List Bool) : List (GCI L) :=
  (List.range (w.length + 2)).map fun i => ⟨.atom (aInPos i), .atom (aInSym (inputSymAt w i))⟩

private def atmReadWorkGCIs {L : Language.{0, 0}} (k W : ℕ) : List (GCI L) :=
  (List.finRange k).flatMap fun t =>
    (List.range W).flatMap fun p =>
      optBoolList.map fun s =>
        ⟨.and (.atom (aHead W t p)) (.atom (aCell W t p s)), .atom (aSym t s)⟩

private def atmUniqHeadGCIs {L : Language.{0, 0}} (k W : ℕ) : List (GCI L) :=
  (List.finRange k).flatMap fun t =>
    (List.range W).flatMap fun p₁ =>
      (List.range W).flatMap fun p₂ =>
        if p₁ == p₂ then [] else [⟨.atom (aHead W t p₁), .neg (.atom (aHead W t p₂))⟩]

private def atmFrameGCIs {L : Language.{0, 0}} (k W : ℕ) : List (GCI L) :=
  (List.finRange k).flatMap fun t =>
    (List.range W).flatMap fun p =>
      optBoolList.map fun s =>
        ⟨.and (.neg (.atom (aHead W t p))) (.atom (aCell W t p s)),
          .and (.forallRole 0 (.atom (aCell W t p s)))
            (.forallRole 1 (.atom (aCell W t p s)))⟩

private noncomputable def atmBranchGCIs {L : Language.{0, 0}} {k : ℕ} {State : Type} [Fintype State]
    (eSt : State ≃ Fin (Fintype.card State)) (atm : MultiTapeATM k Bool State) : List (GCI L) :=
  (atmAllTuples k State).map fun tup =>
    let cond := condConcept (L := L) eSt tup.1 tup.2.1 tup.2.2
    if atm.universal tup.1 then
      ⟨cond, .and (.existsRole 0 .top) (.existsRole 1 .top)⟩
    else
      ⟨cond, .or (.existsRole 0 .top) (.existsRole 1 .top)⟩

private noncomputable def atmStepStateGCIs {L : Language.{0, 0}} {k : ℕ} {State : Type}
    [Fintype State] (eSt : State ≃ Fin (Fintype.card State))
    (atm : MultiTapeATM k Bool State) : List (GCI L) :=
  (atmAllTuples k State).flatMap fun tup =>
    let cond := condConcept (L := L) eSt tup.1 tup.2.1 tup.2.2
    [false, true].map fun b =>
      let act := atm.action tup.1 tup.2.1 tup.2.2 b
      ⟨cond, .forallRole (roleOfBool b) (.atom (aState eSt act.state))⟩

private noncomputable def atmStepOutGCIs {L : Language.{0, 0}} {k : ℕ} {State : Type}
    [Fintype State] (eSt : State ≃ Fin (Fintype.card State))
    (atm : MultiTapeATM k Bool State) : List (GCI L) :=
  (atmAllTuples k State).flatMap fun tup =>
    let cond := condConcept (L := L) eSt tup.1 tup.2.1 tup.2.2
    [false, true].flatMap fun b =>
      let act := atm.action tup.1 tup.2.1 tup.2.2 b
      (List.finRange 3).map fun o =>
        ⟨.and cond (.atom (aOut o)),
          .forallRole (roleOfBool b) (.atom (aOut (nextOutCode o act.output)))⟩

private noncomputable def atmStepInPosGCIs {L : Language.{0, 0}} {k : ℕ} {State : Type}
    [Fintype State] (eSt : State ≃ Fin (Fintype.card State)) (atm : MultiTapeATM k Bool State)
    (n : ℕ) : List (GCI L) :=
  (atmAllTuples k State).flatMap fun tup =>
    let cond := condConcept (L := L) eSt tup.1 tup.2.1 tup.2.2
    [false, true].flatMap fun b =>
      let act := atm.action tup.1 tup.2.1 tup.2.2 b
      (List.range (n + 2)).map fun i =>
        ⟨.and cond (.atom (aInPos i)),
          .forallRole (roleOfBool b) (.atom (aInPos (moveInPosNat n i act.inputTape)))⟩

private noncomputable def atmStepWorkGCIs {L : Language.{0, 0}} {k : ℕ} {State : Type}
    [Fintype State] (eSt : State ≃ Fin (Fintype.card State)) (atm : MultiTapeATM k Bool State)
    (W : ℕ) : List (GCI L) :=
  (atmAllTuples k State).flatMap fun tup =>
    let cond := condConcept (L := L) eSt tup.1 tup.2.1 tup.2.2
    [false, true].flatMap fun b =>
      let act := atm.action tup.1 tup.2.1 tup.2.2 b
      (List.finRange k).flatMap fun t =>
        (List.range W).flatMap fun p =>
          let headGCI : GCI L :=
            ⟨.and cond (.atom (aHead W t p)),
              .forallRole (roleOfBool b)
                (.atom (aHead W t (moveWorkPosNat W p (act.workTapes t).2)))⟩
          let writeGCIs : List (GCI L) :=
            match (act.workTapes t).1 with
            | some s' =>
              [⟨.and cond (.atom (aHead W t p)),
                .forallRole (roleOfBool b) (.atom (aCell W t p s'))⟩]
            | none =>
              optBoolList.map fun s =>
                ⟨.and (.and cond (.atom (aHead W t p))) (.atom (aCell W t p s)),
                  .forallRole (roleOfBool b) (.atom (aCell W t p s))⟩
          headGCI :: writeGCIs

/-- Pure-$\mathcal{ALC}$ ontology encoding acceptance of a polynomial-space `MultiTapeATM` on
input word `w` within work-tape radius `S := c * (w.length + 1) ^ d + 1`. -/
noncomputable def atmToOntology {L : Language.{0, 0}} {k : ℕ} {State : Type} [Fintype State]
    (eSt : State ≃ Fin (Fintype.card State)) (atm : MultiTapeATM k Bool State)
    (c d : ℕ) (w : List Bool) : Ontology L :=
  let n := w.length
  let S := c * (n + 1) ^ d + 1
  let W := 2 * S + 1
  { abox := [.concept (.atom aInit) 0]
    tbox := atmInitGCIs eSt atm S W ++ atmHaltGCIs eSt ++ atmReadInGCIs w ++
      atmReadWorkGCIs k W ++ atmUniqHeadGCIs k W ++ atmFrameGCIs k W ++
      atmBranchGCIs eSt atm ++ atmStepStateGCIs eSt atm ++ atmStepOutGCIs eSt atm ++
      atmStepInPosGCIs eSt atm n ++ atmStepWorkGCIs eSt atm W }

/-! #### Space Bound Implies Work-Tape Window Containment -/

private theorem workTape_bounds_of_stepCoins {k : ℕ} {State : Type} {w : List Bool}
    {atm : MultiTapeATM k Bool State} {s S : ℕ}
    (hspace : atm.toPTM.toNTM.RunsInSpace w s) (hsS : s ≤ S - 1) (coins : List Bool) :
    let cfg := atm.toPTM.stepCoins coins (atm.toPTM.toNTM.initCfg w)
    ∀ t : Fin k, (cfg.workTapePos t).natAbs < S := by
  intro cfg t
  obtain ⟨rp, hhead, _, hlast⟩ :=
    (atm.toPTM.exists_runPath_toNTM_iff (c := atm.toPTM.toNTM.initCfg w)).mpr
      ⟨coins, rfl, rfl⟩
  let p : atm.toPTM.toNTM.ComputationPath w := ⟨rp, hhead⟩
  have hlt := (MultiTapeNTM.RunPath.natAbs_lt_spaceUsedByTape rp
    (by rw [hhead]; intro _ _; rfl) (by rw [hhead]; intro _; rfl) t).1
  have hle : rp.spaceUsedByTape t ≤ s :=
    (Finset.single_le_sum (fun j _ => Nat.zero_le (rp.spaceUsedByTape j)) (Finset.mem_univ t)).trans
      (hspace p)
  dsimp only [cfg]
  rw [← hlast]
  omega

/-! #### Soundness and Completeness of `atmToOntology` -/

private def EncodesCfg {k : ℕ} {State : Type} [Fintype State]
    (eSt : State ≃ Fin (Fintype.card State)) {D : Type*}
    {w : List Bool} (S : ℕ) (I : Interpretation D) (d : I.Dom) (cfg : Cfg k Bool State w) : Prop :=
  let W := 2 * S + 1
  d ∈ I.interpConcept (aState eSt cfg.state) ∧
  d ∈ I.interpConcept (aOut (outCode cfg.output)) ∧
  d ∈ I.interpConcept (aInPos cfg.inputPos.val) ∧
  (∀ t : Fin k, d ∈ I.interpConcept (aHead W t ((S : ℤ) + cfg.workTapePos t).toNat)) ∧
  (∀ t : Fin k, ∀ p : ℕ, p < W →
    d ∈ I.interpConcept (aCell W t p (cfg.workTapes t ((p : ℤ) - (S : ℤ)))))

private theorem atmToOntology_sound {L : Language.{0, 0}} {k : ℕ} {State : Type} [Fintype State]
    (eSt : State ≃ Fin (Fintype.card State)) (atm : MultiTapeATM k Bool State)
    (c d : ℕ) {D : Type*} [L.Structure D] {w : List Bool} {s tLim : ℕ}
    (hspace : atm.toPTM.toNTM.RunsInSpace w s) (hs : s ≤ c * (w.length + 1) ^ d)
    (htime : atm.toPTM.toNTM.RunsInTime w tLim)
    (hcons : atmToOntology (L := L) eSt atm c d w ∈ Consistent D) :
    atm.Accepts w := by
  obtain ⟨I, hABox, hTBox⟩ := mem_consistent_iff.mp hcons
  let S := c * (w.length + 1) ^ d + 1
  let W := 2 * S + 1
  have hmemT : ∀ g : GCI L, g ∈ (atmToOntology (L := L) eSt atm c d w).tbox →
      ∀ x : I.Dom, x ∈ evalConcept I g.lhs → x ∈ evalConcept I g.rhs := fun g hg =>
    modelsGCI_iff.mp (hTBox g hg)
  have hInitA : I.interpInd 0 ∈ I.interpConcept aInit := by
    have h := hABox (.concept (.atom aInit) 0) (by simp [atmToOntology])
    simpa [modelsABoxAssertion_concept, evalConcept_atom] using h
  have hEncInit : EncodesCfg eSt S I (I.interpInd 0) (atm.toPTM.toNTM.initCfg w) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have hst0 : (atm.toPTM.toNTM.initCfg w).state = some atm.toPTM.initial := rfl
      rw [hst0]
      simpa [evalConcept_atom] using
        hmemT ⟨.atom aInit, .atom (aState eSt (some atm.toPTM.initial))⟩
          (by simp [atmToOntology, atmInitGCIs]) _ (by simpa [evalConcept_atom] using hInitA)
    · have hout0 : outCode (atm.toPTM.toNTM.initCfg w).output = 0 := by
        simp [MultiTapeNTM.initCfg, Cfg.init, outCode]
      rw [hout0]
      simpa [evalConcept_atom] using
        hmemT ⟨.atom aInit, .atom (aOut 0)⟩
          (by simp [atmToOntology, atmInitGCIs]) _ (by simpa [evalConcept_atom] using hInitA)
    · have h1 : (atm.toPTM.toNTM.initCfg w).inputPos.val = 1 := by
        simp [MultiTapeNTM.initCfg, Cfg.init]
      rw [h1]
      simpa [evalConcept_atom] using
        hmemT ⟨.atom aInit, .atom (aInPos 1)⟩
          (by simp [atmToOntology, atmInitGCIs]) _ (by simpa [evalConcept_atom] using hInitA)
    · intro t
      have h0 : ((S : ℤ) + (atm.toPTM.toNTM.initCfg w).workTapePos t).toNat = S := by
        simp [MultiTapeNTM.initCfg, Cfg.init]
      rw [h0]
      simpa [evalConcept_atom] using
        hmemT ⟨.atom aInit, .atom (aHead W t S)⟩
          (by
            simp only [atmToOntology, List.mem_append]
            left; left; left; left; left; left; left; left; left; left
            simp only [atmInitGCIs, List.mem_append, List.mem_map, List.mem_finRange, true_and]
            exact Or.inl (Or.inr ⟨t, rfl⟩)) _
          (by simpa [evalConcept_atom] using hInitA)
    · intro t p hp
      simpa [evalConcept_atom] using
        hmemT ⟨.atom aInit, .atom (aCell W t p none)⟩
          (by
            simp only [atmToOntology, List.mem_append]
            left; left; left; left; left; left; left; left; left; left
            simp only [atmInitGCIs, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
              List.mem_map, List.mem_range]
            exact Or.inr ⟨t, p, hp, rfl⟩) _
          (by simpa [evalConcept_atom] using hInitA)
  have hStep : ∀ (coins : List Bool) (x : I.Dom),
      let cfg := atm.toPTM.stepCoins coins (atm.toPTM.toNTM.initCfg w)
      EncodesCfg eSt S I x cfg →
      match cfg.state with
      | none => cfg.output = [true]
      | some q =>
        (if atm.universal q then
          (∃ y₀, I.interpRole 0 x y₀ ∧ EncodesCfg eSt S I y₀ (atm.next false cfg)) ∧
          (∃ y₁, I.interpRole 1 x y₁ ∧ EncodesCfg eSt S I y₁ (atm.next true cfg))
        else
          ∃ b : Bool, ∃ y, I.interpRole (roleOfBool b) x y ∧
            EncodesCfg eSt S I y (atm.next b cfg)) := by
    intro coins x cfg hEnc
    rcases hEnc with ⟨hSt, hOut, hInP, hHd, hCell⟩
    have hPosLt : ∀ t : Fin k, (cfg.workTapePos t).natAbs < S :=
      workTape_bounds_of_stepCoins (S := S) hspace (by omega) coins
    cases hq : cfg.state with
    | none =>
      rw [hq] at hSt
      rw [← outCode_eq_one_iff]
      match ho : outCode cfg.output with
      | ⟨0, _⟩ =>
        exfalso
        have ho0 : outCode cfg.output = 0 := Fin.ext (by simp [ho])
        rw [ho0] at hOut
        have hbot := hmemT ⟨.and (.atom (aState eSt none)) (.atom (aOut 0)), .neg .top⟩
          (by simp [atmToOntology, atmHaltGCIs]) x (by simp [evalConcept_and, hSt, hOut])
        simp [evalConcept_neg, evalConcept_top] at hbot
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ =>
        exfalso
        have ho2 : outCode cfg.output = 2 := Fin.ext (by simp [ho])
        rw [ho2] at hOut
        have hbot := hmemT ⟨.and (.atom (aState eSt none)) (.atom (aOut 2)), .neg .top⟩
          (by simp [atmToOntology, atmHaltGCIs]) x (by simp [evalConcept_and, hSt, hOut])
        simp [evalConcept_neg, evalConcept_top] at hbot
    | some q =>
      rw [hq] at hSt
      have hInS : x ∈ I.interpConcept (aInSym cfg.inputSymbol) := by
        rw [← inputSymAt_eq_cfg cfg]
        simpa [evalConcept_atom] using
          hmemT ⟨.atom (aInPos cfg.inputPos.val),
            .atom (aInSym (inputSymAt w cfg.inputPos.val))⟩
            (by
              simp only [atmToOntology, List.mem_append]
              left; left; left; left; left; left; left; left; right
              exact List.mem_map.mpr ⟨cfg.inputPos.val, List.mem_range.mpr cfg.inputPos.isLt, rfl⟩)
            x (by simpa [evalConcept_atom] using hInP)
      have hWorkS : ∀ t : Fin k, x ∈ I.interpConcept (aSym t (cfg.workTapeSymbols t)) := by
        intro t
        have hpt : ((S : ℤ) + cfg.workTapePos t).toNat < W := by
          have := hPosLt t; omega
        have hzEq : ((((S : ℤ) + cfg.workTapePos t).toNat : ℤ) - (S : ℤ)) = cfg.workTapePos t := by
          have := hPosLt t; omega
        have hc0 := hCell t ((S : ℤ) + cfg.workTapePos t).toNat hpt
        rw [hzEq] at hc0
        simpa [evalConcept_atom] using
          hmemT ⟨.and (.atom (aHead W t ((S : ℤ) + cfg.workTapePos t).toNat))
              (.atom (aCell W t ((S : ℤ) + cfg.workTapePos t).toNat (cfg.workTapeSymbols t))),
              .atom (aSym t (cfg.workTapeSymbols t))⟩
            (by
              simp only [atmToOntology, List.mem_append]
              left; left; left; left; left; left; left; right
              exact List.mem_flatMap.mpr ⟨t, List.mem_finRange t,
                List.mem_flatMap.mpr ⟨((S : ℤ) + cfg.workTapePos t).toNat,
                  List.mem_range.mpr hpt,
                  List.mem_map.mpr ⟨cfg.workTapeSymbols t, mem_optBoolList _, rfl⟩⟩⟩)
            x (by
              simp only [evalConcept_and, Set.mem_inter_iff, evalConcept_atom]
              exact ⟨hHd t, hc0⟩)
      have hCond : x ∈ evalConcept I (condConcept (L := L) eSt q cfg.inputSymbol
          cfg.workTapeSymbols) :=
        (mem_evalConcept_condConcept eSt I q cfg.inputSymbol cfg.workTapeSymbols x).mpr
          ⟨hSt, hInS, hWorkS⟩
      have hPropagate : ∀ (b : Bool) (y : I.Dom),
          I.interpRole (roleOfBool b) x y →
          EncodesCfg eSt S I y (atm.next b cfg) := by
        intro b y hxy
        let act := atm.action q cfg.inputSymbol cfg.workTapeSymbols b
        have hnext : atm.next b cfg = act.apply cfg := atm.next_of_state hq b
        rw [hnext]
        have htupMem : (q, cfg.inputSymbol, cfg.workTapeSymbols) ∈ atmAllTuples k State := by
          simp [atmAllTuples]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · have h := hmemT ⟨condConcept (L := L) eSt q cfg.inputSymbol cfg.workTapeSymbols,
            .forallRole (roleOfBool b) (.atom (aState eSt act.state))⟩ (by
              simp only [atmToOntology, List.mem_append]
              left; left; left; right
              exact List.mem_flatMap.mpr ⟨(q, cfg.inputSymbol, cfg.workTapeSymbols), htupMem,
                List.mem_map.mpr ⟨b, by cases b <;> simp, rfl⟩⟩) x hCond
          rw [mem_evalConcept_forallRole] at h
          simpa [evalConcept_atom] using h y hxy
        · rw [Action.apply_output, outCode_append]
          have h := hmemT ⟨.and (condConcept (L := L) eSt q cfg.inputSymbol cfg.workTapeSymbols)
              (.atom (aOut (outCode cfg.output))),
            .forallRole (roleOfBool b) (.atom (aOut (nextOutCode (outCode cfg.output) act.output)))⟩
            (by
              simp only [atmToOntology, List.mem_append]
              left; left; right
              exact List.mem_flatMap.mpr ⟨(q, cfg.inputSymbol, cfg.workTapeSymbols), htupMem,
                List.mem_flatMap.mpr ⟨b, by cases b <;> simp,
                  List.mem_map.mpr ⟨outCode cfg.output, List.mem_finRange _, rfl⟩⟩⟩)
            x (by simp [evalConcept_and, hCond, hOut])
          rw [mem_evalConcept_forallRole] at h
          simpa [evalConcept_atom] using h y hxy
        · rw [Action.apply_inputPos, ← moveInPosNat_eq]
          have h := hmemT ⟨.and (condConcept (L := L) eSt q cfg.inputSymbol cfg.workTapeSymbols)
              (.atom (aInPos cfg.inputPos.val)),
            .forallRole (roleOfBool b)
              (.atom (aInPos (moveInPosNat w.length cfg.inputPos.val act.inputTape)))⟩
            (by
              simp only [atmToOntology, List.mem_append]
              left; right
              exact List.mem_flatMap.mpr ⟨(q, cfg.inputSymbol, cfg.workTapeSymbols), htupMem,
                List.mem_flatMap.mpr ⟨b, by cases b <;> simp,
                  List.mem_map.mpr ⟨cfg.inputPos.val, List.mem_range.mpr cfg.inputPos.isLt, rfl⟩⟩⟩)
            x (by simp [evalConcept_and, hCond, hInP])
          rw [mem_evalConcept_forallRole] at h
          simpa [evalConcept_atom] using h y hxy
        · intro t
          have hpt : ((S : ℤ) + cfg.workTapePos t).toNat < W := by
            have := hPosLt t; omega
          have hmv : moveWorkPosNat W ((S : ℤ) + cfg.workTapePos t).toNat (act.workTapes t).2 =
              ((S : ℤ) + (act.apply cfg).workTapePos t).toNat := by
            have hlt := hPosLt t
            simp only [Action.apply_workTapePos]
            cases hdir : (act.workTapes t).2 <;> simp [moveWorkPosNat, SignType.cast, W] <;> omega
          rw [← hmv]
          have h := hmemT ⟨.and (condConcept (L := L) eSt q cfg.inputSymbol cfg.workTapeSymbols)
              (.atom (aHead W t ((S : ℤ) + cfg.workTapePos t).toNat)),
            .forallRole (roleOfBool b)
              (.atom (aHead W t (moveWorkPosNat W ((S : ℤ) + cfg.workTapePos t).toNat
                (act.workTapes t).2)))⟩
            (by
              simp only [atmToOntology, List.mem_append]
              right
              refine List.mem_flatMap.mpr ⟨(q, cfg.inputSymbol, cfg.workTapeSymbols), htupMem,
                List.mem_flatMap.mpr ⟨b, by cases b <;> simp,
                  List.mem_flatMap.mpr ⟨t, List.mem_finRange t,
                    List.mem_flatMap.mpr ⟨((S : ℤ) + cfg.workTapePos t).toNat,
                      List.mem_range.mpr hpt, List.mem_cons_self⟩⟩⟩⟩)
            x (by rw [evalConcept_and, Set.mem_inter_iff, evalConcept_atom]; exact ⟨hCond, hHd t⟩)
          rw [mem_evalConcept_forallRole] at h
          simpa [evalConcept_atom] using h y hxy
        · intro t p hp
          have hpt : ((S : ℤ) + cfg.workTapePos t).toNat < W := by
            have := hPosLt t; omega
          rw [Action.apply_workTapes_eq_ite]
          by_cases hpeq : (p : ℤ) - (S : ℤ) = cfg.workTapePos t
          · have hpIdx : p = ((S : ℤ) + cfg.workTapePos t).toNat := by
              have := hPosLt t; omega
            subst hpIdx
            simp only [hpeq, ↓reduceIte]
            cases hwr : (act.workTapes t).1 with
            | some s' =>
              simp only [Option.getD_some]
              have h := hmemT ⟨.and (condConcept (L := L) eSt q cfg.inputSymbol cfg.workTapeSymbols)
                  (.atom (aHead W t ((S : ℤ) + cfg.workTapePos t).toNat)),
                .forallRole (roleOfBool b)
                  (.atom (aCell W t ((S : ℤ) + cfg.workTapePos t).toNat s'))⟩
                (by
                  simp only [atmToOntology, List.mem_append]
                  right
                  refine List.mem_flatMap.mpr ⟨(q, cfg.inputSymbol, cfg.workTapeSymbols), htupMem,
                    List.mem_flatMap.mpr ⟨b, by cases b <;> simp,
                      List.mem_flatMap.mpr ⟨t, List.mem_finRange t,
                        List.mem_flatMap.mpr ⟨((S : ℤ) + cfg.workTapePos t).toNat,
                          List.mem_range.mpr hpt, ?_⟩⟩⟩⟩
                  simp only [act, hwr, List.mem_cons]
                  exact Or.inr (Or.inl rfl))
                x (by
                  rw [evalConcept_and, Set.mem_inter_iff, evalConcept_atom]
                  exact ⟨hCond, hHd t⟩)
              rw [mem_evalConcept_forallRole] at h
              simpa [evalConcept_atom] using h y hxy
            | none =>
              simp only [Option.getD_none]
              have hzEq : ((((S : ℤ) + cfg.workTapePos t).toNat : ℤ) - (S : ℤ)) =
                  cfg.workTapePos t := by
                have := hPosLt t; omega
              have hcell0 := hCell t ((S : ℤ) + cfg.workTapePos t).toNat hpt
              rw [hzEq] at hcell0
              have h := hmemT
                ⟨.and (.and (condConcept (L := L) eSt q cfg.inputSymbol cfg.workTapeSymbols)
                    (.atom (aHead W t ((S : ℤ) + cfg.workTapePos t).toNat)))
                  (.atom (aCell W t ((S : ℤ) + cfg.workTapePos t).toNat
                    (cfg.workTapes t (cfg.workTapePos t)))),
                .forallRole (roleOfBool b)
                  (.atom (aCell W t ((S : ℤ) + cfg.workTapePos t).toNat
                    (cfg.workTapes t (cfg.workTapePos t))))⟩
                (by
                  simp only [atmToOntology, List.mem_append]
                  right
                  refine List.mem_flatMap.mpr ⟨(q, cfg.inputSymbol, cfg.workTapeSymbols), htupMem,
                    List.mem_flatMap.mpr ⟨b, by cases b <;> simp,
                      List.mem_flatMap.mpr ⟨t, List.mem_finRange t,
                        List.mem_flatMap.mpr ⟨((S : ℤ) + cfg.workTapePos t).toNat,
                          List.mem_range.mpr hpt, ?_⟩⟩⟩⟩
                  simp only [act, hwr, List.mem_cons, List.mem_map]
                  exact Or.inr ⟨_, mem_optBoolList _, rfl⟩)
                x (by
                  simp only [evalConcept_and, Set.mem_inter_iff, evalConcept_atom]
                  exact ⟨⟨hCond, hHd t⟩, hcell0⟩)
              rw [mem_evalConcept_forallRole] at h
              simpa [evalConcept_atom] using h y hxy
          · simp only [hpeq, ↓reduceIte]
            have hpNe : ((S : ℤ) + cfg.workTapePos t).toNat ≠ p := by
              have := hPosLt t; omega
            have hnotHead : x ∉ I.interpConcept (aHead W t p) := by
              have h := hmemT ⟨.atom (aHead W t ((S : ℤ) + cfg.workTapePos t).toNat),
                .neg (.atom (aHead W t p))⟩
                (by
                  simp only [atmToOntology, List.mem_append]
                  left; left; left; left; left; left; right
                  refine List.mem_flatMap.mpr ⟨t, List.mem_finRange t,
                    List.mem_flatMap.mpr ⟨((S : ℤ) + cfg.workTapePos t).toNat,
                      List.mem_range.mpr hpt,
                      List.mem_flatMap.mpr ⟨p, List.mem_range.mpr hp, ?_⟩⟩⟩
                  simp only [beq_eq_false_iff_ne.mpr hpNe, Bool.false_eq_true, ↓reduceIte,
                    List.mem_singleton]
                  rfl)
                x (by rw [evalConcept_atom]; exact hHd t)
              simpa [evalConcept_neg, evalConcept_atom] using h
            have hfr := hmemT
              ⟨.and (.neg (.atom (aHead W t p)))
                  (.atom (aCell W t p (cfg.workTapes t ((p : ℤ) - (S : ℤ))))),
                .and (.forallRole 0 (.atom (aCell W t p (cfg.workTapes t ((p : ℤ) - (S : ℤ))))))
                  (.forallRole 1 (.atom (aCell W t p (cfg.workTapes t ((p : ℤ) - (S : ℤ))))))⟩
              (by
                simp only [atmToOntology, List.mem_append]
                left; left; left; left; left; right
                exact List.mem_flatMap.mpr ⟨t, List.mem_finRange t,
                  List.mem_flatMap.mpr ⟨p, List.mem_range.mpr hp,
                    List.mem_map.mpr ⟨_, mem_optBoolList _, rfl⟩⟩⟩)
              x (by
                simp only [evalConcept_and, Set.mem_inter_iff, evalConcept_neg, Set.mem_compl_iff,
                  evalConcept_atom]
                exact ⟨hnotHead, hCell t p hp⟩)
            rw [evalConcept_and, Set.mem_inter_iff] at hfr
            cases b
            · have h0 := hfr.1
              rw [mem_evalConcept_forallRole] at h0
              simpa [evalConcept_atom] using h0 y hxy
            · have h1 := hfr.2
              rw [mem_evalConcept_forallRole] at h1
              simpa [evalConcept_atom] using h1 y hxy
      have hbrGCI : (if atm.universal q then
            GCI.mk (condConcept (L := L) eSt q cfg.inputSymbol cfg.workTapeSymbols)
              (.and (.existsRole 0 .top) (.existsRole 1 .top))
          else
            GCI.mk (condConcept (L := L) eSt q cfg.inputSymbol cfg.workTapeSymbols)
              (.or (.existsRole 0 .top) (.existsRole 1 .top))) ∈
          (atmToOntology (L := L) eSt atm c d w).tbox := by
        simp only [atmToOntology, List.mem_append]
        left; left; left; left; right
        exact List.mem_map.mpr ⟨(q, cfg.inputSymbol, cfg.workTapeSymbols), by simp [atmAllTuples],
          rfl⟩
      cases hu : atm.universal q
      · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hbrGCI ⊢
        have hres := hmemT _ hbrGCI x hCond
        simp only [evalConcept_or, Set.mem_union, mem_evalConcept_existsRole] at hres
        rcases hres with ⟨y, hxy, _⟩ | ⟨y, hxy, _⟩
        · exact ⟨false, y, hxy, hPropagate false y hxy⟩
        · exact ⟨true, y, hxy, hPropagate true y hxy⟩
      · simp only [hu, ↓reduceIte] at hbrGCI ⊢
        have hres := hmemT _ hbrGCI x hCond
        simp only [evalConcept_and, Set.mem_inter_iff, mem_evalConcept_existsRole] at hres
        rcases hres with ⟨⟨y₀, hxy₀, _⟩, ⟨y₁, hxy₁, _⟩⟩
        exact ⟨⟨y₀, hxy₀, hPropagate false y₀ hxy₀⟩, ⟨y₁, hxy₁, hPropagate true y₁ hxy₁⟩⟩
  have hMain : ∀ (rem : ℕ) (coins : List Bool) (x : I.Dom),
      coins.length + rem = tLim →
      EncodesCfg eSt S I x (atm.toPTM.stepCoins coins (atm.toPTM.toNTM.initCfg w)) →
      atm.AcceptsWithin rem (atm.toPTM.stepCoins coins (atm.toPTM.toNTM.initCfg w)) := by
    intro rem
    induction rem with
    | zero =>
      intro coins x hlen hEnc
      have hhalt : (atm.toPTM.stepCoins coins (atm.toPTM.toNTM.initCfg w)).state = none :=
        (atm.runsInTime_iff_stepCoins).mp htime coins (by omega)
      have hout := hStep coins x hEnc
      simp only [hhalt] at hout
      exact ⟨hhalt, hout⟩
    | succ rem ih =>
      intro coins x hlen hEnc
      have hStp := hStep coins x hEnc
      have hSnoc : ∀ b : Bool,
          atm.next b (atm.toPTM.stepCoins coins (atm.toPTM.toNTM.initCfg w)) =
            atm.toPTM.stepCoins (coins ++ [b]) (atm.toPTM.toNTM.initCfg w) := by
        intro b
        have haux : ∀ (l : List Bool) (c0 : Cfg k Bool State w),
            atm.toPTM.stepCoins (l ++ [b]) c0 = atm.next b (atm.toPTM.stepCoins l c0) := by
          intro l; induction l with
          | nil => intro _; rfl
          | cons _ _ ih => intro c0; simp only [List.cons_append, atm.stepCoins_cons, ih]
        exact (haux coins _).symm
      cases hq : (atm.toPTM.stepCoins coins (atm.toPTM.toNTM.initCfg w)).state with
      | none =>
        simp only [hq] at hStp
        exact (atm.acceptsWithin_of_halted hq).mpr hStp
      | some q =>
        simp only [hq] at hStp
        cases hu : atm.universal q
        · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hStp
          rcases hStp with ⟨b, y, _, hyEnc⟩
          rw [atm.acceptsWithin_succ_of_existential hq hu]
          refine ⟨b, ?_⟩
          rw [hSnoc b] at hyEnc ⊢
          exact ih (coins ++ [b]) y (by simp; omega) hyEnc
        · simp only [hu, ↓reduceIte] at hStp
          rcases hStp with ⟨⟨y₀, _, hy₀⟩, ⟨y₁, _, hy₁⟩⟩
          rw [atm.acceptsWithin_succ_of_universal hq hu]
          intro b
          cases b
          · rw [hSnoc false] at hy₀ ⊢
            exact ih (coins ++ [false]) y₀ (by simp; omega) hy₀
          · rw [hSnoc true] at hy₁ ⊢
            exact ih (coins ++ [true]) y₁ (by simp; omega) hy₁
  exact ⟨tLim, hMain tLim [] (I.interpInd 0) (by simp) hEncInit⟩

private theorem atmToOntology_complete {L : Language.{0, 0}} {k : ℕ} {State : Type} [Fintype State]
    (eSt : State ≃ Fin (Fintype.card State)) (atm : MultiTapeATM k Bool State)
    (c d : ℕ) {D : Type*} [L.Structure D] {w : List Bool} {s : ℕ}
    (hspace : atm.toPTM.toNTM.RunsInSpace w s) (hs : s ≤ c * (w.length + 1) ^ d)
    (hacc : atm.Accepts w) :
    atmToOntology (L := L) eSt atm c d w ∈ Consistent D := by
  set S := c * (w.length + 1) ^ d + 1
  set W := 2 * S + 1
  let Good (cfg : Cfg k Bool State w) : Prop :=
    (∃ coins : List Bool, atm.toPTM.stepCoins coins (atm.toPTM.toNTM.initCfg w) = cfg) ∧
    (∃ n : ℕ, atm.AcceptsWithin n cfg)
  have hInitGood : Good (atm.toPTM.toNTM.initCfg w) := ⟨⟨[], rfl⟩, hacc⟩
  let Dom := {cfg : Cfg k Bool State w // Good cfg}
  let I : Interpretation D :=
    { Dom := Dom
      nonemptyDom := ⟨⟨atm.toPTM.toNTM.initCfg w, hInitGood⟩⟩
      interpInd := fun _ => ⟨atm.toPTM.toNTM.initCfg w, hInitGood⟩
      interpConcept := fun A =>
        {x : Dom |
          (A = aInit ∧ x.val = atm.toPTM.toNTM.initCfg w) ∨
          A = aState eSt x.val.state ∨
          A = aOut (outCode x.val.output) ∨
          A = aInPos x.val.inputPos.val ∨
          A = aInSym x.val.inputSymbol ∨
          (∃ t : Fin k, A = aSym t (x.val.workTapeSymbols t)) ∨
          (∃ t : Fin k, A = aHead W t ((S : ℤ) + x.val.workTapePos t).toNat) ∨
          (∃ (t : Fin k) (p : ℕ), p < W ∧
            A = aCell W t p (x.val.workTapes t ((p : ℤ) - (S : ℤ))))}
      interpRole := fun r x y =>
        ∃ b : Bool, r = roleOfBool b ∧ x.val.state.isSome = true ∧ y.val = atm.next b x.val
      interpFeat := fun _ _ => none }
  have hState_mem : ∀ (x : Dom) (q : Option State),
      x ∈ I.interpConcept (aState eSt q) ↔ q = x.val.state := by
    intro x q
    constructor
    · intro h
      have h1 : aState eSt q = aState eSt x.val.state := by
        rcases h with ⟨h0, _⟩ | h | h | h | h | ⟨t, h⟩ | ⟨t, h⟩ | ⟨t, p, _, h⟩
        · exfalso; simp [aState, aInit] at h0
        · exact h
        · exfalso; have := congrArg (· % 8) h; simp [aState, aOut] at this
        · exfalso; have := congrArg (· % 8) h; simp [aState, aInPos] at this
        · exfalso; have := congrArg (· % 8) h; simp [aState, aInSym] at this
        · exfalso; have := congrArg (· % 8) h; simp [aState, aSym] at this
        · exfalso; have := congrArg (· % 8) h; simp [aState, aHead] at this
        · exfalso; have := congrArg (· % 8) h; simp [aState, aCell] at this
      simp only [aState] at h1
      rcases q with _ | q₁ <;> rcases hxs : x.val.state with _ | q₂
      · rfl
      · exfalso; simp [hxs] at h1
      · exfalso; simp [hxs] at h1
      · simp only [hxs] at h1
        have he : (eSt q₁).val = (eSt q₂).val := by omega
        exact congrArg some (eSt.injective (Fin.ext he))
    · rintro rfl; exact Or.inr (Or.inl rfl)
  have hOut_mem : ∀ (x : Dom) (o : Fin 3),
      x ∈ I.interpConcept (aOut o) ↔ o = outCode x.val.output := by
    intro x o
    constructor
    · intro h
      have h1 : aOut o = aOut (outCode x.val.output) := by
        rcases h with ⟨h0, _⟩ | h | h | h | h | ⟨t, h⟩ | ⟨t, h⟩ | ⟨t, p, _, h⟩
        · exfalso; simp [aOut, aInit] at h0
        · exfalso; have := congrArg (· % 8) h; simp [aOut, aState] at this
        · exact h
        · exfalso; have := congrArg (· % 8) h; simp [aOut, aInPos] at this
        · exfalso; have := congrArg (· % 8) h; simp [aOut, aInSym] at this
        · exfalso; have := congrArg (· % 8) h; simp [aOut, aSym] at this
        · exfalso; have := congrArg (· % 8) h; simp [aOut, aHead] at this
        · exfalso; have := congrArg (· % 8) h; simp [aOut, aCell] at this
      simp only [aOut] at h1
      exact Fin.ext (by omega)
    · rintro rfl; exact Or.inr (Or.inr (Or.inl rfl))
  have hInPos_mem : ∀ (x : Dom) (i : ℕ),
      x ∈ I.interpConcept (aInPos i) ↔ i = x.val.inputPos.val := by
    intro x i
    constructor
    · intro h
      have h1 : aInPos i = aInPos x.val.inputPos.val := by
        rcases h with ⟨h0, _⟩ | h | h | h | h | ⟨t, h⟩ | ⟨t, h⟩ | ⟨t, p, _, h⟩
        · exfalso; simp [aInPos, aInit] at h0
        · exfalso; have := congrArg (· % 8) h; simp [aInPos, aState] at this
        · exfalso; have := congrArg (· % 8) h; simp [aInPos, aOut] at this
        · exact h
        · exfalso; have := congrArg (· % 8) h; simp [aInPos, aInSym] at this
        · exfalso; have := congrArg (· % 8) h; simp [aInPos, aSym] at this
        · exfalso; have := congrArg (· % 8) h; simp [aInPos, aHead] at this
        · exfalso; have := congrArg (· % 8) h; simp [aInPos, aCell] at this
      simp only [aInPos] at h1; omega
    · rintro rfl; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have hInSym_mem : ∀ (x : Dom) (sym : Option Bool),
      x ∈ I.interpConcept (aInSym sym) ↔ sym = x.val.inputSymbol := by
    intro x sym
    constructor
    · intro h
      have h1 : aInSym sym = aInSym x.val.inputSymbol := by
        rcases h with ⟨h0, _⟩ | h | h | h | h | ⟨t, h⟩ | ⟨t, h⟩ | ⟨t, p, _, h⟩
        · exfalso; simp [aInSym, aInit] at h0
        · exfalso; have := congrArg (· % 8) h; simp [aInSym, aState] at this
        · exfalso; have := congrArg (· % 8) h; simp [aInSym, aOut] at this
        · exfalso; have := congrArg (· % 8) h; simp [aInSym, aInPos] at this
        · exact h
        · exfalso; have := congrArg (· % 8) h; simp [aInSym, aSym] at this
        · exfalso; have := congrArg (· % 8) h; simp [aInSym, aHead] at this
        · exfalso; have := congrArg (· % 8) h; simp [aInSym, aCell] at this
      simp only [aInSym] at h1
      exact optBoolCode_injective (by omega)
    · rintro rfl; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hSym_mem : ∀ (x : Dom) (t : Fin k) (sym : Option Bool),
      x ∈ I.interpConcept (aSym t sym) ↔ sym = x.val.workTapeSymbols t := by
    intro x t sym
    constructor
    · intro h
      obtain ⟨t', h1⟩ : ∃ t' : Fin k, aSym t sym = aSym t' (x.val.workTapeSymbols t') := by
        rcases h with ⟨h0, _⟩ | h | h | h | h | h | ⟨t', h⟩ | ⟨t', p, _, h⟩
        · exfalso; simp [aSym, aInit] at h0
        · exfalso; have := congrArg (· % 8) h; simp [aSym, aState] at this
        · exfalso; have := congrArg (· % 8) h; simp [aSym, aOut] at this
        · exfalso; have := congrArg (· % 8) h; simp [aSym, aInPos] at this
        · exfalso; have := congrArg (· % 8) h; simp [aSym, aInSym] at this
        · exact h
        · exfalso; have := congrArg (· % 8) h; simp [aSym, aHead] at this
        · exfalso; have := congrArg (· % 8) h; simp [aSym, aCell] at this
      simp only [aSym] at h1
      have hlt1 := optBoolCode_lt sym
      have hlt2 := optBoolCode_lt (x.val.workTapeSymbols t')
      have htEq : t = t' := Fin.ext (by omega)
      subst htEq
      exact optBoolCode_injective (by omega)
    · rintro rfl; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, rfl⟩)))))
  have hPosLt : ∀ (x : Dom) (t : Fin k), (x.val.workTapePos t).natAbs < S := by
    intro x t
    obtain ⟨coins, hcoins⟩ := x.2.1
    rw [← hcoins]
    exact workTape_bounds_of_stepCoins (S := S) hspace (by omega) coins t
  have hHead_mem : ∀ (x : Dom) (t : Fin k) {p : ℕ}, p < W →
      (x ∈ I.interpConcept (aHead W t p) ↔ p = ((S : ℤ) + x.val.workTapePos t).toNat) := by
    intro x t p hp
    constructor
    · intro h
      obtain ⟨t', h1⟩ : ∃ t' : Fin k,
          aHead W t p = aHead W t' ((S : ℤ) + x.val.workTapePos t').toNat := by
        rcases h with ⟨h0, _⟩ | h | h | h | h | ⟨t', h⟩ | h | ⟨t', p', _, h⟩
        · exfalso; simp [aHead, aInit] at h0
        · exfalso; have := congrArg (· % 8) h; simp [aHead, aState] at this
        · exfalso; have := congrArg (· % 8) h; simp [aHead, aOut] at this
        · exfalso; have := congrArg (· % 8) h; simp [aHead, aInPos] at this
        · exfalso; have := congrArg (· % 8) h; simp [aHead, aInSym] at this
        · exfalso; have := congrArg (· % 8) h; simp [aHead, aSym] at this
        · exact h
        · exfalso; have := congrArg (· % 8) h; simp [aHead, aCell] at this
      simp only [aHead] at h1
      have hp' : ((S : ℤ) + x.val.workTapePos t').toNat < W := by
        have := hPosLt x t'; omega
      have hmul : t.val * W + p = t'.val * W + ((S : ℤ) + x.val.workTapePos t').toNat := by omega
      have hWpos : 0 < W := by omega
      have htEq : t = t' := by
        apply Fin.ext
        have hdiv := congrArg (· / W) hmul
        rw [Nat.mul_comm t.val W, Nat.mul_add_div hWpos, Nat.div_eq_of_lt hp, Nat.add_zero,
          Nat.mul_comm t'.val W, Nat.mul_add_div hWpos, Nat.div_eq_of_lt hp', Nat.add_zero] at hdiv
        exact hdiv
      subst htEq
      omega
    · rintro rfl; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, rfl⟩))))))
  have hCell_mem : ∀ (x : Dom) (t : Fin k) {p : ℕ}, p < W → ∀ sym : Option Bool,
      (x ∈ I.interpConcept (aCell W t p sym) ↔ sym = x.val.workTapes t ((p : ℤ) - (S : ℤ))) := by
    intro x t p hp sym
    constructor
    · intro h
      obtain ⟨t', p', hp', h1⟩ : ∃ (t' : Fin k) (p' : ℕ), p' < W ∧
          aCell W t p sym = aCell W t' p' (x.val.workTapes t' ((p' : ℤ) - (S : ℤ))) := by
        rcases h with ⟨h0, _⟩ | h | h | h | h | ⟨t', h⟩ | ⟨t', h⟩ | h
        · exfalso; simp [aCell, aInit] at h0
        · exfalso; have := congrArg (· % 8) h; simp [aCell, aState] at this
        · exfalso; have := congrArg (· % 8) h; simp [aCell, aOut] at this
        · exfalso; have := congrArg (· % 8) h; simp [aCell, aInPos] at this
        · exfalso; have := congrArg (· % 8) h; simp [aCell, aInSym] at this
        · exfalso; have := congrArg (· % 8) h; simp [aCell, aSym] at this
        · exfalso; have := congrArg (· % 8) h; simp [aCell, aHead] at this
        · exact h
      simp only [aCell] at h1
      have hlt1 := optBoolCode_lt sym
      have hlt2 := optBoolCode_lt (x.val.workTapes t' ((p' : ℤ) - (S : ℤ)))
      have hmul : t.val * W + p = t'.val * W + p' := by omega
      have hWpos : 0 < W := by omega
      have htEq : t = t' := by
        apply Fin.ext
        have hdiv := congrArg (· / W) hmul
        rw [Nat.mul_comm t.val W, Nat.mul_add_div hWpos, Nat.div_eq_of_lt hp, Nat.add_zero,
          Nat.mul_comm t'.val W, Nat.mul_add_div hWpos, Nat.div_eq_of_lt hp', Nat.add_zero] at hdiv
        exact hdiv
      subst htEq
      have hpEq : p = p' := by omega
      subst hpEq
      exact optBoolCode_injective (by omega)
    · rintro rfl
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨t, p, hp, rfl⟩))))))
  have hInit_mem : ∀ x : Dom, x ∈ I.interpConcept aInit → x.val = atm.toPTM.toNTM.initCfg w := by
    intro x h
    rcases h with ⟨_, hEq⟩ | h | h | h | h | ⟨t, h⟩ | ⟨t, h⟩ | ⟨t, p, _, h⟩
    · exact hEq
    · exfalso; simp [aInit, aState] at h
    · exfalso; simp [aInit, aOut] at h
    · exfalso; simp [aInit, aInPos] at h
    · exfalso; simp [aInit, aInSym] at h
    · exfalso; simp [aInit, aSym] at h
    · exfalso; simp [aInit, aHead] at h
    · exfalso; simp [aInit, aCell] at h
  have hCond_iff : ∀ (x : Dom) (q : State) (inSym : Option Bool) (workSyms : Fin k → Option Bool),
      x ∈ evalConcept I (condConcept (L := L) eSt q inSym workSyms) ↔
        x.val.state = some q ∧ x.val.inputSymbol = inSym ∧ x.val.workTapeSymbols = workSyms := by
    intro x q inSym workSyms
    rw [mem_evalConcept_condConcept, hState_mem, hInSym_mem]
    simp only [hSym_mem]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1.symm, h2.symm, funext fun t => (h3 t).symm⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1.symm, h2.symm, fun t => (congrFun h3 t).symm⟩
  have hSnoc : ∀ (coins : List Bool) (b : Bool),
      atm.toPTM.stepCoins (coins ++ [b]) (atm.toPTM.toNTM.initCfg w) =
        atm.next b (atm.toPTM.stepCoins coins (atm.toPTM.toNTM.initCfg w)) := by
    intro coins b
    have haux : ∀ (l : List Bool) (c0 : Cfg k Bool State w),
        atm.toPTM.stepCoins (l ++ [b]) c0 = atm.next b (atm.toPTM.stepCoins l c0) := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons _ _ ih => intro c0; simp only [List.cons_append, atm.stepCoins_cons, ih]
    exact haux coins _
  rw [mem_consistent_iff]
  refine ⟨I, ?_, ?_⟩
  · intro α hα
    simp only [atmToOntology, List.mem_singleton] at hα
    subst hα
    rw [modelsABoxAssertion_concept, evalConcept_atom]
    exact Or.inl ⟨rfl, rfl⟩
  · intro g hg
    rw [modelsGCI_iff]
    intro x hx
    simp only [atmToOntology, List.mem_append] at hg
    rcases hg with (((((((((hg | hg) | hg) | hg) | hg) | hg) | hg) | hg) | hg) | hg) | hg
    · -- atmInitGCIs
      simp only [atmInitGCIs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, List.mem_flatMap, List.mem_finRange, true_and, List.mem_range] at hg
      rcases hg with ((rfl | rfl | rfl) | ⟨t, rfl⟩) | ⟨t, p, hp, rfl⟩
      · have hx0 := hInit_mem x (by simpa [evalConcept_atom] using hx)
        rw [evalConcept_atom, hState_mem, hx0]; rfl
      · have hx0 := hInit_mem x (by simpa [evalConcept_atom] using hx)
        rw [evalConcept_atom, hOut_mem, hx0]; rfl
      · have hx0 := hInit_mem x (by simpa [evalConcept_atom] using hx)
        rw [evalConcept_atom, hInPos_mem, hx0]; rfl
      · have hx0 := hInit_mem x (by simpa [evalConcept_atom] using hx)
        rw [evalConcept_atom, hHead_mem x t (by omega), hx0]
        simp only [MultiTapeNTM.initCfg, Cfg.init, add_zero, Int.toNat_natCast]
        rfl
      · have hx0 := hInit_mem x (by simpa [evalConcept_atom] using hx)
        rw [evalConcept_atom, hCell_mem x t hp, hx0]
        rfl
    · -- atmHaltGCIs
      simp only [atmHaltGCIs, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · simp only [evalConcept_and, evalConcept_atom, Set.mem_inter_iff] at hx
        rcases hx with ⟨h1, h2⟩
        rw [hState_mem] at h1; rw [hOut_mem] at h2
        obtain ⟨n, hn⟩ := x.2.2
        have hout := (atm.acceptsWithin_of_halted h1.symm).mp hn
        have h1eq : outCode x.val.output = 1 := outCode_eq_one_iff.mpr hout
        rw [h1eq] at h2
        exact False.elim (by cases h2)
      · simp only [evalConcept_and, evalConcept_atom, Set.mem_inter_iff] at hx
        rcases hx with ⟨h1, h2⟩
        rw [hState_mem] at h1; rw [hOut_mem] at h2
        obtain ⟨n, hn⟩ := x.2.2
        have hout := (atm.acceptsWithin_of_halted h1.symm).mp hn
        have h1eq : outCode x.val.output = 1 := outCode_eq_one_iff.mpr hout
        rw [h1eq] at h2
        exact False.elim (by cases h2)
    · -- atmReadInGCIs
      simp only [atmReadInGCIs, List.mem_map, List.mem_range] at hg
      rcases hg with ⟨i, _, rfl⟩
      rw [evalConcept_atom, hInPos_mem] at hx
      rw [evalConcept_atom, hInSym_mem, hx, inputSymAt_eq_cfg]
    · -- atmReadWorkGCIs
      simp only [atmReadWorkGCIs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_range,
        List.mem_map] at hg
      rcases hg with ⟨t, p, hp, sym, _, rfl⟩
      simp only [evalConcept_and, evalConcept_atom, Set.mem_inter_iff] at hx
      rcases hx with ⟨h1, h2⟩
      rw [hHead_mem x t hp] at h1
      rw [hCell_mem x t hp] at h2
      rw [evalConcept_atom, hSym_mem, h2, h1]
      have hz : ((((S : ℤ) + x.val.workTapePos t).toNat : ℤ) - (S : ℤ)) = x.val.workTapePos t := by
        have := hPosLt x t; omega
      rw [hz]; rfl
    · -- atmUniqHeadGCIs
      simp only [atmUniqHeadGCIs, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_range] at hg
      rcases hg with ⟨t, p₁, hp₁, p₂, hp₂, hg⟩
      split_ifs at hg with hpeq
      · simp at hg
      · simp only [List.mem_singleton] at hg
        subst hg
        rw [evalConcept_atom, hHead_mem x t hp₁] at hx
        rw [evalConcept_neg, Set.mem_compl_iff, evalConcept_atom, hHead_mem x t hp₂]
        intro h2
        exact hpeq (beq_iff_eq.mpr (hx.trans h2.symm))
    · -- atmFrameGCIs
      simp only [atmFrameGCIs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_range,
        List.mem_map] at hg
      rcases hg with ⟨t, p, hp, sym, _, rfl⟩
      simp only [evalConcept_and, evalConcept_neg, evalConcept_atom, Set.mem_inter_iff,
        Set.mem_compl_iff] at hx
      rcases hx with ⟨hnotH, hC⟩
      rw [hHead_mem x t hp] at hnotH
      rw [hCell_mem x t hp] at hC
      have hneZ : (p : ℤ) - (S : ℤ) ≠ x.val.workTapePos t := by
        have := hPosLt x t; omega
      have hpres : ∀ b : Bool, ∀ y : Dom, I.interpRole (roleOfBool b) x y →
          y ∈ I.interpConcept (aCell W t p sym) := by
        intro b y hxy
        rcases hxy with ⟨b', _, hsome, hyEq⟩
        obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hsome
        rw [hCell_mem y t hp, hyEq, atm.next_of_state hq, Action.apply_workTapes_eq_ite]
        simp [hneZ, hC]
      rw [evalConcept_and, Set.mem_inter_iff, mem_evalConcept_forallRole,
        mem_evalConcept_forallRole]
      exact ⟨fun y hxy => by simpa [evalConcept_atom] using hpres false y hxy,
        fun y hxy => by simpa [evalConcept_atom] using hpres true y hxy⟩
    · -- atmBranchGCIs
      simp only [atmBranchGCIs, atmAllTuples, List.mem_map, Finset.mem_toList, Finset.mem_univ,
        true_and] at hg
      rcases hg with ⟨⟨q, inSym, workSyms⟩, rfl⟩
      obtain ⟨coins, hcoins⟩ := x.2.1
      obtain ⟨n, hn⟩ := x.2.2
      have hGoodNext : ∀ b : Bool, atm.AcceptsWithin (n - 1) (atm.next b x.val) →
          Good (atm.next b x.val) := fun b hnb =>
        ⟨⟨coins ++ [b], by rw [hSnoc, hcoins]⟩, ⟨n - 1, hnb⟩⟩
      cases hu : atm.universal q
      · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hx ⊢
        obtain ⟨hq, _, _⟩ := (hCond_iff x q inSym workSyms).mp hx
        cases n with
        | zero => exact False.elim (atm.not_acceptsWithin_zero hq hn)
        | succ m =>
          obtain ⟨b, hb⟩ := (atm.acceptsWithin_succ_of_existential hq hu).mp hn
          let y : Dom := ⟨atm.next b x.val, hGoodNext b hb⟩
          rw [evalConcept_or, Set.mem_union, mem_evalConcept_existsRole, mem_evalConcept_existsRole]
          cases b
          · exact Or.inl ⟨y, ⟨false, rfl, by simp [hq], rfl⟩, by simp [evalConcept_top]⟩
          · exact Or.inr ⟨y, ⟨true, rfl, by simp [hq], rfl⟩, by simp [evalConcept_top]⟩
      · simp only [hu, ↓reduceIte] at hx ⊢
        obtain ⟨hq, _, _⟩ := (hCond_iff x q inSym workSyms).mp hx
        cases n with
        | zero => exact False.elim (atm.not_acceptsWithin_zero hq hn)
        | succ m =>
          have hall := (atm.acceptsWithin_succ_of_universal hq hu).mp hn
          rw [evalConcept_and, Set.mem_inter_iff, mem_evalConcept_existsRole,
            mem_evalConcept_existsRole]
          exact ⟨⟨⟨atm.next false x.val, hGoodNext false (hall false)⟩,
              ⟨false, rfl, by simp [hq], rfl⟩, by simp [evalConcept_top]⟩,
            ⟨⟨atm.next true x.val, hGoodNext true (hall true)⟩,
              ⟨true, rfl, by simp [hq], rfl⟩, by simp [evalConcept_top]⟩⟩
    · -- atmStepStateGCIs
      simp only [atmStepStateGCIs, atmAllTuples, List.mem_flatMap, Finset.mem_toList,
        Finset.mem_univ, true_and, List.mem_map] at hg
      rcases hg with ⟨⟨q, inSym, workSyms⟩, b, _, rfl⟩
      obtain ⟨hq, hinS, hwS⟩ := (hCond_iff x q inSym workSyms).mp hx
      rw [mem_evalConcept_forallRole]
      intro y hxy
      rcases hxy with ⟨b', hrb, _, hyEq⟩
      have hbb : b' = b := by cases b <;> cases b' <;> simp [roleOfBool] at hrb ⊢
      subst hbb
      rw [evalConcept_atom, hState_mem, hyEq, atm.next_of_state hq, hinS, hwS]
      rfl
    · -- atmStepOutGCIs
      simp only [atmStepOutGCIs, atmAllTuples, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
        true_and, List.mem_map, List.mem_finRange] at hg
      rcases hg with ⟨⟨q, inSym, workSyms⟩, b, _, o, rfl⟩
      rw [evalConcept_and, Set.mem_inter_iff] at hx
      rcases hx with ⟨hC, hO⟩
      obtain ⟨hq, hinS, hwS⟩ := (hCond_iff x q inSym workSyms).mp hC
      rw [evalConcept_atom, hOut_mem] at hO
      rw [mem_evalConcept_forallRole]
      intro y hxy
      rcases hxy with ⟨b', hrb, _, hyEq⟩
      have hbb : b' = b := by cases b <;> cases b' <;> simp [roleOfBool] at hrb ⊢
      subst hbb
      rw [evalConcept_atom, hOut_mem, hyEq, atm.next_of_state hq, hinS, hwS,
        Action.apply_output, outCode_append, hO]
    · -- atmStepInPosGCIs
      simp only [atmStepInPosGCIs, atmAllTuples, List.mem_flatMap, Finset.mem_toList,
        Finset.mem_univ, true_and, List.mem_map, List.mem_range] at hg
      rcases hg with ⟨⟨q, inSym, workSyms⟩, b, _, i, _, rfl⟩
      rw [evalConcept_and, Set.mem_inter_iff] at hx
      rcases hx with ⟨hC, hI⟩
      obtain ⟨hq, hinS, hwS⟩ := (hCond_iff x q inSym workSyms).mp hC
      rw [evalConcept_atom, hInPos_mem] at hI
      rw [mem_evalConcept_forallRole]
      intro y hxy
      rcases hxy with ⟨b', hrb, _, hyEq⟩
      have hbb : b' = b := by cases b <;> cases b' <;> simp [roleOfBool] at hrb ⊢
      subst hbb
      rw [evalConcept_atom, hInPos_mem, hyEq, atm.next_of_state hq, hinS, hwS,
        Action.apply_inputPos, hI, moveInPosNat_eq]
    · -- atmStepWorkGCIs
      simp only [atmStepWorkGCIs, atmAllTuples, List.mem_flatMap, Finset.mem_toList,
        Finset.mem_univ, true_and, List.mem_finRange, List.mem_range] at hg
      rcases hg with ⟨⟨q, inSym, workSyms⟩, b, _, t, p, hp, hg⟩
      rcases List.mem_cons.mp hg with rfl | hgW
      · rw [evalConcept_and, Set.mem_inter_iff] at hx
        rcases hx with ⟨hC, hH⟩
        obtain ⟨hq, hinS, hwS⟩ := (hCond_iff x q inSym workSyms).mp hC
        rw [evalConcept_atom, hHead_mem x t hp] at hH
        rw [mem_evalConcept_forallRole]
        intro y hxy
        rcases hxy with ⟨b', hrb, _, hyEq⟩
        have hbb : b' = b := by cases b <;> cases b' <;> simp [roleOfBool] at hrb ⊢
        subst hbb
        have hlt := hPosLt x t
        have hmv : moveWorkPosNat W p ((atm.action q inSym workSyms b').workTapes t).2 =
            ((S : ℤ) + y.val.workTapePos t).toNat := by
          rw [hyEq, atm.next_of_state hq, hinS, hwS, Action.apply_workTapePos, hH]
          cases hdir : ((atm.action q inSym workSyms b').workTapes t).2 <;>
            simp [hdir, moveWorkPosNat, SignType.cast, W] <;> omega
        have hmvLt : moveWorkPosNat W p ((atm.action q inSym workSyms b').workTapes t).2 < W := by
          rw [hmv]; have := hPosLt y t; omega
        rw [evalConcept_atom, hHead_mem y t hmvLt, hmv]
      · cases hwr : ((atm.action q inSym workSyms b).workTapes t).1 with
        | some s' =>
          simp only [hwr, List.mem_singleton] at hgW
          subst hgW
          rw [evalConcept_and, Set.mem_inter_iff] at hx
          rcases hx with ⟨hC, hH⟩
          obtain ⟨hq, hinS, hwS⟩ := (hCond_iff x q inSym workSyms).mp hC
          rw [evalConcept_atom, hHead_mem x t hp] at hH
          rw [mem_evalConcept_forallRole]
          intro y hxy
          rcases hxy with ⟨b', hrb, _, hyEq⟩
          have hbb : b' = b := by cases b <;> cases b' <;> simp [roleOfBool] at hrb ⊢
          subst hbb
          have hz : (p : ℤ) - (S : ℤ) = x.val.workTapePos t := by
            have := hPosLt x t; omega
          rw [evalConcept_atom, hCell_mem y t hp, hyEq, atm.next_of_state hq, hinS, hwS,
            Action.apply_workTapes_eq_ite]
          simp [hz, hwr]
        | none =>
          simp only [hwr, List.mem_map] at hgW
          rcases hgW with ⟨sym, _, rfl⟩
          simp only [evalConcept_and, Set.mem_inter_iff] at hx
          rcases hx with ⟨⟨hC, hH⟩, hCell⟩
          obtain ⟨hq, hinS, hwS⟩ := (hCond_iff x q inSym workSyms).mp hC
          rw [evalConcept_atom, hHead_mem x t hp] at hH
          rw [evalConcept_atom, hCell_mem x t hp] at hCell
          rw [mem_evalConcept_forallRole]
          intro y hxy
          rcases hxy with ⟨b', hrb, _, hyEq⟩
          have hbb : b' = b := by cases b <;> cases b' <;> simp [roleOfBool] at hrb ⊢
          subst hbb
          have hz : (p : ℤ) - (S : ℤ) = x.val.workTapePos t := by
            have := hPosLt x t; omega
          rw [evalConcept_atom, hCell_mem y t hp, hyEq, atm.next_of_state hq, hinS, hwS,
            Action.apply_workTapes_eq_ite]
          simp [hz, hwr, hCell]

/-! #### Factored Polynomial-Time Computability of `atmToOntology` -/

private theorem computableInPolyTime_aHead_W {k : ℕ} (t : Fin k) :
    ComputableInPolyTime (fun p : ℕ × ℕ => aHead p.1 t p.2)
      (encPair encUnary encUnary) encNat := by
  unfold aHead
  exact unary_to_binary.comp
    (unary_add' (unary_mul' (const 8)
      (unary_add' (unary_mul' (const t.val) (fst encUnary encUnary)) (snd encUnary encUnary)))
      (const 6))

private theorem computableInPolyTime_aCell_W {k : ℕ} (t : Fin k) (s : Option Bool) :
    ComputableInPolyTime (fun p : ℕ × ℕ => aCell p.1 t p.2 s)
      (encPair encUnary encUnary) encNat := by
  unfold aCell
  exact unary_to_binary.comp
    (unary_add' (unary_mul' (const 8)
      (unary_add'
        (unary_mul'
          (unary_add' (unary_mul' (const t.val) (fst encUnary encUnary)) (snd encUnary encUnary))
          (const 3))
        (const (optBoolCode s))))
      (const 7))

private theorem computableInPolyTime_moveInPosNat (dir : SignType) :
    ComputableInPolyTime (fun p : ℕ × ℕ => moveInPosNat p.1 p.2 dir)
      (encPair encUnary encUnary) encUnary := by
  cases dir with
  | neg => exact unary_sub' (snd encUnary encUnary) (const 1)
  | zero => exact snd encUnary encUnary
  | pos =>
    exact unary_min.comp
      ((unary_add' (snd encUnary encUnary) (const 1)).prod
        (unary_add' (fst encUnary encUnary) (const 1)))

private theorem computableInPolyTime_moveWorkPosNat (dir : SignType) :
    ComputableInPolyTime (fun p : ℕ × ℕ => moveWorkPosNat p.1 p.2 dir)
      (encPair encUnary encUnary) encUnary := by
  cases dir with
  | neg => exact unary_sub' (snd encUnary encUnary) (const 1)
  | zero => exact snd encUnary encUnary
  | pos =>
    exact unary_min.comp
      ((unary_add' (snd encUnary encUnary) (const 1)).prod
        (unary_sub' (fst encUnary encUnary) (const 1)))

private theorem computableInPolyTime_atmInitGCIs {L : Language.{0, 0}} (v : Vocabulary L)
    {k : ℕ} {State : Type} [Fintype State]
    (eSt : State ≃ Fin (Fintype.card State)) (atm : MultiTapeATM k Bool State) :
    ComputableInPolyTime (fun p : ℕ × ℕ => atmInitGCIs (L := L) eSt atm p.1 p.2)
      (encPair encUnary encUnary) (encList (encGCI v)) := by
  unfold atmInitGCIs
  have hAtom := computableInPolyTime_concept_atom v
  have hGCI := computableInPolyTime_gci_mk v
  have hS := fst encUnary encUnary
  have hW := snd encUnary encUnary
  have h1 : ComputableInPolyTime
      (fun _ : ℕ × ℕ =>
        ([ ⟨.atom aInit, .atom (aState eSt (some atm.toPTM.initial))⟩,
           ⟨.atom aInit, .atom (aOut 0)⟩,
           ⟨.atom aInit, .atom (aInPos 1)⟩ ] : List (GCI L)))
      (encPair encUnary encUnary) (encList (encGCI v)) := const _
  have h2 : ComputableInPolyTime
      (fun q : ℕ × ℕ =>
        (List.finRange k).map fun t => GCI.mk (.atom aInit) (.atom (aHead q.2 t q.1)))
      (encPair encUnary encUnary) (encList (encGCI v)) :=
    mapConst (List.finRange k) fun t _ =>
      hGCI.comp ((const (Concept.atom (L := L) aInit)).prod
        (hAtom.comp ((computableInPolyTime_aHead_W t).comp (hW.prod hS))))
  have h3 : ComputableInPolyTime
      (fun q : ℕ × ℕ => (List.finRange k).flatMap fun t =>
        (List.range q.2).map fun p => GCI.mk (.atom aInit) (.atom (aCell q.2 t p none)))
      (encPair encUnary encUnary) (encList (encGCI v)) :=
    flatMapConst (List.finRange k) fun t _ =>
      mapWithInput (range.comp hW)
        (hGCI.comp ((const (Concept.atom (L := L) aInit)).prod
          (hAtom.comp ((computableInPolyTime_aCell_W t none).comp
            ((hW.comp (fst (encPair encUnary encUnary) encUnary)).prod
              (snd (encPair encUnary encUnary) encUnary))))))
  exact (listAppend (encGCI v)).comp
    (((listAppend (encGCI v)).comp (h1.prod h2)).prod h3)

private theorem computableInPolyTime_atmReadInGCIs {L : Language.{0, 0}} (v : Vocabulary L) :
    ComputableInPolyTime (atmReadInGCIs (L := L)) encBits (encList (encGCI v)) := by
  unfold atmReadInGCIs
  have hAtom := computableInPolyTime_concept_atom v
  have hGCI := computableInPolyTime_gci_mk v
  refine mapWithInput (range.comp (unary_add' length_bits (const 2))) ?_
  have hL := hAtom.comp (unary_to_binary.comp
    (unary_add' (unary_mul' (const 8) (snd encBits encUnary)) (const 3)))
  have hSym : ComputableInPolyTime (fun q : List Bool × ℕ => inputSymAt q.1 q.2)
      (encPair encBits encUnary) (encOption encBool) := by
    unfold inputSymAt
    exact ite' (unary_beq (snd encBits encUnary) (const 0)) (const none)
      (bitsGetElem? (fst encBits encUnary) (unary_sub' (snd encBits encUnary) (const 1)))
  have hR := (of_finite (fun s : Option Bool => Concept.atom (L := L) (aInSym s))
    (encIn := encOption encBool) (encOut := encConcept v)).comp hSym
  exact hGCI.comp (hL.prod hR)

private theorem computableInPolyTime_atmReadWorkGCIs {L : Language.{0, 0}} (v : Vocabulary L)
    (k : ℕ) :
    ComputableInPolyTime (atmReadWorkGCIs (L := L) k) encUnary (encList (encGCI v)) := by
  unfold atmReadWorkGCIs
  have hAtom := computableInPolyTime_concept_atom v
  have hAnd := computableInPolyTime_concept_and v
  have hGCI := computableInPolyTime_gci_mk v
  exact flatMapConst (List.finRange k) fun t _ =>
    flatMapWithInput range (mapConst optBoolList fun s _ =>
      hGCI.comp ((hAnd.comp
        ((hAtom.comp (computableInPolyTime_aHead_W t)).prod
          (hAtom.comp (computableInPolyTime_aCell_W t s)))).prod
        (const (Concept.atom (L := L) (aSym t s)))))

private theorem computableInPolyTime_atmUniqHeadGCIs {L : Language.{0, 0}} (v : Vocabulary L)
    (k : ℕ) :
    ComputableInPolyTime (atmUniqHeadGCIs (L := L) k) encUnary (encList (encGCI v)) := by
  unfold atmUniqHeadGCIs
  have hAtom := computableInPolyTime_concept_atom v
  have hNeg := computableInPolyTime_concept_neg v
  have hGCI := computableInPolyTime_gci_mk v
  refine flatMapConst (List.finRange k) fun t _ => flatMapWithInput range ?_
  refine flatMapWithInput (range.comp (fst encUnary encUnary)) ?_
  have hq := fst (encPair encUnary encUnary) encUnary
  have hp₂ := snd (encPair encUnary encUnary) encUnary
  have hW := (fst encUnary encUnary).comp hq
  have hp₁ := (snd encUnary encUnary).comp hq
  have hg := hGCI.comp
    ((hAtom.comp ((computableInPolyTime_aHead_W t).comp hq)).prod
      (hNeg.comp (hAtom.comp ((computableInPolyTime_aHead_W t).comp (hW.prod hp₂)))))
  exact ite' (unary_beq hp₁ hp₂) (const [])
    ((ComputableInPolyTime.cons (encGCI v)).comp (hg.prod (const [])))

private theorem computableInPolyTime_atmFrameGCIs {L : Language.{0, 0}} (v : Vocabulary L)
    (k : ℕ) :
    ComputableInPolyTime (atmFrameGCIs (L := L) k) encUnary (encList (encGCI v)) := by
  unfold atmFrameGCIs
  have hAtom := computableInPolyTime_concept_atom v
  have hNeg := computableInPolyTime_concept_neg v
  have hAnd := computableInPolyTime_concept_and v
  have hForall := computableInPolyTime_concept_forallRole v
  have hGCI := computableInPolyTime_gci_mk v
  exact flatMapConst (List.finRange k) fun t _ =>
    flatMapWithInput range (mapConst optBoolList fun s _ =>
      have hH := hAtom.comp (computableInPolyTime_aHead_W t)
      have hC := hAtom.comp (computableInPolyTime_aCell_W t s)
      hGCI.comp ((hAnd.comp ((hNeg.comp hH).prod hC)).prod
        (hAnd.comp ((hForall.comp ((const 0).prod hC)).prod
          (hForall.comp ((const 1).prod hC))))))

private theorem computableInPolyTime_atmStepInPosGCIs {L : Language.{0, 0}} (v : Vocabulary L)
    {k : ℕ} {State : Type} [Fintype State]
    (eSt : State ≃ Fin (Fintype.card State)) (atm : MultiTapeATM k Bool State) :
    ComputableInPolyTime (atmStepInPosGCIs (L := L) eSt atm) encUnary (encList (encGCI v)) := by
  unfold atmStepInPosGCIs
  have hAtom := computableInPolyTime_concept_atom v
  have hAnd := computableInPolyTime_concept_and v
  have hForall := computableInPolyTime_concept_forallRole v
  have hGCI := computableInPolyTime_gci_mk v
  refine flatMapConst (atmAllTuples k State) fun tup _ =>
    flatMapConst [false, true] fun b _ => ?_
  let cond := condConcept (L := L) eSt tup.1 tup.2.1 tup.2.2
  let act := atm.action tup.1 tup.2.1 tup.2.2 b
  refine mapWithInput (range.comp (unary_add' id' (const 2))) ?_
  have hi := snd encUnary encUnary
  have hL := hAnd.comp ((const cond).prod
    (hAtom.comp (unary_to_binary.comp (unary_add' (unary_mul' (const 8) hi) (const 3)))))
  have hmv := computableInPolyTime_moveInPosNat act.inputTape
  have hR := hForall.comp ((const (roleOfBool b)).prod
    (hAtom.comp (unary_to_binary.comp (unary_add' (unary_mul' (const 8) hmv) (const 3)))))
  exact hGCI.comp (hL.prod hR)

private theorem computableInPolyTime_atmStepWorkGCIs {L : Language.{0, 0}} (v : Vocabulary L)
    {k : ℕ} {State : Type} [Fintype State]
    (eSt : State ≃ Fin (Fintype.card State)) (atm : MultiTapeATM k Bool State) :
    ComputableInPolyTime (atmStepWorkGCIs (L := L) eSt atm) encUnary (encList (encGCI v)) := by
  unfold atmStepWorkGCIs
  have hAtom := computableInPolyTime_concept_atom v
  have hAnd := computableInPolyTime_concept_and v
  have hForall := computableInPolyTime_concept_forallRole v
  have hGCI := computableInPolyTime_gci_mk v
  refine flatMapConst (atmAllTuples k State) fun tup _ =>
    flatMapConst [false, true] fun b _ =>
    flatMapConst (List.finRange k) fun t _ =>
    flatMapWithInput range ?_
  let cond := condConcept (L := L) eSt tup.1 tup.2.1 tup.2.2
  let act := atm.action tup.1 tup.2.1 tup.2.2 b
  have hW := fst encUnary encUnary
  have hH := hAtom.comp (computableInPolyTime_aHead_W t)
  have hmv := computableInPolyTime_moveWorkPosNat (act.workTapes t).2
  have hHeadGCI := hGCI.comp
    ((hAnd.comp ((const cond).prod hH)).prod
      (hForall.comp ((const (roleOfBool b)).prod
        (hAtom.comp ((computableInPolyTime_aHead_W t).comp (hW.prod hmv))))))
  cases hwr : (act.workTapes t).1 with
  | some s' =>
    have hW1 := hGCI.comp
      ((hAnd.comp ((const cond).prod hH)).prod
        (hForall.comp ((const (roleOfBool b)).prod
          (hAtom.comp (computableInPolyTime_aCell_W t s')))))
    exact (ComputableInPolyTime.cons (encGCI v)).comp
      (hHeadGCI.prod ((ComputableInPolyTime.cons (encGCI v)).comp (hW1.prod (const []))))
  | none =>
    have hWrite := mapConst optBoolList fun s _ =>
      have hC := hAtom.comp (computableInPolyTime_aCell_W t s)
      hGCI.comp ((hAnd.comp ((hAnd.comp ((const cond).prod hH)).prod hC)).prod
        (hForall.comp ((const (roleOfBool b)).prod hC)))
    exact (ComputableInPolyTime.cons (encGCI v)).comp (hHeadGCI.prod hWrite)

private theorem computableInPolyTime_atmToOntology {L : Language.{0, 0}} (v : Vocabulary L)
    {k : ℕ} {State : Type} [Fintype State]
    (eSt : State ≃ Fin (Fintype.card State)) (atm : MultiTapeATM k Bool State) (c d : ℕ) :
    ComputableInPolyTime (atmToOntology (L := L) eSt atm c d) encBits (encOntology v) := by
  unfold atmToOntology
  have hLen : ComputableInPolyTime (fun w : List Bool => w.length) encBits encUnary := length_bits
  have hS : ComputableInPolyTime (fun w : List Bool => c * (w.length + 1) ^ d + 1)
      encBits encUnary :=
    unary_add' (unary_mul' (const c) ((unary_pow d).comp (unary_add' hLen (const 1)))) (const 1)
  have hW : ComputableInPolyTime (fun w : List Bool => 2 * (c * (w.length + 1) ^ d + 1) + 1)
      encBits encUnary :=
    unary_add' (unary_mul' (const 2) hS) (const 1)
  have hInit := (computableInPolyTime_atmInitGCIs v eSt atm).comp (hS.prod hW)
  have hHalt : ComputableInPolyTime (fun _ : List Bool => atmHaltGCIs (L := L) eSt)
      encBits (encList (encGCI v)) := const _
  have hReadIn := computableInPolyTime_atmReadInGCIs v
  have hReadWork := (computableInPolyTime_atmReadWorkGCIs v k).comp hW
  have hUniqHead := (computableInPolyTime_atmUniqHeadGCIs v k).comp hW
  have hFrame := (computableInPolyTime_atmFrameGCIs v k).comp hW
  have hBranch : ComputableInPolyTime (fun _ : List Bool => atmBranchGCIs (L := L) eSt atm)
      encBits (encList (encGCI v)) := const _
  have hStepState : ComputableInPolyTime (fun _ : List Bool => atmStepStateGCIs (L := L) eSt atm)
      encBits (encList (encGCI v)) := const _
  have hStepOut : ComputableInPolyTime (fun _ : List Bool => atmStepOutGCIs (L := L) eSt atm)
      encBits (encList (encGCI v)) := const _
  have hStepInPos := (computableInPolyTime_atmStepInPosGCIs v eSt atm).comp hLen
  have hStepWork := (computableInPolyTime_atmStepWorkGCIs v eSt atm).comp hW
  have hApp := listAppend (encGCI v)
  have h1 := hApp.comp (hInit.prod hHalt)
  have h2 := hApp.comp (h1.prod hReadIn)
  have h3 := hApp.comp (h2.prod hReadWork)
  have h4 := hApp.comp (h3.prod hUniqHead)
  have h5 := hApp.comp (h4.prod hFrame)
  have h6 := hApp.comp (h5.prod hBranch)
  have h7 := hApp.comp (h6.prod hStepState)
  have h8 := hApp.comp (h7.prod hStepOut)
  have h9 := hApp.comp (h8.prod hStepInPos)
  have hTBox := hApp.comp (h9.prod hStepWork)
  exact (computableInPolyTime_ontology_mk v).comp
    ((const ([ABoxAssertion.concept (.atom aInit) 0] : List (ABoxAssertion L))).prod hTBox)

end ATMReduction

/-! ### `EXP`-Hardness and Theorem 1 (`thm:consistency-exptime`) -/

/-- Pure-$\mathcal{ALC}$ (and hence $\mathcal{ALC}(\mathfrak{D})$) ontology consistency is
`EXP`-hard under polynomial-time many-one reductions, for every concrete domain `D`
(`main.tex:665-670`). -/
theorem consistent_polyTimeHard_EXP {L : Language.{0, 0}} (v : Vocabulary L)
    (D : Type*) [L.Structure D] :
    PolyTimeHard @EXP (encOntology v) (Consistent D) := by
  intro α encA A hA
  rw [← APSPACE_eq_EXP] at hA
  rcases hA with ⟨k, State, hFin, atm, s, hsPoly, hdec⟩
  have : Fintype State := Fintype.ofFinite State
  let eSt := Fintype.equivFin State
  obtain ⟨c, d, hsLe⟩ := hsPoly.exists_le
  refine ⟨fun a => atmToOntology (L := L) eSt atm c d (encA a),
    (computableInPolyTime_atmToOntology v eSt atm c d).comp
      (of_eq (encOut := encBits) fun _ => rfl),
    fun a => ?_⟩
  obtain ⟨hspace, hiff⟩ := hdec.1 a
  obtain ⟨tLim, htime⟩ := hdec.2 a
  rw [hiff]
  exact ⟨fun hacc => atmToOntology_complete eSt atm c d hspace (hsLe a) hacc,
    fun hcons => atmToOntology_sound eSt atm c d hspace (hsLe a) htime hcons⟩

/-- **Theorem 1 (`thm:consistency-exptime`, `main.tex:665-670`)**: for every
$\textsc{ExpTime}$-$\omega$-admissible concrete domain $\mathfrak{D}$, ontology consistency in
$\mathcal{ALC}(\mathfrak{D})$ is `EXP`-complete. -/
theorem theorem_consistency_exptime {L : Language.{0, 0}} (v : Vocabulary L)
    (D : Type*) [L.Structure D] (hdom : IsExpTimeOmegaAdmissible v D) :
    PolyTimeComplete @EXP (encOntology v) (Consistent D) :=
  ⟨consistent_mem_EXP v D hdom, consistent_polyTimeHard_EXP v D⟩

end Papers.arxiv_2405_19096
