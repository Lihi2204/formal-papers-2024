module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MIT Hardness Group, Erik D. Demaine, Lilly
   Hall, Hayashi Layers, Ricardo Ruiz, Naveen Venkat, "You Can't Solve These Super Mario Bros.
   Levels: Undecidable Mario Games", arXiv:2405.10546, https://arxiv.org/abs/2405.10546, DOI:
   https://doi.org/10.1016/j.tcs.2025.115549. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10546.JZDecReduction
import Mathlib.Tactic.FinCases

/-!
# `Inc-DecNZ-PZ` RE-Completeness (Corollary 2.3)

This module formalizes **Corollary 2.3** (`incDecNZPZReach_reComplete`): reachability with
`Inc-DecNZ-PZ` counter gadgets is RE-complete via a 1-to-1 gadget-port simulation of `Inc-JZDec`
that merges `.decNZIn` and `.pzIn` onto `.jzDecIn`.
-/

public section

namespace Papers.arxiv_2405_10546

/-! ### Corollary 2.3: Reachability with `Inc-DecNZ-PZ` is RE-complete -/

section IncDecNZPZReduction

/-- Convert a single `Inc-JZDec` gadget instance into an `Inc-DecNZ-PZ` gadget instance by
merging `decNZIn` and `pzIn` onto `g.port .jzDecIn`. -/
@[expose] def jzDecGadgetToDecNZPZ (g : GadgetInst ℕ IncJZDecLoc) :
    GadgetInst ℕ IncDecNZPZLoc where
  init := g.init
  port
    | .incIn => g.port .incIn
    | .incOut => g.port .incOut
    | .decNZIn => g.port .jzDecIn
    | .decNZOut => g.port .jzDecOutNZ
    | .pzIn => g.port .jzDecIn
    | .pzOut => g.port .jzDecOutZero

/-- Compile an `Inc-JZDec` reachability instance into an equivalent `Inc-DecNZ-PZ` instance. -/
@[expose] def compileIncJZDecToDecNZPZ (prob : ReachProblem ℕ IncJZDecLoc) :
    ReachProblem ℕ IncDecNZPZLoc where
  system :=
    { gadgets := prob.system.gadgets.map jzDecGadgetToDecNZPZ
      edges := prob.system.edges }
  start := prob.start
  goal := prob.goal

private theorem compileIncJZDecToDecNZPZ_step_iff (sys : System ℕ IncJZDecLoc)
    (c₁ c₂ : SysConfig ℕ) :
    SystemStep incJZDec sys c₁ c₂ ↔
      SystemStep incDecNZPZ ⟨sys.gadgets.map jzDecGadgetToDecNZPZ, sys.edges⟩ c₁ c₂ := by
  constructor
  · intro h
    cases h with
    | wireFwd hmem => exact SystemStep.wireFwd hmem
    | wireBwd hmem => exact SystemStep.wireBwd hmem
    | @gadget s k g a b q r hgk hsk hG =>
      have hgk' : (System.mk (sys.gadgets.map jzDecGadgetToDecNZPZ) sys.edges).gadgets[k]? =
          some (jzDecGadgetToDecNZPZ g) := by
        simp [hgk]
      cases hG with
      | inc =>
        exact SystemStep.gadget hgk' hsk (incDecNZPZ.inc q)
      | jzZero =>
        exact SystemStep.gadget hgk' hsk incDecNZPZ.pz
      | decNZ =>
        exact SystemStep.gadget hgk' hsk (incDecNZPZ.decNZ r)
  · intro h
    cases h with
    | wireFwd hmem => exact SystemStep.wireFwd hmem
    | wireBwd hmem => exact SystemStep.wireBwd hmem
    | @gadget s k g' a b q r hgk' hsk hG =>
      dsimp at hgk'
      rw [List.getElem?_map, Option.map_eq_some_iff] at hgk'
      obtain ⟨g, hgk, rfl⟩ := hgk'
      cases hG with
      | inc =>
        exact SystemStep.gadget hgk hsk (incJZDec.inc q)
      | decNZ =>
        exact SystemStep.gadget hgk hsk (incJZDec.decNZ r)
      | pz =>
        exact SystemStep.gadget hgk hsk incJZDec.jzZero

theorem compileIncJZDecToDecNZPZ_iff (prob : ReachProblem ℕ IncJZDecLoc) :
    GadgetReach incJZDec prob ↔ GadgetReach incDecNZPZ (compileIncJZDecToDecNZPZ prob) := by
  have hinit : (compileIncJZDecToDecNZPZ prob).system.initConfig
      (compileIncJZDecToDecNZPZ prob).start = prob.system.initConfig prob.start := by
    simp only [compileIncJZDecToDecNZPZ, System.initConfig_eq, List.map_map]
    rfl
  have hfwd : ∀ c0 c1 : SysConfig ℕ,
      SysReaches incJZDec prob.system c0 c1 →
      SysReaches incDecNZPZ (compileIncJZDecToDecNZPZ prob).system c0 c1 := by
    intro c0 c1 h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b _ hab ih =>
      exact ih.tail ((compileIncJZDecToDecNZPZ_step_iff prob.system a b).1 hab)
  have hbwd : ∀ c0 c1 : SysConfig ℕ,
      SysReaches incDecNZPZ (compileIncJZDecToDecNZPZ prob).system c0 c1 →
      SysReaches incJZDec prob.system c0 c1 := by
    intro c0 c1 h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b _ hab ih =>
      exact ih.tail ((compileIncJZDecToDecNZPZ_step_iff prob.system a b).2 hab)
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s, ?_⟩
    rw [hinit]
    exact hfwd _ _ hs
  · rintro ⟨s, hs⟩
    refine ⟨s, ?_⟩
    rw [hinit] at hs
    exact hbwd _ _ hs

private theorem primrec_compileIncJZDecToDecNZPZ : Primrec compileIncJZDecToDecNZPZ := by
  have hsys : Primrec fun p : ReachProblem ℕ IncJZDecLoc => p.system :=
    Primrec.fst.comp (Primrec.of_equiv (e := reachProblemEquiv))
  have hstart : Primrec fun p : ReachProblem ℕ IncJZDecLoc => p.start :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := reachProblemEquiv)))
  have hgoal : Primrec fun p : ReachProblem ℕ IncJZDecLoc => p.goal :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := reachProblemEquiv)))
  have hgads : Primrec fun s : System ℕ IncJZDecLoc => s.gadgets :=
    Primrec.fst.comp (Primrec.of_equiv (e := systemEquiv))
  have hedges : Primrec fun s : System ℕ IncJZDecLoc => s.edges :=
    Primrec.snd.comp (Primrec.of_equiv (e := systemEquiv))
  have hconv : Primrec jzDecGadgetToDecNZPZ := by
    have hgi : Primrec (gadgetInstEquiv (Q := ℕ) incJZDecLocEquiv) :=
      Primrec.of_equiv (e := gadgetInstEquiv incJZDecLocEquiv)
    have hinit : Primrec fun g : GadgetInst ℕ IncJZDecLoc => g.init := Primrec.fst.comp hgi
    have hport : ∀ l : IncJZDecLoc, Primrec fun g : GadgetInst ℕ IncJZDecLoc => g.port l :=
      fun l => (Primrec.fin_app.comp (Primrec.snd.comp hgi)
        (Primrec.const (incJZDecLocEquiv l))).of_eq fun g => by simp [gadgetInstEquiv_apply]
    have hfn : Primrec fun g : GadgetInst ℕ IncJZDecLoc =>
        (fun i : Fin 6 => (jzDecGadgetToDecNZPZ g).port (incDecNZPZLocEquiv.symm i)) := by
      refine primrec_fin_fun _ fun j => ?_
      fin_cases j <;> (rw [incDecNZPZLocEquiv_symm_apply]; dsimp [jzDecGadgetToDecNZPZ])
      · exact hport .incIn
      · exact hport .incOut
      · exact hport .jzDecIn
      · exact hport .jzDecOutNZ
      · exact hport .jzDecIn
      · exact hport .jzDecOutZero
    exact ((Primrec.of_equiv_symm (e := gadgetInstEquiv incDecNZPZLocEquiv)).comp
      (Primrec.pair hinit hfn)).of_eq fun g => by
        rw [gadgetInstEquiv_symm_apply]; ext1; { rfl }; funext loc; simp [jzDecGadgetToDecNZPZ]
  have hgads' : Primrec fun p : ReachProblem ℕ IncJZDecLoc =>
      p.system.gadgets.map jzDecGadgetToDecNZPZ :=
    Primrec.list_map (hgads.comp hsys) (hconv.comp Primrec.snd).to₂
  have hsys' : Primrec fun p : ReachProblem ℕ IncJZDecLoc =>
      (compileIncJZDecToDecNZPZ p).system :=
    ((Primrec.of_equiv_symm (e := (systemEquiv :
        System ℕ IncDecNZPZLoc ≃ List (GadgetInst ℕ IncDecNZPZLoc) × List (ℕ × ℕ)))).comp
      (Primrec.pair hgads' (hedges.comp hsys))).of_eq fun _ => rfl
  exact ((Primrec.of_equiv_symm (e := (reachProblemEquiv :
      ReachProblem ℕ IncDecNZPZLoc ≃ System ℕ IncDecNZPZLoc × ℕ × ℕ))).comp
    (Primrec.pair hsys' (Primrec.pair hstart hgoal))).of_eq fun _ => rfl

/-- `Inc-JZDec` reachability many-one reduces to `Inc-DecNZ-PZ` reachability (`REHard`). -/
theorem incDecNZPZReach_reHard : REHard (GadgetReach incDecNZPZ) := by
  have hred : GadgetReach incJZDec ≤₀ GadgetReach incDecNZPZ :=
    ⟨compileIncJZDecToDecNZPZ, primrec_compileIncJZDecToDecNZPZ.to_comp,
      compileIncJZDecToDecNZPZ_iff⟩
  intro β _ q hq
  exact (incJZDecReach_reHard q hq).trans hred

/-- **Corollary 2.3 (`arXiv:2405.10546`)**: Reachability with `Inc-DecNZ-PZ` counter gadgets is
RE-complete. -/
theorem incDecNZPZReach_reComplete : REComplete (GadgetReach incDecNZPZ) :=
  ⟨incDecNZPZReach_rePred, incDecNZPZReach_reHard⟩

end IncDecNZPZReduction

end Papers.arxiv_2405_10546
