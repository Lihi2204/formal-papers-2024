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

public import Papers.arxiv_2405_10546.IntervalSoundness
import Mathlib.Tactic.FinCases

/-!
# Generalized Interval Gadgets `Inc[a,b]-DecNZ[c,d]-PZ` RE-Completeness (Theorem 2.5)

This module proves primitive recursiveness of `compileDecNZPZToInterval`, yielding
**Theorem 2.5** (`incDecNZPZIntervalReach_reComplete`): for `0 < a ≤ b` and `0 < c ≤ d`,
reachability with `Inc[a,b]-DecNZ[c,d]-PZ` gadgets is RE-complete.
-/

public section

namespace Papers.arxiv_2405_10546

section IntervalTheorem

private theorem primrec_compileDecNZPZToInterval (a b c d : ℕ) :
    Primrec (compileDecNZPZToInterval a b c d) := by
  let M0I := a * c * d
  let mI := M0I + b * c * d
  let mD0 := a * b * d
  let M := mI + (mD0 + a * b * c)
  let st := 20 + 12 * M
  let sc := a * b * c * d
  have hsys : Primrec fun p : ReachProblem ℕ IncDecNZPZLoc => p.system :=
    Primrec.fst.comp (Primrec.of_equiv (e := reachProblemEquiv))
  have hstart : Primrec fun p : ReachProblem ℕ IncDecNZPZLoc => p.start :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := reachProblemEquiv)))
  have hgoal : Primrec fun p : ReachProblem ℕ IncDecNZPZLoc => p.goal :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := reachProblemEquiv)))
  have hgads : Primrec fun s : System ℕ IncDecNZPZLoc => s.gadgets :=
    Primrec.fst.comp (Primrec.of_equiv (e := systemEquiv))
  have hedges : Primrec fun s : System ℕ IncDecNZPZLoc => s.edges :=
    Primrec.snd.comp (Primrec.of_equiv (e := systemEquiv))
  have hgi : Primrec (gadgetInstEquiv (Q := ℕ) incDecNZPZLocEquiv) :=
    Primrec.of_equiv (e := gadgetInstEquiv incDecNZPZLocEquiv)
  have hgInit : Primrec fun g : GadgetInst ℕ IncDecNZPZLoc => g.init := Primrec.fst.comp hgi
  have hgPort : ∀ l : IncDecNZPZLoc, Primrec fun g : GadgetInst ℕ IncDecNZPZLoc => g.port l :=
    fun l => (Primrec.fin_app.comp (Primrec.snd.comp hgi)
      (Primrec.const (incDecNZPZLocEquiv l))).of_eq fun g => by
        simp [gadgetInstEquiv_apply]
  have hOdd : Primrec₂ fun (k idx : ℕ) => ivOddId st k idx :=
    (Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const st) Primrec.fst)
        Primrec.snd))).to₂.of_eq fun _ _ => rfl
  have hShared : Primrec₂ fun (k pos : ℕ) => ivStepShared a b c d st k pos := by
    have p0 : Primrec fun x : ℕ × ℕ => (ivOddId st x.1 0, ivOddId st x.1 1) :=
      Primrec.pair (hOdd.comp Primrec.fst (Primrec.const 0))
        (hOdd.comp Primrec.fst (Primrec.const 1))
    have p1 : Primrec fun x : ℕ × ℕ => (ivOddId st x.1 6, ivOddId st x.1 7) :=
      Primrec.pair (hOdd.comp Primrec.fst (Primrec.const 6))
        (hOdd.comp Primrec.fst (Primrec.const 7))
    have p2 : Primrec fun x : ℕ × ℕ => (ivOddId st x.1 2, ivOddId st x.1 3) :=
      Primrec.pair (hOdd.comp Primrec.fst (Primrec.const 2))
        (hOdd.comp Primrec.fst (Primrec.const 3))
    have p3 : Primrec fun x : ℕ × ℕ => (ivOddId st x.1 8, ivOddId st x.1 9) :=
      Primrec.pair (hOdd.comp Primrec.fst (Primrec.const 8))
        (hOdd.comp Primrec.fst (Primrec.const 9))
    have b3 := Primrec.ite (Primrec.nat_lt.comp Primrec.snd (Primrec.const (mI + mD0))) p2 p3
    have b2 := Primrec.ite (Primrec.nat_lt.comp Primrec.snd (Primrec.const mI)) p1 b3
    have b1 := Primrec.ite (Primrec.nat_lt.comp Primrec.snd (Primrec.const M0I)) p0 b2
    exact b1.to₂.of_eq fun _ _ => rfl
  have hStepIn : Primrec₂ fun (k pos : ℕ) => ivStepIn a b c d st k pos := by
    have o10 : Primrec fun x : ℕ × ℕ => ivOddId st x.1 10 :=
      hOdd.comp Primrec.fst (Primrec.const 10)
    have o11 : Primrec fun x : ℕ × ℕ => ivOddId st x.1 11 :=
      hOdd.comp Primrec.fst (Primrec.const 11)
    have oElse : Primrec fun x : ℕ × ℕ => ivOddId st x.1 (20 + 12 * (x.2 - 1) + 4) :=
      hOdd.comp Primrec.fst (Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.const 20)
          (Primrec.nat_mul.comp (Primrec.const 12) (Primrec.pred.comp Primrec.snd)))
        (Primrec.const 4))
    have b2 := Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const mI)) o11 oElse
    have b1 := Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) o10 b2
    exact b1.to₂.of_eq fun _ _ => rfl
  have hStepOut : Primrec fun x : (ℕ × GadgetInst ℕ IncDecNZPZLoc) × ℕ =>
      ivStepOut a b c d st x.1.2 x.1.1 x.2 := by
    have hk : Primrec fun x : (ℕ × GadgetInst ℕ IncDecNZPZLoc) × ℕ => x.1.1 :=
      Primrec.fst.comp Primrec.fst
    have hg : Primrec fun x : (ℕ × GadgetInst ℕ IncDecNZPZLoc) × ℕ => x.1.2 :=
      Primrec.snd.comp Primrec.fst
    have hpos1 : Primrec fun x : (ℕ × GadgetInst ℕ IncDecNZPZLoc) × ℕ => x.2 + 1 :=
      Primrec.succ.comp Primrec.snd
    have oInc := Primrec.nat_mul.comp (Primrec.const 2) ((hgPort .incOut).comp hg)
    have oDec := Primrec.nat_mul.comp (Primrec.const 2) ((hgPort .decNZOut).comp hg)
    have oElse := hOdd.comp hk (Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.const 20)
        (Primrec.nat_mul.comp (Primrec.const 12) Primrec.snd))
      (Primrec.const 4))
    have b2 := Primrec.ite (Primrec.eq.comp hpos1 (Primrec.const M)) oDec oElse
    have b1 := Primrec.ite (Primrec.eq.comp hpos1 (Primrec.const mI)) oInc b2
    exact b1.of_eq fun _ => rfl
  have hmkGad : ∀ (initFn : (ℕ × GadgetInst ℕ IncDecNZPZLoc) → ℕ)
      (portFn : IncDecNZPZLoc → (ℕ × GadgetInst ℕ IncDecNZPZLoc) → ℕ),
      Primrec initFn → (∀ l, Primrec (portFn l)) →
      Primrec fun x : ℕ × GadgetInst ℕ IncDecNZPZLoc =>
        (⟨initFn x, fun l => portFn l x⟩ : GadgetInst ℕ IncDecNZPZLoc) := by
    intro initFn portFn hi hp
    have hfn : Primrec fun x : ℕ × GadgetInst ℕ IncDecNZPZLoc =>
        (fun j : Fin 6 => portFn (incDecNZPZLocEquiv.symm j) x) := by
      refine primrec_fin_fun _ fun j => ?_
      fin_cases j <;> exact hp _
    exact ((Primrec.of_equiv_symm (e := gadgetInstEquiv incDecNZPZLocEquiv)).comp
      (Primrec.pair hi hfn)).of_eq fun x => by
        rw [gadgetInstEquiv_symm_apply]; ext1; { rfl }; funext loc; simp
  have hCore : Primrec fun x : ℕ × GadgetInst ℕ IncDecNZPZLoc =>
      mkIvCoreGads a b c d st x.1 x.2 := by
    have hscInit : Primrec fun x : ℕ × GadgetInst ℕ IncDecNZPZLoc => sc * x.2.init :=
      Primrec.nat_mul.comp (Primrec.const sc) (hgInit.comp Primrec.snd)
    have hG0 := hmkGad (fun x => sc * x.2.init) (fun l x => (ivG0 a b c d st x.1 x.2).port l)
      hscInit fun l => by
        cases l <;> simp only [ivG0_eq]
        · exact hOdd.comp Primrec.fst (Primrec.const 0)
        · exact hOdd.comp Primrec.fst (Primrec.const 1)
        · exact hOdd.comp Primrec.fst (Primrec.const 2)
        · exact hOdd.comp Primrec.fst (Primrec.const 3)
        · exact hOdd.comp Primrec.fst (Primrec.const 4)
        · exact Primrec.nat_mul.comp (Primrec.const 2) ((hgPort .pzOut).comp Primrec.snd)
    have hG1 := hmkGad (fun x => sc * x.2.init) (fun l x => (ivG1 st x.1 a b c d x.2).port l)
      hscInit fun l => by
        cases l <;> simp only [ivG1_eq]
        · exact hOdd.comp Primrec.fst (Primrec.const 6)
        · exact hOdd.comp Primrec.fst (Primrec.const 7)
        · exact hOdd.comp Primrec.fst (Primrec.const 8)
        · exact hOdd.comp Primrec.fst (Primrec.const 9)
        · exact Primrec.nat_mul.comp (Primrec.const 2) ((hgPort .pzIn).comp Primrec.snd)
        · exact hOdd.comp Primrec.fst (Primrec.const 4)
    have hZI := hmkGad (fun _ => 0) (fun l x => (ivZInc st x.1 x.2).port l)
      (Primrec.const 0) fun l => by
        cases l <;> simp only [ivZInc_eq]
        · exact hOdd.comp Primrec.fst (Primrec.const 12)
        · exact hOdd.comp Primrec.fst (Primrec.const 13)
        · exact hOdd.comp Primrec.fst (Primrec.const 14)
        · exact hOdd.comp Primrec.fst (Primrec.const 15)
        · exact Primrec.nat_mul.comp (Primrec.const 2) ((hgPort .incIn).comp Primrec.snd)
        · exact hOdd.comp Primrec.fst (Primrec.const 10)
    have hZD := hmkGad (fun _ => 0) (fun l x => (ivZDec st x.1 x.2).port l)
      (Primrec.const 0) fun l => by
        cases l <;> simp only [ivZDec_eq]
        · exact hOdd.comp Primrec.fst (Primrec.const 16)
        · exact hOdd.comp Primrec.fst (Primrec.const 17)
        · exact hOdd.comp Primrec.fst (Primrec.const 18)
        · exact hOdd.comp Primrec.fst (Primrec.const 19)
        · exact Primrec.nat_mul.comp (Primrec.const 2) ((hgPort .decNZIn).comp Primrec.snd)
        · exact hOdd.comp Primrec.fst (Primrec.const 11)
    exact (Primrec.list_cons.comp hG0 (Primrec.list_cons.comp hG1
      (Primrec.list_cons.comp hZI (Primrec.list_cons.comp hZD (Primrec.const []))))).of_eq
        fun _ => rfl
  have hStepGads : Primrec fun x : (ℕ × GadgetInst ℕ IncDecNZPZLoc) × ℕ =>
      mkIvStepGads a b c d st x.1.2 x.1.1 x.2 := by
    have hk : Primrec fun x : (ℕ × GadgetInst ℕ IncDecNZPZLoc) × ℕ => x.1.1 :=
      Primrec.fst.comp Primrec.fst
    have h12p : Primrec fun x : (ℕ × GadgetInst ℕ IncDecNZPZLoc) × ℕ => 20 + 12 * x.2 :=
      Primrec.nat_add.comp (Primrec.const 20) (Primrec.nat_mul.comp (Primrec.const 12) Primrec.snd)
    have hmkS : ∀ portFn : IncDecNZPZLoc → (ℕ × GadgetInst ℕ IncDecNZPZLoc) × ℕ → ℕ,
        (∀ l, Primrec (portFn l)) →
        Primrec fun x : (ℕ × GadgetInst ℕ IncDecNZPZLoc) × ℕ =>
          (⟨0, fun l => portFn l x⟩ : GadgetInst ℕ IncDecNZPZLoc) := by
      intro portFn hp
      have hfn : Primrec fun x : (ℕ × GadgetInst ℕ IncDecNZPZLoc) × ℕ =>
          (fun j : Fin 6 => portFn (incDecNZPZLocEquiv.symm j) x) := by
        refine primrec_fin_fun _ fun j => ?_
        fin_cases j <;> exact hp _
      exact ((Primrec.of_equiv_symm (e := gadgetInstEquiv incDecNZPZLocEquiv)).comp
        (Primrec.pair (Primrec.const 0) hfn)).of_eq fun x => by
          rw [gadgetInstEquiv_symm_apply]; ext1; { rfl }; funext loc; simp
    have hD := hmkS (fun l x => (ivDGad a b c d st x.1.2 x.1.1 x.2).port l) fun l => by
      cases l <;> simp only [ivDGad_eq]
      · exact hStepIn.comp hk Primrec.snd
      · exact (hOdd.comp hk h12p).of_eq fun _ => rfl
      · exact hOdd.comp hk (Primrec.nat_add.comp h12p (Primrec.const 1))
      · exact hOdd.comp hk (Primrec.nat_add.comp h12p (Primrec.const 2))
      · exact hOdd.comp hk (Primrec.nat_add.comp h12p (Primrec.const 3))
      · exact hStepOut
    have hX := hmkS (fun l x => (ivXGad a b c d st x.1.1 x.2).port l) fun l => by
      cases l <;> simp only [ivXGad_eq]
      · exact hOdd.comp hk (Primrec.nat_add.comp h12p (Primrec.const 6))
      · exact hOdd.comp hk (Primrec.nat_add.comp h12p (Primrec.const 6))
      · exact hOdd.comp hk (Primrec.nat_add.comp h12p (Primrec.const 7))
      · exact hOdd.comp hk (Primrec.nat_add.comp h12p (Primrec.const 7))
      · exact hOdd.comp hk (Primrec.nat_add.comp h12p (Primrec.const 5))
      · exact Primrec.fst.comp (hShared.comp hk Primrec.snd)
    have hY := hmkS (fun l x => (ivYGad st x.1.1 x.2).port l) fun l => by
      cases l <;> simp only [ivYGad_eq]
      · exact hOdd.comp hk (Primrec.nat_add.comp h12p (Primrec.const 9))
      · exact hOdd.comp hk (Primrec.nat_add.comp h12p (Primrec.const 9))
      · exact hOdd.comp hk (Primrec.nat_add.comp h12p (Primrec.const 10))
      · exact hOdd.comp hk (Primrec.nat_add.comp h12p (Primrec.const 10))
      · exact hOdd.comp hk (Primrec.nat_add.comp h12p (Primrec.const 8))
      · exact hOdd.comp hk (Primrec.nat_add.comp h12p (Primrec.const 1))
    exact (Primrec.list_cons.comp hD (Primrec.list_cons.comp hX
      (Primrec.list_cons.comp hY (Primrec.const [])))).of_eq fun _ => rfl
  have hBlockGads : Primrec fun x : ℕ × GadgetInst ℕ IncDecNZPZLoc =>
      mkIvBlockGads a b c d x.1 x.2 := by
    have hsteps : Primrec fun x : ℕ × GadgetInst ℕ IncDecNZPZLoc =>
        (List.range M).flatMap (mkIvStepGads a b c d st x.2 x.1) :=
      Primrec.list_flatMap (Primrec.const (List.range M)) hStepGads.to₂
    exact (Primrec.list_append.comp hCore hsteps).of_eq fun x => by
      rw [mkIvBlockGads_eq]; dsimp; rw [List.flatten_eq_flatMap, List.flatMap_map]; rfl
  have hStepEdges : Primrec fun x : ℕ × ℕ => mkIvStepEdges a b c d st x.1 x.2 := by
    have h12p : Primrec fun x : ℕ × ℕ => 20 + 12 * x.2 :=
      Primrec.nat_add.comp (Primrec.const 20) (Primrec.nat_mul.comp (Primrec.const 12) Primrec.snd)
    have sh2 := Primrec.snd.comp (hShared.comp Primrec.fst Primrec.snd)
    have sIn := hStepIn.comp Primrec.fst Primrec.snd
    have iOut := (hOdd.comp Primrec.fst h12p).of_eq fun _ => rfl
    have dIn := hOdd.comp Primrec.fst (Primrec.nat_add.comp h12p (Primrec.const 1))
    have dOut := hOdd.comp Primrec.fst (Primrec.nat_add.comp h12p (Primrec.const 2))
    have pIn := hOdd.comp Primrec.fst (Primrec.nat_add.comp h12p (Primrec.const 3))
    have xIn := hOdd.comp Primrec.fst (Primrec.nat_add.comp h12p (Primrec.const 5))
    have yIn := hOdd.comp Primrec.fst (Primrec.nat_add.comp h12p (Primrec.const 8))
    exact (Primrec.list_cons.comp (Primrec.pair iOut sIn)
      (Primrec.list_cons.comp (Primrec.pair iOut xIn)
      (Primrec.list_cons.comp (Primrec.pair sh2 dIn)
      (Primrec.list_cons.comp (Primrec.pair dOut yIn)
      (Primrec.list_cons.comp (Primrec.pair dOut pIn) (Primrec.const [])))))).of_eq fun _ => rfl
  have hBlockEdges : Primrec fun k : ℕ => mkIvBlockEdges a b c d k := by
    have hflat : Primrec fun k : ℕ => (List.range M).flatMap (mkIvStepEdges a b c d st k) :=
      Primrec.list_flatMap (Primrec.const (List.range M)) hStepEdges.to₂
    exact hflat.of_eq fun k => by
      rw [mkIvBlockEdges_eq]; dsimp; rw [List.flatten_eq_flatMap, List.flatMap_map]; rfl
  have hK : Primrec fun p : ReachProblem ℕ IncDecNZPZLoc => p.system.gadgets.length :=
    Primrec.list_length.comp (hgads.comp hsys)
  have hgads' : Primrec fun p : ReachProblem ℕ IncDecNZPZLoc =>
      (compileDecNZPZToInterval a b c d p).system.gadgets := by
    have hflat : Primrec fun p : ReachProblem ℕ IncDecNZPZLoc =>
        (List.range p.system.gadgets.length).flatMap fun k =>
          mkIvBlockGads a b c d k (p.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩) := by
      refine Primrec.list_flatMap (Primrec.list_range.comp hK) ?_
      have hget : Primrec fun x : ReachProblem ℕ IncDecNZPZLoc × ℕ =>
          x.1.system.gadgets[x.2]?.getD ⟨0, fun _ => 0⟩ :=
        Primrec.option_getD.comp
          (Primrec.list_getElem?.comp (hgads.comp (hsys.comp Primrec.fst)) Primrec.snd)
          (Primrec.const (⟨0, fun _ => 0⟩ : GadgetInst ℕ IncDecNZPZLoc))
      exact (hBlockGads.comp (Primrec.pair Primrec.snd hget)).to₂
    exact hflat.of_eq fun p => by
      rw [compileDecNZPZToInterval_eq]; dsimp; rw [List.flatten_eq_flatMap, List.flatMap_map]; rfl
  have hbaseEdges : Primrec fun p : ReachProblem ℕ IncDecNZPZLoc =>
      p.system.edges.map fun e => (2 * e.1, 2 * e.2) :=
    Primrec.list_map (hedges.comp hsys)
      (Primrec.pair
        (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd))
        (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))).to₂
  have hrepEdges : Primrec fun p : ReachProblem ℕ IncDecNZPZLoc =>
      ((List.range p.system.gadgets.length).map fun k => mkIvBlockEdges a b c d k).flatten := by
    have hflat : Primrec fun p : ReachProblem ℕ IncDecNZPZLoc =>
        (List.range p.system.gadgets.length).flatMap fun k => mkIvBlockEdges a b c d k :=
      Primrec.list_flatMap (Primrec.list_range.comp hK) (hBlockEdges.comp Primrec.snd).to₂
    exact hflat.of_eq fun p => by rw [List.flatten_eq_flatMap, List.flatMap_map]; rfl
  have hedges' : Primrec fun p : ReachProblem ℕ IncDecNZPZLoc =>
      (compileDecNZPZToInterval a b c d p).system.edges :=
    (Primrec.list_append.comp hbaseEdges hrepEdges).of_eq fun _ => rfl
  have hsys' : Primrec fun p : ReachProblem ℕ IncDecNZPZLoc =>
      (compileDecNZPZToInterval a b c d p).system :=
    ((Primrec.of_equiv_symm (e := (systemEquiv :
        System ℕ IncDecNZPZLoc ≃ List (GadgetInst ℕ IncDecNZPZLoc) × List (ℕ × ℕ)))).comp
      (Primrec.pair hgads' hedges')).of_eq fun _ => rfl
  exact ((Primrec.of_equiv_symm (e := (reachProblemEquiv :
      ReachProblem ℕ IncDecNZPZLoc ≃ System ℕ IncDecNZPZLoc × ℕ × ℕ))).comp
    (Primrec.pair hsys' (Primrec.pair
      (Primrec.nat_mul.comp (Primrec.const 2) hstart)
      (Primrec.nat_mul.comp (Primrec.const 2) hgoal)))).of_eq fun _ => rfl

/-- `Inc-DecNZ-PZ` reachability many-one reduces to `Inc[a,b]-DecNZ[c,d]-PZ` reachability
(`REHard`) whenever `0 < a ≤ b` and `0 < c ≤ d`. -/
theorem incDecNZPZIntervalReach_reHard (a b c d : ℕ)
    (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hcd : c ≤ d) :
    REHard (GadgetReach (incDecNZPZInterval a b c d)) := by
  have hred : GadgetReach incDecNZPZ ≤₀ GadgetReach (incDecNZPZInterval a b c d) :=
    ⟨compileDecNZPZToInterval a b c d,
      (primrec_compileDecNZPZToInterval a b c d).to_comp, fun prob =>
        ⟨compileDecNZPZToInterval_complete a b c d ha hab hc hcd prob,
          compileDecNZPZToInterval_sound a b c d ha hab hc hcd prob⟩⟩
  intro β _ q hq
  exact (incDecNZPZReach_reHard q hq).trans hred

/-- **Theorem 2.5 (`arXiv:2405.10546`)**: Reachability with
`Inc[a,b]-DecNZ[c,d]-PZ` counter gadgets is RE-complete whenever `0 < a ≤ b` and `0 < c ≤ d`. -/
theorem incDecNZPZIntervalReach_reComplete (a b c d : ℕ)
    (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hcd : c ≤ d) :
    REComplete (GadgetReach (incDecNZPZInterval a b c d)) :=
  ⟨incDecNZPZIntervalReach_rePred a b c d, incDecNZPZIntervalReach_reHard a b c d ha hab hc hcd⟩

end IntervalTheorem

end Papers.arxiv_2405_10546
