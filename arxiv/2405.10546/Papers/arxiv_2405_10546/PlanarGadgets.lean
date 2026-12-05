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

public import Papers.arxiv_2405_10546.DecNZPZReduction
public import Papers.arxiv_2405_10546.PlanarSoundness
import CslibFrontier.Foundations.Computability.ComputablePred
import Mathlib.Tactic.FinCases

/-!
# Planar `Inc-DecNZ-PZ` Reachability RE-Completeness (Theorem 2.4)

This module proves that `PlanarIncDecNZPZReach` is recursively enumerable (`REPred`) and
primitive-recursively reduces `GadgetReach incDecNZPZ` to `PlanarIncDecNZPZReach`, establishing
**Theorem 2.4** (`planarIncDecNZPZReach_reComplete`).
-/

public section

namespace Papers.arxiv_2405_10546

section REPredProofs

private theorem primrec_planarBox_portPt : Primrec₂ PlanarBox.portPt := by
  have hbx : Primrec PlanarBox.x :=
    Primrec.fst.comp (Primrec.of_equiv (e := planarBoxEquiv))
  have hby : Primrec PlanarBox.y :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := planarBoxEquiv)))
  have h1 : ∀ l : IncDecNZPZLoc, Primrec fun b : PlanarBox => b.portPt l := by
    intro l; cases l with
    | incIn => exact Primrec.pair hbx (Primrec.nat_add.comp hby (Primrec.const 2))
    | incOut => exact Primrec.pair hbx (Primrec.nat_add.comp hby (Primrec.const 4))
    | pzIn =>
        exact Primrec.pair (Primrec.nat_add.comp hbx (Primrec.const 2))
          (Primrec.nat_add.comp hby (Primrec.const 5))
    | pzOut => exact Primrec.pair (Primrec.nat_add.comp hbx (Primrec.const 2)) hby
    | decNZIn =>
        exact Primrec.pair (Primrec.nat_add.comp hbx (Primrec.const 5))
          (Primrec.nat_add.comp hby (Primrec.const 4))
    | decNZOut =>
        exact Primrec.pair (Primrec.nat_add.comp hbx (Primrec.const 5))
          (Primrec.nat_add.comp hby (Primrec.const 2))
  have h2 : Primrec₂ fun (i : Fin 6) (b : PlanarBox) => b.portPt (incDecNZPZLocEquiv.symm i) :=
    Primrec.fin_curry₁.2 fun i => h1 (incDecNZPZLocEquiv.symm i)
  exact (h2.comp ((Primrec.of_equiv (e := incDecNZPZLocEquiv)).comp Primrec.snd)
    Primrec.fst).to₂.of_eq fun b l => by simp

private theorem primrec_planar_toReachProblem : Primrec PlanarLayout.toReachProblem := by
  have hboxes : Primrec PlanarLayout.boxes :=
    Primrec.fst.comp (Primrec.of_equiv (e := planarLayoutEquiv))
  have hwires : Primrec PlanarLayout.wires :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := planarLayoutEquiv)))
  have hstartPt : Primrec PlanarLayout.startPt :=
    Primrec.fst.comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := planarLayoutEquiv))))
  have hgoalPt : Primrec PlanarLayout.goalPt :=
    Primrec.snd.comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := planarLayoutEquiv))))
  have hbinit : Primrec PlanarBox.init :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := planarBoxEquiv)))
  have hportPt := primrec_planarBox_portPt
  have hpoints : Primrec PlanarLayout.points := by
    have hsnd : Primrec fun p : PlanarLayout × PlanarBox => p.2 := Primrec.snd
    have hboxPts : Primrec fun L : PlanarLayout =>
        L.boxes.flatMap fun b =>
          [b.portPt .incIn, b.portPt .incOut, b.portPt .decNZIn,
            b.portPt .decNZOut, b.portPt .pzIn, b.portPt .pzOut] := by
      refine Primrec.list_flatMap hboxes ?_
      have f1 := hportPt.comp hsnd (Primrec.const IncDecNZPZLoc.incIn)
      have f2 := hportPt.comp hsnd (Primrec.const IncDecNZPZLoc.incOut)
      have f3 := hportPt.comp hsnd (Primrec.const IncDecNZPZLoc.decNZIn)
      have f4 := hportPt.comp hsnd (Primrec.const IncDecNZPZLoc.decNZOut)
      have f5 := hportPt.comp hsnd (Primrec.const IncDecNZPZLoc.pzIn)
      have f6 := hportPt.comp hsnd (Primrec.const IncDecNZPZLoc.pzOut)
      exact (Primrec.list_cons.comp f1 (Primrec.list_cons.comp f2 (Primrec.list_cons.comp f3
        (Primrec.list_cons.comp f4 (Primrec.list_cons.comp f5
          (Primrec.list_cons.comp f6 (Primrec.const []))))))).to₂
    have hwirePts : Primrec fun L : PlanarLayout =>
        L.wires.flatMap fun w =>
          match w.head?, w[w.length - 1]? with
          | some a, some b => [a, b]
          | _, _ => [] := by
      refine Primrec.list_flatMap hwires ?_
      have hhd : Primrec fun x : PlanarLayout × List (ℕ × ℕ) => x.2.head? :=
        Primrec.list_head?.comp Primrec.snd
      have hlast : Primrec fun x : PlanarLayout × List (ℕ × ℕ) => x.2[x.2.length - 1]? :=
        Primrec.list_getElem?.comp Primrec.snd
          (Primrec.pred.comp (Primrec.list_length.comp Primrec.snd))
      have hbody := Primrec.option_casesOn hhd (Primrec.const [])
        (Primrec.option_casesOn (hlast.comp Primrec.fst) (Primrec.const [])
          (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst)
            (Primrec.list_cons.comp Primrec.snd (Primrec.const []))).to₂).to₂
      exact hbody.to₂.of_eq fun L w => by
        cases h1 : w.head? <;> cases h2 : w[w.length - 1]? <;> simp [h2]
    exact Primrec.list_cons.comp hstartPt (Primrec.list_cons.comp hgoalPt
      (Primrec.list_append.comp hboxPts hwirePts))
  have hptId : Primrec₂ PlanarLayout.ptId :=
    (Primrec.list_idxOf.comp Primrec.snd (hpoints.comp Primrec.fst)).of_eq fun _ => rfl
  have hgads : Primrec fun L : PlanarLayout =>
      L.boxes.map fun b =>
        (⟨b.init, fun loc => L.ptId (b.portPt loc)⟩ : GadgetInst ℕ IncDecNZPZLoc) := by
    refine Primrec.list_map hboxes ?_
    have hfn : Primrec fun x : PlanarLayout × PlanarBox =>
        (fun i : Fin 6 => x.1.ptId (x.2.portPt (incDecNZPZLocEquiv.symm i))) := by
      refine Primrec.fin_curry.2 ?_
      exact (hptId.comp (Primrec.fst.comp Primrec.fst)
        (hportPt.comp (Primrec.snd.comp Primrec.fst)
          ((Primrec.of_equiv_symm (e := incDecNZPZLocEquiv)).comp Primrec.snd))).to₂
    have hmk : Primrec fun p : ℕ × (Fin 6 → ℕ) =>
        (⟨p.1, p.2 ∘ incDecNZPZLocEquiv⟩ : GadgetInst ℕ IncDecNZPZLoc) :=
      Primrec.of_equiv_symm (e := gadgetInstEquiv incDecNZPZLocEquiv)
    exact (hmk.comp (Primrec.pair (hbinit.comp Primrec.snd) hfn)).to₂.of_eq fun L b => by
      ext1
      · rfl
      · funext loc; simp
  have hedges : Primrec fun L : PlanarLayout =>
      L.wires.flatMap fun w =>
        match w.head?, w[w.length - 1]? with
        | some a, some b => [(L.ptId a, L.ptId b)]
        | _, _ => [] := by
    have hhd : Primrec fun x : PlanarLayout × List (ℕ × ℕ) => x.2.head? :=
      Primrec.list_head?.comp Primrec.snd
    have hlast : Primrec fun x : PlanarLayout × List (ℕ × ℕ) => x.2[x.2.length - 1]? :=
      Primrec.list_getElem?.comp Primrec.snd
        (Primrec.pred.comp (Primrec.list_length.comp Primrec.snd))
    have hbody : Primrec fun x : PlanarLayout × List (ℕ × ℕ) =>
        Option.casesOn (motive := fun _ => List (ℕ × ℕ)) x.2.head? [] fun a =>
          Option.casesOn (motive := fun _ => List (ℕ × ℕ)) x.2[x.2.length - 1]? [] fun b =>
            [(x.1.ptId a, x.1.ptId b)] := by
      refine Primrec.option_casesOn hhd (Primrec.const ([] : List (ℕ × ℕ))) ?_
      have hlast' : Primrec fun y : (PlanarLayout × List (ℕ × ℕ)) × (ℕ × ℕ) =>
          y.1.2[y.1.2.length - 1]? :=
        hlast.comp Primrec.fst
      have he : Primrec fun x : ((PlanarLayout × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) =>
          (x.1.1.1.ptId x.1.2, x.1.1.1.ptId x.2) :=
        Primrec.pair
          (hptId.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.snd.comp Primrec.fst))
          (hptId.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
      have hcons2 : Primrec₂ fun (y : (PlanarLayout × List (ℕ × ℕ)) × (ℕ × ℕ)) (b : ℕ × ℕ) =>
          [(y.1.1.ptId y.2, y.1.1.ptId b)] :=
        (Primrec.list_cons.comp he (Primrec.const ([] : List (ℕ × ℕ)))).to₂
      exact (Primrec.option_casesOn hlast' (Primrec.const ([] : List (ℕ × ℕ))) hcons2).to₂
    refine Primrec.list_flatMap hwires (hbody.to₂.of_eq fun L w => ?_)
    cases w.head? <;> cases w[w.length - 1]? <;> rfl
  have hsys : Primrec fun L : PlanarLayout => L.toReachProblem.system :=
    (Primrec.of_equiv_symm (e := systemEquiv)).comp (Primrec.pair hgads hedges)
  exact ((Primrec.of_equiv_symm (e := reachProblemEquiv)).comp
    (Primrec.pair hsys (Primrec.pair (hptId.comp Primrec.id hstartPt)
      (hptId.comp Primrec.id hgoalPt)))).of_eq fun L => rfl

private theorem primrec_planar_isValid : Primrec PlanarLayout.isValid := by
  have hboxes : Primrec PlanarLayout.boxes :=
    Primrec.fst.comp (Primrec.of_equiv (e := planarLayoutEquiv))
  have hwires : Primrec PlanarLayout.wires :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := planarLayoutEquiv)))
  have hstartPt : Primrec PlanarLayout.startPt :=
    Primrec.fst.comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := planarLayoutEquiv))))
  have hgoalPt : Primrec PlanarLayout.goalPt :=
    Primrec.snd.comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := planarLayoutEquiv))))
  have hbx : Primrec PlanarBox.x :=
    Primrec.fst.comp (Primrec.of_equiv (e := planarBoxEquiv))
  have hby : Primrec PlanarBox.y :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := planarBoxEquiv)))
  have hportPt := primrec_planarBox_portPt
  have hblocked : Primrec₂ PlanarBox.containsBlocked := by
    have pInBox : PrimrecPred fun x : PlanarBox × (ℕ × ℕ) =>
        x.1.x ≤ x.2.1 ∧ x.2.1 ≤ x.1.x + 5 ∧ x.1.y ≤ x.2.2 ∧ x.2.2 ≤ x.1.y + 5 :=
      (Primrec.nat_le.comp (hbx.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).and
        ((Primrec.nat_le.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.nat_add.comp (hbx.comp Primrec.fst) (Primrec.const 5))).and
        ((Primrec.nat_le.comp (hby.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)).and
          (Primrec.nat_le.comp (Primrec.snd.comp Primrec.snd)
            (Primrec.nat_add.comp (hby.comp Primrec.fst) (Primrec.const 5)))))
    have hp1 : PrimrecPred fun x : PlanarBox × (ℕ × ℕ) =>
        x.2 = x.1.portPt IncDecNZPZLoc.incIn :=
      Primrec.eq.comp Primrec.snd (hportPt.comp Primrec.fst (Primrec.const IncDecNZPZLoc.incIn))
    have hp2 : PrimrecPred fun x : PlanarBox × (ℕ × ℕ) =>
        x.2 = x.1.portPt IncDecNZPZLoc.incOut :=
      Primrec.eq.comp Primrec.snd (hportPt.comp Primrec.fst (Primrec.const IncDecNZPZLoc.incOut))
    have hp3 : PrimrecPred fun x : PlanarBox × (ℕ × ℕ) =>
        x.2 = x.1.portPt IncDecNZPZLoc.pzIn :=
      Primrec.eq.comp Primrec.snd (hportPt.comp Primrec.fst (Primrec.const IncDecNZPZLoc.pzIn))
    have hp4 : PrimrecPred fun x : PlanarBox × (ℕ × ℕ) =>
        x.2 = x.1.portPt IncDecNZPZLoc.pzOut :=
      Primrec.eq.comp Primrec.snd (hportPt.comp Primrec.fst (Primrec.const IncDecNZPZLoc.pzOut))
    have hp5 : PrimrecPred fun x : PlanarBox × (ℕ × ℕ) =>
        x.2 = x.1.portPt IncDecNZPZLoc.decNZIn :=
      Primrec.eq.comp Primrec.snd (hportPt.comp Primrec.fst (Primrec.const IncDecNZPZLoc.decNZIn))
    have hp6 : PrimrecPred fun x : PlanarBox × (ℕ × ℕ) =>
        x.2 = x.1.portPt IncDecNZPZLoc.decNZOut :=
      Primrec.eq.comp Primrec.snd (hportPt.comp Primrec.fst (Primrec.const IncDecNZPZLoc.decNZOut))
    exact (pInBox.and (hp1.or (hp2.or (hp3.or (hp4.or (hp5.or hp6))))).not).decide.to₂.of_eq
      fun b p => by simp [PlanarBox.containsBlocked_eq]
  have hdisj : Primrec₂ PlanarBox.disjoint := by
    have hlt1 : PrimrecPred fun x : PlanarBox × PlanarBox => x.1.x + 5 < x.2.x :=
      Primrec.nat_lt.comp (Primrec.nat_add.comp (hbx.comp Primrec.fst) (Primrec.const 5))
        (hbx.comp Primrec.snd)
    have hlt2 : PrimrecPred fun x : PlanarBox × PlanarBox => x.2.x + 5 < x.1.x :=
      Primrec.nat_lt.comp (Primrec.nat_add.comp (hbx.comp Primrec.snd) (Primrec.const 5))
        (hbx.comp Primrec.fst)
    have hlt3 : PrimrecPred fun x : PlanarBox × PlanarBox => x.1.y + 5 < x.2.y :=
      Primrec.nat_lt.comp (Primrec.nat_add.comp (hby.comp Primrec.fst) (Primrec.const 5))
        (hby.comp Primrec.snd)
    have hlt4 : PrimrecPred fun x : PlanarBox × PlanarBox => x.2.y + 5 < x.1.y :=
      Primrec.nat_lt.comp (Primrec.nat_add.comp (hby.comp Primrec.snd) (Primrec.const 5))
        (hby.comp Primrec.fst)
    exact (hlt1.or (hlt2.or (hlt3.or hlt4))).decide.to₂.of_eq fun b₁ b₂ => by
      simp [PlanarBox.disjoint_eq]
  have hallBoxPairs : Primrec allBoxPairs := by
    have htl : Primrec fun x : List PlanarBox × PlanarBox × List PlanarBox × Bool => x.2.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have hstep := Primrec.list_all htl
      (hdisj.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd).to₂
    have hcons : Primrec fun x : List PlanarBox × PlanarBox × List PlanarBox × Bool =>
        x.2.2.1.all (x.2.1.disjoint) && x.2.2.2 :=
      (Primrec.cond hstep (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.const false)).of_eq fun x => by cases x.2.2.1.all x.2.1.disjoint <;> rfl
    refine (Primrec.list_rec Primrec.id (Primrec.const true) hcons.to₂).of_eq fun l => by
      induction l with
      | nil => rfl
      | cons b bs ih =>
        change (bs.all (b.disjoint) && List.rec true
          (fun hd tl r => tl.all hd.disjoint && r) bs) = allBoxPairs (b :: bs)
        rw [allBoxPairs_cons]
        exact congrArg (bs.all (b.disjoint) && ·) ih
  have hgridAdj : Primrec₂ gridAdj := by
    have c1 : PrimrecPred fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.1.1 + 1 = x.2.1 ∧ x.1.2 = x.2.2 :=
      (Primrec.eq.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.fst.comp Primrec.snd)).and
        (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
    have c2 : PrimrecPred fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.2.1 + 1 = x.1.1 ∧ x.1.2 = x.2.2 :=
      (Primrec.eq.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.fst.comp Primrec.fst)).and
        (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
    have c3 : PrimrecPred fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.1.1 = x.2.1 ∧ x.1.2 + 1 = x.2.2 :=
      (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).and
        (Primrec.eq.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.snd.comp Primrec.snd))
    have c4 : PrimrecPred fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.1.1 = x.2.1 ∧ x.2.2 + 1 = x.1.2 :=
      (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).and
        (Primrec.eq.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.snd.comp Primrec.fst))
    exact (c1.or (c2.or (c3.or c4))).decide.to₂.of_eq fun a b => by simp [gridAdj_eq]
  have hvalidWire : Primrec₂ validWire := by
    have hlen : Primrec fun x : List PlanarBox × List (ℕ × ℕ) => decide (2 ≤ x.2.length) :=
      (Primrec.nat_le.comp (Primrec.const 2) (Primrec.list_length.comp Primrec.snd)).decide
    have hadj : Primrec fun x : List PlanarBox × List (ℕ × ℕ) =>
        (List.range (x.2.length - 1)).all fun i =>
          match x.2[i]?, x.2[i + 1]? with
          | some a, some b => gridAdj a b
          | _, _ => false := by
      refine Primrec.list_all
        (Primrec.list_range.comp (Primrec.pred.comp (Primrec.list_length.comp Primrec.snd))) ?_
      have ha : Primrec fun y : (List PlanarBox × List (ℕ × ℕ)) × ℕ => y.1.2[y.2]? :=
        Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
      have hb : Primrec fun y : (List PlanarBox × List (ℕ × ℕ)) × ℕ => y.1.2[y.2 + 1]? :=
        Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) (Primrec.succ.comp Primrec.snd)
      have hbody := Primrec.option_casesOn ha (Primrec.const false)
        (Primrec.option_casesOn (hb.comp Primrec.fst) (Primrec.const false)
          (hgridAdj.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂
      exact hbody.to₂.of_eq fun x i => by cases h2 : x.2[i + 1]? <;> cases x.2[i]? <;> simp [h2]
    have hpts : Primrec fun x : List PlanarBox × List (ℕ × ℕ) =>
        x.2.all fun pt => x.1.all fun box => !box.containsBlocked pt := by
      refine Primrec.list_all Primrec.snd ?_
      have hbxList : Primrec fun y : (List PlanarBox × List (ℕ × ℕ)) × (ℕ × ℕ) => y.1.1 :=
        Primrec.fst.comp Primrec.fst
      have hall := Primrec.list_all hbxList
        (Primrec.cond (hblocked.comp Primrec.snd (Primrec.snd.comp Primrec.fst))
          (Primrec.const false) (Primrec.const true)).to₂
      exact hall.to₂.of_eq fun x pt => by simp
    have bool_helper (a b c : Bool) :
        (bif a then bif b then c else false else false) = ((a && b) && c) := by
      cases a <;> cases b <;> rfl
    exact ((Primrec.cond hlen (Primrec.cond hadj hpts (Primrec.const false))
      (Primrec.const false))).to₂.of_eq fun _ _ => bool_helper _ _ _
  have hwireInt : Primrec wireInterior :=
    (Primrec.list_take.comp (Primrec.pred.comp (Primrec.pred.comp Primrec.list_length))
      (Primrec.list_drop.comp (Primrec.const 1) Primrec.id)).of_eq fun _ => rfl
  have hnoCross : Primrec₂ fun (w w' : List (ℕ × ℕ)) =>
      (wireInterior w).all (fun p => !(w'.any fun q => decide (p = q))) &&
      (wireInterior w').all (fun p => !(w.any fun q => decide (p = q))) := by
    have oneDir : Primrec₂ fun (u v : List (ℕ × ℕ)) =>
        (wireInterior u).all (fun p => !(v.any fun q => decide (p = q))) := by
      have hany : Primrec fun y : (List (ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ) =>
          y.1.2.any fun q => decide (y.2 = q) := by
        refine Primrec.list_any (Primrec.snd.comp Primrec.fst) ?_
        exact (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).decide.to₂
      have hall := Primrec.list_all (hwireInt.comp Primrec.fst)
        (Primrec.cond hany (Primrec.const false) (Primrec.const true)).to₂
      exact hall.to₂.of_eq fun u v => by
        dsimp
        congr 1
        funext p
        cases v.any fun q => decide (p = q) <;> rfl
    exact (Primrec.cond (oneDir.comp Primrec.fst Primrec.snd)
      (oneDir.comp Primrec.snd Primrec.fst) (Primrec.const false)).to₂.of_eq fun u v => by
      cases ((wireInterior u).all fun p => !(v.any fun q => decide (p = q))) <;> rfl
  have hallWirePairs : Primrec allWirePairs := by
    have htl : Primrec fun x : List (List (ℕ × ℕ)) × List (ℕ × ℕ) ×
        List (List (ℕ × ℕ)) × Bool => x.2.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have hstep := Primrec.list_all htl
      (hnoCross.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd).to₂
    have hcons : Primrec fun x : List (List (ℕ × ℕ)) × List (ℕ × ℕ) ×
        List (List (ℕ × ℕ)) × Bool =>
        (x.2.2.1.all fun w' =>
          (wireInterior x.2.1).all (fun p => !(w'.any fun q => decide (p = q))) &&
          (wireInterior w').all (fun p => !(x.2.1.any fun q => decide (p = q)))) && x.2.2.2 :=
      (Primrec.cond hstep (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.const false)).of_eq fun x => by
        cases (x.2.2.1.all fun w' =>
          (wireInterior x.2.1).all (fun p => !(w'.any fun q => decide (p = q))) &&
          (wireInterior w').all (fun p => !(x.2.1.any fun q => decide (p = q)))) <;> rfl
    refine (Primrec.list_rec Primrec.id (Primrec.const true) hcons.to₂).of_eq fun l => by
      induction l with
      | nil => rfl
      | cons w ws ih =>
        change ((ws.all fun w' =>
            (wireInterior w).all (fun p => !(w'.any fun q => decide (p = q))) &&
            (wireInterior w').all (fun p => !(w.any fun q => decide (p = q)))) &&
          List.rec true (fun hd tl r =>
            (tl.all fun w' =>
              (wireInterior hd).all (fun p => !(w'.any fun q => decide (p = q))) &&
              (wireInterior w').all (fun p => !(hd.any fun q => decide (p = q)))) && r) ws) =
          allWirePairs (w :: ws)
        rw [allWirePairs_cons]
        exact congrArg (_ && ·) ih
  have hstartFree : Primrec fun L : PlanarLayout =>
      L.boxes.all fun box => !box.containsBlocked L.startPt := by
    refine Primrec.list_all hboxes ?_
    exact (Primrec.cond (hblocked.comp Primrec.snd (hstartPt.comp Primrec.fst))
      (Primrec.const false) (Primrec.const true)).to₂.of_eq fun _ _ => by simp
  have hgoalFree : Primrec fun L : PlanarLayout =>
      L.boxes.all fun box => !box.containsBlocked L.goalPt := by
    refine Primrec.list_all hboxes ?_
    exact (Primrec.cond (hblocked.comp Primrec.snd (hgoalPt.comp Primrec.fst))
      (Primrec.const false) (Primrec.const true)).to₂.of_eq fun _ _ => by simp
  have hwiresOk : Primrec fun L : PlanarLayout => L.wires.all (validWire L.boxes) :=
    Primrec.list_all hwires (hvalidWire.comp (hboxes.comp Primrec.fst) Primrec.snd).to₂
  have hb := hallBoxPairs.comp hboxes
  have hw := hallWirePairs.comp hwires
  have andBool : Primrec₂ fun (a b : Bool) => a && b :=
    (Primrec.cond Primrec.fst Primrec.snd (Primrec.const false)).to₂.of_eq fun a b => by
      cases a <;> rfl
  exact (andBool.comp (andBool.comp (andBool.comp (andBool.comp hb hwiresOk) hw) hstartFree)
    hgoalFree).of_eq fun _ => rfl

/-- Planar reachability for `Inc-DecNZ-PZ` gadgets is recursively enumerable (`REPred`). -/
theorem planarIncDecNZPZReach_rePred : REPred PlanarIncDecNZPZReach := by
  have hg : Primrec fun x : ℕ × IncDecNZPZLoc × IncDecNZPZLoc × ℕ =>
      incDecNZPZBool x.1 x.2.1 x.2.2.1 x.2.2.2 := by
    refine (primrec_fin_bool2 incDecNZPZLocEquiv (Primrec.of_equiv (e := incDecNZPZLocEquiv))
      (fun a b q r => incDecNZPZBool q a b r) ?_).of_eq fun _ => rfl
    intro a b
    cases a <;> cases b <;> simp only [incDecNZPZBool_eq]
    all_goals try exact Primrec.const false
    · exact ((Primrec.eq.comp Primrec.snd
        (Primrec.succ.comp Primrec.fst)).decide).of_eq fun _ => rfl
    · exact (((Primrec.nat_lt.comp (Primrec.const 0) Primrec.fst).and
        (Primrec.eq.comp (Primrec.succ.comp Primrec.snd) Primrec.fst)).decide).of_eq fun _ => rfl
    · exact (((Primrec.eq.comp Primrec.fst (Primrec.const 0)).and
        (Primrec.eq.comp Primrec.snd (Primrec.const 0))).decide).of_eq fun _ => rfl
  have htrace := primrec_validTraceBool_aux incDecNZPZLocEquiv
    (Primrec.of_equiv (e := incDecNZPZLocEquiv))
    (Primrec.of_equiv (e := gadgetInstEquiv incDecNZPZLocEquiv)) incDecNZPZBool hg
  have hcheck : Primrec fun q : PlanarLayout × List (GadgetTraceStep ℕ IncDecNZPZLoc) =>
      q.1.isValid && validTraceBool incDecNZPZBool q.1.toReachProblem q.2 := by
    have hand : Primrec₂ fun (a b : Bool) => a && b :=
      (Primrec.cond Primrec.fst Primrec.snd (Primrec.const false)).to₂.of_eq fun a b => by
        cases a <;> rfl
    exact hand.comp (primrec_planar_isValid.comp Primrec.fst)
      (htrace.comp (Primrec.pair (primrec_planar_toReachProblem.comp Primrec.fst) Primrec.snd))
  refine (ComputablePred.rePred_exists
    (p := fun L tr => (L.isValid && validTraceBool incDecNZPZBool L.toReachProblem tr) = true)
    ?_).of_eq fun L => ?_
  · exact ComputablePred.computable_iff.2 ⟨_, hcheck.to_comp, rfl⟩
  · simp only [Bool.and_eq_true, PlanarIncDecNZPZReach_eq,
      ← validTraceBool_iff_reaches incDecNZPZ incDecNZPZBool incDecNZPZBool_iff L.toReachProblem]
    exact ⟨fun ⟨h1, tr, h2⟩ => ⟨tr, h1, h2⟩, fun ⟨tr, h1, h2⟩ => ⟨h1, tr, h2⟩⟩

end REPredProofs

section PlanarTheorem

private def xoverOrientEquiv : XoverOrient ≃ Fin 4 where
  toFun
    | .we_ns => 0
    | .ns_ew => 1
    | .ew_sn => 2
    | .sn_we => 3
  invFun i := match i.1 with
    | 0 => .we_ns
    | 1 => .ns_ew
    | 2 => .ew_sn
    | _ => .sn_we
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def wireCellKindEquiv : WireCellKind ≃ Fin 8 where
  toFun
    | .horizWE => 0
    | .horizEW => 1
    | .topCapLeft => 2
    | .botCapLeft => 3
    | .topCapRight => 4
    | .botCapRight => 5
    | .tapTop => 6
    | .tapBot => 7
  invFun i := match i.1 with
    | 0 => .horizWE
    | 1 => .horizEW
    | 2 => .topCapLeft
    | 3 => .botCapLeft
    | 4 => .topCapRight
    | 5 => .botCapRight
    | 6 => .tapTop
    | _ => .tapBot
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

private instance instPrimcodableXoverOrient : Primcodable XoverOrient :=
  Primcodable.ofEquiv _ xoverOrientEquiv

private instance instPrimcodableWireCellKind : Primcodable WireCellKind :=
  Primcodable.ofEquiv _ wireCellKindEquiv

private theorem primrec_rpSys : Primrec (ReachProblem.system : ReachProblem ℕ IncDecNZPZLoc → _) :=
  Primrec.fst.comp (Primrec.of_equiv (e := reachProblemEquiv))

private theorem primrec_rpStart : Primrec (ReachProblem.start : ReachProblem ℕ IncDecNZPZLoc → _) :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := reachProblemEquiv)))

private theorem primrec_rpGoal : Primrec (ReachProblem.goal : ReachProblem ℕ IncDecNZPZLoc → _) :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := reachProblemEquiv)))

private theorem primrec_sysGads :
    Primrec (System.gadgets : System ℕ IncDecNZPZLoc → _) :=
  Primrec.fst.comp (Primrec.of_equiv (e := systemEquiv))

private theorem primrec_sysEdges :
    Primrec (System.edges : System ℕ IncDecNZPZLoc → _) :=
  Primrec.snd.comp (Primrec.of_equiv (e := systemEquiv))

private theorem primrec_gadInit :
    Primrec (GadgetInst.init : GadgetInst ℕ IncDecNZPZLoc → _) :=
  Primrec.fst.comp (Primrec.of_equiv (e := gadgetInstEquiv incDecNZPZLocEquiv))

private theorem primrec_gadPort :
    Primrec₂ fun (g : GadgetInst ℕ IncDecNZPZLoc) (l : IncDecNZPZLoc) => g.port l :=
  (Primrec.fin_app.comp
    ((Primrec.snd.comp (Primrec.of_equiv (e := gadgetInstEquiv incDecNZPZLocEquiv))).comp
      Primrec.fst)
    ((Primrec.of_equiv (e := incDecNZPZLocEquiv)).comp Primrec.snd)).to₂.of_eq fun g l => by
      simp [gadgetInstEquiv_apply]

private theorem primrec_shiftBox :
    Primrec fun x : (ℕ × ℕ) × PlanarBox => shiftBox x.1.1 x.1.2 x.2 := by
  have hbx : Primrec PlanarBox.x := Primrec.fst.comp (Primrec.of_equiv (e := planarBoxEquiv))
  have hby : Primrec PlanarBox.y :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := planarBoxEquiv)))
  have hbinit : Primrec PlanarBox.init :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := planarBoxEquiv)))
  have hmkBox : Primrec fun t : ℕ × ℕ × ℕ => (⟨t.1, t.2.1, t.2.2⟩ : PlanarBox) :=
    Primrec.of_equiv_symm (e := planarBoxEquiv)
  exact (hmkBox.comp (Primrec.pair
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (hbx.comp Primrec.snd))
    (Primrec.pair (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) (hby.comp Primrec.snd))
      (hbinit.comp Primrec.snd)))).of_eq fun _ => rfl

private theorem primrec_shiftWire :
    Primrec₂ fun (d : ℕ × ℕ) (w : List (ℕ × ℕ)) => shiftWire d.1 d.2 w := by
  refine Primrec.list_map Primrec.snd ?_
  exact (Primrec.pair
    (Primrec.nat_add.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.fst.comp Primrec.snd))
    (Primrec.nat_add.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.snd))).to₂.of_eq fun _ _ => rfl

private theorem primrec_portOfIdx : Primrec portOfIdx := by
  have f4 := Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 4))
    (Primrec.const IncDecNZPZLoc.decNZOut) (Primrec.const IncDecNZPZLoc.pzOut)
  have f3 := Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 3))
    (Primrec.const IncDecNZPZLoc.decNZIn) f4
  have f2 := Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 2))
    (Primrec.const IncDecNZPZLoc.pzIn) f3
  have f1 := Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 1))
    (Primrec.const IncDecNZPZLoc.incOut) f2
  have f0 := Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0))
    (Primrec.const IncDecNZPZLoc.incIn) f1
  refine f0.of_eq fun n => ?_
  rcases n with _ | _ | _ | _ | _ | _ <;> rfl

private theorem primrec_idxIsDown : Primrec idxIsDown := by
  have p : PrimrecPred fun n : ℕ => n = 0 ∨ n = 2 ∨ n = 3 :=
    (Primrec.eq.comp Primrec.id (Primrec.const 0)).or
      ((Primrec.eq.comp Primrec.id (Primrec.const 2)).or
        (Primrec.eq.comp Primrec.id (Primrec.const 3)))
  refine p.decide.of_eq fun n => ?_
  rcases n with _ | _ | _ | _ | _ <;> rfl

private theorem primrec_planarColsMax : Primrec planarColsMax :=
  (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.const 6)
      (Primrec.list_length.comp (primrec_sysGads.comp primrec_rpSys))))
    (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.list_length.comp (primrec_sysEdges.comp primrec_rpSys)))).of_eq fun _ => rfl

private theorem primrec_maxVertexBound : Primrec maxVertexBound := by
  have hgp : Primrec gadgetMaxPort := by
    have p0 := primrec_gadPort.comp Primrec.id (Primrec.const IncDecNZPZLoc.incIn)
    have p1 := primrec_gadPort.comp Primrec.id (Primrec.const IncDecNZPZLoc.incOut)
    have p2 := primrec_gadPort.comp Primrec.id (Primrec.const IncDecNZPZLoc.pzIn)
    have p3 := primrec_gadPort.comp Primrec.id (Primrec.const IncDecNZPZLoc.pzOut)
    have p4 := primrec_gadPort.comp Primrec.id (Primrec.const IncDecNZPZLoc.decNZIn)
    have p5 := primrec_gadPort.comp Primrec.id (Primrec.const IncDecNZPZLoc.decNZOut)
    exact (Primrec.nat_max.comp p0 (Primrec.nat_max.comp p1 (Primrec.nat_max.comp p2
      (Primrec.nat_max.comp p3 (Primrec.nat_max.comp p4 p5))))).of_eq fun _ => rfl
  have hgMax : Primrec fun p : ReachProblem ℕ IncDecNZPZLoc =>
      p.system.gadgets.foldl (fun acc g => max acc (gadgetMaxPort g)) 0 :=
    Primrec.list_foldl (primrec_sysGads.comp primrec_rpSys) (Primrec.const 0)
      (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
        (hgp.comp (Primrec.snd.comp Primrec.snd))).to₂
  have heMax : Primrec fun p : ReachProblem ℕ IncDecNZPZLoc =>
      p.system.edges.foldl (fun acc e => max acc (max e.1 e.2)) 0 :=
    Primrec.list_foldl (primrec_sysEdges.comp primrec_rpSys) (Primrec.const 0)
      (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.nat_max.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).to₂
  exact (Primrec.nat_add.comp (Primrec.const 1)
    (Primrec.nat_max.comp primrec_rpStart (Primrec.nat_max.comp primrec_rpGoal
      (Primrec.nat_max.comp hgMax heMax)))).of_eq fun _ => rfl

private theorem primrec_gridGadInRange :
    PrimrecPred fun x : ReachProblem ℕ IncDecNZPZLoc × ℕ × ℕ =>
      1 ≤ x.2.1 ∧ x.2.1 ≤ 6 * x.1.system.gadgets.length :=
  (Primrec.nat_le.comp (Primrec.const 1) (Primrec.fst.comp Primrec.snd)).and
    (Primrec.nat_le.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.nat_mul.comp (Primrec.const 6)
        ((Primrec.list_length.comp (primrec_sysGads.comp primrec_rpSys)).comp Primrec.fst)))

private theorem primrec_gridEdgeInRange :
    PrimrecPred fun x : ReachProblem ℕ IncDecNZPZLoc × ℕ × ℕ =>
      6 * x.1.system.gadgets.length + 1 ≤ x.2.1 ∧
        x.2.1 ≤ 6 * x.1.system.gadgets.length + 2 * x.1.system.edges.length :=
  let hK' := (Primrec.list_length.comp (primrec_sysGads.comp primrec_rpSys)).comp
    (Primrec.fst : Primrec fun x : ReachProblem ℕ IncDecNZPZLoc × ℕ × ℕ => x.1)
  let hE' := (Primrec.list_length.comp (primrec_sysEdges.comp primrec_rpSys)).comp
    (Primrec.fst : Primrec fun x : ReachProblem ℕ IncDecNZPZLoc × ℕ × ℕ => x.1)
  (Primrec.nat_le.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 6) hK')
    (Primrec.const 1)) (Primrec.fst.comp Primrec.snd)).and
    (Primrec.nat_le.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 6) hK')
        (Primrec.nat_mul.comp (Primrec.const 2) hE')))

private theorem primrec_gridGadPort :
    Primrec fun x : ReachProblem ℕ IncDecNZPZLoc × ℕ × ℕ =>
      (x.1.system.gadgets[(x.2.1 - 1) / 6]?.getD ⟨0, fun _ => 0⟩).port
        (portOfIdx ((x.2.1 - 1) % 6)) := by
  have hc : Primrec fun x : ReachProblem ℕ IncDecNZPZLoc × ℕ × ℕ => x.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hk := Primrec.nat_div.comp (Primrec.pred.comp hc) (Primrec.const 6)
  have hpIdx := Primrec.nat_mod.comp (Primrec.pred.comp hc) (Primrec.const 6)
  have hg := Primrec.option_getD.comp
    (Primrec.list_getElem?.comp (primrec_sysGads.comp (primrec_rpSys.comp Primrec.fst)) hk)
    (Primrec.const (⟨0, fun _ => 0⟩ : GadgetInst ℕ IncDecNZPZLoc))
  exact (primrec_gadPort.comp hg (primrec_portOfIdx.comp hpIdx)).of_eq fun ⟨p, c, r⟩ => by
    simp [Nat.pred_eq_sub_one]

private theorem primrec_gridEdgeIdx :
    Primrec fun x : ReachProblem ℕ IncDecNZPZLoc × ℕ × ℕ =>
      x.2.1 - (1 + 6 * x.1.system.gadgets.length) :=
  Primrec.nat_sub.comp (Primrec.fst.comp Primrec.snd)
    (Primrec.nat_add.comp (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.const 6)
        ((Primrec.list_length.comp (primrec_sysGads.comp primrec_rpSys)).comp Primrec.fst)))

private theorem primrec_gridEdgePair :
    Primrec fun x : ReachProblem ℕ IncDecNZPZLoc × ℕ × ℕ =>
      x.1.system.edges[(x.2.1 - (1 + 6 * x.1.system.gadgets.length)) / 2]?.getD (0, 0) :=
  Primrec.option_getD.comp
    (Primrec.list_getElem?.comp (primrec_sysEdges.comp (primrec_rpSys.comp Primrec.fst))
      (Primrec.nat_div.comp primrec_gridEdgeIdx (Primrec.const 2)))
    (Primrec.const (0, 0))

private theorem primrec_xoverOrientOpt :
    Primrec fun x : ReachProblem ℕ IncDecNZPZLoc × ℕ × ℕ => xoverOrientOpt x.1 x.2.1 x.2.2 := by
  have hc : Primrec fun x : ReachProblem ℕ IncDecNZPZLoc × ℕ × ℕ => x.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hr : Primrec fun x : ReachProblem ℕ IncDecNZPZLoc × ℕ × ℕ => x.2.2 :=
    Primrec.snd.comp Primrec.snd
  have hv := Primrec.nat_div.comp (Primrec.nat_sub.comp hr (Primrec.const 1)) (Primrec.const 2)
  have hisTop := Primrec.eq.decide.comp
    (Primrec.nat_mod.comp (Primrec.nat_sub.comp hr (Primrec.const 1)) (Primrec.const 2))
    (Primrec.const 1)
  have hisTopEq := Primrec.eq.comp hisTop (Primrec.const true)
  have o1 := Primrec.option_some.comp (Primrec.ite hisTopEq
    (Primrec.const XoverOrient.we_ns) (Primrec.const XoverOrient.ns_ew))
  have o2 := Primrec.option_some.comp (Primrec.ite hisTopEq
    (Primrec.const XoverOrient.sn_we) (Primrec.const XoverOrient.ew_sn))
  have hdn := Primrec.eq.comp
    (primrec_idxIsDown.comp
      (Primrec.nat_mod.comp (Primrec.nat_sub.comp hc (Primrec.const 1)) (Primrec.const 6)))
    (Primrec.const true)
  have hbrGad := Primrec.ite (Primrec.nat_lt.comp hv primrec_gridGadPort)
    (Primrec.ite hdn o1 o2) (Primrec.const none)
  have hlo := Primrec.nat_min.comp (Primrec.fst.comp primrec_gridEdgePair)
    (Primrec.snd.comp primrec_gridEdgePair)
  have hhi := Primrec.nat_max.comp (Primrec.fst.comp primrec_gridEdgePair)
    (Primrec.snd.comp primrec_gridEdgePair)
  have hbrEdge := Primrec.ite ((Primrec.nat_lt.comp hlo hv).and (Primrec.nat_lt.comp hv hhi))
    (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp primrec_gridEdgeIdx (Primrec.const 2))
      (Primrec.const 0)) o1 o2)
    (Primrec.const none)
  exact (Primrec.ite (Primrec.eq.comp hr (Primrec.const 0)) (Primrec.const none)
    (Primrec.ite primrec_gridGadInRange hbrGad
      (Primrec.ite primrec_gridEdgeInRange hbrEdge (Primrec.const none)))).of_eq
      fun _ => rfl

private theorem primrec_wireCellOpt :
    Primrec fun x : ReachProblem ℕ IncDecNZPZLoc × ℕ × ℕ => wireCellOpt x.1 x.2.1 x.2.2 := by
  have hp : Primrec fun x : ReachProblem ℕ IncDecNZPZLoc × ℕ × ℕ => x.1 := Primrec.fst
  have hc : Primrec fun x : ReachProblem ℕ IncDecNZPZLoc × ℕ × ℕ => x.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hr : Primrec fun x : ReachProblem ℕ IncDecNZPZLoc × ℕ × ℕ => x.2.2 :=
    Primrec.snd.comp Primrec.snd
  have hv := Primrec.nat_div.comp (Primrec.pred.comp hr) (Primrec.const 2)
  have hisTop := Primrec.eq.decide.comp (Primrec.nat_mod.comp (Primrec.pred.comp hr)
    (Primrec.const 2)) (Primrec.const 1)
  have hisTopEq := Primrec.eq.comp hisTop (Primrec.const true)
  have hC' := primrec_planarColsMax.comp hp
  have hhor := Primrec.option_some.comp (Primrec.ite hisTopEq
    (Primrec.const WireCellKind.horizWE) (Primrec.const WireCellKind.horizEW))
  have hcL := Primrec.option_some.comp (Primrec.ite hisTopEq
    (Primrec.const WireCellKind.topCapLeft) (Primrec.const WireCellKind.botCapLeft))
  have hcR := Primrec.option_some.comp (Primrec.ite hisTopEq
    (Primrec.const WireCellKind.topCapRight) (Primrec.const WireCellKind.botCapRight))
  have hbrGad := Primrec.ite (Primrec.nat_lt.comp hv primrec_gridGadPort) (Primrec.const none)
    (Primrec.ite ((Primrec.eq.comp hv primrec_gridGadPort).and
      (Primrec.eq.comp hisTop (Primrec.const false)))
      (Primrec.const (some WireCellKind.tapBot)) hhor)
  have hlo := Primrec.nat_min.comp (Primrec.fst.comp primrec_gridEdgePair)
    (Primrec.snd.comp primrec_gridEdgePair)
  have hhi := Primrec.nat_max.comp (Primrec.fst.comp primrec_gridEdgePair)
    (Primrec.snd.comp primrec_gridEdgePair)
  have hbrEdge := Primrec.ite (Primrec.nat_lt.comp hlo hhi)
    (Primrec.ite ((Primrec.eq.comp hv hlo).and (Primrec.eq.comp hisTop (Primrec.const true)))
      (Primrec.const (some WireCellKind.tapTop))
      (Primrec.ite ((Primrec.eq.comp hv hhi).and (Primrec.eq.comp (Primrec.not.comp hisTop)
        (Primrec.const true)))
        (Primrec.const (some WireCellKind.tapBot))
        (Primrec.ite ((Primrec.nat_lt.comp hlo hv).and (Primrec.nat_lt.comp hv hhi))
          (Primrec.const none) hhor)))
    hhor
  exact (Primrec.ite (Primrec.eq.comp hr (Primrec.const 0)) (Primrec.const none)
    (Primrec.ite (Primrec.eq.comp hc (Primrec.const 0)) hcL
      (Primrec.ite (Primrec.eq.comp hc hC') hcR
        (Primrec.ite primrec_gridGadInRange hbrGad
          (Primrec.ite primrec_gridEdgeInRange hbrEdge (Primrec.const none)))))).of_eq
      fun ⟨p, c, r⟩ => by
        by_cases h2 : (r - 1) % 2 = 1 <;>
          simp [wireCellOpt_eq, planarColsMax_eq, Nat.pred_eq_sub_one, h2]

private theorem primrec_hasVertBridge :
    Primrec fun x : ReachProblem ℕ IncDecNZPZLoc × ℕ × ℕ => hasVertBridge x.1 x.2.1 x.2.2 := by
  have hp : Primrec fun x : ReachProblem ℕ IncDecNZPZLoc × ℕ × ℕ => x.1 := Primrec.fst
  have hc : Primrec fun x : ReachProblem ℕ IncDecNZPZLoc × ℕ × ℕ => x.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hr : Primrec fun x : ReachProblem ℕ IncDecNZPZLoc × ℕ × ℕ => x.2.2 :=
    Primrec.snd.comp Primrec.snd
  have hC' := primrec_planarColsMax.comp hp
  have hc0C : PrimrecPred fun x : ReachProblem ℕ IncDecNZPZLoc × ℕ × ℕ =>
      x.2.1 = 0 ∨ x.2.1 = planarColsMax x.1 :=
    (Primrec.eq.comp hc (Primrec.const 0)).or (Primrec.eq.comp hc hC')
  have hlo := Primrec.nat_min.comp (Primrec.fst.comp primrec_gridEdgePair)
    (Primrec.snd.comp primrec_gridEdgePair)
  have hhi := Primrec.nat_max.comp (Primrec.fst.comp primrec_gridEdgePair)
    (Primrec.snd.comp primrec_gridEdgePair)
  have b0 := (Primrec.eq.comp (Primrec.nat_mod.comp hr (Primrec.const 2)) (Primrec.const 1)).decide
  have b1 := (Primrec.nat_le.comp hr (Primrec.nat_mul.comp (Primrec.const 2)
    primrec_gridGadPort)).decide
  have b2 := ((Primrec.nat_lt.comp hlo hhi).and
    ((Primrec.nat_le.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hlo)
      (Primrec.const 2)) hr).and
    (Primrec.nat_le.comp hr (Primrec.nat_mul.comp (Primrec.const 2) hhi)))).decide
  exact (Primrec.ite hc0C b0 (Primrec.ite primrec_gridGadInRange b1
    (Primrec.ite primrec_gridEdgeInRange b2 (Primrec.const false)))).of_eq fun ⟨p, c, r⟩ => rfl

private theorem primrec_xoverLocalWires : Primrec xoverLocalWires := by
  have hfin : Primrec fun i : Fin 4 => xoverLocalWires (xoverOrientEquiv.symm i) :=
    (Primrec.fin_curry₁.2 fun i =>
      Primrec.const (xoverLocalWires (xoverOrientEquiv.symm i))).comp
      Primrec.id (Primrec.const ())
  exact (hfin.comp (Primrec.of_equiv (e := xoverOrientEquiv))).of_eq fun o => by simp

private theorem primrec_wireCellLocalWires : Primrec wireCellLocalWires := by
  have hfin : Primrec fun i : Fin 8 => wireCellLocalWires (wireCellKindEquiv.symm i) :=
    (Primrec.fin_curry₁.2 fun i =>
      Primrec.const (wireCellLocalWires (wireCellKindEquiv.symm i))).comp
      Primrec.id (Primrec.const ())
  exact (hfin.comp (Primrec.of_equiv (e := wireCellKindEquiv))).of_eq fun wk => by simp

private theorem primrec_cellWiresAux :
    Primrec fun t : (ℕ × ℕ) × Option XoverOrient × Option WireCellKind =>
      match t.2.1 with
      | some o => (xoverLocalWires o).map (shiftWire t.1.1 t.1.2)
      | none =>
        match t.2.2 with
        | some wk => (wireCellLocalWires wk).map (shiftWire t.1.1 t.1.2)
        | none => [] := by
  have hmapW :
      Primrec₂ fun (t : (ℕ × ℕ) × Option XoverOrient × Option WireCellKind)
          (wk : WireCellKind) =>
        (wireCellLocalWires wk).map (shiftWire t.1.1 t.1.2) :=
    Primrec.list_map (primrec_wireCellLocalWires.comp Primrec.snd)
      (primrec_shiftWire.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        Primrec.snd).to₂
  have hnone := Primrec.option_casesOn (Primrec.snd.comp Primrec.snd)
    (Primrec.const ([] : List (List (ℕ × ℕ)))) hmapW
  have hmapX :
      Primrec₂ fun (t : (ℕ × ℕ) × Option XoverOrient × Option WireCellKind)
          (o : XoverOrient) =>
        (xoverLocalWires o).map (shiftWire t.1.1 t.1.2) :=
    Primrec.list_map (primrec_xoverLocalWires.comp Primrec.snd)
      (primrec_shiftWire.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        Primrec.snd).to₂
  refine (Primrec.option_casesOn (Primrec.fst.comp Primrec.snd) hnone hmapX).of_eq ?_
  rintro ⟨⟨dx, dy⟩, xo, wk⟩
  cases xo <;> cases wk <;> rfl

private theorem primrec_cellWiresAt :
    Primrec fun x : ReachProblem ℕ IncDecNZPZLoc × ℕ × ℕ => cellWiresAt x.1 x.2.1 x.2.2 := by
  have hdx : Primrec fun x : ReachProblem ℕ IncDecNZPZLoc × ℕ × ℕ => cellSize * x.2.1 :=
    Primrec.nat_mul.comp (Primrec.const cellSize) (Primrec.fst.comp Primrec.snd)
  have hdy : Primrec fun x : ReachProblem ℕ IncDecNZPZLoc × ℕ × ℕ => cellSize * x.2.2 :=
    Primrec.nat_mul.comp (Primrec.const cellSize) (Primrec.snd.comp Primrec.snd)
  exact (primrec_cellWiresAux.comp (Primrec.pair (Primrec.pair hdx hdy)
    (Primrec.pair primrec_xoverOrientOpt primrec_wireCellOpt))).of_eq fun _ => rfl

private theorem primrec_compileToPlanar_boxes :
    Primrec fun p : ReachProblem ℕ IncDecNZPZLoc => (compileToPlanar p).boxes := by
  have hK : Primrec fun p : ReachProblem ℕ IncDecNZPZLoc => p.system.gadgets.length :=
    Primrec.list_length.comp (primrec_sysGads.comp primrec_rpSys)
  have hgBoxes : Primrec fun p : ReachProblem ℕ IncDecNZPZLoc =>
      (List.range p.system.gadgets.length).map fun k =>
        shiftBox (cellSize * (1 + 6 * k)) 0
          (gadLocalBox (p.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).init) := by
    refine Primrec.list_map (Primrec.list_range.comp hK) ?_
    have hg : Primrec fun x : ReachProblem ℕ IncDecNZPZLoc × ℕ =>
        x.1.system.gadgets[x.2]?.getD ⟨0, fun _ => 0⟩ :=
      Primrec.option_getD.comp
        (Primrec.list_getElem?.comp (primrec_sysGads.comp (primrec_rpSys.comp Primrec.fst))
          Primrec.snd)
        (Primrec.const (⟨0, fun _ => 0⟩ : GadgetInst ℕ IncDecNZPZLoc))
    have hdx : Primrec fun x : ReachProblem ℕ IncDecNZPZLoc × ℕ => cellSize * (1 + 6 * x.2) :=
      Primrec.nat_mul.comp (Primrec.const cellSize)
        (Primrec.nat_add.comp (Primrec.const 1)
          (Primrec.nat_mul.comp (Primrec.const 6) Primrec.snd))
    have hlb : Primrec fun x : ReachProblem ℕ IncDecNZPZLoc × ℕ =>
        gadLocalBox (x.1.system.gadgets[x.2]?.getD ⟨0, fun _ => 0⟩).init :=
      (Primrec.of_equiv_symm (e := planarBoxEquiv)).comp
        (Primrec.pair (Primrec.const 100)
          (Primrec.pair (Primrec.const 15) (primrec_gadInit.comp hg)))
    exact (primrec_shiftBox.comp (Primrec.pair (Primrec.pair hdx (Primrec.const 0)) hlb)).to₂
  have hxBoxes : Primrec fun p : ReachProblem ℕ IncDecNZPZLoc =>
      (List.range (planarColsMax p + 1)).flatMap fun c =>
        (List.range (2 * maxVertexBound p + 1)).flatMap fun r => xoverBoxesAt p c r := by
    have hxInner : Primrec₂ fun (pc : ReachProblem ℕ IncDecNZPZLoc × ℕ) (r : ℕ) =>
        xoverBoxesAt pc.1 pc.2 r := by
      have hxo := primrec_xoverOrientOpt.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))
      have hdx : Primrec fun x : (ReachProblem ℕ IncDecNZPZLoc × ℕ) × ℕ => cellSize * x.1.2 :=
        Primrec.nat_mul.comp (Primrec.const cellSize) (Primrec.snd.comp Primrec.fst)
      have hdy : Primrec fun x : (ReachProblem ℕ IncDecNZPZLoc × ℕ) × ℕ => cellSize * x.2 :=
        Primrec.nat_mul.comp (Primrec.const cellSize) Primrec.snd
      have hshifted := Primrec.list_map (Primrec.const xoverLocalBoxes)
        (primrec_shiftBox.comp (Primrec.pair (Primrec.pair (hdx.comp Primrec.fst)
          (hdy.comp Primrec.fst)) Primrec.snd)).to₂
      exact (Primrec.option_casesOn hxo (Primrec.const ([] : List PlanarBox))
        (hshifted.comp Primrec.fst).to₂).to₂.of_eq fun pc r => by
          simp only [xoverBoxesAt_eq]; cases xoverOrientOpt pc.1 pc.2 r <;> rfl
    refine Primrec.list_flatMap (Primrec.list_range.comp (Primrec.succ.comp primrec_planarColsMax))
      ?_
    exact (Primrec.list_flatMap
      (Primrec.list_range.comp (Primrec.succ.comp
        (Primrec.nat_mul.comp (Primrec.const 2) (primrec_maxVertexBound.comp Primrec.fst))))
      hxInner).to₂.of_eq fun _ _ => rfl
  exact (Primrec.list_append.comp hgBoxes hxBoxes).of_eq fun _ => rfl

private theorem primrec_compileToPlanar_wires :
    Primrec fun p : ReachProblem ℕ IncDecNZPZLoc => (compileToPlanar p).wires := by
  have hK : Primrec fun p : ReachProblem ℕ IncDecNZPZLoc => p.system.gadgets.length :=
    Primrec.list_length.comp (primrec_sysGads.comp primrec_rpSys)
  have hgWires : Primrec fun p : ReachProblem ℕ IncDecNZPZLoc =>
      (List.range p.system.gadgets.length).flatMap fun k =>
        gadLocalWires.map (shiftWire (cellSize * (1 + 6 * k)) 0) := by
    refine Primrec.list_flatMap (Primrec.list_range.comp hK) ?_
    have hdx : Primrec fun x : ReachProblem ℕ IncDecNZPZLoc × ℕ => cellSize * (1 + 6 * x.2) :=
      Primrec.nat_mul.comp (Primrec.const cellSize)
        (Primrec.nat_add.comp (Primrec.const 1)
          (Primrec.nat_mul.comp (Primrec.const 6) Primrec.snd))
    exact (Primrec.list_map (Primrec.const gadLocalWires)
      (primrec_shiftWire.comp (Primrec.pair (hdx.comp Primrec.fst) (Primrec.const 0))
        Primrec.snd).to₂).to₂
  have hcWires : Primrec fun p : ReachProblem ℕ IncDecNZPZLoc =>
      (List.range (planarColsMax p + 1)).flatMap fun c =>
        (List.range (2 * maxVertexBound p + 1)).flatMap fun r => cellWiresAt p c r := by
    have hcInner : Primrec₂ fun (pc : ReachProblem ℕ IncDecNZPZLoc × ℕ) (r : ℕ) =>
        cellWiresAt pc.1 pc.2 r :=
      (primrec_cellWiresAt.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))).to₂
    refine Primrec.list_flatMap (Primrec.list_range.comp (Primrec.succ.comp primrec_planarColsMax))
      ?_
    exact (Primrec.list_flatMap
      (Primrec.list_range.comp (Primrec.succ.comp
        (Primrec.nat_mul.comp (Primrec.const 2) (primrec_maxVertexBound.comp Primrec.fst))))
      hcInner).to₂.of_eq fun _ _ => rfl
  have hhBridges : Primrec fun p : ReachProblem ℕ IncDecNZPZLoc =>
      (List.range (2 * maxVertexBound p + 1)).flatMap fun r =>
        if r = 0 then []
        else (List.range (planarColsMax p)).map fun c =>
          [(cellSize * c + 39, cellSize * r + 20), (cellSize * (c + 1), cellSize * r + 20)] := by
    refine Primrec.list_flatMap
      (Primrec.list_range.comp (Primrec.succ.comp
        (Primrec.nat_mul.comp (Primrec.const 2) primrec_maxVertexBound)))
      ?_
    have hrow : Primrec fun x : ReachProblem ℕ IncDecNZPZLoc × ℕ =>
        (List.range (planarColsMax x.1)).map fun c =>
          [(cellSize * c + 39, cellSize * x.2 + 20),
            (cellSize * (c + 1), cellSize * x.2 + 20)] := by
      refine Primrec.list_map (Primrec.list_range.comp (primrec_planarColsMax.comp Primrec.fst)) ?_
      have hx1 : Primrec fun y : (ReachProblem ℕ IncDecNZPZLoc × ℕ) × ℕ => cellSize * y.2 + 39 :=
        Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const cellSize) Primrec.snd)
          (Primrec.const 39)
      have hx2 : Primrec fun y : (ReachProblem ℕ IncDecNZPZLoc × ℕ) × ℕ =>
          cellSize * (y.2 + 1) :=
        Primrec.nat_mul.comp (Primrec.const cellSize) (Primrec.succ.comp Primrec.snd)
      have hy : Primrec fun y : (ReachProblem ℕ IncDecNZPZLoc × ℕ) × ℕ =>
          cellSize * y.1.2 + 20 :=
        Primrec.nat_add.comp
          (Primrec.nat_mul.comp (Primrec.const cellSize) (Primrec.snd.comp Primrec.fst))
          (Primrec.const 20)
      exact (Primrec.list_cons.comp (Primrec.pair hx1 hy)
        (Primrec.list_cons.comp (Primrec.pair hx2 hy) (Primrec.const []))).to₂.of_eq
        fun _ _ => rfl
    exact (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0))
      (Primrec.const ([] : List (List (ℕ × ℕ)))) hrow).to₂
  have hvBridges : Primrec fun p : ReachProblem ℕ IncDecNZPZLoc =>
      (List.range (planarColsMax p + 1)).flatMap fun c =>
        ((List.range (2 * maxVertexBound p)).filter (hasVertBridge p c)).map fun r =>
          [(cellSize * c + 20, cellSize * r + 39), (cellSize * c + 20, cellSize * (r + 1))] := by
    refine Primrec.list_flatMap (Primrec.list_range.comp (Primrec.succ.comp primrec_planarColsMax))
      ?_
    have hfilt : Primrec fun pc : ReachProblem ℕ IncDecNZPZLoc × ℕ =>
        (List.range (2 * maxVertexBound pc.1)).filter (hasVertBridge pc.1 pc.2) := by
      have hfl : Primrec fun pc : ReachProblem ℕ IncDecNZPZLoc × ℕ =>
          (List.range (2 * maxVertexBound pc.1)).flatMap fun r =>
            if hasVertBridge pc.1 pc.2 r = true then [r] else [] := by
        refine Primrec.list_flatMap
          (Primrec.list_range.comp (Primrec.nat_mul.comp (Primrec.const 2)
            (primrec_maxVertexBound.comp Primrec.fst))) ?_
        have hcond := Primrec.eq.comp
          (primrec_hasVertBridge.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
            (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)))
          (Primrec.const true)
        exact (Primrec.ite hcond (Primrec.list_cons.comp Primrec.snd (Primrec.const []))
          (Primrec.const [])).to₂
      refine hfl.of_eq fun pc => ?_
      induction List.range (2 * maxVertexBound pc.1) with
      | nil => rfl
      | cons a l ih =>
        simp only [List.flatMap_cons, List.filter_cons]
        cases hasVertBridge pc.1 pc.2 a <;> simp [ih]
    have hvMap : Primrec₂ fun (pc : ReachProblem ℕ IncDecNZPZLoc × ℕ) (r : ℕ) =>
        [(cellSize * pc.2 + 20, cellSize * r + 39),
          (cellSize * pc.2 + 20, cellSize * (r + 1))] := by
      have hx : Primrec fun y : (ReachProblem ℕ IncDecNZPZLoc × ℕ) × ℕ =>
          cellSize * y.1.2 + 20 :=
        Primrec.nat_add.comp
          (Primrec.nat_mul.comp (Primrec.const cellSize) (Primrec.snd.comp Primrec.fst))
          (Primrec.const 20)
      have hy1 : Primrec fun y : (ReachProblem ℕ IncDecNZPZLoc × ℕ) × ℕ => cellSize * y.2 + 39 :=
        Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const cellSize) Primrec.snd)
          (Primrec.const 39)
      have hy2 : Primrec fun y : (ReachProblem ℕ IncDecNZPZLoc × ℕ) × ℕ =>
          cellSize * (y.2 + 1) :=
        Primrec.nat_mul.comp (Primrec.const cellSize) (Primrec.succ.comp Primrec.snd)
      exact (Primrec.list_cons.comp (Primrec.pair hx hy1)
        (Primrec.list_cons.comp (Primrec.pair hx hy2) (Primrec.const []))).to₂.of_eq
        fun _ _ => rfl
    exact (Primrec.list_map hfilt hvMap).to₂
  exact (Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
    hgWires hcWires) hhBridges) hvBridges).of_eq fun _ => rfl

theorem primrec_compileToPlanar : Primrec compileToPlanar := by
  have hstartPt : Primrec fun p : ReachProblem ℕ IncDecNZPZLoc => (compileToPlanar p).startPt :=
    Primrec.pair (Primrec.const 20)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const cellSize)
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) primrec_rpStart)
          (Primrec.const 1)))
        (Primrec.const 39))
  have hgoalPt : Primrec fun p : ReachProblem ℕ IncDecNZPZLoc => (compileToPlanar p).goalPt :=
    Primrec.pair (Primrec.const 20)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const cellSize)
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) primrec_rpGoal)
          (Primrec.const 1)))
        (Primrec.const 39))
  exact ((Primrec.of_equiv_symm (e := planarLayoutEquiv)).comp
    (Primrec.pair primrec_compileToPlanar_boxes
      (Primrec.pair primrec_compileToPlanar_wires (Primrec.pair hstartPt hgoalPt)))).of_eq
      fun _ => rfl

/-- `Inc-DecNZ-PZ` reachability many-one reduces to planar `Inc-DecNZ-PZ` reachability
(`REHard`). -/
theorem planarIncDecNZPZReach_reHard : REHard PlanarIncDecNZPZReach := by
  have hred : GadgetReach incDecNZPZ ≤₀ PlanarIncDecNZPZReach :=
    ⟨compileToPlanar, primrec_compileToPlanar.to_comp, compileToPlanar_iff⟩
  intro β _ q hq
  exact (incDecNZPZReach_reHard q hq).trans hred

/-- **Theorem 2.4 (`arXiv:2405.10546`)**: Planar reachability with
`Inc-DecNZ-PZ` counter gadgets is RE-complete. -/
theorem planarIncDecNZPZReach_reComplete : REComplete PlanarIncDecNZPZReach :=
  ⟨planarIncDecNZPZReach_rePred, planarIncDecNZPZReach_reHard⟩

end PlanarTheorem

end Papers.arxiv_2405_10546
