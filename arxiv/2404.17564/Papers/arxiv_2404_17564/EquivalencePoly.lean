module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Elaroussi, Lhouari Nourine, Simon
   Vilmin, "Half-space separation in monophonic convexity", arXiv:2404.17564 (v1),
   https://arxiv.org/abs/2404.17564v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17564.EquivalenceGraph
public import Papers.arxiv_2404_17564.ReachabilityPoly

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Equivalence Relation `≡_{AB}` Decider

This module formalizes the polynomial-time computation of the external-neighborhood predicate
`N(A ∪ B)` and the component equivalence relation `≡_{AB}` (`\label{thm:linked-separability-poly}`
preliminary subroutines) from Section 3.3 of Mohammed Elaroussi, Lhouari Nourine, and Simon Vilmin,
*"Half-space separation in monophonic convexity"* (`arXiv:2404.17564v1`), on canonical
`SimpleGraph.FinGraph` carriers under standard Lean axioms:

1. **External neighborhood decider (`extNeighborBit`)**:
   - `extNeighborBit_eq_true_iff` and `computableInPolyTime_extNeighborBit`.
2. **Auxiliary equivalence graph (`equivAuxGraph`, `equivAuxFinGraph`)**:
   - Captures adjacency outside `A ∪ B` with at least one endpoint outside `N(A ∪ B)` so that
     connectedness in `equivAuxGraph` matches `equivAB` (`computableInPolyTime_equivAuxFinGraph`).
3. **Equivalence relation decider (`equivABBit`)**:
   - `equivABBit_eq_true_iff`: unconditional equivalence with `equivAB I.2 Aset Bset u v`.
   - `computableInPolyTime_equivABBit`: polynomial-time computability.

## Main declarations

- `Papers.arxiv_2404_17564.extNeighborBit`
- `Papers.arxiv_2404_17564.extNeighborBit_eq_true_iff`
- `Papers.arxiv_2404_17564.computableInPolyTime_extNeighborBit`
- `Papers.arxiv_2404_17564.equivAuxGraph`, `Papers.arxiv_2404_17564.equivAuxFinGraph`
- `Papers.arxiv_2404_17564.computableInPolyTime_equivAuxFinGraph`
- `Papers.arxiv_2404_17564.equivABBit`, `Papers.arxiv_2404_17564.equivABBit_eq_true_iff`
- `Papers.arxiv_2404_17564.computableInPolyTime_equivABBit`

## Source correspondence

Corresponds to `content.tex` (§3.3 lines 879–889).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_17564

section EquivABDecider

open Computability

section LocalPolyHelpers
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma computableInPolyTime_encodeFinGraph_id :
    ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private lemma pfinGraphAdjBit {fI : α → SimpleGraph.FinGraph} {fu fv : α → ℕ}
    (hI : ComputableInPolyTime ea SimpleGraph.encodeFinGraph fI)
    (hu : ComputableInPolyTime ea unaryUnit fu)
    (hv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ SimpleGraph.finGraphAdjBit (fI x) (fu x) (fv x)) :=
  pgetD (hI.comp computableInPolyTime_encodeFinGraph_id)
    (padd (pmul hu (hI.comp computableInPolyTime_numVertices_finGraph)) hv)

private lemma preachList {fI : α → SimpleGraph.FinGraph} {fC : α → List Bool} {fu ft : α → ℕ}
    (hI : ComputableInPolyTime ea SimpleGraph.encodeFinGraph fI)
    (hC : ComputableInPolyTime ea (id : List Bool → List Bool) fC)
    (hu : ComputableInPolyTime ea unaryUnit fu)
    (ht : ComputableInPolyTime ea unaryUnit ft) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ SimpleGraph.reachList (fI x) (fC x) (fu x) (ft x)) :=
  (((hI.prodMk hC).prodMk hu).prodMk ht).comp SimpleGraph.computableInPolyTime_reachList

end LocalPolyHelpers

/-- Boolean predicate testing whether vertex `v` lies in `I.2.externalNeighborSet (A ∪ B)`. -/
noncomputable def extNeighborBit (I : SimpleGraph.FinGraph) (A B : List Bool) (v : ℕ) : Bool :=
  !(A.getD v false) && !(B.getD v false) &&
    (List.range I.1).any fun u ↦
      (A.getD u false || B.getD u false) && SimpleGraph.finGraphAdjBit I u v

/-- Definitional unfolding of `extNeighborBit`. -/
lemma extNeighborBit_def (I : SimpleGraph.FinGraph) (A B : List Bool) (v : ℕ) :
    extNeighborBit I A B v =
      (!(A.getD v false) && !(B.getD v false) &&
        (List.range I.1).any fun u ↦
          (A.getD u false || B.getD u false) && SimpleGraph.finGraphAdjBit I u v) := by
  rfl

/-- Exact agreement between `extNeighborBit` and `SimpleGraph.externalNeighborSet`. -/
theorem extNeighborBit_eq_true_iff (I : SimpleGraph.FinGraph) (A B : List Bool) (v : Fin I.1) :
    extNeighborBit I A B v.1 = true ↔
      v ∈ I.2.externalNeighborSet
        ({u : Fin I.1 | A.getD u.1 false = true} ∪
          {u : Fin I.1 | B.getD u.1 false = true}) := by
  rw [extNeighborBit_def, SimpleGraph.mem_externalNeighborSet_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, List.mem_range,
    Bool.or_eq_true, Set.mem_union, Set.mem_ofPred_eq, not_or]
  constructor
  · rintro ⟨⟨hvA, hvB⟩, u, hu, ⟨huAB, hadj⟩⟩
    exact ⟨⟨fun h ↦ Bool.noConfusion (hvA.symm.trans h),
        fun h ↦ Bool.noConfusion (hvB.symm.trans h)⟩,
      ⟨u, hu⟩, huAB, (finGraphAdjBit_eq_true_iff I hu v.2).mp hadj⟩
  · rintro ⟨⟨hvA, hvB⟩, u, huAB, hadj⟩
    exact ⟨⟨Bool.eq_false_iff.mpr hvA, Bool.eq_false_iff.mpr hvB⟩,
      u.1, u.2, huAB, (finGraphAdjBit_eq_true_iff I u.2 v.2).mpr hadj⟩

private lemma pextNeighborBit {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fI : α → SimpleGraph.FinGraph} {fA fB : α → List Bool} {fv : α → ℕ}
    (hI : ComputableInPolyTime ea SimpleGraph.encodeFinGraph fI)
    (hA : ComputableInPolyTime ea (id : List Bool → List Bool) fA)
    (hB : ComputableInPolyTime ea (id : List Bool → List Bool) fB)
    (hv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea encodeBool (fun x ↦ extNeighborBit (fI x) (fA x) (fB x) (fv x)) := by
  have hEx := (hI.comp computableInPolyTime_numVertices_finGraph).exists_lt
    (((pgetD (pfst.comp hA) psnd).or (pgetD (pfst.comp hB) psnd)).and
      (pfinGraphAdjBit (pfst.comp hI) psnd (pfst.comp hv)))
  exact (((pgetD hA hv).not.and (pgetD hB hv).not).and hEx).of_eq fun _ ↦ rfl

/-- `extNeighborBit` is computable in polynomial time. -/
theorem computableInPolyTime_extNeighborBit :
    ComputableInPolyTime
      (encodeProdList
        (encodeProdList SimpleGraph.encodeFinGraph
          (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)))
        unaryUnit)
      encodeBool
      (fun q ↦ extNeighborBit q.1.1 q.1.2.1 q.1.2.2 q.2) :=
  pextNeighborBit (pfst.comp pfst) (pfst.comp (psnd.comp pfst)) (pfst.comp (psnd.comp psnd)) psnd

/-- Auxiliary graph on `Fin I.1` whose edges connect vertices outside `A ∪ B` adjacent in `I.2`
with at least one endpoint outside `N(A ∪ B)`. -/
noncomputable def equivAuxGraph (I : SimpleGraph.FinGraph) (A B : List Bool) :
    SimpleGraph (Fin I.1) where
  Adj u v :=
    I.2.Adj u v ∧
      A.getD u.1 false = false ∧ B.getD u.1 false = false ∧
      A.getD v.1 false = false ∧ B.getD v.1 false = false ∧
      (extNeighborBit I A B u.1 = false ∨ extNeighborBit I A B v.1 = false)
  symm := ⟨fun _ _ ⟨hadj, huA, huB, hvA, hvB, hN⟩ ↦
    ⟨hadj.symm, hvA, hvB, huA, huB, hN.symm⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ I.2.loopless.irrefl _ h⟩

/-- Definitional unfolding of `equivAuxGraph`. -/
lemma equivAuxGraph_def (I : SimpleGraph.FinGraph) (A B : List Bool) :
    (equivAuxGraph I A B).Adj = fun u v ↦
      I.2.Adj u v ∧
        A.getD u.1 false = false ∧ B.getD u.1 false = false ∧
        A.getD v.1 false = false ∧ B.getD v.1 false = false ∧
        (extNeighborBit I A B u.1 = false ∨ extNeighborBit I A B v.1 = false) := by
  rfl

/-- Adjacency characterization for `equivAuxGraph`. -/
@[simp]
theorem equivAuxGraph_adj (I : SimpleGraph.FinGraph) (A B : List Bool) (u v : Fin I.1) :
    (equivAuxGraph I A B).Adj u v ↔
      I.2.Adj u v ∧
        A.getD u.1 false = false ∧ B.getD u.1 false = false ∧
        A.getD v.1 false = false ∧ B.getD v.1 false = false ∧
        (extNeighborBit I A B u.1 = false ∨ extNeighborBit I A B v.1 = false) :=
  Iff.rfl

/-- `SimpleGraph.FinGraph` wrapper for `equivAuxGraph`. -/
noncomputable abbrev equivAuxFinGraph (I : SimpleGraph.FinGraph) (A B : List Bool) :
    SimpleGraph.FinGraph :=
  ⟨I.1, equivAuxGraph I A B⟩

private noncomputable def equivAuxAdjBit (I : SimpleGraph.FinGraph) (A B : List Bool)
    (u v : ℕ) : Bool :=
  SimpleGraph.finGraphAdjBit I u v &&
    !(A.getD u false) && !(B.getD u false) && !(A.getD v false) && !(B.getD v false) &&
    (!(extNeighborBit I A B u) || !(extNeighborBit I A B v))

private lemma equivAuxAdjBit_eq_decide (I : SimpleGraph.FinGraph) (A B : List Bool)
    (u v : Fin I.1) :
    equivAuxAdjBit I A B u.1 v.1 =
      let _ := Classical.decRel (equivAuxGraph I A B).Adj
      decide ((equivAuxGraph I A B).Adj u v) := by
  classical
  apply Bool.eq_iff_iff.mpr
  simp only [equivAuxAdjBit, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true,
    decide_eq_true_eq, equivAuxGraph_adj, finGraphAdjBit_eq_true_iff I u.2 v.2]
  tauto

private lemma pequivAuxFinGraph {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fI : α → SimpleGraph.FinGraph} {fA fB : α → List Bool}
    (hI : ComputableInPolyTime ea SimpleGraph.encodeFinGraph fI)
    (hA : ComputableInPolyTime ea (id : List Bool → List Bool) fA)
    (hB : ComputableInPolyTime ea (id : List Bool → List Bool) fB) :
    ComputableInPolyTime ea SimpleGraph.encodeFinGraph
      (fun x ↦ equivAuxFinGraph (fI x) (fA x) (fB x)) := by
  let encUV := encodeProdList (encodeProdList ea unaryUnit) unaryUnit
  have hI' : ComputableInPolyTime encUV SimpleGraph.encodeFinGraph (fun q ↦ fI q.1.1) :=
    pfst.comp (pfst.comp hI)
  have hA' : ComputableInPolyTime encUV (id : List Bool → List Bool) (fun q ↦ fA q.1.1) :=
    pfst.comp (pfst.comp hA)
  have hB' : ComputableInPolyTime encUV (id : List Bool → List Bool) (fun q ↦ fB q.1.1) :=
    pfst.comp (pfst.comp hB)
  have hu : ComputableInPolyTime encUV unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hbit : ComputableInPolyTime encUV encodeBool
      (fun q ↦ equivAuxAdjBit (fI q.1.1) (fA q.1.1) (fB q.1.1) q.1.2 q.2) :=
    ((((((pfinGraphAdjBit hI' hu psnd).and (pgetD hA' hu).not).and (pgetD hB' hu).not).and
      (pgetD hA' psnd).not).and (pgetD hB' psnd).not).and
      ((pextNeighborBit hI' hA' hB' hu).not.or (pextNeighborBit hI' hA' hB' psnd).not)).of_eq
      fun _ ↦ rfl
  exact computableInPolyTime_finGraph_of_bit (hI.comp computableInPolyTime_numVertices_finGraph)
    hbit fun x u v ↦ equivAuxAdjBit_eq_decide (fI x) (fA x) (fB x) u v

/-- `equivAuxFinGraph` is computable in polynomial time. -/
theorem computableInPolyTime_equivAuxFinGraph :
    ComputableInPolyTime
      (encodeProdList SimpleGraph.encodeFinGraph
        (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)))
      SimpleGraph.encodeFinGraph
      (fun p ↦ equivAuxFinGraph p.1 p.2.1 p.2.2) :=
  pequivAuxFinGraph pfst (psnd.comp pfst) (psnd.comp psnd)

/-- Polynomial-time Boolean decider for `equivAB I.2 A B u v` on `Fin I.1`. -/
noncomputable def equivABBit (I : SimpleGraph.FinGraph) (A B : List Bool) (u v : ℕ) : Bool :=
  !(A.getD u false) && !(B.getD u false) &&
    !(A.getD v false) && !(B.getD v false) &&
    (decide (u = v) || (SimpleGraph.reachList (equivAuxFinGraph I A B) [] u I.1).getD v false)

/-- Definitional unfolding of `equivABBit`. -/
lemma equivABBit_def (I : SimpleGraph.FinGraph) (A B : List Bool) (u v : ℕ) :
    equivABBit I A B u v =
      (!(A.getD u false) && !(B.getD u false) &&
        !(A.getD v false) && !(B.getD v false) &&
        (decide (u = v) ||
          (SimpleGraph.reachList (equivAuxFinGraph I A B) [] u I.1).getD v false)) := by
  rfl

private lemma mem_compl_union_iff_bits {I : SimpleGraph.FinGraph} {A B : List Bool} {u : Fin I.1} :
    u ∈ ({w : Fin I.1 | A.getD w.1 false = true} ∪
        {w : Fin I.1 | B.getD w.1 false = true})ᶜ ↔
      A.getD u.1 false = false ∧ B.getD u.1 false = false := by
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or]
  exact ⟨fun ⟨hA, hB⟩ ↦ ⟨Bool.eq_false_iff.mpr hA, Bool.eq_false_iff.mpr hB⟩,
    fun ⟨hA, hB⟩ ↦ ⟨fun h ↦ Bool.noConfusion (hA.symm.trans h),
      fun h ↦ Bool.noConfusion (hB.symm.trans h)⟩⟩

private lemma equivAB_of_equivAuxGraph_adj {I : SimpleGraph.FinGraph} {A B : List Bool}
    {x y : Fin I.1} (h : (equivAuxGraph I A B).Adj x y) :
    equivAB I.2 {w : Fin I.1 | A.getD w.1 false = true}
      {w : Fin I.1 | B.getD w.1 false = true} x y := by
  let Aset : Set (Fin I.1) := {w | A.getD w.1 false = true}
  let Bset : Set (Fin I.1) := {w | B.getD w.1 false = true}
  have hxAB : x ∈ (Aset ∪ Bset)ᶜ := mem_compl_union_iff_bits.mpr ⟨h.2.1, h.2.2.1⟩
  have hyAB : y ∈ (Aset ∪ Bset)ᶜ := mem_compl_union_iff_bits.mpr ⟨h.2.2.2.1, h.2.2.2.2.1⟩
  have mk_eq : ∀ {a b : Fin I.1}, I.2.Adj a b → a ∈ (Aset ∪ Bset)ᶜ → b ∈ (Aset ∪ Bset)ᶜ →
      extNeighborBit I A B a.1 = false → equivAB I.2 Aset Bset a b := by
    intro a b hab haAB hbAB haE
    have haO : a ∈ outsideSet I.2 Aset Bset := by
      rw [compl_union_eq_externalNeighborSet_union_outsideSet] at haAB
      exact haAB.elim (fun hN ↦ False.elim (Bool.noConfusion
        (haE.symm.trans ((extNeighborBit_eq_true_iff I A B a).mpr hN)))) id
    let c : CompOutside I.2 Aset Bset :=
      (I.2.induce (outsideSet I.2 Aset Bset)).connectedComponentMk ⟨a, haO⟩
    have hac : a ∈ compVerts I.2 Aset Bset c := (mem_compVerts_iff).mpr ⟨haO, rfl⟩
    exact (equivAB_iff).mpr ⟨haAB, hbAB, Or.inr ⟨c, c,
      (SimpleGraph.mem_setClosedNeighborSet I.2 _ a).mpr (Or.inl hac),
      (SimpleGraph.mem_setClosedNeighborSet I.2 _ b).mpr (Or.inr ⟨a, hac, hab⟩),
      Relation.ReflTransGen.refl⟩⟩
  rcases h.2.2.2.2.2 with hxE | hyE
  · exact mk_eq h.1 hxAB hyAB hxE
  · exact equivAB_symm (mk_eq h.1.symm hyAB hxAB hyE)

private lemma equivAuxGraph_reachable_closedNeighbor_compVerts {I : SimpleGraph.FinGraph}
    {A B : List Bool}
    (c : CompOutside I.2 {w : Fin I.1 | A.getD w.1 false = true}
      {w : Fin I.1 | B.getD w.1 false = true})
    {x y : Fin I.1}
    (hx : x ∈ I.2.setClosedNeighborSet (compVerts I.2 _ _ c))
    (hy : y ∈ I.2.setClosedNeighborSet (compVerts I.2 _ _ c)) :
    (equivAuxGraph I A B).Reachable x y := by
  let Aset : Set (Fin I.1) := {w | A.getD w.1 false = true}
  let Bset : Set (Fin I.1) := {w | B.getD w.1 false = true}
  have ext_false : ∀ {w : Fin I.1}, w ∈ outsideSet I.2 Aset Bset →
      extNeighborBit I A B w.1 = false := fun {w} hwO ↦ Bool.eq_false_iff.mpr fun hT ↦
    Set.disjoint_left.mp (disjoint_externalNeighborSet_outsideSet I.2 Aset Bset)
      ((extNeighborBit_eq_true_iff I A B w).mp hT) hwO
  have hcomp : ∀ {a b : Fin I.1}, a ∈ compVerts I.2 Aset Bset c → b ∈ compVerts I.2 Aset Bset c →
      (equivAuxGraph I A B).Reachable a b := by
    intro a b ha hb
    obtain ⟨p⟩ := (connected_induce_compVerts I.2 Aset Bset c).preconnected ⟨a, ha⟩ ⟨b, hb⟩
    have hw : ∀ {u v : ↑(compVerts I.2 Aset Bset c)},
        (I.2.induce (compVerts I.2 Aset Bset c)).Walk u v →
        (equivAuxGraph I A B).Reachable u.1 v.1 := fun {u v} q ↦ by
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons u v _ huv _ ih =>
        have huO := compVerts_subset_outsideSet I.2 Aset Bset c u.2
        have huC := mem_compl_union_iff_bits.mp (outsideSet_subset_compl I.2 Aset Bset huO)
        have hvC := mem_compl_union_iff_bits.mp (compVerts_subset_compl I.2 Aset Bset c v.2)
        have hadj : (equivAuxGraph I A B).Adj u.1 v.1 :=
          ⟨huv, huC.1, huC.2, hvC.1, hvC.2, Or.inl (ext_false huO)⟩
        exact hadj.reachable.trans ih
    exact hw p
  have step_to : ∀ {z : Fin I.1}, z ∈ I.2.setClosedNeighborSet (compVerts I.2 Aset Bset c) →
      ∃ w ∈ compVerts I.2 Aset Bset c, (equivAuxGraph I A B).Reachable z w := fun {z} hz ↦ by
    rw [SimpleGraph.mem_setClosedNeighborSet] at hz
    rcases hz with hzc | ⟨w, hwc, hwz⟩
    · exact ⟨z, hzc, SimpleGraph.Reachable.refl z⟩
    · have hzC := mem_compl_union_iff_bits.mp (setClosedNeighborSet_compVerts_subset_compl
        I.2 Aset Bset c ((SimpleGraph.mem_setClosedNeighborSet I.2 _ z).mpr (Or.inr ⟨w, hwc, hwz⟩)))
      have hwO := compVerts_subset_outsideSet I.2 Aset Bset c hwc
      have hwC := mem_compl_union_iff_bits.mp (outsideSet_subset_compl I.2 Aset Bset hwO)
      have hadj : (equivAuxGraph I A B).Adj z w :=
        ⟨hwz.symm, hzC.1, hzC.2, hwC.1, hwC.2, Or.inr (ext_false hwO)⟩
      exact ⟨w, hwc, hadj.reachable⟩
  obtain ⟨wx, hwx, hrx⟩ := step_to hx
  obtain ⟨wy, hwy, hry⟩ := step_to hy
  exact hrx.trans ((hcomp hwx hwy).trans hry.symm)

/-- Unconditional exactness of `equivABBit`: for all `I : FinGraph`, `A B : List Bool`, and
`u, v : Fin I.1`, `equivABBit I A B u.1 v.1 = true ↔ equivAB I.2 Aset Bset u v`. -/
theorem equivABBit_eq_true_iff (I : SimpleGraph.FinGraph) (A B : List Bool) (u v : Fin I.1) :
    equivABBit I A B u.1 v.1 = true ↔
      equivAB I.2 {w : Fin I.1 | A.getD w.1 false = true}
        {w : Fin I.1 | B.getD w.1 false = true} u v := by
  let Aset : Set (Fin I.1) := {w | A.getD w.1 false = true}
  let Bset : Set (Fin I.1) := {w | B.getD w.1 false = true}
  rw [equivABBit_def]
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨huA, huB⟩, hvA⟩, hvB⟩, huv | hreach⟩
    · obtain rfl : u = v := Fin.ext huv
      exact equivAB_refl (mem_compl_union_iff_bits.mpr ⟨huA, huB⟩)
    · obtain ⟨p, -, -⟩ :=
        (reachList_nil_getD_eq_true_iff (equivAuxFinGraph I A B) u v I.1).mp hreach
      have hp_eq : ∀ {x y : Fin I.1} (q : (equivAuxGraph I A B).Walk x y),
          x ∈ (Aset ∪ Bset)ᶜ → equivAB I.2 Aset Bset x y := fun {x y} q hx ↦ by
        induction q with
        | nil => exact equivAB_refl hx
        | @cons x z y hxz q ih =>
          have heq1 := equivAB_of_equivAuxGraph_adj hxz
          exact equivAB_trans heq1 (ih ((equivAB_iff).mp heq1).2.1)
      exact hp_eq p (mem_compl_union_iff_bits.mpr ⟨huA, huB⟩)
  · intro heqAB
    rcases (equivAB_iff).mp heqAB with ⟨hu, hv, huv | ⟨c₁, c₂, hu₁, hv₂, hrt⟩⟩
    · obtain ⟨huA, huB⟩ := mem_compl_union_iff_bits.mp hu
      obtain ⟨hvA, hvB⟩ := mem_compl_union_iff_bits.mp hv
      exact ⟨⟨⟨⟨huA, huB⟩, hvA⟩, hvB⟩, Or.inl (congrArg Fin.val huv)⟩
    · obtain ⟨huA, huB⟩ := mem_compl_union_iff_bits.mp hu
      obtain ⟨hvA, hvB⟩ := mem_compl_union_iff_bits.mp hv
      refine ⟨⟨⟨⟨huA, huB⟩, hvA⟩, hvB⟩, ?_⟩
      by_cases heq : u.1 = v.1
      · exact Or.inl heq
      · right
        have hchain : ∀ {b d : CompOutside I.2 Aset Bset},
            Relation.ReflTransGen (compAdj I.2 Aset Bset) b d →
            ∀ {x y : Fin I.1},
              x ∈ I.2.setClosedNeighborSet (compVerts I.2 Aset Bset b) →
              y ∈ I.2.setClosedNeighborSet (compVerts I.2 Aset Bset d) →
              (equivAuxGraph I A B).Reachable x y := fun {b d} hbd ↦ by
          induction hbd with
          | refl => exact fun hx hy ↦ equivAuxGraph_reachable_closedNeighbor_compVerts b hx hy
          | @tail d e _ hde ih =>
            intro x y hx hy
            obtain ⟨z, hz₁, hz₂⟩ := (compAdj_iff).mp hde
            have hz₁' : z ∈ I.2.setClosedNeighborSet (compVerts I.2 Aset Bset d) :=
              (SimpleGraph.mem_setClosedNeighborSet I.2 _ z).mpr
                (Or.inr ((SimpleGraph.mem_externalNeighborSet_iff I.2).mp hz₁).2)
            have hz₂' : z ∈ I.2.setClosedNeighborSet (compVerts I.2 Aset Bset e) :=
              (SimpleGraph.mem_setClosedNeighborSet I.2 _ z).mpr
                (Or.inr ((SimpleGraph.mem_externalNeighborSet_iff I.2).mp hz₂).2)
            exact (ih hx hz₁').trans (equivAuxGraph_reachable_closedNeighbor_compVerts e hz₂' hy)
        obtain ⟨p, hp⟩ := (hchain hrt hu₁ hv₂).exists_walk_length_eq_dist
        have hcard : p.length + 1 ≤ I.1 := by
          have hle := List.Nodup.length_le_card (p.isPath_of_length_eq_dist hp).support_nodup
          rwa [SimpleGraph.Walk.length_support, Fintype.card_fin] at hle
        have hp1 : 1 ≤ p.length := by
          by_contra! hlt
          exact heq (congrArg Fin.val
            (SimpleGraph.Walk.eq_of_length_eq_zero (p := p) (Nat.lt_one_iff.mp hlt)))
        exact (reachList_nil_getD_eq_true_iff (equivAuxFinGraph I A B) u v I.1).mpr
          ⟨p, hp1, by omega⟩

private lemma pequivABBit {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fI : α → SimpleGraph.FinGraph} {fA fB : α → List Bool} {fu fv : α → ℕ}
    (hI : ComputableInPolyTime ea SimpleGraph.encodeFinGraph fI)
    (hA : ComputableInPolyTime ea (id : List Bool → List Bool) fA)
    (hB : ComputableInPolyTime ea (id : List Bool → List Bool) fB)
    (hu : ComputableInPolyTime ea unaryUnit fu)
    (hv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea encodeBool (fun x ↦ equivABBit (fI x) (fA x) (fB x) (fu x) (fv x)) :=
  (((((pgetD hA hu).not.and (pgetD hB hu).not).and (pgetD hA hv).not).and
    (pgetD hB hv).not).and
    ((peq hu hv).or
      (pgetD (preachList (pequivAuxFinGraph hI hA hB) (pconst []) hu
        (hI.comp computableInPolyTime_numVertices_finGraph)) hv))).of_eq
    fun _ ↦ rfl

/-- `equivABBit` is computable in polynomial time. -/
theorem computableInPolyTime_equivABBit :
    ComputableInPolyTime
      (encodeProdList
        (encodeProdList
          (encodeProdList SimpleGraph.encodeFinGraph
            (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)))
          unaryUnit)
        unaryUnit)
      encodeBool
      (fun q ↦ equivABBit q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2) :=
  pequivABBit (pfst.comp (pfst.comp pfst)) (pfst.comp ((pfst.comp psnd).comp pfst))
    (pfst.comp ((pfst.comp psnd).comp psnd)) (pfst.comp psnd) psnd

end EquivABDecider

end Papers.arxiv_2404_17564
