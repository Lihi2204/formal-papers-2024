module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Elaroussi, Lhouari Nourine, Simon
   Vilmin, "Half-space separation in monophonic convexity", arXiv:2404.17564 (v3),
   https://arxiv.org/abs/2404.17564v3. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17564.EquivalencePoly
public import Papers.arxiv_2404_17564.SaturationPoly

import PaperLib.Computability.Complexity.Bipartite
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Conflict Graph and Linked Separability (`thm:linked-separability-poly`)

This module formalizes Theorem 6 of Mohammed Elaroussi,
Lhouari Nourine, and Simon Vilmin, *"Half-space separation in monophonic convexity"*
(`arXiv:2404.17564v3`), on canonical `SimpleGraph.FinGraph` and `SimpleGraph.FinGraphSepInstance`
carriers under standard Lean axioms:

1. **Minimal forbidden pair deciders (`mfsPairBit`, `noSelfConflictBit`)**:
   - `pairSubsetList`, `mfsPairBit_eq_true_iff`, and `noSelfConflictBit_eq_true_iff`.
2. **Vertex-level conflict graph (`conflictGraph`, `conflictFinGraph`)**:
   - `conflictFinGraph_isBipartite_iff`: bipartiteness of `conflictFinGraph I A B` coincides with
     bipartiteness of the quotient graph `equivGraph I.2 Aset Bset`.
3. **Linked-saturated separability decider (`linkedSatSepDecider`, Theorem 6)**:
   - `computableInPolyTime_linkedSatSepDecider`, `linkedSatSepDecider_eq_true_iff`,
     `thm_linked_separability_poly`, and concrete witnesses on `k2JoinIndepThree` and
     `SimpleGraph.diamondGraph`.

## Main declarations

- `Papers.arxiv_2404_17564.pairSubsetList`
- `Papers.arxiv_2404_17564.mfsPairBit`, `Papers.arxiv_2404_17564.mfsPairBit_eq_true_iff`
- `Papers.arxiv_2404_17564.noSelfConflictBit`
- `Papers.arxiv_2404_17564.noSelfConflictBit_eq_true_iff`
- `Papers.arxiv_2404_17564.conflictGraph`, `Papers.arxiv_2404_17564.conflictFinGraph`
- `Papers.arxiv_2404_17564.conflictFinGraph_isBipartite_iff`
- `Papers.arxiv_2404_17564.linkedSatSepDecider`
- `Papers.arxiv_2404_17564.computableInPolyTime_linkedSatSepDecider`
- `Papers.arxiv_2404_17564.linkedSatSepDecider_eq_true_iff`
- `Papers.arxiv_2404_17564.thm_linked_separability_poly`

## Source correspondence

Corresponds to `content.tex` (§3.3 lines 879–889).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_17564

section LinkedSeparabilityPoly

open Computability

section LocalPolyHelpers
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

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

private lemma pmonophonicHullList {fI : α → SimpleGraph.FinGraph} {fS : α → List Bool}
    (hI : ComputableInPolyTime ea SimpleGraph.encodeFinGraph fI)
    (hS : ComputableInPolyTime ea (id : List Bool → List Bool) fS) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ SimpleGraph.monophonicHullList (fI x) (fS x)) :=
  (hI.prodMk hS).comp SimpleGraph.computableInPolyTime_monophonicHullList

private lemma pextNeighborBit {fI : α → SimpleGraph.FinGraph} {fA fB : α → List Bool}
    {fv : α → ℕ}
    (hI : ComputableInPolyTime ea SimpleGraph.encodeFinGraph fI)
    (hA : ComputableInPolyTime ea (id : List Bool → List Bool) fA)
    (hB : ComputableInPolyTime ea (id : List Bool → List Bool) fB)
    (hv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea encodeBool (fun x ↦ extNeighborBit (fI x) (fA x) (fB x) (fv x)) :=
  (((hI.prodMk (hA.prodMk hB)).prodMk hv).comp computableInPolyTime_extNeighborBit).of_eq
    fun _ ↦ rfl

private lemma pequivABBit {fI : α → SimpleGraph.FinGraph} {fA fB : α → List Bool}
    {fu fv : α → ℕ}
    (hI : ComputableInPolyTime ea SimpleGraph.encodeFinGraph fI)
    (hA : ComputableInPolyTime ea (id : List Bool → List Bool) fA)
    (hB : ComputableInPolyTime ea (id : List Bool → List Bool) fB)
    (hu : ComputableInPolyTime ea unaryUnit fu)
    (hv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ equivABBit (fI x) (fA x) (fB x) (fu x) (fv x)) :=
  ((((hI.prodMk (hA.prodMk hB)).prodMk hu).prodMk hv).comp computableInPolyTime_equivABBit).of_eq
    fun _ ↦ rfl

end LocalPolyHelpers

private lemma mem_compl_union_iff_bits {I : SimpleGraph.FinGraph} {A B : List Bool} {u : Fin I.1} :
    u ∈ ({w : Fin I.1 | A.getD w.1 false = true} ∪
        {w : Fin I.1 | B.getD w.1 false = true})ᶜ ↔
      A.getD u.1 false = false ∧ B.getD u.1 false = false := by
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or]
  exact ⟨fun ⟨hA, hB⟩ ↦ ⟨Bool.eq_false_iff.mpr hA, Bool.eq_false_iff.mpr hB⟩,
    fun ⟨hA, hB⟩ ↦ ⟨fun h ↦ Bool.noConfusion (hA.symm.trans h),
      fun h ↦ Bool.noConfusion (hB.symm.trans h)⟩⟩

/-- Bit-vector encoding the unordered pair `{u, v}` on `Fin I.1`. -/
noncomputable def pairSubsetList (I : SimpleGraph.FinGraph) (u v : ℕ) : List Bool :=
  (List.range I.1).map fun z ↦ decide (z = u) || decide (z = v)

/-- Definitional unfolding of `pairSubsetList`. -/
lemma pairSubsetList_def (I : SimpleGraph.FinGraph) (u v : ℕ) :
    pairSubsetList I u v = (List.range I.1).map fun z ↦ decide (z = u) || decide (z = v) := by
  rfl

/-- Length of `pairSubsetList I u v`. -/
@[simp]
lemma length_pairSubsetList (I : SimpleGraph.FinGraph) (u v : ℕ) :
    (pairSubsetList I u v).length = I.1 := by
  simp [pairSubsetList_def]

/-- Exact characterization of `pairSubsetList`. -/
theorem pairSubsetList_getD_eq_true_iff (I : SimpleGraph.FinGraph) (u v w : Fin I.1) :
    (pairSubsetList I u.1 v.1).getD w.1 false = true ↔ w ∈ ({u, v} : Set (Fin I.1)) := by
  rw [pairSubsetList_def, list_getD_map_range _ w.2, Bool.or_eq_true, decide_eq_true_eq,
    decide_eq_true_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff, Fin.ext_iff]

private lemma pairSubsetList_comm (I : SimpleGraph.FinGraph) (u v : ℕ) :
    pairSubsetList I u v = pairSubsetList I v u := by
  simp only [pairSubsetList_def, Bool.or_comm]

private lemma ppairSubsetList {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fI : α → SimpleGraph.FinGraph} {fu fv : α → ℕ}
    (hI : ComputableInPolyTime ea SimpleGraph.encodeFinGraph fI)
    (hu : ComputableInPolyTime ea unaryUnit fu)
    (hv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ pairSubsetList (fI x) (fu x) (fv x)) :=
  ((hI.comp computableInPolyTime_numVertices_finGraph).build_bool_list
    ((peq psnd (pfst.comp hu)).or (peq psnd (pfst.comp hv)))).of_eq fun _ ↦ rfl

/-- Polynomial-time Boolean test checking whether `{u, v}` is a minimal forbidden pair in
`mfs I.2 A B` (valid whenever `I.2.Connected` and `A, B` are disjoint, linked, saturated). -/
noncomputable def mfsPairBit (I : SimpleGraph.FinGraph) (A B : List Bool) (u v : ℕ) : Bool :=
  let H := SimpleGraph.monophonicHullList I (pairSubsetList I u v)
  decide (u ≠ v) && !(A.getD u false) && !(B.getD u false) &&
    !(A.getD v false) && !(B.getD v false) &&
    (List.range I.1).any fun x ↦
      extNeighborBit I A B x && H.getD x false &&
        (List.range I.1).any fun y ↦
          decide (x ≠ y) && !(SimpleGraph.finGraphAdjBit I x y) &&
            extNeighborBit I A B y && H.getD y false

/-- Definitional unfolding of `mfsPairBit`. -/
lemma mfsPairBit_def (I : SimpleGraph.FinGraph) (A B : List Bool) (u v : ℕ) :
    mfsPairBit I A B u v =
      (let H := SimpleGraph.monophonicHullList I (pairSubsetList I u v)
       decide (u ≠ v) && !(A.getD u false) && !(B.getD u false) &&
         !(A.getD v false) && !(B.getD v false) &&
         (List.range I.1).any fun x ↦
           extNeighborBit I A B x && H.getD x false &&
             (List.range I.1).any fun y ↦
               decide (x ≠ y) && !(SimpleGraph.finGraphAdjBit I x y) &&
                 extNeighborBit I A B y && H.getD y false) := by
  rfl

private lemma mfsPairBit_comm (I : SimpleGraph.FinGraph) (A B : List Bool) (u v : ℕ) :
    mfsPairBit I A B u v = mfsPairBit I A B v u := by
  simp only [mfsPairBit_def, pairSubsetList_comm I u v]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, ne_comm]
  tauto

/-- Exact characterization of `mfsPairBit` against `mfs` under standing hypotheses. -/
theorem mfsPairBit_eq_true_iff (I : SimpleGraph.FinGraph) (A B : List Bool)
    (hG : I.2.Connected)
    (hdisj : Disjoint {w : Fin I.1 | A.getD w.1 false = true}
      {w : Fin I.1 | B.getD w.1 false = true})
    (hlink : IsLinked I.2 {w : Fin I.1 | A.getD w.1 false = true}
      {w : Fin I.1 | B.getD w.1 false = true})
    (hsat : IsSaturated I.2 {w : Fin I.1 | A.getD w.1 false = true}
      {w : Fin I.1 | B.getD w.1 false = true})
    (u v : Fin I.1) :
    mfsPairBit I A B u.1 v.1 = true ↔
      ({u, v} : Set (Fin I.1)) ∈
        mfs I.2 {w : Fin I.1 | A.getD w.1 false = true}
          {w : Fin I.1 | B.getD w.1 false = true} := by
  let Aset : Set (Fin I.1) := {w | A.getD w.1 false = true}
  let Bset : Set (Fin I.1) := {w | B.getD w.1 false = true}
  have hp : {w : Fin I.1 | (pairSubsetList I u.1 v.1).getD w.1 false = true} = {u, v} := by
    ext w; exact pairSubsetList_getD_eq_true_iff I u v w
  rw [mfsPairBit_def]
  dsimp only
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.any_eq_true,
    List.mem_range]
  constructor
  · rintro ⟨⟨⟨⟨⟨huv, huA⟩, huB⟩, hvA⟩, hvB⟩, x, hx, ⟨hxN, hxH⟩, y, hy, ⟨⟨⟨hxy, hnadj⟩, hyN⟩, hyH⟩⟩
    rw [pair_mem_mfs_iff hG hdisj hlink hsat (mem_compl_union_iff_bits.mpr ⟨huA, huB⟩)
      (mem_compl_union_iff_bits.mpr ⟨hvA, hvB⟩)]
    refine ⟨Fin.ne_of_val_ne huv, fun hcli ↦ ?_⟩
    have hxM : ⟨x, hx⟩ ∈ I.2.monophonicHull {u, v} := by
      rw [← hp, SimpleGraph.mem_monophonicHull_iff_monophonicHullList_getD]; exact hxH
    have hyM : ⟨y, hy⟩ ∈ I.2.monophonicHull {u, v} := by
      rw [← hp, SimpleGraph.mem_monophonicHull_iff_monophonicHullList_getD]; exact hyH
    have hadj := hcli ⟨hxM, (extNeighborBit_eq_true_iff I A B ⟨x, hx⟩).mp hxN⟩
      ⟨hyM, (extNeighborBit_eq_true_iff I A B ⟨y, hy⟩).mp hyN⟩ (Fin.ne_of_val_ne hxy)
    exact Bool.noConfusion (hnadj.symm.trans ((finGraphAdjBit_eq_true_iff I hx hy).mpr hadj))
  · intro hmfs
    have hsub := ((isForbidden_iff).mp (IsForbidden.of_mem_mfs hmfs)).1
    have huC : u ∈ (Aset ∪ Bset)ᶜ := hsub (Set.mem_insert u {v})
    have hvC : v ∈ (Aset ∪ Bset)ᶜ := hsub (Set.mem_insert_of_mem u rfl)
    obtain ⟨huA, huB⟩ := mem_compl_union_iff_bits.mp huC
    obtain ⟨hvA, hvB⟩ := mem_compl_union_iff_bits.mp hvC
    obtain ⟨huv, hncli⟩ := (pair_mem_mfs_iff hG hdisj hlink hsat huC hvC).mp hmfs
    have hncli' : ¬ ∀ x ∈ I.2.monophonicHull {u, v} ∩ I.2.externalNeighborSet (Aset ∪ Bset),
        ∀ y ∈ I.2.monophonicHull {u, v} ∩ I.2.externalNeighborSet (Aset ∪ Bset),
          x ≠ y → I.2.Adj x y := fun h ↦ hncli h
    push Not at hncli'
    obtain ⟨x, ⟨hxM, hxN⟩, y, ⟨hyM, hyN⟩, hxy, hnadj⟩ := hncli'
    rw [← hp, SimpleGraph.mem_monophonicHull_iff_monophonicHullList_getD] at hxM hyM
    exact ⟨⟨⟨⟨⟨Fin.val_ne_of_ne huv, huA⟩, huB⟩, hvA⟩, hvB⟩,
      x.1, x.2, ⟨(extNeighborBit_eq_true_iff I A B x).mpr hxN, hxM⟩,
      y.1, y.2, ⟨⟨⟨Fin.val_ne_of_ne hxy, Bool.eq_false_iff.mpr fun hT ↦
        hnadj ((finGraphAdjBit_eq_true_iff I x.2 y.2).mp hT)⟩,
        (extNeighborBit_eq_true_iff I A B y).mpr hyN⟩, hyM⟩⟩

private lemma pmfsPairBit {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fI : α → SimpleGraph.FinGraph} {fA fB : α → List Bool} {fu fv : α → ℕ}
    (hI : ComputableInPolyTime ea SimpleGraph.encodeFinGraph fI)
    (hA : ComputableInPolyTime ea (id : List Bool → List Bool) fA)
    (hB : ComputableInPolyTime ea (id : List Bool → List Bool) fB)
    (hu : ComputableInPolyTime ea unaryUnit fu)
    (hv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea encodeBool
      (fun a ↦ mfsPairBit (fI a) (fA a) (fB a) (fu a) (fv a)) := by
  let encX := encodeProdList ea unaryUnit
  let encY := encodeProdList encX unaryUnit
  have hHull := pmonophonicHullList hI (ppairSubsetList hI hu hv)
  have hIY : ComputableInPolyTime encY SimpleGraph.encodeFinGraph (fun q ↦ fI q.1.1) :=
    pfst.comp (pfst.comp hI)
  have hAY : ComputableInPolyTime encY (id : List Bool → List Bool) (fun q ↦ fA q.1.1) :=
    pfst.comp (pfst.comp hA)
  have hBY : ComputableInPolyTime encY (id : List Bool → List Bool) (fun q ↦ fB q.1.1) :=
    pfst.comp (pfst.comp hB)
  have hxY : ComputableInPolyTime encY unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hExY := ((pfst.comp hI).comp computableInPolyTime_numVertices_finGraph).exists_lt
    ((((peq hxY psnd).not.and (pfinGraphAdjBit hIY hxY psnd).not).and
      (pextNeighborBit hIY hAY hBY psnd)).and (pgetD (pfst.comp (pfst.comp hHull)) psnd))
  have hExX := (hI.comp computableInPolyTime_numVertices_finGraph).exists_lt
    (((pextNeighborBit (pfst.comp hI) (pfst.comp hA) (pfst.comp hB) psnd).and
      (pgetD (pfst.comp hHull) psnd)).and hExY)
  exact ((((((peq hu hv).not.and (pgetD hA hu).not).and (pgetD hB hu).not).and
    (pgetD hA hv).not).and (pgetD hB hv).not).and hExX).of_eq fun _ ↦ rfl

/-- Boolean test verifying that no `equivAB`-equivalence class contains a minimal forbidden pair.
-/
noncomputable def noSelfConflictBit (I : SimpleGraph.FinGraph) (A B : List Bool) : Bool :=
  !((List.range I.1).any fun u ↦
    (List.range I.1).any fun v ↦ mfsPairBit I A B u v && equivABBit I A B u v)

/-- Definitional unfolding of `noSelfConflictBit`. -/
lemma noSelfConflictBit_def (I : SimpleGraph.FinGraph) (A B : List Bool) :
    noSelfConflictBit I A B =
      !((List.range I.1).any fun u ↦
        (List.range I.1).any fun v ↦ mfsPairBit I A B u v && equivABBit I A B u v) := by
  rfl

/-- Exact characterization of `noSelfConflictBit` under standing hypotheses. -/
theorem noSelfConflictBit_eq_true_iff (I : SimpleGraph.FinGraph) (A B : List Bool)
    (hG : I.2.Connected)
    (hdisj : Disjoint {w : Fin I.1 | A.getD w.1 false = true}
      {w : Fin I.1 | B.getD w.1 false = true})
    (hlink : IsLinked I.2 {w : Fin I.1 | A.getD w.1 false = true}
      {w : Fin I.1 | B.getD w.1 false = true})
    (hsat : IsSaturated I.2 {w : Fin I.1 | A.getD w.1 false = true}
      {w : Fin I.1 | B.getD w.1 false = true}) :
    noSelfConflictBit I A B = true ↔
      ∀ u v : Fin I.1,
        u ∈ ({w : Fin I.1 | A.getD w.1 false = true} ∪
          {w : Fin I.1 | B.getD w.1 false = true})ᶜ →
        v ∈ ({w : Fin I.1 | A.getD w.1 false = true} ∪
          {w : Fin I.1 | B.getD w.1 false = true})ᶜ →
        equivAB I.2 {w : Fin I.1 | A.getD w.1 false = true}
          {w : Fin I.1 | B.getD w.1 false = true} u v →
        ({u, v} : Set (Fin I.1)) ∉
          mfs I.2 {w : Fin I.1 | A.getD w.1 false = true}
            {w : Fin I.1 | B.getD w.1 false = true} := by
  rw [noSelfConflictBit_def, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, not_exists, not_and]
  constructor
  · intro hno u v _ _ heq hmfs
    exact hno u.1 u.2 v.1 v.2 ((mfsPairBit_eq_true_iff I A B hG hdisj hlink hsat u v).mpr hmfs)
      ((equivABBit_eq_true_iff I A B u v).mpr heq)
  · intro hno u hu v hv hmfs heq
    have hm := (mfsPairBit_eq_true_iff I A B hG hdisj hlink hsat ⟨u, hu⟩ ⟨v, hv⟩).mp hmfs
    have he := (equivABBit_eq_true_iff I A B ⟨u, hu⟩ ⟨v, hv⟩).mp heq
    have he' := (equivAB_iff).mp he
    exact hno ⟨u, hu⟩ ⟨v, hv⟩ he'.1 he'.2.1 he hm

private lemma pnoSelfConflictBit {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fI : α → SimpleGraph.FinGraph} {fA fB : α → List Bool}
    (hI : ComputableInPolyTime ea SimpleGraph.encodeFinGraph fI)
    (hA : ComputableInPolyTime ea (id : List Bool → List Bool) fA)
    (hB : ComputableInPolyTime ea (id : List Bool → List Bool) fB) :
    ComputableInPolyTime ea encodeBool (fun a ↦ noSelfConflictBit (fI a) (fA a) (fB a)) := by
  let encU := encodeProdList ea unaryUnit
  let encV := encodeProdList encU unaryUnit
  have hIV : ComputableInPolyTime encV SimpleGraph.encodeFinGraph (fun q ↦ fI q.1.1) :=
    pfst.comp (pfst.comp hI)
  have hAV : ComputableInPolyTime encV (id : List Bool → List Bool) (fun q ↦ fA q.1.1) :=
    pfst.comp (pfst.comp hA)
  have hBV : ComputableInPolyTime encV (id : List Bool → List Bool) (fun q ↦ fB q.1.1) :=
    pfst.comp (pfst.comp hB)
  have hpair := (pmfsPairBit hIV hAV hBV (pfst.comp psnd) psnd).and
    (pequivABBit hIV hAV hBV (pfst.comp psnd) psnd)
  exact ((hI.comp computableInPolyTime_numVertices_finGraph).exists_lt
    (((pfst.comp hI).comp computableInPolyTime_numVertices_finGraph).exists_lt
      hpair)).not.of_eq fun _ ↦ rfl

/-- Vertex-level conflict graph on `Fin I.1` lifting `equivGraph` by making non-equivalent
vertices `u, v ∉ A ∪ B` adjacent iff their classes share a minimal forbidden pair. -/
noncomputable def conflictGraph (I : SimpleGraph.FinGraph) (A B : List Bool) :
    SimpleGraph (Fin I.1) where
  Adj u v :=
    A.getD u.1 false = false ∧ B.getD u.1 false = false ∧
      A.getD v.1 false = false ∧ B.getD v.1 false = false ∧
      equivABBit I A B u.1 v.1 = false ∧
      ∃ u' v' : Fin I.1,
        equivABBit I A B u.1 u'.1 = true ∧
        equivABBit I A B v.1 v'.1 = true ∧
        mfsPairBit I A B u'.1 v'.1 = true
  symm := ⟨fun u v ⟨huA, huB, hvA, hvB, hneq, u', v', hu', hv', hmfs⟩ ↦ by
    refine ⟨hvA, hvB, huA, huB, ?_, v', u', hv', hu', ?_⟩
    · rw [Bool.eq_false_iff, ne_eq, equivABBit_eq_true_iff] at hneq ⊢
      exact fun h ↦ hneq (equivAB_symm h)
    · rwa [mfsPairBit_comm]⟩
  loopless := ⟨fun u ⟨huA, huB, _, _, hneq, _⟩ ↦ by
    have hT : equivABBit I A B u.1 u.1 = true :=
      (equivABBit_eq_true_iff I A B u u).mpr
        (equivAB_refl (mem_compl_union_iff_bits.mpr ⟨huA, huB⟩))
    exact Bool.noConfusion (hneq.symm.trans hT)⟩

/-- Definitional unfolding of `conflictGraph`. -/
lemma conflictGraph_def (I : SimpleGraph.FinGraph) (A B : List Bool) :
    (conflictGraph I A B).Adj = fun u v ↦
      A.getD u.1 false = false ∧ B.getD u.1 false = false ∧
        A.getD v.1 false = false ∧ B.getD v.1 false = false ∧
        equivABBit I A B u.1 v.1 = false ∧
        ∃ u' v' : Fin I.1,
          equivABBit I A B u.1 u'.1 = true ∧
          equivABBit I A B v.1 v'.1 = true ∧
          mfsPairBit I A B u'.1 v'.1 = true := by
  rfl

/-- Adjacency characterization for `conflictGraph`. -/
@[simp]
theorem conflictGraph_adj (I : SimpleGraph.FinGraph) (A B : List Bool) (u v : Fin I.1) :
    (conflictGraph I A B).Adj u v ↔
      A.getD u.1 false = false ∧ B.getD u.1 false = false ∧
        A.getD v.1 false = false ∧ B.getD v.1 false = false ∧
        equivABBit I A B u.1 v.1 = false ∧
        ∃ u' v' : Fin I.1,
          equivABBit I A B u.1 u'.1 = true ∧
          equivABBit I A B v.1 v'.1 = true ∧
          mfsPairBit I A B u'.1 v'.1 = true :=
  Iff.rfl

/-- `SimpleGraph.FinGraph` wrapper for `conflictGraph`. -/
noncomputable abbrev conflictFinGraph (I : SimpleGraph.FinGraph) (A B : List Bool) :
    SimpleGraph.FinGraph :=
  ⟨I.1, conflictGraph I A B⟩

private noncomputable def conflictAdjBit (I : SimpleGraph.FinGraph) (A B : List Bool)
    (u v : ℕ) : Bool :=
  !(A.getD u false) && !(B.getD u false) &&
    !(A.getD v false) && !(B.getD v false) && !(equivABBit I A B u v) &&
    (List.range I.1).any fun u' ↦ equivABBit I A B u u' &&
      (List.range I.1).any fun v' ↦ equivABBit I A B v v' && mfsPairBit I A B u' v'

private lemma conflictAdjBit_eq_decide (I : SimpleGraph.FinGraph) (A B : List Bool)
    (u v : Fin I.1) :
    conflictAdjBit I A B u.1 v.1 =
      let _ := Classical.decRel (conflictGraph I A B).Adj
      decide ((conflictGraph I A B).Adj u v) := by
  classical
  apply Bool.eq_iff_iff.mpr
  simp only [conflictAdjBit, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true,
    List.mem_range, decide_eq_true_eq, conflictGraph_adj]
  exact ⟨fun ⟨⟨⟨⟨⟨huA, huB⟩, hvA⟩, hvB⟩, hneq⟩, u', hu', huu', v', hv', hvv', hmfs⟩ ↦
      ⟨huA, huB, hvA, hvB, hneq, ⟨u', hu'⟩, ⟨v', hv'⟩, huu', hvv', hmfs⟩,
    fun ⟨huA, huB, hvA, hvB, hneq, u', v', huu', hvv', hmfs⟩ ↦
      ⟨⟨⟨⟨⟨huA, huB⟩, hvA⟩, hvB⟩, hneq⟩, u'.1, u'.2, huu', v'.1, v'.2, hvv', hmfs⟩⟩

private lemma pconflictFinGraph {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fI : α → SimpleGraph.FinGraph} {fA fB : α → List Bool}
    (hI : ComputableInPolyTime ea SimpleGraph.encodeFinGraph fI)
    (hA : ComputableInPolyTime ea (id : List Bool → List Bool) fA)
    (hB : ComputableInPolyTime ea (id : List Bool → List Bool) fB) :
    ComputableInPolyTime ea SimpleGraph.encodeFinGraph
      (fun a ↦ conflictFinGraph (fI a) (fA a) (fB a)) := by
  let encV := encodeProdList (encodeProdList ea unaryUnit) unaryUnit
  let encU' := encodeProdList encV unaryUnit
  let encV' := encodeProdList encU' unaryUnit
  have hIV' : ComputableInPolyTime encV' SimpleGraph.encodeFinGraph (fun q ↦ fI q.1.1.1.1) :=
    pfst.comp (pfst.comp (pfst.comp (pfst.comp hI)))
  have hAV' : ComputableInPolyTime encV' (id : List Bool → List Bool) (fun q ↦ fA q.1.1.1.1) :=
    pfst.comp (pfst.comp (pfst.comp (pfst.comp hA)))
  have hBV' : ComputableInPolyTime encV' (id : List Bool → List Bool) (fun q ↦ fB q.1.1.1.1) :=
    pfst.comp (pfst.comp (pfst.comp (pfst.comp hB)))
  have hExV' := ((pfst.comp (pfst.comp (pfst.comp hI))).comp
    computableInPolyTime_numVertices_finGraph).exists_lt
    ((pequivABBit hIV' hAV' hBV' (pfst.comp (pfst.comp psnd)) psnd).and
      (pmfsPairBit hIV' hAV' hBV' (pfst.comp psnd) psnd))
  have hIV : ComputableInPolyTime encV SimpleGraph.encodeFinGraph (fun q ↦ fI q.1.1) :=
    pfst.comp (pfst.comp hI)
  have hAV : ComputableInPolyTime encV (id : List Bool → List Bool) (fun q ↦ fA q.1.1) :=
    pfst.comp (pfst.comp hA)
  have hBV : ComputableInPolyTime encV (id : List Bool → List Bool) (fun q ↦ fB q.1.1) :=
    pfst.comp (pfst.comp hB)
  have huV : ComputableInPolyTime encV unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hExU' := (hIV.comp computableInPolyTime_numVertices_finGraph).exists_lt
    ((pequivABBit (pfst.comp hIV) (pfst.comp hAV) (pfst.comp hBV) (pfst.comp huV) psnd).and hExV')
  have hbit : ComputableInPolyTime encV encodeBool
      (fun q ↦ conflictAdjBit (fI q.1.1) (fA q.1.1) (fB q.1.1) q.1.2 q.2) :=
    ((((((pgetD hAV huV).not.and (pgetD hBV huV).not).and (pgetD hAV psnd).not).and
      (pgetD hBV psnd).not).and (pequivABBit hIV hAV hBV huV psnd).not).and hExU').of_eq
      fun _ ↦ rfl
  exact computableInPolyTime_finGraph_of_bit (hI.comp computableInPolyTime_numVertices_finGraph)
    hbit fun x u v ↦ conflictAdjBit_eq_decide (fI x) (fA x) (fB x) u v

private lemma conflictGraph_adj_iff_equivGraph_adj (I : SimpleGraph.FinGraph) (A B : List Bool)
    (hG : I.2.Connected)
    (hdisj : Disjoint {w : Fin I.1 | A.getD w.1 false = true}
      {w : Fin I.1 | B.getD w.1 false = true})
    (hlink : IsLinked I.2 {w : Fin I.1 | A.getD w.1 false = true}
      {w : Fin I.1 | B.getD w.1 false = true})
    (hsat : IsSaturated I.2 {w : Fin I.1 | A.getD w.1 false = true}
      {w : Fin I.1 | B.getD w.1 false = true})
    {u v : Fin I.1}
    (hu : u ∈ ({w : Fin I.1 | A.getD w.1 false = true} ∪
      {w : Fin I.1 | B.getD w.1 false = true})ᶜ)
    (hv : v ∈ ({w : Fin I.1 | A.getD w.1 false = true} ∪
      {w : Fin I.1 | B.getD w.1 false = true})ᶜ) :
    (conflictGraph I A B).Adj u v ↔
      (equivGraph I.2 {w : Fin I.1 | A.getD w.1 false = true}
        {w : Fin I.1 | B.getD w.1 false = true}).Adj
        (Quotient.mk (equivABSetoid I.2 _ _) ⟨u, hu⟩)
        (Quotient.mk (equivABSetoid I.2 _ _) ⟨v, hv⟩) := by
  obtain ⟨huA, huB⟩ := mem_compl_union_iff_bits.mp hu
  obtain ⟨hvA, hvB⟩ := mem_compl_union_iff_bits.mp hv
  rw [conflictGraph_adj, equivGraph_adj_mk_iff]
  constructor
  · rintro ⟨-, -, -, -, hneq, u', v', huu', hvv', hmfs⟩
    have huu'' := (equivABBit_eq_true_iff I A B u u').mp huu'
    have hvv'' := (equivABBit_eq_true_iff I A B v v').mp hvv'
    exact ⟨fun heq ↦ Bool.noConfusion
        (hneq.symm.trans ((equivABBit_eq_true_iff I A B u v).mpr heq)),
      ⟨u', ((equivAB_iff).mp huu'').2.1⟩, ⟨v', ((equivAB_iff).mp hvv'').2.1⟩, huu'', hvv'',
      (mfsPairBit_eq_true_iff I A B hG hdisj hlink hsat u' v').mp hmfs⟩
  · rintro ⟨hneq, u', v', huu', hvv', hmfs⟩
    exact ⟨huA, huB, hvA, hvB, Bool.eq_false_iff.mpr fun hT ↦
      hneq ((equivABBit_eq_true_iff I A B u v).mp hT),
      u'.1, v'.1, (equivABBit_eq_true_iff I A B u u'.1).mpr huu',
      (equivABBit_eq_true_iff I A B v v'.1).mpr hvv',
      (mfsPairBit_eq_true_iff I A B hG hdisj hlink hsat u'.1 v'.1).mpr hmfs⟩

/-- Exact bipartiteness equivalence between the vertex-level conflict graph `conflictFinGraph` and
the quotient conflict graph `equivGraph` under standing hypotheses. -/
theorem conflictFinGraph_isBipartite_iff (I : SimpleGraph.FinGraph) (A B : List Bool)
    (hG : I.2.Connected)
    (hdisj : Disjoint {w : Fin I.1 | A.getD w.1 false = true}
      {w : Fin I.1 | B.getD w.1 false = true})
    (hlink : IsLinked I.2 {w : Fin I.1 | A.getD w.1 false = true}
      {w : Fin I.1 | B.getD w.1 false = true})
    (hsat : IsSaturated I.2 {w : Fin I.1 | A.getD w.1 false = true}
      {w : Fin I.1 | B.getD w.1 false = true}) :
    (conflictFinGraph I A B).2.IsBipartite ↔
      (equivGraph I.2 {w : Fin I.1 | A.getD w.1 false = true}
        {w : Fin I.1 | B.getD w.1 false = true}).IsBipartite := by
  let Aset : Set (Fin I.1) := {w | A.getD w.1 false = true}
  let Bset : Set (Fin I.1) := {w | B.getD w.1 false = true}
  constructor
  · rintro ⟨c⟩
    refine ⟨SimpleGraph.Coloring.mk (fun q ↦ c q.out.1) fun {x y} hadj ↦ ?_⟩
    have hadj' : (equivGraph I.2 Aset Bset).Adj
        (Quotient.mk (equivABSetoid I.2 Aset Bset) x.out)
        (Quotient.mk (equivABSetoid I.2 Aset Bset) y.out) := by
      rwa [Quotient.out_eq x, Quotient.out_eq y]
    exact c.valid ((conflictGraph_adj_iff_equivGraph_adj I A B hG hdisj hlink hsat x.out.2
      y.out.2).mpr hadj')
  · rintro ⟨c⟩
    classical
    refine ⟨SimpleGraph.Coloring.mk
      (fun u ↦ if hu : u ∈ (Aset ∪ Bset)ᶜ then c (Quotient.mk (equivABSetoid I.2 Aset Bset) ⟨u, hu⟩)
        else 0) fun {u v} hadj ↦ ?_⟩
    have hu : u ∈ (Aset ∪ Bset)ᶜ := mem_compl_union_iff_bits.mpr ⟨hadj.1, hadj.2.1⟩
    have hv : v ∈ (Aset ∪ Bset)ᶜ := mem_compl_union_iff_bits.mpr ⟨hadj.2.2.1, hadj.2.2.2.1⟩
    rw [dite_eq_left hu, dite_eq_left hv]
    exact c.valid ((conflictGraph_adj_iff_equivGraph_adj I A B hG hdisj hlink hsat hu hv).mp hadj)

/-- Polynomial-time Boolean decider for linked, saturated, connected monophonic half-space
separability instances. -/
noncomputable def linkedSatSepDecider (J : SimpleGraph.FinGraphSepInstance) : Bool :=
  let A := (List.finRange J.graph.1).map J.leftSet
  let B := (List.finRange J.graph.1).map J.rightSet
  noSelfConflictBit J.graph A B &&
    Computability.isBipartiteFinGraphDecider (conflictFinGraph J.graph A B)

/-- Definitional unfolding of `linkedSatSepDecider`. -/
lemma linkedSatSepDecider_def (J : SimpleGraph.FinGraphSepInstance) :
    linkedSatSepDecider J =
      (let A := (List.finRange J.graph.1).map J.leftSet
       let B := (List.finRange J.graph.1).map J.rightSet
       noSelfConflictBit J.graph A B &&
         Computability.isBipartiteFinGraphDecider (conflictFinGraph J.graph A B)) := by
  rfl

private lemma computableInPolyTime_finGraphSep_pair :
    ComputableInPolyTime SimpleGraph.encodeFinGraphSep
      (encodeProdList SimpleGraph.encodeFinGraph
        (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)))
      (fun I : SimpleGraph.FinGraphSepInstance ↦
        (I.graph, ((List.finRange I.graph.1).map I.leftSet,
          (List.finRange I.graph.1).map I.rightSet))) :=
  (computableInPolyTime_id _).reencode fun _ ↦ rfl

/-- `linkedSatSepDecider` is computable in polynomial time under `SimpleGraph.encodeFinGraphSep`.
-/
theorem computableInPolyTime_linkedSatSepDecider :
    Computability.ComputableInPolyTime SimpleGraph.encodeFinGraphSep
      Computability.encodeBool linkedSatSepDecider := by
  let hG := computableInPolyTime_finGraphSep_pair.comp pfst
  let hA := computableInPolyTime_finGraphSep_pair.comp (psnd.comp pfst)
  let hB := computableInPolyTime_finGraphSep_pair.comp (psnd.comp psnd)
  exact ((pnoSelfConflictBit hG hA hB).and
    ((pconflictFinGraph hG hA hB).comp
      Computability.computableInPolyTime_isBipartiteFinGraph)).of_eq fun _ ↦ rfl

/-- Exactness of `linkedSatSepDecider` on connected graphs with disjoint, linked, saturated
vertex subsets `(A, B)`. -/
theorem linkedSatSepDecider_eq_true_iff (J : SimpleGraph.FinGraphSepInstance)
    (hG : J.graph.2.Connected)
    (hdisj : Disjoint {v : Fin J.graph.1 | J.leftSet v = true}
      {v : Fin J.graph.1 | J.rightSet v = true})
    (hlink : IsLinked J.graph.2 {v : Fin J.graph.1 | J.leftSet v = true}
      {v : Fin J.graph.1 | J.rightSet v = true})
    (hsat : IsSaturated J.graph.2 {v : Fin J.graph.1 | J.leftSet v = true}
      {v : Fin J.graph.1 | J.rightSet v = true}) :
    linkedSatSepDecider J = true ↔ J ∈ SimpleGraph.monophonicHalfSpaceSeparableLanguage := by
  let A := (List.finRange J.graph.1).map J.leftSet
  let B := (List.finRange J.graph.1).map J.rightSet
  have hA := set_getD_map_finRange_eq J.graph.1 J.leftSet
  have hB := set_getD_map_finRange_eq J.graph.1 J.rightSet
  have hdisj' : Disjoint {w : Fin J.graph.1 | A.getD w.1 false = true}
      {w : Fin J.graph.1 | B.getD w.1 false = true} := by rwa [hA, hB]
  have hlink' : IsLinked J.graph.2 {w : Fin J.graph.1 | A.getD w.1 false = true}
      {w : Fin J.graph.1 | B.getD w.1 false = true} := by rwa [hA, hB]
  have hsat' : IsSaturated J.graph.2 {w : Fin J.graph.1 | A.getD w.1 false = true}
      {w : Fin J.graph.1 | B.getD w.1 false = true} := by rwa [hA, hB]
  rw [linkedSatSepDecider_def]
  dsimp only
  rw [Bool.and_eq_true, noSelfConflictBit_eq_true_iff J.graph A B hG hdisj' hlink' hsat',
    Computability.isBipartiteFinGraphDecider_eq_true_iff,
    conflictFinGraph_isBipartite_iff J.graph A B hG hdisj' hlink' hsat', hA, hB,
    SimpleGraph.mem_monophonicHalfSpaceSeparableLanguage_iff,
    ← thm_linked_separability hG hdisj hlink hsat]

/-- **Theorem 6 (`content.tex`)**: `linkedSatSepDecider`
runs in polynomial time, decides `SimpleGraph.monophonicHalfSpaceSeparableLanguage` on every
connected graph with disjoint, linked, saturated sets, and places the promise language on
connected, disjoint, linked, saturated `FinGraphSepInstance`s in `Computability.InP`. -/
theorem thm_linked_separability_poly :
    Computability.ComputableInPolyTime SimpleGraph.encodeFinGraphSep
        Computability.encodeBool linkedSatSepDecider ∧
      (∀ J : SimpleGraph.FinGraphSepInstance,
        J.graph.2.Connected →
        Disjoint {v : Fin J.graph.1 | J.leftSet v = true}
          {v : Fin J.graph.1 | J.rightSet v = true} →
        IsLinked J.graph.2 {v : Fin J.graph.1 | J.leftSet v = true}
          {v : Fin J.graph.1 | J.rightSet v = true} →
        IsSaturated J.graph.2 {v : Fin J.graph.1 | J.leftSet v = true}
          {v : Fin J.graph.1 | J.rightSet v = true} →
        (linkedSatSepDecider J = true ↔ J ∈ SimpleGraph.monophonicHalfSpaceSeparableLanguage)) ∧
      Computability.InP
        (SimpleGraph.encodeFinGraphSep ∘ Subtype.val :
          {J : SimpleGraph.FinGraphSepInstance //
            J.graph.2.Connected ∧
            Disjoint {v : Fin J.graph.1 | J.leftSet v = true}
              {v : Fin J.graph.1 | J.rightSet v = true} ∧
            IsLinked J.graph.2 {v : Fin J.graph.1 | J.leftSet v = true}
              {v : Fin J.graph.1 | J.rightSet v = true} ∧
            IsSaturated J.graph.2 {v : Fin J.graph.1 | J.leftSet v = true}
              {v : Fin J.graph.1 | J.rightSet v = true}} →
          List (Bool ⊕ (Bool ⊕ Bool)))
        {J | J.1 ∈ SimpleGraph.monophonicHalfSpaceSeparableLanguage} := by
  refine ⟨computableInPolyTime_linkedSatSepDecider,
    fun J hG hdisj hlink hsat ↦ linkedSatSepDecider_eq_true_iff J hG hdisj hlink hsat, ?_⟩
  rw [Computability.inP_iff]
  refine ⟨fun J ↦ linkedSatSepDecider J.1,
    fun J ↦ (linkedSatSepDecider_eq_true_iff J.1 J.2.1 J.2.2.1 J.2.2.2.1 J.2.2.2.2).symm, ?_⟩
  rcases computableInPolyTime_iff.mp computableInPolyTime_linkedSatSepDecider with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun J ↦ M.outputsFun J.1 }⟩

/-- Negative `FinGraphSepInstance` witness on `k2JoinIndepThree` (`A = {0}`, `B = {1}`). -/
def k2JoinIndepThreeSepInstance : SimpleGraph.FinGraphSepInstance where
  graph := ⟨5, k2JoinIndepThree⟩
  leftSet i := decide (i = 0)
  rightSet i := decide (i = 1)

/-- Positive `FinGraphSepInstance` witness on `SimpleGraph.diamondGraph` (`A = {1}`, `B = {2}`).
-/
def diamondGraphSepInstance : SimpleGraph.FinGraphSepInstance where
  graph := ⟨4, SimpleGraph.diamondGraph⟩
  leftSet i := decide (i = 1)
  rightSet i := decide (i = 2)

/-- `linkedSatSepDecider` rejects `k2JoinIndepThreeSepInstance`. -/
theorem linkedSatSepDecider_k2JoinIndepThree_eq_false :
    linkedSatSepDecider k2JoinIndepThreeSepInstance = false := by
  have hw := k2JoinIndepThree_linked_separability_witness
  have h0 : {v : Fin 5 | decide (v = 0) = true} = ({0} : Set (Fin 5)) := by ext; simp
  have h1 : {v : Fin 5 | decide (v = 1) = true} = ({1} : Set (Fin 5)) := by ext; simp
  apply Bool.eq_false_iff.mpr
  intro hT
  have hiff := linkedSatSepDecider_eq_true_iff k2JoinIndepThreeSepInstance hw.1
    (by dsimp [k2JoinIndepThreeSepInstance]; rw [h0, h1]; exact hw.2.1)
    (by dsimp [k2JoinIndepThreeSepInstance]; rw [h0, h1]; exact hw.2.2.1)
    (by dsimp [k2JoinIndepThreeSepInstance]; rw [h0, h1]; exact hw.2.2.2.1)
  have hsep := (SimpleGraph.mem_monophonicHalfSpaceSeparableLanguage_iff).mp (hiff.mp hT)
  dsimp [k2JoinIndepThreeSepInstance] at hsep
  rw [h0, h1] at hsep
  exact hw.2.2.2.2.2.2 hsep

/-- `linkedSatSepDecider` accepts `diamondGraphSepInstance`. -/
theorem linkedSatSepDecider_diamondGraph_eq_true :
    linkedSatSepDecider diamondGraphSepInstance = true := by
  have hw := diamondGraph_one_two_separable_witness
  have h1 : {v : Fin 4 | decide (v = 1) = true} = ({1} : Set (Fin 4)) := by ext; simp
  have h2 : {v : Fin 4 | decide (v = 2) = true} = ({2} : Set (Fin 4)) := by ext; simp
  have hiff := linkedSatSepDecider_eq_true_iff diamondGraphSepInstance hw.1
    (by dsimp [diamondGraphSepInstance]; rw [h1, h2]; exact hw.2.1)
    (by dsimp [diamondGraphSepInstance]; rw [h1, h2]; exact hw.2.2.1)
    (by dsimp [diamondGraphSepInstance]; rw [h1, h2]; exact hw.2.2.2.1)
  refine hiff.mpr (SimpleGraph.mem_monophonicHalfSpaceSeparableLanguage_iff.mpr ?_)
  dsimp [diamondGraphSepInstance]
  rw [h1, h2]
  exact hw.2.2.2.2.2.2.2.2

end LinkedSeparabilityPoly

end Papers.arxiv_2404_17564
