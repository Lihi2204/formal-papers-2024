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

public import Papers.arxiv_2404_17564.ComponentReduction
public import Papers.arxiv_2404_17564.LinkedSepPoly
public import Papers.arxiv_2404_17564.ShortestPathPoly

import PaperLib.Combinatorics.GraphConvexity.MonophonicStructure
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Connected Monophonic Half-Space Separation

This module formalizes the connected-component half-space separation decider `connectedSepDecider`
from Section 3 (`content.tex` lines 165–184) of Mohammed Elaroussi, Lhouari Nourine, and Simon
Vilmin, *"Half-space separation in monophonic convexity"* (`arXiv:2404.17564v3`), on canonical
`SimpleGraph.FinGraphSepInstance` carriers under standard Lean axioms:

1. **Shortest-path split saturation decider (`splitStepBit`)**:
   - Given a connected finite graph `I`, convex hull bit-vectors `(A, B)`, endpoints `a, b`, and a
     split index `t < bfsDist I a b`, `splitStepBit` forms the prefix/suffix unions along
     `canonicalShortestWalk`, computes their monophonic hulls and saturation `(As, Bs)`, verifies
     disjointness, and calls `linkedSatSepDecider`.
   - `splitStepBit_eq_true_iff`: exact equivalence with
     `I.2.AreMonophonicHalfSpaceSeparable (hull (A ∪ prefix)) (hull (B ∪ suffix))`.
2. **Connected half-space separation decider (`connectedSepDecider`)**:
   - Handles empty/overlapping hull boundary cases, searches `a ∈ hull A`, `b ∈ hull B`, and
     split index `t < bfsDist I a b`.
   - `computableInPolyTime_connectedSepDecider` and `connectedSepDecider_eq_true_iff`.

## Main declarations

- `Papers.arxiv_2404_17564.splitStepBit`
- `Papers.arxiv_2404_17564.splitStepBit_eq_true_iff`
- `Papers.arxiv_2404_17564.connectedSepDecider`
- `Papers.arxiv_2404_17564.computableInPolyTime_connectedSepDecider`
- `Papers.arxiv_2404_17564.connectedSepDecider_eq_true_iff`

## Source correspondence

Corresponds to `content.tex` (§3 lines 163–184).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_17564

section ConnectedSepAlgorithm

open Computability

section LocalPolyHelpers
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma pgetD {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma reencode_out {α β γ αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {ec : γ → List βΓ} {f : α → β} {g : α → γ}
    (hf : ComputableInPolyTime ea eb f) (heq : ∀ x, ec (g x) = eb (f x)) :
    ComputableInPolyTime ea ec g := by
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun a }⟩

private lemma pmonophonicHullList {fI : α → SimpleGraph.FinGraph} {fS : α → List Bool}
    (hI : ComputableInPolyTime ea SimpleGraph.encodeFinGraph fI)
    (hS : ComputableInPolyTime ea (id : List Bool → List Bool) fS) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ SimpleGraph.monophonicHullList (fI x) (fS x)) :=
  (hI.prodMk hS).comp SimpleGraph.computableInPolyTime_monophonicHullList

private lemma pbfsDist {fI : α → SimpleGraph.FinGraph} {fu fv : α → ℕ}
    (hI : ComputableInPolyTime ea SimpleGraph.encodeFinGraph fI)
    (hu : ComputableInPolyTime ea unaryUnit fu)
    (hv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ bfsDist (fI x) (fu x) (fv x)) :=
  ((hI.prodMk hu).prodMk hv).comp computableInPolyTime_bfsDist

private lemma pshortestPathPrefixList {fI : α → SimpleGraph.FinGraph} {fa fb ft : α → ℕ}
    (hI : ComputableInPolyTime ea SimpleGraph.encodeFinGraph fI)
    (ha : ComputableInPolyTime ea unaryUnit fa)
    (hb : ComputableInPolyTime ea unaryUnit fb)
    (ht : ComputableInPolyTime ea unaryUnit ft) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ shortestPathPrefixList (fI x) (fa x) (fb x) (ft x)) :=
  (((hI.prodMk ha).prodMk hb).prodMk ht).comp computableInPolyTime_shortestPathPrefixList

private lemma psaturationList {fI : α → SimpleGraph.FinGraph} {fA fB : α → List Bool}
    (hI : ComputableInPolyTime ea SimpleGraph.encodeFinGraph fI)
    (hA : ComputableInPolyTime ea (id : List Bool → List Bool) fA)
    (hB : ComputableInPolyTime ea (id : List Bool → List Bool) fB) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ saturationList (fI x) (fA x) (fB x)) :=
  (hI.prodMk (hA.prodMk hB)).comp computableInPolyTime_saturationList

private lemma map_finRange_getD_eq {n : ℕ} {L : List Bool} (hlen : L.length = n) :
    (List.finRange n).map (fun v : Fin n ↦ L.getD v.1 false) = L := by
  refine List.ext_getElem (by simp [hlen]) fun i hi₁ _ ↦ ?_
  have hi : i < n := by simpa using hi₁
  simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

private lemma pmkFinGraphSepInstance
    {fI : α → SimpleGraph.FinGraph} {fA fB : α → List Bool}
    (hI : ComputableInPolyTime ea SimpleGraph.encodeFinGraph fI)
    (hA : ComputableInPolyTime ea (id : List Bool → List Bool) fA)
    (hB : ComputableInPolyTime ea (id : List Bool → List Bool) fB)
    (hlenA : ∀ x, (fA x).length = (fI x).1)
    (hlenB : ∀ x, (fB x).length = (fI x).1) :
    ComputableInPolyTime ea SimpleGraph.encodeFinGraphSep
      (fun x ↦ ⟨fI x, (fun v ↦ (fA x).getD v.1 false), (fun v ↦ (fB x).getD v.1 false)⟩) := by
  refine reencode_out (hI.prodMk (hA.prodMk hB)) fun x ↦ ?_
  rw [SimpleGraph.encodeFinGraphSep_def]
  exact congrArg (encodeProdList SimpleGraph.encodeFinGraph
      (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)))
    (Prod.ext rfl (Prod.ext
      (map_finRange_getD_eq (hlenA x))
      (map_finRange_getD_eq (hlenB x))))

private lemma plistDisjoint [Finite αΓ]
    {fn : α → ℕ} {fA fB : α → List Bool}
    (hn : ComputableInPolyTime ea unaryUnit fn)
    (hA : ComputableInPolyTime ea (id : List Bool → List Bool) fA)
    (hB : ComputableInPolyTime ea (id : List Bool → List Bool) fB) :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ !((List.range (fn x)).any fun v ↦ (fA x).getD v false && (fB x).getD v false)) :=
  (hn.exists_lt ((pgetD (pfst.comp hA) psnd).and (pgetD (pfst.comp hB) psnd))).not

end LocalPolyHelpers

private lemma list_range_any_and_not_eq_disjoint {n : ℕ} {A B : List Bool} :
    (!((List.range n).any fun v ↦ A.getD v false && B.getD v false)) = true ↔
      Disjoint {v : Fin n | A.getD v.1 false = true} {v : Fin n | B.getD v.1 false = true} := by
  rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Set.disjoint_left]
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, not_exists, not_and,
    Set.mem_ofPred_eq]
  exact ⟨fun h v hvA hvB ↦ h v.1 v.2 hvA hvB, fun h v hv hvA hvB ↦ @h ⟨v, hv⟩ hvA hvB⟩

private lemma walk_take_length_support {V : Type*} {G : SimpleGraph V} {a b : V} (p : G.Walk a b) :
    {x : V | x ∈ (p.take p.length).support} = {x : V | x ∈ p.support} := by
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hx
    obtain ⟨r, rfl, hr⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
    rw [SimpleGraph.Walk.take_length, Nat.min_self] at hr
    rw [p.take_getVert, Nat.min_eq_right hr]
    exact p.getVert_mem_support r
  · intro hx
    obtain ⟨r, rfl, hr⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
    have hm := (p.take p.length).getVert_mem_support r
    rwa [p.take_getVert, Nat.min_eq_right hr] at hm

/-- Shortest-path split test: given `I`, hull bit-vectors `(A, B)`, endpoints `(a, b)`, and split
index `t`, forms `A ∪ prefix_t` and `B ∪ suffix_t` along `canonicalShortestWalk`, takes monophonic
hulls and saturation `(As, Bs)`, checks disjointness, and invokes `linkedSatSepDecider`. -/
noncomputable def splitStepBit (I : SimpleGraph.FinGraph) (A B : List Bool) (a b t : ℕ) : Bool :=
  let pref := shortestPathPrefixList I a b t
  let full := shortestPathPrefixList I a b (bfsDist I a b)
  let suff := (List.range I.1).map fun v ↦ full.getD v false && !(pref.getD v false)
  let A0 := (List.range I.1).map fun v ↦ A.getD v false || pref.getD v false
  let B0 := (List.range I.1).map fun v ↦ B.getD v false || suff.getD v false
  let At := SimpleGraph.monophonicHullList I A0
  let Bt := SimpleGraph.monophonicHullList I B0
  let As := saturationList I At Bt
  let Bs := saturationList I Bt At
  !((List.range I.1).any fun v ↦ As.getD v false && Bs.getD v false) &&
    linkedSatSepDecider ⟨I, (fun v ↦ As.getD v.1 false), (fun v ↦ Bs.getD v.1 false)⟩

/-- Definitional unfolding of `splitStepBit`. -/
lemma splitStepBit_def (I : SimpleGraph.FinGraph) (A B : List Bool) (a b t : ℕ) :
    splitStepBit I A B a b t =
      (let pref := shortestPathPrefixList I a b t
       let full := shortestPathPrefixList I a b (bfsDist I a b)
       let suff := (List.range I.1).map fun v ↦ full.getD v false && !(pref.getD v false)
       let A0 := (List.range I.1).map fun v ↦ A.getD v false || pref.getD v false
       let B0 := (List.range I.1).map fun v ↦ B.getD v false || suff.getD v false
       let At := SimpleGraph.monophonicHullList I A0
       let Bt := SimpleGraph.monophonicHullList I B0
       let As := saturationList I At Bt
       let Bs := saturationList I Bt At
       !((List.range I.1).any fun v ↦ As.getD v false && Bs.getD v false) &&
         linkedSatSepDecider ⟨I, (fun v ↦ As.getD v.1 false), (fun v ↦ Bs.getD v.1 false)⟩) := by
  rfl

private lemma psplitStepBit {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fI : α → SimpleGraph.FinGraph} {fA fB : α → List Bool} {fa fb ft : α → ℕ}
    (hI : ComputableInPolyTime ea SimpleGraph.encodeFinGraph fI)
    (hA : ComputableInPolyTime ea (id : List Bool → List Bool) fA)
    (hB : ComputableInPolyTime ea (id : List Bool → List Bool) fB)
    (ha : ComputableInPolyTime ea unaryUnit fa)
    (hb : ComputableInPolyTime ea unaryUnit fb)
    (ht : ComputableInPolyTime ea unaryUnit ft) :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ splitStepBit (fI x) (fA x) (fB x) (fa x) (fb x) (ft x)) := by
  have hn := hI.comp computableInPolyTime_numVertices_finGraph
  have hpref := pshortestPathPrefixList hI ha hb ht
  have hfull := pshortestPathPrefixList hI ha hb (pbfsDist hI ha hb)
  have hsuff : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ (List.range (fI x).1).map fun v ↦
        (shortestPathPrefixList (fI x) (fa x) (fb x) (bfsDist (fI x) (fa x) (fb x))).getD v
            false &&
          !((shortestPathPrefixList (fI x) (fa x) (fb x) (ft x)).getD v false)) :=
    hn.build_bool_list
      ((pgetD (pfst.comp hfull) psnd).and (pgetD (pfst.comp hpref) psnd).not)
  have hA0 : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ (List.range (fI x).1).map fun v ↦
        (fA x).getD v false ||
          (shortestPathPrefixList (fI x) (fa x) (fb x) (ft x)).getD v false) :=
    hn.build_bool_list ((pgetD (pfst.comp hA) psnd).or (pgetD (pfst.comp hpref) psnd))
  have hB0 : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ (List.range (fI x).1).map fun v ↦
        (fB x).getD v false ||
          ((List.range (fI x).1).map fun w ↦
            (shortestPathPrefixList (fI x) (fa x) (fb x) (bfsDist (fI x) (fa x) (fb x))).getD w
                false &&
              !((shortestPathPrefixList (fI x) (fa x) (fb x) (ft x)).getD w false)).getD v false) :=
    hn.build_bool_list ((pgetD (pfst.comp hB) psnd).or (pgetD (pfst.comp hsuff) psnd))
  have hAt := pmonophonicHullList hI hA0
  have hBt := pmonophonicHullList hI hB0
  have hAs := psaturationList hI hAt hBt
  have hBs := psaturationList hI hBt hAt
  have hdisj := plistDisjoint hn hAs hBs
  have hdec := (pmkFinGraphSepInstance hI hAs hBs (fun x ↦ length_saturationList _ _ _)
    (fun x ↦ length_saturationList _ _ _)).comp computableInPolyTime_linkedSatSepDecider
  exact (hdisj.and hdec).of_eq fun _ ↦ rfl

/-- Exact characterization of `splitStepBit` against the split hulls along
`canonicalShortestWalk` for every split index `t < bfsDist I a.1 b.1`. -/
theorem splitStepBit_eq_true_iff (I : SimpleGraph.FinGraph) (A B : List Bool)
    (hG : I.2.Connected) (a b : Fin I.1) {t : ℕ} (ht_dist : t < bfsDist I a.1 b.1) :
    splitStepBit I A B a.1 b.1 t = true ↔
      I.2.AreMonophonicHalfSpaceSeparable
        (I.2.monophonicHull ({v : Fin I.1 | A.getD v.1 false = true} ∪
          {v : Fin I.1 | v ∈ ((canonicalShortestWalk I (hG a b)).take t).support}))
        (I.2.monophonicHull ({v : Fin I.1 | B.getD v.1 false = true} ∪
          {v : Fin I.1 | v ∈ ((canonicalShortestWalk I (hG a b)).drop (t + 1)).support})) := by
  have hreach := hG a b
  let p := canonicalShortestWalk I hreach
  have hp : p.length = I.2.dist a b := canonicalShortestWalk_length I hreach
  have hdist : bfsDist I a.1 b.1 = p.length := (bfsDist_eq_dist I hreach).trans hp.symm
  have ht : t < p.length := hdist ▸ ht_dist
  let pref := shortestPathPrefixList I a.1 b.1 t
  let full := shortestPathPrefixList I a.1 b.1 (bfsDist I a.1 b.1)
  let suff := (List.range I.1).map fun v ↦ full.getD v false && !(pref.getD v false)
  let A0 := (List.range I.1).map fun v ↦ A.getD v false || pref.getD v false
  let B0 := (List.range I.1).map fun v ↦ B.getD v false || suff.getD v false
  let At := SimpleGraph.monophonicHullList I A0
  let Bt := SimpleGraph.monophonicHullList I B0
  let As := saturationList I At Bt
  let Bs := saturationList I Bt At
  let Aset : Set (Fin I.1) := {v : Fin I.1 | A.getD v.1 false = true}
  let Bset : Set (Fin I.1) := {v : Fin I.1 | B.getD v.1 false = true}
  let AtSet := I.2.monophonicHull (Aset ∪ {v : Fin I.1 | v ∈ (p.take t).support})
  let BtSet := I.2.monophonicHull (Bset ∪ {v : Fin I.1 | v ∈ (p.drop (t + 1)).support})
  have hpref : {v : Fin I.1 | pref.getD v.1 false = true} =
      {v : Fin I.1 | v ∈ (p.take t).support} := by
    ext v
    exact shortestPathPrefixList_getD_eq_true_iff I hreach ht.le v
  have hfull : {v : Fin I.1 | full.getD v.1 false = true} = {v : Fin I.1 | v ∈ p.support} := by
    rw [← walk_take_length_support p]
    ext v
    have h := shortestPathPrefixList_getD_eq_true_iff I hreach hdist.le v
    change (shortestPathPrefixList I a.1 b.1 (bfsDist I a.1 b.1)).getD v.1 false = true ↔
      v ∈ (p.take p.length).support
    rw [hdist] at h ⊢
    exact h
  have hsuff : {v : Fin I.1 | suff.getD v.1 false = true} =
      {v : Fin I.1 | v ∈ (p.drop (t + 1)).support} := by
    rw [shortestPathSuffix_eq_sdiff p hp ht, ← hfull, ← hpref]
    ext v
    simp only [suff, Set.mem_ofPred_eq, Set.mem_sdiff, list_getD_map_range _ v.2,
      Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
  have hA0_set : {v : Fin I.1 | A0.getD v.1 false = true} =
      Aset ∪ {v : Fin I.1 | v ∈ (p.take t).support} := by
    rw [← hpref]
    ext v
    simp [A0, Aset]
  have hB0_set : {v : Fin I.1 | B0.getD v.1 false = true} =
      Bset ∪ {v : Fin I.1 | v ∈ (p.drop (t + 1)).support} := by
    rw [← hsuff]
    ext v
    simp [B0, Bset]
  have hAt_set : {v : Fin I.1 | At.getD v.1 false = true} = AtSet := by
    ext v
    rw [Set.mem_ofPred_eq, ← SimpleGraph.mem_monophonicHull_iff_monophonicHullList_getD, hA0_set]
  have hBt_set : {v : Fin I.1 | Bt.getD v.1 false = true} = BtSet := by
    ext v
    rw [Set.mem_ofPred_eq, ← SimpleGraph.mem_monophonicHull_iff_monophonicHullList_getD, hB0_set]
  have hAs_set : {v : Fin I.1 | As.getD v.1 false = true} = saturation I.2 AtSet BtSet := by
    ext v
    rw [Set.mem_ofPred_eq, saturationList_getD_eq_true_iff, hAt_set, hBt_set]
  have hBs_set : {v : Fin I.1 | Bs.getD v.1 false = true} = saturation I.2 BtSet AtSet := by
    ext v
    rw [Set.mem_ofPred_eq, saturationList_getD_eq_true_iff, hAt_set, hBt_set]
  have hsplit := isLinked_split_hull I.2 Aset Bset p ht
  have hlink : IsLinked I.2 (saturation I.2 AtSet BtSet) (saturation I.2 BtSet AtSet) :=
    hsplit.1.mono (subset_saturation I.2 AtSet BtSet) (subset_saturation I.2 BtSet AtSet)
  have hsat : IsSaturated I.2 (saturation I.2 AtSet BtSet) (saturation I.2 BtSet AtSet) :=
    isSaturated_saturation I.2 AtSet BtSet
  rw [splitStepBit_def]
  dsimp only
  change (!((List.range I.1).any fun v ↦ As.getD v false && Bs.getD v false) &&
    linkedSatSepDecider ⟨I, (fun v ↦ As.getD v.1 false), (fun v ↦ Bs.getD v.1 false)⟩) =
      true ↔ I.2.AreMonophonicHalfSpaceSeparable AtSet BtSet
  rw [Bool.and_eq_true, list_range_any_and_not_eq_disjoint, hAs_set, hBs_set]
  constructor
  · rintro ⟨hdisj, hdec⟩
    have hdisj' : Disjoint {v : Fin I.1 | As.getD v.1 false = true}
        {v : Fin I.1 | Bs.getD v.1 false = true} := by rwa [hAs_set, hBs_set]
    have hlink' : IsLinked I.2 {v : Fin I.1 | As.getD v.1 false = true}
        {v : Fin I.1 | Bs.getD v.1 false = true} := by rwa [hAs_set, hBs_set]
    have hsat' : IsSaturated I.2 {v : Fin I.1 | As.getD v.1 false = true}
        {v : Fin I.1 | Bs.getD v.1 false = true} := by rwa [hAs_set, hBs_set]
    have hmem := (linkedSatSepDecider_eq_true_iff ⟨I, (fun v ↦ As.getD v.1 false),
      (fun v ↦ Bs.getD v.1 false)⟩ hG hdisj' hlink' hsat').mp hdec
    rw [SimpleGraph.mem_monophonicHalfSpaceSeparableLanguage_iff] at hmem
    dsimp only at hmem
    rw [hAs_set, hBs_set] at hmem
    exact (lem_saturation I.2 AtSet BtSet).mpr hmem
  · intro hsep
    have hsat_sep := (lem_saturation I.2 AtSet BtSet).mp hsep
    have hdisj := hsat_sep.disjoint
    refine ⟨hdisj, ?_⟩
    have hdisj' : Disjoint {v : Fin I.1 | As.getD v.1 false = true}
        {v : Fin I.1 | Bs.getD v.1 false = true} := by rwa [hAs_set, hBs_set]
    have hlink' : IsLinked I.2 {v : Fin I.1 | As.getD v.1 false = true}
        {v : Fin I.1 | Bs.getD v.1 false = true} := by rwa [hAs_set, hBs_set]
    have hsat' : IsSaturated I.2 {v : Fin I.1 | As.getD v.1 false = true}
        {v : Fin I.1 | Bs.getD v.1 false = true} := by rwa [hAs_set, hBs_set]
    refine (linkedSatSepDecider_eq_true_iff ⟨I, (fun v ↦ As.getD v.1 false),
      (fun v ↦ Bs.getD v.1 false)⟩ hG hdisj' hlink' hsat').mpr ?_
    rw [SimpleGraph.mem_monophonicHalfSpaceSeparableLanguage_iff]
    dsimp only
    rwa [hAs_set, hBs_set]

/-- Polynomial-time decider for monophonic half-space separability on connected graphs
(`content.tex` lines 163–184). -/
noncomputable def connectedSepDecider (J : SimpleGraph.FinGraphSepInstance) : Bool :=
  let I := J.graph
  let A := SimpleGraph.monophonicHullList I ((List.finRange I.1).map J.leftSet)
  let B := SimpleGraph.monophonicHullList I ((List.finRange I.1).map J.rightSet)
  let hasA := (List.range I.1).any fun v ↦ A.getD v false
  let hasB := (List.range I.1).any fun v ↦ B.getD v false
  let disjAB := !((List.range I.1).any fun v ↦ A.getD v false && B.getD v false)
  !(hasA && hasB) ||
    (disjAB &&
      (List.range I.1).any fun a ↦
        A.getD a false &&
          (List.range I.1).any fun b ↦
            B.getD b false &&
              (List.range (bfsDist I a b)).any fun t ↦ splitStepBit I A B a b t)

/-- Definitional unfolding of `connectedSepDecider`. -/
lemma connectedSepDecider_def (J : SimpleGraph.FinGraphSepInstance) :
    connectedSepDecider J =
      (let I := J.graph
       let A := SimpleGraph.monophonicHullList I ((List.finRange I.1).map J.leftSet)
       let B := SimpleGraph.monophonicHullList I ((List.finRange I.1).map J.rightSet)
       let hasA := (List.range I.1).any fun v ↦ A.getD v false
       let hasB := (List.range I.1).any fun v ↦ B.getD v false
       let disjAB := !((List.range I.1).any fun v ↦ A.getD v false && B.getD v false)
       !(hasA && hasB) ||
         (disjAB &&
           (List.range I.1).any fun a ↦
             A.getD a false &&
               (List.range I.1).any fun b ↦
                 B.getD b false &&
                   (List.range (bfsDist I a b)).any fun t ↦ splitStepBit I A B a b t)) := by
  rfl

/-- `connectedSepDecider` is computable in polynomial time under
`SimpleGraph.encodeFinGraphSep`. -/
theorem computableInPolyTime_connectedSepDecider :
    Computability.ComputableInPolyTime SimpleGraph.encodeFinGraphSep
      Computability.encodeBool connectedSepDecider := by
  have hPair : ComputableInPolyTime SimpleGraph.encodeFinGraphSep
      (encodeProdList SimpleGraph.encodeFinGraph
        (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)))
      (fun J : SimpleGraph.FinGraphSepInstance ↦
        (J.graph, ((List.finRange J.graph.1).map J.leftSet,
          (List.finRange J.graph.1).map J.rightSet))) :=
    (computableInPolyTime_id _).reencode fun _ ↦ rfl
  let hI := hPair.comp pfst
  let hN := hI.comp computableInPolyTime_numVertices_finGraph
  let hA := pmonophonicHullList hI (hPair.comp (psnd.comp pfst))
  let hB := pmonophonicHullList hI (hPair.comp (psnd.comp psnd))
  have hhasA := hN.exists_lt (pgetD (pfst.comp hA) psnd)
  have hhasB := hN.exists_lt (pgetD (pfst.comp hB) psnd)
  have hdisj := plistDisjoint hN hA hB
  let encA := encodeProdList SimpleGraph.encodeFinGraphSep unaryUnit
  let encB := encodeProdList encA unaryUnit
  have hIB : ComputableInPolyTime encB SimpleGraph.encodeFinGraph (fun q ↦ q.1.1.graph) :=
    pfst.comp (pfst.comp hI)
  have hAB : ComputableInPolyTime encB (id : List Bool → List Bool)
      (fun q ↦ SimpleGraph.monophonicHullList q.1.1.graph
        ((List.finRange q.1.1.graph.1).map q.1.1.leftSet)) :=
    pfst.comp (pfst.comp hA)
  have hBB : ComputableInPolyTime encB (id : List Bool → List Bool)
      (fun q ↦ SimpleGraph.monophonicHullList q.1.1.graph
        ((List.finRange q.1.1.graph.1).map q.1.1.rightSet)) :=
    pfst.comp (pfst.comp hB)
  have haB : ComputableInPolyTime encB unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have htEx : ComputableInPolyTime encB encodeBool
      (fun q ↦ (List.range (bfsDist q.1.1.graph q.1.2 q.2)).any fun t ↦
        splitStepBit q.1.1.graph
          (SimpleGraph.monophonicHullList q.1.1.graph
            ((List.finRange q.1.1.graph.1).map q.1.1.leftSet))
          (SimpleGraph.monophonicHullList q.1.1.graph
            ((List.finRange q.1.1.graph.1).map q.1.1.rightSet))
          q.1.2 q.2 t) :=
    (pbfsDist hIB haB psnd).exists_lt
      (psplitStepBit (pfst.comp hIB) (pfst.comp hAB) (pfst.comp hBB)
        (pfst.comp haB) (pfst.comp psnd) psnd)
  have hbEx : ComputableInPolyTime encA encodeBool
      (fun q ↦ (List.range q.1.graph.1).any fun b ↦
        (SimpleGraph.monophonicHullList q.1.graph
          ((List.finRange q.1.graph.1).map q.1.rightSet)).getD b false &&
          (List.range (bfsDist q.1.graph q.2 b)).any fun t ↦
            splitStepBit q.1.graph
              (SimpleGraph.monophonicHullList q.1.graph
                ((List.finRange q.1.graph.1).map q.1.leftSet))
              (SimpleGraph.monophonicHullList q.1.graph
                ((List.finRange q.1.graph.1).map q.1.rightSet))
              q.2 b t) :=
    (pfst.comp hN).exists_lt ((pgetD hBB psnd).and htEx)
  have haEx := hN.exists_lt ((pgetD (pfst.comp hA) psnd).and hbEx)
  exact ((hhasA.and hhasB).not.or (hdisj.and haEx)).of_eq fun _ ↦ rfl

/-- Exactness of `connectedSepDecider` whenever the finite graph `J.graph.2` is connected. -/
theorem connectedSepDecider_eq_true_iff (J : SimpleGraph.FinGraphSepInstance)
    (hG : J.graph.2.Connected) :
    connectedSepDecider J = true ↔ J ∈ SimpleGraph.monophonicHalfSpaceSeparableLanguage := by
  let I := J.graph
  let A := SimpleGraph.monophonicHullList I ((List.finRange I.1).map J.leftSet)
  let B := SimpleGraph.monophonicHullList I ((List.finRange I.1).map J.rightSet)
  let A0_set : Set (Fin I.1) := {v | J.leftSet v = true}
  let B0_set : Set (Fin I.1) := {v | J.rightSet v = true}
  let Aset : Set (Fin I.1) := {v | A.getD v.1 false = true}
  let Bset : Set (Fin I.1) := {v | B.getD v.1 false = true}
  have hAset : Aset = I.2.monophonicHull A0_set := by
    ext v
    rw [Set.mem_ofPred_eq, ← SimpleGraph.mem_monophonicHull_iff_monophonicHullList_getD,
      set_getD_map_finRange_eq]
  have hBset : Bset = I.2.monophonicHull B0_set := by
    ext v
    rw [Set.mem_ofPred_eq, ← SimpleGraph.mem_monophonicHull_iff_monophonicHullList_getD,
      set_getD_map_finRange_eq]
  have hhasA : (List.range I.1).any (fun v ↦ A.getD v false) = true ↔ Aset.Nonempty := by
    simp only [List.any_eq_true, List.mem_range]
    exact ⟨fun ⟨v, hv, h⟩ ↦ ⟨⟨v, hv⟩, h⟩, fun ⟨v, hv⟩ ↦ ⟨v.1, v.2, hv⟩⟩
  have hhasB : (List.range I.1).any (fun v ↦ B.getD v false) = true ↔ Bset.Nonempty := by
    simp only [List.any_eq_true, List.mem_range]
    exact ⟨fun ⟨v, hv, h⟩ ↦ ⟨⟨v, hv⟩, h⟩, fun ⟨v, hv⟩ ↦ ⟨v.1, v.2, hv⟩⟩
  rw [SimpleGraph.mem_monophonicHalfSpaceSeparableLanguage_iff,
    ← SimpleGraph.areMonophonicHalfSpaceSeparable_monophonicHull_iff I.2, ← hAset, ← hBset,
    connectedSepDecider_def]
  dsimp only
  change (!(((List.range I.1).any fun v ↦ A.getD v false) &&
      ((List.range I.1).any fun v ↦ B.getD v false)) ||
    (!((List.range I.1).any fun v ↦ A.getD v false && B.getD v false) &&
      (List.range I.1).any fun a ↦ A.getD a false &&
        (List.range I.1).any fun b ↦ B.getD b false &&
          (List.range (bfsDist I a b)).any fun t ↦ splitStepBit I A B a b t)) = true ↔
    I.2.AreMonophonicHalfSpaceSeparable Aset Bset
  by_cases hAB : (((List.range I.1).any fun v ↦ A.getD v false) &&
      ((List.range I.1).any fun v ↦ B.getD v false)) = true
  · have hAne : Aset.Nonempty := hhasA.mp (Bool.and_eq_true _ _ |>.mp hAB).1
    have hBne : Bset.Nonempty := hhasB.mp (Bool.and_eq_true _ _ |>.mp hAB).2
    rw [hAB, Bool.not_true, Bool.false_or, Bool.and_eq_true, list_range_any_and_not_eq_disjoint]
    constructor
    · rintro ⟨_, hex⟩
      simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true] at hex
      obtain ⟨a, ha, haA, b, hb, hbB, t, ht, hsplit⟩ := hex
      let a' : Fin I.1 := ⟨a, ha⟩
      let b' : Fin I.1 := ⟨b, hb⟩
      let p := canonicalShortestWalk I (hG a' b')
      have hp : p.length = I.2.dist a' b' := canonicalShortestWalk_length I (hG a' b')
      have hdist : bfsDist I a b = p.length := (bfsDist_eq_dist I (hG a' b')).trans hp.symm
      have ht' : t < p.length := hdist ▸ ht
      have hsep_split := (splitStepBit_eq_true_iff I A B hG a' b' ht).mp hsplit
      exact (areMonophonicHalfSpaceSeparable_iff_exists_split haA hbB p hp).mpr
        ⟨t, ht', hsep_split⟩
    · intro hsep
      refine ⟨hsep.disjoint, ?_⟩
      obtain ⟨a', ha'⟩ := hAne
      obtain ⟨b', hb'⟩ := hBne
      let p := canonicalShortestWalk I (hG a' b')
      have hp : p.length = I.2.dist a' b' := canonicalShortestWalk_length I (hG a' b')
      have hdist : bfsDist I a'.1 b'.1 = p.length :=
        (bfsDist_eq_dist I (hG a' b')).trans hp.symm
      obtain ⟨t, ht', hsep_split⟩ :=
        (areMonophonicHalfSpaceSeparable_iff_exists_split ha' hb' p hp).mp hsep
      have ht : t < bfsDist I a'.1 b'.1 := hdist.symm ▸ ht'
      simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true]
      exact ⟨a'.1, a'.2, ha', b'.1, b'.2, hb', t, ht,
        (splitStepBit_eq_true_iff I A B hG a' b' ht).mpr hsep_split⟩
  · have hF : (((List.range I.1).any fun v ↦ A.getD v false) &&
        ((List.range I.1).any fun v ↦ B.getD v false)) = false := Bool.eq_false_iff.mpr hAB
    rw [hF, Bool.not_false, Bool.true_or]
    refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
    rw [Bool.and_eq_false_iff] at hF
    rcases hF with hFa | hFb
    · have hAe : Aset = ∅ := Set.not_nonempty_iff_eq_empty.mp fun h ↦
        Bool.noConfusion (hFa.symm.trans (hhasA.mpr h))
      rw [hAe]
      exact areMonophonicHalfSpaceSeparable_empty_left I.2 Bset
    · have hBe : Bset = ∅ := Set.not_nonempty_iff_eq_empty.mp fun h ↦
        Bool.noConfusion (hFb.symm.trans (hhasB.mpr h))
      rw [hBe]
      exact areMonophonicHalfSpaceSeparable_empty_right I.2 Aset

end ConnectedSepAlgorithm

end Papers.arxiv_2404_17564
