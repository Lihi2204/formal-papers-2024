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

public import Papers.arxiv_2404_17564.Saturation
public import PaperLib.Combinatorics.GraphConvexity.Complexity

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Monophonic Hull, Shadow, Pre-Saturation, and Saturation

This module formalizes the polynomial-time algorithmic results for monophonic convexity and
saturation in Sections 2 and 3.2 of Mohammed Elaroussi, Lhouari Nourine, and Simon Vilmin,
*"Half-space separation in monophonic convexity"* (`arXiv:2404.17564v1`), on canonical
`SimpleGraph.FinGraph`, `SimpleGraph.FinGraphSubset`, and `SimpleGraph.FinGraphSepInstance`
carriers under standard Lean axioms:

1. **Polynomial-time monophonic hull (`content.tex` §2)**:
   - `dourado_poly` and `dourado_poly_list`: expose
     `SimpleGraph.computableInPolyTime_monophonicHullFinGraph`,
     `SimpleGraph.computableInPolyTime_monophonicHullList`, and their exact characterizations
     against `SimpleGraph.monophonicHull`.
2. **Polynomial-time monophonic shadow (`content.tex` §3.2)**:
   - `insertVertexList`, `shadowList`, `monophonicShadowFinGraph`, exact membership equivalences
     against `SimpleGraph.monophonicShadow`, and `ComputableInPolyTime` proofs.
3. **Polynomial-time pre-saturation (`content.tex` §3.2)**:
   - `quadSubsetList`, `isForbiddenQuadBit`, `mfsForcedList`, `preSaturationList`, and
     `preSaturationFinGraph`. By Duchet's Carathéodory bound (`mfs_ncard_le_four`) and descent
     (`IsForbidden.exists_mfs_subset`), the union over `X ∈ mfs G A B` of
     `⋂ x ∈ X, G.monophonicHull (insert x A)` equals the union over all forbidden quadruples
     `{x₁, x₂, x₃, x₄} ⊆ (A ∪ B)ᶜ`, eliminating minimality testing while proving exactness
     (`preSaturationList_getD_eq_true_iff`, `prop_saturation_polynomial`).
4. **Polynomial-time saturation (`content.tex` §3.2)**:
   - `satStep`, `saturationList`, and `saturationFinGraph`: iterates `(A', B') ↦ (σ(A', B'),
     σ(B', A'))` for `I.1` steps in a length-`2 * I.1` bit-vector via
     `Computability.iterUnary`, proved exact via `saturationSeq_stabilizes_card`
     (`saturationList_getD_eq_true_iff`, `cor_saturation_polynomial`) and polynomial-time
     computable (`computableInPolyTime_saturationList`, `computableInPolyTime_saturationFinGraph`,
     `computableInPolyTime_saturationFinGraphSep`).
5. **Non-vacuity witnesses**:
   - Concrete witnesses on `SimpleGraph.fiveVertexGem` and `k2JoinIndepThree` verifying strict
     pre-saturation growth and saturation preservation on bit-vector encodings.

## Main declarations

- `Papers.arxiv_2404_17564.dourado_poly`, `Papers.arxiv_2404_17564.dourado_poly_list`
- `Papers.arxiv_2404_17564.insertVertexList`, `Papers.arxiv_2404_17564.shadowList`,
  `Papers.arxiv_2404_17564.monophonicShadowFinGraph`
- `Papers.arxiv_2404_17564.shadowList_getD_eq_true_iff`,
  `Papers.arxiv_2404_17564.computableInPolyTime_shadowList`
- `Papers.arxiv_2404_17564.quadSubsetList`, `Papers.arxiv_2404_17564.isForbiddenQuadBit`,
  `Papers.arxiv_2404_17564.mfsForcedList`, `Papers.arxiv_2404_17564.preSaturationList`,
  `Papers.arxiv_2404_17564.preSaturationFinGraph`,
  `Papers.arxiv_2404_17564.prop_saturation_polynomial`
- `Papers.arxiv_2404_17564.satStep`, `Papers.arxiv_2404_17564.saturationList`,
  `Papers.arxiv_2404_17564.saturationFinGraph`,
  `Papers.arxiv_2404_17564.saturationList_getD_eq_true_iff`,
  `Papers.arxiv_2404_17564.computableInPolyTime_saturationList`,
  `Papers.arxiv_2404_17564.computableInPolyTime_saturationFinGraph`,
  `Papers.arxiv_2404_17564.cor_saturation_polynomial`

## Source correspondence

Corresponds to `content.tex` (§2 lines 137–140, §3.2 lines
360–387):
- `\label{thm:dourado-poly}`: `dourado_poly`, `dourado_poly_list`.
- `\label{prop:saturation-polynomial}`: `shadowList_getD_eq_true_iff`,
  `computableInPolyTime_shadowList`, `mfsForcedList_getD_eq_true_iff`,
  `preSaturationList_getD_eq_true_iff`, `computableInPolyTime_preSaturationList`,
  `prop_saturation_polynomial`.
- `\label{cor:saturation-polynomial}`: `saturationList_getD_eq_true_iff`,
  `computableInPolyTime_saturationList`, `computableInPolyTime_saturationFinGraph`,
  `cor_saturation_polynomial`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_17564

/-! ### 1. Local Polynomial-Time Combinators and List Indexing Helpers -/

section LocalCombinators

open Computability

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

private lemma padd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma peq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} {g : α → ℕ}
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

private lemma computableInPolyTime_numVertices_finGraph :
    ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit
      (fun I : SimpleGraph.FinGraph ↦ I.1) :=
  ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
    computableInPolyTime_isqrt_unary).of_eq fun I ↦ by
    simp [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]

private lemma computableInPolyTime_finGraphSep_pair :
    ComputableInPolyTime SimpleGraph.encodeFinGraphSep
      (encodeProdList SimpleGraph.encodeFinGraph
        (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)))
      (fun I : SimpleGraph.FinGraphSepInstance ↦
        (I.graph,
          ((List.finRange I.graph.1).map I.leftSet,
            (List.finRange I.graph.1).map I.rightSet))) :=
  (computableInPolyTime_id _).reencode fun _ ↦ rfl

private lemma pmonophonicHullList {α αΓ : Type} {ea : α → List αΓ}
    {fI : α → SimpleGraph.FinGraph} {fS : α → List Bool}
    (hI : ComputableInPolyTime ea SimpleGraph.encodeFinGraph fI)
    (hS : ComputableInPolyTime ea (id : List Bool → List Bool) fS) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ SimpleGraph.monophonicHullList (fI x) (fS x)) :=
  (hI.prodMk hS).comp SimpleGraph.computableInPolyTime_monophonicHullList

private lemma list_getD_map_range {n i : ℕ} (f : ℕ → Bool) (hi : i < n) :
    ((List.range n).map f).getD i false = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some]

private lemma list_getD_map_finRange {n : ℕ} (f : Fin n → Bool) (i : ℕ) (hi : i < n) :
    ((List.finRange n).map f).getD i false = f ⟨i, hi⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by simp [hi]), List.getElem_finRange]
  rfl

private lemma list_getD_append_left {L₁ L₂ : List Bool} {i : ℕ} (hi : i < L₁.length) :
    (L₁ ++ L₂).getD i false = L₁.getD i false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, List.getD_eq_getElem?_getD]

private lemma list_getD_append_right {L₁ L₂ : List Bool} {i : ℕ} :
    (L₁ ++ L₂).getD (L₁.length + i) false = L₂.getD i false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD]

private lemma list_getD_append_right_eq {L₁ L₂ : List Bool} {n i : ℕ} (hlen : L₁.length = n) :
    (L₁ ++ L₂).getD (n + i) false = L₂.getD i false := by
  subst hlen; exact list_getD_append_right

private lemma map_finRange_getD_eq {n : ℕ} {L : List Bool} (hlen : L.length = n) :
    (List.finRange n).map (fun v : Fin n ↦ L.getD v.1 false) = L := by
  refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_
  have hi : i < n := by simpa using hi₁
  simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

private lemma set_getD_map_finRange_eq (n : ℕ) (S : Fin n → Bool) :
    {u : Fin n | ((List.finRange n).map S).getD u.1 false = true} =
      {u : Fin n | S u = true} := by
  ext u; simp only [Set.mem_ofPred_eq]; rw [list_getD_map_finRange]

private lemma computableInPolyTime_finGraphSep_to_subset
    (f : SimpleGraph.FinGraph → List Bool → List Bool → List Bool)
    (hf_poly : ComputableInPolyTime
      (encodeProdList SimpleGraph.encodeFinGraph
        (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)))
      (id : List Bool → List Bool) (fun p ↦ f p.1 p.2.1 p.2.2))
    (hf_len : ∀ I A B, (f I A B).length = I.1) :
    ComputableInPolyTime SimpleGraph.encodeFinGraphSep SimpleGraph.encodeFinGraphSubset
      (fun x : SimpleGraph.FinGraphSepInstance ↦
        ⟨x.graph, fun v ↦
          (f x.graph ((List.finRange x.graph.1).map x.leftSet)
            ((List.finRange x.graph.1).map x.rightSet)).getD v.1 false⟩) := by
  have hraw : ComputableInPolyTime SimpleGraph.encodeFinGraphSep
      (encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool))
      (fun x : SimpleGraph.FinGraphSepInstance ↦
        (x.graph,
          f x.graph ((List.finRange x.graph.1).map x.leftSet)
            ((List.finRange x.graph.1).map x.rightSet))) :=
    (computableInPolyTime_finGraphSep_pair.comp pfst).prodMk
      (computableInPolyTime_finGraphSep_pair.comp hf_poly)
  refine reencode_out hraw fun x ↦ ?_
  rw [SimpleGraph.encodeFinGraphSubset_def]
  exact congrArg (encodeProdList SimpleGraph.encodeFinGraph id)
    (Prod.ext rfl (map_finRange_getD_eq (hf_len _ _ _)))

end LocalCombinators

/-! ### 2. Dourado et al. Polynomial-Time Monophonic Hull -/

section DouradoPoly

/-- **Polynomial-time monophonic hull (`content.tex`)**:
`SimpleGraph.monophonicHullFinGraph` is computable in polynomial time under
`SimpleGraph.encodeFinGraphSubset` and computes `I.2.monophonicHull` exactly for every
`x : SimpleGraph.FinGraphSubset`. -/
theorem dourado_poly :
    Computability.ComputableInPolyTime SimpleGraph.encodeFinGraphSubset
        SimpleGraph.encodeFinGraphSubset
        (fun x : SimpleGraph.FinGraphSubset ↦
          ⟨x.graph, SimpleGraph.monophonicHullFinGraph x.graph x.subset⟩) ∧
      ∀ (x : SimpleGraph.FinGraphSubset) (v : Fin x.graph.1),
        SimpleGraph.monophonicHullFinGraph x.graph x.subset v = true ↔
          v ∈ x.graph.2.monophonicHull {u : Fin x.graph.1 | x.subset u = true} :=
  ⟨SimpleGraph.computableInPolyTime_monophonicHullFinGraph,
    fun x v ↦ SimpleGraph.monophonicHullFinGraph_eq_true_iff x.graph x.subset v⟩

/-- List-encoded form of `\label{thm:dourado-poly}`: `SimpleGraph.monophonicHullList` is
computable in polynomial time on `SimpleGraph.FinGraph × List Bool` and agrees bitwise with
`SimpleGraph.monophonicHull`. -/
theorem dourado_poly_list :
    Computability.ComputableInPolyTime
        (Computability.encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool))
        (id : List Bool → List Bool)
        (fun p : SimpleGraph.FinGraph × List Bool ↦ SimpleGraph.monophonicHullList p.1 p.2) ∧
      ∀ (I : SimpleGraph.FinGraph) (S : List Bool) (v : Fin I.1),
        (SimpleGraph.monophonicHullList I S).getD v.1 false = true ↔
          v ∈ I.2.monophonicHull {u : Fin I.1 | S.getD u.1 false = true} :=
  ⟨SimpleGraph.computableInPolyTime_monophonicHullList,
    fun I S v ↦ (SimpleGraph.mem_monophonicHull_iff_monophonicHullList_getD I S v).symm⟩

end DouradoPoly

/-! ### 3. Polynomial-Time Monophonic Shadow (`A / B`) -/

section PolyShadow

open Computability

/-- Bit-vector encoding `insert x {u | S.getD u.1 false = true}` on `Fin I.1`. -/
noncomputable def insertVertexList (I : SimpleGraph.FinGraph) (S : List Bool) (x : ℕ) :
    List Bool :=
  (List.range I.1).map fun z ↦ S.getD z false || decide (z = x)

/-- Definitional unfolding of `insertVertexList`. -/
lemma insertVertexList_def (I : SimpleGraph.FinGraph) (S : List Bool) (x : ℕ) :
    insertVertexList I S x = (List.range I.1).map fun z ↦ S.getD z false || decide (z = x) := by
  rfl

/-- Length of `insertVertexList I S x`. -/
@[simp]
lemma length_insertVertexList (I : SimpleGraph.FinGraph) (S : List Bool) (x : ℕ) :
    (insertVertexList I S x).length = I.1 := by
  simp [insertVertexList_def]

/-- Membership characterization for `insertVertexList I S x.1`. -/
theorem insertVertexList_getD_eq_true_iff (I : SimpleGraph.FinGraph) (S : List Bool)
    (x u : Fin I.1) :
    (insertVertexList I S x.1).getD u.1 false = true ↔
      u ∈ insert x {w : Fin I.1 | S.getD w.1 false = true} := by
  rw [insertVertexList_def, list_getD_map_range _ u.2, Bool.or_eq_true, decide_eq_true_eq,
    Set.mem_insert_iff, Fin.ext_iff, or_comm]
  rfl

private lemma computableInPolyTime_insertVertexList :
    ComputableInPolyTime
      (encodeProdList (encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool))
        unaryUnit)
      (id : List Bool → List Bool)
      (fun q ↦ insertVertexList q.1.1 q.1.2 q.2) := by
  let enc0 := encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
  let enc := encodeProdList enc0 unaryUnit
  let encZ := encodeProdList enc unaryUnit
  have h0 : ComputableInPolyTime enc enc0 Prod.fst := pfst
  have hI : ComputableInPolyTime enc SimpleGraph.encodeFinGraph (fun q ↦ q.1.1) := h0.comp pfst
  have hI_Z : ComputableInPolyTime encZ SimpleGraph.encodeFinGraph (fun r ↦ r.1.1.1) :=
    pfst.comp hI
  have hS_Z : ComputableInPolyTime encZ (id : List Bool → List Bool) (fun r ↦ r.1.1.2) :=
    pfst.comp (h0.comp psnd)
  have hx_Z : ComputableInPolyTime encZ unaryUnit (fun r ↦ r.1.2) := pfst.comp psnd
  have hbody := (pgetD hS_Z psnd).or (peq psnd hx_Z)
  exact ((hI.comp computableInPolyTime_numVertices_finGraph).build_bool_list hbody).of_eq
    fun _ ↦ rfl

private lemma pinsertVertexList {α αΓ : Type} {ea : α → List αΓ}
    {fI : α → SimpleGraph.FinGraph} {fS : α → List Bool} {fx : α → ℕ}
    (hI : ComputableInPolyTime ea SimpleGraph.encodeFinGraph fI)
    (hS : ComputableInPolyTime ea (id : List Bool → List Bool) fS)
    (hx : ComputableInPolyTime ea unaryUnit fx) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun a ↦ insertVertexList (fI a) (fS a) (fx a)) :=
  ((hI.prodMk hS).prodMk hx).comp computableInPolyTime_insertVertexList

/-- Deterministic bit-vector computation of Chepoi's monophonic shadow `I.2.monophonicShadow A B`
for bit-vectors `A B : List Bool` on `Fin I.1`. -/
noncomputable def shadowList (I : SimpleGraph.FinGraph) (A B : List Bool) : List Bool :=
  (List.range I.1).map fun v ↦
    (List.range I.1).any fun u ↦
      A.getD u false && (SimpleGraph.monophonicHullList I (insertVertexList I B v)).getD u false

/-- Definitional unfolding of `shadowList`. -/
lemma shadowList_def (I : SimpleGraph.FinGraph) (A B : List Bool) :
    shadowList I A B =
      (List.range I.1).map fun v ↦
        (List.range I.1).any fun u ↦
          A.getD u false &&
            (SimpleGraph.monophonicHullList I (insertVertexList I B v)).getD u false := by
  rfl

/-- Length of `shadowList I A B`. -/
@[simp]
lemma length_shadowList (I : SimpleGraph.FinGraph) (A B : List Bool) :
    (shadowList I A B).length = I.1 := by
  simp [shadowList_def]

/-- Exact characterization of `shadowList` against `SimpleGraph.monophonicShadow`. -/
theorem shadowList_getD_eq_true_iff (I : SimpleGraph.FinGraph) (A B : List Bool) (v : Fin I.1) :
    (shadowList I A B).getD v.1 false = true ↔
      v ∈ I.2.monophonicShadow {u : Fin I.1 | A.getD u.1 false = true}
        {u : Fin I.1 | B.getD u.1 false = true} := by
  rw [shadowList_def, list_getD_map_range _ v.2, List.any_eq_true,
    SimpleGraph.mem_monophonicShadow_iff]
  have hB : {u : Fin I.1 | (insertVertexList I B v.1).getD u.1 false = true} =
      insert v {u : Fin I.1 | B.getD u.1 false = true} := by
    ext u
    exact insertVertexList_getD_eq_true_iff I B v u
  constructor
  · rintro ⟨u, hu, hand⟩
    rw [List.mem_range] at hu
    simp only [Bool.and_eq_true] at hand
    let uf : Fin I.1 := ⟨u, hu⟩
    have huH : uf ∈ I.2.monophonicHull (insert v {w : Fin I.1 | B.getD w.1 false = true}) := by
      rw [← hB, SimpleGraph.mem_monophonicHull_iff_monophonicHullList_getD]
      exact hand.2
    exact ⟨uf, huH, hand.1⟩
  · rintro ⟨u, huH, huA⟩
    rw [← hB, SimpleGraph.mem_monophonicHull_iff_monophonicHullList_getD] at huH
    exact ⟨u.1, List.mem_range.mpr u.2, by rw [Bool.and_eq_true]; exact ⟨huA, huH⟩⟩

/-- `shadowList` is computable in polynomial time. -/
theorem computableInPolyTime_shadowList :
    ComputableInPolyTime
      (encodeProdList SimpleGraph.encodeFinGraph
        (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)))
      (id : List Bool → List Bool)
      (fun p ↦ shadowList p.1 p.2.1 p.2.2) := by
  let encAB := encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
  let enc := encodeProdList SimpleGraph.encodeFinGraph encAB
  let encV := encodeProdList enc unaryUnit
  let encU := encodeProdList encV unaryUnit
  have hI_V : ComputableInPolyTime encV SimpleGraph.encodeFinGraph (fun q ↦ q.1.1) :=
    pfst.comp pfst
  have hA_V : ComputableInPolyTime encV (id : List Bool → List Bool) (fun q ↦ q.1.2.1) :=
    (pfst.comp psnd).comp pfst
  have hB_V : ComputableInPolyTime encV (id : List Bool → List Bool) (fun q ↦ q.1.2.2) :=
    (pfst.comp psnd).comp psnd
  have hHull_V : ComputableInPolyTime encV (id : List Bool → List Bool)
      (fun q ↦ SimpleGraph.monophonicHullList q.1.1 (insertVertexList q.1.1 q.1.2.2 q.2)) :=
    pmonophonicHullList hI_V (pinsertVertexList hI_V hB_V psnd)
  have hbodyU : ComputableInPolyTime encU encodeBool
      (fun r ↦ r.1.1.2.1.getD r.2 false &&
        (SimpleGraph.monophonicHullList r.1.1.1
          (insertVertexList r.1.1.1 r.1.1.2.2 r.1.2)).getD r.2 false) :=
    (pgetD (pfst.comp hA_V) psnd).and (pgetD (pfst.comp hHull_V) psnd)
  have hcheckV := (hI_V.comp computableInPolyTime_numVertices_finGraph).exists_lt hbodyU
  exact ((pfst.comp computableInPolyTime_numVertices_finGraph).build_bool_list hcheckV).of_eq
    fun _ ↦ rfl

/-- Monophonic shadow operator on `SimpleGraph.FinGraph` Boolean subsets. -/
noncomputable def monophonicShadowFinGraph (I : SimpleGraph.FinGraph) (A B : Fin I.1 → Bool) :
    Fin I.1 → Bool :=
  fun v ↦ (shadowList I ((List.finRange I.1).map A) ((List.finRange I.1).map B)).getD v.1 false

/-- Definitional unfolding of `monophonicShadowFinGraph`. -/
lemma monophonicShadowFinGraph_def (I : SimpleGraph.FinGraph) (A B : Fin I.1 → Bool) :
    monophonicShadowFinGraph I A B = fun v ↦
      (shadowList I ((List.finRange I.1).map A) ((List.finRange I.1).map B)).getD
        v.1 false := by
  rfl

/-- Exact agreement of `monophonicShadowFinGraph` with `SimpleGraph.monophonicShadow`. -/
theorem monophonicShadowFinGraph_eq_true_iff (I : SimpleGraph.FinGraph) (A B : Fin I.1 → Bool)
    (v : Fin I.1) :
    monophonicShadowFinGraph I A B v = true ↔
      v ∈ I.2.monophonicShadow {u : Fin I.1 | A u = true} {u : Fin I.1 | B u = true} := by
  rw [monophonicShadowFinGraph_def, ← set_getD_map_finRange_eq I.1 A,
    ← set_getD_map_finRange_eq I.1 B, shadowList_getD_eq_true_iff]

/-- Computing `monophonicShadowFinGraph` from `SimpleGraph.FinGraphSepInstance` into
`SimpleGraph.FinGraphSubset` lies in `ComputableInPolyTime`. -/
theorem computableInPolyTime_monophonicShadowFinGraph :
    ComputableInPolyTime SimpleGraph.encodeFinGraphSep SimpleGraph.encodeFinGraphSubset
      (fun x : SimpleGraph.FinGraphSepInstance ↦
        ⟨x.graph, monophonicShadowFinGraph x.graph x.leftSet x.rightSet⟩) :=
  (computableInPolyTime_finGraphSep_to_subset shadowList computableInPolyTime_shadowList
    length_shadowList).of_eq fun _ ↦ rfl

end PolyShadow

/-! ### 4. Polynomial-Time Pre-Saturation -/

section PolyPreSaturation

open Computability

/-- Bit-vector encoding the vertex subset `{x₁, x₂, x₃, x₄}` on `Fin I.1`. -/
noncomputable def quadSubsetList (I : SimpleGraph.FinGraph) (x₁ x₂ x₃ x₄ : ℕ) : List Bool :=
  (List.range I.1).map fun z ↦
    decide (z = x₁) || decide (z = x₂) || decide (z = x₃) || decide (z = x₄)

/-- Definitional unfolding of `quadSubsetList`. -/
lemma quadSubsetList_def (I : SimpleGraph.FinGraph) (x₁ x₂ x₃ x₄ : ℕ) :
    quadSubsetList I x₁ x₂ x₃ x₄ =
      (List.range I.1).map fun z ↦
        decide (z = x₁) || decide (z = x₂) || decide (z = x₃) || decide (z = x₄) := by
  rfl

/-- Length of `quadSubsetList I x₁ x₂ x₃ x₄`. -/
@[simp]
lemma length_quadSubsetList (I : SimpleGraph.FinGraph) (x₁ x₂ x₃ x₄ : ℕ) :
    (quadSubsetList I x₁ x₂ x₃ x₄).length = I.1 := by
  simp [quadSubsetList_def]

/-- Exact characterization of `quadSubsetList`. -/
theorem quadSubsetList_getD_eq_true_iff (I : SimpleGraph.FinGraph)
    (x₁ x₂ x₃ x₄ u : Fin I.1) :
    (quadSubsetList I x₁.1 x₂.1 x₃.1 x₄.1).getD u.1 false = true ↔
      u ∈ ({x₁, x₂, x₃, x₄} : Set (Fin I.1)) := by
  rw [quadSubsetList_def, list_getD_map_range _ u.2]
  simp only [Bool.or_eq_true, decide_eq_true_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    Fin.ext_iff, or_assoc]

private lemma computableInPolyTime_quadSubsetList :
    ComputableInPolyTime
      (encodeProdList
        (encodeProdList
          (encodeProdList (encodeProdList SimpleGraph.encodeFinGraph unaryUnit) unaryUnit)
          unaryUnit)
        unaryUnit)
      (id : List Bool → List Bool)
      (fun q ↦ quadSubsetList q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2) := by
  let e1 := encodeProdList SimpleGraph.encodeFinGraph unaryUnit
  let e2 := encodeProdList e1 unaryUnit
  let e3 := encodeProdList e2 unaryUnit
  let e4 := encodeProdList e3 unaryUnit
  let eZ := encodeProdList e4 unaryUnit
  have h3 : ComputableInPolyTime e4 e3 Prod.fst := pfst
  have h2 : ComputableInPolyTime e4 e2 (fun q ↦ q.1.1) := h3.comp pfst
  have h1 : ComputableInPolyTime e4 e1 (fun q ↦ q.1.1.1) := h2.comp pfst
  have hI : ComputableInPolyTime e4 SimpleGraph.encodeFinGraph (fun q ↦ q.1.1.1.1) :=
    h1.comp pfst
  have hZ : ComputableInPolyTime eZ e4 Prod.fst := pfst
  have hz : ComputableInPolyTime eZ unaryUnit Prod.snd := psnd
  have hx₁ : ComputableInPolyTime eZ unaryUnit (fun r ↦ r.1.1.1.1.2) := hZ.comp (h1.comp psnd)
  have hx₂ : ComputableInPolyTime eZ unaryUnit (fun r ↦ r.1.1.1.2) := hZ.comp (h2.comp psnd)
  have hx₃ : ComputableInPolyTime eZ unaryUnit (fun r ↦ r.1.1.2) := hZ.comp (h3.comp psnd)
  have hx₄ : ComputableInPolyTime eZ unaryUnit (fun r ↦ r.1.2) := hZ.comp psnd
  have hbody := (((peq hz hx₁).or (peq hz hx₂)).or (peq hz hx₃)).or (peq hz hx₄)
  exact ((hI.comp computableInPolyTime_numVertices_finGraph).build_bool_list hbody).of_eq
    fun _ ↦ rfl

private lemma pquadSubsetList {α αΓ : Type} {ea : α → List αΓ}
    {fI : α → SimpleGraph.FinGraph} {fx₁ fx₂ fx₃ fx₄ : α → ℕ}
    (hI : ComputableInPolyTime ea SimpleGraph.encodeFinGraph fI)
    (hx₁ : ComputableInPolyTime ea unaryUnit fx₁)
    (hx₂ : ComputableInPolyTime ea unaryUnit fx₂)
    (hx₃ : ComputableInPolyTime ea unaryUnit fx₃)
    (hx₄ : ComputableInPolyTime ea unaryUnit fx₄) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun a ↦ quadSubsetList (fI a) (fx₁ a) (fx₂ a) (fx₃ a) (fx₄ a)) :=
  ((((hI.prodMk hx₁).prodMk hx₂).prodMk hx₃).prodMk hx₄).comp computableInPolyTime_quadSubsetList

/-- Boolean test checking whether the quadruple `{x₁, x₂, x₃, x₄}` is a forbidden set for
`(A, B)` in `I`, i.e., `x₁, x₂, x₃, x₄ ∉ A ∪ B` and `monophonicHull {x₁, x₂, x₃, x₄}` meets
both `A` and `B`. -/
noncomputable def isForbiddenQuadBit (I : SimpleGraph.FinGraph) (A B : List Bool)
    (x₁ x₂ x₃ x₄ : ℕ) : Bool :=
  let H := SimpleGraph.monophonicHullList I (quadSubsetList I x₁ x₂ x₃ x₄)
  !(A.getD x₁ false) && !(B.getD x₁ false) &&
    !(A.getD x₂ false) && !(B.getD x₂ false) &&
    !(A.getD x₃ false) && !(B.getD x₃ false) &&
    !(A.getD x₄ false) && !(B.getD x₄ false) &&
    ((List.range I.1).any fun u ↦ A.getD u false && H.getD u false) &&
    ((List.range I.1).any fun u ↦ B.getD u false && H.getD u false)

/-- Definitional unfolding of `isForbiddenQuadBit`. -/
lemma isForbiddenQuadBit_def (I : SimpleGraph.FinGraph) (A B : List Bool)
    (x₁ x₂ x₃ x₄ : ℕ) :
    isForbiddenQuadBit I A B x₁ x₂ x₃ x₄ =
      (let H := SimpleGraph.monophonicHullList I (quadSubsetList I x₁ x₂ x₃ x₄)
       !(A.getD x₁ false) && !(B.getD x₁ false) &&
         !(A.getD x₂ false) && !(B.getD x₂ false) &&
         !(A.getD x₃ false) && !(B.getD x₃ false) &&
         !(A.getD x₄ false) && !(B.getD x₄ false) &&
         ((List.range I.1).any fun u ↦ A.getD u false && H.getD u false) &&
         ((List.range I.1).any fun u ↦ B.getD u false && H.getD u false)) := by
  rfl

/-- Exact characterization of `isForbiddenQuadBit` against `IsForbidden`. -/
theorem isForbiddenQuadBit_eq_true_iff (I : SimpleGraph.FinGraph) (A B : List Bool)
    (x₁ x₂ x₃ x₄ : Fin I.1) :
    isForbiddenQuadBit I A B x₁.1 x₂.1 x₃.1 x₄.1 = true ↔
      IsForbidden I.2 {u : Fin I.1 | A.getD u.1 false = true}
        {u : Fin I.1 | B.getD u.1 false = true} ({x₁, x₂, x₃, x₄} : Set (Fin I.1)) := by
  let A_set : Set (Fin I.1) := {u : Fin I.1 | A.getD u.1 false = true}
  let B_set : Set (Fin I.1) := {u : Fin I.1 | B.getD u.1 false = true}
  let Q : Set (Fin I.1) := {x₁, x₂, x₃, x₄}
  have hQ : {u : Fin I.1 | (quadSubsetList I x₁.1 x₂.1 x₃.1 x₄.1).getD u.1 false = true} = Q := by
    ext u; exact quadSubsetList_getD_eq_true_iff I x₁ x₂ x₃ x₄ u
  rw [isForbiddenQuadBit_def, isForbidden_iff]
  dsimp only
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, List.mem_range]
  have hsub_iff :
      ((((((A.getD x₁.1 false = false ∧ B.getD x₁.1 false = false) ∧
        A.getD x₂.1 false = false) ∧ B.getD x₂.1 false = false) ∧
        A.getD x₃.1 false = false) ∧ B.getD x₃.1 false = false) ∧
        A.getD x₄.1 false = false) ∧ B.getD x₄.1 false = false ↔
      Q ⊆ (A_set ∪ B_set)ᶜ := by
    constructor
    · rintro ⟨⟨⟨⟨⟨⟨⟨h1a, h1b⟩, h2a⟩, h2b⟩, h3a⟩, h3b⟩, h4a⟩, h4b⟩ y hy
      simp only [Q, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rintro (hyA | hyB) <;>
        rcases hy with rfl | rfl | rfl | rfl <;>
        simp_all [A_set, B_set]
    · intro hsub
      have hmem : ∀ x ∈ Q, A.getD x.1 false = false ∧ B.getD x.1 false = false := fun x hx ↦ by
        have h := hsub hx
        rw [Set.mem_compl_iff, Set.mem_union, not_or] at h
        exact ⟨Bool.eq_false_iff.mpr h.1, Bool.eq_false_iff.mpr h.2⟩
      obtain ⟨h1a, h1b⟩ := hmem x₁ (by simp [Q])
      obtain ⟨h2a, h2b⟩ := hmem x₂ (by simp [Q])
      obtain ⟨h3a, h3b⟩ := hmem x₃ (by simp [Q])
      obtain ⟨h4a, h4b⟩ := hmem x₄ (by simp [Q])
      exact ⟨⟨⟨⟨⟨⟨⟨h1a, h1b⟩, h2a⟩, h2b⟩, h3a⟩, h3b⟩, h4a⟩, h4b⟩
  have hmeetA :
      (∃ u < I.1, A.getD u false = true ∧
        (SimpleGraph.monophonicHullList I (quadSubsetList I x₁.1 x₂.1 x₃.1 x₄.1)).getD u false =
          true) ↔
      (I.2.monophonicHull Q ∩ A_set).Nonempty := by
    constructor
    · rintro ⟨u, hu, huA, huH⟩
      have huM : (⟨u, hu⟩ : Fin I.1) ∈ I.2.monophonicHull Q := by
        rw [← hQ, SimpleGraph.mem_monophonicHull_iff_monophonicHullList_getD]
        exact huH
      exact ⟨⟨u, hu⟩, huM, huA⟩
    · rintro ⟨u, huH, huA⟩
      rw [← hQ, SimpleGraph.mem_monophonicHull_iff_monophonicHullList_getD] at huH
      exact ⟨u.1, u.2, huA, huH⟩
  have hmeetB :
      (∃ u < I.1, B.getD u false = true ∧
        (SimpleGraph.monophonicHullList I (quadSubsetList I x₁.1 x₂.1 x₃.1 x₄.1)).getD u false =
          true) ↔
      (I.2.monophonicHull Q ∩ B_set).Nonempty := by
    constructor
    · rintro ⟨u, hu, huB, huH⟩
      have huM : (⟨u, hu⟩ : Fin I.1) ∈ I.2.monophonicHull Q := by
        rw [← hQ, SimpleGraph.mem_monophonicHull_iff_monophonicHullList_getD]
        exact huH
      exact ⟨⟨u, hu⟩, huM, huB⟩
    · rintro ⟨u, huH, huB⟩
      rw [← hQ, SimpleGraph.mem_monophonicHull_iff_monophonicHullList_getD] at huH
      exact ⟨u.1, u.2, huB, huH⟩
  constructor
  · rintro ⟨⟨hsub, hA⟩, hB⟩
    exact ⟨hsub_iff.mp hsub, hmeetA.mp hA, hmeetB.mp hB⟩
  · rintro ⟨hsub, hA, hB⟩
    exact ⟨⟨hsub_iff.mpr hsub, hmeetA.mpr hA⟩, hmeetB.mpr hB⟩

private lemma pisForbiddenQuadBit {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fI : α → SimpleGraph.FinGraph} {fA fB : α → List Bool} {fx₁ fx₂ fx₃ fx₄ : α → ℕ}
    (hI : ComputableInPolyTime ea SimpleGraph.encodeFinGraph fI)
    (hA : ComputableInPolyTime ea (id : List Bool → List Bool) fA)
    (hB : ComputableInPolyTime ea (id : List Bool → List Bool) fB)
    (hx₁ : ComputableInPolyTime ea unaryUnit fx₁)
    (hx₂ : ComputableInPolyTime ea unaryUnit fx₂)
    (hx₃ : ComputableInPolyTime ea unaryUnit fx₃)
    (hx₄ : ComputableInPolyTime ea unaryUnit fx₄) :
    ComputableInPolyTime ea encodeBool
      (fun a ↦ isForbiddenQuadBit (fI a) (fA a) (fB a) (fx₁ a) (fx₂ a) (fx₃ a) (fx₄ a)) := by
  let hHull : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun a ↦ SimpleGraph.monophonicHullList (fI a)
        (quadSubsetList (fI a) (fx₁ a) (fx₂ a) (fx₃ a) (fx₄ a))) :=
    pmonophonicHullList hI (pquadSubsetList hI hx₁ hx₂ hx₃ hx₄)
  let hMeetA := (hI.comp computableInPolyTime_numVertices_finGraph).exists_lt
    ((pgetD (pfst.comp hA) psnd).and (pgetD (pfst.comp hHull) psnd))
  let hMeetB := (hI.comp computableInPolyTime_numVertices_finGraph).exists_lt
    ((pgetD (pfst.comp hB) psnd).and (pgetD (pfst.comp hHull) psnd))
  exact ((((((((((pgetD hA hx₁).not.and (pgetD hB hx₁).not).and
    (pgetD hA hx₂).not).and (pgetD hB hx₂).not).and
    (pgetD hA hx₃).not).and (pgetD hB hx₃).not).and
    (pgetD hA hx₄).not).and (pgetD hB hx₄).not).and hMeetA).and hMeetB).of_eq fun _ ↦ rfl

private lemma exists_quad_of_nonempty_ncard_le_four {α : Type*} [Finite α]
    {X : Set α} (hne : X.Nonempty) (hcard : X.ncard ≤ 4) :
    ∃ x₁ x₂ x₃ x₄ : α, X = {x₁, x₂, x₃, x₄} := by
  classical
  have hfin : X.Finite := Set.toFinite X
  let s : Finset α := hfin.toFinset
  have hs_eq : (s : Set α) = X := hfin.coe_toFinset
  have hscard : s.card ≤ 4 := by rwa [← Set.ncard_coe_finset s, hs_eq]
  obtain ⟨x₁, hx₁⟩ : s.Nonempty := by rwa [← Finset.coe_nonempty, hs_eq]
  let s₁ := s.erase x₁
  have h1 : s = insert x₁ s₁ := (Finset.insert_erase hx₁).symm
  have hs₁c : s₁.card + 1 = s.card := Finset.card_erase_add_one hx₁
  rcases s₁.eq_empty_or_nonempty with hs₁ | ⟨x₂, hx₂⟩
  · refine ⟨x₁, x₁, x₁, x₁, ?_⟩
    have hs : s = {x₁} := by rw [h1, hs₁]; rfl
    rw [← hs_eq, hs]; ext y; simp
  · let s₂ := s₁.erase x₂
    have h2 : s₁ = insert x₂ s₂ := (Finset.insert_erase hx₂).symm
    have hs₂c : s₂.card + 1 = s₁.card := Finset.card_erase_add_one hx₂
    rcases s₂.eq_empty_or_nonempty with hs₂ | ⟨x₃, hx₃⟩
    · refine ⟨x₁, x₂, x₂, x₂, ?_⟩
      have hs : s = {x₁, x₂} := by rw [h1, h2, hs₂]; rfl
      rw [← hs_eq, hs]; ext y; simp
    · let s₃ := s₂.erase x₃
      have h3 : s₂ = insert x₃ s₃ := (Finset.insert_erase hx₃).symm
      have hs₃c : s₃.card + 1 = s₂.card := Finset.card_erase_add_one hx₃
      rcases s₃.eq_empty_or_nonempty with hs₃ | ⟨x₄, hx₄⟩
      · refine ⟨x₁, x₂, x₃, x₃, ?_⟩
        have hs : s = {x₁, x₂, x₃} := by rw [h1, h2, h3, hs₃]; rfl
        rw [← hs_eq, hs]; ext y; simp
      · have hs₄ : s₃.erase x₄ = ∅ := by
          have hs₄c : (s₃.erase x₄).card + 1 = s₃.card := Finset.card_erase_add_one hx₄
          exact Finset.card_eq_zero.mp (by omega)
        have h4 : s₃ = insert x₄ (s₃.erase x₄) := (Finset.insert_erase hx₄).symm
        refine ⟨x₁, x₂, x₃, x₄, ?_⟩
        have hs : s = {x₁, x₂, x₃, x₄} := by rw [h1, h2, h3, h4, hs₄]; rfl
        rw [← hs_eq, hs]; ext y; simp

/-- Bit-vector computing `⋃ X ∈ mfs I.2 A B, ⋂ x ∈ X, I.2.monophonicHull (insert x A)` by
quantifying over all forbidden quadruples `{x₁, x₂, x₃, x₄} ⊆ (A ∪ B)ᶜ`, avoiding minimality
checks inside `ArrayMachine`. -/
noncomputable def mfsForcedList (I : SimpleGraph.FinGraph) (A B : List Bool) : List Bool :=
  (List.range I.1).map fun w ↦
    (List.range I.1).any fun x₁ ↦
      (List.range I.1).any fun x₂ ↦
        (List.range I.1).any fun x₃ ↦
          (List.range I.1).any fun x₄ ↦
            isForbiddenQuadBit I A B x₁ x₂ x₃ x₄ &&
              (SimpleGraph.monophonicHullList I (insertVertexList I A x₁)).getD w false &&
              (SimpleGraph.monophonicHullList I (insertVertexList I A x₂)).getD w false &&
              (SimpleGraph.monophonicHullList I (insertVertexList I A x₃)).getD w false &&
              (SimpleGraph.monophonicHullList I (insertVertexList I A x₄)).getD w false

/-- Definitional unfolding of `mfsForcedList`. -/
lemma mfsForcedList_def (I : SimpleGraph.FinGraph) (A B : List Bool) :
    mfsForcedList I A B =
      (List.range I.1).map fun w ↦
        (List.range I.1).any fun x₁ ↦
          (List.range I.1).any fun x₂ ↦
            (List.range I.1).any fun x₃ ↦
              (List.range I.1).any fun x₄ ↦
                isForbiddenQuadBit I A B x₁ x₂ x₃ x₄ &&
                  (SimpleGraph.monophonicHullList I (insertVertexList I A x₁)).getD w false &&
                  (SimpleGraph.monophonicHullList I (insertVertexList I A x₂)).getD w false &&
                  (SimpleGraph.monophonicHullList I (insertVertexList I A x₃)).getD w false &&
                  (SimpleGraph.monophonicHullList I (insertVertexList I A x₄)).getD w false := by
  rfl

/-- Length of `mfsForcedList I A B`. -/
@[simp]
lemma length_mfsForcedList (I : SimpleGraph.FinGraph) (A B : List Bool) :
    (mfsForcedList I A B).length = I.1 := by
  simp [mfsForcedList_def]

/-- Exact equivalence between `mfsForcedList` and
`⋃ X ∈ mfs I.2 A_set B_set, ⋂ x ∈ X, I.2.monophonicHull (insert x A_set)`. -/
theorem mfsForcedList_getD_eq_true_iff (I : SimpleGraph.FinGraph) (A B : List Bool)
    (w : Fin I.1) :
    (mfsForcedList I A B).getD w.1 false = true ↔
      w ∈ ⋃ X ∈ mfs I.2 {u : Fin I.1 | A.getD u.1 false = true}
          {u : Fin I.1 | B.getD u.1 false = true},
        ⋂ x ∈ X, I.2.monophonicHull (insert x {u : Fin I.1 | A.getD u.1 false = true}) := by
  let A_set : Set (Fin I.1) := {u : Fin I.1 | A.getD u.1 false = true}
  let B_set : Set (Fin I.1) := {u : Fin I.1 | B.getD u.1 false = true}
  have hins : ∀ x : Fin I.1,
      {u : Fin I.1 | (insertVertexList I A x.1).getD u.1 false = true} = insert x A_set :=
    fun x ↦ by ext u; exact insertVertexList_getD_eq_true_iff I A x u
  rw [mfsForcedList_def, list_getD_map_range _ w.2]
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, Set.mem_iUnion, Set.mem_iInter]
  constructor
  · rintro ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, x₄, hx₄, ⟨⟨⟨⟨hforb, h1⟩, h2⟩, h3⟩, h4⟩⟩
    let f₁ : Fin I.1 := ⟨x₁, hx₁⟩
    let f₂ : Fin I.1 := ⟨x₂, hx₂⟩
    let f₃ : Fin I.1 := ⟨x₃, hx₃⟩
    let f₄ : Fin I.1 := ⟨x₄, hx₄⟩
    have hF : IsForbidden I.2 A_set B_set ({f₁, f₂, f₃, f₄} : Set (Fin I.1)) :=
      (isForbiddenQuadBit_eq_true_iff I A B f₁ f₂ f₃ f₄).mp hforb
    obtain ⟨X, hXmfs, hXsub⟩ := hF.exists_mfs_subset
    refine ⟨X, hXmfs, fun x hx ↦ ?_⟩
    have hqx := hXsub hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hqx
    rcases hqx with rfl | rfl | rfl | rfl
    · rw [← hins f₁, SimpleGraph.mem_monophonicHull_iff_monophonicHullList_getD]; exact h1
    · rw [← hins f₂, SimpleGraph.mem_monophonicHull_iff_monophonicHullList_getD]; exact h2
    · rw [← hins f₃, SimpleGraph.mem_monophonicHull_iff_monophonicHullList_getD]; exact h3
    · rw [← hins f₄, SimpleGraph.mem_monophonicHull_iff_monophonicHullList_getD]; exact h4
  · rintro ⟨X, hXmfs, hwX⟩
    have hF : IsForbidden I.2 A_set B_set X := IsForbidden.of_mem_mfs hXmfs
    obtain ⟨x₁, x₂, x₃, x₄, rfl⟩ :=
      exists_quad_of_nonempty_ncard_le_four hF.nonempty (mfs_ncard_le_four hXmfs)
    refine ⟨x₁.1, x₁.2, x₂.1, x₂.2, x₃.1, x₃.2, x₄.1, x₄.2,
      ⟨⟨⟨⟨(isForbiddenQuadBit_eq_true_iff I A B x₁ x₂ x₃ x₄).mpr hF, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
    · rw [← SimpleGraph.mem_monophonicHull_iff_monophonicHullList_getD, hins x₁]
      exact hwX x₁ (by simp)
    · rw [← SimpleGraph.mem_monophonicHull_iff_monophonicHullList_getD, hins x₂]
      exact hwX x₂ (by simp)
    · rw [← SimpleGraph.mem_monophonicHull_iff_monophonicHullList_getD, hins x₃]
      exact hwX x₃ (by simp)
    · rw [← SimpleGraph.mem_monophonicHull_iff_monophonicHullList_getD, hins x₄]
      exact hwX x₄ (by simp)

/-- `mfsForcedList` is computable in polynomial time. -/
theorem computableInPolyTime_mfsForcedList :
    ComputableInPolyTime
      (encodeProdList SimpleGraph.encodeFinGraph
        (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)))
      (id : List Bool → List Bool)
      (fun p ↦ mfsForcedList p.1 p.2.1 p.2.2) := by
  let encAB := encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
  let enc := encodeProdList SimpleGraph.encodeFinGraph encAB
  let encW := encodeProdList enc unaryUnit
  let enc1 := encodeProdList encW unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  let enc3 := encodeProdList enc2 unaryUnit
  let enc4 := encodeProdList enc3 unaryUnit
  have h3 : ComputableInPolyTime enc4 enc3 Prod.fst := pfst
  have h2 : ComputableInPolyTime enc4 enc2 (fun q ↦ q.1.1) := h3.comp pfst
  have h1 : ComputableInPolyTime enc4 enc1 (fun q ↦ q.1.1.1) := h2.comp pfst
  have hW : ComputableInPolyTime enc4 encW (fun q ↦ q.1.1.1.1) := h1.comp pfst
  have hE : ComputableInPolyTime enc4 enc (fun q ↦ q.1.1.1.1.1) := hW.comp pfst
  have hI : ComputableInPolyTime enc4 SimpleGraph.encodeFinGraph (fun q ↦ q.1.1.1.1.1.1) :=
    hE.comp pfst
  have hA : ComputableInPolyTime enc4 (id : List Bool → List Bool) (fun q ↦ q.1.1.1.1.1.2.1) :=
    (hE.comp psnd).comp pfst
  have hB : ComputableInPolyTime enc4 (id : List Bool → List Bool) (fun q ↦ q.1.1.1.1.1.2.2) :=
    (hE.comp psnd).comp psnd
  have hw : ComputableInPolyTime enc4 unaryUnit (fun q ↦ q.1.1.1.1.2) := hW.comp psnd
  have hx₁ : ComputableInPolyTime enc4 unaryUnit (fun q ↦ q.1.1.1.2) := h1.comp psnd
  have hx₂ : ComputableInPolyTime enc4 unaryUnit (fun q ↦ q.1.1.2) := h2.comp psnd
  have hx₃ : ComputableInPolyTime enc4 unaryUnit (fun q ↦ q.1.2) := h3.comp psnd
  have hx₄ : ComputableInPolyTime enc4 unaryUnit Prod.snd := psnd
  have hHull (fx : _ → ℕ) (hfx : ComputableInPolyTime enc4 unaryUnit fx) :=
    pgetD (pmonophonicHullList hI (pinsertVertexList hI hA hfx)) hw
  have hBody4 :=
    ((((pisForbiddenQuadBit hI hA hB hx₁ hx₂ hx₃ hx₄).and (hHull _ hx₁)).and
      (hHull _ hx₂)).and (hHull _ hx₃)).and (hHull _ hx₄)
  have hIW : ComputableInPolyTime encW SimpleGraph.encodeFinGraph (fun q ↦ q.1.1) :=
    pfst.comp pfst
  have hI1 : ComputableInPolyTime enc1 SimpleGraph.encodeFinGraph (fun q ↦ q.1.1.1) :=
    pfst.comp hIW
  have hI2 : ComputableInPolyTime enc2 SimpleGraph.encodeFinGraph (fun q ↦ q.1.1.1.1) :=
    pfst.comp hI1
  have hI3 : ComputableInPolyTime enc3 SimpleGraph.encodeFinGraph (fun q ↦ q.1.1.1.1.1) :=
    pfst.comp hI2
  have hb3 := hI3.comp computableInPolyTime_numVertices_finGraph
  have hBody3 := hb3.exists_lt hBody4
  have hb2 := hI2.comp computableInPolyTime_numVertices_finGraph
  have hBody2 := hb2.exists_lt hBody3
  have hb1 := hI1.comp computableInPolyTime_numVertices_finGraph
  have hBody1 := hb1.exists_lt hBody2
  have hbW := hIW.comp computableInPolyTime_numVertices_finGraph
  have hBodyW := hbW.exists_lt hBody1
  exact ((pfst.comp computableInPolyTime_numVertices_finGraph).build_bool_list hBodyW).of_eq
    fun _ ↦ rfl

/-- Deterministic bit-vector computation of pre-saturation `preSaturation I.2 A B` (`σ(A, B)`).
-/
noncomputable def preSaturationList (I : SimpleGraph.FinGraph) (A B : List Bool) : List Bool :=
  SimpleGraph.monophonicHullList I
    ((List.range I.1).map fun w ↦
      (shadowList I A B).getD w false || (mfsForcedList I A B).getD w false)

/-- Definitional unfolding of `preSaturationList`. -/
lemma preSaturationList_def (I : SimpleGraph.FinGraph) (A B : List Bool) :
    preSaturationList I A B =
      SimpleGraph.monophonicHullList I
        ((List.range I.1).map fun w ↦
          (shadowList I A B).getD w false || (mfsForcedList I A B).getD w false) := by
  rfl

/-- Length of `preSaturationList I A B`. -/
@[simp]
lemma length_preSaturationList (I : SimpleGraph.FinGraph) (A B : List Bool) :
    (preSaturationList I A B).length = I.1 := by
  rw [preSaturationList_def, SimpleGraph.length_monophonicHullList]

/-- Exact characterization of `preSaturationList` against `preSaturation`. -/
theorem preSaturationList_getD_eq_true_iff (I : SimpleGraph.FinGraph) (A B : List Bool)
    (v : Fin I.1) :
    (preSaturationList I A B).getD v.1 false = true ↔
      v ∈ preSaturation I.2 {u : Fin I.1 | A.getD u.1 false = true}
        {u : Fin I.1 | B.getD u.1 false = true} := by
  let A_set : Set (Fin I.1) := {u : Fin I.1 | A.getD u.1 false = true}
  let B_set : Set (Fin I.1) := {u : Fin I.1 | B.getD u.1 false = true}
  let gen : List Bool :=
    (List.range I.1).map fun w ↦
      (shadowList I A B).getD w false || (mfsForcedList I A B).getD w false
  have hgen :
      {w : Fin I.1 | gen.getD w.1 false = true} =
        I.2.monophonicShadow A_set B_set ∪
          ⋃ X ∈ mfs I.2 A_set B_set, ⋂ x ∈ X, I.2.monophonicHull (insert x A_set) := by
    ext w
    rw [Set.mem_ofPred_eq, list_getD_map_range _ w.2, Bool.or_eq_true, Set.mem_union,
      shadowList_getD_eq_true_iff, mfsForcedList_getD_eq_true_iff]
  rw [preSaturationList_def, preSaturation_def, ← hgen]
  exact (SimpleGraph.mem_monophonicHull_iff_monophonicHullList_getD I gen v).symm

/-- `preSaturationList` is computable in polynomial time. -/
theorem computableInPolyTime_preSaturationList :
    ComputableInPolyTime
      (encodeProdList SimpleGraph.encodeFinGraph
        (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)))
      (id : List Bool → List Bool)
      (fun p ↦ preSaturationList p.1 p.2.1 p.2.2) := by
  let encAB := encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
  let enc := encodeProdList SimpleGraph.encodeFinGraph encAB
  have hN : ComputableInPolyTime enc unaryUnit
      (fun p : SimpleGraph.FinGraph × List Bool × List Bool ↦ p.1.1) :=
    pfst.comp computableInPolyTime_numVertices_finGraph
  have hGen : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p ↦ (List.range p.1.1).map fun w ↦
        (shadowList p.1 p.2.1 p.2.2).getD w false ||
          (mfsForcedList p.1 p.2.1 p.2.2).getD w false) :=
    hN.build_bool_list
      ((pgetD (pfst.comp computableInPolyTime_shadowList) psnd).or
        (pgetD (pfst.comp computableInPolyTime_mfsForcedList) psnd))
  exact (pmonophonicHullList pfst hGen).of_eq fun _ ↦ rfl

/-- Pre-saturation operator on `SimpleGraph.FinGraph` Boolean subsets. -/
noncomputable def preSaturationFinGraph (I : SimpleGraph.FinGraph) (A B : Fin I.1 → Bool) :
    Fin I.1 → Bool :=
  fun v ↦
    (preSaturationList I ((List.finRange I.1).map A) ((List.finRange I.1).map B)).getD v.1 false

/-- Definitional unfolding of `preSaturationFinGraph`. -/
lemma preSaturationFinGraph_def (I : SimpleGraph.FinGraph) (A B : Fin I.1 → Bool) :
    preSaturationFinGraph I A B =
      fun v ↦
        (preSaturationList I ((List.finRange I.1).map A)
          ((List.finRange I.1).map B)).getD v.1 false := by
  rfl

/-- Exact agreement of `preSaturationFinGraph` with `preSaturation`. -/
theorem preSaturationFinGraph_eq_true_iff (I : SimpleGraph.FinGraph) (A B : Fin I.1 → Bool)
    (v : Fin I.1) :
    preSaturationFinGraph I A B v = true ↔
      v ∈ preSaturation I.2 {u : Fin I.1 | A u = true} {u : Fin I.1 | B u = true} := by
  rw [preSaturationFinGraph_def, ← set_getD_map_finRange_eq I.1 A,
    ← set_getD_map_finRange_eq I.1 B, preSaturationList_getD_eq_true_iff]

/-- Computing `preSaturationFinGraph` from `SimpleGraph.FinGraphSepInstance` into
`SimpleGraph.FinGraphSubset` lies in `ComputableInPolyTime`. -/
theorem computableInPolyTime_preSaturationFinGraph :
    ComputableInPolyTime SimpleGraph.encodeFinGraphSep SimpleGraph.encodeFinGraphSubset
      (fun x : SimpleGraph.FinGraphSepInstance ↦
        ⟨x.graph, preSaturationFinGraph x.graph x.leftSet x.rightSet⟩) :=
  (computableInPolyTime_finGraphSep_to_subset preSaturationList
    computableInPolyTime_preSaturationList length_preSaturationList).of_eq fun _ ↦ rfl

/-- **Pre-saturation poly-time computation** (`content.tex`): `preSaturationFinGraph` is
computable in polynomial time
under `SimpleGraph.encodeFinGraphSep` and computes `preSaturation` exactly. -/
theorem prop_saturation_polynomial :
    Computability.ComputableInPolyTime SimpleGraph.encodeFinGraphSep
        SimpleGraph.encodeFinGraphSubset
        (fun x : SimpleGraph.FinGraphSepInstance ↦
          ⟨x.graph, preSaturationFinGraph x.graph x.leftSet x.rightSet⟩) ∧
      ∀ (x : SimpleGraph.FinGraphSepInstance) (v : Fin x.graph.1),
        preSaturationFinGraph x.graph x.leftSet x.rightSet v = true ↔
          v ∈ preSaturation x.graph.2
            {u : Fin x.graph.1 | x.leftSet u = true}
            {u : Fin x.graph.1 | x.rightSet u = true} :=
  ⟨computableInPolyTime_preSaturationFinGraph,
    fun x v ↦ preSaturationFinGraph_eq_true_iff x.graph x.leftSet x.rightSet v⟩

end PolyPreSaturation

/-! ### 5. Polynomial-Time Saturation -/

section PolySaturation

open Computability

/-- One joint pre-saturation step on a length-`2 * I.1` bit-vector encoding `(A', B')`, outputting
`preSaturationList I A' B' ++ preSaturationList I B' A'`. -/
noncomputable def satStep (I : SimpleGraph.FinGraph) (s : List Bool) : List Bool :=
  let A' := (List.range I.1).map fun i ↦ s.getD i false
  let B' := (List.range I.1).map fun i ↦ s.getD (I.1 + i) false
  preSaturationList I A' B' ++ preSaturationList I B' A'

/-- Definitional unfolding of `satStep`. -/
lemma satStep_def (I : SimpleGraph.FinGraph) (s : List Bool) :
    satStep I s =
      (let A' := (List.range I.1).map fun i ↦ s.getD i false
       let B' := (List.range I.1).map fun i ↦ s.getD (I.1 + i) false
       preSaturationList I A' B' ++ preSaturationList I B' A') := by
  rfl

/-- Length of `satStep I s`. -/
@[simp]
lemma length_satStep (I : SimpleGraph.FinGraph) (s : List Bool) :
    (satStep I s).length = I.1 + I.1 := by
  rw [satStep_def]
  dsimp only
  rw [List.length_append, length_preSaturationList, length_preSaturationList]

private noncomputable def satInit (p : SimpleGraph.FinGraph × List Bool × List Bool) :
    List Bool :=
  ((List.range p.1.1).map fun i ↦ p.2.1.getD i false) ++
    ((List.range p.1.1).map fun i ↦ p.2.2.getD i false)

private lemma length_satInit (p : SimpleGraph.FinGraph × List Bool × List Bool) :
    (satInit p).length = p.1.1 + p.1.1 := by
  simp [satInit]

private noncomputable def satPairState (I : SimpleGraph.FinGraph) (A B : List Bool) :
    List Bool :=
  iterUnary (fun q ↦ satStep q.1.1.1 q.2) satInit (I, (A, B)) I.1

private lemma satPairState_spec (I : SimpleGraph.FinGraph) (A B : List Bool) (k : ℕ) :
    let A_set : Set (Fin I.1) := {u : Fin I.1 | A.getD u.1 false = true}
    let B_set : Set (Fin I.1) := {u : Fin I.1 | B.getD u.1 false = true}
    let sk := iterUnary (fun q ↦ satStep q.1.1.1 q.2) satInit (I, (A, B)) k
    sk.length = I.1 + I.1 ∧
      (∀ u : Fin I.1, sk.getD u.1 false = true ↔ u ∈ (saturationSeq I.2 A_set B_set k).1) ∧
      (∀ u : Fin I.1, sk.getD (I.1 + u.1) false = true ↔
        u ∈ (saturationSeq I.2 A_set B_set k).2) := by
  intro A_set B_set
  induction k with
  | zero =>
    rw [iterUnary_zero, saturationSeq_zero]
    refine ⟨length_satInit (I, (A, B)), fun u ↦ ?_, fun u ↦ ?_⟩
    · dsimp only [satInit]
      rw [list_getD_append_left (by simp [u.2]), list_getD_map_range _ u.2]
      rfl
    · dsimp only [satInit]
      have hlen : ((List.range I.1).map fun i ↦ A.getD i false).length = I.1 := by simp
      rw [list_getD_append_right_eq hlen, list_getD_map_range _ u.2]
      rfl
  | succ k ih =>
    obtain ⟨_, ihL, ihR⟩ := ih
    rw [iterUnary_succ, saturationSeq_succ, satStep_def]
    dsimp only
    let sk := iterUnary (fun q ↦ satStep q.1.1.1 q.2) satInit (I, (A, B)) k
    let A' := (List.range I.1).map fun i ↦ sk.getD i false
    let B' := (List.range I.1).map fun i ↦ sk.getD (I.1 + i) false
    have hA' : {u : Fin I.1 | A'.getD u.1 false = true} =
        (saturationSeq I.2 A_set B_set k).1 := by
      ext u
      rw [Set.mem_ofPred_eq]
      dsimp only [A']
      rw [list_getD_map_range _ u.2]
      exact ihL u
    have hB' : {u : Fin I.1 | B'.getD u.1 false = true} =
        (saturationSeq I.2 A_set B_set k).2 := by
      ext u
      rw [Set.mem_ofPred_eq]
      dsimp only [B']
      rw [list_getD_map_range _ u.2]
      exact ihR u
    refine ⟨?_, fun u ↦ ?_, fun u ↦ ?_⟩
    · rw [List.length_append, length_preSaturationList, length_preSaturationList]
    · rw [list_getD_append_left (by rw [length_preSaturationList]; exact u.2),
        preSaturationList_getD_eq_true_iff, hA', hB']
    · have hlen : (preSaturationList I A' B').length = I.1 := length_preSaturationList I A' B'
      rw [list_getD_append_right_eq hlen, preSaturationList_getD_eq_true_iff, hA', hB']

/-- Deterministic polynomial-time saturation bit-vector computing `saturation I.2 A B` (`S(A, B)`)
in `I.1` iterations of `satStep` via `Computability.iterUnary`. -/
noncomputable def saturationList (I : SimpleGraph.FinGraph) (A B : List Bool) : List Bool :=
  (List.range I.1).map fun i ↦
    (iterUnary (fun q ↦ satStep q.1.1.1 q.2)
      (fun p ↦ ((List.range p.1.1).map fun j ↦ p.2.1.getD j false) ++
        ((List.range p.1.1).map fun j ↦ p.2.2.getD j false))
      (I, (A, B)) I.1).getD i false

/-- Definitional unfolding of `saturationList`. -/
lemma saturationList_def (I : SimpleGraph.FinGraph) (A B : List Bool) :
    saturationList I A B =
      (List.range I.1).map fun i ↦
        (iterUnary (fun q ↦ satStep q.1.1.1 q.2)
          (fun p ↦ ((List.range p.1.1).map fun j ↦ p.2.1.getD j false) ++
            ((List.range p.1.1).map fun j ↦ p.2.2.getD j false))
          (I, (A, B)) I.1).getD i false := by
  rfl

/-- Length of `saturationList I A B`. -/
@[simp]
lemma length_saturationList (I : SimpleGraph.FinGraph) (A B : List Bool) :
    (saturationList I A B).length = I.1 := by
  simp [saturationList_def]

/-- Exact characterization of `saturationList` against `saturation`, proved via
`saturationSeq_stabilizes_card`. -/
theorem saturationList_getD_eq_true_iff (I : SimpleGraph.FinGraph) (A B : List Bool)
    (v : Fin I.1) :
    (saturationList I A B).getD v.1 false = true ↔
      v ∈ saturation I.2 {u : Fin I.1 | A.getD u.1 false = true}
        {u : Fin I.1 | B.getD u.1 false = true} := by
  let A_set : Set (Fin I.1) := {u : Fin I.1 | A.getD u.1 false = true}
  let B_set : Set (Fin I.1) := {u : Fin I.1 | B.getD u.1 false = true}
  have hstab := (saturationSeq_stabilizes_card I.2 A_set B_set).1
  rw [Fintype.card_fin] at hstab
  have hspec := (satPairState_spec I A B I.1).2.1 v
  rw [saturationList_def, list_getD_map_range _ v.2]
  change (iterUnary (fun q ↦ satStep q.1.1.1 q.2) satInit (I, (A, B)) I.1).getD v.1 false =
      true ↔ v ∈ saturation I.2 A_set B_set
  rw [hspec, hstab]

/-- `saturationList` is computable in polynomial time. -/
theorem computableInPolyTime_saturationList :
    ComputableInPolyTime
      (encodeProdList SimpleGraph.encodeFinGraph
        (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)))
      (id : List Bool → List Bool)
      (fun p ↦ saturationList p.1 p.2.1 p.2.2) := by
  let encAB := encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
  let enc := encodeProdList SimpleGraph.encodeFinGraph encAB
  let encU := encodeProdList enc unaryUnit
  let encS := encodeProdList encU (id : List Bool → List Bool)
  have hbound : ComputableInPolyTime enc unaryUnit
      (fun p : SimpleGraph.FinGraph × List Bool × List Bool ↦ p.1.1) :=
    pfst.comp computableInPolyTime_numVertices_finGraph
  have hinitL : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : SimpleGraph.FinGraph × List Bool × List Bool ↦
        (List.range p.1.1).map fun j ↦ p.2.1.getD j false) :=
    hbound.build_bool_list (pgetD (pfst.comp (psnd.comp pfst)) psnd)
  have hinitR : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : SimpleGraph.FinGraph × List Bool × List Bool ↦
        (List.range p.1.1).map fun j ↦ p.2.2.getD j false) :=
    hbound.build_bool_list (pgetD (pfst.comp (psnd.comp psnd)) psnd)
  have hinit : ComputableInPolyTime enc (id : List Bool → List Bool) satInit :=
    (hinitL.prodMk hinitR).comp computableInPolyTime_list_append
  have hI_S : ComputableInPolyTime encS SimpleGraph.encodeFinGraph (fun q ↦ q.1.1.1) :=
    (pfst.comp pfst).comp pfst
  have hN_S : ComputableInPolyTime encS unaryUnit (fun q ↦ q.1.1.1.1) :=
    hI_S.comp computableInPolyTime_numVertices_finGraph
  have hA'_S : ComputableInPolyTime encS (id : List Bool → List Bool)
      (fun q ↦ (List.range q.1.1.1.1).map fun i ↦ q.2.getD i false) :=
    hN_S.build_bool_list (pgetD (pfst.comp psnd) psnd)
  have hB'_S : ComputableInPolyTime encS (id : List Bool → List Bool)
      (fun q ↦ (List.range q.1.1.1.1).map fun i ↦ q.2.getD (q.1.1.1.1 + i) false) :=
    hN_S.build_bool_list (pgetD (pfst.comp psnd) (padd (pfst.comp hN_S) psnd))
  have hpreL : ComputableInPolyTime encS (id : List Bool → List Bool)
      (fun q ↦ preSaturationList q.1.1.1
        ((List.range q.1.1.1.1).map fun i ↦ q.2.getD i false)
        ((List.range q.1.1.1.1).map fun i ↦ q.2.getD (q.1.1.1.1 + i) false)) :=
    (hI_S.prodMk (hA'_S.prodMk hB'_S)).comp computableInPolyTime_preSaturationList
  have hpreR : ComputableInPolyTime encS (id : List Bool → List Bool)
      (fun q ↦ preSaturationList q.1.1.1
        ((List.range q.1.1.1.1).map fun i ↦ q.2.getD (q.1.1.1.1 + i) false)
        ((List.range q.1.1.1.1).map fun i ↦ q.2.getD i false)) :=
    (hI_S.prodMk (hB'_S.prodMk hA'_S)).comp computableInPolyTime_preSaturationList
  have hstep : ComputableInPolyTime encS (id : List Bool → List Bool)
      (fun q ↦ satStep q.1.1.1 q.2) :=
    ((hpreL.prodMk hpreR).comp computableInPolyTime_list_append).of_eq fun _ ↦ rfl
  have hiter : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p ↦ satPairState p.1 p.2.1 p.2.2) := by
    refine hbound.iterate_unary hinit hstep (Polynomial.C 2 * Polynomial.X) fun p j _ ↦ ?_
    have hlen : (iterUnary (fun q ↦ satStep q.1.1.1 q.2) satInit p j).length = p.1.1 + p.1.1 :=
      (satPairState_spec p.1 p.2.1 p.2.2 j).1
    dsimp only [enc, encAB]
    simp only [hlen, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      length_encodeProdList, SimpleGraph.length_encodeFinGraph]
    have hsq : p.1.1 ≤ p.1.1 * p.1.1 := Nat.le_mul_self _
    omega
  exact (hbound.build_bool_list (pgetD (pfst.comp hiter) psnd)).of_eq fun _ ↦ rfl

/-- Saturation operator on `SimpleGraph.FinGraph` Boolean subsets. -/
noncomputable def saturationFinGraph (I : SimpleGraph.FinGraph) (A B : Fin I.1 → Bool) :
    Fin I.1 → Bool :=
  fun v ↦
    (saturationList I ((List.finRange I.1).map A) ((List.finRange I.1).map B)).getD v.1 false

/-- Definitional unfolding of `saturationFinGraph`. -/
lemma saturationFinGraph_def (I : SimpleGraph.FinGraph) (A B : Fin I.1 → Bool) :
    saturationFinGraph I A B =
      fun v ↦
        (saturationList I ((List.finRange I.1).map A)
          ((List.finRange I.1).map B)).getD v.1 false := by
  rfl

/-- Exact agreement of `saturationFinGraph` with `saturation`. -/
theorem saturationFinGraph_eq_true_iff (I : SimpleGraph.FinGraph) (A B : Fin I.1 → Bool)
    (v : Fin I.1) :
    saturationFinGraph I A B v = true ↔
      v ∈ saturation I.2 {u : Fin I.1 | A u = true} {u : Fin I.1 | B u = true} := by
  rw [saturationFinGraph_def, ← set_getD_map_finRange_eq I.1 A,
    ← set_getD_map_finRange_eq I.1 B, saturationList_getD_eq_true_iff]

/-- Computing `saturationFinGraph` from `SimpleGraph.FinGraphSepInstance` into
`SimpleGraph.FinGraphSubset` lies in `ComputableInPolyTime`. -/
theorem computableInPolyTime_saturationFinGraph :
    ComputableInPolyTime SimpleGraph.encodeFinGraphSep SimpleGraph.encodeFinGraphSubset
      (fun x : SimpleGraph.FinGraphSepInstance ↦
        ⟨x.graph, saturationFinGraph x.graph x.leftSet x.rightSet⟩) :=
  (computableInPolyTime_finGraphSep_to_subset saturationList computableInPolyTime_saturationList
    length_saturationList).of_eq fun _ ↦ rfl

/-- Simultaneous computation of `(S(A, B), S(B, A))` as a `SimpleGraph.FinGraphSepInstance`
belongs to `ComputableInPolyTime`. -/
theorem computableInPolyTime_saturationFinGraphSep :
    ComputableInPolyTime SimpleGraph.encodeFinGraphSep SimpleGraph.encodeFinGraphSep
      (fun x : SimpleGraph.FinGraphSepInstance ↦
        ⟨x.graph, saturationFinGraph x.graph x.leftSet x.rightSet,
          saturationFinGraph x.graph x.rightSet x.leftSet⟩) := by
  have hSwap : ComputableInPolyTime SimpleGraph.encodeFinGraphSep
      (encodeProdList SimpleGraph.encodeFinGraph
        (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)))
      (fun x : SimpleGraph.FinGraphSepInstance ↦
        (x.graph,
          ((List.finRange x.graph.1).map x.rightSet,
            (List.finRange x.graph.1).map x.leftSet))) :=
    (computableInPolyTime_finGraphSep_pair.comp pfst).prodMk
      (((computableInPolyTime_finGraphSep_pair.comp psnd).comp psnd).prodMk
        ((computableInPolyTime_finGraphSep_pair.comp psnd).comp pfst))
  have hraw : ComputableInPolyTime SimpleGraph.encodeFinGraphSep
      (encodeProdList SimpleGraph.encodeFinGraph
        (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)))
      (fun x : SimpleGraph.FinGraphSepInstance ↦
        (x.graph,
          (saturationList x.graph ((List.finRange x.graph.1).map x.leftSet)
            ((List.finRange x.graph.1).map x.rightSet),
           saturationList x.graph ((List.finRange x.graph.1).map x.rightSet)
            ((List.finRange x.graph.1).map x.leftSet)))) :=
    (computableInPolyTime_finGraphSep_pair.comp pfst).prodMk
      ((computableInPolyTime_finGraphSep_pair.comp computableInPolyTime_saturationList).prodMk
        (hSwap.comp computableInPolyTime_saturationList))
  refine reencode_out hraw fun x ↦ ?_
  rw [SimpleGraph.encodeFinGraphSep_def]
  exact congrArg (encodeProdList SimpleGraph.encodeFinGraph
      (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)))
    (Prod.ext rfl (Prod.ext
      (map_finRange_getD_eq (length_saturationList _ _ _))
      (map_finRange_getD_eq (length_saturationList _ _ _))))

/-- **Saturation poly-time computation (`content.tex`)**:
`saturationFinGraph` is computable in polynomial time under `SimpleGraph.encodeFinGraphSep` and
computes `saturation` exactly. -/
theorem cor_saturation_polynomial :
    Computability.ComputableInPolyTime SimpleGraph.encodeFinGraphSep
        SimpleGraph.encodeFinGraphSubset
        (fun x : SimpleGraph.FinGraphSepInstance ↦
          ⟨x.graph, saturationFinGraph x.graph x.leftSet x.rightSet⟩) ∧
      ∀ (x : SimpleGraph.FinGraphSepInstance) (v : Fin x.graph.1),
        saturationFinGraph x.graph x.leftSet x.rightSet v = true ↔
          v ∈ saturation x.graph.2
            {u : Fin x.graph.1 | x.leftSet u = true}
            {u : Fin x.graph.1 | x.rightSet u = true} :=
  ⟨computableInPolyTime_saturationFinGraph,
    fun x v ↦ saturationFinGraph_eq_true_iff x.graph x.leftSet x.rightSet v⟩

end PolySaturation

/-! ### 6. Concrete Bit-Vector Saturation Witnesses -/

section SaturationPolyWitnesses

/-- Concrete pre-saturation growth witness for `preSaturationFinGraph` on
`SimpleGraph.fiveVertexGem`: `preSaturationFinGraph` strictly grows beyond `{1}`. -/
theorem fiveVertexGem_preSaturationFinGraph_growth :
    ∃ v : Fin 5,
      preSaturationFinGraph ⟨5, SimpleGraph.fiveVertexGem⟩
          (fun u ↦ decide (u = 1)) (fun u ↦ decide (u = 0)) v = true ∧
        v ≠ 1 := by
  have hset1 : {u : Fin 5 | decide (u = 1) = true} = ({1} : Set (Fin 5)) := by
    ext u; simp
  have hset0 : {u : Fin 5 | decide (u = 0) = true} = ({0} : Set (Fin 5)) := by
    ext u; simp
  obtain ⟨v, hvpre, hvnot1⟩ :=
    Set.exists_of_ssubset fiveVertexGem_preSaturation_strict_growth.2.2.2.2.1
  refine ⟨v, ?_, fun h ↦ hvnot1 (h ▸ rfl)⟩
  rw [preSaturationFinGraph_eq_true_iff, hset1, hset0]
  exact hvpre

/-- Concrete fixed-point witness for `saturationFinGraph` on `k2JoinIndepThree`: saturating `{0}`
against `{1}` leaves `{0}` fixed. -/
theorem k2JoinIndepThree_saturationFinGraph_eq :
    ∀ v : Fin 5,
      saturationFinGraph ⟨5, k2JoinIndepThree⟩
          (fun u ↦ decide (u = 0)) (fun u ↦ decide (u = 1)) v = true ↔
        v = 0 := by
  intro v
  have hset0 : {u : Fin 5 | decide (u = 0) = true} = ({0} : Set (Fin 5)) := by
    ext u; simp
  have hset1 : {u : Fin 5 | decide (u = 1) = true} = ({1} : Set (Fin 5)) := by
    ext u; simp
  rw [saturationFinGraph_eq_true_iff, hset0, hset1]
  dsimp only
  have hsat := (isSaturated_iff.mp k2JoinIndepThree_saturated_not_separable.2.2.2.2.1).1
  rw [hsat, Set.mem_singleton_iff]

end SaturationPolyWitnesses

end Papers.arxiv_2404_17564
