module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnaud Mary, "Enumeration of minimal
   transversals of hypergraphs of bounded VC-dimension", arXiv:2407.00694,
   https://arxiv.org/abs/2407.00694. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_00694.Encoding

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# `Trans-Hyp` Instances, Polynomial-Time Transversal Subroutines, and `FinTM2` Step Lower Bounds

This module defines the `Trans-Hyp` problem carrier (`TransHypInstance`, `encodeTransHyp`,
`IsTransHypPair`, `IsValidTransHyp`, `IsDualPair`), polynomial-time subroutines for testing
transversals (`isTransversalBits`), testing minimal transversals (`isMinimalTransversalBits`),
greedily shrinking transversals to minimal transversals (`shrinkTransversalBits`), base-`B`
tuple digit extraction (`tupleDigit`), and budgeted capped exponentiation (`powCap`), together with
syntactic input-length step lower bounds for `Turing.FinTM2` Boolean decision machines, supporting
Arnaud Mary, *Enumeration of minimal transversals of hypergraphs of bounded VC-dimension*
(`arXiv:2407.00694`, 2026-01-30 revision).

## Main declarations

- `Papers.arxiv_2407_00694.TransHypInstance`, `Papers.arxiv_2407_00694.encodeTransHyp`,
  `Papers.arxiv_2407_00694.length_encodeTransHyp`,
  `Papers.arxiv_2407_00694.encodeTransHyp_injective`,
  `Papers.arxiv_2407_00694.computableInPolyTime_fst_transHyp`,
  `Papers.arxiv_2407_00694.computableInPolyTime_snd_transHyp`,
  `Papers.arxiv_2407_00694.IsTransHypPair`, `Papers.arxiv_2407_00694.IsValidTransHyp`,
  `Papers.arxiv_2407_00694.IsDualPair`: `Trans-Hyp` instance carrier, encoding, and validity /
  duality predicates.
- `Papers.arxiv_2407_00694.isTransversalBits`,
  `Papers.arxiv_2407_00694.computableInPolyTime_isTransversalBits`,
  `Papers.arxiv_2407_00694.isMinimalTransversalBits`,
  `Papers.arxiv_2407_00694.computableInPolyTime_isMinimalTransversalBits`,
  `Papers.arxiv_2407_00694.shrinkTransversalBits`,
  `Papers.arxiv_2407_00694.isMinimalTransversal_decodeFinsetBits_shrinkTransversalBits`,
  `Papers.arxiv_2407_00694.computableInPolyTime_shrinkTransversalBits`: polynomial-time
  transversal testing and greedy minimal-transversal shrinking.
- `Papers.arxiv_2407_00694.tupleDigit`,
  `Papers.arxiv_2407_00694.computableInPolyTime_pow_const`,
  `Papers.arxiv_2407_00694.computableInPolyTime_tupleDigit`,
  `Papers.arxiv_2407_00694.exists_lt_pow_tupleDigit_eq`,
  `Papers.arxiv_2407_00694.powCap`, `Papers.arxiv_2407_00694.powCap_eq_min_pow`,
  `Papers.arxiv_2407_00694.computableInPolyTime_powCap`: base-`B` tuple indexing and budgeted
  capped exponentiation.
- `Papers.arxiv_2407_00694.spernerPairFinHypergraph`,
  `Papers.arxiv_2407_00694.spernerPairDualFinHypergraph`,
  `Papers.arxiv_2407_00694.spernerPairFinHypergraph_dual_and_partial`: concrete `Fin 3` benchmark
  sanity checks.
- `Papers.arxiv_2407_00694.stmtPopBound`, `Papers.arxiv_2407_00694.finTM2StepPopBound`,
  `Papers.arxiv_2407_00694.tm2OutputsInTime_input_length_le`,
  `Papers.arxiv_2407_00694.tm2OutputsInTime_input_length_le_of_singleton_bool`,
  `Papers.arxiv_2407_00694.computableInTime_exists_input_length_le_of_encodeBool`,
  `Papers.arxiv_2407_00694.inDTIME_exists_input_length_le`: `FinTM2` input-length step lower
  bounds.

## Source correspondence

From `vcdim4.tex` (`arXiv:2407.00694`, 2026-01-30 revision):

- Section 1 (Introduction, lines 135–142): `TransHypInstance`, `encodeTransHyp`,
  `IsTransHypPair`, `IsValidTransHyp`, `IsDualPair`.
- Section 3:
  `isTransversalBits`, `isMinimalTransversalBits`, `shrinkTransversalBits`, `tupleDigit`,
  `powCap`, `finTM2StepPopBound`, `inDTIME_exists_input_length_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_00694

open scoped Finset
open Computability Turing StateTransition

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma pmin {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ min (f x) (g x)) :=
  (ComputableInPolyTime.ite (ple hf hg) hf hg).of_eq fun x ↦ by
    simp only [decide_eq_true_eq, Nat.min_def]
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end LocalCombinators

/-! ### `Trans-Hyp` Carrier, Encoding, and Polynomial-Time Transversal Subroutines -/

/-- Canonical instance carrier for the `Trans-Hyp` hypergraph dualization problem: an ordered pair
`(\mathcal{H}, \mathcal{G})` of finite hypergraphs. -/
abbrev TransHypInstance : Type := FinHypergraph × FinHypergraph

/-- Canonical disjoint-sum encoding of `I : TransHypInstance` pairing `encodeFinHypergraph I.1`
with `encodeFinHypergraph I.2`. -/
def encodeTransHyp :
    TransHypInstance → List (((Unit ⊕ Unit) ⊕ Bool) ⊕ ((Unit ⊕ Unit) ⊕ Bool)) :=
  encodeProdList encodeFinHypergraph encodeFinHypergraph

lemma encodeTransHyp_def :
    encodeTransHyp = encodeProdList encodeFinHypergraph encodeFinHypergraph := rfl

@[simp, grind =] lemma encodeTransHyp_apply (H G : FinHypergraph) :
    encodeTransHyp (H, G) =
      (encodeFinHypergraph H).map Sum.inl ++ (encodeFinHypergraph G).map Sum.inr :=
  encodeProdList_apply encodeFinHypergraph encodeFinHypergraph H G

/-- The encoding length of `I : TransHypInstance` is the sum of the encoding lengths of `I.1` and
`I.2`. -/
@[simp, grind =] theorem length_encodeTransHyp (I : TransHypInstance) :
    (encodeTransHyp I).length =
      (I.1.1 + #I.1.2 + #I.1.2 * I.1.1) + (I.2.1 + #I.2.2 + #I.2.2 * I.2.1) := by
  rcases I with ⟨H, G⟩; simp [encodeTransHyp_apply]

/-- `encodeTransHyp` is injective on `TransHypInstance`. -/
theorem encodeTransHyp_injective : Function.Injective encodeTransHyp := by
  rintro ⟨H₁, G₁⟩ ⟨H₂, G₂⟩ h
  have hH : encodeFinHypergraph H₁ = encodeFinHypergraph H₂ := by
    simpa [encodeTransHyp_apply, List.filterMap_append, List.filterMap_map, Function.comp_def] using
      congrArg (List.filterMap Sum.getLeft?) h
  have hG : encodeFinHypergraph G₁ = encodeFinHypergraph G₂ := by
    simpa [encodeTransHyp_apply, List.filterMap_append, List.filterMap_map, Function.comp_def] using
      congrArg (List.filterMap Sum.getRight?) h
  exact Prod.ext (encodeFinHypergraph_injective hH) (encodeFinHypergraph_injective hG)

/-- Projecting the first hypergraph `I.1` from `I : TransHypInstance` is computable in polynomial
time. -/
theorem computableInPolyTime_fst_transHyp :
    ComputableInPolyTime encodeTransHyp encodeFinHypergraph Prod.fst :=
  computableInPolyTime_fst encodeFinHypergraph encodeFinHypergraph

/-- Projecting the second hypergraph `I.2` from `I : TransHypInstance` is computable in polynomial
time. -/
theorem computableInPolyTime_snd_transHyp :
    ComputableInPolyTime encodeTransHyp encodeFinHypergraph Prod.snd :=
  computableInPolyTime_snd encodeFinHypergraph encodeFinHypergraph

/-- Input-pair promise for `Trans-Hyp` without the Sperner restriction: `H` and `G` share the
same vertex set `Fin n` and `G ⊆ H.transversalDual`. -/
def IsTransHypPair (I : TransHypInstance) : Prop :=
  ∃ h : I.1.1 = I.2.1, (h ▸ I.2.2) ⊆ I.1.2.transversalDual

lemma isTransHypPair_def (I : TransHypInstance) :
    IsTransHypPair I ↔ ∃ h : I.1.1 = I.2.1, (h ▸ I.2.2) ⊆ I.1.2.transversalDual := Iff.rfl

@[simp, grind =] theorem isTransHypPair_mk_same_iff {n : ℕ} {H G : Finset (Finset (Fin n))} :
    IsTransHypPair (⟨n, H⟩, ⟨n, G⟩) ↔ G ⊆ H.transversalDual :=
  ⟨fun ⟨_, hG⟩ ↦ hG, fun hG ↦ ⟨rfl, hG⟩⟩

/-- Every `Trans-Hyp` input pair has equal vertex counts on both hypergraphs. -/
theorem IsTransHypPair.numVertices_eq {I : TransHypInstance} (h : IsTransHypPair I) :
    I.1.1 = I.2.1 := h.1

/-- Promise validity predicate for Sperner `Trans-Hyp` instances `I = (H, G)`: `H` and `G` share
the same vertex set `Fin n`, `H` is a Sperner antichain under inclusion, and every hyperedge of `G`
belongs to the transversal dual `H.transversalDual`. -/
def IsValidTransHyp (I : TransHypInstance) : Prop :=
  ∃ h : I.1.1 = I.2.1,
    IsAntichain (· ⊆ ·) (I.1.2 : Set (Finset (Fin I.1.1))) ∧ (h ▸ I.2.2) ⊆ I.1.2.transversalDual

lemma isValidTransHyp_def (I : TransHypInstance) :
    IsValidTransHyp I ↔ ∃ h : I.1.1 = I.2.1,
      IsAntichain (· ⊆ ·) (I.1.2 : Set (Finset (Fin I.1.1))) ∧
        (h ▸ I.2.2) ⊆ I.1.2.transversalDual := Iff.rfl

@[simp, grind =] theorem isValidTransHyp_mk_same_iff {n : ℕ} {H G : Finset (Finset (Fin n))} :
    IsValidTransHyp (⟨n, H⟩, ⟨n, G⟩) ↔
      IsAntichain (· ⊆ ·) (H : Set (Finset (Fin n))) ∧ G ⊆ H.transversalDual :=
  ⟨fun ⟨_, hA, hG⟩ ↦ ⟨hA, hG⟩, fun ⟨hA, hG⟩ ↦ ⟨rfl, hA, hG⟩⟩

/-- Every valid Sperner `Trans-Hyp` instance has equal vertex counts on both hypergraphs. -/
theorem IsValidTransHyp.numVertices_eq {I : TransHypInstance} (h : IsValidTransHyp I) :
    I.1.1 = I.2.1 := h.1

/-- Every valid Sperner `Trans-Hyp` instance is in particular a `Trans-Hyp` input pair. -/
theorem IsValidTransHyp.isTransHypPair {I : TransHypInstance} (h : IsValidTransHyp I) :
    IsTransHypPair I :=
  let ⟨h1, _, h2⟩ := h; ⟨h1, h2⟩

/-- Duality predicate on `I = (H, G) : TransHypInstance`: `H` and `G` share the same vertex set
`Fin n` and `G = H.transversalDual`. -/
def IsDualPair (I : TransHypInstance) : Prop :=
  ∃ h : I.1.1 = I.2.1, (h ▸ I.2.2) = I.1.2.transversalDual

lemma isDualPair_def (I : TransHypInstance) :
    IsDualPair I ↔ ∃ h : I.1.1 = I.2.1, (h ▸ I.2.2) = I.1.2.transversalDual := Iff.rfl

@[simp, grind =] theorem isDualPair_mk_same_iff {n : ℕ} {H G : Finset (Finset (Fin n))} :
    IsDualPair (⟨n, H⟩, ⟨n, G⟩) ↔ G = H.transversalDual :=
  ⟨fun ⟨_, hG⟩ ↦ hG, fun hG ↦ ⟨rfl, hG⟩⟩

/-- Every dual pair of finite hypergraphs has equal vertex counts. -/
theorem IsDualPair.numVertices_eq {I : TransHypInstance} (h : IsDualPair I) :
    I.1.1 = I.2.1 := h.1

/-- Every dual pair is a `Trans-Hyp` input pair. -/
theorem IsDualPair.isTransHypPair {I : TransHypInstance} (h : IsDualPair I) :
    IsTransHypPair I :=
  let ⟨h1, hEq⟩ := h; ⟨h1, hEq.le⟩

/-- Every Sperner hypergraph paired with its exact transversal dual forms a valid `Trans-Hyp`
instance. -/
theorem IsDualPair.isValidTransHyp_of_isAntichain {I : TransHypInstance}
    (hA : IsAntichain (· ⊆ ·) (I.1.2 : Set (Finset (Fin I.1.1)))) (hD : IsDualPair I) :
    IsValidTransHyp I :=
  let ⟨h, hEq⟩ := hD; ⟨h, hA, hEq.le⟩

/-- Decides whether the vertex subset of `Fin I.1` decoded from `T_bits` is a transversal of
`I.2`. -/
def isTransversalBits (I : FinHypergraph) (T_bits : List Bool) : Bool :=
  decide (I.2.IsTransversal (decodeFinsetBits I.1 T_bits))

lemma isTransversalBits_def (I : FinHypergraph) (T_bits : List Bool) :
    isTransversalBits I T_bits = decide (I.2.IsTransversal (decodeFinsetBits I.1 T_bits)) := rfl

@[simp, grind =] theorem isTransversalBits_eq_true_iff {I : FinHypergraph} {T_bits : List Bool} :
    isTransversalBits I T_bits = true ↔ I.2.IsTransversal (decodeFinsetBits I.1 T_bits) :=
  decide_eq_true_iff

/-- Deciding whether `T_bits` encodes a transversal of `I : FinHypergraph` is computable in
polynomial time. -/
theorem computableInPolyTime_isTransversalBits :
    ComputableInPolyTime (encodeProdList encodeFinHypergraph (id : List Bool → List Bool))
      encodeBool (fun p ↦ isTransversalBits p.1 p.2) := by
  let enc := encodeProdList encodeFinHypergraph (id : List Bool → List Bool)
  let encJI := encodeProdList (encodeProdList enc unaryUnit) unaryUnit
  have hn : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.1) :=
    pfst.comp computableInPolyTime_numVertices_finHypergraph
  have hm : ComputableInPolyTime enc unaryUnit (fun p ↦ #p.1.2) :=
    pfst.comp computableInPolyTime_numEdges_finHypergraph
  have hbits : ComputableInPolyTime enc id
      (fun p ↦ (sortedHyperedges p.1.2).flatMap encodeFinsetBits) :=
    pfst.comp computableInPolyTime_edgeBits_finHypergraph
  have hnJI : ComputableInPolyTime encJI unaryUnit (fun u ↦ u.1.1.1.1) :=
    (pfst.comp pfst).comp hn
  have hbitsJI : ComputableInPolyTime encJI id
      (fun u ↦ (sortedHyperedges u.1.1.1.2).flatMap encodeFinsetBits) :=
    (pfst.comp pfst).comp hbits
  have hTJI : ComputableInPolyTime encJI id (fun u ↦ u.1.1.2) := (pfst.comp pfst).comp psnd
  have hjJI : ComputableInPolyTime encJI unaryUnit (fun u ↦ u.1.2) := pfst.comp psnd
  have hiJI : ComputableInPolyTime encJI unaryUnit (fun u ↦ u.2) := psnd
  have hhitEdge := (pfst.comp hn).exists_lt
    ((pgetD hbitsJI (padd (pmul hjJI hnJI) hiJI)).and (pgetD hTJI hiJI))
  refine (hm.forall_lt hhitEdge).of_eq fun ⟨I, T_bits⟩ ↦ Bool.eq_iff_iff.mpr ?_
  simp only [List.all_eq_true, List.mem_range, List.any_eq_true, Bool.and_eq_true,
    Function.comp_apply, isTransversalBits_eq_true_iff, Finset.isTransversal_iff]
  refine ⟨fun h E hE ↦ ?_, fun h j hj ↦ ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (mem_sortedHyperedges_iff.mpr hE)
    have hjc : j < #I.2 := by rwa [← length_sortedHyperedges]
    obtain ⟨i, hi, heBit, hTBit⟩ := h j hjc
    rw [getD_hyperedgeBits I hjc ⟨i, hi⟩, decide_eq_true_eq] at heBit
    exact ⟨⟨i, hi⟩, Finset.mem_inter.mpr ⟨mem_decodeFinsetBits_iff.mpr hTBit, heBit⟩⟩
  · have hj' : j < (sortedHyperedges I.2).length := by rw [length_sortedHyperedges]; exact hj
    obtain ⟨i, hi⟩ := h _ (mem_sortedHyperedges_iff.mp (List.getElem_mem hj'))
    rw [Finset.mem_inter, mem_decodeFinsetBits_iff] at hi
    exact ⟨i.1, i.2, by rw [getD_hyperedgeBits I hj i, decide_eq_true_eq]; exact hi.2, hi.1⟩

/-- Decides whether the vertex subset of `Fin I.1` decoded from `T_bits` is an inclusion-minimal
transversal of `I.2`. -/
def isMinimalTransversalBits (I : FinHypergraph) (T_bits : List Bool) : Bool :=
  decide (I.2.IsMinimalTransversal (decodeFinsetBits I.1 T_bits))

lemma isMinimalTransversalBits_def (I : FinHypergraph) (T_bits : List Bool) :
    isMinimalTransversalBits I T_bits =
      decide (I.2.IsMinimalTransversal (decodeFinsetBits I.1 T_bits)) := rfl

@[simp, grind =]
theorem isMinimalTransversalBits_eq_true_iff {I : FinHypergraph} {T_bits : List Bool} :
    isMinimalTransversalBits I T_bits = true ↔
      I.2.IsMinimalTransversal (decodeFinsetBits I.1 T_bits) :=
  decide_eq_true_iff

private lemma decodeFinsetBits_set_false_eq_erase {n : ℕ} {bs : List Bool}
    (hlen : bs.length = n) (x : Fin n) :
    decodeFinsetBits n (bs.set x.1 false) = (decodeFinsetBits n bs).erase x := by
  ext i; simp only [mem_decodeFinsetBits_iff, Finset.mem_erase]
  by_cases hix : i = x
  · subst hix; rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_set, hlen]; exact i.2)]; simp
  · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne fun h ↦ hix (Fin.ext h.symm),
      ← List.getD_eq_getElem?_getD]
    exact ⟨fun hb ↦ ⟨hix, hb⟩, fun ⟨_, hb⟩ ↦ hb⟩

private lemma decodeFinsetBits_norm_eq (n : ℕ) (bs : List Bool) :
    decodeFinsetBits n ((List.range n).map fun i ↦ bs.getD i false) = decodeFinsetBits n bs := by
  ext i
  rw [mem_decodeFinsetBits_iff, mem_decodeFinsetBits_iff, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp [i.2])]; simp

/-- Deciding whether `T_bits` encodes an inclusion-minimal transversal of `I : FinHypergraph` is
computable in polynomial time. -/
theorem computableInPolyTime_isMinimalTransversalBits :
    ComputableInPolyTime (encodeProdList encodeFinHypergraph (id : List Bool → List Bool))
      encodeBool (fun p ↦ isMinimalTransversalBits p.1 p.2) := by
  let enc := encodeProdList encodeFinHypergraph (id : List Bool → List Bool)
  let encX := encodeProdList enc unaryUnit
  have hn : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.1) :=
    pfst.comp computableInPolyTime_numVertices_finHypergraph
  have hnorm : ComputableInPolyTime enc id
      (fun p : FinHypergraph × List Bool ↦ (List.range p.1.1).map fun i ↦ p.2.getD i false) :=
    hn.build_bool_list (pgetD (pfst.comp psnd) psnd)
  have hsetErase : ComputableInPolyTime encX id
      (fun q : (FinHypergraph × List Bool) × ℕ ↦
        ((List.range q.1.1.1).map fun i ↦ q.1.2.getD i false).set q.2 false) :=
    (((pfst.comp hnorm).prodMk psnd).prodMk (pconst false)).comp computableInPolyTime_list_set
  have hchkErase := (pgetD (pfst.comp psnd) psnd).not.or
    ((((pfst.comp pfst).prodMk hsetErase).comp computableInPolyTime_isTransversalBits).not)
  refine (computableInPolyTime_isTransversalBits.and (hn.forall_lt hchkErase)).of_eq
    fun ⟨I, T_bits⟩ ↦ Bool.eq_iff_iff.mpr ?_
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', Function.comp_apply, isTransversalBits_eq_true_iff,
    isMinimalTransversalBits_eq_true_iff, isMinimalTransversal_iff_erase]
  refine and_congr_right fun _ ↦ ?_
  let T_norm := (List.range I.1).map fun i ↦ T_bits.getD i false
  have hlen : T_norm.length = I.1 := by simp [T_norm]
  refine ⟨fun h x hx ↦ ?_, fun h k hk ↦ ?_⟩
  · rcases h x.1 x.2 with hfalse | hnotTr
    · rw [mem_decodeFinsetBits_iff.mp hx] at hfalse; cases hfalse
    · change isTransversalBits I (T_norm.set x.1 false) = false at hnotTr
      rw [Bool.eq_false_iff, Ne, isTransversalBits_eq_true_iff,
        decodeFinsetBits_set_false_eq_erase hlen x, decodeFinsetBits_norm_eq] at hnotTr
      exact hnotTr
  · by_cases hkbit : T_bits.getD k false = true
    · right
      change isTransversalBits I (T_norm.set k false) = false
      rw [Bool.eq_false_iff, Ne, isTransversalBits_eq_true_iff,
        decodeFinsetBits_set_false_eq_erase hlen ⟨k, hk⟩, decodeFinsetBits_norm_eq]
      exact h ⟨k, hk⟩ (mem_decodeFinsetBits_iff.mpr hkbit)
    · exact Or.inl (Bool.eq_false_iff.mpr hkbit)

/-- Greedily shrinks a transversal bit-vector `T_bits` on `I : FinHypergraph` into an `I.1`-bit
characteristic vector of an inclusion-minimal transversal contained in
`decodeFinsetBits I.1 T_bits` by testing deletion of vertices `0, 1, ..., I.1 - 1` in order. -/
def shrinkTransversalBits (I : FinHypergraph) (T_bits : List Bool) : List Bool :=
  iterUnary
    (fun q ↦
      if isTransversalBits q.1.1.1 (q.2.set q.1.2 false) then q.2.set q.1.2 false else q.2)
    (fun p ↦ (List.range p.1.1).map fun i ↦ p.2.getD i false) (I, T_bits) I.1

lemma shrinkTransversalBits_def (I : FinHypergraph) (T_bits : List Bool) :
    shrinkTransversalBits I T_bits =
      iterUnary
        (fun q ↦
          if isTransversalBits q.1.1.1 (q.2.set q.1.2 false) then q.2.set q.1.2 false else q.2)
        (fun p ↦ (List.range p.1.1).map fun i ↦ p.2.getD i false) (I, T_bits) I.1 := rfl

section ShrinkHelpers

private abbrev shrinkStep (q : ((FinHypergraph × List Bool) × ℕ) × List Bool) : List Bool :=
  if isTransversalBits q.1.1.1 (q.2.set q.1.2 false) then q.2.set q.1.2 false else q.2

private abbrev shrinkInit (p : FinHypergraph × List Bool) : List Bool :=
  (List.range p.1.1).map fun i ↦ p.2.getD i false

private lemma length_iter_shrink (I : FinHypergraph) (T_bits : List Bool) (k : ℕ) :
    (iterUnary shrinkStep shrinkInit (I, T_bits) k).length = I.1 := by
  induction k with
  | zero => simp [shrinkInit]
  | succ k ih => rw [iterUnary_succ]; dsimp only [shrinkStep]; split_ifs <;> simp [ih]

end ShrinkHelpers

/-- `shrinkTransversalBits I T_bits` always has exact length `I.1`. -/
@[simp, grind =] theorem length_shrinkTransversalBits (I : FinHypergraph) (T_bits : List Bool) :
    (shrinkTransversalBits I T_bits).length = I.1 :=
  length_iter_shrink I T_bits I.1

/-- `shrinkTransversalBits I T_bits` decodes to a subset of `decodeFinsetBits I.1 T_bits`. -/
theorem decodeFinsetBits_shrinkTransversalBits_subset (I : FinHypergraph) (T_bits : List Bool) :
    decodeFinsetBits I.1 (shrinkTransversalBits I T_bits) ⊆ decodeFinsetBits I.1 T_bits := by
  rw [shrinkTransversalBits_def]
  suffices ∀ k : ℕ, decodeFinsetBits I.1 (iterUnary shrinkStep shrinkInit (I, T_bits) k) ⊆
      decodeFinsetBits I.1 T_bits from this I.1
  intro k; induction k with
  | zero => rw [iterUnary_zero, shrinkInit, decodeFinsetBits_norm_eq]
  | succ k ih =>
    rw [iterUnary_succ]; dsimp only [shrinkStep]; split_ifs
    · refine Finset.Subset.trans (fun i hi ↦ ?_) ih
      rw [mem_decodeFinsetBits_iff] at hi ⊢
      by_cases hik : i.1 = k
      · have hlt : k < ((iterUnary shrinkStep shrinkInit (I, T_bits) k).set k false).length := by
          rw [List.length_set, length_iter_shrink]; exact hik ▸ i.2
        rw [hik, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
          List.getElem_set_self] at hi
        cases hi
      · rwa [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hik),
          ← List.getD_eq_getElem?_getD] at hi
    · exact ih

/-- If `T_bits` decodes to a transversal of `I.2`, then `shrinkTransversalBits I T_bits` decodes
to an inclusion-minimal transversal of `I.2`. -/
theorem isMinimalTransversal_decodeFinsetBits_shrinkTransversalBits
    {I : FinHypergraph} {T_bits : List Bool}
    (hT : I.2.IsTransversal (decodeFinsetBits I.1 T_bits)) :
    I.2.IsMinimalTransversal (decodeFinsetBits I.1 (shrinkTransversalBits I T_bits)) := by
  have hinv : ∀ k ≤ I.1,
      let S := decodeFinsetBits I.1 (iterUnary shrinkStep shrinkInit (I, T_bits) k)
      I.2.IsTransversal S ∧ ∀ j : Fin I.1, j.1 < k → j ∈ S → ¬ I.2.IsTransversal (S.erase j) := by
    intro k; induction k with
    | zero =>
      intro _; simp only [iterUnary_zero, shrinkInit, decodeFinsetBits_norm_eq]
      exact ⟨hT, fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      obtain ⟨hTr, hMin⟩ := ih (Nat.le_of_succ_le hk)
      let cur := iterUnary shrinkStep shrinkInit (I, T_bits) k
      let S := decodeFinsetBits I.1 cur
      let kFin : Fin I.1 := ⟨k, hk⟩
      have herase_eq : decodeFinsetBits I.1 (cur.set k false) = S.erase kFin :=
        decodeFinsetBits_set_false_eq_erase (length_iter_shrink I T_bits k) kFin
      rw [iterUnary_succ]
      dsimp only [shrinkStep]
      split_ifs with hcan
      · rw [isTransversalBits_eq_true_iff, herase_eq] at hcan; rw [herase_eq]
        refine ⟨hcan, fun j hjk hjmem htr' ↦ ?_⟩
        have hjk_ne : j ≠ kFin := (Finset.mem_erase.mp hjmem).1
        have hjlt : j.1 < k :=
          Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hjk) fun heq ↦ hjk_ne (Fin.ext heq)
        have hsub : (S.erase kFin).erase j ⊆ S.erase j := fun x hx ↦ by
          simp only [Finset.mem_erase] at hx ⊢; exact ⟨hx.1, hx.2.2⟩
        exact hMin j hjlt (Finset.mem_erase.mp hjmem).2 (htr'.mono hsub)
      · have hnot : ¬ I.2.IsTransversal (S.erase kFin) := by
          rwa [← herase_eq, ← isTransversalBits_eq_true_iff]
        refine ⟨hTr, fun j hjk hjS ↦ ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hjk) with hjlt | hjeq
        · exact hMin j hjlt hjS
        · have hjEq : j = kFin := Fin.ext hjeq
          exact hjEq ▸ hnot
  obtain ⟨hTr, hMin⟩ := hinv I.1 le_rfl
  exact isMinimalTransversal_iff_erase.mpr ⟨hTr, fun x hx ↦ hMin x x.2 hx⟩

/-- Greedily shrinking a transversal bit-vector via `shrinkTransversalBits` is computable in
polynomial time. -/
theorem computableInPolyTime_shrinkTransversalBits :
    ComputableInPolyTime (encodeProdList encodeFinHypergraph (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ shrinkTransversalBits p.1 p.2) := by
  let enc := encodeProdList encodeFinHypergraph (id : List Bool → List Bool)
  let encStep := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
  have hn : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.1) :=
    pfst.comp computableInPolyTime_numVertices_finHypergraph
  have hinit : ComputableInPolyTime enc id shrinkInit :=
    hn.build_bool_list (pgetD (pfst.comp psnd) psnd)
  have hcand : ComputableInPolyTime encStep id
      (fun q : ((FinHypergraph × List Bool) × ℕ) × List Bool ↦ q.2.set q.1.2 false) :=
    ((psnd.prodMk (pfst.comp psnd)).prodMk (pconst false)).comp computableInPolyTime_list_set
  have hcond := (((pfst.comp pfst).comp pfst).prodMk hcand).comp
    computableInPolyTime_isTransversalBits
  exact hn.iterate_unary hinit (ComputableInPolyTime.ite hcond hcand psnd) Polynomial.X
    fun ⟨I, T_bits⟩ j _ ↦ by
      rw [length_iter_shrink]
      simp only [enc, Polynomial.eval_X, length_encodeProdList, length_encodeFinHypergraph, id_eq]
      omega

/-! ### Base-`B` Tuple Indexing and Budgeted Capped Exponentiation -/

/-- Extracts the `r`-th base-`base` digit `(idx / base ^ r) % base` of a tuple index `idx`. -/
def tupleDigit (base idx r : ℕ) : ℕ := (idx / base ^ r) % base

lemma tupleDigit_def (base idx r : ℕ) : tupleDigit base idx r = (idx / base ^ r) % base := rfl

@[simp, grind =] lemma tupleDigit_zero_right (base idx : ℕ) :
    tupleDigit base idx 0 = idx % base := by simp [tupleDigit_def]

/-- Every base-`base` digit of `idx` is strictly less than `base` when `0 < base`. -/
theorem tupleDigit_lt {base : ℕ} (idx r : ℕ) (hB : 0 < base) : tupleDigit base idx r < base :=
  Nat.mod_lt _ hB

/-- Raising a natural number `n` to any fixed constant power `k : ℕ` in unary is computable in
polynomial time. -/
theorem computableInPolyTime_pow_const (k : ℕ) :
    ComputableInPolyTime unaryUnit unaryUnit (fun n ↦ n ^ k) :=
  (computableInPolyTime_evalPoly_unary unaryUnit (Polynomial.X ^ k)).of_eq fun n ↦ by simp

/-- Extracting the `r`-th base-`base` tuple digit `tupleDigit base idx r` for any fixed coordinate
`r : ℕ` in unary is computable in polynomial time. -/
theorem computableInPolyTime_tupleDigit (r : ℕ) :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit
      (fun p ↦ tupleDigit p.1 p.2 r) :=
  pmod (pdiv psnd (pfst.comp (computableInPolyTime_pow_const r))) pfst

/-- Base-`B` tuple indexing surjection: for any `B > 0` and any `k`-tuple `f : Fin k → Fin B`,
there exists an index `idx < B ^ k` whose `r`-th base-`B` digit equals `(f r).1` for every
`r : Fin k`. -/
theorem exists_lt_pow_tupleDigit_eq {B k : ℕ} (hB : 0 < B) (f : Fin k → Fin B) :
    ∃ idx < B ^ k, ∀ r : Fin k, tupleDigit B idx r.1 = (f r).1 := by
  induction k with
  | zero => exact ⟨0, by simp, fun r ↦ r.elim0⟩
  | succ k ih =>
    obtain ⟨idx', hidx', hdig'⟩ := ih (fun i ↦ f i.succ)
    refine ⟨(f 0).1 + B * idx', ?_, ?_⟩
    · have hf0 : (f 0).1 < B := (f 0).2
      have hmul : B * (idx' + 1) ≤ B * B ^ k := Nat.mul_le_mul_left B (Nat.succ_le_of_lt hidx')
      rw [Nat.mul_succ] at hmul; rw [pow_succ']; omega
    · intro r
      refine Fin.cases ?_ (fun i ↦ ?_) r
      · simp only [Fin.val_zero, tupleDigit_zero_right]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (f 0).2]
      · rw [Fin.val_succ, tupleDigit_def, pow_succ', ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (f 0).2, zero_add]
        exact hdig' i

private abbrev powCapStep (q : (((ℕ × ℕ) × ℕ) × ℕ) × List Bool) : List Bool :=
  List.replicate (min (q.2.length * q.1.1.1.1) (q.1.1.1.2 + 1)) true

private abbrev powCapInit (p : (ℕ × ℕ) × ℕ) : List Bool :=
  List.replicate (min 1 (p.1.2 + 1)) true

/-- Budgeted capped exponentiation `min (m ^ r) (B + 1)` computed via `r` unary steps with state
length never exceeding `B + 1`. -/
def powCap (m r B : ℕ) : ℕ :=
  (iterUnary
    (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × List Bool ↦
      List.replicate (min (q.2.length * q.1.1.1.1) (q.1.1.1.2 + 1)) true)
    (fun p : (ℕ × ℕ) × ℕ ↦ List.replicate (min 1 (p.1.2 + 1)) true) ((m, B), r) r).length

lemma powCap_def (m r B : ℕ) :
    powCap m r B =
      (iterUnary
        (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × List Bool ↦
          List.replicate (min (q.2.length * q.1.1.1.1) (q.1.1.1.2 + 1)) true)
        (fun p : (ℕ × ℕ) × ℕ ↦ List.replicate (min 1 (p.1.2 + 1)) true) ((m, B), r) r).length :=
  rfl

private lemma min_mul_cap (a m B : ℕ) : min (min a (B + 1) * m) (B + 1) = min (a * m) (B + 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · by_cases ha : a ≤ B + 1
    · rw [min_eq_left ha]
    · have ha' : B + 1 ≤ a := by omega
      rw [min_eq_right ha', min_eq_right (Nat.le_mul_of_pos_right _ hm),
        min_eq_right (ha'.trans (Nat.le_mul_of_pos_right a hm))]

private lemma iterUnary_powCap_eq (m r B k : ℕ) :
    iterUnary powCapStep powCapInit ((m, B), r) k = List.replicate (min (m ^ k) (B + 1)) true := by
  induction k with
  | zero => simp [powCapInit]
  | succ k ih =>
    rw [iterUnary_succ, ih]
    dsimp only [powCapStep]
    rw [List.length_replicate, min_mul_cap, pow_succ]

/-- `powCap m r B` equals `min (m ^ r) (B + 1)` for all `m, r, B : ℕ`. -/
@[simp, grind =] theorem powCap_eq_min_pow (m r B : ℕ) : powCap m r B = min (m ^ r) (B + 1) := by
  rw [powCap_def, iterUnary_powCap_eq, List.length_replicate]

/-- `powCap m r B` is unconditionally at most `B + 1`. -/
theorem powCap_le_add_one (m r B : ℕ) : powCap m r B ≤ B + 1 := by
  rw [powCap_eq_min_pow]; exact min_le_right _ _

/-- When `1 ≤ m`, `r ≤ t`, and `m ^ t ≤ B`, `powCap m r B` equals `m ^ r`. -/
theorem powCap_eq_pow_of_le {m r t B : ℕ} (hm : 1 ≤ m) (hrt : r ≤ t) (hB : m ^ t ≤ B) :
    powCap m r B = m ^ r := by
  rw [powCap_eq_min_pow]
  exact min_eq_left ((Nat.pow_le_pow_right hm hrt).trans (hB.trans (Nat.le_succ B)))

/-- `powCap m r B` is computable in polynomial time when `(m, B)` and `r` are encoded in unary. -/
theorem computableInPolyTime_powCap :
    ComputableInPolyTime (encodeProdList (encodeProdList unaryUnit unaryUnit) unaryUnit) unaryUnit
      (fun q : (ℕ × ℕ) × ℕ ↦ powCap q.1.1 q.2 q.1.2) := by
  let encMB := encodeProdList unaryUnit unaryUnit
  let enc := encodeProdList encMB unaryUnit
  let encStep := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
  have hm : ComputableInPolyTime enc unaryUnit (fun q : (ℕ × ℕ) × ℕ ↦ q.1.1) := pfst.comp pfst
  have hB : ComputableInPolyTime enc unaryUnit (fun q : (ℕ × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hr : ComputableInPolyTime enc unaryUnit (fun q : (ℕ × ℕ) × ℕ ↦ q.2) := psnd
  have hinit : ComputableInPolyTime enc id powCapInit :=
    ((pmin (pconst 1) (hB.comp computableInPolyTime_succ_unary)).prodMk (pconst true)).comp
      computableInPolyTime_list_replicate
  have hmS : ComputableInPolyTime encStep unaryUnit
      (fun u : (((ℕ × ℕ) × ℕ) × ℕ) × List Bool ↦ u.1.1.1.1) := (pfst.comp pfst).comp hm
  have hBS : ComputableInPolyTime encStep unaryUnit
      (fun u : (((ℕ × ℕ) × ℕ) × ℕ) × List Bool ↦ u.1.1.1.2) := (pfst.comp pfst).comp hB
  have hlenS : ComputableInPolyTime encStep unaryUnit
      (fun u : (((ℕ × ℕ) × ℕ) × ℕ) × List Bool ↦ u.2.length) :=
    psnd.comp (computableInPolyTime_length (id : List Bool → List Bool))
  have hstep : ComputableInPolyTime encStep id powCapStep :=
    ((pmin (pmul hlenS hmS) (hBS.comp computableInPolyTime_succ_unary)).prodMk
      (pconst true)).comp computableInPolyTime_list_replicate
  have hiter :=
    hr.iterate_unary hinit hstep (Polynomial.X + Polynomial.C 1) fun ⟨⟨m, B⟩, r⟩ j _ ↦ by
      rw [iterUnary_powCap_eq, List.length_replicate]
      simp only [enc, encMB, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        length_encodeProdList, length_unaryUnit]
      have hmin : min (m ^ j) (B + 1) ≤ B + 1 := min_le_right _ _
      omega
  exact (hiter.comp (computableInPolyTime_length (id : List Bool → List Bool))).of_eq
    fun ⟨⟨m, B⟩, r⟩ ↦ rfl

/-! ### Concrete `Fin 3` Benchmark Sanity Checks -/

/-- Concrete Sperner hypergraph on `Fin 3` with hyperedges `{0, 1}` and `{1, 2}`. -/
def spernerPairFinHypergraph : FinHypergraph := ⟨3, {{0, 1}, {1, 2}}⟩

/-- Concrete transversal dual hypergraph of `spernerPairFinHypergraph` on `Fin 3`, with minimal
transversals `{1}` and `{0, 2}`. -/
def spernerPairDualFinHypergraph : FinHypergraph := ⟨3, {{1}, {0, 2}}⟩

/-- Positive and negative benchmark checks on `Fin 3`: `(spernerPairFinHypergraph,
spernerPairDualFinHypergraph)` satisfies `IsValidTransHyp` and `IsDualPair`, while dropping `{0, 2}`
preserves `IsValidTransHyp` and refutes `IsDualPair`. -/
theorem spernerPairFinHypergraph_dual_and_partial :
    IsValidTransHyp (spernerPairFinHypergraph, spernerPairDualFinHypergraph) ∧
      IsDualPair (spernerPairFinHypergraph, spernerPairDualFinHypergraph) ∧
      IsValidTransHyp (spernerPairFinHypergraph, ⟨3, {{1}}⟩) ∧
      ¬ IsDualPair (spernerPairFinHypergraph, ⟨3, {{1}}⟩) := by
  let H0 : Finset (Finset (Fin 3)) := {{0, 1}, {1, 2}}
  let G0 : Finset (Finset (Fin 3)) := {{1}, {0, 2}}
  have hA : IsAntichain (· ⊆ ·) (H0 : Set (Finset (Fin 3))) := by
    intro E₁ hE₁ E₂ hE₂ hne hsub
    simp only [H0, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hE₁ hE₂
    rcases hE₁ with rfl | rfl <;> rcases hE₂ with rfl | rfl
    · exact hne rfl
    · exact absurd (hsub (by decide : (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)))) (by decide)
    · exact absurd (hsub (by decide : (2 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)))) (by decide)
    · exact hne rfl
  have hDual : G0 = H0.transversalDual := by
    ext T; rw [Finset.mem_transversalDual_iff]; revert T; decide
  change IsValidTransHyp (⟨3, H0⟩, ⟨3, G0⟩) ∧ IsDualPair (⟨3, H0⟩, ⟨3, G0⟩) ∧
    IsValidTransHyp (⟨3, H0⟩, ⟨3, {{1}}⟩) ∧ ¬ IsDualPair (⟨3, H0⟩, ⟨3, {{1}}⟩)
  have hDualPair : IsDualPair (⟨3, H0⟩, ⟨3, G0⟩) := isDualPair_mk_same_iff.mpr hDual
  refine ⟨hDualPair.isValidTransHyp_of_isAntichain hA, hDualPair, ?_, ?_⟩
  · rw [isValidTransHyp_mk_same_iff, ← hDual]; exact ⟨hA, by decide⟩
  · rw [isDualPair_mk_same_iff, ← hDual]; decide

/-! ### `Turing.FinTM2` Input-Length Step Lower Bounds -/

private lemma iterate_bind_none {σ : Type*} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with | zero => rfl | succ n ih => rw [Function.iterate_succ_apply]; exact ih

private lemma iterate_bind_some_step {σ : Type*} (f : σ → Option σ) (n : ℕ) {c c' : σ}
    (h : f c = some c') : (flip bind f)^[n + 1] (some c) = (flip bind f)^[n] (some c') := by
  rw [Function.iterate_succ_apply]; change (flip bind f)^[n] (f c) = _; rw [h]

/-- Syntactic upper bound on the number of `pop` operations along any execution branch of a
`TM2.Stmt`. -/
def stmtPopBound {K : Type*} {Γ : K → Type*} {Λ σ : Type*} : TM2.Stmt Γ Λ σ → ℕ
  | .pop _ _ q => stmtPopBound q + 1
  | .push _ _ q | .peek _ _ q | .load _ q => stmtPopBound q
  | .branch _ q₁ q₂ => max (stmtPopBound q₁) (stmtPopBound q₂)
  | .goto _ | .halt => 0

lemma stmtPopBound_def {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (s : TM2.Stmt Γ Λ σ) :
    stmtPopBound s =
      match s with
      | .pop _ _ q => stmtPopBound q + 1
      | .push _ _ q | .peek _ _ q | .load _ q => stmtPopBound q
      | .branch _ q₁ q₂ => max (stmtPopBound q₁) (stmtPopBound q₂)
      | .goto _ | .halt => 0 := by cases s <;> rfl

@[simp, grind =] lemma stmtPopBound_pop {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (k : K)
    (f : σ → Option (Γ k) → σ) (q : TM2.Stmt Γ Λ σ) :
    stmtPopBound (TM2.Stmt.pop k f q) = stmtPopBound q + 1 := rfl
@[simp, grind =] lemma stmtPopBound_push {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (k : K)
    (f : σ → Γ k) (q : TM2.Stmt Γ Λ σ) :
    stmtPopBound (TM2.Stmt.push k f q) = stmtPopBound q := rfl
@[simp, grind =] lemma stmtPopBound_peek {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (k : K)
    (f : σ → Option (Γ k) → σ) (q : TM2.Stmt Γ Λ σ) :
    stmtPopBound (TM2.Stmt.peek k f q) = stmtPopBound q := rfl
@[simp, grind =] lemma stmtPopBound_load {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (a : σ → σ)
    (q : TM2.Stmt Γ Λ σ) : stmtPopBound (TM2.Stmt.load a q) = stmtPopBound q := rfl
@[simp, grind =] lemma stmtPopBound_branch {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    (c : σ → Bool) (q₁ q₂ : TM2.Stmt Γ Λ σ) :
    stmtPopBound (TM2.Stmt.branch c q₁ q₂) = max (stmtPopBound q₁) (stmtPopBound q₂) := rfl
@[simp, grind =] lemma stmtPopBound_goto {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (l : σ → Λ) :
    stmtPopBound (TM2.Stmt.goto (Γ := Γ) l) = 0 := rfl
@[simp, grind =] lemma stmtPopBound_halt {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    stmtPopBound (TM2.Stmt.halt : TM2.Stmt Γ Λ σ) = 0 := rfl

/-- Executing `TM2.stepAux s v S` decreases the length of each stack `k` by at most
`stmtPopBound s`. -/
theorem length_stk_le_stepAux {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (s : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    (S k).length ≤ ((TM2.stepAux s v S).stk k).length + stmtPopBound s := by
  induction s generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, stmtPopBound_push]
    have h := ih v (Function.update S k' (f v :: S k'))
    by_cases hk : k = k'
    · subst hk; simp only [Function.update_self, List.length_cons] at h; omega
    · simpa only [Function.update_of_ne hk] using h
  | peek k' f q ih => simpa only [TM2.stepAux, stmtPopBound_peek] using ih (f v (S k').head?) S
  | pop k' f q ih =>
    simp only [TM2.stepAux, stmtPopBound_pop]
    have h := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    by_cases hk : k = k'
    · subst hk; simp only [Function.update_self, List.length_tail] at h; omega
    · simp only [Function.update_of_ne hk] at h; omega
  | load a q ih => simpa only [TM2.stepAux, stmtPopBound_load] using ih (a v) S
  | branch c q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtPopBound_branch]; cases c v
    · exact (ih₂ v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ih₁ v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto _ | halt => simp [TM2.stepAux]

/-- Maximum syntactic `stmtPopBound` across all labeled statements of a `FinTM2` machine. -/
def finTM2StepPopBound (tm : FinTM2) : ℕ :=
  let _ := tm.ΛFin; Finset.univ.sup fun l ↦ stmtPopBound (tm.m l)

lemma finTM2StepPopBound_def (tm : FinTM2) :
    finTM2StepPopBound tm =
      (let _ := tm.ΛFin; Finset.univ.sup fun l ↦ stmtPopBound (tm.m l)) := rfl

/-- Every labeled statement `tm.m l` has `stmtPopBound` at most `finTM2StepPopBound tm`. -/
theorem stmtPopBound_le_finTM2StepPopBound (tm : FinTM2) (l : tm.Λ) :
    stmtPopBound (tm.m l) ≤ finTM2StepPopBound tm := by
  let _ := tm.ΛFin
  exact Finset.le_sup (f := fun l' ↦ stmtPopBound (tm.m l')) (Finset.mem_univ l)

/-- A single step of `tm : FinTM2` decreases the length of each stack `k` by at most
`finTM2StepPopBound tm`. -/
theorem length_stk_le_step (tm : FinTM2) {c c' : tm.Cfg} (h : tm.step c = some c') (k : tm.K) :
    ((c : TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length ≤
      ((c' : TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length + finTM2StepPopBound tm := by
  rcases c with ⟨_ | l, v, S⟩
  · simp [FinTM2.step, TM2.step] at h
  · rw [← Option.some.inj h]
    exact (length_stk_le_stepAux (tm.m l) v S k).trans
      (Nat.add_le_add_left (stmtPopBound_le_finTM2StepPopBound tm l) _)

/-- Iterating `tm.step` for `t` steps decreases the length of each stack `k` by at most
`t * finTM2StepPopBound tm`. -/
theorem length_stk_le_iterate_step (tm : FinTM2) (t : ℕ) {c c' : tm.Cfg}
    (h : (flip bind tm.step)^[t] (some c) = some c') (k : tm.K) :
    ((c : TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length ≤
      ((c' : TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length + t * finTM2StepPopBound tm := by
  induction t generalizing c with
  | zero => obtain rfl : c = c' := Option.some.inj h; simp
  | succ t ih =>
    rcases hstep : tm.step c with _ | c₁
    · rw [Function.iterate_succ_apply] at h
      change (flip bind tm.step)^[t] (tm.step c) = some c' at h
      rw [hstep, iterate_bind_none] at h; cases h
    · rw [iterate_bind_some_step tm.step t hstep] at h
      have h₁ := length_stk_le_step tm hstep k
      have h₂ := ih h
      rw [Nat.succ_mul]; omega

private lemma length_haltList_stk_le (tm : FinTM2) (L' : List (tm.Γ tm.k₁)) (k : tm.K) :
    ((haltList tm L').stk k).length ≤ L'.length := by
  simp only [haltList]; split_ifs with h <;> [ (subst h; exact le_rfl); simp ]

/-- Syntactic input-draining bound: if `tm` outputs `L'` from input `L` in at most `t` steps, then
`L.length ≤ t * finTM2StepPopBound tm + L'.length` because every non-output stack must be emptied
in `haltList`. -/
theorem tm2OutputsInTime_input_length_le {tm : FinTM2} {L : List (tm.Γ tm.k₀)}
    {L' : List (tm.Γ tm.k₁)} {t : ℕ} (h : TM2OutputsInTime tm L (some L') t) :
    L.length ≤ t * finTM2StepPopBound tm + L'.length := by
  have hiter := length_stk_le_iterate_step tm h.steps h.evals_in_steps tm.k₀
  have hk₀ : ((initList tm L : TM2.Cfg tm.Γ tm.Λ tm.σ).stk tm.k₀) = L := by simp [initList]
  rw [hk₀] at hiter
  have hhalt := length_haltList_stk_le tm L' tm.k₀
  have hsteps : h.steps * finTM2StepPopBound tm ≤ t * finTM2StepPopBound tm :=
    Nat.mul_le_mul_right _ h.steps_le_m
  omega

/-- Input-length step lower bound for singleton Boolean outputs: if `tm : FinTM2` halts on input
`L` with output `[e b]` in at most `t` steps, then `L.length ≤ t * finTM2StepPopBound tm + 1`. -/
theorem tm2OutputsInTime_input_length_le_of_singleton_bool {tm : FinTM2}
    (L : List (tm.Γ tm.k₀)) (b : Bool) (e : Bool → tm.Γ tm.k₁) (t : ℕ)
    (h : TM2OutputsInTime tm L (some [e b]) t) :
    L.length ≤ t * finTM2StepPopBound tm + 1 := by
  simpa using tm2OutputsInTime_input_length_le h

/-- Every deterministic Boolean function `d : α → Bool` computable in time `T` under `ea` satisfies
a linear input-length step lower bound `(ea x).length ≤ C * T (ea x).length + 1` for a uniform
machine constant `C ≥ 1`. -/
theorem computableInTime_exists_input_length_le_of_encodeBool {α αΓ : Type}
    {ea : α → List αΓ} {T : ℕ → ℕ} {d : α → Bool}
    (hd : ComputableInTime ea encodeBool T d) :
    ∃ C ≥ 1, ∀ x : α, (ea x).length ≤ C * T (ea x).length + 1 := by
  rcases computableInTime_iff.mp hd with ⟨M, hM⟩
  refine ⟨max (finTM2StepPopBound M.tm) 1, le_max_right _ _, fun x ↦ ?_⟩
  have hout : Turing.TM2OutputsInTime M.tm (List.map M.inputAlphabet.invFun (ea x))
      (some [M.outputAlphabet.invFun (d x)]) (M.time (ea x).length) := M.outputsFun x
  have hlen := tm2OutputsInTime_input_length_le_of_singleton_bool
    (List.map M.inputAlphabet.invFun (ea x)) (d x) M.outputAlphabet.invFun (M.time (ea x).length)
    hout
  rw [List.length_map] at hlen
  have hmul : M.time (ea x).length * finTM2StepPopBound M.tm ≤
      max (finTM2StepPopBound M.tm) 1 * T (ea x).length := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul (le_max_left _ _) (hM (ea x).length)
  omega

/-- Every language `S : Set α` in `InDTIME ea T S` admits a uniform constant `C ≥ 1` such that
`(ea x).length ≤ C * T (ea x).length + 1` for every `x : α`. -/
theorem inDTIME_exists_input_length_le {α αΓ : Type}
    {ea : α → List αΓ} {T : ℕ → ℕ} {S : Set α} (hS : InDTIME ea T S) :
    ∃ C ≥ 1, ∀ x : α, (ea x).length ≤ C * T (ea x).length + 1 := by
  rcases inDTIME_iff.mp hS with ⟨_, _, hd⟩
  exact computableInTime_exists_input_length_le_of_encodeBool hd

end Papers.arxiv_2407_00694
