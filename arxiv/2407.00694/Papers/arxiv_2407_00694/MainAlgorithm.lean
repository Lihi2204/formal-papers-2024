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

public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import Papers.arxiv_2407_00694.Subtransversal
public import Papers.arxiv_2407_00694.ExtensionAlgo

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Main Hypergraph Dualization Algorithm (`Dualize`), Theorem 1, and Corollary 12

This module formalizes Section 3 (`\label{sec:mainalgo}`, lines 256–343 and 417–435) of Arnaud
Mary, *Enumeration of minimal transversals of hypergraphs of bounded VC-dimension*
(`arXiv:2407.00694`, 2026-01-30 revision):

1. **Section 3 dual-inclusion reductions**: polynomial-time verification of `H ⊆ Tr(G)`
   (`isSubsetTransversalDualBits`), witness extraction in `Tr(H) \ G` when `¬ (H ⊆ Tr(G))`
   (`refuteNotSubsetDualWitness`), and witness inversion (`witnessFromDualDiffBits`).
2. **Algorithm 1 (`Dualize`) and Theorem 5**: budgeted two-loop
   dualization (`dualizeLoop1Budgeted`, `dualizeLoop2Budgeted`, `dualizeBudgeted`), exact
   untruncated Algorithm 1 (`dualizeExact`) proving Theorem 5 unconditionally for all `k : ℕ`
   when `H ⊆ Tr(G)`, polynomial-budget `dualize` agreeing with `dualizeExact` when `vcDim(H) < k`,
   and a `Fin 4` Sperner witness showing why `H ⊆ Tr(G)` is required.
3. **Theorem 1 and Corollary 12**: complete
   `Trans-Hyp` solvers (`solveTransHypBudgeted`, `solveTransHyp`, `solveTransHypSymm`), universal
   parameterized `FinTM2` polynomial step bound, and `InP` membership when
   `vcDim(H) < k ∨ vcDim(G) < k`.

## Main declarations

- Section 3 reductions: `isSubsetTransversalDualBits`, `isSubsetTransversalDualBits_eq_true_iff`,
  `computableInPolyTime_isSubsetTransversalDualBits`, `refuteNotSubsetDualWitness`,
  `refuteNotSubsetDualWitness_eq_some_implies`,
  `refuteNotSubsetDualWitness_isSome_of_isValidTransHyp`,
  `computableInPolyTime_refuteNotSubsetDualWitness`, `witnessFromDualDiffBits`,
  `computableInPolyTime_witnessFromDualDiffBits`,
  `decodeFinsetBits_witnessFromDualDiffBits_mem_sdiff`.
- Algorithm 1 & Theorem 5: `traceSBits`, `traceTBits`, `notMemKTracesBits`, `notSubsetAnyEdgeBits`,
  `dualizeLoop1Budgeted`, `dualizeLoop2Budgeted`, `dualizeBudgeted`, `dualizeExact`, `dualize`,
  `computableInPolyTime_dualizeLoop1Budgeted`, `computableInPolyTime_dualizeBudgeted`,
  `computableInPolyTime_dualize`, `dualizeLoop1Budgeted_eq_some_implies`,
  `dualizeLoop1Budgeted_isSome_of_notMem_kExtension`, `dualizeLoop1Budgeted_eq_of_le`,
  `dualizeBudgeted_eq_some_implies`, `dualizeBudgeted_eq_none_iff_of_two_pow_le`,
  `dualizeBudgeted_eq_none_iff`, `dualizeExact_eq_none_iff`, `dualizeExact_eq_some_implies`,
  `dualize_eq_dualizeExact_of_vcDim_lt`, `dualize_eq_none_iff`, `dualize_eq_some_implies`,
  `dualize_counterexample_without_subset`.
- Theorem 1 & Corollary 12: `solveTransHypBudgeted`, `solveTransHyp`,
  `computableInPolyTime_solveTransHypBudgeted`,
  `exists_poly_computableInTime_solveTransHypBudgeted`, `computableInPolyTime_solveTransHyp`,
  `solveTransHypBudgeted_eq_some_implies`, `solveTransHypBudgeted_eq_none_iff`,
  `solveTransHyp_eq_none_iff`, `solveTransHyp_eq_some_implies`, `solveTransHypSymm`,
  `computableInPolyTime_solveTransHypSymm`, `solveTransHypSymm_eq_some_implies`,
  `solveTransHypSymm_eq_none_iff`, `inP_transHyp_vcDim_lt_subtype`.

## Source correspondence

From `vcdim4.tex` (`arXiv:2407.00694`, 2026-01-30 revision):
- Section 3 (`\label{sec:mainalgo}`, lines 260–267 & 421): `isSubsetTransversalDualBits`,
  `refuteNotSubsetDualWitness`, `witnessFromDualDiffBits`.
- Section 3 (`\label{algo:1}`, lines 272–341): `dualizeLoop1Budgeted`,
  `dualizeLoop2Budgeted`, `dualizeBudgeted`, `dualizeExact`, `dualizeExact_eq_none_iff`,
  `dualizeExact_eq_some_implies`, `dualize`, `dualize_eq_dualizeExact_of_vcDim_lt`,
  `dualize_eq_none_iff`, `dualize_eq_some_implies`.
- Section 3.3 (`\label{thm:main}`, lines 419–434):
  `solveTransHypBudgeted`, `solveTransHyp`, `solveTransHypSymm`, `inP_transHyp_vcDim_lt_subtype`.

## Formalization Notes

None. (`dualize_counterexample_without_subset` illustrates Section 3's standing `H ⊆ Tr(G)`.)
-/

@[expose] public section

namespace Papers.arxiv_2407_00694

open scoped Finset
open Computability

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
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma phyperedgeBit :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeFinHypergraph unaryUnit) unaryUnit) encodeBool
      (fun p : (FinHypergraph × ℕ) × ℕ ↦ hyperedgeBit p.1.1 p.1.2 p.2) := by
  let enc := encodeProdList (encodeProdList encodeFinHypergraph unaryUnit) unaryUnit
  have hI : ComputableInPolyTime enc encodeFinHypergraph
      (fun p : (FinHypergraph × ℕ) × ℕ ↦ p.1.1) := pfst.comp pfst
  have hj : ComputableInPolyTime enc unaryUnit (fun p : (FinHypergraph × ℕ) × ℕ ↦ p.1.2) :=
    pfst.comp psnd
  refine (pgetD (hI.comp computableInPolyTime_edgeBits_finHypergraph)
    (padd (pmul hj (hI.comp computableInPolyTime_numVertices_finHypergraph)) psnd)).of_eq
    fun ⟨⟨I, j⟩, y⟩ ↦ by rw [hyperedgeBit_def]; rfl

private lemma iterUnary_find_eq {α : Type} (P : α → ℕ → Bool) (W : α → ℕ → List Bool) :
    ∀ (x : α) (k : ℕ),
      iterUnary
        (fun q : (α × ℕ) × List Bool ↦
          if q.2.headD false then q.2 else if P q.1.1 q.1.2 then true :: W q.1.1 q.1.2 else [])
        (fun _ ↦ []) x k =
      match (List.range k).find? (P x) with
      | none => [] | some idx => true :: W x idx := fun x k ↦ by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterUnary_succ, ih, List.range_succ, List.find?_append]
    rcases (List.range k).find? (P x) with _ | idx
    · simp only [Option.none_or]; cases hP : P x k <;> simp [hP]
    · simp

private lemma computableInPolyTime_findMap_optBits {α αΓ : Type} [Finite αΓ]
    (ea : α → List αΓ) (bound : α → ℕ) (P : α → ℕ → Bool) (W : α → ℕ → List Bool)
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hP : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool (fun q ↦ P q.1 q.2))
    (hW : ComputableInPolyTime (encodeProdList ea unaryUnit) (id : List Bool → List Bool)
      (fun q ↦ W q.1 q.2)) (S : Polynomial ℕ)
    (hS : ∀ x idx, idx < bound x → P x idx = true → (W x idx).length ≤ S.eval (ea x).length) :
    ComputableInPolyTime ea encodeOptBits
      (fun x ↦ ((List.range (bound x)).find? (P x)).map (W x)) := by
  let _ : Fintype αΓ := Fintype.ofFinite αΓ
  let step : (α × ℕ) × List Bool → List Bool := fun q ↦
    if q.2.headD false then q.2 else if P q.1.1 q.1.2 then true :: W q.1.1 q.1.2 else []
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step :=
    ComputableInPolyTime.ite (psnd.comp computableInPolyTime_list_headD) psnd
      (ComputableInPolyTime.ite (pfst.comp hP)
        (((pconst true).prodMk (pfst.comp hW)).comp computableInPolyTime_list_cons) (pconst []))
  have hiter := hbound.iterate_unary (pconst []) hstep (S + Polynomial.C 1) fun x j hj ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [iterUnary_succ]; dsimp only [step]; split_ifs with hh hP'
      · exact ih (Nat.le_of_succ_le hj)
      · simp only [List.length_cons, Polynomial.eval_add, Polynomial.eval_C]
        exact Nat.add_le_add_right (hS x j (Nat.lt_of_succ_le hj) hP') 1
      · simp
  refine (ComputableInPolyTime.ite (hiter.comp computableInPolyTime_list_headD)
    ((hiter.comp computableInPolyTime_list_tail).comp computableInPolyTime_some_optBits)
    (computableInPolyTime_none_optBits ea)).of_eq fun x ↦ ?_
  dsimp only [Function.comp_apply]; have hL := iterUnary_find_eq P W x (bound x)
  split_ifs with hh
  · rw [hL] at hh ⊢; rcases hf : (List.range (bound x)).find? (P x) with _ | idx <;> simp_all
  · rw [hL] at hh; rcases hf : (List.range (bound x)).find? (P x) with _ | idx <;> simp_all

private lemma mem_decodeFinsetBits_range_map {n : ℕ} {f : ℕ → Bool} {v : Fin n} :
    v ∈ decodeFinsetBits n ((List.range n).map f) ↔ f v.1 = true := by
  rw [mem_decodeFinsetBits_iff, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp [v.2]), List.getElem_map, List.getElem_range,
    Option.getD_some]

private lemma decodeFinsetBits_edgeRowBits {H : FinHypergraph} {j : ℕ} (hj : j < #H.2) :
    decodeFinsetBits H.1 ((List.range H.1).map fun v ↦ hyperedgeBit H j v) =
      (sortedHyperedges H.2)[j]'(by rw [length_sortedHyperedges]; exact hj) := by
  ext v; rw [mem_decodeFinsetBits_range_map, hyperedgeBit_def, getD_hyperedgeBits H hj v,
    decide_eq_true_eq]

private lemma decodeFinsetBits_eraseEdgeBits {n : ℕ} {E : Finset (Finset (Fin n))} {j : ℕ}
    (hj : j < #E) (x : Fin n) :
    decodeFinsetBits n ((List.range n).map fun v ↦ hyperedgeBit ⟨n, E⟩ j v && !decide (v = x.1)) =
      ((sortedHyperedges E)[j]'(by rw [length_sortedHyperedges]; exact hj)).erase x := by
  ext v; rw [mem_decodeFinsetBits_range_map, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, hyperedgeBit_def, getD_hyperedgeBits ⟨n, E⟩ hj v, decide_eq_true_eq,
    Finset.mem_erase, ne_eq, Fin.ext_iff, and_comm]

private lemma decodeFinsetBits_compUnionEdgeBits {n : ℕ} {E : Finset (Finset (Fin n))} {j : ℕ}
    (hj : j < #E) (x : Fin n) :
    decodeFinsetBits n ((List.range n).map fun v ↦ !hyperedgeBit ⟨n, E⟩ j v || decide (v = x.1)) =
      (Finset.univ \ (sortedHyperedges E)[j]'(by rw [length_sortedHyperedges]; exact hj)) ∪
        {x} := by
  ext v; rw [mem_decodeFinsetBits_range_map, Bool.or_eq_true, Bool.not_eq_true', hyperedgeBit_def,
    getD_hyperedgeBits ⟨n, E⟩ hj v, decide_eq_false_iff_not, decide_eq_true_eq, Finset.mem_union,
    Finset.mem_sdiff, Finset.mem_singleton, Fin.ext_iff]; simp only [Finset.mem_univ, true_and]

private lemma encodeFinsetBits_univ_sdiff_decodeFinsetBits (n : ℕ) (E_bits : List Bool) :
    @encodeFinsetBits n (Finset.univ \ decodeFinsetBits n E_bits) =
      (List.range n).map fun v ↦ !(E_bits.getD v false) := by
  refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
  simp only [length_encodeFinsetBits] at hi1
  rw [← List.getD_eq_getElem _ false (by simp [hi1]), getD_encodeFinsetBits _ ⟨i, hi1⟩]
  simp [mem_decodeFinsetBits_iff]

end LocalCombinators

/-! ### Section 3 Dual-Inclusion Reductions -/

section Section3Reductions

/-- Checks whether `H.1 = G.1` and every hyperedge of `H.2` is a minimal transversal of `G.2`. -/
def isSubsetTransversalDualBits (H G : FinHypergraph) : Bool :=
  decide (H.1 = G.1) &&
    (List.range #H.2).all fun j ↦
      isMinimalTransversalBits G ((List.range H.1).map fun v ↦ hyperedgeBit H j v)

lemma isSubsetTransversalDualBits_def (H G : FinHypergraph) :
    isSubsetTransversalDualBits H G =
      (decide (H.1 = G.1) &&
        (List.range #H.2).all fun j ↦
          isMinimalTransversalBits G ((List.range H.1).map fun v ↦ hyperedgeBit H j v)) := rfl

/-- Exactness of `isSubsetTransversalDualBits`: returns `true` iff `H` and `G` share the same
vertex count and `H.2 ⊆ G.2.transversalDual`. -/
theorem isSubsetTransversalDualBits_eq_true_iff (H G : FinHypergraph) :
    isSubsetTransversalDualBits H G = true ↔
      ∃ h : H.1 = G.1, (h ▸ H.2) ⊆ G.2.transversalDual := by
  rcases H with ⟨n₁, E₁⟩; rcases G with ⟨n₂, E₂⟩
  rw [isSubsetTransversalDualBits_def, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨?_, ?_⟩
  · rintro ⟨hEq, hall⟩; dsimp only at hEq hall; subst hEq; refine ⟨rfl, fun F hF ↦ ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (mem_sortedHyperedges_iff.mpr hF)
    have hjc : j < #E₁ := by rwa [← length_sortedHyperedges]
    have hmin := hall j (List.mem_range.mpr hjc)
    rw [isMinimalTransversalBits_eq_true_iff, decodeFinsetBits_edgeRowBits (H := ⟨n₁, E₁⟩) hjc]
      at hmin
    exact Finset.mem_transversalDual_iff.mpr hmin
  · rintro ⟨hEq, hsub⟩; dsimp only at hEq hsub; subst hEq; refine ⟨rfl, fun j hj ↦ ?_⟩
    have hjc : j < #E₁ := List.mem_range.mp hj
    rw [isMinimalTransversalBits_eq_true_iff, decodeFinsetBits_edgeRowBits (H := ⟨n₁, E₁⟩) hjc]
    exact Finset.mem_transversalDual_iff.mp
      (hsub (mem_sortedHyperedges_iff.mp (List.getElem_mem _)))

@[simp, grind =] theorem isSubsetTransversalDualBits_mk_same_iff {n : ℕ}
    {H G : Finset (Finset (Fin n))} :
    isSubsetTransversalDualBits ⟨n, H⟩ ⟨n, G⟩ = true ↔ H ⊆ G.transversalDual :=
  (isSubsetTransversalDualBits_eq_true_iff ⟨n, H⟩ ⟨n, G⟩).trans
    ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨rfl, h⟩⟩

/-- Deciding `isSubsetTransversalDualBits I.1 I.2` on `I : TransHypInstance` is computable in
polynomial time. -/
theorem computableInPolyTime_isSubsetTransversalDualBits :
    ComputableInPolyTime encodeTransHyp encodeBool
      (fun I ↦ isSubsetTransversalDualBits I.1 I.2) := by
  have hH := computableInPolyTime_fst_transHyp; have hG := computableInPolyTime_snd_transHyp
  have hnH := hH.comp computableInPolyTime_numVertices_finHypergraph
  have hnG := hG.comp computableInPolyTime_numVertices_finHypergraph
  have hmH := hH.comp computableInPolyTime_numEdges_finHypergraph
  have hrow := (pfst.comp hnH).build_bool_list
    ((((pfst.comp (pfst.comp hH)).prodMk (pfst.comp psnd)).prodMk psnd).comp phyperedgeBit)
  have hchk := ((pfst.comp hG).prodMk hrow).comp computableInPolyTime_isMinimalTransversalBits
  exact (peq hnH hnG).and (hmH.forall_lt hchk)

/-- Searches for `F ∈ H.2` and `x ∈ F` such that `F.erase x` is a transversal of `G.2` and
`(Finset.univ \ F) ∪ {x}` is a transversal of `H.2`, shrinking `(Finset.univ \ F) ∪ {x}` into a
minimal transversal in `H.2.transversalDual \ G.2`. -/
def refuteNotSubsetDualWitness (H G : FinHypergraph) : Option (List Bool) :=
  ((List.range (#H.2 * H.1)).find? fun idx ↦
    let j := idx / H.1; let i := idx % H.1
    decide (H.1 = G.1) && hyperedgeBit H j i &&
      isTransversalBits G ((List.range H.1).map fun v ↦ hyperedgeBit H j v && !decide (v = i)) &&
      isTransversalBits H ((List.range H.1).map fun v ↦ !hyperedgeBit H j v || decide (v = i))).map
    fun idx ↦ shrinkTransversalBits H
      ((List.range H.1).map fun v ↦ !hyperedgeBit H (idx / H.1) v || decide (v = idx % H.1))

lemma refuteNotSubsetDualWitness_def (H G : FinHypergraph) :
    refuteNotSubsetDualWitness H G =
      ((List.range (#H.2 * H.1)).find? fun idx ↦
        let j := idx / H.1; let i := idx % H.1
        decide (H.1 = G.1) && hyperedgeBit H j i &&
          isTransversalBits G
            ((List.range H.1).map fun v ↦ hyperedgeBit H j v && !decide (v = i)) &&
          isTransversalBits H
            ((List.range H.1).map fun v ↦ !hyperedgeBit H j v || decide (v = i))).map fun idx ↦
        shrinkTransversalBits H
          ((List.range H.1).map fun v ↦ !hyperedgeBit H (idx / H.1) v || decide (v = idx % H.1)) :=
  rfl

/-- Unconditional soundness of `refuteNotSubsetDualWitness`: whenever `H.1 = G.1` and it returns
`some E'_bits`, `E'_bits` decodes to a minimal transversal in `H.2.transversalDual \ (h ▸ G.2)`. -/
theorem refuteNotSubsetDualWitness_eq_some_implies {H G : FinHypergraph} {E'_bits : List Bool}
    (hEq : H.1 = G.1) (h : refuteNotSubsetDualWitness H G = some E'_bits) :
    decodeFinsetBits H.1 E'_bits ∈ H.2.transversalDual ∧
      decodeFinsetBits H.1 E'_bits ∉ (hEq ▸ G.2) := by
  rcases H with ⟨n₁, E₁⟩; rcases G with ⟨n₂, E₂⟩; dsimp only at hEq; subst hEq
  rw [refuteNotSubsetDualWitness_def, Option.map_eq_some_iff] at h; obtain ⟨idx, hfind, rfl⟩ := h
  have hmem := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
  have hpred := List.find?_some hfind
  simp only [Bool.and_eq_true, decide_eq_true_eq, isTransversalBits_eq_true_iff] at hpred
  rcases hpred with ⟨⟨⟨_, _⟩, hGerase⟩, hHcomp⟩
  have hnPos : 0 < n₁ := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hmem
  have hj : idx / n₁ < #E₁ := (Nat.div_lt_iff_lt_mul hnPos).mpr hmem
  let x : Fin n₁ := ⟨idx % n₁, Nat.mod_lt idx hnPos⟩
  rw [decodeFinsetBits_eraseEdgeBits hj x] at hGerase
  refine ⟨Finset.mem_transversalDual_iff.mpr
      (isMinimalTransversal_decodeFinsetBits_shrinkTransversalBits hHcomp), fun hE'G ↦ ?_⟩
  have hsub := decodeFinsetBits_shrinkTransversalBits_subset ⟨n₁, E₁⟩
    ((List.range n₁).map fun v ↦ !hyperedgeBit ⟨n₁, E₁⟩ (idx / n₁) v || decide (v = idx % n₁))
  rw [decodeFinsetBits_compUnionEdgeBits hj x] at hsub
  obtain ⟨w, hw⟩ := hGerase _ hE'G; rw [Finset.mem_inter, Finset.mem_erase] at hw
  rcases Finset.mem_union.mp (hsub hw.2) with hwS | hwx
  · exact (Finset.mem_sdiff.mp hwS).2 hw.1.2
  · exact hw.1.1 (Finset.mem_singleton.mp hwx)

/-- Completeness of `refuteNotSubsetDualWitness` on valid `Trans-Hyp` instances whenever
`isSubsetTransversalDualBits H G = false`. -/
theorem refuteNotSubsetDualWitness_isSome_of_isValidTransHyp {H G : FinHypergraph}
    (hvalid : IsValidTransHyp (H, G)) (hnot : isSubsetTransversalDualBits H G = false) :
    (refuteNotSubsetDualWitness H G).isSome = true := by
  rcases H with ⟨n₁, E₁⟩; rcases G with ⟨n₂, E₂⟩; obtain ⟨hEq, hA, hG⟩ := hvalid
  dsimp only at hEq hA hG; subst hEq
  have hnsub : ¬ (E₁ ⊆ E₂.transversalDual) := fun hsub ↦ by
    have ht := isSubsetTransversalDualBits_mk_same_iff.mpr hsub; rw [hnot] at ht; cases ht
  obtain ⟨F, hFE₁, hFnd⟩ := Finset.not_subset.mp hnsub
  rw [Finset.mem_transversalDual_iff, isMinimalTransversal_iff_erase, not_and_or] at hFnd
  have hFtr : E₂.IsTransversal F := fun T hTE₂ ↦ by
    obtain ⟨x, hx⟩ := (Finset.mem_transversalDual_iff.mp (hG hTE₂)).1 F hFE₁
    exact ⟨x, Finset.inter_comm T F ▸ hx⟩
  rcases hFnd with hnotTr | hnotMin; · exact absurd hFtr hnotTr
  push Not at hnotMin; obtain ⟨x, hxF, hGerase⟩ := hnotMin
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (mem_sortedHyperedges_iff.mpr hFE₁)
  have hjc : j < #E₁ := by rwa [← length_sortedHyperedges]
  let F₀ := (sortedHyperedges E₁)[j]'hj
  have hF₀E₁ : F₀ ∈ E₁ := mem_sortedHyperedges_iff.mp (List.getElem_mem hj)
  have hnPos : 0 < n₁ := x.pos; let idx := j * n₁ + x.1
  have hidx : idx < #E₁ * n₁ := by
    have h1 : (j + 1) * n₁ ≤ #E₁ * n₁ := Nat.mul_le_mul_right n₁ hjc
    rw [Nat.add_one_mul] at h1; exact lt_of_lt_of_le (Nat.add_lt_add_left x.2 _) h1
  have hdiv : idx / n₁ = j := by
    dsimp only [idx]; rw [Nat.mul_comm, Nat.mul_add_div hnPos, Nat.div_eq_of_lt x.2, Nat.add_zero]
  have hmod : idx % n₁ = x.1 := by
    dsimp only [idx]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt x.2]
  rw [refuteNotSubsetDualWitness_def, Option.isSome_map, List.find?_isSome]
  refine ⟨idx, List.mem_range.mpr hidx, ?_⟩
  simp only [hdiv, hmod, Bool.and_eq_true, decide_true, true_and, isTransversalBits_eq_true_iff]
  have hxbit : hyperedgeBit ⟨n₁, E₁⟩ j x.1 = true := by
    rw [hyperedgeBit_def, getD_hyperedgeBits ⟨n₁, E₁⟩ hjc x, decide_eq_true_eq]; exact hxF
  refine ⟨⟨hxbit, (decodeFinsetBits_eraseEdgeBits hjc x).symm ▸ hGerase⟩, ?_⟩
  rw [decodeFinsetBits_compUnionEdgeBits hjc x]; intro A hAE₁
  by_cases hAF₀ : A = F₀
  · subst hAF₀; exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (by simp), hxF⟩⟩
  · obtain ⟨y, hyA, hyF₀⟩ := Finset.not_subset.mp (fun hsub ↦ hA hAE₁ hF₀E₁ hAF₀ hsub)
    exact ⟨y, Finset.mem_inter.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyF₀⟩), hyA⟩⟩

/-- `refuteNotSubsetDualWitness I.1 I.2` is computable in polynomial time on `TransHypInstance`. -/
theorem computableInPolyTime_refuteNotSubsetDualWitness :
    ComputableInPolyTime encodeTransHyp encodeOptBits
      (fun I ↦ refuteNotSubsetDualWitness I.1 I.2) := by
  have hH := computableInPolyTime_fst_transHyp; have hG := computableInPolyTime_snd_transHyp
  have hnH := hH.comp computableInPolyTime_numVertices_finHypergraph
  have hnG := hG.comp computableInPolyTime_numVertices_finHypergraph
  have hmH := hH.comp computableInPolyTime_numEdges_finHypergraph
  have hjIdx := pdiv psnd (pfst.comp hnH); have hiIdx := pmod psnd (pfst.comp hnH)
  have hbitV := ((((pfst.comp (pfst.comp hH)).prodMk (pfst.comp hjIdx)).prodMk psnd).comp
    phyperedgeBit)
  have heqVI := peq psnd (pfst.comp hiIdx)
  have heraseBits := (pfst.comp hnH).build_bool_list (hbitV.and heqVI.not)
  have hcompBits := (pfst.comp hnH).build_bool_list (hbitV.not.or heqVI)
  have hP := (((peq (pfst.comp hnH) (pfst.comp hnG)).and
      (((pfst.comp hH).prodMk hjIdx).prodMk hiIdx |>.comp phyperedgeBit)).and
      (((pfst.comp hG).prodMk heraseBits).comp computableInPolyTime_isTransversalBits)).and
      (((pfst.comp hH).prodMk hcompBits).comp computableInPolyTime_isTransversalBits)
  have hW := ((pfst.comp hH).prodMk hcompBits).comp computableInPolyTime_shrinkTransversalBits
  refine (computableInPolyTime_findMap_optBits encodeTransHyp (fun I ↦ #I.1.2 * I.1.1) _ _
    (pmul hmH hnH) hP hW Polynomial.X fun I _ _ _ ↦ ?_).of_eq fun _ ↦ rfl
  rw [length_shrinkTransversalBits, length_encodeTransHyp, Polynomial.eval_X]; omega

/-- Given a minimal transversal `E` of `G` not in `H` (`E_bits = encodeFinsetBits E`), shrinks
`Finset.univ \ E` into a minimal transversal of `H` in `H.2.transversalDual \ G.2`. -/
def witnessFromDualDiffBits (H : FinHypergraph) (E_bits : List Bool) : List Bool :=
  shrinkTransversalBits H (encodeFinsetBits (Finset.univ \ decodeFinsetBits H.1 E_bits))

lemma witnessFromDualDiffBits_def (H : FinHypergraph) (E_bits : List Bool) :
    witnessFromDualDiffBits H E_bits =
      shrinkTransversalBits H (encodeFinsetBits (Finset.univ \ decodeFinsetBits H.1 E_bits)) := rfl

/-- `witnessFromDualDiffBits H E_bits` is computable in polynomial time. -/
theorem computableInPolyTime_witnessFromDualDiffBits :
    ComputableInPolyTime (encodeProdList encodeFinHypergraph (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ witnessFromDualDiffBits p.1 p.2) := by
  let enc := encodeProdList encodeFinHypergraph (id : List Bool → List Bool)
  have hH : ComputableInPolyTime enc encodeFinHypergraph Prod.fst := pfst
  have hE : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.snd := psnd
  have hn := hH.comp computableInPolyTime_numVertices_finHypergraph
  have hcompl := hn.build_bool_list (pgetD (pfst.comp hE) psnd).not
  refine ((hH.prodMk hcompl).comp computableInPolyTime_shrinkTransversalBits).of_eq fun _ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [witnessFromDualDiffBits_def, encodeFinsetBits_univ_sdiff_decodeFinsetBits]

/-- Correctness of `witnessFromDualDiffBits` (`vcdim4.tex` lines 266 & 421): when
`H ⊆ G.transversalDual` and `E ∈ G.transversalDual \ H`, shrinking `Finset.univ \ E` against `H`
produces a minimal transversal in `H.transversalDual \ G`. -/
theorem decodeFinsetBits_witnessFromDualDiffBits_mem_sdiff {n : ℕ}
    {H G : Finset (Finset (Fin n))} {E : Finset (Fin n)}
    (hHG : H ⊆ G.transversalDual) (hE : E ∈ G.transversalDual \ H) :
    decodeFinsetBits n (witnessFromDualDiffBits ⟨n, H⟩ (encodeFinsetBits E)) ∈
      H.transversalDual \ G := by
  rw [Finset.mem_sdiff] at hE ⊢; obtain ⟨hEG, hEnH⟩ := hE
  have hEmin : G.IsMinimalTransversal E := Finset.mem_transversalDual_iff.mp hEG
  have hdec : decodeFinsetBits n (encodeFinsetBits (Finset.univ \ decodeFinsetBits n
      (encodeFinsetBits E))) = Finset.univ \ E := by
    rw [decodeFinsetBits_encodeFinsetBits, decodeFinsetBits_encodeFinsetBits]
  have hHtr : H.IsTransversal (decodeFinsetBits n
      (encodeFinsetBits (Finset.univ \ decodeFinsetBits n (encodeFinsetBits E)))) := by
    rw [hdec]; intro F hFH
    have hFmin : G.IsMinimalTransversal F := Finset.mem_transversalDual_iff.mp (hHG hFH)
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hFE : F ⊆ E := fun x hxF ↦ by
      by_contra hxE
      have hx : x ∈ (Finset.univ \ E) ∩ F :=
        Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxE⟩, hxF⟩
      rw [hemp] at hx; exact Finset.notMem_empty x hx
    rcases eq_or_ne F E with rfl | hne
    · exact hEnH hFH
    · exact hEmin.2 F (hFE.ssubset_of_ne hne) hFmin.1
  rw [witnessFromDualDiffBits_def]
  refine ⟨Finset.mem_transversalDual_iff.mpr
      (isMinimalTransversal_decodeFinsetBits_shrinkTransversalBits (I := ⟨n, H⟩) hHtr),
      fun hmemG ↦ ?_⟩
  have hsub := decodeFinsetBits_shrinkTransversalBits_subset ⟨n, H⟩
    (encodeFinsetBits (Finset.univ \ decodeFinsetBits n (encodeFinsetBits E)))
  rw [hdec] at hsub; obtain ⟨x, hx⟩ := hEmin.1 _ hmemG; rw [Finset.mem_inter] at hx
  exact (Finset.mem_sdiff.mp (hsub hx.2)).2 hx.1

end Section3Reductions

/-! ### Algorithm 1 (`Dualize`) and Theorem 5 (`thm:correctness`) -/

section Algorithm1

/-- Characteristic bit-vector of the `$k$-subset` `S` on `Fin n` indexed by `sIdx`. -/
def traceSBits (n k sIdx : ℕ) : List Bool :=
  (List.range n).map fun v ↦ (List.range k).any fun r ↦ decide (tupleDigit n sIdx r = v)

lemma traceSBits_def (n k sIdx : ℕ) :
    traceSBits n k sIdx =
      (List.range n).map fun v ↦ (List.range k).any fun r ↦ decide (tupleDigit n sIdx r = v) :=
  rfl

/-- Characteristic bit-vector of `T ⊆ S` on `Fin n` indexed by `(sIdx, tMask)`. -/
def traceTBits (n k sIdx tMask : ℕ) : List Bool :=
  (List.range n).map fun v ↦
    (List.range k).any fun r ↦
      decide (tupleDigit n sIdx r = v) && decide (tupleDigit 2 tMask r = 1)

lemma traceTBits_def (n k sIdx tMask : ℕ) :
    traceTBits n k sIdx tMask =
      (List.range n).map fun v ↦
        (List.range k).any fun r ↦
          decide (tupleDigit n sIdx r = v) && decide (tupleDigit 2 tMask r = 1) := rfl

/-- Decides whether the pair `(T, S)` encoded by `(T_bits, S_bits)` is NOT realized by any
hyperedge of `H.2` (hence `(T, S) ∉ kTraces k H.2` whenever `(T, S)` is a `$k$-trace`). -/
def notMemKTracesBits (H : FinHypergraph) (T_bits S_bits : List Bool) : Bool :=
  (List.range #H.2).all fun j ↦
    (List.range H.1).any fun v ↦
      S_bits.getD v false && (hyperedgeBit H j v != T_bits.getD v false)

lemma notMemKTracesBits_def (H : FinHypergraph) (T_bits S_bits : List Bool) :
    notMemKTracesBits H T_bits S_bits =
      (List.range #H.2).all fun j ↦
        (List.range H.1).any fun v ↦
          S_bits.getD v false && (hyperedgeBit H j v != T_bits.getD v false) := rfl

/-- Decides whether `decodeFinsetBits H.1 candBits` is not contained in any hyperedge of `H.2`. -/
def notSubsetAnyEdgeBits (H : FinHypergraph) (candBits : List Bool) : Bool :=
  (List.range #H.2).all fun j ↦
    (List.range H.1).any fun v ↦ candBits.getD v false && !hyperedgeBit H j v

lemma notSubsetAnyEdgeBits_def (H : FinHypergraph) (candBits : List Bool) :
    notSubsetAnyEdgeBits H candBits =
      (List.range #H.2).all fun j ↦
        (List.range H.1).any fun v ↦ candBits.getD v false && !hyperedgeBit H j v := rfl

/-- Loop 1 of Algorithm 1 (`Dualize`): enumerates all `$k$-traces` `(T, S) ∉ kTraces k I.1.2`
within tuple budget `B` and returns the first minimal transversal witness of `I.2.2` realizing
`(T, S)`. -/
def dualizeLoop1Budgeted (k B : ℕ) (I : TransHypInstance) : Option (List Bool) :=
  let sLim := powCap I.1.1 k B
  let tLim := powCap 2 k B
  ((List.range (sLim * tLim)).find? fun idx ↦
    let sIdx := idx / tLim
    let tMask := idx % tLim
    let S_bits := traceSBits I.1.1 k sIdx
    let T_bits := traceTBits I.1.1 k sIdx tMask
    isStrictTuple I.1.1 k sIdx &&
      notMemKTracesBits I.1 T_bits S_bits &&
      (traceCheckWitnessBudgeted I.2 T_bits S_bits B).isSome).map fun idx ↦
    let sIdx := idx / tLim
    let tMask := idx % tLim
    (traceCheckWitnessBudgeted I.2
      (traceTBits I.1.1 k sIdx tMask) (traceSBits I.1.1 k sIdx) B).getD []

lemma dualizeLoop1Budgeted_def (k B : ℕ) (I : TransHypInstance) :
    dualizeLoop1Budgeted k B I =
      let sLim := powCap I.1.1 k B
      let tLim := powCap 2 k B
      ((List.range (sLim * tLim)).find? fun idx ↦
        let sIdx := idx / tLim
        let tMask := idx % tLim
        let S_bits := traceSBits I.1.1 k sIdx
        let T_bits := traceTBits I.1.1 k sIdx tMask
        isStrictTuple I.1.1 k sIdx &&
          notMemKTracesBits I.1 T_bits S_bits &&
          (traceCheckWitnessBudgeted I.2 T_bits S_bits B).isSome).map fun idx ↦
        let sIdx := idx / tLim
        let tMask := idx % tLim
        (traceCheckWitnessBudgeted I.2
          (traceTBits I.1.1 k sIdx tMask) (traceSBits I.1.1 k sIdx) B).getD [] := rfl

/-- Loop 2 of Algorithm 1 (`Dualize`): computes `E_ext := computeExtKBudgeted k B I.1` and
searches for `E ∈ E_ext.2` not contained in any hyperedge of `I.1.2` that is a minimal
transversal of `I.2.2`. -/
def dualizeLoop2Budgeted (k B : ℕ) (I : TransHypInstance) : Option (List Bool) :=
  let E_ext := computeExtKBudgeted k B I.1
  ((List.range #E_ext.2).find? fun j ↦
    let candBits := (List.range I.1.1).map fun v ↦ hyperedgeBit E_ext j v
    notSubsetAnyEdgeBits I.1 candBits &&
      isMinimalTransversalBits I.2 candBits).map fun j ↦
    (List.range I.1.1).map fun v ↦ hyperedgeBit E_ext j v

lemma dualizeLoop2Budgeted_def (k B : ℕ) (I : TransHypInstance) :
    dualizeLoop2Budgeted k B I =
      let E_ext := computeExtKBudgeted k B I.1
      ((List.range #E_ext.2).find? fun j ↦
        let candBits := (List.range I.1.1).map fun v ↦ hyperedgeBit E_ext j v
        notSubsetAnyEdgeBits I.1 candBits &&
          isMinimalTransversalBits I.2 candBits).map fun j ↦
        (List.range I.1.1).map fun v ↦ hyperedgeBit E_ext j v := rfl

/-- Budgeted Algorithm 1 (`Dualize`): runs Loop 1 and, if `none`, runs Loop 2. -/
def dualizeBudgeted (k B : ℕ) (I : TransHypInstance) : Option (List Bool) :=
  if (dualizeLoop1Budgeted k B I).isSome then dualizeLoop1Budgeted k B I
  else dualizeLoop2Budgeted k B I

lemma dualizeBudgeted_def (k B : ℕ) (I : TransHypInstance) :
    dualizeBudgeted k B I =
      if (dualizeLoop1Budgeted k B I).isSome then dualizeLoop1Budgeted k B I
      else dualizeLoop2Budgeted k B I := rfl

/-- Exact Algorithm 1 (`Dualize`): runs `dualizeBudgeted` at full combinatorial
budget `2 * 2 ^ I.1.1 + (I.1.1 + 1) ^ k + 2 ^ k + (#I.2.2 + 1) ^ k`, computing `kExtension k I.1.2`
without Sauer–Shelah truncation for every `k : ℕ`. -/
def dualizeExact (k : ℕ) (I : TransHypInstance) : Option (List Bool) :=
  dualizeBudgeted k (2 * 2 ^ I.1.1 + (I.1.1 + 1) ^ k + 2 ^ k + (#I.2.2 + 1) ^ k) I

lemma dualizeExact_def (k : ℕ) (I : TransHypInstance) :
    dualizeExact k I =
      dualizeBudgeted k (2 * 2 ^ I.1.1 + (I.1.1 + 1) ^ k + 2 ^ k + (#I.2.2 + 1) ^ k) I := rfl

/-- Polynomial-budget fixed-`k` Algorithm 1 (`Dualize`) instantiating `dualizeBudgeted` at the
Sauer–Shelah budget `(I.1.1 + 1) ^ k + 2 ^ k + (#I.2.2 + 1) ^ k` (agreeing with `dualizeExact k I`
whenever `I.1.2.vcDim < k`; see `dualize_eq_dualizeExact_of_vcDim_lt`). -/
def dualize (k : ℕ) (I : TransHypInstance) : Option (List Bool) :=
  dualizeBudgeted k ((I.1.1 + 1) ^ k + 2 ^ k + (#I.2.2 + 1) ^ k) I

lemma dualize_def (k : ℕ) (I : TransHypInstance) :
    dualize k I = dualizeBudgeted k ((I.1.1 + 1) ^ k + 2 ^ k + (#I.2.2 + 1) ^ k) I := rfl

section TraceEncodingLemmas

private lemma decodeFinsetBits_traceTBits_subset (n k sIdx tMask : ℕ) :
    decodeFinsetBits n (traceTBits n k sIdx tMask) ⊆ decodeFinsetBits n (traceSBits n k sIdx) := by
  intro v hv
  rw [traceTBits_def, mem_decodeFinsetBits_range_map, List.any_eq_true] at hv
  rw [traceSBits_def, mem_decodeFinsetBits_range_map, List.any_eq_true]
  obtain ⟨r, hr, hcond⟩ := hv
  exact ⟨r, hr, (Bool.and_eq_true _ _ |>.mp hcond).1⟩

private lemma card_decodeFinsetBits_traceTBits_le (m n k sIdx tMask : ℕ) :
    #(decodeFinsetBits m (traceTBits n k sIdx tMask)) ≤ k := by
  have hsub : (decodeFinsetBits m (traceTBits n k sIdx tMask)).image Fin.val ⊆
      (Finset.range k).image (tupleDigit n sIdx) := fun x hx ↦ by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    rw [mem_decodeFinsetBits_iff, traceTBits_def, List.getD_eq_getElem?_getD] at hv
    by_cases hvn : v.1 < n
    · rw [List.getElem?_eq_getElem (by simp [hvn]), List.getElem_map, List.getElem_range,
        Option.getD_some, List.any_eq_true] at hv
      obtain ⟨r, hr, hcond⟩ := hv
      exact Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr (List.mem_range.mp hr),
        of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hcond).1⟩
    · rw [List.getElem?_eq_none (by simp; omega)] at hv; simp at hv
  exact (Finset.card_image_of_injective _ Fin.val_injective).symm.trans_le
    ((Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (Finset.card_range k)))

private lemma card_decodeFinsetBits_traceSBits {n k sIdx B : ℕ}
    (hsIdx : sIdx < powCap n k B) (hstrict : isStrictTuple n k sIdx = true) :
    #(decodeFinsetBits n (traceSBits n k sIdx)) = k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hemp : decodeFinsetBits n (traceSBits n 0 sIdx) = ∅ := by
      ext v; simp [traceSBits_def]
    rw [hemp, Finset.card_empty]
  · have hnPos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, powCap_eq_min_pow, zero_pow (by omega)] at hsIdx; simp at hsIdx
    let f : Fin k → Fin n := fun r ↦ ⟨tupleDigit n sIdx r.1, tupleDigit_lt sIdx r.1 hnPos⟩
    have hfinj : Function.Injective f := fun _ _ h ↦
      (strictMono_tupleDigit_of_isStrictTuple hstrict).injective (Fin.ext_iff.mp h)
    have himg : decodeFinsetBits n (traceSBits n k sIdx) = Finset.univ.image f := by
      ext v
      rw [traceSBits_def, mem_decodeFinsetBits_range_map, List.any_eq_true, Finset.mem_image]
      simp only [List.mem_range, decide_eq_true_eq, Finset.mem_univ, true_and, Fin.ext_iff]
      exact ⟨fun ⟨r, hr, hEq⟩ ↦ ⟨⟨r, hr⟩, hEq⟩, fun ⟨r, hEq⟩ ↦ ⟨r.1, r.2, hEq⟩⟩
    rw [himg, Finset.card_image_of_injective _ hfinj, Finset.card_fin]

private lemma exists_sIdx_traceSBits_eq {n k : ℕ} {S : Finset (Fin n)} (hSk : #S = k) :
    ∃ sIdx : ℕ, (k = 0 ∧ sIdx = 0 ∨ 0 < n ∧ sIdx < n ^ k) ∧
      isStrictTuple n k sIdx = true ∧ decodeFinsetBits n (traceSBits n k sIdx) = S := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨0, Or.inl ⟨rfl, rfl⟩, by simp [isStrictTuple_def], ?_⟩
    rw [Finset.card_eq_zero.mp hSk]
    ext v; simp [traceSBits_def]
  · have hnPos : 0 < n := by obtain ⟨v, _⟩ := Finset.card_pos.mp (hSk ▸ hk); exact v.pos
    let L : List (Fin n) := S.sort (· ≤ ·)
    have hLlen : L.length = k := by simp [L, hSk]
    let f : Fin k → Fin n := fun r ↦ L[r.1]'(by omega)
    obtain ⟨sIdx, hsIdx, hdig⟩ := exists_lt_pow_tupleDigit_eq hnPos f
    have hpw : L.Pairwise (· < ·) := by
      have hle : L.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
      have hnd : L.Nodup := S.sort_nodup (· ≤ ·)
      rw [List.pairwise_iff_getElem] at hle ⊢
      intro a b ha hb hab
      have hne : L[a] ≠ L[b] := fun heq ↦ Nat.ne_of_lt hab (Fin.val_eq_of_eq
        (List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) heq))
      exact lt_of_le_of_ne (hle a b ha hb hab) hne
    have hstrict : isStrictTuple n k sIdx = true := by
      rw [isStrictTuple_eq_true_iff]; intro r hr
      rw [hdig ⟨r, by omega⟩, hdig ⟨r + 1, hr⟩]
      exact (List.pairwise_iff_getElem.mp hpw) r (r + 1) (by omega) (by omega) (Nat.lt_succ_self r)
    refine ⟨sIdx, Or.inr ⟨hnPos, hsIdx⟩, hstrict, ?_⟩
    ext v
    rw [traceSBits_def, mem_decodeFinsetBits_range_map, List.any_eq_true, ← S.mem_sort (· ≤ ·)]
    change (∃ r ∈ List.range k, decide (tupleDigit n sIdx r = v.1) = true) ↔ v ∈ L
    simp only [List.mem_range, decide_eq_true_eq]
    refine ⟨fun ⟨r, hr, hEq⟩ ↦ ?_, fun hvL ↦ ?_⟩
    · have hget : L[r]'(by omega) = v := Fin.ext (by simpa [f] using (hdig ⟨r, hr⟩).symm.trans hEq)
      exact hget ▸ List.getElem_mem _
    · obtain ⟨r, hr, hget⟩ := List.getElem_of_mem hvL
      refine ⟨r, by omega, ?_⟩
      rw [hdig ⟨r, by omega⟩]; exact congrArg Fin.val hget

private lemma exists_tMask_traceTBits_eq {n k sIdx : ℕ} {T S : Finset (Fin n)} (hTS : T ⊆ S)
    (hS : decodeFinsetBits n (traceSBits n k sIdx) = S) :
    ∃ tMask < 2 ^ k, decodeFinsetBits n (traceTBits n k sIdx tMask) = T := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨0, by simp, ?_⟩
    have hSe : S = ∅ := by rw [← hS]; ext v; simp [traceSBits_def]
    have hTe : T = ∅ := Finset.subset_empty.mp (hSe ▸ hTS)
    subst hTe; ext v; simp [traceTBits_def]
  · by_cases hSne : S.Nonempty
    · obtain ⟨v₀, _⟩ := hSne; have hnPos : 0 < n := v₀.pos
      let g : Fin k → Fin 2 := fun r ↦
        ⟨if (⟨tupleDigit n sIdx r.1, tupleDigit_lt sIdx r.1 hnPos⟩ : Fin n) ∈ T then 1 else 0,
          by split_ifs <;> omega⟩
      obtain ⟨tMask, htMask, hdig⟩ := exists_lt_pow_tupleDigit_eq (by omega : 0 < 2) g
      refine ⟨tMask, htMask, ?_⟩
      ext v
      rw [traceTBits_def, mem_decodeFinsetBits_range_map, List.any_eq_true]
      simp only [List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨r, hr, hrv, h1⟩
        have hd := hdig ⟨r, hr⟩; dsimp only [g] at hd; rw [hd] at h1
        by_cases hvT : (⟨tupleDigit n sIdx r, tupleDigit_lt sIdx r hnPos⟩ : Fin n) ∈ T
        · have hvEq : (⟨tupleDigit n sIdx r, tupleDigit_lt sIdx r hnPos⟩ : Fin n) = v :=
            Fin.ext hrv
          rwa [← hvEq]
        · simp [hvT] at h1
      · intro hvT
        have hvS : v ∈ decodeFinsetBits n (traceSBits n k sIdx) := hS.symm ▸ hTS hvT
        rw [traceSBits_def, mem_decodeFinsetBits_range_map, List.any_eq_true] at hvS
        obtain ⟨r, hr, hrv⟩ := hvS
        rw [List.mem_range] at hr; rw [decide_eq_true_eq] at hrv
        refine ⟨r, hr, hrv, ?_⟩
        have hvEq : (⟨tupleDigit n sIdx r, tupleDigit_lt sIdx r hnPos⟩ : Fin n) = v := Fin.ext hrv
        have hd := hdig ⟨r, hr⟩; dsimp only [g] at hd
        rw [hd, hvEq]; simp [hvT]
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne
      have hTe : T = ∅ := Finset.subset_empty.mp (hSne ▸ hTS)
      subst hTe
      refine ⟨0, Nat.one_le_pow k 2 (by omega), ?_⟩
      ext v; simp [traceTBits_def, tupleDigit_def]

private lemma notMemKTracesBits_sound {n k : ℕ} {H : Finset (Finset (Fin n))}
    {T_bits S_bits : List Bool} (h : notMemKTracesBits ⟨n, H⟩ T_bits S_bits = true) :
    (decodeFinsetBits n T_bits, decodeFinsetBits n S_bits) ∉ kTraces k H := by
  rw [notMemKTracesBits_def, List.all_eq_true] at h
  intro hmem
  obtain ⟨_, F, hFH, hFS⟩ := mem_kTraces_iff.mp hmem
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (mem_sortedHyperedges_iff.mpr hFH)
  have hjc : j < #H := by rwa [← length_sortedHyperedges]
  obtain ⟨v, hvlt, hcond⟩ := List.any_eq_true.mp (h j (List.mem_range.mpr hjc))
  rw [List.mem_range] at hvlt
  rw [Bool.and_eq_true, bne_iff_ne, ne_eq, hyperedgeBit_def,
    getD_hyperedgeBits ⟨n, H⟩ hjc ⟨v, hvlt⟩] at hcond
  have hvS : (⟨v, hvlt⟩ : Fin n) ∈ decodeFinsetBits n S_bits :=
    (mem_decodeFinsetBits_iff (n := n) (bs := S_bits) (i := ⟨v, hvlt⟩)).mpr hcond.1
  have h1 : (⟨v, hvlt⟩ : Fin n) ∈ (sortedHyperedges H)[j] ∩ decodeFinsetBits n S_bits ↔
      (⟨v, hvlt⟩ : Fin n) ∈ decodeFinsetBits n T_bits := by rw [hFS]
  rw [Finset.mem_inter, and_iff_left hvS, mem_decodeFinsetBits_iff] at h1
  exact hcond.2 (Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans h1))

private lemma notMemKTracesBits_eq_true_iff {n k : ℕ} {H : Finset (Finset (Fin n))}
    {T_bits S_bits : List Bool} (hTS : decodeFinsetBits n T_bits ⊆ decodeFinsetBits n S_bits)
    (hSk : #(decodeFinsetBits n S_bits) = k) :
    notMemKTracesBits ⟨n, H⟩ T_bits S_bits = true ↔
      (decodeFinsetBits n T_bits, decodeFinsetBits n S_bits) ∉ kTraces k H := by
  refine ⟨notMemKTracesBits_sound, fun hnot ↦ ?_⟩
  rw [notMemKTracesBits_def, List.all_eq_true]; intro j hj
  have hjc : j < #H := List.mem_range.mp hj
  have hj' : j < (sortedHyperedges H).length := by rw [length_sortedHyperedges]; exact hjc
  let F := (sortedHyperedges H)[j]'hj'
  have hne : F ∩ decodeFinsetBits n S_bits ≠ decodeFinsetBits n T_bits := fun hEq ↦
    hnot (mem_kTraces_iff.mpr ⟨hSk, F, mem_sortedHyperedges_iff.mp (List.getElem_mem hj'), hEq⟩)
  rw [ne_eq, Finset.ext_iff, not_forall] at hne
  obtain ⟨v, hv⟩ := hne
  rw [List.any_eq_true]; refine ⟨v.1, List.mem_range.mpr v.2, ?_⟩
  rw [Bool.and_eq_true, bne_iff_ne, ne_eq, hyperedgeBit_def,
    getD_hyperedgeBits ⟨n, H⟩ hjc v]
  by_cases hvS : v ∈ decodeFinsetBits n S_bits
  · refine ⟨(mem_decodeFinsetBits_iff (n := n) (bs := S_bits) (i := v)).mp hvS, fun hbeq ↦ hv ?_⟩
    rw [Finset.mem_inter, and_iff_left hvS, mem_decodeFinsetBits_iff]
    exact decide_eq_true_iff.symm.trans (Bool.eq_iff_iff.mp hbeq)
  · exfalso; apply hv; rw [Finset.mem_inter]
    exact ⟨fun h ↦ absurd h.2 hvS, fun h ↦ absurd (hTS h) hvS⟩

private lemma notSubsetAnyEdgeBits_eq_true_iff {H : FinHypergraph} {candBits : List Bool} :
    notSubsetAnyEdgeBits H candBits = true ↔
      ∀ F ∈ H.2, ¬ (decodeFinsetBits H.1 candBits ⊆ F) := by
  rw [notSubsetAnyEdgeBits_def, List.all_eq_true]
  constructor
  · intro h F hF hsub
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (mem_sortedHyperedges_iff.mpr hF)
    have hjc : j < #H.2 := by rwa [← length_sortedHyperedges]
    obtain ⟨v, hvlt, hcond⟩ := List.any_eq_true.mp (h j (List.mem_range.mpr hjc))
    rw [List.mem_range] at hvlt
    rw [Bool.and_eq_true, Bool.not_eq_true', hyperedgeBit_def,
      getD_hyperedgeBits H hjc ⟨v, hvlt⟩, decide_eq_false_iff_not] at hcond
    exact hcond.2 (hsub ((mem_decodeFinsetBits_iff (n := H.1) (bs := candBits)
      (i := ⟨v, hvlt⟩)).mpr hcond.1))
  · intro hall j hj
    have hjc : j < #H.2 := List.mem_range.mp hj
    have hj' : j < (sortedHyperedges H.2).length := by rw [length_sortedHyperedges]; exact hjc
    obtain ⟨v, hvE, hvF⟩ := Finset.not_subset.mp
      (hall _ (mem_sortedHyperedges_iff.mp (List.getElem_mem hj')))
    rw [List.any_eq_true]; refine ⟨v.1, List.mem_range.mpr v.2, ?_⟩
    rw [Bool.and_eq_true, Bool.not_eq_true', hyperedgeBit_def,
      getD_hyperedgeBits H hjc v, decide_eq_false_iff_not, ← mem_decodeFinsetBits_iff]
    exact ⟨hvE, hvF⟩

end TraceEncodingLemmas

section Algorithm1Correctness

/-- Unconditional soundness of Loop 1 (`dualizeLoop1Budgeted`) for every budget `B : ℕ`. -/
theorem dualizeLoop1Budgeted_eq_some_implies {k B : ℕ} {I : TransHypInstance} {E_bits : List Bool}
    (hEq : I.1.1 = I.2.1) (h : dualizeLoop1Budgeted k B I = some E_bits) :
    I.2.2.IsMinimalTransversal (decodeFinsetBits I.2.1 E_bits) ∧
      decodeFinsetBits I.1.1 E_bits ∉ I.1.2 := by
  rcases I with ⟨⟨n₁, H⟩, ⟨n₂, G⟩⟩
  dsimp only at hEq; subst hEq
  rw [dualizeLoop1Budgeted_def, Option.map_eq_some_iff] at h
  obtain ⟨idx, hfind, hget⟩ := h
  have hpred := List.find?_some hfind
  simp only [Bool.and_eq_true] at hpred
  rcases hpred with ⟨⟨hstrict, hnotK⟩, hsome⟩
  let tLim := powCap 2 k B
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hsome
  dsimp only at hget; rw [hw, Option.getD_some] at hget; subst hget
  have hTS := decodeFinsetBits_traceTBits_subset n₁ k (idx / tLim) (idx % tLim)
  obtain ⟨hmin, hreal⟩ := traceCheckWitnessBudgeted_eq_some_implies hTS hw
  refine ⟨hmin, fun hEH ↦ notMemKTracesBits_sound (k := k) hnotK ?_⟩
  have hmem := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
  exact mem_kTraces_iff.mpr ⟨card_decodeFinsetBits_traceSBits
    (Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hmem)) hstrict,
    decodeFinsetBits n₁ w, hEH, realizesTrace_iff.mp hreal⟩

/-- Completeness of Loop 1 (`dualizeLoop1Budgeted`): if there exists `E ∈ G.transversalDual \ H`
with `E ∉ kExtension k H` and budget `B` dominates `(n + 1) ^ k`, `2 ^ k`, and `(#G + 1) ^ k`, then
Loop 1 returns `some E'_bits`. -/
theorem dualizeLoop1Budgeted_isSome_of_notMem_kExtension {n k B : ℕ}
    {H G : Finset (Finset (Fin n))} {E : Finset (Fin n)}
    (hE : E ∈ G.transversalDual \ H) (hnotExt : E ∉ kExtension k H)
    (hBn : (n + 1) ^ k ≤ B) (hB2 : 2 ^ k ≤ B) (hBG : (#G + 1) ^ k ≤ B) :
    (dualizeLoop1Budgeted k B (⟨n, H⟩, ⟨n, G⟩)).isSome = true := by
  rw [mem_kExtension_iff, Finset.not_subset] at hnotExt
  obtain ⟨⟨T, S⟩, hTS_E, hTS_notH⟩ := hnotExt
  obtain ⟨hSk, hES⟩ := mem_kTracesSet_iff.mp hTS_E
  dsimp only at hSk hES
  have hTS : T ⊆ S := hES ▸ Finset.inter_subset_right
  obtain ⟨sIdx, hsRange, hstrict, hS_eq⟩ := exists_sIdx_traceSBits_eq hSk
  obtain ⟨tMask, htMask, hT_eq⟩ := exists_tMask_traceTBits_eq hTS hS_eq
  have htLim : powCap 2 k B = 2 ^ k := powCap_eq_pow_of_le (by omega) le_rfl hB2
  have hsLim : sIdx < powCap n k B := by
    rcases hsRange with ⟨rfl, rfl⟩ | ⟨hnPos, hsLt⟩
    · rw [powCap_eq_min_pow, pow_zero]; omega
    · rw [powCap_eq_pow_of_le hnPos le_rfl
        ((Nat.pow_le_pow_left (Nat.le_succ n) k).trans hBn)]
      exact hsLt
  have htLt : tMask < powCap 2 k B := htLim ▸ htMask
  let tLim := powCap 2 k B
  let idx := sIdx * tLim + tMask
  have htLimPos : 0 < tLim := lt_of_le_of_lt (Nat.zero_le _) htLt
  have hidx : idx < powCap n k B * tLim := by
    have h1 : (sIdx + 1) * tLim ≤ powCap n k B * tLim := Nat.mul_le_mul_right tLim hsLim
    rw [Nat.add_one_mul] at h1
    exact lt_of_lt_of_le (Nat.add_lt_add_left htLt _) h1
  have hdiv : idx / tLim = sIdx := by
    dsimp only [idx]
    rw [Nat.mul_comm, Nat.mul_add_div htLimPos, Nat.div_eq_of_lt htLt, Nat.add_zero]
  have hmod : idx % tLim = tMask := by
    dsimp only [idx]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt htLt]
  rw [dualizeLoop1Budgeted_def, Option.isSome_map, List.find?_isSome]
  refine ⟨idx, List.mem_range.mpr hidx, ?_⟩
  dsimp only; rw [hdiv, hmod]
  rw [Bool.and_eq_true, Bool.and_eq_true]
  have hTS_bits : decodeFinsetBits n (traceTBits n k sIdx tMask) ⊆
      decodeFinsetBits n (traceSBits n k sIdx) := hT_eq.symm ▸ hS_eq.symm ▸ hTS
  have hSk_bits : #(decodeFinsetBits n (traceSBits n k sIdx)) = k := hS_eq.symm ▸ hSk
  refine ⟨⟨hstrict, (notMemKTracesBits_eq_true_iff hTS_bits hSk_bits).mpr (by rwa [hT_eq, hS_eq])⟩,
    ?_⟩
  have hTk : #T ≤ k := (Finset.card_le_card hTS).trans_eq hSk
  have hPowG : (#G) ^ #(decodeFinsetBits n (traceTBits n k sIdx tMask)) ≤ B := by
    rw [hT_eq]
    exact ((Nat.pow_le_pow_left (Nat.le_succ #G) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos #G) hTk)).trans hBG
  refine (traceCheckWitnessBudgeted_isSome_iff (G := ⟨n, G⟩) hTS_bits hPowG).mpr
    ⟨E, (Finset.mem_sdiff.mp hE).1, ?_⟩
  rw [hT_eq, hS_eq, realizesTrace_iff]; exact hES

/-- Budget invariance of Loop 1 (`dualizeLoop1Budgeted`) once `(I.1.1 + 1) ^ k`, `2 ^ k`, and
`(#I.2.2 + 1) ^ k` are bounded by both `B₁` and `B₂`. -/
theorem dualizeLoop1Budgeted_eq_of_le {k B₁ B₂ : ℕ} {I : TransHypInstance}
    (hn1 : (I.1.1 + 1) ^ k ≤ B₁) (h21 : 2 ^ k ≤ B₁) (hG1 : (#I.2.2 + 1) ^ k ≤ B₁)
    (hn2 : (I.1.1 + 1) ^ k ≤ B₂) (h22 : 2 ^ k ≤ B₂) (hG2 : (#I.2.2 + 1) ^ k ≤ B₂) :
    dualizeLoop1Budgeted k B₁ I = dualizeLoop1Budgeted k B₂ I := by
  have hs1 : powCap I.1.1 k B₁ = I.1.1 ^ k := by
    rw [powCap_eq_min_pow, min_eq_left
      (((Nat.pow_le_pow_left (Nat.le_succ _) k).trans hn1).trans (Nat.le_succ _))]
  have hs2 : powCap I.1.1 k B₂ = I.1.1 ^ k := by
    rw [powCap_eq_min_pow, min_eq_left
      (((Nat.pow_le_pow_left (Nat.le_succ _) k).trans hn2).trans (Nat.le_succ _))]
  have ht1 : powCap 2 k B₁ = 2 ^ k := by
    rw [powCap_eq_min_pow, min_eq_left (h21.trans (Nat.le_succ _))]
  have ht2 : powCap 2 k B₂ = 2 ^ k := by
    rw [powCap_eq_min_pow, min_eq_left (h22.trans (Nat.le_succ _))]
  have htr : ∀ idx : ℕ,
      traceCheckWitnessBudgeted I.2 (traceTBits I.1.1 k (idx / 2 ^ k) (idx % 2 ^ k))
        (traceSBits I.1.1 k (idx / 2 ^ k)) B₁ =
      traceCheckWitnessBudgeted I.2 (traceTBits I.1.1 k (idx / 2 ^ k) (idx % 2 ^ k))
        (traceSBits I.1.1 k (idx / 2 ^ k)) B₂ := fun idx ↦ by
    have hgk : (#I.2.2) ^
        #(decodeFinsetBits I.2.1 (traceTBits I.1.1 k (idx / 2 ^ k) (idx % 2 ^ k))) ≤
        (#I.2.2 + 1) ^ k :=
      (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (card_decodeFinsetBits_traceTBits_le _ _ _ _ _))
    exact traceCheckWitnessBudgeted_eq_of_pow_le (hgk.trans hG1) (hgk.trans hG2)
  rw [dualizeLoop1Budgeted_def, dualizeLoop1Budgeted_def]; dsimp only
  simp only [hs1, hs2, ht1, ht2, htr]

/-- Unconditional soundness of Loop 2 (`dualizeLoop2Budgeted`) for every budget `B : ℕ`. -/
theorem dualizeLoop2Budgeted_eq_some_implies {k B : ℕ} {I : TransHypInstance} {E_bits : List Bool}
    (hEq : I.1.1 = I.2.1) (h : dualizeLoop2Budgeted k B I = some E_bits) :
    I.2.2.IsMinimalTransversal (decodeFinsetBits I.2.1 E_bits) ∧
      decodeFinsetBits I.1.1 E_bits ∉ I.1.2 := by
  rcases I with ⟨⟨n₁, H⟩, ⟨n₂, G⟩⟩; dsimp only at hEq; subst hEq
  rw [dualizeLoop2Budgeted_def, Option.map_eq_some_iff] at h; obtain ⟨j, hfind, rfl⟩ := h
  have hpred := List.find?_some hfind
  rw [Bool.and_eq_true, notSubsetAnyEdgeBits_eq_true_iff, isMinimalTransversalBits_eq_true_iff]
    at hpred
  exact ⟨hpred.2, fun hEH ↦ hpred.1 _ hEH Finset.Subset.rfl⟩

private theorem dualizeLoop2Budgeted_isSome_of_mem_kExtension {n k B : ℕ}
    {H G : Finset (Finset (Fin n))} {E : Finset (Fin n)} (hHG : H ⊆ G.transversalDual)
    (hExtEq : (computeExtKBudgeted k B ⟨n, H⟩).2 = kExtension k H)
    (hE : E ∈ G.transversalDual \ H) (hExt : E ∈ kExtension k H) :
    (dualizeLoop2Budgeted k B (⟨n, H⟩, ⟨n, G⟩)).isSome = true := by
  rw [Finset.mem_sdiff] at hE; obtain ⟨hEG, hEnH⟩ := hE
  obtain ⟨j, hj, hjEq⟩ := List.getElem_of_mem (mem_sortedHyperedges_iff.mpr (hExtEq.symm ▸ hExt))
  have hjc : j < #(computeExtKBudgeted k B ⟨n, H⟩).2 := by rwa [← length_sortedHyperedges]
  rw [dualizeLoop2Budgeted_def, Option.isSome_map, List.find?_isSome]
  refine ⟨j, List.mem_range.mpr hjc, ?_⟩
  have hrow : decodeFinsetBits n
      ((List.range n).map fun v ↦ hyperedgeBit (computeExtKBudgeted k B ⟨n, H⟩) j v) = E :=
    (decodeFinsetBits_edgeRowBits (H := computeExtKBudgeted k B ⟨n, H⟩) hjc).trans hjEq
  rw [Bool.and_eq_true, notSubsetAnyEdgeBits_eq_true_iff, isMinimalTransversalBits_eq_true_iff,
    hrow]
  exact ⟨fun F hFH hEF ↦ hEnH ((Finset.isAntichain_transversalDual G).eq hEG (hHG hFH) hEF ▸ hFH),
    Finset.mem_transversalDual_iff.mp hEG⟩

/-- **Unconditional soundness of Algorithm 1 (`dualizeBudgeted`)**: for any `k, B : ℕ` and
`I : TransHypInstance` with `I.1.1 = I.2.1`, whenever `dualizeBudgeted k B I = some E_bits`,
`E_bits` decodes to a minimal transversal of `I.2.2` not in `I.1.2`. -/
theorem dualizeBudgeted_eq_some_implies {k B : ℕ} {I : TransHypInstance} {E_bits : List Bool}
    (hEq : I.1.1 = I.2.1) (h : dualizeBudgeted k B I = some E_bits) :
    I.2.2.IsMinimalTransversal (decodeFinsetBits I.2.1 E_bits) ∧
      decodeFinsetBits I.1.1 E_bits ∉ I.1.2 := by
  rw [dualizeBudgeted_def] at h; split_ifs at h with h1
  · exact dualizeLoop1Budgeted_eq_some_implies hEq h
  · exact dualizeLoop2Budgeted_eq_some_implies hEq h

private theorem dualizeBudgeted_eq_none_iff_of_extEq {n k B : ℕ} {H G : Finset (Finset (Fin n))}
    (hHG : H ⊆ G.transversalDual) (hExtEq : (computeExtKBudgeted k B ⟨n, H⟩).2 = kExtension k H)
    (hBn : (n + 1) ^ k ≤ B) (hB2 : 2 ^ k ≤ B) (hBG : (#G + 1) ^ k ≤ B) :
    dualizeBudgeted k B (⟨n, H⟩, ⟨n, G⟩) = none ↔ G.transversalDual = H := by
  refine ⟨fun hnone ↦ Finset.Subset.antisymm (fun E hEG ↦ ?_) hHG, ?_⟩
  · by_contra hEnH
    have hE : E ∈ G.transversalDual \ H := Finset.mem_sdiff.mpr ⟨hEG, hEnH⟩
    by_cases hExt : E ∈ kExtension k H
    · have h2 := dualizeLoop2Budgeted_isSome_of_mem_kExtension hHG hExtEq hE hExt
      rw [dualizeBudgeted_def] at hnone; split_ifs at hnone with h1
      · rw [hnone] at h1; cases h1
      · rw [hnone] at h2; cases h2
    · have h1 := dualizeLoop1Budgeted_isSome_of_notMem_kExtension hE hExt hBn hB2 hBG
      rw [dualizeBudgeted_def] at hnone; simp only [h1, ↓reduceIte] at hnone
      rw [hnone] at h1; cases h1
  · rintro rfl; rcases h : dualizeBudgeted k B (⟨n, G.transversalDual⟩, ⟨n, G⟩) with _ | E_bits
    · rfl
    · obtain ⟨hmin, hnot⟩ := dualizeBudgeted_eq_some_implies rfl h
      exact absurd (Finset.mem_transversalDual_iff.mpr hmin) hnot

/-- General-`k` budgeted Theorem 5: holds for **every** `k : ℕ` without
any `vcDim` bound whenever `2 * 2 ^ n + (n + 1) ^ k ≤ B`, `2 ^ k ≤ B`, and `(#G + 1) ^ k ≤ B`. -/
theorem dualizeBudgeted_eq_none_iff_of_two_pow_le {n k B : ℕ} {H G : Finset (Finset (Fin n))}
    (hHG : H ⊆ G.transversalDual) (hBexp : 2 * 2 ^ n + (n + 1) ^ k ≤ B) (hB2 : 2 ^ k ≤ B)
    (hBG : (#G + 1) ^ k ≤ B) :
    dualizeBudgeted k B (⟨n, H⟩, ⟨n, G⟩) = none ↔ G.transversalDual = H :=
  dualizeBudgeted_eq_none_iff_of_extEq hHG (computeExtKBudgeted_snd_eq_of_two_pow_le hBexp)
    ((Nat.le_add_left _ _).trans hBexp) hB2 hBG

/-- Polynomial-budget Theorem 5 (`thm:correctness`, `"Yes"` case) under `H.vcDim < k`: holds for
any budget `B` satisfying `(n + 1) ^ k + 2 ^ k ≤ B` and `(#G + 1) ^ k ≤ B`. -/
theorem dualizeBudgeted_eq_none_iff {n k B : ℕ} {H G : Finset (Finset (Fin n))}
    (hHG : H ⊆ G.transversalDual) (hvc : H.vcDim < k)
    (hB12 : (n + 1) ^ k + 2 ^ k ≤ B) (hBG : (#G + 1) ^ k ≤ B) :
    dualizeBudgeted k B (⟨n, H⟩, ⟨n, G⟩) = none ↔ G.transversalDual = H :=
  dualizeBudgeted_eq_none_iff_of_extEq hHG (computeExtKBudgeted_snd_eq hvc hB12)
    ((Nat.le_add_right _ _).trans hB12) ((Nat.le_add_left _ _).trans hB12) hBG

/-- **Theorem 5 (`\label{thm:correctness}`, `"Yes"` case)**: for **every** `k : ℕ` and
`H, G : Finset (Finset (Fin n))` satisfying Section 3's standing assumption
`H ⊆ G.transversalDual` (with zero `vcDim` assumption), `dualizeExact k (⟨n, H⟩, ⟨n, G⟩) = none`
iff `G.transversalDual = H`. -/
theorem dualizeExact_eq_none_iff {n k : ℕ} {H G : Finset (Finset (Fin n))}
    (hHG : H ⊆ G.transversalDual) :
    dualizeExact k (⟨n, H⟩, ⟨n, G⟩) = none ↔ G.transversalDual = H := by
  rw [dualizeExact_def]; dsimp only
  exact dualizeBudgeted_eq_none_iff_of_two_pow_le hHG
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) (Nat.le_add_left _ _)

/-- **Theorem 5 (`\label{thm:correctness}`, witness case)**: for **every** `k : ℕ`, whenever
`dualizeExact k (⟨n, H⟩, ⟨n, G⟩) = some E_bits`, `decodeFinsetBits n E_bits ∈ G.transversalDual \
H`. -/
theorem dualizeExact_eq_some_implies {n k : ℕ} {H G : Finset (Finset (Fin n))}
    {E_bits : List Bool} (h : dualizeExact k (⟨n, H⟩, ⟨n, G⟩) = some E_bits) :
    decodeFinsetBits n E_bits ∈ G.transversalDual \ H := by
  obtain ⟨hmin, hnot⟩ := dualizeBudgeted_eq_some_implies rfl h
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_transversalDual_iff.mpr hmin, hnot⟩

/-- When `I.1.2.vcDim < k`, the polynomial-budget `dualize k I` agrees identically with the
untruncated Algorithm 1 (`dualizeExact k I`). -/
theorem dualize_eq_dualizeExact_of_vcDim_lt {k : ℕ} {I : TransHypInstance}
    (hvc : I.1.2.vcDim < k) : dualize k I = dualizeExact k I := by
  let B₁ := (I.1.1 + 1) ^ k + 2 ^ k + (#I.2.2 + 1) ^ k
  let B₂ := 2 * 2 ^ I.1.1 + (I.1.1 + 1) ^ k + 2 ^ k + (#I.2.2 + 1) ^ k
  have hL1 := dualizeLoop1Budgeted_eq_of_le (k := k) (I := I) (B₁ := B₁) (B₂ := B₂)
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) (Nat.le_add_left _ _)
    ((Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
    ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) (Nat.le_add_left _ _)
  have hExt2 : (computeExtKBudgeted k B₁ I.1).2 = (computeExtKBudgeted k B₂ I.1).2 :=
    (computeExtKBudgeted_snd_eq hvc (Nat.le_add_right _ _)).trans
      (computeExtKBudgeted_snd_eq_of_two_pow_le
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))).symm
  have hExt : computeExtKBudgeted k B₁ I.1 = computeExtKBudgeted k B₂ I.1 := by
    rw [computeExtKBudgeted_def, computeExtKBudgeted_def]; exact congrArg (Sigma.mk I.1.1) hExt2
  have hL2 : dualizeLoop2Budgeted k B₁ I = dualizeLoop2Budgeted k B₂ I := by
    rw [dualizeLoop2Budgeted_def, dualizeLoop2Budgeted_def, hExt]
  rw [dualize_def, dualizeExact_def, dualizeBudgeted_def, dualizeBudgeted_def, hL1, hL2]

/-- Polynomial-budget `"Yes"` specialization of Theorem 5 when `H ⊆ G.transversalDual` and
`H.vcDim < k`. -/
theorem dualize_eq_none_iff {n k : ℕ} {H G : Finset (Finset (Fin n))}
    (hHG : H ⊆ G.transversalDual) (hvc : H.vcDim < k) :
    dualize k (⟨n, H⟩, ⟨n, G⟩) = none ↔ G.transversalDual = H := by
  rw [dualize_eq_dualizeExact_of_vcDim_lt hvc]; exact dualizeExact_eq_none_iff hHG

/-- Unconditional soundness of polynomial-budget `dualize`: whenever `dualize k (⟨n, H⟩, ⟨n, G⟩)`
returns `some E_bits`, `decodeFinsetBits n E_bits ∈ G.transversalDual \ H`. -/
theorem dualize_eq_some_implies {n k : ℕ} {H G : Finset (Finset (Fin n))} {E_bits : List Bool}
    (h : dualize k (⟨n, H⟩, ⟨n, G⟩) = some E_bits) :
    decodeFinsetBits n E_bits ∈ G.transversalDual \ H := by
  obtain ⟨hmin, hnot⟩ := dualizeBudgeted_eq_some_implies rfl h
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_transversalDual_iff.mpr hmin, hnot⟩

/-- **Boundary witness for Theorem 5**: without the standing assumption
`H ⊆ G.transversalDual`, Algorithm 1 (`dualizeExact` and `dualize`) returns `none` even when `H`
and `G` are Sperner antichains on `Fin 4`, `H.vcDim < 2`, and `G.transversalDual ≠ H`. -/
theorem dualize_counterexample_without_subset :
    let H : Finset (Finset (Fin 4)) := {{0, 1}, {0, 2}, {3}}
    let G : Finset (Finset (Fin 4)) := {{0}}
    IsAntichain (· ⊆ ·) (H : Set (Finset (Fin 4))) ∧
      IsAntichain (· ⊆ ·) (G : Set (Finset (Fin 4))) ∧ H.vcDim < 2 ∧ G.transversalDual ≠ H ∧
      dualizeExact 2 (⟨4, H⟩, ⟨4, G⟩) = none ∧ dualize 2 (⟨4, H⟩, ⟨4, G⟩) = none := by
  let H : Finset (Finset (Fin 4)) := {{0, 1}, {0, 2}, {3}}
  let G : Finset (Finset (Fin 4)) := {{0}}
  have hAH : IsAntichain (· ⊆ ·) (H : Set (Finset (Fin 4))) := fun A hA B hB hne hsub ↦ by
    simp only [H, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hA hB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;>
      first | exact hne rfl | exact absurd hsub (by decide)
  have hAG : IsAntichain (· ⊆ ·) (G : Set (Finset (Fin 4))) := fun A hA B hB hne ↦ by
    simp only [G, Finset.mem_coe, Finset.mem_singleton] at hA hB; subst hA hB; exact absurd rfl hne
  have hvc : H.vcDim < 2 := by
    rw [Finset.vcDim, Finset.sup_lt_iff (by decide : (⊥ : ℕ) < 2)]; intro U hU
    have htr := (Finset.shatters_iff_card_trace_eq.mp (Finset.mem_shatterer.mp hU)).symm.trans_le
      (Finset.card_trace_le_card H U)
    rw [show #H = 3 by decide] at htr; by_contra hge
    have h4 : 2 ^ 2 ≤ 2 ^ #U := Nat.pow_le_pow_right (by omega) (by omega); omega
  have hGDual : G.transversalDual = {{0}} := by
    ext T; rw [Finset.mem_transversalDual_iff]; revert T; decide
  have hExt : ∀ S : Finset (Fin 4), #S = 2 → ({0} ∩ S, S) ∈ kTraces 2 H := by decide
  have hd : dualize 2 (⟨4, H⟩, ⟨4, G⟩) = none := by
    rcases h : dualize 2 (⟨4, H⟩, ⟨4, G⟩) with _ | E_bits; · rfl
    exfalso
    have hE0 : decodeFinsetBits 4 E_bits = {0} := by
      have hm := dualize_eq_some_implies h
      rw [Finset.mem_sdiff, hGDual, Finset.mem_singleton] at hm; exact hm.1
    rw [dualize_def, dualizeBudgeted_def] at h; split_ifs at h with h1
    · rw [dualizeLoop1Budgeted_def, Option.map_eq_some_iff] at h; obtain ⟨idx, hfind, hget⟩ := h
      have hpred := List.find?_some hfind; simp only [Bool.and_eq_true] at hpred
      rcases hpred with ⟨⟨hstrict, hnotK⟩, hsome⟩
      let tLim := powCap 2 2 ((4 + 1) ^ 2 + 2 ^ 2 + (#G + 1) ^ 2)
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hsome
      dsimp only at hget; rw [hw, Option.getD_some] at hget; subst hget
      obtain ⟨_, hreal⟩ := traceCheckWitnessBudgeted_eq_some_implies
        (decodeFinsetBits_traceTBits_subset 4 2 (idx / tLim) (idx % tLim)) hw
      have hmem := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
      have hSk := card_decodeFinsetBits_traceSBits
        (Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hmem)) hstrict
      have hES : {0} ∩ decodeFinsetBits 4 (traceSBits 4 2 (idx / tLim)) =
          decodeFinsetBits 4 (traceTBits 4 2 (idx / tLim) (idx % tLim)) :=
        hE0 ▸ realizesTrace_iff.mp hreal
      exact notMemKTracesBits_sound (k := 2) hnotK
        (hES ▸ hExt (decodeFinsetBits 4 (traceSBits 4 2 (idx / tLim))) hSk)
    · rw [dualizeLoop2Budgeted_def, Option.map_eq_some_iff] at h; obtain ⟨j, hfind, rfl⟩ := h
      have hpred := List.find?_some hfind
      rw [Bool.and_eq_true, notSubsetAnyEdgeBits_eq_true_iff] at hpred; dsimp only at hE0
      have hnsub := hpred.1 {0, 1} (by decide); rw [hE0] at hnsub; exact hnsub (by decide)
  exact ⟨hAH, hAG, hvc, by rw [hGDual]; decide,
    (dualize_eq_dualizeExact_of_vcDim_lt (I := (⟨4, H⟩, ⟨4, G⟩)) hvc).symm.trans hd, hd⟩

end Algorithm1Correctness

section Algorithm1Complexity

/-- Uniform polynomial-time computability of `dualizeLoop1Budgeted` in `((k, B), I)`. -/
theorem computableInPolyTime_dualizeLoop1Budgeted :
    ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit unaryUnit) encodeTransHyp) encodeOptBits
      (fun q ↦ dualizeLoop1Budgeted q.1.1 q.1.2 q.2) := by
  let enc := encodeProdList (encodeProdList unaryUnit unaryUnit) encodeTransHyp
  let encIdx := encodeProdList enc unaryUnit
  let encV := encodeProdList encIdx unaryUnit
  let encR := encodeProdList encV unaryUnit
  have hk : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.1) := pfst.comp pfst
  have hB : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hI : ComputableInPolyTime enc encodeTransHyp Prod.snd := psnd
  have hn : ComputableInPolyTime enc unaryUnit (fun q ↦ q.2.1.1) :=
    hI.comp (computableInPolyTime_fst_transHyp.comp computableInPolyTime_numVertices_finHypergraph)
  have hsLim : ComputableInPolyTime enc unaryUnit (fun q ↦ powCap q.2.1.1 q.1.1 q.1.2) :=
    ((hn.prodMk hB).prodMk hk).comp computableInPolyTime_powCap
  have htLim : ComputableInPolyTime enc unaryUnit (fun q ↦ powCap 2 q.1.1 q.1.2) :=
    (((pconst 2).prodMk hB).prodMk hk).comp computableInPolyTime_powCap
  have hsIdx : ComputableInPolyTime encIdx unaryUnit
      (fun q ↦ q.2 / powCap 2 q.1.1.1 q.1.1.2) := pdiv psnd (pfst.comp htLim)
  have htMask : ComputableInPolyTime encIdx unaryUnit
      (fun q ↦ q.2 % powCap 2 q.1.1.1 q.1.1.2) := pmod psnd (pfst.comp htLim)
  have hpi1V : ComputableInPolyTime encV encIdx Prod.fst := pfst
  have hpi1R : ComputableInPolyTime encR encV Prod.fst := pfst
  have hnR : ComputableInPolyTime encR unaryUnit (fun u ↦ u.1.1.1.2.1.1) :=
    (hpi1R.comp hpi1V).comp (pfst.comp hn)
  have hdigS := ((hnR.prodMk ((hpi1R.comp hpi1V).comp hsIdx)).prodMk psnd).comp
    computableInPolyTime_tupleDigit_runtime
  have hdigT := (((pconst 2).prodMk ((hpi1R.comp hpi1V).comp htMask)).prodMk psnd).comp
    computableInPolyTime_tupleDigit_runtime
  have hS_bits : ComputableInPolyTime encIdx (id : List Bool → List Bool)
      (fun q ↦ traceSBits q.1.2.1.1 q.1.1.1 (q.2 / powCap 2 q.1.1.1 q.1.1.2)) :=
    (pfst.comp hn).build_bool_list
      ((hpi1V.comp (pfst.comp hk)).exists_lt (peq hdigS (hpi1R.comp psnd)))
  have hT_bits : ComputableInPolyTime encIdx (id : List Bool → List Bool)
      (fun q ↦ traceTBits q.1.2.1.1 q.1.1.1 (q.2 / powCap 2 q.1.1.1 q.1.1.2)
        (q.2 % powCap 2 q.1.1.1 q.1.1.2)) :=
    (pfst.comp hn).build_bool_list
      ((hpi1V.comp (pfst.comp hk)).exists_lt
        ((peq hdigS (hpi1R.comp psnd)).and (peq hdigT (pconst 1))))
  have hH_idx : ComputableInPolyTime encIdx encodeFinHypergraph (fun q ↦ q.1.2.1) :=
    (pfst.comp hI).comp computableInPolyTime_fst_transHyp
  have hG_idx : ComputableInPolyTime encIdx encodeFinHypergraph (fun q ↦ q.1.2.2) :=
    (pfst.comp hI).comp computableInPolyTime_snd_transHyp
  have hnotK : ComputableInPolyTime encIdx encodeBool
      (fun q ↦ notMemKTracesBits q.1.2.1
        (traceTBits q.1.2.1.1 q.1.1.1 (q.2 / powCap 2 q.1.1.1 q.1.1.2)
          (q.2 % powCap 2 q.1.1.1 q.1.1.2))
        (traceSBits q.1.2.1.1 q.1.1.1 (q.2 / powCap 2 q.1.1.1 q.1.1.2))) := by
    have hHJ : ComputableInPolyTime (encodeProdList encIdx unaryUnit) encodeFinHypergraph
        (fun u ↦ u.1.1.2.1) := pfst.comp hH_idx
    have hpi1J : ComputableInPolyTime (encodeProdList (encodeProdList encIdx unaryUnit) unaryUnit)
        (encodeProdList encIdx unaryUnit) Prod.fst := pfst
    have hbit := (((hpi1J.comp hHJ).prodMk (hpi1J.comp psnd)).prodMk psnd).comp phyperedgeBit
    have hcond := (pgetD ((hpi1J.comp pfst).comp hS_bits) psnd).and
      (hbit.beq_bool (pgetD ((hpi1J.comp pfst).comp hT_bits) psnd)).not
    refine ((hH_idx.comp computableInPolyTime_numEdges_finHypergraph).forall_lt
      ((hHJ.comp computableInPolyTime_numVertices_finHypergraph).exists_lt hcond)).of_eq
      fun _ ↦ by rw [notMemKTracesBits_def]; rfl
  have htrWit := (((hG_idx.prodMk (hT_bits.prodMk hS_bits)).prodMk (pfst.comp hB)).comp
    computableInPolyTime_traceCheckWitnessBudgeted)
  have hP := ((((pfst.comp hn).prodMk (pfst.comp hk)).prodMk hsIdx).comp
    computableInPolyTime_isStrictTuple).and hnotK
    |>.and (htrWit.comp computableInPolyTime_isSome_optBits)
  refine (computableInPolyTime_findMap_optBits enc
    (fun q ↦ powCap q.2.1.1 q.1.1 q.1.2 * powCap 2 q.1.1 q.1.2) _ _
    (pmul hsLim htLim) hP (htrWit.comp computableInPolyTime_getD_optBits) Polynomial.X
    fun q idx _ hPq ↦ ?_).of_eq fun _ ↦ rfl
  simp only [Bool.and_eq_true] at hPq
  obtain ⟨E_bits, hE⟩ := Option.isSome_iff_exists.mp hPq.2
  dsimp only; rw [hE, Option.getD_some]
  rw [traceCheckWitnessBudgeted_def, isSubtransversalWitnessBudgeted_def,
    Option.map_eq_some_iff] at hE
  obtain ⟨_, _, rfl⟩ := hE
  rw [length_shrinkTransversalBits, traceSubhypergraph_eq]
  simp only [enc, length_encodeProdList, length_encodeTransHyp, Polynomial.eval_X]; omega

/-- Uniform polynomial-time computability of `dualizeLoop2Budgeted` in `((k, B), I)`. -/
private theorem computableInPolyTime_dualizeLoop2Budgeted :
    ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit unaryUnit) encodeTransHyp) encodeOptBits
      (fun q ↦ dualizeLoop2Budgeted q.1.1 q.1.2 q.2) := by
  let enc := encodeProdList (encodeProdList unaryUnit unaryUnit) encodeTransHyp
  let encJ := encodeProdList enc unaryUnit
  have hk : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.1) := pfst.comp pfst
  have hB : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hI : ComputableInPolyTime enc encodeTransHyp Prod.snd := psnd
  have hH : ComputableInPolyTime enc encodeFinHypergraph (fun q ↦ q.2.1) :=
    hI.comp computableInPolyTime_fst_transHyp
  have hG : ComputableInPolyTime enc encodeFinHypergraph (fun q ↦ q.2.2) :=
    hI.comp computableInPolyTime_snd_transHyp
  have hnH := hH.comp computableInPolyTime_numVertices_finHypergraph
  have hExt : ComputableInPolyTime enc encodeFinHypergraph
      (fun q ↦ computeExtKBudgeted q.1.1 q.1.2 q.2.1) :=
    ((hk.prodMk hB).prodMk hH).comp computableInPolyTime_computeExtKBudgeted
  have hpi1JV : ComputableInPolyTime (encodeProdList encJ unaryUnit) encJ Prod.fst := pfst
  have hcand := (pfst.comp hnH).build_bool_list
    ((((hpi1JV.comp (pfst.comp hExt)).prodMk (hpi1JV.comp psnd)).prodMk psnd).comp phyperedgeBit)
  have hnotSub : ComputableInPolyTime encJ encodeBool
      (fun u ↦ notSubsetAnyEdgeBits u.1.2.1
        ((List.range u.1.2.1.1).map fun v ↦
          hyperedgeBit (computeExtKBudgeted u.1.1.1 u.1.1.2 u.1.2.1) u.2 v)) := by
    have hH_j : ComputableInPolyTime encJ encodeFinHypergraph (fun u ↦ u.1.2.1) := pfst.comp hH
    have hHE : ComputableInPolyTime (encodeProdList encJ unaryUnit) encodeFinHypergraph
        (fun u ↦ u.1.1.2.1) := pfst.comp hH_j
    have hpi1E : ComputableInPolyTime (encodeProdList (encodeProdList encJ unaryUnit) unaryUnit)
        (encodeProdList encJ unaryUnit) Prod.fst := pfst
    have hbit := (((hpi1E.comp hHE).prodMk (hpi1E.comp psnd)).prodMk psnd).comp phyperedgeBit
    have hcond := (pgetD ((hpi1E.comp pfst).comp hcand) psnd).and hbit.not
    refine ((hH_j.comp computableInPolyTime_numEdges_finHypergraph).forall_lt
      ((hHE.comp computableInPolyTime_numVertices_finHypergraph).exists_lt hcond)).of_eq
      fun _ ↦ by rw [notSubsetAnyEdgeBits_def]; rfl
  have hmin := (((pfst.comp hG).prodMk hcand).comp computableInPolyTime_isMinimalTransversalBits)
  refine (computableInPolyTime_findMap_optBits enc
    (fun q ↦ #(computeExtKBudgeted q.1.1 q.1.2 q.2.1).2) _ _
    (hExt.comp computableInPolyTime_numEdges_finHypergraph) (hnotSub.and hmin) hcand Polynomial.X
    fun q _ _ _ ↦ ?_).of_eq fun _ ↦ rfl
  simp only [List.length_map, List.length_range, Polynomial.eval_X, enc, length_encodeProdList,
    length_encodeTransHyp]; omega

/-- Uniform polynomial-time computability of Algorithm 1 (`dualizeBudgeted k B I`) in `((k, B), I)`
with unary `(k, B)`. -/
theorem computableInPolyTime_dualizeBudgeted :
    ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit unaryUnit) encodeTransHyp) encodeOptBits
      (fun q ↦ dualizeBudgeted q.1.1 q.1.2 q.2) :=
  (ComputableInPolyTime.ite
    (computableInPolyTime_dualizeLoop1Budgeted.comp computableInPolyTime_isSome_optBits)
    computableInPolyTime_dualizeLoop1Budgeted
    computableInPolyTime_dualizeLoop2Budgeted).of_eq fun _ ↦ rfl

/-- For every fixed `k : ℕ`, Algorithm 1 (`dualize k`) is computable in polynomial time on
`TransHypInstance`. -/
theorem computableInPolyTime_dualize (k : ℕ) :
    ComputableInPolyTime encodeTransHyp encodeOptBits (dualize k) := by
  have hB1 := ((computableInPolyTime_fst_transHyp.comp
    computableInPolyTime_numVertices_finHypergraph).comp
    computableInPolyTime_succ_unary).comp (computableInPolyTime_pow_const k)
  have hB3 := ((computableInPolyTime_snd_transHyp.comp
    computableInPolyTime_numEdges_finHypergraph).comp
    computableInPolyTime_succ_unary).comp (computableInPolyTime_pow_const k)
  have hB := padd (padd hB1 (pconst (2 ^ k))) hB3
  exact (((pconst k).prodMk hB).prodMk (computableInPolyTime_id encodeTransHyp)).comp
    computableInPolyTime_dualizeBudgeted

end Algorithm1Complexity

end Algorithm1

/-! ### Theorem 1 (`thm:main`) and Corollary 12 (`cor:vc-bounded`) -/

section Theorem1AndCorollary12

/-- Complete budgeted `Trans-Hyp` solver: checks `H ⊆ Tr(G)`, returning a witness in `Tr(H) \ G`
if false, and otherwise running `dualizeBudgeted k B` and inverting any witness in `Tr(G) \ H`
into `Tr(H) \ G`. -/
def solveTransHypBudgeted (k B : ℕ) (I : TransHypInstance) : Option (List Bool) :=
  if isSubsetTransversalDualBits I.1 I.2 then
    match dualizeBudgeted k B I with
    | none => none
    | some E_bits => some (witnessFromDualDiffBits I.1 E_bits)
  else
    refuteNotSubsetDualWitness I.1 I.2

lemma solveTransHypBudgeted_def (k B : ℕ) (I : TransHypInstance) :
    solveTransHypBudgeted k B I =
      if isSubsetTransversalDualBits I.1 I.2 then
        match dualizeBudgeted k B I with
        | none => none
        | some E_bits => some (witnessFromDualDiffBits I.1 E_bits)
      else
        refuteNotSubsetDualWitness I.1 I.2 := rfl

/-- Fixed-`k` `Trans-Hyp` solver instantiating `solveTransHypBudgeted` with budget
`(I.1.1 + 1) ^ k + 2 ^ k + (#I.2.2 + 1) ^ k`. -/
def solveTransHyp (k : ℕ) (I : TransHypInstance) : Option (List Bool) :=
  solveTransHypBudgeted k ((I.1.1 + 1) ^ k + 2 ^ k + (#I.2.2 + 1) ^ k) I

lemma solveTransHyp_def (k : ℕ) (I : TransHypInstance) :
    solveTransHyp k I =
      solveTransHypBudgeted k ((I.1.1 + 1) ^ k + 2 ^ k + (#I.2.2 + 1) ^ k) I := rfl

/-- Uniform polynomial-time computability of `solveTransHypBudgeted` in `((k, B), I)` with unary
`(k, B)`. -/
theorem computableInPolyTime_solveTransHypBudgeted :
    ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit unaryUnit) encodeTransHyp) encodeOptBits
      (fun q ↦ solveTransHypBudgeted q.1.1 q.1.2 q.2) := by
  let enc := encodeProdList (encodeProdList unaryUnit unaryUnit) encodeTransHyp
  have hI : ComputableInPolyTime enc encodeTransHyp Prod.snd := psnd
  have hsub := hI.comp computableInPolyTime_isSubsetTransversalDualBits
  have hdual := computableInPolyTime_dualizeBudgeted
  have hwit := (((hI.comp computableInPolyTime_fst_transHyp).prodMk
    (hdual.comp computableInPolyTime_getD_optBits)).comp
    computableInPolyTime_witnessFromDualDiffBits).comp computableInPolyTime_some_optBits
  have hthen := ComputableInPolyTime.ite (hdual.comp computableInPolyTime_isSome_optBits)
    hwit (computableInPolyTime_none_optBits enc)
  refine (ComputableInPolyTime.ite hsub hthen
    (hI.comp computableInPolyTime_refuteNotSubsetDualWitness)).of_eq fun q ↦ ?_
  dsimp only [Function.comp_apply]; rw [solveTransHypBudgeted_def]
  split_ifs with hs hd
  · rcases h : dualizeBudgeted q.1.1 q.1.2 q.2 with _ | E_bits
    · rw [h] at hd; cases hd
    · rfl
  · rcases h : dualizeBudgeted q.1.1 q.1.2 q.2 with _ | E_bits
    · rfl
    · rw [h] at hd; exact absurd rfl hd
  · rfl

/-- **Universal parameterized `FinTM2` step bound for Theorem 1**: there
exists a fixed polynomial `p : Polynomial ℕ` such that `solveTransHypBudgeted k B I` is computable
in `p.eval (k + B + (encodeTransHyp I).length)` steps for all `k, B : ℕ` and `I`. -/
theorem exists_poly_computableInTime_solveTransHypBudgeted :
    ∃ p : Polynomial ℕ,
      ComputableInTime
        (encodeProdList (encodeProdList unaryUnit unaryUnit) encodeTransHyp) encodeOptBits
        (fun len ↦ p.eval len)
        (fun q ↦ solveTransHypBudgeted q.1.1 q.1.2 q.2) :=
  computableInPolyTime_iff_exists_poly.mp computableInPolyTime_solveTransHypBudgeted

/-- For every fixed `k : ℕ`, `solveTransHyp k` is computable in polynomial time on
`TransHypInstance`. -/
theorem computableInPolyTime_solveTransHyp (k : ℕ) :
    ComputableInPolyTime encodeTransHyp encodeOptBits (solveTransHyp k) := by
  have hB1 := ((computableInPolyTime_fst_transHyp.comp
    computableInPolyTime_numVertices_finHypergraph).comp
    computableInPolyTime_succ_unary).comp (computableInPolyTime_pow_const k)
  have hB3 := ((computableInPolyTime_snd_transHyp.comp
    computableInPolyTime_numEdges_finHypergraph).comp
    computableInPolyTime_succ_unary).comp (computableInPolyTime_pow_const k)
  have hB := padd (padd hB1 (pconst (2 ^ k))) hB3
  exact (((pconst k).prodMk hB).prodMk (computableInPolyTime_id encodeTransHyp)).comp
    computableInPolyTime_solveTransHypBudgeted

/-- Unconditional soundness of `solveTransHypBudgeted` for every `k, B : ℕ`: whenever
`I.1.1 = I.2.1` and `solveTransHypBudgeted k B I = some E'_bits`, `E'_bits` decodes to a minimal
transversal in `I.1.2.transversalDual \ (hEq ▸ I.2.2)`. -/
theorem solveTransHypBudgeted_eq_some_implies {k B : ℕ} {I : TransHypInstance}
    {E'_bits : List Bool} (hEq : I.1.1 = I.2.1)
    (h : solveTransHypBudgeted k B I = some E'_bits) :
    decodeFinsetBits I.1.1 E'_bits ∈ I.1.2.transversalDual ∧
      decodeFinsetBits I.1.1 E'_bits ∉ (hEq ▸ I.2.2) := by
  rcases I with ⟨⟨n₁, H⟩, ⟨n₂, G⟩⟩
  dsimp only at hEq; subst hEq
  rw [solveTransHypBudgeted_def] at h
  split_ifs at h with hsub
  · rcases hdual : dualizeBudgeted k B (⟨n₁, H⟩, ⟨n₁, G⟩) with _ | E_bits
    · rw [hdual] at h; cases h
    · rw [hdual] at h; injection h with hE'; subst hE'
      obtain ⟨hmin, hnotH⟩ := dualizeBudgeted_eq_some_implies rfl hdual
      have hHG := isSubsetTransversalDualBits_mk_same_iff.mp hsub
      have hEmem : decodeFinsetBits n₁ E_bits ∈ G.transversalDual \ H :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_transversalDual_iff.mpr hmin, hnotH⟩
      have hnorm : witnessFromDualDiffBits ⟨n₁, H⟩ E_bits =
          witnessFromDualDiffBits ⟨n₁, H⟩ (encodeFinsetBits (decodeFinsetBits n₁ E_bits)) := by
        rw [witnessFromDualDiffBits_def, witnessFromDualDiffBits_def,
          decodeFinsetBits_encodeFinsetBits]
      rw [hnorm]
      exact Finset.mem_sdiff.mp (decodeFinsetBits_witnessFromDualDiffBits_mem_sdiff hHG hEmem)
  · dsimp only at h
    exact refuteNotSubsetDualWitness_eq_some_implies (H := ⟨n₁, H⟩) (G := ⟨n₁, G⟩) (hEq := rfl) h

/-- Budgeted Theorem 1 (`thm:main`, `"Yes"` case) for any sufficient budget `B`. -/
theorem solveTransHypBudgeted_eq_none_iff {k B : ℕ} {I : TransHypInstance}
    (hvalid : IsValidTransHyp I) (hvc : I.1.2.vcDim < k)
    (hB12 : (I.1.1 + 1) ^ k + 2 ^ k ≤ B) (hBG : (#I.2.2 + 1) ^ k ≤ B) :
    solveTransHypBudgeted k B I = none ↔ IsDualPair I := by
  rcases I with ⟨⟨n₁, H⟩, ⟨n₂, G⟩⟩
  obtain ⟨hEq, hA, hG⟩ := hvalid
  dsimp only at hEq hA hG hvc hB12 hBG; subst hEq
  rw [isDualPair_mk_same_iff]
  by_cases hsub : isSubsetTransversalDualBits ⟨n₁, H⟩ ⟨n₁, G⟩ = true
  · have hHG : H ⊆ G.transversalDual := isSubsetTransversalDualBits_mk_same_iff.mp hsub
    rw [solveTransHypBudgeted_def]; simp only [hsub, ↓reduceIte]
    rcases hd : dualizeBudgeted k B (⟨n₁, H⟩, ⟨n₁, G⟩) with _ | E_bits
    · simp only [true_iff]
      have hGDual : G.transversalDual = H :=
        (dualizeBudgeted_eq_none_iff hHG hvc hB12 hBG).mp hd
      have hAG : IsAntichain (· ⊆ ·) (G : Set (Finset (Fin n₁))) :=
        (Finset.isAntichain_transversalDual H).subset (Finset.coe_subset.mpr hG)
      rw [← Finset.transversalDual_transversalDual_of_isAntichain hAG, hGDual]
    · refine ⟨fun h ↦ (by cases h), fun hEqG ↦ ?_⟩
      have hGDual : G.transversalDual = H := by
        rw [hEqG, Finset.transversalDual_transversalDual_of_isAntichain hA]
      rw [(dualizeBudgeted_eq_none_iff hHG hvc hB12 hBG).mpr hGDual] at hd; cases hd
  · have hfalse : isSubsetTransversalDualBits ⟨n₁, H⟩ ⟨n₁, G⟩ = false :=
      Bool.eq_false_iff.mpr hsub
    obtain ⟨E'_bits, hE'⟩ := Option.isSome_iff_exists.mp
      (refuteNotSubsetDualWitness_isSome_of_isValidTransHyp
        (isValidTransHyp_mk_same_iff.mpr ⟨hA, hG⟩) hfalse)
    rw [solveTransHypBudgeted_def]; simp only [hfalse, Bool.false_eq_true, ↓reduceIte, hE']
    refine ⟨fun h ↦ (by cases h), fun hEqG ↦ ?_⟩
    exact absurd (isSubsetTransversalDualBits_mk_same_iff.mpr
      (by rw [hEqG, Finset.transversalDual_transversalDual_of_isAntichain hA])) hsub

/-- **Theorem 1 (`thm:main`, `"Yes"` case)**: on any valid `Trans-Hyp` instance `I` with
`I.1.2.vcDim < k`, `solveTransHyp k I = none` iff `IsDualPair I`. -/
theorem solveTransHyp_eq_none_iff {k : ℕ} {I : TransHypInstance}
    (hvalid : IsValidTransHyp I) (hvc : I.1.2.vcDim < k) :
    solveTransHyp k I = none ↔ IsDualPair I := by
  rw [solveTransHyp_def]
  exact solveTransHypBudgeted_eq_none_iff hvalid hvc (Nat.le_add_right _ _) (Nat.le_add_left _ _)

/-- **Theorem 1 (`thm:main`, witness case)**: whenever `I.1.1 = I.2.1` and
`solveTransHyp k I = some E'_bits`, `decodeFinsetBits I.1.1 E'_bits ∈ I.1.2.transversalDual \
(hEq ▸ I.2.2)`. -/
theorem solveTransHyp_eq_some_implies {k : ℕ} {I : TransHypInstance} {E'_bits : List Bool}
    (hEq : I.1.1 = I.2.1) (h : solveTransHyp k I = some E'_bits) :
    decodeFinsetBits I.1.1 E'_bits ∈ I.1.2.transversalDual ∧
      decodeFinsetBits I.1.1 E'_bits ∉ (hEq ▸ I.2.2) :=
  solveTransHypBudgeted_eq_some_implies hEq h

/-- Symmetric `Trans-Hyp` solver for Corollary 12: runs
`solveTransHyp k I` and, if `none`, runs `dualize k (I.2, I.1)`. -/
def solveTransHypSymm (k : ℕ) (I : TransHypInstance) : Option (List Bool) :=
  match solveTransHyp k I with
  | some E'_bits => some E'_bits
  | none => dualize k (I.2, I.1)

lemma solveTransHypSymm_def (k : ℕ) (I : TransHypInstance) :
    solveTransHypSymm k I =
      match solveTransHyp k I with
      | some E'_bits => some E'_bits
      | none => dualize k (I.2, I.1) := rfl

/-- For every fixed `k : ℕ`, `solveTransHypSymm k` is computable in polynomial time on
`TransHypInstance`. -/
theorem computableInPolyTime_solveTransHypSymm (k : ℕ) :
    ComputableInPolyTime encodeTransHyp encodeOptBits (solveTransHypSymm k) := by
  have h1 := computableInPolyTime_solveTransHyp k
  have h2 := (computableInPolyTime_snd_transHyp.prodMk computableInPolyTime_fst_transHyp).comp
    (computableInPolyTime_dualize k)
  refine (ComputableInPolyTime.ite (h1.comp computableInPolyTime_isSome_optBits) h1 h2).of_eq
    fun I ↦ ?_
  dsimp only [Function.comp_apply]; rw [solveTransHypSymm_def]
  split_ifs with h
  · rcases hs : solveTransHyp k I with _ | E'_bits
    · rw [hs] at h; cases h
    · rfl
  · rcases hs : solveTransHyp k I with _ | E'_bits
    · rfl
    · rw [hs] at h; exact absurd rfl h

/-- Unconditional soundness of `solveTransHypSymm`: whenever `I.1.1 = I.2.1` and
`solveTransHypSymm k I = some E'_bits`, `decodeFinsetBits I.1.1 E'_bits ∈ I.1.2.transversalDual \
(hEq ▸ I.2.2)`. -/
theorem solveTransHypSymm_eq_some_implies {k : ℕ} {I : TransHypInstance} {E'_bits : List Bool}
    (hEq : I.1.1 = I.2.1) (h : solveTransHypSymm k I = some E'_bits) :
    decodeFinsetBits I.1.1 E'_bits ∈ I.1.2.transversalDual ∧
      decodeFinsetBits I.1.1 E'_bits ∉ (hEq ▸ I.2.2) := by
  rcases I with ⟨⟨n₁, H⟩, ⟨n₂, G⟩⟩
  dsimp only at hEq; subst hEq
  rw [solveTransHypSymm_def] at h
  rcases h1 : solveTransHyp k (⟨n₁, H⟩, ⟨n₁, G⟩) with _ | w
  · rw [h1] at h; exact Finset.mem_sdiff.mp (dualize_eq_some_implies h)
  · rw [h1] at h; injection h with hw; subst hw
    exact solveTransHyp_eq_some_implies rfl h1

/-- **Corollary 12 (`cor:vc-bounded`, `"Yes"` case)**: on any valid `Trans-Hyp` instance `I`
where at least one of `I.1.2` or `I.2.2` has VC-dimension `< k`, `solveTransHypSymm k I = none`
iff `IsDualPair I`. -/
theorem solveTransHypSymm_eq_none_iff {k : ℕ} {I : TransHypInstance}
    (hvalid : IsValidTransHyp I) (hvc : I.1.2.vcDim < k ∨ I.2.2.vcDim < k) :
    solveTransHypSymm k I = none ↔ IsDualPair I := by
  constructor
  · intro hnone
    rw [solveTransHypSymm_def] at hnone
    rcases h1 : solveTransHyp k I with _ | w
    · rw [h1] at hnone
      rcases hvc with hvc1 | hvc2
      · exact (solveTransHyp_eq_none_iff hvalid hvc1).mp h1
      · rcases I with ⟨⟨n₁, H⟩, ⟨n₂, G⟩⟩
        obtain ⟨hEq, _, hG⟩ := hvalid; dsimp only at hEq hG hvc2; subst hEq
        rw [isDualPair_mk_same_iff]
        exact ((dualize_eq_none_iff hG hvc2).mp hnone).symm
    · rw [h1] at hnone; cases hnone
  · intro hdual
    rcases h : solveTransHypSymm k I with _ | E'_bits
    · rfl
    · obtain ⟨hmin, hnot⟩ := solveTransHypSymm_eq_some_implies hvalid.numVertices_eq h
      rcases I with ⟨⟨n₁, H⟩, ⟨n₂, G⟩⟩
      obtain ⟨hEq, hDual⟩ := hdual; dsimp only at hEq hDual hmin hnot; subst hEq
      exact absurd (hDual ▸ hmin) hnot

/-- **Corollary 12 (`cor:vc-bounded`, `InP`)**: for every fixed `k : ℕ`, `Trans-Hyp` restricted to
valid instances with `I.1.2.vcDim < k ∨ I.2.2.vcDim < k` belongs to `InP`. -/
theorem inP_transHyp_vcDim_lt_subtype (k : ℕ) :
    InP (fun x : {I : TransHypInstance //
        IsValidTransHyp I ∧ (I.1.2.vcDim < k ∨ I.2.2.vcDim < k)} ↦ encodeTransHyp x.1)
      {x | IsDualPair x.1} := by
  let S := {I : TransHypInstance // IsValidTransHyp I ∧ (I.1.2.vcDim < k ∨ I.2.2.vcDim < k)}
  have hre : ComputableInPolyTime (fun x : S ↦ encodeTransHyp x.1) encodeTransHyp Subtype.val :=
    (computableInPolyTime_id _).reencode fun _ ↦ rfl
  refine inP_iff.mpr ⟨fun x ↦ !(solveTransHypSymm k x.1).isSome, fun x ↦ ?_,
    ((hre.comp (computableInPolyTime_solveTransHypSymm k)).comp
      computableInPolyTime_isSome_optBits).not⟩
  change IsDualPair x.1 ↔ (!(solveTransHypSymm k x.1).isSome) = true
  rw [Bool.not_eq_true', Option.isSome_eq_false_iff, Option.isNone_iff_eq_none,
    solveTransHypSymm_eq_none_iff x.2.1 x.2.2]

end Theorem1AndCorollary12

end Papers.arxiv_2407_00694
