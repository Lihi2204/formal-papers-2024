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
public import Papers.arxiv_2407_00694.SubhypergraphFree

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Subhypergraph-Free `Trans-Hyp` Complexity: Positive Case and Karp Hardness Reductions

Formalizes Section 4.2 line 509 (`forbidsRestriction ⟨k, ∅⟩` in `InP`) and Theorem 21
(`\label{thm:sub_hypergraph}`, lines 562–578) of Arnaud Mary, *Enumeration of minimal
transversals of hypergraphs of bounded VC-dimension* (`arXiv:2407.00694`, 2026-01-30 revision)
from `vcdim4.tex`.

## Main declarations

- `Papers.arxiv_2407_00694.compTupleBits`, `Papers.arxiv_2407_00694.memEdgeBits`,
  `Papers.arxiv_2407_00694.dualMissingComplLt`,
  `Papers.arxiv_2407_00694.isDualPairRestrictionEmpty`,
  `Papers.arxiv_2407_00694.isDualPairRestrictionEmpty_eq_true_iff`,
  `Papers.arxiv_2407_00694.inP_transHyp_forbidsRestriction_empty`: polynomial-time decision
  procedure for `Trans-Hyp` restricted to `forbidsRestriction ⟨k, ∅⟩`.
- `Papers.arxiv_2407_00694.reduceUpForbids`,
  `Papers.arxiv_2407_00694.computableInPolyTime_reduceUpForbids`,
  `Papers.arxiv_2407_00694.polyTimeManyOneReducible_transHyp_forbidsEdgeInduced_fst`,
  `Papers.arxiv_2407_00694.polyTimeManyOneReducible_transHyp_forbidsEdgeInduced`,
  `Papers.arxiv_2407_00694.inP_transHyp_of_inP_forbidsEdgeInduced`,
  `Papers.arxiv_2407_00694.polyTimeManyOneReducible_transHyp_forbidsRestriction_fst`,
  `Papers.arxiv_2407_00694.polyTimeManyOneReducible_transHyp_forbidsRestriction`,
  `Papers.arxiv_2407_00694.inP_transHyp_of_inP_forbidsRestriction`: Karp many-one reductions and
  `InP` transfers into `forbidsEdgeInduced F` and `forbidsRestriction F`.
- `Papers.arxiv_2407_00694.transversalDual_hatDownEq_hatUp_recover_all`,
  `Papers.arxiv_2407_00694.reduceInducedSubForbids`,
  `Papers.arxiv_2407_00694.computableInPolyTime_reduceInducedSubForbids`,
  `Papers.arxiv_2407_00694.polyTimeManyOneReducible_transHyp_forbidsInducedSub_fst`,
  `Papers.arxiv_2407_00694.polyTimeManyOneReducible_transHyp_forbidsInducedSub`,
  `Papers.arxiv_2407_00694.inP_transHyp_of_inP_forbidsInducedSub`: Karp many-one reductions and
  `InP` transfers into `forbidsInducedSub F`.

## Source correspondence

From `vcdim4.tex` (`arXiv:2407.00694`, 2026-01-30 revision):

- Section 4.2 (line 509): `isDualPairRestrictionEmpty`, `isDualPairRestrictionEmpty_eq_true_iff`,
  `inP_transHyp_forbidsRestriction_empty`.
- Section 4.2 (`\label{thm:sub_hypergraph}`, lines 562–578): `reduceUpForbids`,
  `polyTimeManyOneReducible_transHyp_forbidsEdgeInduced`,
  `polyTimeManyOneReducible_transHyp_forbidsRestriction`, `reduceInducedSubForbids`,
  `polyTimeManyOneReducible_transHyp_forbidsInducedSub`, and their one-sided and `InP` corollaries.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_00694

open Finset Hypergraph Computability
open scoped Finset

section LocalHelpers

section Combinators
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
private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma phyperedgeBit : ComputableInPolyTime
    (encodeProdList (encodeProdList encodeFinHypergraph unaryUnit) unaryUnit) encodeBool
    (fun p : (FinHypergraph × ℕ) × ℕ ↦ hyperedgeBit p.1.1 p.1.2 p.2) := by
  let enc := encodeProdList (encodeProdList encodeFinHypergraph unaryUnit) unaryUnit
  have hJ : ComputableInPolyTime enc (encodeProdList encodeFinHypergraph unaryUnit) Prod.fst :=
    pfst
  have hI : ComputableInPolyTime enc encodeFinHypergraph (fun p ↦ p.1.1) := hJ.comp pfst
  exact (pgetD (hI.comp computableInPolyTime_edgeBits_finHypergraph)
    (padd (pmul (hJ.comp psnd) (hI.comp computableInPolyTime_numVertices_finHypergraph))
      psnd)).of_eq fun ⟨⟨_, _⟩, _⟩ ↦ by rw [hyperedgeBit_def]; rfl

private lemma comp_empty_branch (y n : TransHypInstance) {f : TransHypInstance → TransHypInstance}
    (hf : ComputableInPolyTime encodeTransHyp encodeTransHyp f) :
    ComputableInPolyTime encodeTransHyp encodeTransHyp
      (fun I ↦ if #I.1.2 = 0 then if #I.2.2 == 1 then y else n else f I) :=
  let hm₁ := computableInPolyTime_fst_transHyp.comp computableInPolyTime_numEdges_finHypergraph
  let hm₂ := computableInPolyTime_snd_transHyp.comp computableInPolyTime_numEdges_finHypergraph
  (ComputableInPolyTime.ite (peq hm₁ (pconst 0))
    (ComputableInPolyTime.ite (peq hm₂ (pconst 1)) (pconst y) (pconst n)) hf).of_eq fun _ ↦ by
    simp only [Function.comp_apply, decide_eq_true_eq, beq_iff_eq]

private lemma karp_transHyp_subtype {C : Set FinHypergraph}
    {f : TransHypInstance → TransHypInstance}
    (hfP : ComputableInPolyTime encodeTransHyp encodeTransHyp f)
    (hfV : ∀ {I}, IsValidTransHyp I → IsValidTransHyp (f I)) (hfC : ∀ I, (f I).1 ∈ C)
    (hfD : ∀ {I}, IsValidTransHyp I → (IsDualPair (f I) ↔ IsDualPair I)) :
    PolyTimeManyOneReducible
        (fun x : {I : TransHypInstance // IsValidTransHyp I} ↦ encodeTransHyp x.1)
        (fun y : {J : TransHypInstance // IsValidTransHyp J ∧ J.1 ∈ C} ↦ encodeTransHyp y.1)
        {x | IsDualPair x.1} {y | IsDualPair y.1} ∧
      PolyTimeManyOneReducible
        (fun x : {I : TransHypInstance // IsValidTransHyp I} ↦ encodeTransHyp x.1)
        (fun y : {J : TransHypInstance // IsValidTransHyp J ∧ (J.1 ∈ C ∨ J.2 ∈ C)} ↦
          encodeTransHyp y.1)
        {x | IsDualPair x.1} {y | IsDualPair y.1} := by
  rcases computableInPolyTime_iff.mp hfP with ⟨M⟩
  exact ⟨polyTimeManyOneReducible_iff.mpr ⟨fun x ↦ ⟨f x.1, hfV x.2, hfC x.1⟩,
      computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun x ↦ M.outputsFun x.1 }⟩,
      fun x ↦ (hfD x.2).symm⟩,
    polyTimeManyOneReducible_iff.mpr ⟨fun x ↦ ⟨f x.1, hfV x.2, Or.inl (hfC x.1)⟩,
      computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun x ↦ M.outputsFun x.1 }⟩,
      fun x ↦ (hfD x.2).symm⟩⟩
end Combinators

private lemma fin_castAdd_ne_natAdd {n k : ℕ} (i : Fin n) (r : Fin k) :
    Fin.castAddEmb k i ≠ Fin.natAdd n r := fun h ↦ by
  have := congrArg Fin.val h; simp at this; omega

private lemma fin_castSucc_ne_last {n : ℕ} (i : Fin n) : Fin.castSuccEmb i ≠ Fin.last n :=
  fun h ↦ by have := congrArg Fin.val h; simp at this; omega

private lemma fin_last_notMem_map_castSuccEmb {n : ℕ} (S : Finset (Fin n)) :
    Fin.last n ∉ S.map Fin.castSuccEmb := fun hm ↦ by
  obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hm; exact fin_castSucc_ne_last i hi

private lemma eq_insert_last_map_castSuccEmb_local {n : ℕ} {T : Finset (Fin (n + 1))}
    (hmem : Fin.last n ∈ T) : insert (Fin.last n)
      ((Finset.univ.filter fun i : Fin n ↦ Fin.castSuccEmb i ∈ T).map Fin.castSuccEmb) = T := by
  ext x; refine Fin.lastCases (by simp [hmem]) (fun i ↦ ?_) x
  rw [Finset.mem_insert, Finset.mem_map]
  refine ⟨?_, fun hi ↦ Or.inr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩⟩
  rintro (h | ⟨j, hj, hji⟩) <;> [exact False.elim (fin_castSucc_ne_last i h);
    exact Fin.castSucc_injective n hji ▸ (Finset.mem_filter.mp hj).2]

private lemma eq_map_castSuccEmb_of_last_notMem_local {n : ℕ} (T : Finset (Fin (n + 1)))
    (hnot : Fin.last n ∉ T) :
    (Finset.univ.filter fun i : Fin n ↦ Fin.castSuccEmb i ∈ T).map Fin.castSuccEmb = T := by
  ext x; refine Fin.lastCases (by simp [hnot]) (fun i ↦ ?_) x; rw [Finset.mem_map]
  exact ⟨fun ⟨j, hj, hji⟩ ↦ Fin.castSucc_injective n hji ▸ (Finset.mem_filter.mp hj).2,
    fun hi ↦ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩⟩

private lemma mem_decodeFinsetBits_range_map {n : ℕ} {f : ℕ → Bool} {v : Fin n} :
    v ∈ decodeFinsetBits n ((List.range n).map f) ↔ f v.1 = true := by
  rw [mem_decodeFinsetBits_iff, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp [v.2]), List.getElem_map, List.getElem_range,
    Option.getD_some]

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf, Nat.add_one_mul]; omega),
      show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma mem_finHypergraphOfRawBits_of_rows {m w : ℕ} {row : ℕ → List Bool}
    (hlen : ∀ j, (row j).length = w) {E : Finset (Fin w)} :
    E ∈ (finHypergraphOfRawBits w m ((List.range m).flatMap row)).2 ↔
      ∃ j < m, decodeFinsetBits w (row j) = E := by
  rw [mem_finHypergraphOfRawBits_snd_iff]; refine exists_congr fun j ↦ and_congr_right fun hj ↦ ?_
  have hrow : ((List.range w).map fun i ↦
      ((List.range m).flatMap row).getD (j * w + i) false) = row j := by
    refine List.ext_getElem (by simp [hlen]) fun v hv _ ↦ ?_
    simp only [List.length_map, List.length_range] at hv
    rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      getElem?_flatMap_const hlen (List.range m) j v hv, List.getElem?_eq_getElem (by simp [hj]),
      List.getElem_range, Option.bind_some, List.getElem?_eq_getElem (by rw [hlen]; exact hv),
      Option.getD_some]
  rw [hrow]

private lemma finHypergraphOfRawBits_eq_mk {n rawM : ℕ} {rawBits : List Bool}
    {S : Finset (Finset (Fin n))}
    (h : ∀ E : Finset (Fin n), E ∈ (finHypergraphOfRawBits n rawM rawBits).2 ↔ E ∈ S) :
    finHypergraphOfRawBits n rawM rawBits = ⟨n, S⟩ := Sigma.ext rfl (heq_of_eq (Finset.ext h))

private lemma exists_lt_iff_exists_mem {n : ℕ} {α : Type*} {H : Finset (Finset (Fin n))}
    {f : Finset (Fin n) → α} {y : α} {g : ℕ → α}
    (hg : ∀ (j : ℕ) (hj : j < #H),
      g j = f ((sortedHyperedges H)[j]'(by rw [length_sortedHyperedges]; exact hj))) :
    (∃ j < #H, g j = y) ↔ ∃ E ∈ H, f E = y :=
  ⟨fun ⟨j, hj, hEq⟩ ↦ ⟨_, mem_sortedHyperedges_iff.mp (List.getElem_mem _), (hg j hj) ▸ hEq⟩,
   fun ⟨E, hE, hEq⟩ ↦ let ⟨j, hj, hget⟩ := List.getElem_of_mem (mem_sortedHyperedges_iff.mpr hE)
     let hjc : j < #H := by rwa [← length_sortedHyperedges]
     ⟨j, hjc, (hg j hjc).trans (hget ▸ hEq)⟩⟩

private lemma decode_castAdd_bit {n k j : ℕ} (H : Finset (Finset (Fin n))) (hj : j < #H)
    (b : Bool) : decodeFinsetBits (n + k)
      ((List.range (n + k)).map fun v ↦ if v < n then hyperedgeBit ⟨n, H⟩ j v else b) =
      (((sortedHyperedges H)[j]'(by rw [length_sortedHyperedges]; exact hj)).map
        (Fin.castAddEmb k)) ∪ (if b then Finset.univ.image (Fin.natAdd n) else ∅) := by
  ext z; rw [mem_decodeFinsetBits_range_map, Finset.mem_union]
  refine Fin.addCases (fun i ↦ ?_) (fun r ↦ ?_) z
  · simp only [Fin.val_castAdd, i.2, ↓reduceIte, hyperedgeBit_def,
      getD_hyperedgeBits ⟨n, H⟩ hj i, decide_eq_true_eq, Finset.mem_map]
    refine ⟨fun h ↦ Or.inl ⟨i, h, rfl⟩, fun h ↦ h.elim
      (fun ⟨a, ha, hEq⟩ ↦ (Fin.castAdd_injective n k hEq) ▸ ha) fun hb ↦ ?_⟩
    split_ifs at hb <;> [obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hb; skip]
    · exact False.elim (fin_castAdd_ne_natAdd i r hr.symm)
    · exact False.elim (Finset.notMem_empty _ hb)
  · simp only [Fin.val_natAdd, show ¬ (n + r.1 < n) by omega, ↓reduceIte, Finset.mem_map]
    cases b <;> [skip; simp [Finset.mem_image]]
    simp only [Bool.false_eq_true, ↓reduceIte, Finset.notMem_empty, or_false, false_iff,
      not_exists, not_and]; exact fun a _ hEq ↦ fin_castAdd_ne_natAdd a r hEq

private lemma decode_castSucc_insert_last {w : ℕ} {f : ℕ → Bool} {S : Finset (Fin w)}
    (hS : decodeFinsetBits w ((List.range w).map f) = S) (b : Bool) :
    decodeFinsetBits (w + 1) ((List.range (w + 1)).map fun v ↦ if v < w then f v else b) =
      if b then insert (Fin.last w) (S.map Fin.castSuccEmb) else S.map Fin.castSuccEmb := by
  ext z; rw [mem_decodeFinsetBits_range_map]; refine Fin.lastCases ?_ (fun i ↦ ?_) z
  · cases b <;> simp [Fin.ne_of_lt (Fin.castSucc_lt_last _)]
  · have hi : i ∈ S ↔ f i.1 = true := by rw [← hS, mem_decodeFinsetBits_range_map]
    cases b <;> simp [i.2, Fin.ne_of_lt (Fin.castSucc_lt_last i), hi.symm]

private lemma singleton_antichain_one :
    IsAntichain (· ⊆ ·) (({{0}} : Finset (Finset (Fin 1))) : Set (Finset (Fin 1))) := by
  intro A hA B hB hne; simp only [Finset.mem_coe, Finset.mem_singleton] at hA hB
  subst hA hB; exact absurd rfl hne

private lemma singleton_transversalDual_one :
    ({{0}} : Finset (Finset (Fin 1))).transversalDual = {{0}} := by
  ext T; rw [Finset.mem_transversalDual_iff]; revert T; decide

private lemma empty_branch_valid_dual {y nI : TransHypInstance}
    (hp : IsValidTransHyp y ∧ IsDualPair y ∧ IsValidTransHyp nI ∧ ¬ IsDualPair nI)
    {k : ℕ} {G : Finset (Finset (Fin k))}
    (hG : G ⊆ (∅ : Finset (Finset (Fin k))).transversalDual) :
    IsValidTransHyp (if #G == 1 then y else nI) ∧
      (IsDualPair (if #G == 1 then y else nI) ↔ IsDualPair (⟨k, ∅⟩, ⟨k, G⟩)) := by
  rw [Finset.transversalDual_empty, Finset.subset_singleton_iff] at hG
  refine ⟨by split_ifs <;> [exact hp.1; exact hp.2.2.1], ?_⟩
  rw [isDualPair_mk_same_iff, Finset.transversalDual_empty]
  rcases hG with rfl | rfl <;> simp [hp.2.1, hp.2.2.2]

end LocalHelpers

/-! ### Section 4.2 Positive Case: `forbidsRestriction ⟨k, ∅⟩` in `InP` -/

section PositiveRestrictionEmpty

/-- Complement of the `d`-tuple of base-`n + 1` digits of `idx` (`Fin.last n` is a sentinel). -/
def compTupleBits (n d idx : ℕ) : List Bool :=
  (List.range n).map fun v ↦ !((List.range d).any fun r ↦ decide (tupleDigit (n + 1) idx r = v))
lemma compTupleBits_def (n d idx : ℕ) : compTupleBits n d idx = (List.range n).map fun v ↦
    !((List.range d).any fun r ↦ decide (tupleDigit (n + 1) idx r = v)) := by rfl
@[simp, grind =] theorem length_compTupleBits (n d idx : ℕ) :
    (compTupleBits n d idx).length = n := by simp [compTupleBits_def]

/-- Every `T : Finset (Fin n)` with `#(Finset.univ \ T) ≤ d` decodes from `compTupleBits n d`. -/
theorem exists_compTupleBits_of_card_sdiff_le {n d : ℕ} {T : Finset (Fin n)}
    (hcard : #(Finset.univ \ T) ≤ d) :
    ∃ idx < (n + 1) ^ d, decodeFinsetBits n (compTupleBits n d idx) = T := by
  let L := (Finset.univ \ T).sort (· ≤ ·); have hLlen : L.length = #(Finset.univ \ T) := by simp [L]
  let f : Fin d → Fin (n + 1) := fun r ↦
    if h : r.1 < L.length then (L[r.1]'h).castSucc else Fin.last n
  obtain ⟨idx, hidx, hdig⟩ := exists_lt_pow_tupleDigit_eq (Nat.succ_pos n) f
  refine ⟨idx, hidx, ?_⟩; ext v
  rw [compTupleBits_def, mem_decodeFinsetBits_range_map, Bool.not_eq_true', Bool.eq_false_iff,
    ne_eq, List.any_eq_true]; simp only [List.mem_range, decide_eq_true_eq, not_exists, not_and]
  refine ⟨fun hall ↦ ?_, fun hvT r hr hEq ↦ ?_⟩
  · by_contra hvT; obtain ⟨r, hr, hget⟩ := List.getElem_of_mem
      ((Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvT⟩))
    have hrd : r < d := lt_of_lt_of_le hr (hLlen ▸ hcard)
    have hd := hdig ⟨r, hrd⟩; dsimp only [f] at hd; split_ifs at hd with hrl <;>
      [exact hall r hrd (by rw [hd, Fin.val_castSucc, hget]); exact absurd hr hrl]
  · have hd := hdig ⟨r, hr⟩; dsimp only [f] at hd; split_ifs at hd with hrl
    · exact (Finset.mem_sdiff.mp ((Finset.mem_sort (· ≤ ·)).mp
        ((Fin.ext (by rw [← hEq, hd]; rfl) : L[r]'hrl = v) ▸ List.getElem_mem hrl))).2 hvT
    · exact absurd v.2 (by rw [← hEq, hd, Fin.val_last]; omega)

/-- Polynomial-time computability of `compTupleBits` in unary `(n, d, idx)`. -/
theorem computableInPolyTime_compTupleBits :
    ComputableInPolyTime (encodeProdList (encodeProdList unaryUnit unaryUnit) unaryUnit)
      (id : List Bool → List Bool) (fun q : (ℕ × ℕ) × ℕ ↦ compTupleBits q.1.1 q.1.2 q.2) := by
  let encND := encodeProdList unaryUnit unaryUnit; let enc := encodeProdList encND unaryUnit
  let encV := encodeProdList enc unaryUnit; let encR := encodeProdList encV unaryUnit
  have hND : ComputableInPolyTime enc encND Prod.fst := pfst
  have hEV : ComputableInPolyTime encV enc Prod.fst := pfst
  have hER : ComputableInPolyTime encR encV Prod.fst := pfst
  have hn := hND.comp (pfst (ea := unaryUnit) (eb := unaryUnit))
  have hdig := ((((hER.comp hEV).comp hn).comp computableInPolyTime_succ_unary).prodMk
    ((hER.comp hEV).comp psnd)).prodMk psnd |>.comp computableInPolyTime_tupleDigit_runtime
  exact (hn.build_bool_list ((hEV.comp (hND.comp psnd)).exists_lt
    (peq hdig (hER.comp psnd))).not).of_eq fun ⟨⟨_, _⟩, _⟩ ↦ by rw [compTupleBits_def]; rfl

/-- Decides whether `decodeFinsetBits G.1 T_bits` equals some hyperedge of `G.2`. -/
def memEdgeBits (G : FinHypergraph) (T_bits : List Bool) : Bool :=
  (List.range #G.2).any fun j ↦
    (List.range G.1).all fun v ↦ hyperedgeBit G j v == T_bits.getD v false
lemma memEdgeBits_def (G : FinHypergraph) (T_bits : List Bool) : memEdgeBits G T_bits =
    (List.range #G.2).any fun j ↦
      (List.range G.1).all fun v ↦ hyperedgeBit G j v == T_bits.getD v false := by rfl

@[simp, grind =] theorem memEdgeBits_eq_true_iff {G : FinHypergraph} {T_bits : List Bool} :
    memEdgeBits G T_bits = true ↔ decodeFinsetBits G.1 T_bits ∈ G.2 := by
  rw [memEdgeBits_def, List.any_eq_true]; simp only [List.mem_range, List.all_eq_true, beq_iff_eq]
  refine ⟨fun ⟨j, hj, hall⟩ ↦ ?_, fun hmem ↦ ?_⟩
  · have hj' : j < (sortedHyperedges G.2).length := by rw [length_sortedHyperedges]; exact hj
    have hEq : (sortedHyperedges G.2)[j]'hj' = decodeFinsetBits G.1 T_bits := by
      ext v; have h1 := hall v.1 v.2; rw [hyperedgeBit_def, getD_hyperedgeBits G hj v] at h1
      rw [mem_decodeFinsetBits_iff, ← h1, decide_eq_true_eq]
    exact hEq ▸ mem_sortedHyperedges_iff.mp (List.getElem_mem hj')
  · obtain ⟨j, hj, hget⟩ := List.getElem_of_mem (mem_sortedHyperedges_iff.mpr hmem)
    have hjc : j < #G.2 := by rwa [← length_sortedHyperedges]
    exact ⟨j, hjc, fun v hv ↦ by
      rw [hyperedgeBit_def, getD_hyperedgeBits G hjc ⟨v, hv⟩, hget]; simp⟩

/-- Polynomial-time computability of `memEdgeBits`. -/
theorem computableInPolyTime_memEdgeBits :
    ComputableInPolyTime (encodeProdList encodeFinHypergraph (id : List Bool → List Bool))
      encodeBool (fun p ↦ memEdgeBits p.1 p.2) := by
  let enc := encodeProdList encodeFinHypergraph (id : List Bool → List Bool)
  let encJ := encodeProdList enc unaryUnit; let encV := encodeProdList encJ unaryUnit
  have hVJ : ComputableInPolyTime encV encJ Prod.fst := pfst
  have hJE : ComputableInPolyTime encJ enc Prod.fst := pfst
  have hbit := (((hVJ.comp hJE).comp pfst).prodMk (hVJ.comp psnd)).prodMk psnd |>.comp phyperedgeBit
  exact ((pfst.comp computableInPolyTime_numEdges_finHypergraph).exists_lt
    ((hJE.comp (pfst.comp computableInPolyTime_numVertices_finHypergraph)).forall_lt
      (hbit.beq_bool (pgetD ((hVJ.comp hJE).comp psnd) psnd)))).of_eq
    fun ⟨_, _⟩ ↦ by rw [memEdgeBits_def]; rfl

/-- Checks whether every minimal transversal `T` of `H` with `#(Finset.univ \ T) < k` (`k ≥ 1`)
appears in `G` (`true` when `k = 0`). -/
def dualMissingComplLt (k : ℕ) (H G : FinHypergraph) : Bool :=
  if k = 0 then true else (List.range ((H.1 + 1) ^ (k - 1))).all fun idx ↦
    !(isMinimalTransversalBits H (compTupleBits H.1 (k - 1) idx)) ||
      memEdgeBits G (compTupleBits H.1 (k - 1) idx)
lemma dualMissingComplLt_def (k : ℕ) (H G : FinHypergraph) : dualMissingComplLt k H G =
    if k = 0 then true else (List.range ((H.1 + 1) ^ (k - 1))).all fun idx ↦
      !(isMinimalTransversalBits H (compTupleBits H.1 (k - 1) idx)) ||
        memEdgeBits G (compTupleBits H.1 (k - 1) idx) := by rfl

/-- Polynomial-time computability of `dualMissingComplLt k` for any fixed `k : ℕ`. -/
theorem computableInPolyTime_dualMissingComplLt (k : ℕ) :
    ComputableInPolyTime (encodeProdList encodeFinHypergraph encodeFinHypergraph) encodeBool
      (fun p ↦ dualMissingComplLt k p.1 p.2) := by
  let enc := encodeProdList encodeFinHypergraph encodeFinHypergraph
  let encI := encodeProdList enc unaryUnit
  rcases k with _ | k'
  · exact (pconst true).of_eq fun _ ↦ by rw [dualMissingComplLt_def]; rfl
  · have hH : ComputableInPolyTime enc encodeFinHypergraph Prod.fst := pfst
    have hIE : ComputableInPolyTime encI enc Prod.fst := pfst
    have hn := hH.comp computableInPolyTime_numVertices_finHypergraph
    have hcand := (((hIE.comp hn).prodMk (pconst k')).prodMk psnd).comp
      computableInPolyTime_compTupleBits
    exact (((hn.comp computableInPolyTime_succ_unary).comp
      (computableInPolyTime_pow_const k')).forall_lt
      ((((hIE.comp pfst).prodMk hcand).comp computableInPolyTime_isMinimalTransversalBits).not.or
        (((hIE.comp psnd).prodMk hcand).comp computableInPolyTime_memEdgeBits))).of_eq
      fun _ ↦ by rw [dualMissingComplLt_def]; rfl

/-- Polynomial-time decision procedure for `Trans-Hyp` on `forbidsRestriction ⟨k, ∅⟩`. -/
def isDualPairRestrictionEmpty (k : ℕ) (I : TransHypInstance) : Bool :=
  isSubsetTransversalDualBits I.2 I.1 && isSubsetTransversalDualBits I.1 I.2 &&
    dualMissingComplLt k I.1 I.2 && dualMissingComplLt k I.2 I.1
lemma isDualPairRestrictionEmpty_def (k : ℕ) (I : TransHypInstance) :
    isDualPairRestrictionEmpty k I =
      (isSubsetTransversalDualBits I.2 I.1 && isSubsetTransversalDualBits I.1 I.2 &&
        dualMissingComplLt k I.1 I.2 && dualMissingComplLt k I.2 I.1) := by rfl

/-- Polynomial-time computability of `isDualPairRestrictionEmpty k`. -/
theorem computableInPolyTime_isDualPairRestrictionEmpty (k : ℕ) :
    ComputableInPolyTime encodeTransHyp encodeBool (isDualPairRestrictionEmpty k) :=
  ((((computableInPolyTime_snd_transHyp.prodMk computableInPolyTime_fst_transHyp).comp
      computableInPolyTime_isSubsetTransversalDualBits).and
    computableInPolyTime_isSubsetTransversalDualBits).and
    ((computableInPolyTime_fst_transHyp.prodMk computableInPolyTime_snd_transHyp).comp
      (computableInPolyTime_dualMissingComplLt k))).and
    ((computableInPolyTime_snd_transHyp.prodMk computableInPolyTime_fst_transHyp).comp
      (computableInPolyTime_dualMissingComplLt k)) |>.of_eq
    fun I ↦ by dsimp only [Function.comp_apply]; rw [isDualPairRestrictionEmpty_def]

private lemma subset_of_dualMissingComplLt {n k : ℕ} {H G : Finset (Finset (Fin n))}
    (hforb : (⟨n, H⟩ : FinHypergraph) ∈ forbidsRestriction ⟨k, ∅⟩)
    (hd : dualMissingComplLt k ⟨n, H⟩ ⟨n, G⟩ = true) : H.transversalDual ⊆ G := by
  intro T hT; have hlt := (card_sdiff_lt_of_mem_forbidsRestriction_empty hforb hT).1
  rcases Nat.eq_zero_or_pos k with rfl | hk <;> [omega; rw [dualMissingComplLt_def] at hd]
  simp only [Nat.ne_of_gt hk, ↓reduceIte, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true'] at hd
  obtain ⟨idx, hidx, hdec⟩ := exists_compTupleBits_of_card_sdiff_le (Nat.le_pred_of_lt hlt)
  rcases hd idx hidx with hfalse | hmem
  · rw [isMinimalTransversalBits_eq_true_iff.mpr
      (Finset.mem_transversalDual_iff.mp (hdec ▸ hT))] at hfalse; cases hfalse
  · exact hdec ▸ memEdgeBits_eq_true_iff.mp hmem

private lemma dualMissingComplLt_of_dual {n k : ℕ} {A B : Finset (Finset (Fin n))}
    (hEq : B = A.transversalDual) : dualMissingComplLt k ⟨n, A⟩ ⟨n, B⟩ = true := by
  rw [dualMissingComplLt_def]; split_ifs <;> [rfl; rw [List.all_eq_true]]; intro idx _
  rw [Bool.or_eq_true, Bool.not_eq_true', memEdgeBits_eq_true_iff]
  by_cases hmin : isMinimalTransversalBits ⟨n, A⟩ (compTupleBits n (k - 1) idx) = true
  · exact Or.inr (hEq ▸ Finset.mem_transversalDual_iff.mpr
      (isMinimalTransversalBits_eq_true_iff.mp hmin))
  · exact Or.inl (Bool.eq_false_iff.mpr hmin)

/-- Exact correctness of `isDualPairRestrictionEmpty k` on valid instances with one side in
`forbidsRestriction ⟨k, ∅⟩`. -/
theorem isDualPairRestrictionEmpty_eq_true_iff {k : ℕ} {I : TransHypInstance}
    (hvalid : IsValidTransHyp I)
    (hforb : I.1 ∈ forbidsRestriction ⟨k, ∅⟩ ∨ I.2 ∈ forbidsRestriction ⟨k, ∅⟩) :
    isDualPairRestrictionEmpty k I = true ↔ IsDualPair I := by
  rcases I with ⟨⟨n₁, H⟩, ⟨n₂, G⟩⟩; obtain ⟨hEq, hA, hG⟩ := hvalid
  dsimp only at hEq hA hG hforb; subst hEq; change G ⊆ H.transversalDual at hG
  rw [isDualPair_mk_same_iff, isDualPairRestrictionEmpty_def]
  simp only [Bool.and_eq_true, isSubsetTransversalDualBits_mk_same_iff]
  refine ⟨fun ⟨⟨⟨_, hHG⟩, hd12⟩, hd21⟩ ↦ ?_, fun hDual ↦ ?_⟩
  · rcases hforb with h1 | h2
    · exact Finset.Subset.antisymm hG (subset_of_dualMissingComplLt h1 hd12)
    · have hAG := (Finset.isAntichain_transversalDual H).subset (Finset.coe_subset.mpr hG)
      rw [← Finset.transversalDual_transversalDual_of_isAntichain hAG,
        Finset.Subset.antisymm (subset_of_dualMissingComplLt h2 hd21) hHG]
  · have hDual' : H = G.transversalDual := by
      rw [hDual, Finset.transversalDual_transversalDual_of_isAntichain hA]
    exact ⟨⟨⟨hG, hDual'.le⟩, dualMissingComplLt_of_dual hDual⟩, dualMissingComplLt_of_dual hDual'⟩

/-- **Section 4.2 positive case (`vcdim4.tex:509`):** `Trans-Hyp` on `forbidsRestriction ⟨k, ∅⟩`
belongs to `Computability.InP`. -/
theorem inP_transHyp_forbidsRestriction_empty (k : ℕ) :
    InP (fun x : {I : TransHypInstance //
        IsValidTransHyp I ∧ (I.1 ∈ forbidsRestriction ⟨k, ∅⟩ ∨ I.2 ∈ forbidsRestriction ⟨k, ∅⟩)} ↦
      encodeTransHyp x.1) {x | IsDualPair x.1} :=
  inP_iff.mpr ⟨fun x ↦ isDualPairRestrictionEmpty k x.1,
    fun x ↦ (isDualPairRestrictionEmpty_eq_true_iff x.2.1 x.2.2).symm,
    ((computableInPolyTime_id _).reencode fun _ ↦ rfl : ComputableInPolyTime _
      encodeTransHyp Subtype.val).comp (computableInPolyTime_isDualPairRestrictionEmpty k)⟩

end PositiveRestrictionEmpty

/-! ### Theorem 21 Items 1 & 2: `hatUp` Karp Reductions -/

section HatUpHardness

/-- Fixed positive `Trans-Hyp` instance on `hatUp k ⟨1, {{0}}⟩` when `I.1.2 = ∅`. -/
def yesUp (k : ℕ) : TransHypInstance :=
  (hatUp k ⟨1, {{0}}⟩, ⟨1 + k, ({{0}} : Finset (Finset (Fin 1))).image
    (Finset.map (Fin.castAddEmb k)) ∪ (Finset.univ.image fun r : Fin k ↦ {Fin.natAdd 1 r})⟩)
lemma yesUp_def (k : ℕ) : yesUp k =
    (hatUp k ⟨1, {{0}}⟩, ⟨1 + k, ({{0}} : Finset (Finset (Fin 1))).image
      (Finset.map (Fin.castAddEmb k)) ∪ (Finset.univ.image fun r : Fin k ↦ {Fin.natAdd 1 r})⟩) :=
  by rfl

/-- Fixed negative `Trans-Hyp` instance omitting `{Fin.castAddEmb k 0}` from `(yesUp k).2.2`. -/
def noUp (k : ℕ) : TransHypInstance :=
  (hatUp k ⟨1, {{0}}⟩, ⟨1 + k, Finset.univ.image fun r : Fin k ↦ {Fin.natAdd 1 r}⟩)
lemma noUp_def (k : ℕ) : noUp k =
    (hatUp k ⟨1, {{0}}⟩, ⟨1 + k, Finset.univ.image fun r : Fin k ↦ {Fin.natAdd 1 r}⟩) := by rfl

private lemma yesUp_noUp_props (k : ℕ) :
    IsValidTransHyp (yesUp k) ∧ IsDualPair (yesUp k) ∧
      IsValidTransHyp (noUp k) ∧ ¬ IsDualPair (noUp k) := by
  have hdual : (({{0}} : Finset (Finset (Fin 1))).image (Finset.map (Fin.castAddEmb k)) ∪
      (Finset.univ.image fun r : Fin k ↦ {Fin.natAdd 1 r})) =
      (hatUp k ⟨1, {{0}}⟩).2.transversalDual := by
    rw [transversalDual_hatUp_eq_of_nonempty (I := ⟨1, {{0}}⟩) (Finset.singleton_nonempty _),
      singleton_transversalDual_one]
  have hYesD : IsDualPair (yesUp k) := by rw [yesUp_def, isDualPair_mk_same_iff]; exact hdual
  refine ⟨hYesD.isValidTransHyp_of_isAntichain
    (by rw [yesUp_def]; exact isAntichain_hatUp singleton_antichain_one), hYesD,
    by rw [noUp_def, isValidTransHyp_mk_same_iff, ← hdual]; exact
      ⟨isAntichain_hatUp singleton_antichain_one, Finset.subset_union_right⟩, ?_⟩
  rw [noUp_def, isDualPair_mk_same_iff, ← hdual]; intro hEq
  have hmem : ({0} : Finset (Fin 1)).map (Fin.castAddEmb k) ∈ _ := hEq ▸ Finset.mem_union_left _
    (Finset.mem_image_of_mem _ (Finset.mem_singleton_self ({0} : Finset (Fin 1))))
  obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hmem
  exact fin_castAdd_ne_natAdd (0 : Fin 1) r (Finset.mem_singleton.mp
    (hr ▸ Finset.mem_map_of_mem _ (Finset.mem_singleton_self _)))

/-- Polynomial-time Karp reduction from general `Trans-Hyp` to `hatUp k`-transformed instances. -/
def reduceUpForbids (k : ℕ) (I : TransHypInstance) : TransHypInstance :=
  if #I.1.2 = 0 then if #I.2.2 == 1 then yesUp k else noUp k
  else let n₁ := I.1.1; let n₂ := I.2.1; let m₁ := #I.1.2; let m₂ := #I.2.2; let n_up := n₁ + k
    let rawH := (List.range m₁).flatMap fun j ↦
      (List.range n_up).map fun v ↦ if v < n₁ then hyperedgeBit I.1 j v else true
    let rawG := (List.range (m₂ + k)).flatMap fun j ↦ (List.range n_up).map fun v ↦
      if j < m₂ then decide (v < n₁) && decide (v < n₂) && hyperedgeBit I.2 j v
      else decide (v = n₁ + (j - m₂))
    (finHypergraphOfRawBits n_up m₁ rawH, finHypergraphOfRawBits n_up (m₂ + k) rawG)
lemma reduceUpForbids_def (k : ℕ) (I : TransHypInstance) : reduceUpForbids k I =
    if #I.1.2 = 0 then if #I.2.2 == 1 then yesUp k else noUp k
    else let n₁ := I.1.1; let n₂ := I.2.1; let m₁ := #I.1.2; let m₂ := #I.2.2; let n_up := n₁ + k
      let rawH := (List.range m₁).flatMap fun j ↦
        (List.range n_up).map fun v ↦ if v < n₁ then hyperedgeBit I.1 j v else true
      let rawG := (List.range (m₂ + k)).flatMap fun j ↦ (List.range n_up).map fun v ↦
        if j < m₂ then decide (v < n₁) && decide (v < n₂) && hyperedgeBit I.2 j v
        else decide (v = n₁ + (j - m₂))
      (finHypergraphOfRawBits n_up m₁ rawH, finHypergraphOfRawBits n_up (m₂ + k) rawG) := by rfl

/-- Polynomial-time computability of `reduceUpForbids k` on `TransHypInstance`. -/
theorem computableInPolyTime_reduceUpForbids (k : ℕ) :
    ComputableInPolyTime encodeTransHyp encodeTransHyp (reduceUpForbids k) := by
  let enc := encodeTransHyp; let encJ := encodeProdList enc unaryUnit
  let encV := encodeProdList encJ unaryUnit
  have hJE : ComputableInPolyTime encJ enc Prod.fst := pfst
  have hVJ : ComputableInPolyTime encV encJ Prod.fst := pfst
  have hn₁ := computableInPolyTime_fst_transHyp.comp
    computableInPolyTime_numVertices_finHypergraph
  have hn₂ := computableInPolyTime_snd_transHyp.comp
    computableInPolyTime_numVertices_finHypergraph
  have hm₁ := computableInPolyTime_fst_transHyp.comp computableInPolyTime_numEdges_finHypergraph
  have hm₂ := computableInPolyTime_snd_transHyp.comp computableInPolyTime_numEdges_finHypergraph
  have hup := padd hn₁ (pconst k); have hm₂k := padd hm₂ (pconst k)
  have hn₁V := (hVJ.comp hJE).comp hn₁
  have hbitH := (((hVJ.comp hJE).comp computableInPolyTime_fst_transHyp).prodMk
    (hVJ.comp psnd)).prodMk psnd |>.comp phyperedgeBit
  have hH_up := ((hup.prodMk hm₁).prodMk (hm₁.build_flatMap_bool ((hJE.comp hup).build_bool_list
    (ComputableInPolyTime.ite (plt psnd hn₁V) hbitH (pconst true))))).comp
    computableInPolyTime_finHypergraphOfRawBits
  have hbitG := (((hVJ.comp hJE).comp computableInPolyTime_snd_transHyp).prodMk
    (hVJ.comp psnd)).prodMk psnd |>.comp phyperedgeBit
  have hcolG := ComputableInPolyTime.ite (plt (hVJ.comp psnd) ((hVJ.comp hJE).comp hm₂))
    (((plt psnd hn₁V).and (plt psnd ((hVJ.comp hJE).comp hn₂))).and hbitG)
    (peq psnd (padd hn₁V (psub (hVJ.comp psnd) ((hVJ.comp hJE).comp hm₂))))
  have hG_up := ((hup.prodMk hm₂k).prodMk
    (hm₂k.build_flatMap_bool ((hJE.comp hup).build_bool_list hcolG))).comp
    computableInPolyTime_finHypergraphOfRawBits
  exact (comp_empty_branch (yesUp k) (noUp k) (hH_up.prodMk hG_up)).of_eq fun I ↦ by
    rw [reduceUpForbids_def]; simp only [Function.comp_apply, decide_eq_true_eq]

private lemma rawH_hatUp_eq {k n : ℕ} (H : Finset (Finset (Fin n))) :
    finHypergraphOfRawBits (n + k) #H ((List.range #H).flatMap fun j ↦
      (List.range (n + k)).map fun v ↦ if v < n then hyperedgeBit ⟨n, H⟩ j v else true) =
      hatUp k ⟨n, H⟩ := by
  refine finHypergraphOfRawBits_eq_mk fun E ↦ ?_; change _ ↔ E ∈ hatUpEdges k ⟨n, H⟩
  rw [mem_finHypergraphOfRawBits_of_rows (fun _ ↦ by simp), mem_hatUpEdges_iff]
  exact exists_lt_iff_exists_mem fun j hj ↦ by simpa using decode_castAdd_bit H hj true

private lemma reduceUpForbids_fst_eq_hatUp (k : ℕ) (I : TransHypInstance) :
    ∃ H₀ : FinHypergraph, (reduceUpForbids k I).1 = hatUp k H₀ := by
  rcases I with ⟨⟨n, H⟩, ⟨n₂, G⟩⟩; rcases H.eq_empty_or_nonempty with rfl | hH
  · rw [reduceUpForbids_def]; simp only [Finset.card_empty, ↓reduceIte]
    split_ifs <;> [exact ⟨⟨1, {{0}}⟩, by rw [yesUp_def]⟩; exact ⟨⟨1, {{0}}⟩, by rw [noUp_def]⟩]
  · rw [reduceUpForbids_def, ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.card_ne_zero.mpr hH)]
    exact ⟨⟨n, H⟩, rawH_hatUp_eq H⟩

private lemma reduceUpForbids_eq_of_nonempty {k n : ℕ} {H G : Finset (Finset (Fin n))}
    (hH : H.Nonempty) : reduceUpForbids k (⟨n, H⟩, ⟨n, G⟩) = (hatUp k ⟨n, H⟩, ⟨n + k,
      (G.image (Finset.map (Fin.castAddEmb k))) ∪
        (Finset.univ.image fun r : Fin k ↦ {Fin.natAdd n r})⟩) := by
  rw [reduceUpForbids_def, ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.card_ne_zero.mpr hH)]
  refine Prod.ext (rawH_hatUp_eq H) (finHypergraphOfRawBits_eq_mk fun T ↦ ?_)
  let rowG : ℕ → List Bool := fun j ↦ (List.range (n + k)).map fun v ↦
    if j < #G then decide (v < n) && decide (v < n) && hyperedgeBit ⟨n, G⟩ j v
    else decide (v = n + (j - #G))
  have hdecG : ∀ (j : ℕ) (hj : j < #G), decodeFinsetBits (n + k) (rowG j) =
      ((sortedHyperedges G)[j]'(by rw [length_sortedHyperedges]; exact hj)).map
        (Fin.castAddEmb k) := fun j hj ↦ by
    have hrw : rowG j = (List.range (n + k)).map
        (fun v ↦ if v < n then hyperedgeBit ⟨n, G⟩ j v else false) :=
      List.map_congr_left fun v _ ↦ by by_cases hv : v < n <;> simp [hj, hv]
    rw [hrw]; simpa using decode_castAdd_bit (k := k) G hj false
  have hdecR : ∀ r : Fin k,
      decodeFinsetBits (n + k) (rowG (#G + r.1)) = {Fin.natAdd n r} := fun r ↦ by
    ext z; rw [mem_decodeFinsetBits_range_map, Finset.mem_singleton]
    refine Fin.addCases (fun i ↦ ?_) (fun r' ↦ ?_) z <;>
      simp [show ¬ (#G + r.1 < #G) by omega, Fin.ext_iff]
  rw [mem_finHypergraphOfRawBits_of_rows (fun _ ↦ by simp), Finset.mem_union,
    Finset.mem_image, ← exists_lt_iff_exists_mem hdecG, Finset.mem_image]
  refine ⟨fun ⟨j, hj, hEq⟩ ↦ ?_, ?_⟩
  · subst hEq; dsimp only at hj; by_cases hjG : j < #G
    · exact Or.inl ⟨j, hjG, rfl⟩
    · refine Or.inr ⟨⟨j - #G, by omega⟩, Finset.mem_univ _, ?_⟩
      have hr := (hdecR ⟨j - #G, by omega⟩).symm; rwa [show #G + (j - #G) = j by omega] at hr
  · rintro (⟨j, hj, rfl⟩ | ⟨r, _, rfl⟩) <;>
      [exact ⟨j, by dsimp only; omega, rfl⟩; exact ⟨#G + r.1, by dsimp only; omega, hdecR r⟩]

/-- `reduceUpForbids k` preserves `IsValidTransHyp`. -/
theorem isValidTransHyp_reduceUpForbids {k : ℕ} {I : TransHypInstance}
    (hvalid : IsValidTransHyp I) : IsValidTransHyp (reduceUpForbids k I) := by
  rcases I with ⟨⟨n₁, H⟩, ⟨n₂, G⟩⟩; obtain ⟨hEq, hA, hG⟩ := hvalid
  dsimp only at hEq hA hG; subst hEq; change G ⊆ _ at hG
  rcases H.eq_empty_or_nonempty with rfl | hHne
  · rw [reduceUpForbids_def]; simp only [Finset.card_empty, ↓reduceIte]
    exact (empty_branch_valid_dual (yesUp_noUp_props k) hG).1
  · rw [reduceUpForbids_eq_of_nonempty hHne, isValidTransHyp_mk_same_iff,
      transversalDual_hatUp_eq_of_nonempty hHne]
    exact ⟨isAntichain_hatUp hA, Finset.union_subset_union_left (Finset.image_subset_image hG)⟩

/-- Exact duality preservation for `reduceUpForbids k` on valid `Trans-Hyp` instances. -/
theorem isDualPair_reduceUpForbids_iff {k : ℕ} {I : TransHypInstance}
    (hvalid : IsValidTransHyp I) : IsDualPair (reduceUpForbids k I) ↔ IsDualPair I := by
  rcases I with ⟨⟨n₁, H⟩, ⟨n₂, G⟩⟩; obtain ⟨hEq, hA, hG⟩ := hvalid
  dsimp only at hEq hA hG; subst hEq; change G ⊆ _ at hG
  rcases H.eq_empty_or_nonempty with rfl | hHne
  · rw [reduceUpForbids_def]; simp only [Finset.card_empty, ↓reduceIte]
    exact (empty_branch_valid_dual (yesUp_noUp_props k) hG).2
  · rw [reduceUpForbids_eq_of_nonempty hHne, isDualPair_mk_same_iff, isDualPair_mk_same_iff,
      transversalDual_hatUp_eq_of_nonempty hHne]
    refine ⟨fun hEq ↦ Finset.Subset.antisymm hG fun T hT ↦ ?_, fun hEq ↦ by rw [hEq]⟩
    have hmem : T.map (Fin.castAddEmb k) ∈ (G.image (Finset.map (Fin.castAddEmb k))) ∪
        (Finset.univ.image fun r : Fin k ↦ {Fin.natAdd n₁ r}) :=
      hEq ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hT)
    rcases Finset.mem_union.mp hmem with h1 | h2
    · obtain ⟨T₀, hT₀, hTeq⟩ := Finset.mem_image.mp h1
      exact (Finset.map_injective (Fin.castAddEmb k) hTeq) ▸ hT₀
    · obtain ⟨r, _, hr⟩ := Finset.mem_image.mp h2
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp (hr ▸ Finset.mem_singleton_self _)
      exact False.elim (fin_castAdd_ne_natAdd i r hi)

/-- `(reduceUpForbids (F.1 + 1) I).1` forbids `F` as an edge-induced subhypergraph. -/
theorem reduceUpForbids_mem_forbidsEdgeInduced {F : FinHypergraph} (hF : 1 ≤ F.1 ∨ F.2.Nonempty)
    (I : TransHypInstance) : (reduceUpForbids (F.1 + 1) I).1 ∈ forbidsEdgeInduced F := by
  obtain ⟨_, hEq⟩ := reduceUpForbids_fst_eq_hatUp (F.1 + 1) I
  rw [hEq]; exact hatUp_mem_forbidsEdgeInduced hF

/-- `(reduceUpForbids (F.1 + 1) I).1` forbids `F` as a restriction when `F.2.Nonempty`. -/
theorem reduceUpForbids_mem_forbidsRestriction {F : FinHypergraph} (hF : F.2.Nonempty)
    (I : TransHypInstance) : (reduceUpForbids (F.1 + 1) I).1 ∈ forbidsRestriction F := by
  obtain ⟨_, hEq⟩ := reduceUpForbids_fst_eq_hatUp (F.1 + 1) I
  rw [hEq]; exact hatUp_mem_forbidsRestriction hF

/-- **Theorem 21 item 1 (one-sided Karp reduction)** into `forbidsEdgeInduced F`. -/
theorem polyTimeManyOneReducible_transHyp_forbidsEdgeInduced_fst {F : FinHypergraph}
    (hF : 1 ≤ F.1 ∨ F.2.Nonempty) : PolyTimeManyOneReducible
      (fun x : {I : TransHypInstance // IsValidTransHyp I} ↦ encodeTransHyp x.1)
      (fun y : {J : TransHypInstance // IsValidTransHyp J ∧ J.1 ∈ forbidsEdgeInduced F} ↦
        encodeTransHyp y.1) {x | IsDualPair x.1} {y | IsDualPair y.1} :=
  (karp_transHyp_subtype (computableInPolyTime_reduceUpForbids (F.1 + 1))
    isValidTransHyp_reduceUpForbids (reduceUpForbids_mem_forbidsEdgeInduced hF)
    isDualPair_reduceUpForbids_iff).1

/-- **Theorem 21 item 1 (symmetric Karp reduction)** into `forbidsEdgeInduced F`. -/
theorem polyTimeManyOneReducible_transHyp_forbidsEdgeInduced {F : FinHypergraph}
    (hF : 1 ≤ F.1 ∨ F.2.Nonempty) : PolyTimeManyOneReducible
      (fun x : {I : TransHypInstance // IsValidTransHyp I} ↦ encodeTransHyp x.1)
      (fun y : {J : TransHypInstance // IsValidTransHyp J ∧
          (J.1 ∈ forbidsEdgeInduced F ∨ J.2 ∈ forbidsEdgeInduced F)} ↦ encodeTransHyp y.1)
      {x | IsDualPair x.1} {y | IsDualPair y.1} :=
  (karp_transHyp_subtype (computableInPolyTime_reduceUpForbids (F.1 + 1))
    isValidTransHyp_reduceUpForbids (reduceUpForbids_mem_forbidsEdgeInduced hF)
    isDualPair_reduceUpForbids_iff).2

/-- **Theorem 21 item 1 (one-sided `InP` transfer)** for `forbidsEdgeInduced F`. -/
theorem inP_transHyp_of_inP_forbidsEdgeInduced_fst {F : FinHypergraph} (hF : 1 ≤ F.1 ∨ F.2.Nonempty)
    (hInP : InP (fun y : {J : TransHypInstance //
        IsValidTransHyp J ∧ J.1 ∈ forbidsEdgeInduced F} ↦ encodeTransHyp y.1)
      {y | IsDualPair y.1}) :
    InP (fun x : {I : TransHypInstance // IsValidTransHyp I} ↦ encodeTransHyp x.1)
      {x | IsDualPair x.1} :=
  hInP.of_manyOneReducible (polyTimeManyOneReducible_transHyp_forbidsEdgeInduced_fst hF)

/-- **Theorem 21 item 1 (symmetric `InP` transfer)** for `forbidsEdgeInduced F`. -/
theorem inP_transHyp_of_inP_forbidsEdgeInduced {F : FinHypergraph} (hF : 1 ≤ F.1 ∨ F.2.Nonempty)
    (hInP : InP (fun y : {J : TransHypInstance // IsValidTransHyp J ∧
        (J.1 ∈ forbidsEdgeInduced F ∨ J.2 ∈ forbidsEdgeInduced F)} ↦ encodeTransHyp y.1)
      {y | IsDualPair y.1}) :
    InP (fun x : {I : TransHypInstance // IsValidTransHyp I} ↦ encodeTransHyp x.1)
      {x | IsDualPair x.1} :=
  hInP.of_manyOneReducible (polyTimeManyOneReducible_transHyp_forbidsEdgeInduced hF)

/-- **Theorem 21 item 2 (one-sided Karp reduction)** into `forbidsRestriction F`. -/
theorem polyTimeManyOneReducible_transHyp_forbidsRestriction_fst {F : FinHypergraph}
    (hF : F.2.Nonempty) : PolyTimeManyOneReducible
      (fun x : {I : TransHypInstance // IsValidTransHyp I} ↦ encodeTransHyp x.1)
      (fun y : {J : TransHypInstance // IsValidTransHyp J ∧ J.1 ∈ forbidsRestriction F} ↦
        encodeTransHyp y.1) {x | IsDualPair x.1} {y | IsDualPair y.1} :=
  (karp_transHyp_subtype (computableInPolyTime_reduceUpForbids (F.1 + 1))
    isValidTransHyp_reduceUpForbids (reduceUpForbids_mem_forbidsRestriction hF)
    isDualPair_reduceUpForbids_iff).1

/-- **Theorem 21 item 2 (symmetric Karp reduction)** into `forbidsRestriction F`. -/
theorem polyTimeManyOneReducible_transHyp_forbidsRestriction {F : FinHypergraph}
    (hF : F.2.Nonempty) : PolyTimeManyOneReducible
      (fun x : {I : TransHypInstance // IsValidTransHyp I} ↦ encodeTransHyp x.1)
      (fun y : {J : TransHypInstance // IsValidTransHyp J ∧
          (J.1 ∈ forbidsRestriction F ∨ J.2 ∈ forbidsRestriction F)} ↦ encodeTransHyp y.1)
      {x | IsDualPair x.1} {y | IsDualPair y.1} :=
  (karp_transHyp_subtype (computableInPolyTime_reduceUpForbids (F.1 + 1))
    isValidTransHyp_reduceUpForbids (reduceUpForbids_mem_forbidsRestriction hF)
    isDualPair_reduceUpForbids_iff).2

/-- **Theorem 21 item 2 (one-sided `InP` transfer)** for `forbidsRestriction F`. -/
theorem inP_transHyp_of_inP_forbidsRestriction_fst {F : FinHypergraph} (hF : F.2.Nonempty)
    (hInP : InP (fun y : {J : TransHypInstance //
        IsValidTransHyp J ∧ J.1 ∈ forbidsRestriction F} ↦ encodeTransHyp y.1)
      {y | IsDualPair y.1}) :
    InP (fun x : {I : TransHypInstance // IsValidTransHyp I} ↦ encodeTransHyp x.1)
      {x | IsDualPair x.1} :=
  hInP.of_manyOneReducible (polyTimeManyOneReducible_transHyp_forbidsRestriction_fst hF)

/-- **Theorem 21 item 2 (symmetric `InP` transfer)** for `forbidsRestriction F`. -/
theorem inP_transHyp_of_inP_forbidsRestriction {F : FinHypergraph} (hF : F.2.Nonempty)
    (hInP : InP (fun y : {J : TransHypInstance // IsValidTransHyp J ∧
        (J.1 ∈ forbidsRestriction F ∨ J.2 ∈ forbidsRestriction F)} ↦ encodeTransHyp y.1)
      {y | IsDualPair y.1}) :
    InP (fun x : {I : TransHypInstance // IsValidTransHyp I} ↦ encodeTransHyp x.1)
      {x | IsDualPair x.1} :=
  hInP.of_manyOneReducible (polyTimeManyOneReducible_transHyp_forbidsRestriction hF)

/-- Boundary witness: `forbidsEdgeInduced ⟨0, ∅⟩` gives an empty `Trans-Hyp` subtype. -/
theorem forbidsEdgeInduced_empty_zero_subtype_empty :
    IsEmpty {I : TransHypInstance // IsValidTransHyp I ∧
      (I.1 ∈ forbidsEdgeInduced ⟨0, ∅⟩ ∨ I.2 ∈ forbidsEdgeInduced ⟨0, ∅⟩)} :=
  ⟨fun ⟨_, _, hmem⟩ ↦ by
    rcases hmem with h | h <;> rw [forbidsEdgeInduced_empty_zero_eq_empty] at h <;> exact h⟩

end HatUpHardness

/-! ### Theorem 21 Item 3: `hatDownEq ℓ (hatUp m _)` Karp Reduction -/

section InducedSubHardness

/-- When `ℓ + 1 ≤ m` and `H.2.Nonempty`, `hatDownEq ℓ (hatUp m H)` recovers all minimal
transversals of `H` without missing large transversals. -/
theorem transversalDual_hatDownEq_hatUp_recover_all {ℓ m : ℕ} {H : FinHypergraph}
    (hH : H.2.Nonempty) (hlm : ℓ + 1 ≤ m) : H.2.transversalDual =
        (((hatDownEq ℓ (hatUp m H)).2.transversalDual.filter fun U ↦
            Fin.last (H.1 + m) ∈ U ∧ ∀ r : Fin m, Fin.castSuccEmb (Fin.natAdd H.1 r) ∉ U).image
          fun U ↦ Finset.univ.filter fun i : Fin H.1 ↦
            Fin.castSuccEmb (Fin.castAddEmb m i) ∈ U) ∧
      (∀ T : Finset (Fin H.1),
        insert (Fin.last (H.1 + m)) ((T.map (Fin.castAddEmb m)).map Fin.castSuccEmb) ∈
            (hatDownEq ℓ (hatUp m H)).2.transversalDual ↔ T ∈ H.2.transversalDual) := by
  have hsmall := transversalDual_hatDownEq_hatUp_small_eq (ℓ := ℓ) (m := m) hH (by omega)
  have hlt : ∀ T : Finset (Fin H.1), #T + ℓ < H.1 + m + 1 := fun T ↦ by
    have hT : #T ≤ H.1 := by simpa using Finset.card_le_univ T
    omega
  exact ⟨(Finset.filter_true_of_mem fun T (_ : T ∈ H.2.transversalDual) ↦ hlt T).symm.trans
      hsmall.1, fun T ↦ (hsmall.2.1 T).trans (and_iff_left (hlt T))⟩

/-- Fixed positive `Trans-Hyp` instance on `hatDownEq ℓ (hatUp (max (ℓ + 1) F.1) ⟨1, {{0}}⟩)`. -/
noncomputable def yesInduced (F : FinHypergraph) (ℓ : ℕ) : TransHypInstance :=
  let baseH := hatDownEq ℓ (hatUp (max (ℓ + 1) F.1) ⟨1, {{0}}⟩)
  (baseH, ⟨baseH.1, baseH.2.transversalDual⟩)
lemma yesInduced_def (F : FinHypergraph) (ℓ : ℕ) : yesInduced F ℓ =
    let baseH := hatDownEq ℓ (hatUp (max (ℓ + 1) F.1) ⟨1, {{0}}⟩)
    (baseH, ⟨baseH.1, baseH.2.transversalDual⟩) := by rfl

/-- Fixed negative `Trans-Hyp` instance pairing `baseH` with `⟨baseH.1, ∅⟩`. -/
def noInduced (F : FinHypergraph) (ℓ : ℕ) : TransHypInstance :=
  let baseH := hatDownEq ℓ (hatUp (max (ℓ + 1) F.1) ⟨1, {{0}}⟩)
  (baseH, ⟨baseH.1, ∅⟩)
lemma noInduced_def (F : FinHypergraph) (ℓ : ℕ) : noInduced F ℓ =
    let baseH := hatDownEq ℓ (hatUp (max (ℓ + 1) F.1) ⟨1, {{0}}⟩)
    (baseH, ⟨baseH.1, ∅⟩) := by rfl

private lemma yesInduced_noInduced_props (F : FinHypergraph) (ℓ : ℕ) :
    IsValidTransHyp (yesInduced F ℓ) ∧ IsDualPair (yesInduced F ℓ) ∧
      IsValidTransHyp (noInduced F ℓ) ∧ ¬ IsDualPair (noInduced F ℓ) := by
  let m := max (ℓ + 1) F.1; let baseH := hatDownEq ℓ (hatUp m ⟨1, {{0}}⟩)
  have hAnti : IsAntichain (· ⊆ ·) (baseH.2 : Set (Finset (Fin baseH.1))) :=
    isAntichain_hatDownEq_hatUp singleton_antichain_one (le_max_left _ _)
  have hDual : IsDualPair (yesInduced F ℓ) := by rw [yesInduced_def, isDualPair_mk_same_iff]
  refine ⟨hDual.isValidTransHyp_of_isAntichain hAnti, hDual,
    by rw [noInduced_def, isValidTransHyp_mk_same_iff]; exact ⟨hAnti, Finset.empty_subset _⟩, ?_⟩
  rw [noInduced_def, isDualPair_mk_same_iff]; intro hEq
  have hrec := (transversalDual_hatDownEq_hatUp_recover_all (ℓ := ℓ) (m := m)
    (H := ⟨1, {{0}}⟩) (Finset.singleton_nonempty _) (le_max_left _ _)).2 {0}
  have h0 : ({0} : Finset (Fin 1)) ∈ ({{0}} : Finset (Finset (Fin 1))).transversalDual := by
    rw [singleton_transversalDual_one]; exact Finset.mem_singleton_self _
  exact Finset.notMem_empty _ (hEq ▸ hrec.mpr h0)

/-- Raw-bits construction of `hatDownEq ℓ (hatUp m H)` when `H.2.Nonempty`. -/
def inducedSubH (m ℓ : ℕ) (H : FinHypergraph) : FinHypergraph :=
  let n_up := H.1 + m; let rawM := #H.2 + n_up ^ ℓ
  let edgeRow := fun j ↦ (List.range (n_up + 1)).map fun v ↦
    if v < H.1 then hyperedgeBit H j v else decide (v < n_up)
  finHypergraphOfRawBits (n_up + 1) rawM <| (List.range rawM).flatMap fun j ↦
    if j < #H.2 then edgeRow j
    else if isStrictTuple n_up ℓ (j - #H.2) then
      (List.range (n_up + 1)).map fun v ↦ inTupleSet (ℓ + 1) n_up (j - #H.2) v
    else edgeRow 0
lemma inducedSubH_def (m ℓ : ℕ) (H : FinHypergraph) : inducedSubH m ℓ H =
    let n_up := H.1 + m; let rawM := #H.2 + n_up ^ ℓ
    let edgeRow := fun j ↦ (List.range (n_up + 1)).map fun v ↦
      if v < H.1 then hyperedgeBit H j v else decide (v < n_up)
    finHypergraphOfRawBits (n_up + 1) rawM <| (List.range rawM).flatMap fun j ↦
      if j < #H.2 then edgeRow j
      else if isStrictTuple n_up ℓ (j - #H.2) then
        (List.range (n_up + 1)).map fun v ↦ inTupleSet (ℓ + 1) n_up (j - #H.2) v
      else edgeRow 0 := by rfl

/-- Raw-bits construction of the dual partner hypergraph for `inducedSubH m ℓ I.1`. -/
def inducedSubG (m ℓ : ℕ) (I : TransHypInstance) (H'' : FinHypergraph) : FinHypergraph :=
  let n_up := I.1.1 + m; let m₂ := #I.2.2; let rawM := m₂ + m + (n_up + 1) ^ (ℓ - 1)
  finHypergraphOfRawBits (n_up + 1) rawM <| (List.range rawM).flatMap fun j ↦
    if j < m₂ then (List.range (n_up + 1)).map fun v ↦
      decide (v = n_up) || (decide (v < I.1.1) && decide (v < I.2.1) && hyperedgeBit I.2 j v)
    else if j < m₂ + m then (List.range (n_up + 1)).map fun v ↦
      decide (v = n_up) || decide (v = I.1.1 + (j - m₂))
    else let cand := compTupleBits n_up (ℓ - 1) (j - (m₂ + m)) ++ [false]
      if isMinimalTransversalBits H'' cand then cand
      else (List.range (n_up + 1)).map fun v ↦ decide (v = n_up) || decide (v = I.1.1)
lemma inducedSubG_def (m ℓ : ℕ) (I : TransHypInstance) (H'' : FinHypergraph) :
    inducedSubG m ℓ I H'' =
      let n_up := I.1.1 + m; let m₂ := #I.2.2; let rawM := m₂ + m + (n_up + 1) ^ (ℓ - 1)
      finHypergraphOfRawBits (n_up + 1) rawM <| (List.range rawM).flatMap fun j ↦
        if j < m₂ then (List.range (n_up + 1)).map fun v ↦
          decide (v = n_up) || (decide (v < I.1.1) && decide (v < I.2.1) && hyperedgeBit I.2 j v)
        else if j < m₂ + m then (List.range (n_up + 1)).map fun v ↦
          decide (v = n_up) || decide (v = I.1.1 + (j - m₂))
        else let cand := compTupleBits n_up (ℓ - 1) (j - (m₂ + m)) ++ [false]
          if isMinimalTransversalBits H'' cand then cand
          else (List.range (n_up + 1)).map fun v ↦ decide (v = n_up) || decide (v = I.1.1) :=
  by rfl

/-- Polynomial-time Karp reduction from general `Trans-Hyp` into `forbidsInducedSub F`. -/
noncomputable def reduceInducedSubForbids (F : FinHypergraph) (ℓ : ℕ) (I : TransHypInstance) :
    TransHypInstance :=
  if #I.1.2 = 0 then if #I.2.2 == 1 then yesInduced F ℓ else noInduced F ℓ
  else let m := max (ℓ + 1) F.1; let H'' := inducedSubH m ℓ I.1; (H'', inducedSubG m ℓ I H'')
lemma reduceInducedSubForbids_def (F : FinHypergraph) (ℓ : ℕ) (I : TransHypInstance) :
    reduceInducedSubForbids F ℓ I =
      if #I.1.2 = 0 then if #I.2.2 == 1 then yesInduced F ℓ else noInduced F ℓ
      else let m := max (ℓ + 1) F.1; let H'' := inducedSubH m ℓ I.1
        (H'', inducedSubG m ℓ I H'') := by rfl

private lemma computableInPolyTime_inducedSubH (m ℓ : ℕ) :
    ComputableInPolyTime encodeFinHypergraph encodeFinHypergraph (inducedSubH m ℓ) := by
  let enc := encodeFinHypergraph; let encJ := encodeProdList enc unaryUnit
  let encV := encodeProdList encJ unaryUnit
  have hJE : ComputableInPolyTime encJ enc Prod.fst := pfst
  have hVJ : ComputableInPolyTime encV encJ Prod.fst := pfst
  have hn := computableInPolyTime_numVertices_finHypergraph
  have hm := computableInPolyTime_numEdges_finHypergraph
  have hnUp := padd hn (pconst m); have hnUp1 := padd hnUp (pconst 1)
  have hrawM := padd hm (hnUp.comp (computableInPolyTime_pow_const ℓ))
  have hnV := (hVJ.comp hJE).comp hn; have hnUpV := (hVJ.comp hJE).comp hnUp
  have hbitJ := (((hVJ.comp hJE).prodMk (hVJ.comp psnd)).prodMk psnd).comp phyperedgeBit
  have hbit0 := (((hVJ.comp hJE).prodMk (pconst 0)).prodMk psnd).comp phyperedgeBit
  have hidxJ := psub psnd (hJE.comp hm)
  have hrow := ComputableInPolyTime.ite (plt psnd (hJE.comp hm))
    ((hJE.comp hnUp1).build_bool_list (ComputableInPolyTime.ite (plt psnd hnV)
      hbitJ (plt psnd hnUpV)))
    (ComputableInPolyTime.ite ((((hJE.comp hnUp).prodMk (pconst ℓ)).prodMk hidxJ).comp
      computableInPolyTime_isStrictTuple)
      ((hJE.comp hnUp1).build_bool_list (((((pconst (ℓ + 1)).prodMk hnUpV).prodMk
        (hVJ.comp hidxJ)).prodMk psnd).comp computableInPolyTime_inTupleSet))
      ((hJE.comp hnUp1).build_bool_list (ComputableInPolyTime.ite (plt psnd hnV)
        hbit0 (plt psnd hnUpV))))
  exact ((hnUp1.prodMk hrawM).prodMk (hrawM.build_flatMap_bool hrow)).comp
    computableInPolyTime_finHypergraphOfRawBits |>.of_eq fun _ ↦ by
    rw [inducedSubH_def]; simp only [Function.comp_apply, decide_eq_true_eq]

private lemma computableInPolyTime_inducedSubG (m ℓ : ℕ) :
    ComputableInPolyTime (encodeProdList encodeTransHyp encodeFinHypergraph) encodeFinHypergraph
      (fun p ↦ inducedSubG m ℓ p.1 p.2) := by
  let enc := encodeProdList encodeTransHyp encodeFinHypergraph
  let encJ := encodeProdList enc unaryUnit; let encV := encodeProdList encJ unaryUnit
  have hI : ComputableInPolyTime enc encodeTransHyp Prod.fst := pfst
  have hJE : ComputableInPolyTime encJ enc Prod.fst := pfst
  have hVJ : ComputableInPolyTime encV encJ Prod.fst := pfst
  have hn₁ := hI.comp (computableInPolyTime_fst_transHyp.comp
    computableInPolyTime_numVertices_finHypergraph)
  have hn₂ := hI.comp (computableInPolyTime_snd_transHyp.comp
    computableInPolyTime_numVertices_finHypergraph)
  have hm₂ := hI.comp (computableInPolyTime_snd_transHyp.comp
    computableInPolyTime_numEdges_finHypergraph)
  have hnUp := padd hn₁ (pconst m); have hnUp1 := padd hnUp (pconst 1)
  have hrawM := padd (padd hm₂ (pconst m)) (hnUp1.comp (computableInPolyTime_pow_const (ℓ - 1)))
  have hbitG := ((((hVJ.comp hJE).comp (hI.comp computableInPolyTime_snd_transHyp)).prodMk
    (hVJ.comp psnd)).prodMk psnd).comp phyperedgeBit
  have hn₁V := (hVJ.comp hJE).comp hn₁; have hnUpV := (hVJ.comp hJE).comp hnUp
  have hcand := (((((hJE.comp hnUp).prodMk (pconst (ℓ - 1))).prodMk
    (psub psnd (hJE.comp (padd hm₂ (pconst m))))).comp
    computableInPolyTime_compTupleBits).prodMk (pconst [false])).comp
    computableInPolyTime_list_append
  have hrow := ComputableInPolyTime.ite (plt psnd (hJE.comp hm₂))
    ((hJE.comp hnUp1).build_bool_list ((peq psnd hnUpV).or
      (((plt psnd hn₁V).and (plt psnd ((hVJ.comp hJE).comp hn₂))).and hbitG)))
    (ComputableInPolyTime.ite (plt psnd (hJE.comp (padd hm₂ (pconst m))))
      ((hJE.comp hnUp1).build_bool_list ((peq psnd hnUpV).or
        (peq psnd (padd hn₁V (psub (hVJ.comp psnd) ((hVJ.comp hJE).comp hm₂))))))
      (ComputableInPolyTime.ite (((hJE.comp psnd).prodMk hcand).comp
        computableInPolyTime_isMinimalTransversalBits)
        hcand ((hJE.comp hnUp1).build_bool_list ((peq psnd hnUpV).or (peq psnd hn₁V)))))
  exact ((hnUp1.prodMk hrawM).prodMk (hrawM.build_flatMap_bool hrow)).comp
    computableInPolyTime_finHypergraphOfRawBits |>.of_eq fun _ ↦ by
    rw [inducedSubG_def]; simp only [Function.comp_apply, decide_eq_true_eq]

/-- Polynomial-time computability of `reduceInducedSubForbids F ℓ` on `TransHypInstance`. -/
theorem computableInPolyTime_reduceInducedSubForbids (F : FinHypergraph) (ℓ : ℕ) :
    ComputableInPolyTime encodeTransHyp encodeTransHyp (reduceInducedSubForbids F ℓ) := by
  let m := max (ℓ + 1) F.1
  have hH'' := computableInPolyTime_fst_transHyp.comp (computableInPolyTime_inducedSubH m ℓ)
  have hG'' := ((computableInPolyTime_id encodeTransHyp).prodMk hH'').comp
    (computableInPolyTime_inducedSubG m ℓ)
  exact (comp_empty_branch (yesInduced F ℓ) (noInduced F ℓ) (hH''.prodMk hG'')).of_eq fun I ↦ by
    rw [reduceInducedSubForbids_def]; simp only [Function.comp_apply, id_eq]; rfl

private lemma inducedSubH_eq_hatDownEq_hatUp {m ℓ : ℕ} {H : FinHypergraph} (hH : H.2.Nonempty) :
    inducedSubH m ℓ H = hatDownEq ℓ (hatUp m H) := by
  rcases H with ⟨n, H⟩; rw [inducedSubH_def]; dsimp only
  let edgeRow : ℕ → List Bool := fun j ↦ (List.range (n + m + 1)).map fun v ↦
    if v < n then hyperedgeBit ⟨n, H⟩ j v else decide (v < n + m)
  have hdecEdge : ∀ (j : ℕ) (hj : j < #H), decodeFinsetBits (n + m + 1) (edgeRow j) =
      (((sortedHyperedges H)[j]'(by rw [length_sortedHyperedges]; exact hj)).map
        (Fin.castAddEmb m) ∪ (Finset.univ.image (Fin.natAdd n))).map Fin.castSuccEmb :=
    fun j hj ↦ by
    have hrw : edgeRow j = (List.range (n + m + 1)).map fun v ↦
        if v < n + m then (if v < n then hyperedgeBit ⟨n, H⟩ j v else true) else false :=
      List.map_congr_left fun v hv ↦ by
        simp only [List.mem_range] at hv
        by_cases h1 : v < n <;> by_cases h2 : v < n + m <;> simp [h1, h2]; omega
    rw [hrw]; simpa using decode_castSucc_insert_last (decode_castAdd_bit H hj true) false
  have hdecTup : ∀ idx, decodeFinsetBits (n + m + 1)
      ((List.range (n + m + 1)).map fun v ↦ inTupleSet (ℓ + 1) (n + m) idx v) =
      tupleSubset (n + m + 1) (ℓ + 1) (n + m) idx := fun idx ↦ by
    ext z; rw [mem_decodeFinsetBits_range_map, inTupleSet_eq_true_iff]
  refine finHypergraphOfRawBits_eq_mk fun E ↦ ?_; change _ ↔ E ∈ hatDownEqEdges ℓ (hatUp m ⟨n, H⟩)
  rw [mem_finHypergraphOfRawBits_of_rows (fun _ ↦ by split_ifs <;> simp),
    mem_hatDownEqEdges_iff]; dsimp only
  simp only [mem_hatUpEdges_iff (I := ⟨n, H⟩), exists_exists_and_eq_and]
  rw [← exists_lt_iff_exists_mem hdecEdge]; refine ⟨?_, ?_⟩
  · rintro ⟨j, hj, rfl⟩; by_cases hjH : j < #H
    · exact Or.inl ⟨j, hjH, by simp only [hjH, ↓reduceIte]; rfl⟩
    · by_cases hstrict : isStrictTuple (n + m) ℓ (j - #H) = true
      · right; simp only [hjH, ↓reduceIte, hstrict, hdecTup]
        have hcard := card_tupleSubset (Nat.lt_succ_self (n + m)) (Nat.succ_pos ℓ)
          (by rw [Nat.succ_sub_one]; omega) hstrict
        let X : Finset (Fin (n + m)) := Finset.univ.filter fun i : Fin (n + m) ↦
          Fin.castSuccEmb i ∈ tupleSubset (n + m + 1) (ℓ + 1) (n + m) (j - #H)
        have hTeq := eq_insert_last_map_castSuccEmb_local
          (mem_tupleSubset_self (Nat.lt_succ_self (n + m)) (Nat.succ_pos ℓ) (j - #H))
        refine ⟨X, ?_, hTeq⟩; have h := congrArg Finset.card hTeq
        rw [Finset.card_insert_of_notMem (fin_last_notMem_map_castSuccEmb X), Finset.card_map,
          hcard] at h; omega
      · exact Or.inl ⟨0, Finset.card_pos.mpr hH, by simp only [hjH, ↓reduceIte, hstrict]; rfl⟩
  · rintro (⟨j, hj, rfl⟩ | ⟨X, hX, rfl⟩)
    · exact ⟨j, lt_of_lt_of_le hj (Nat.le_add_right _ _), by simp only [hj, ↓reduceIte]; rfl⟩
    · obtain ⟨idx, hidx, hstrict, hS⟩ := exists_lt_pow_tupleSubset_eq (Nat.lt_succ_self (n + m))
        (Nat.succ_pos ℓ) (S := insert (Fin.last (n + m)) (X.map Fin.castSuccEmb))
        (fun v _ ↦ by rw [mem_prefixVertices_iff]; exact v.2)
        (by rw [Finset.card_insert_of_notMem (fin_last_notMem_map_castSuccEmb X),
          Finset.card_map, hX]) (Finset.mem_insert_self _ _)
      rw [Nat.succ_sub_one] at hidx hstrict; refine ⟨#H + idx, by omega, ?_⟩
      simp only [show ¬ (#H + idx < #H) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hstrict h, hdecTup, hS]

private lemma inducedSubG_eq_mk {m ℓ n : ℕ} (hlm : ℓ + 1 ≤ m) {H G : Finset (Finset (Fin n))} :
    inducedSubG m ℓ (⟨n, H⟩, ⟨n, G⟩) (hatDownEq ℓ (hatUp m ⟨n, H⟩)) =
      ⟨n + m + 1,
        (G.image fun T ↦ insert (Fin.last (n + m))
          ((T.map (Fin.castAddEmb m)).map Fin.castSuccEmb)) ∪
        (Finset.univ.image fun r : Fin m ↦ {Fin.last (n + m), Fin.castSuccEmb (Fin.natAdd n r)}) ∪
        ((Finset.range ((n + m + 1) ^ (ℓ - 1))).image fun tIdx ↦
          let cand := compTupleBits (n + m) (ℓ - 1) tIdx ++ [false]
          if isMinimalTransversalBits (hatDownEq ℓ (hatUp m ⟨n, H⟩)) cand then
            decodeFinsetBits (n + m + 1) cand
          else {Fin.last (n + m), Fin.castSuccEmb (Fin.natAdd n ⟨0, by omega⟩)})⟩ := by
  rw [inducedSubG_def]; dsimp only; let H'' := hatDownEq ℓ (hatUp m ⟨n, H⟩)
  have hdec1 : ∀ (j : ℕ) (hj : j < #G),
      decodeFinsetBits (n + m + 1) ((List.range (n + m + 1)).map fun v ↦
        decide (v = n + m) || (decide (v < n) && decide (v < n) && hyperedgeBit ⟨n, G⟩ j v)) =
      insert (Fin.last (n + m))
        ((((sortedHyperedges G)[j]'(by rw [length_sortedHyperedges]; exact hj)).map
          (Fin.castAddEmb m)).map Fin.castSuccEmb) := fun j hj ↦ by
    have hrw : ((List.range (n + m + 1)).map fun v ↦ decide (v = n + m) ||
          (decide (v < n) && decide (v < n) && hyperedgeBit ⟨n, G⟩ j v)) =
        (List.range (n + m + 1)).map fun v ↦
          if v < n + m then (if v < n then hyperedgeBit ⟨n, G⟩ j v else false) else true :=
      List.map_congr_left fun v hv ↦ by
        simp only [List.mem_range] at hv
        by_cases h1 : v < n <;> by_cases h2 : v < n + m <;> simp [h1, h2] <;> omega
    rw [hrw]; simpa using decode_castSucc_insert_last (decode_castAdd_bit (k := m) G hj false) true
  have hdec2 : ∀ r : Fin m, decodeFinsetBits (n + m + 1)
      ((List.range (n + m + 1)).map fun v ↦ decide (v = n + m) || decide (v = n + r.1)) =
      {Fin.last (n + m), Fin.castSuccEmb (Fin.natAdd n r)} := fun r ↦ by
    ext z; rw [mem_decodeFinsetBits_range_map, Finset.mem_insert, Finset.mem_singleton]
    refine Fin.lastCases (by simp) (fun y ↦ ?_) z
    simp [Fin.val_castSucc, show y.1 ≠ n + m by omega, Fin.ext_iff, Fin.val_natAdd]
  have hdec3 : ∀ tIdx : ℕ, decodeFinsetBits (n + m + 1)
      (if isMinimalTransversalBits H'' (compTupleBits (n + m) (ℓ - 1) tIdx ++ [false]) = true then
        compTupleBits (n + m) (ℓ - 1) tIdx ++ [false]
      else (List.range (n + m + 1)).map fun v ↦ decide (v = n + m) || decide (v = n)) =
      let cand := compTupleBits (n + m) (ℓ - 1) tIdx ++ [false]
      if isMinimalTransversalBits H'' cand then decodeFinsetBits (n + m + 1) cand
      else {Fin.last (n + m), Fin.castSuccEmb (Fin.natAdd n ⟨0, by omega⟩)} := fun tIdx ↦ by
    dsimp only; split_ifs <;> [rfl; (have h0 := hdec2 ⟨0, by omega⟩; simpa using h0)]
  refine finHypergraphOfRawBits_eq_mk fun U ↦ ?_
  rw [mem_finHypergraphOfRawBits_of_rows (fun _ ↦ by split_ifs <;> simp [length_compTupleBits]),
    Finset.mem_union, Finset.mem_union, Finset.mem_image, Finset.mem_image, Finset.mem_image,
    ← exists_lt_iff_exists_mem hdec1]; refine ⟨?_, ?_⟩
  · rintro ⟨j, hj, rfl⟩; by_cases hjG : j < #G
    · exact Or.inl (Or.inl ⟨j, hjG, by simp only [hjG, ↓reduceIte]⟩)
    · by_cases hjm : j < #G + m
      · exact Or.inl (Or.inr ⟨⟨j - #G, by omega⟩, Finset.mem_univ _,
          by simp only [hjG, ↓reduceIte, hjm]; exact (hdec2 _).symm⟩)
      · exact Or.inr ⟨j - (#G + m), Finset.mem_range.mpr (by omega),
          by simp only [hjG, hjm, ↓reduceIte]; exact (hdec3 _).symm⟩
  · rintro ((⟨j, hj, rfl⟩ | ⟨r, _, rfl⟩) | ⟨tIdx, htIdx, hEq⟩)
    · exact ⟨j, by omega, by simp only [hj, ↓reduceIte]⟩
    · refine ⟨#G + r.1, by omega, ?_⟩
      simp only [show ¬ (#G + r.1 < #G) by omega, ↓reduceIte,
        show #G + r.1 < #G + m by omega, Nat.add_sub_cancel_left]; exact hdec2 r
    · rw [Finset.mem_range] at htIdx; refine ⟨#G + m + tIdx, by omega, ?_⟩
      simp only [show ¬ (#G + m + tIdx < #G) by omega, ↓reduceIte,
        show ¬ (#G + m + tIdx < #G + m) by omega, Nat.add_sub_cancel_left]
      exact (hdec3 tIdx).trans hEq

/-- `reduceInducedSubForbids F ℓ` preserves `IsValidTransHyp`. -/
theorem isValidTransHyp_reduceInducedSubForbids {F : FinHypergraph} {ℓ : ℕ} {I : TransHypInstance}
    (hvalid : IsValidTransHyp I) : IsValidTransHyp (reduceInducedSubForbids F ℓ I) := by
  rcases I with ⟨⟨n, H⟩, ⟨n₂, G⟩⟩; obtain ⟨hEq, hA, hG⟩ := hvalid
  dsimp only at hEq hA hG; subst hEq; change G ⊆ _ at hG
  rcases H.eq_empty_or_nonempty with rfl | hHne
  · rw [reduceInducedSubForbids_def]; simp only [Finset.card_empty, ↓reduceIte]
    exact (empty_branch_valid_dual (yesInduced_noInduced_props F ℓ) hG).1
  · let m := max (ℓ + 1) F.1; have hlm : ℓ + 1 ≤ m := le_max_left _ _
    rw [reduceInducedSubForbids_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.card_ne_zero.mpr hHne)]; dsimp only [m]
    rw [inducedSubH_eq_hatDownEq_hatUp (m := m) (ℓ := ℓ) (H := ⟨n, H⟩) hHne,
      inducedSubG_eq_mk hlm, isValidTransHyp_mk_same_iff]
    refine ⟨isAntichain_hatDownEq_hatUp hA hlm, fun U hU ↦ ?_⟩
    have hrec := (transversalDual_hatDownEq_hatUp_recover_all (ℓ := ℓ) (m := m)
      (H := ⟨n, H⟩) hHne hlm).2
    have haddMem : ∀ r : Fin m, {Fin.last (n + m), Fin.castSuccEmb (Fin.natAdd n r)} ∈
        (hatDownEq ℓ (hatUp m ⟨n, H⟩)).2.transversalDual := fun r ↦ by
      rw [← Finset.map_singleton Fin.castSuccEmb, insert_last_mem_transversalDual_hatDownEq_iff,
        mem_transversalDual_hatUp_iff_of_nonempty (I := ⟨n, H⟩) hHne]
      exact ⟨Or.inr ⟨r, rfl⟩, by simp only [Finset.card_singleton]; omega⟩
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_range] at hU
    rcases hU with (⟨T, hTG, rfl⟩ | ⟨r, rfl⟩) | ⟨_, _, hite⟩
    · exact (hrec T).mpr (hG hTG)
    · exact haddMem r
    · split_ifs at hite with hmin <;> [exact hite ▸ Finset.mem_transversalDual_iff.mpr
        (isMinimalTransversalBits_eq_true_iff.mp hmin); exact hite ▸ haddMem ⟨0, by omega⟩]

/-- `(reduceInducedSubForbids F ℓ I).1` forbids `F` as an induced subhypergraph (`trace`) when
`1 ≤ ℓ ≤ F.1` and `#{E ∈ F.2 | #E = ℓ} < (F.1 - 1).choose (ℓ - 1)`. -/
theorem reduceInducedSubForbids_mem_forbidsInducedSub {F : FinHypergraph} {ℓ : ℕ}
    (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ F.1) (hcnt : #{E ∈ F.2 | #E = ℓ} < (F.1 - 1).choose (ℓ - 1))
    (I : TransHypInstance) : (reduceInducedSubForbids F ℓ I).1 ∈ forbidsInducedSub F := by
  rcases I with ⟨⟨n, H⟩, ⟨n₂, G⟩⟩; let m := max (ℓ + 1) F.1
  have hFm : ∀ (a : ℕ) (S : Finset (Finset (Fin a))), F.1 ≤ (hatUp m ⟨a, S⟩).1 := fun a _ ↦
    le_trans (le_max_right (ℓ + 1) F.1) (Nat.le_add_left m a)
  rcases H.eq_empty_or_nonempty with rfl | hHne
  · rw [reduceInducedSubForbids_def]; simp only [Finset.card_empty, ↓reduceIte]
    split_ifs <;> [rw [yesInduced_def]; rw [noInduced_def]] <;>
      exact hatDownEq_mem_forbidsInducedSub h1 hℓ (hFm 1 {{0}}) hcnt
  · rw [reduceInducedSubForbids_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.card_ne_zero.mpr hHne)]
    dsimp only; rw [inducedSubH_eq_hatDownEq_hatUp (H := ⟨n, H⟩) hHne]
    exact hatDownEq_mem_forbidsInducedSub h1 hℓ (hFm n H) hcnt

/-- Exact duality preservation for `reduceInducedSubForbids F ℓ` on valid instances (`1 ≤ ℓ`). -/
theorem isDualPair_reduceInducedSubForbids_iff {F : FinHypergraph} {ℓ : ℕ} (h1 : 1 ≤ ℓ)
    {I : TransHypInstance} (hvalid : IsValidTransHyp I) :
    IsDualPair (reduceInducedSubForbids F ℓ I) ↔ IsDualPair I := by
  rcases I with ⟨⟨n, H⟩, ⟨n₂, G⟩⟩; obtain ⟨hEq, hA, hG⟩ := hvalid
  dsimp only at hEq hA hG; subst hEq; change G ⊆ _ at hG
  rcases H.eq_empty_or_nonempty with rfl | hHne
  · rw [reduceInducedSubForbids_def]; simp only [Finset.card_empty, ↓reduceIte]
    exact (empty_branch_valid_dual (yesInduced_noInduced_props F ℓ) hG).2
  · let m := max (ℓ + 1) F.1; have hlm : ℓ + 1 ≤ m := le_max_left _ _
    have hH'' := inducedSubH_eq_hatDownEq_hatUp (m := m) (ℓ := ℓ) (H := ⟨n, H⟩) hHne
    have hsub := isValidTransHyp_reduceInducedSubForbids (F := F) (ℓ := ℓ)
      (isValidTransHyp_mk_same_iff.mpr ⟨hA, hG⟩)
    rw [reduceInducedSubForbids_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.card_ne_zero.mpr hHne)] at hsub ⊢
    dsimp only [m] at hsub ⊢
    rw [hH'', inducedSubG_eq_mk hlm, isValidTransHyp_mk_same_iff] at hsub
    rw [hH'', inducedSubG_eq_mk hlm, isDualPair_mk_same_iff, isDualPair_mk_same_iff]
    have hrec := (transversalDual_hatDownEq_hatUp_recover_all (ℓ := ℓ) (m := m)
      (H := ⟨n, H⟩) hHne hlm).2
    have hnot_add : ∀ {T : Finset (Fin n)} {r : Fin m},
        ({Fin.last (n + m), Fin.castSuccEmb (Fin.natAdd n r)} : Finset (Fin (n + m + 1))) ≠
          insert (Fin.last (n + m)) ((T.map (Fin.castAddEmb m)).map Fin.castSuccEmb) :=
      fun hEq ↦ by
        rcases Finset.mem_insert.mp
          (hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) with hlast | hmap
        · exact fin_castSucc_ne_last _ hlast
        · obtain ⟨j, hj, hjEq⟩ := Finset.mem_map.mp hmap
          obtain ⟨i, _, hiEq⟩ := Finset.mem_map.mp hj
          exact fin_castAdd_ne_natAdd i _ (hiEq ▸ Fin.castSucc_injective (n + m) hjEq)
    have hlast_false : ∀ tIdx, Fin.last (n + m) ∉ decodeFinsetBits (n + m + 1)
        (compTupleBits (n + m) (ℓ - 1) tIdx ++ [false]) := fun tIdx ↦ by
      rw [mem_decodeFinsetBits_iff, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [length_compTupleBits]),
        List.getElem_append_right (by simp [length_compTupleBits])]; simp [length_compTupleBits]
    refine ⟨fun hEq ↦ Finset.Subset.antisymm hG fun T hT ↦ ?_,
      fun hEq ↦ Finset.Subset.antisymm hsub.2 fun U hU ↦ ?_⟩
    · have hUmem := hEq ▸ (hrec T).mpr hT
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_range] at hUmem
      rcases hUmem with (⟨T₀, hT₀G, hTeq⟩ | ⟨r, hr⟩) | ⟨tIdx, _, hite⟩
      · have hEr := congrArg (Finset.erase · (Fin.last (n + m))) hTeq
        rw [Finset.erase_insert (fin_last_notMem_map_castSuccEmb _),
          Finset.erase_insert (fin_last_notMem_map_castSuccEmb _)] at hEr
        exact (Finset.map_injective (Fin.castAddEmb m)
          (Finset.map_injective Fin.castSuccEmb hEr)) ▸ hT₀G
      · exact False.elim (hnot_add hr)
      · split_ifs at hite
        · exact False.elim (hlast_false tIdx (hite ▸ Finset.mem_insert_self _ _))
        · exact False.elim (hnot_add hite)
    · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
      by_cases hlast : Fin.last (n + m) ∈ U
      · rw [transversalDual_hatDownEq_eq, Finset.mem_union, Finset.mem_image,
          Finset.mem_filter] at hU
        rcases hU with ⟨U₀, hU₀, rfl⟩ | ⟨_, hnot⟩ <;> [skip; exact False.elim (hnot hlast)]
        rw [Finset.mem_filter,
          mem_transversalDual_hatUp_iff_of_nonempty (I := ⟨n, H⟩) hHne] at hU₀
        rcases hU₀.1 with ⟨T₀, hT₀, rfl⟩ | ⟨r, rfl⟩ <;>
          [exact Or.inl (Or.inl ⟨T₀, hEq ▸ hT₀, rfl⟩); exact Or.inl (Or.inr ⟨r, by simp⟩)]
      · right; have hge := le_card_add_of_mem_transversalDual_hatDownEq_of_last_notMem hU hlast
        let U₀ := Finset.univ.filter fun i : Fin (n + m) ↦ Fin.castSuccEmb i ∈ U
        have hcardU₀ : #U₀ = #U := by
          rw [← eq_map_castSuccEmb_of_last_notMem_local U hlast, Finset.card_map]
        have hsum : #U₀ + #(Finset.univ \ U₀) = n + m := by
          rw [← Finset.compl_eq_univ_sdiff, Finset.card_add_card_compl, Fintype.card_fin]
        obtain ⟨tIdx, htIdx, hdec⟩ := exists_compTupleBits_of_card_sdiff_le (n := n + m)
          (d := ℓ - 1) (T := U₀) (by dsimp only at hge; omega)
        have hcandEq : decodeFinsetBits (n + m + 1)
            (compTupleBits (n + m) (ℓ - 1) tIdx ++ [false]) = U := by
          ext z; refine Fin.lastCases (iff_of_false (hlast_false tIdx) hlast) (fun i ↦ ?_) z
          rw [mem_decodeFinsetBits_iff, List.getD_eq_getElem?_getD, Fin.val_castSucc,
            List.getElem?_append_left (by simp [length_compTupleBits, i.2]),
            ← List.getD_eq_getElem?_getD, ← mem_decodeFinsetBits_iff, hdec]
          dsimp only [U₀]; rw [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_univ _, h⟩⟩
        have hmin : isMinimalTransversalBits (hatDownEq ℓ (hatUp m ⟨n, H⟩))
            (compTupleBits (n + m) (ℓ - 1) tIdx ++ [false]) = true :=
          isMinimalTransversalBits_eq_true_iff.mpr
            (Finset.mem_transversalDual_iff.mp (hcandEq ▸ hU))
        exact ⟨tIdx, htIdx, by simp only [hmin, ↓reduceIte, hcandEq]⟩

/-- **Theorem 21 item 3 (one-sided Karp reduction)** into `forbidsInducedSub F`. -/
theorem polyTimeManyOneReducible_transHyp_forbidsInducedSub_fst {F : FinHypergraph} {ℓ : ℕ}
    (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ F.1) (hcnt : #{E ∈ F.2 | #E = ℓ} < (F.1 - 1).choose (ℓ - 1)) :
    PolyTimeManyOneReducible
      (fun x : {I : TransHypInstance // IsValidTransHyp I} ↦ encodeTransHyp x.1)
      (fun y : {J : TransHypInstance // IsValidTransHyp J ∧ J.1 ∈ forbidsInducedSub F} ↦
        encodeTransHyp y.1) {x | IsDualPair x.1} {y | IsDualPair y.1} :=
  (karp_transHyp_subtype (computableInPolyTime_reduceInducedSubForbids F ℓ)
    isValidTransHyp_reduceInducedSubForbids
    (reduceInducedSubForbids_mem_forbidsInducedSub h1 hℓ hcnt)
    (isDualPair_reduceInducedSubForbids_iff h1)).1

/-- **Theorem 21 item 3 (symmetric Karp reduction)** into `forbidsInducedSub F`. -/
theorem polyTimeManyOneReducible_transHyp_forbidsInducedSub {F : FinHypergraph} {ℓ : ℕ}
    (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ F.1) (hcnt : #{E ∈ F.2 | #E = ℓ} < (F.1 - 1).choose (ℓ - 1)) :
    PolyTimeManyOneReducible
      (fun x : {I : TransHypInstance // IsValidTransHyp I} ↦ encodeTransHyp x.1)
      (fun y : {J : TransHypInstance // IsValidTransHyp J ∧
          (J.1 ∈ forbidsInducedSub F ∨ J.2 ∈ forbidsInducedSub F)} ↦ encodeTransHyp y.1)
      {x | IsDualPair x.1} {y | IsDualPair y.1} :=
  (karp_transHyp_subtype (computableInPolyTime_reduceInducedSubForbids F ℓ)
    isValidTransHyp_reduceInducedSubForbids
    (reduceInducedSubForbids_mem_forbidsInducedSub h1 hℓ hcnt)
    (isDualPair_reduceInducedSubForbids_iff h1)).2

/-- **Theorem 21 item 3 (one-sided `InP` transfer)** for `forbidsInducedSub F`. -/
theorem inP_transHyp_of_inP_forbidsInducedSub_fst {F : FinHypergraph} {ℓ : ℕ}
    (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ F.1) (hcnt : #{E ∈ F.2 | #E = ℓ} < (F.1 - 1).choose (ℓ - 1))
    (hInP : InP (fun y : {J : TransHypInstance //
        IsValidTransHyp J ∧ J.1 ∈ forbidsInducedSub F} ↦ encodeTransHyp y.1)
      {y | IsDualPair y.1}) :
    InP (fun x : {I : TransHypInstance // IsValidTransHyp I} ↦ encodeTransHyp x.1)
      {x | IsDualPair x.1} :=
  hInP.of_manyOneReducible (polyTimeManyOneReducible_transHyp_forbidsInducedSub_fst h1 hℓ hcnt)

/-- **Theorem 21 item 3 (symmetric `InP` transfer)** for `forbidsInducedSub F`. -/
theorem inP_transHyp_of_inP_forbidsInducedSub {F : FinHypergraph} {ℓ : ℕ}
    (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ F.1) (hcnt : #{E ∈ F.2 | #E = ℓ} < (F.1 - 1).choose (ℓ - 1))
    (hInP : InP (fun y : {J : TransHypInstance // IsValidTransHyp J ∧
        (J.1 ∈ forbidsInducedSub F ∨ J.2 ∈ forbidsInducedSub F)} ↦ encodeTransHyp y.1)
      {y | IsDualPair y.1}) :
    InP (fun x : {I : TransHypInstance // IsValidTransHyp I} ↦ encodeTransHyp x.1)
      {x | IsDualPair x.1} :=
  hInP.of_manyOneReducible (polyTimeManyOneReducible_transHyp_forbidsInducedSub h1 hℓ hcnt)

end InducedSubHardness

end Papers.arxiv_2407_00694
