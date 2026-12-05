module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Bruno, "Hardness and
   Approximability of Dimension Reduction on the Probability Simplex", arXiv:2407.16352 (v1),
   https://arxiv.org/abs/2407.16352v1, DOI: https://doi.org/10.3390/a17070296. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_16352.Hardness
public import PaperLib.Computability.Complexity.KarpReduction.Basic

import PaperLib.Computability.Complexity.ThreePartition.PolyTime
import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Probability Simplex Dimension Reduction: Polynomial-Time Reduction and Strong NP-Hardness

Formalizes polynomial-time unary computability of `threePartitionToSimplexAgg` on multi-stack
Turing machines (`Turing.FinTM2`), the polynomial-time many-one reduction from
`Computability.threePartitionLanguage` to `simplexAggLanguage`, and unconditional strong
$\mathrm{NP}$-hardness of `simplexAggLanguage` under unary encoding `encodeUnarySimplexAgg`,
under standard Lean axioms.

## Main declarations

- `computableInPolyTime_threePartitionToSimplexAgg`
- `polyTimeManyOneReducible_threePartition_simplexAgg`
- `simplexAggLanguage_isNPHard`
- `simplexAggLanguage_isStronglyNPHard`

## Source correspondence

In `arXiv:2407.16352v1` (`ArXiv.tex`, Section 3):
- Polynomial-time complexity of the reduction from 3-Partition & strong $\mathrm{NP}$-hardness:
  `computableInPolyTime_threePartitionToSimplexAgg`,
  `polyTimeManyOneReducible_threePartition_simplexAgg`, `simplexAggLanguage_isNPHard`,
  `simplexAggLanguage_isStronglyNPHard`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_16352

open Computability

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma pnat [Finite αΓ] (n : ℕ) :
    ComputableInPolyTime ea unaryUnit (fun _ ↦ n) := computableInPolyTime_const ea unaryUnit n
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
end LocalCombinators

private lemma filterMap_true_encodeUnaryNat (k : ℕ) :
    (encodeUnaryNat k).filterMap (fun b ↦ if b then some () else none) = unaryUnit k := by
  rw [encodeUnaryNat_def, List.filterMap_append]
  have hrep : (List.replicate k true).filterMap (fun b ↦ if b then some () else none) =
      unaryUnit k := by
    induction k with
    | zero => simp [unaryUnit_zero]
    | succ k ih => simp [List.replicate_succ, ih, unaryUnit_succ]
  simp [hrep]

private lemma filterMap_true_encodeUnaryNatList (ds : List ℕ) :
    (encodeUnaryNatList ds).filterMap (fun b ↦ if b then some () else none) =
      unaryUnit ds.sum := by
  induction ds with
  | nil => simp [unaryUnit_zero]
  | cons k ds ih =>
    rw [encodeUnaryNatList_cons, List.filterMap_append, filterMap_true_encodeUnaryNat, ih,
      List.sum_cons]
    simp [unaryUnit_def]

private lemma computableInPolyTime_toNatList_threePartition :
    ComputableInPolyTime encodeUnaryThreePartition encodeUnaryNatList
      ThreePartitionInstance.toNatList :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private lemma computableInPolyTime_numTriples_threePartition :
    ComputableInPolyTime encodeUnaryThreePartition unaryUnit (fun I ↦ I.numTriples) :=
  ((computableInPolyTime_toNatList_threePartition.prodMk (pconst 0)).comp
    computableInPolyTime_getD_unaryNatList).of_eq fun _ ↦ rfl

private lemma computableInPolyTime_bound_threePartition :
    ComputableInPolyTime encodeUnaryThreePartition unaryUnit (fun I ↦ I.bound) :=
  ((computableInPolyTime_toNatList_threePartition.prodMk (pconst 1)).comp
    computableInPolyTime_getD_unaryNatList).of_eq fun _ ↦ rfl

private lemma computableInPolyTime_numItems_threePartition :
    ComputableInPolyTime encodeUnaryThreePartition unaryUnit (fun I ↦ I.items.length) :=
  (psub (computableInPolyTime_toNatList_threePartition.comp
    computableInPolyTime_length_unaryNatList) (pnat 2)).of_eq fun I ↦ by
    simp [ThreePartitionInstance.toNatList_def]

private lemma computableInPolyTime_nthItem_threePartition :
    ComputableInPolyTime (encodeProdList encodeUnaryThreePartition unaryUnit) unaryUnit
      (fun p ↦ p.1.items.getD p.2 0) :=
  (((pfst.comp computableInPolyTime_toNatList_threePartition).prodMk (padd psnd (pnat 2))).comp
    computableInPolyTime_getD_unaryNatList).of_eq fun ⟨I, k⟩ ↦ by
    simp [ThreePartitionInstance.toNatList_def, List.getD_eq_getElem?_getD]

private lemma computableInPolyTime_sumItems_threePartition :
    ComputableInPolyTime encodeUnaryThreePartition unaryUnit (fun I ↦ I.items.sum) := by
  have hTot : ComputableInPolyTime encodeUnaryThreePartition unaryUnit
      (fun I ↦ I.toNatList.sum) :=
    (computableInPolyTime_filterMap (fun b : Bool ↦ if b then some () else none)).reencode
      fun I ↦ (filterMap_true_encodeUnaryNatList I.toNatList).symm
  refine (psub hTot (padd computableInPolyTime_numTriples_threePartition
    computableInPolyTime_bound_threePartition)).of_eq fun I ↦ ?_
  simp [ThreePartitionInstance.toNatList_def]; omega

private lemma isWellFormed_iff_range (I : ThreePartitionInstance) :
    (I.items.length = 3 * I.numTriples ∧
      (∀ i < I.items.length,
        0 < I.items.getD i 0 ∧ I.bound < 4 * I.items.getD i 0 ∧
          2 * I.items.getD i 0 < I.bound) ∧
      I.items.sum = I.numTriples * I.bound) ↔ I.IsWellFormed := by
  rw [ThreePartitionInstance.isWellFormed_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun a ha ↦ ?_, h3⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have hb := h2 i hi
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hb
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun i hi ↦ ?_, h3⟩
    have hb := h2 (I.items[i]'hi) (List.getElem_mem hi)
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hb

private lemma computableInPolyTime_isWellFormed_threePartition :
    ComputableInPolyTime encodeUnaryThreePartition encodeBool
      (fun I ↦ decide I.IsWellFormed) := by
  let encP := encodeProdList encodeUnaryThreePartition unaryUnit
  have hm := computableInPolyTime_numTriples_threePartition
  have hB := computableInPolyTime_bound_threePartition
  have hn := computableInPolyTime_numItems_threePartition
  have hsum := computableInPolyTime_sumItems_threePartition
  have hlen := peq hn (pmul (pnat 3) hm)
  have hitem : ComputableInPolyTime encP unaryUnit (fun p ↦ p.1.items.getD p.2 0) :=
    computableInPolyTime_nthItem_threePartition
  have hBp : ComputableInPolyTime encP unaryUnit (fun p ↦ p.1.bound) := pfst.comp hB
  have hbounds := hn.forall_lt
    ((plt (pnat 0) hitem).and
      ((plt hBp (pmul (pnat 4) hitem)).and (plt (pmul (pnat 2) hitem) hBp)))
  have hsum_eq := peq hsum (pmul hm hB)
  refine ((hlen.and hbounds).and hsum_eq).of_eq fun I ↦ Bool.eq_iff_iff.mpr ?_
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, and_assoc]
  exact isWellFormed_iff_range I

private lemma flatMap_replicate_eq_range (c x : ℕ) :
    (List.replicate c x).flatMap encodeUnaryNat =
      (List.range c).flatMap (fun _ ↦ encodeUnaryNat x) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [List.replicate_succ', List.flatMap_append, List.flatMap_singleton, ih,
      List.range_succ, List.flatMap_append, List.flatMap_singleton]

private lemma list_count_eq_filter_range (xs : List ℕ) (v : ℕ) :
    xs.count v = ((List.range xs.length).filter (fun i ↦ decide (xs.getD i 0 = v))).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hrange : List.range (xs.length + 1) = 0 :: (List.range xs.length).map (· + 1) := by
      clear ih
      induction xs.length with
      | zero => rfl
      | succ k ihk =>
        calc List.range (k + 2)
            = List.range (k + 1) ++ [k + 1] := List.range_succ
          _ = (0 :: (List.range k).map (· + 1)) ++ [k + 1] := by rw [ihk]
          _ = 0 :: ((List.range k).map (· + 1) ++ [k + 1]) := rfl
          _ = 0 :: (List.range (k + 1)).map (· + 1) := by
            rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
    rw [List.count_cons, List.length_cons, hrange, List.filter_cons, List.filter_map,
      Function.comp_def]
    by_cases hx : x = v
    · simp [hx, ih, Nat.add_comm]
    · simp [hx, ih]

private lemma list_tail_eq_range_getD (xs : List ℕ) :
    xs.tail = (List.range (xs.length - 1)).map (fun j ↦ xs.getD (j + 1) 0) := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
    simp only [List.tail_cons] at hj₁
    rw [List.getElem_map, List.getElem_range]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj₁]

private lemma list_headD_eq_getD (xs : List ℕ) : xs.headD 0 = xs.getD 0 0 := by
  cases xs <;> rfl

/-- The reduction `threePartitionToSimplexAgg` is computable in deterministic polynomial time
under `(encodeUnaryThreePartition, encodeUnarySimplexAgg)`. -/
theorem computableInPolyTime_threePartitionToSimplexAgg :
    ComputableInPolyTime encodeUnaryThreePartition encodeUnarySimplexAgg
      threePartitionToSimplexAgg := by
  let encP := encodeProdList encodeUnaryThreePartition unaryUnit
  let encPP := encodeProdList encP unaryUnit
  let eid := (id : List Bool → List Bool)
  have hm := computableInPolyTime_numTriples_threePartition
  have hB := computableInPolyTime_bound_threePartition
  have hn := computableInPolyTime_numItems_threePartition
  have hsum := computableInPolyTime_sumItems_threePartition
  have hm_enc := hm.comp computableInPolyTime_encodeUnaryNat
  have hm1_enc := (padd hm (pnat 1)).comp computableInPolyTime_encodeUnaryNat
  have hhdr := papp (papp hm_enc hm1_enc) hm_enc
  have hw0 : ComputableInPolyTime encP eid
      (fun p : ThreePartitionInstance × ℕ ↦
        encodeUnaryNat (7 * p.1.numTriples * p.1.bound)) :=
    pfst.comp ((pmul (pmul (pnat 7) hm) hB).comp computableInPolyTime_encodeUnaryNat)
  have hrep := hm.build_flatMap_bool hw0
  have hI_pp : ComputableInPolyTime encPP encodeUnaryThreePartition
      (fun q : (ThreePartitionInstance × ℕ) × ℕ ↦ q.1.1) := pfst.comp pfst
  have hd_pp : ComputableInPolyTime encPP unaryUnit
      (fun q : (ThreePartitionInstance × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hi_pp : ComputableInPolyTime encPP unaryUnit
      (fun q : (ThreePartitionInstance × ℕ) × ℕ ↦ q.2) := psnd
  have hitem_pp : ComputableInPolyTime encPP unaryUnit
      (fun q : (ThreePartitionInstance × ℕ) × ℕ ↦ q.1.1.items.getD q.2 0) :=
    (hI_pp.prodMk hi_pp).comp computableInPolyTime_nthItem_threePartition
  have hval_pp : ComputableInPolyTime encPP unaryUnit
      (fun q : (ThreePartitionInstance × ℕ) × ℕ ↦ q.1.1.items.sum - q.1.2) :=
    psub (hI_pp.comp hsum) hd_pp
  have hcnt : ComputableInPolyTime encP unaryUnit
      (fun p : ThreePartitionInstance × ℕ ↦
        ((List.range p.1.items.length).filter
          (fun i ↦ decide (p.1.items.getD i 0 = p.1.items.sum - p.2))).length) :=
    (pfst.comp hn).count_lt (peq hitem_pp hval_pp)
  have hsort_elem : ComputableInPolyTime encPP eid
      (fun q : (ThreePartitionInstance × ℕ) × ℕ ↦
        encodeUnaryNat (q.1.1.items.sum - q.1.2 + 2 * q.1.1.bound)) :=
    (padd hval_pp (pmul (pnat 2) (hI_pp.comp hB))).comp computableInPolyTime_encodeUnaryNat
  have hsort_inner := hcnt.build_flatMap_bool hsort_elem
  have hsort := (padd hsum (pnat 1)).build_flatMap_bool hsort_inner
  have hwf_branch := papp hhdr (papp hrep hsort)
  have hpos_m : ComputableInPolyTime encodeUnaryThreePartition encodeBool
      (fun I ↦ decide (0 < I.numTriples)) := plt (pnat 0) hm
  have hpos_branch := ComputableInPolyTime.ite hpos_m hwf_branch
    (pconst (eb := eid) (encodeUnarySimplexAgg yesWitnessSimplexAgg))
  refine (ComputableInPolyTime.ite computableInPolyTime_isWellFormed_threePartition hpos_branch
    (pconst (eb := eid) (encodeUnarySimplexAgg noWitnessSimplexAgg))).of_encode_eq fun I ↦ ?_
  by_cases hI : I.IsWellFormed
  · by_cases hm₀ : 0 < I.numTriples
    · have hwf_t : decide I.IsWellFormed = true := decide_eq_true hI
      have hm_t : decide (0 < I.numTriples) = true := decide_eq_true hm₀
      rw [threePartitionToSimplexAgg_def, ite_eq_left_iff.mpr (fun h ↦ (h hI).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hm₀).elim), hwf_t, hm_t]
      simp only [↓reduceIte, encodeUnarySimplexAgg_def, List.flatMap_append]
      congr 1
      congr 1
      · exact flatMap_replicate_eq_range I.numTriples (7 * I.numTriples * I.bound)
      · rw [descCountSort_def, List.map_flatMap, List.flatMap_assoc]
        refine List.flatMap_congr fun d _ ↦ ?_
        rw [List.map_replicate, flatMap_replicate_eq_range, list_count_eq_filter_range]
    · have hwf_t : decide I.IsWellFormed = true := decide_eq_true hI
      have hm_f : decide (0 < I.numTriples) = false := decide_eq_false hm₀
      rw [threePartitionToSimplexAgg_def, ite_eq_left_iff.mpr (fun h ↦ (h hI).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hm₀ h).elim), hwf_t, hm_f]
      simp
  · have hwf_f : decide I.IsWellFormed = false := decide_eq_false hI
    rw [threePartitionToSimplexAgg_def, ite_eq_right_iff.mpr (fun h ↦ (hI h).elim), hwf_f]
    simp

/-- `threePartitionLanguage` is polynomial-time many-one reducible to `simplexAggLanguage`
under `(encodeUnaryThreePartition, encodeUnarySimplexAgg)`. -/
theorem polyTimeManyOneReducible_threePartition_simplexAgg :
    PolyTimeManyOneReducible encodeUnaryThreePartition encodeUnarySimplexAgg
      threePartitionLanguage simplexAggLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨threePartitionToSimplexAgg, computableInPolyTime_threePartitionToSimplexAgg,
      fun I ↦ (theorem1_iff I).symm⟩

private def embedSimplexAggToThreePartition (S : SimplexAggInstance) : ThreePartitionInstance :=
  ⟨S.targetDim, S.boundNum, S.boundDen :: S.weights⟩

private def retractThreePartitionToSimplexAgg (I : ThreePartitionInstance) : SimplexAggInstance :=
  ⟨I.numTriples, I.items.tail, I.bound, I.items.headD 0⟩

private lemma retract_embed_simplexAgg (S : SimplexAggInstance) :
    retractThreePartitionToSimplexAgg (embedSimplexAggToThreePartition S) = S := by
  rfl

private lemma computableInPolyTime_embedSimplexAgg :
    ComputableInPolyTime encodeUnarySimplexAgg encodeUnaryThreePartition
      embedSimplexAggToThreePartition :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun S ↦ by
    simp [embedSimplexAggToThreePartition, encodeUnaryThreePartition_def, encodeUnaryNatList_def,
      ThreePartitionInstance.toNatList_def, encodeUnarySimplexAgg_def, List.flatMap_cons,
      List.append_assoc]

private lemma computableInPolyTime_retractThreePartition :
    ComputableInPolyTime encodeUnaryThreePartition encodeUnarySimplexAgg
      retractThreePartitionToSimplexAgg := by
  let encP := encodeProdList encodeUnaryThreePartition unaryUnit
  have hm := computableInPolyTime_numTriples_threePartition
  have hB := computableInPolyTime_bound_threePartition
  have hn := computableInPolyTime_numItems_threePartition
  have hid := computableInPolyTime_id encodeUnaryThreePartition
  have hden := ((hid.prodMk (pnat 0)).comp computableInPolyTime_nthItem_threePartition).comp
    computableInPolyTime_encodeUnaryNat
  have hrem_elem : ComputableInPolyTime encP (id : List Bool → List Bool)
      (fun p : ThreePartitionInstance × ℕ ↦ encodeUnaryNat (p.1.items.getD (p.2 + 1) 0)) :=
    ((pfst.prodMk (padd psnd (pnat 1))).comp
      computableInPolyTime_nthItem_threePartition).comp computableInPolyTime_encodeUnaryNat
  have hrem := (psub hn (pnat 1)).build_flatMap_bool hrem_elem
  refine (papp (papp (papp (hm.comp computableInPolyTime_encodeUnaryNat)
    (hB.comp computableInPolyTime_encodeUnaryNat)) hden) hrem).of_encode_eq fun I ↦ ?_
  simp only [retractThreePartitionToSimplexAgg, encodeUnarySimplexAgg_def, list_headD_eq_getD]
  congr 1
  rw [list_tail_eq_range_getD, List.flatMap_map]

/-- **Strong NP-hardness**: `simplexAggLanguage` is unconditionally $\mathrm{NP}$-hard under
unary integer-weight encoding `encodeUnarySimplexAgg`. -/
theorem simplexAggLanguage_isNPHard :
    IsNPHard encodeUnarySimplexAgg simplexAggLanguage :=
  isStronglyNPHard_threePartition.of_retract_manyOneReducible
    polyTimeManyOneReducible_threePartition_simplexAgg
    embedSimplexAggToThreePartition retractThreePartitionToSimplexAgg
    computableInPolyTime_embedSimplexAgg computableInPolyTime_retractThreePartition
    retract_embed_simplexAgg

/-- **Strong NP-hardness (explicit alias)**: `simplexAggLanguage` satisfies `IsStronglyNPHard`
under unary integer-weight encoding `encodeUnarySimplexAgg`. -/
theorem simplexAggLanguage_isStronglyNPHard :
    IsStronglyNPHard encodeUnarySimplexAgg simplexAggLanguage :=
  simplexAggLanguage_isNPHard

end Papers.arxiv_2407_16352
