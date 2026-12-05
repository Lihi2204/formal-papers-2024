module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Lydia Mirabel
   Mendoza-Cadena, "On the Complexity of Inverse Bivariate Multi-unit Assignment Valuation
   Problems", arXiv:2406.06152, https://arxiv.org/abs/2406.06152. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.ThreePartition.PolyTime
public import Papers.arxiv_2406_06152.AssignmentCharacterization
public import Papers.arxiv_2406_06152.Hardness

import PaperLib.Computability.Complexity.BinaryNat
import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
import PaperLib.Computability.Complexity.Partition
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Complexity of `Determine-Weight` and `Determine-Opt-Weight` (`arXiv:2406.06152`)

Completes the Section 3.2 complexity results under standard Lean axioms:

- **Reduction from `3-Partition`**: `computableInPolyTime_threePartitionToDetermineWeight`,
  `polyTimeManyOneReducible_threePartition_determineWeight`, and
  `determineWeightLanguage_isStronglyNPHard`.
- **$\mathrm{NP}$ membership via lower-triangle slope certificates**:
  `determineWeightLanguage_inNP_binary` and `determineWeightLanguage_inNP_unary`.
- **Theorem 3.3 (`thm:get_w_is_hard`)**: `determineWeightLanguage_isStronglyNPComplete`,
  `determineWeightLanguage_isNPComplete_unary`, and `determineWeightLanguage_isNPComplete_binary`.
- **Corollary 3.4 (`thm:invSupply_is_N-Phard`)**:
  `computableInPolyTime_determineWeightToOptWeight`,
  `determineOptWeightL1Language_isStronglyNPHard`, and
  `determineOptWeightLinfLanguage_isStronglyNPHard`.
-/

public section

namespace Papers.arxiv_2406_06152

open Computability

section LocalCombinators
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

private lemma pnat [Finite αΓ] (n : ℕ) :
    ComputableInPolyTime ea unaryUnit (fun _ ↦ n) :=
  computableInPolyTime_const ea unaryUnit n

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

private lemma pbadd {f g : α → ℕ} (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_binary

private lemma pble {f g : α → ℕ} (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_binary

private lemma pblt {f g : α → ℕ} (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_binary

private lemma pbeq {f g : α → ℕ} (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_binary

private lemma pu2b {f : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f) :
    ComputableInPolyTime ea encodeBinaryNat f :=
  hf.comp computableInPolyTime_unaryToBinaryNat

private lemma count_range_lt_eq_min (B b : ℕ) :
    ((List.range B).filter fun t ↦ decide (t < b)).length = min B b := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, List.filter_cons,
      List.filter_nil]
    by_cases h : B < b <;> simp [h] <;> omega

private lemma pclamp [Finite αΓ] {bound b : α → ℕ}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hb : ComputableInPolyTime ea encodeBinaryNat b) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ min (bound x) (b x)) :=
  (hbound.count_lt (pblt (pu2b psnd) (pfst.comp hb))).of_eq fun x ↦
    count_range_lt_eq_min (bound x) (b x)

private lemma ptriIdx [Finite αΓ] {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ triIdx (f x) (g x)) :=
  (padd (pdiv (pmul (padd hf hg) (padd (padd hf hg) (pnat 1))) (pnat 2)) hf).of_eq fun x ↦
    (triIdx_def (f x) (g x)).symm

end LocalCombinators

/-! ### Section 1: Polynomial-Time `3-Partition` Reduction and Strong $\mathrm{NP}$-Hardness -/

private lemma flatMap_range_getD_encodeUnaryNat (L : List ℕ) :
    (List.range L.length).flatMap (fun j ↦ encodeUnaryNat (L.getD j 0)) =
      encodeUnaryNatList L := by
  rw [encodeUnaryNatList_def]
  have hmap : (List.range L.length).map (fun j ↦ L.getD j 0) = L := by
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    simp only [List.getElem_map, List.getElem_range]
    have hi' : i < L.length := by simpa using hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
  conv_rhs => rw [← hmap, List.flatMap_map]

private lemma flatMap_replicate_eq_flatMap_range {α : Type*} (m : ℕ) (v : ℕ) (f : ℕ → List α) :
    (List.replicate m v).flatMap f = (List.range m).flatMap fun _ ↦ f v := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.flatMap_cons, List.range_succ, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, ← ih]
    clear ih
    induction m with
    | zero => simp
    | succ k ihk =>
      rw [List.replicate_succ, List.flatMap_cons, List.append_assoc, ihk]

private lemma encodeUnaryNatList_greedyValTable (k T : ℕ) :
    encodeUnaryNatList (greedyValTable k T) =
      (List.range (k * T + 1)).flatMap fun s ↦
        (List.range (s + 1)).flatMap fun _ ↦ encodeUnaryNat (greedyVal k T s) := by
  rw [encodeUnaryNatList_def, greedyValTable_def, List.flatMap_assoc]
  exact List.flatMap_congr fun s _ ↦
    flatMap_replicate_eq_flatMap_range (s + 1) (greedyVal k T s) encodeUnaryNat

private lemma encodeUnaryNatList_replicate_zero (m : ℕ) :
    encodeUnaryNatList (List.replicate m 0) = List.replicate m false := by
  induction m with
  | zero => simp [encodeUnaryNatList_nil]
  | succ m ih =>
    rw [List.replicate_succ, encodeUnaryNatList_cons, ih, List.replicate_succ]
    rfl

/-- The reduction `threePartitionToDetermineWeight` is computable in polynomial time under
`(encodeUnaryThreePartition, encodeUnaryDetermineWeight)`. -/
theorem computableInPolyTime_threePartitionToDetermineWeight :
    ComputableInPolyTime encodeUnaryThreePartition encodeUnaryDetermineWeight
      threePartitionToDetermineWeight := by
  let eid := (id : List Bool → List Bool)
  let encP := encodeProdList encodeUnaryThreePartition unaryUnit
  have hList : ComputableInPolyTime encodeUnaryThreePartition encodeUnaryNatList
      ThreePartitionInstance.toNatList := (computableInPolyTime_id eid).reencode fun _ ↦ rfl
  have hk : ComputableInPolyTime encodeUnaryThreePartition unaryUnit (fun I ↦ I.numTriples) :=
    ((hList.prodMk (pnat 0)).comp computableInPolyTime_getD_unaryNatList).of_eq fun _ ↦ rfl
  have hT : ComputableInPolyTime encodeUnaryThreePartition unaryUnit (fun I ↦ I.bound) :=
    ((hList.prodMk (pnat 1)).comp computableInPolyTime_getD_unaryNatList).of_eq fun _ ↦ rfl
  have hLen : ComputableInPolyTime encodeUnaryThreePartition unaryUnit
      (fun I ↦ I.items.length) :=
    (psub (hList.comp computableInPolyTime_length_unaryNatList) (pnat 2)).of_eq fun I ↦ by
      simp [ThreePartitionInstance.toNatList_def]
  have hItemAt : ComputableInPolyTime encP unaryUnit (fun p ↦ p.1.items.getD p.2 0) :=
    (((pfst.comp hList).prodMk (padd psnd (pnat 2))).comp
      computableInPolyTime_getD_unaryNatList).of_eq fun ⟨I, j⟩ ↦ by
      simp [ThreePartitionInstance.toNatList_def]
  have hItemsEnc : ComputableInPolyTime encodeUnaryThreePartition eid
      (fun I ↦ encodeUnaryNatList I.items) :=
    (hLen.build_flatMap_bool (hItemAt.comp computableInPolyTime_encodeUnaryNat)).of_eq fun I ↦
      flatMap_range_getD_encodeUnaryNat I.items
  have hItemsSum : ComputableInPolyTime encodeUnaryThreePartition unaryUnit
      (fun I ↦ I.items.sum) :=
    (psub (hItemsEnc.comp (computableInPolyTime_length eid)) hLen).of_eq fun I ↦ by
      dsimp only [Function.comp_apply, eid, id_eq]
      rw [length_encodeUnaryNatList]; omega
  have hPhi : ComputableInPolyTime encodeUnaryThreePartition unaryUnit
      (fun I ↦ I.numTriples * I.bound) := pmul hk hT
  have hTriSize : ComputableInPolyTime encodeUnaryThreePartition unaryUnit
      (fun I ↦ triGridSize (I.numTriples * I.bound)) :=
    (pdiv (pmul (padd hPhi (pnat 1)) (padd hPhi (pnat 2))) (pnat 2)).of_eq fun I ↦
      (triGridSize_def (I.numTriples * I.bound)).symm
  have hLenEq := peq hLen (pmul (pnat 3) hk)
  have hItemOk : ComputableInPolyTime encP encodeBool
      (fun p ↦ decide (0 < p.1.items.getD p.2 0) &&
        decide (p.1.bound < 4 * p.1.items.getD p.2 0) &&
        decide (2 * p.1.items.getD p.2 0 < p.1.bound)) :=
    ((plt (pnat 0) hItemAt).and (plt (pfst.comp hT) (pmul (pnat 4) hItemAt))).and
      (plt (pmul (pnat 2) hItemAt) (pfst.comp hT))
  have hAllBounds := hLen.forall_lt hItemOk
  have hSumEq := peq hItemsSum hPhi
  have hWF : ComputableInPolyTime encodeUnaryThreePartition encodeBool
      (fun I ↦ decide I.IsWellFormed) := by
    refine ((hLenEq.and hAllBounds).and hSumEq).of_eq fun I ↦ ?_
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      ThreePartitionInstance.isWellFormed_iff]
    constructor
    · rintro ⟨⟨hlen, hall⟩, hsum⟩
      refine ⟨hlen, fun a ha ↦ ?_, hsum⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      have h := hall j hj
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at h
      exact ⟨h.1.1, h.1.2, h.2⟩
    · rintro ⟨hlen, hall, hsum⟩
      refine ⟨⟨hlen, fun j hj ↦ ?_⟩, hsum⟩
      have h := hall (I.items[j]'hj) (List.getElem_mem hj)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  have hGreedy : ComputableInPolyTime encP unaryUnit
      (fun p ↦ greedyVal p.1.numTriples p.1.bound p.2) := by
    have hkP : ComputableInPolyTime encP unaryUnit (fun p ↦ p.1.numTriples) := pfst.comp hk
    have hTP : ComputableInPolyTime encP unaryUnit (fun p ↦ p.1.bound) := pfst.comp hT
    let hq := pdiv psnd hTP
    let hr := pmod psnd hTP
    have h1 := pdiv (pmul hq (psub (padd (pmul (pnat 2) hkP) (pnat 1)) hq)) (pnat 2)
    exact (padd (pmul hTP h1) (pmul hr (psub hkP hq))).of_eq fun p ↦
      (greedyVal_def p.1.numTriples p.1.bound p.2).symm
  have hValPosEnc : ComputableInPolyTime encodeUnaryThreePartition eid
      (fun I ↦ encodeUnaryNatList (greedyValTable I.numTriples I.bound)) :=
    ((padd hPhi (pnat 1)).build_flatMap_bool
      ((padd psnd (pnat 1)).build_flatMap_bool
        (pfst.comp (hGreedy.comp computableInPolyTime_encodeUnaryNat)))).of_eq fun I ↦
      (encodeUnaryNatList_greedyValTable I.numTriples I.bound).symm
  have hValNegEnc : ComputableInPolyTime encodeUnaryThreePartition eid
      (fun I ↦ encodeUnaryNatList (List.replicate (triGridSize (I.numTriples * I.bound)) 0)) :=
    ((hTriSize.prodMk (pconst (eb := encodeBool) false)).comp
      computableInPolyTime_list_replicate).of_eq fun I ↦
      (encodeUnaryNatList_replicate_zero (triGridSize (I.numTriples * I.bound))).symm
  have hCore : ComputableInPolyTime encodeUnaryThreePartition eid
      (fun I ↦ encodeUnaryDetermineWeight (threePartitionCoreDetermineWeight I)) := by
    have h0 := hPhi.comp computableInPolyTime_encodeUnaryNat
    have h1 := hLen.comp computableInPolyTime_encodeUnaryNat
    have h2 := hTriSize.comp computableInPolyTime_encodeUnaryNat
    refine (papp h0 (papp h1 (papp h2 (papp hItemsEnc (papp hValPosEnc hValNegEnc))))).of_eq
      fun I ↦ ?_
    simp only [encodeUnaryDetermineWeight_def, DetermineWeightInstance.toNatList_def,
      threePartitionCoreDetermineWeight_def, length_greedyValTable, encodeUnaryNatList_cons,
      encodeUnaryNatList_append, List.append_assoc]
    rfl
  refine (ComputableInPolyTime.ite hWF
    (ComputableInPolyTime.ite (peq hk (pnat 0))
      (pconst (eb := eid) (encodeUnaryDetermineWeight yesWitnessDetermineWeight))
      hCore)
    (pconst (eb := eid) (encodeUnaryDetermineWeight noWitnessDetermineWeight))).of_encode_eq
    fun I ↦ ?_
  rw [threePartitionToDetermineWeight_def]
  by_cases hwf : I.IsWellFormed
  · simp only [hwf, decide_true, ↓reduceIte]
    by_cases hm0 : I.numTriples = 0 <;> simp [hm0]
  · simp only [hwf, decide_false, Bool.false_eq_true, ↓reduceIte]

/-- `threePartitionLanguage` is polynomial-time many-one reducible to `determineWeightLanguage`
under `(encodeUnaryThreePartition, encodeUnaryDetermineWeight)`. -/
theorem polyTimeManyOneReducible_threePartition_determineWeight :
    PolyTimeManyOneReducible encodeUnaryThreePartition encodeUnaryDetermineWeight
      threePartitionLanguage determineWeightLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨threePartitionToDetermineWeight, computableInPolyTime_threePartitionToDetermineWeight,
      fun I ↦ (threePartitionToDetermineWeight_mem_iff I).symm⟩

/-- `determineWeightLanguage` is strongly $\mathrm{NP}$-hard under `encodeUnaryDetermineWeight`. -/
theorem determineWeightLanguage_isStronglyNPHard :
    IsStronglyNPHard encodeUnaryDetermineWeight determineWeightLanguage :=
  IsStronglyNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_threePartition.trans
      polyTimeManyOneReducible_threePartition_determineWeight)

/-! ### Section 2: Algebraic-Certificate Verifier and Membership in $\mathrm{NP}$ -/

private def dwPhiClamp (I : DetermineWeightInstance) : ℕ :=
  min I.toNatList.length I.totalSupply

private def dwValPosAt (I : DetermineWeightInstance) (idx : ℕ) : ℕ :=
  I.toNatList.getD (3 + I.supplies.length + idx) 0

private def dwValNegAt (I : DetermineWeightInstance) (idx : ℕ) : ℕ :=
  I.toNatList.getD (3 + I.supplies.length + I.valPos.length + idx) 0

private def dwSumLe (I : DetermineWeightInstance) (u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄ : ℕ) : Bool :=
  let p₁ := dwValPosAt I (triIdx u₁ v₁)
  let q₁ := dwValNegAt I (triIdx u₁ v₁)
  let p₂ := dwValPosAt I (triIdx u₂ v₂)
  let q₂ := dwValNegAt I (triIdx u₂ v₂)
  let p₃ := dwValPosAt I (triIdx u₃ v₃)
  let q₃ := dwValNegAt I (triIdx u₃ v₃)
  let p₄ := dwValPosAt I (triIdx u₄ v₄)
  let q₄ := dwValNegAt I (triIdx u₄ v₄)
  decide (p₁ + p₂ + q₃ + q₄ ≤ p₃ + p₄ + q₁ + q₂)

private def dwLocalIneqAt (I : DetermineWeightInstance) (k h : ℕ) : Bool :=
  dwSumLe I k h (k + 1) (h + 1) (k + 1) h k (h + 1) &&
  dwSumLe I k (h + 1) (k + 2) h (k + 1) (h + 1) (k + 1) h &&
  dwSumLe I (k + 1) h k (h + 2) (k + 1) (h + 1) k (h + 1)

private def dwDiffEq (I : DetermineWeightInstance) (u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄ : ℕ) : Bool :=
  let p₁ := dwValPosAt I (triIdx u₁ v₁)
  let q₁ := dwValNegAt I (triIdx u₁ v₁)
  let p₂ := dwValPosAt I (triIdx u₂ v₂)
  let q₂ := dwValNegAt I (triIdx u₂ v₂)
  let p₃ := dwValPosAt I (triIdx u₃ v₃)
  let q₃ := dwValNegAt I (triIdx u₃ v₃)
  let p₄ := dwValPosAt I (triIdx u₄ v₄)
  let q₄ := dwValNegAt I (triIdx u₄ v₄)
  decide (p₁ + q₂ + q₃ + p₄ = p₃ + q₄ + q₁ + p₂)

private def dwLowerEqLower (I : DetermineWeightInstance) (a₁ b₁ a₂ b₂ : ℕ) : Bool :=
  dwDiffEq I (a₁ + 1) b₁ a₁ b₁ (a₂ + 1) b₂ a₂ b₂ &&
  dwDiffEq I a₁ (b₁ + 1) a₁ b₁ a₂ (b₂ + 1) a₂ b₂

private def dwUpperEqLower (I : DetermineWeightInstance) (a₁ b₁ a₂ b₂ : ℕ) : Bool :=
  dwDiffEq I (a₁ + 1) (b₁ + 1) a₁ (b₁ + 1) (a₂ + 1) b₂ a₂ b₂ &&
  dwDiffEq I (a₁ + 1) (b₁ + 1) (a₁ + 1) b₁ a₂ (b₂ + 1) a₂ b₂

private lemma dwList_poly :
    ComputableInPolyTime encodeBinaryDetermineWeight encodeBinaryNatList
      DetermineWeightInstance.toNatList :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun I ↦
    (encodeBinaryDetermineWeight_def I).symm

private lemma dwGetD_poly {α αΓ : Type} {ea : α → List αΓ}
    {fI : α → DetermineWeightInstance} {idx : α → ℕ}
    (hfI : ComputableInPolyTime ea encodeBinaryDetermineWeight fI)
    (hidx : ComputableInPolyTime ea unaryUnit idx) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ (fI x).toNatList.getD (idx x) 0) :=
  ((hfI.comp dwList_poly).prodMk hidx).comp computableInPolyTime_getD_binaryNatList

private lemma dwPhiClamp_poly :
    ComputableInPolyTime encodeBinaryDetermineWeight unaryUnit dwPhiClamp :=
  (pclamp (dwList_poly.comp computableInPolyTime_length_binaryNatList)
    (dwGetD_poly (computableInPolyTime_id encodeBinaryDetermineWeight) (pnat 0))).of_eq fun I ↦ by
    dsimp only [Function.comp_apply, id_eq, dwPhiClamp]
    rw [DetermineWeightInstance.toNatList_def]
    rfl

private lemma dwSupLen_poly :
    ComputableInPolyTime encodeBinaryDetermineWeight unaryUnit (fun I ↦ I.supplies.length) := by
  refine (pclamp (dwList_poly.comp computableInPolyTime_length_binaryNatList)
    (dwGetD_poly (computableInPolyTime_id encodeBinaryDetermineWeight) (pnat 1))).of_eq fun I ↦ ?_
  dsimp only [Function.comp_apply, id_eq]
  have hle : I.supplies.length ≤ I.toNatList.length := by
    rw [DetermineWeightInstance.toNatList_def]; simp; omega
  have hget : I.toNatList.getD 1 0 = I.supplies.length := by
    rw [DetermineWeightInstance.toNatList_def]; rfl
  rw [hget]
  exact min_eq_right hle

private lemma dwValPosLen_poly :
    ComputableInPolyTime encodeBinaryDetermineWeight unaryUnit (fun I ↦ I.valPos.length) := by
  refine (pclamp (dwList_poly.comp computableInPolyTime_length_binaryNatList)
    (dwGetD_poly (computableInPolyTime_id encodeBinaryDetermineWeight) (pnat 2))).of_eq fun I ↦ ?_
  dsimp only [Function.comp_apply, id_eq]
  have hle : I.valPos.length ≤ I.toNatList.length := by
    rw [DetermineWeightInstance.toNatList_def]; simp; omega
  have hget : I.toNatList.getD 2 0 = I.valPos.length := by
    rw [DetermineWeightInstance.toNatList_def]; rfl
  rw [hget]
  exact min_eq_right hle

private lemma dwValPosAt_poly {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fI : α → DetermineWeightInstance} {idx : α → ℕ}
    (hfI : ComputableInPolyTime ea encodeBinaryDetermineWeight fI)
    (hidx : ComputableInPolyTime ea unaryUnit idx) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ dwValPosAt (fI x) (idx x)) :=
  dwGetD_poly hfI (padd (padd (pnat 3) (hfI.comp dwSupLen_poly)) hidx)

private lemma dwValNegAt_poly {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fI : α → DetermineWeightInstance} {idx : α → ℕ}
    (hfI : ComputableInPolyTime ea encodeBinaryDetermineWeight fI)
    (hidx : ComputableInPolyTime ea unaryUnit idx) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ dwValNegAt (fI x) (idx x)) :=
  dwGetD_poly hfI
    (padd (padd (padd (pnat 3) (hfI.comp dwSupLen_poly)) (hfI.comp dwValPosLen_poly)) hidx)

private lemma dwSumLe_poly {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fI : α → DetermineWeightInstance} {u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄ : α → ℕ}
    (hfI : ComputableInPolyTime ea encodeBinaryDetermineWeight fI)
    (hu₁ : ComputableInPolyTime ea unaryUnit u₁) (hv₁ : ComputableInPolyTime ea unaryUnit v₁)
    (hu₂ : ComputableInPolyTime ea unaryUnit u₂) (hv₂ : ComputableInPolyTime ea unaryUnit v₂)
    (hu₃ : ComputableInPolyTime ea unaryUnit u₃) (hv₃ : ComputableInPolyTime ea unaryUnit v₃)
    (hu₄ : ComputableInPolyTime ea unaryUnit u₄) (hv₄ : ComputableInPolyTime ea unaryUnit v₄) :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ dwSumLe (fI x) (u₁ x) (v₁ x) (u₂ x) (v₂ x) (u₃ x) (v₃ x) (u₄ x) (v₄ x)) :=
  let i₁ := ptriIdx hu₁ hv₁
  let i₂ := ptriIdx hu₂ hv₂
  let i₃ := ptriIdx hu₃ hv₃
  let i₄ := ptriIdx hu₄ hv₄
  let p₁ := dwValPosAt_poly hfI i₁
  let q₁ := dwValNegAt_poly hfI i₁
  let p₂ := dwValPosAt_poly hfI i₂
  let q₂ := dwValNegAt_poly hfI i₂
  let p₃ := dwValPosAt_poly hfI i₃
  let q₃ := dwValNegAt_poly hfI i₃
  let p₄ := dwValPosAt_poly hfI i₄
  let q₄ := dwValNegAt_poly hfI i₄
  (pble (pbadd (pbadd (pbadd p₁ p₂) q₃) q₄) (pbadd (pbadd (pbadd p₃ p₄) q₁) q₂)).of_eq fun _ ↦ rfl

private lemma dwLocalIneqAt_poly {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fI : α → DetermineWeightInstance} {hk hh : α → ℕ}
    (hfI : ComputableInPolyTime ea encodeBinaryDetermineWeight fI)
    (h1 : ComputableInPolyTime ea unaryUnit hk) (h2 : ComputableInPolyTime ea unaryUnit hh) :
    ComputableInPolyTime ea encodeBool (fun x ↦ dwLocalIneqAt (fI x) (hk x) (hh x)) :=
  let hk1 := padd h1 (pnat 1)
  let hh1 := padd h2 (pnat 1)
  let hk2 := padd h1 (pnat 2)
  let hh2 := padd h2 (pnat 2)
  ((dwSumLe_poly hfI h1 h2 hk1 hh1 hk1 h2 h1 hh1).and
    (dwSumLe_poly hfI h1 hh1 hk2 h2 hk1 hh1 hk1 h2)).and
    (dwSumLe_poly hfI hk1 h2 h1 hh2 hk1 hh1 h1 hh1)

private lemma dwDiffEq_poly {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fI : α → DetermineWeightInstance} {u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄ : α → ℕ}
    (hfI : ComputableInPolyTime ea encodeBinaryDetermineWeight fI)
    (hu₁ : ComputableInPolyTime ea unaryUnit u₁) (hv₁ : ComputableInPolyTime ea unaryUnit v₁)
    (hu₂ : ComputableInPolyTime ea unaryUnit u₂) (hv₂ : ComputableInPolyTime ea unaryUnit v₂)
    (hu₃ : ComputableInPolyTime ea unaryUnit u₃) (hv₃ : ComputableInPolyTime ea unaryUnit v₃)
    (hu₄ : ComputableInPolyTime ea unaryUnit u₄) (hv₄ : ComputableInPolyTime ea unaryUnit v₄) :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ dwDiffEq (fI x) (u₁ x) (v₁ x) (u₂ x) (v₂ x) (u₃ x) (v₃ x) (u₄ x) (v₄ x)) :=
  let i₁ := ptriIdx hu₁ hv₁
  let i₂ := ptriIdx hu₂ hv₂
  let i₃ := ptriIdx hu₃ hv₃
  let i₄ := ptriIdx hu₄ hv₄
  let p₁ := dwValPosAt_poly hfI i₁
  let q₁ := dwValNegAt_poly hfI i₁
  let p₂ := dwValPosAt_poly hfI i₂
  let q₂ := dwValNegAt_poly hfI i₂
  let p₃ := dwValPosAt_poly hfI i₃
  let q₃ := dwValNegAt_poly hfI i₃
  let p₄ := dwValPosAt_poly hfI i₄
  let q₄ := dwValNegAt_poly hfI i₄
  (pbeq (pbadd (pbadd (pbadd p₁ q₂) q₃) p₄) (pbadd (pbadd (pbadd p₃ q₄) q₁) p₂)).of_eq fun _ ↦ rfl

private lemma dwLowerEqLower_poly {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fI : α → DetermineWeightInstance} {a₁ b₁ a₂ b₂ : α → ℕ}
    (hfI : ComputableInPolyTime ea encodeBinaryDetermineWeight fI)
    (ha₁ : ComputableInPolyTime ea unaryUnit a₁) (hb₁ : ComputableInPolyTime ea unaryUnit b₁)
    (ha₂ : ComputableInPolyTime ea unaryUnit a₂) (hb₂ : ComputableInPolyTime ea unaryUnit b₂) :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ dwLowerEqLower (fI x) (a₁ x) (b₁ x) (a₂ x) (b₂ x)) :=
  (dwDiffEq_poly hfI (padd ha₁ (pnat 1)) hb₁ ha₁ hb₁ (padd ha₂ (pnat 1)) hb₂ ha₂ hb₂).and
    (dwDiffEq_poly hfI ha₁ (padd hb₁ (pnat 1)) ha₁ hb₁ ha₂ (padd hb₂ (pnat 1)) ha₂ hb₂)

private lemma dwUpperEqLower_poly {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fI : α → DetermineWeightInstance} {a₁ b₁ a₂ b₂ : α → ℕ}
    (hfI : ComputableInPolyTime ea encodeBinaryDetermineWeight fI)
    (ha₁ : ComputableInPolyTime ea unaryUnit a₁) (hb₁ : ComputableInPolyTime ea unaryUnit b₁)
    (ha₂ : ComputableInPolyTime ea unaryUnit a₂) (hb₂ : ComputableInPolyTime ea unaryUnit b₂) :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ dwUpperEqLower (fI x) (a₁ x) (b₁ x) (a₂ x) (b₂ x)) :=
  let ha₁' := padd ha₁ (pnat 1)
  let hb₁' := padd hb₁ (pnat 1)
  (dwDiffEq_poly hfI ha₁' hb₁' ha₁ hb₁' (padd ha₂ (pnat 1)) hb₂ ha₂ hb₂).and
    (dwDiffEq_poly hfI ha₁' hb₁' ha₁' hb₁ ha₂ (padd hb₂ (pnat 1)) ha₂ hb₂)

private lemma dw_getD_supply (I : DetermineWeightInstance) {i : ℕ} (hi : i < I.supplies.length) :
    I.toNatList.getD (3 + i) 0 = I.supplies[i]'hi := by
  rw [DetermineWeightInstance.toNatList_def, List.getD_eq_getElem?_getD]
  have h1 : 3 + i = i + 3 := by omega
  rw [h1, List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
    List.append_assoc, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  rfl

private lemma dwValPosAt_eq (I : DetermineWeightInstance) {idx : ℕ} (h : idx < I.valPos.length) :
    dwValPosAt I idx = I.valPos.getD idx 0 := by
  simp only [dwValPosAt]
  rw [DetermineWeightInstance.toNatList_def, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  have h1 : 3 + I.supplies.length + idx = (I.supplies.length + idx) + 3 := by omega
  rw [h1, List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
    List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left h]

private lemma dwValNegAt_eq (I : DetermineWeightInstance) (idx : ℕ) :
    dwValNegAt I idx = I.valNeg.getD idx 0 := by
  simp only [dwValNegAt]
  rw [DetermineWeightInstance.toNatList_def, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  have h1 : 3 + I.supplies.length + I.valPos.length + idx =
      (I.supplies.length + I.valPos.length + idx) + 3 := by omega
  rw [h1, List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
    List.getElem?_append_right (by simp), List.length_append, Nat.add_sub_cancel_left]

private lemma dw_valFn_eq (I : DetermineWeightInstance) (hwf : I.IsWellFormed) {a b : ℕ}
    (hab : a + b ≤ I.totalSupply) :
    I.valFn (a, b) = (dwValPosAt I (triIdx a b) : ℝ) - (dwValNegAt I (triIdx a b) : ℝ) := by
  rw [DetermineWeightInstance.isWellFormed_def] at hwf
  have hlt : triIdx a b < triGridSize I.totalSupply := triIdx_lt_triGridSize hab
  rw [I.valFn_nat a b, dwValPosAt_eq I (hwf.2.2.2.1.symm ▸ hlt), dwValNegAt_eq I]

private lemma dwSumLe_iff (I : DetermineWeightInstance) (hwf : I.IsWellFormed)
    {u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄ : ℕ}
    (h₁ : u₁ + v₁ ≤ I.totalSupply) (h₂ : u₂ + v₂ ≤ I.totalSupply)
    (h₃ : u₃ + v₃ ≤ I.totalSupply) (h₄ : u₄ + v₄ ≤ I.totalSupply) :
    dwSumLe I u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄ = true ↔
      I.valFn (u₁, v₁) + I.valFn (u₂, v₂) ≤ I.valFn (u₃, v₃) + I.valFn (u₄, v₄) := by
  rw [dw_valFn_eq I hwf h₁, dw_valFn_eq I hwf h₂, dw_valFn_eq I hwf h₃, dw_valFn_eq I hwf h₄]
  simp only [dwSumLe, decide_eq_true_eq]
  constructor <;> intro h
  · have h' : ((dwValPosAt I (triIdx u₁ v₁) + dwValPosAt I (triIdx u₂ v₂) +
        dwValNegAt I (triIdx u₃ v₃) + dwValNegAt I (triIdx u₄ v₄) : ℕ) : ℝ) ≤
        ((dwValPosAt I (triIdx u₃ v₃) + dwValPosAt I (triIdx u₄ v₄) +
        dwValNegAt I (triIdx u₁ v₁) + dwValNegAt I (triIdx u₂ v₂) : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h'; linarith
  · have h' : ((dwValPosAt I (triIdx u₁ v₁) + dwValPosAt I (triIdx u₂ v₂) +
        dwValNegAt I (triIdx u₃ v₃) + dwValNegAt I (triIdx u₄ v₄) : ℕ) : ℝ) ≤
        ((dwValPosAt I (triIdx u₃ v₃) + dwValPosAt I (triIdx u₄ v₄) +
        dwValNegAt I (triIdx u₁ v₁) + dwValNegAt I (triIdx u₂ v₂) : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast h'

private lemma dwDiffEq_iff (I : DetermineWeightInstance) (hwf : I.IsWellFormed)
    {u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄ : ℕ}
    (h₁ : u₁ + v₁ ≤ I.totalSupply) (h₂ : u₂ + v₂ ≤ I.totalSupply)
    (h₃ : u₃ + v₃ ≤ I.totalSupply) (h₄ : u₄ + v₄ ≤ I.totalSupply) :
    dwDiffEq I u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄ = true ↔
      I.valFn (u₁, v₁) - I.valFn (u₂, v₂) = I.valFn (u₃, v₃) - I.valFn (u₄, v₄) := by
  rw [dw_valFn_eq I hwf h₁, dw_valFn_eq I hwf h₂, dw_valFn_eq I hwf h₃, dw_valFn_eq I hwf h₄]
  simp only [dwDiffEq, decide_eq_true_eq]
  constructor <;> intro h
  · have h' : ((dwValPosAt I (triIdx u₁ v₁) + dwValNegAt I (triIdx u₂ v₂) +
        dwValNegAt I (triIdx u₃ v₃) + dwValPosAt I (triIdx u₄ v₄) : ℕ) : ℝ) =
        ((dwValPosAt I (triIdx u₃ v₃) + dwValNegAt I (triIdx u₄ v₄) +
        dwValNegAt I (triIdx u₁ v₁) + dwValPosAt I (triIdx u₂ v₂) : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h'; linarith
  · have h' : ((dwValPosAt I (triIdx u₁ v₁) + dwValNegAt I (triIdx u₂ v₂) +
        dwValNegAt I (triIdx u₃ v₃) + dwValPosAt I (triIdx u₄ v₄) : ℕ) : ℝ) =
        ((dwValPosAt I (triIdx u₃ v₃) + dwValNegAt I (triIdx u₄ v₄) +
        dwValNegAt I (triIdx u₁ v₁) + dwValPosAt I (triIdx u₂ v₂) : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast h'

private lemma dwLowerEqLower_iff (I : DetermineWeightInstance) (hwf : I.IsWellFormed)
    {a₁ b₁ a₂ b₂ : ℕ} (h₁ : a₁ + b₁ + 1 ≤ I.totalSupply) (h₂ : a₂ + b₂ + 1 ≤ I.totalSupply) :
    dwLowerEqLower I a₁ b₁ a₂ b₂ = true ↔
      lowerTriSlope I.valFn (a₁ : ℤ) (b₁ : ℤ) = lowerTriSlope I.valFn (a₂ : ℤ) (b₂ : ℤ) := by
  simp only [dwLowerEqLower, Bool.and_eq_true, lowerTriSlope_def, delta1_def, delta2_def,
    Prod.mk.injEq]
  rw [dwDiffEq_iff I hwf (by omega) (by omega) (by omega) (by omega),
    dwDiffEq_iff I hwf (by omega) (by omega) (by omega) (by omega)]
  norm_cast

private lemma dwUpperEqLower_iff (I : DetermineWeightInstance) (hwf : I.IsWellFormed)
    {a₁ b₁ a₂ b₂ : ℕ} (h₁ : a₁ + b₁ + 2 ≤ I.totalSupply) (h₂ : a₂ + b₂ + 1 ≤ I.totalSupply) :
    dwUpperEqLower I a₁ b₁ a₂ b₂ = true ↔
      upperTriSlope I.valFn (a₁ : ℤ) (b₁ : ℤ) = lowerTriSlope I.valFn (a₂ : ℤ) (b₂ : ℤ) := by
  simp only [dwUpperEqLower, Bool.and_eq_true, upperTriSlope_def, lowerTriSlope_def, delta1_def,
    delta2_def, Prod.mk.injEq]
  rw [dwDiffEq_iff I hwf (by omega) (by omega) (by omega) (by omega),
    dwDiffEq_iff I hwf (by omega) (by omega) (by omega) (by omega)]
  norm_cast

private lemma card_filter_grid_eq_range_sq {Φ m : ℕ} (hΦ : 0 < Φ) (hm : 1 ≤ m)
    (P : ℕ → ℕ → Prop) [∀ a b, Decidable (P a b)] :
    ((List.range (Φ * Φ)).filter fun t ↦
      decide (t / Φ + t % Φ + m ≤ Φ) && decide (P (t / Φ) (t % Φ))).length =
    ((triangleGrid ((Φ : ℤ) - (m : ℤ))).filter fun x ↦ P x.1.toNat x.2.toNat).card := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  refine Finset.card_bij (fun t _ ↦ (((t / Φ : ℕ) : ℤ), ((t % Φ : ℕ) : ℤ)))
    (fun t ht ↦ ?_) (fun t₁ _ t₂ _ heq ↦ ?_) (fun x hx ↦ ?_)
  · simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq] at ht
    simp only [Finset.mem_filter, mem_triangleGrid_iff, Int.toNat_natCast]
    exact ⟨⟨Nat.cast_nonneg _, Nat.cast_nonneg _, by omega⟩, ht.2.2⟩
  · have hq : t₁ / Φ = t₂ / Φ := by
      have h1 : ((t₁ / Φ : ℕ) : ℤ) = ((t₂ / Φ : ℕ) : ℤ) := congrArg Prod.fst heq
      exact Int.ofNat.inj h1
    have hr : t₁ % Φ = t₂ % Φ := by
      have h2 : ((t₁ % Φ : ℕ) : ℤ) = ((t₂ % Φ : ℕ) : ℤ) := congrArg Prod.snd heq
      exact Int.ofNat.inj h2
    have h1 := Nat.div_add_mod t₁ Φ
    have h2 := Nat.div_add_mod t₂ Φ
    rw [hq, hr] at h1
    omega
  · simp only [Finset.mem_filter, mem_triangleGrid_iff] at hx
    rcases hx with ⟨⟨hx1, hx2, hxsum⟩, hP⟩
    have ha_lt : x.1.toNat < Φ := by omega
    have hb_lt : x.2.toNat < Φ := by omega
    have hdiv : (Φ * x.1.toNat + x.2.toNat) / Φ = x.1.toNat := by
      rw [Nat.mul_add_div hΦ, Nat.div_eq_of_lt hb_lt, add_zero]
    have hmod : (Φ * x.1.toNat + x.2.toNat) % Φ = x.2.toNat := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb_lt]
    refine ⟨Φ * x.1.toNat + x.2.toNat, ?_, ?_⟩
    · simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
        decide_eq_true_eq]
      exact ⟨by nlinarith, by rw [hdiv, hmod]; omega, by rw [hdiv, hmod]; exact hP⟩
    · rw [hdiv, hmod]
      exact Prod.ext (Int.toNat_of_nonneg hx1) (Int.toNat_of_nonneg hx2)

private lemma dw_countLower_eq (I : DetermineWeightInstance) (hwf : I.IsWellFormed)
    {a₀ b₀ : ℕ} (hlt0 : a₀ + b₀ + 1 ≤ I.totalSupply) {q : ℝ × ℝ}
    (hq : lowerTriSlope I.valFn (a₀ : ℤ) (b₀ : ℤ) = q) :
    ((List.range (I.totalSupply * I.totalSupply)).filter fun s ↦
      decide (s / I.totalSupply + s % I.totalSupply + 1 ≤ I.totalSupply) &&
        dwLowerEqLower I (s / I.totalSupply) (s % I.totalSupply) a₀ b₀).length =
    ((triangleGrid ((I.totalSupply : ℤ) - 1)).filter fun x ↦
      lowerTriSlope I.valFn x.1 x.2 = q).card := by
  classical
  have hΦpos : 0 < I.totalSupply := (DetermineWeightInstance.isWellFormed_def I ▸ hwf).1
  have hflt : ((List.range (I.totalSupply * I.totalSupply)).filter fun s ↦
      decide (s / I.totalSupply + s % I.totalSupply + 1 ≤ I.totalSupply) &&
        dwLowerEqLower I (s / I.totalSupply) (s % I.totalSupply) a₀ b₀) =
      ((List.range (I.totalSupply * I.totalSupply)).filter fun s ↦
        decide (s / I.totalSupply + s % I.totalSupply + 1 ≤ I.totalSupply) &&
          decide (lowerTriSlope I.valFn (s / I.totalSupply : ℕ) (s % I.totalSupply : ℕ) = q)) := by
    refine List.filter_congr fun s _ ↦ ?_
    by_cases hs : s / I.totalSupply + s % I.totalSupply + 1 ≤ I.totalSupply
    · simp only [hs, decide_true, Bool.true_and]
      exact Bool.eq_iff_iff.mpr ((dwLowerEqLower_iff I hwf hs hlt0).trans (by rw [hq]; simp))
    · simp [hs]
  rw [hflt]
  have hgrid := card_filter_grid_eq_range_sq (Φ := I.totalSupply) (m := 1) hΦpos (by decide)
    (fun a b ↦ lowerTriSlope I.valFn (a : ℤ) (b : ℤ) = q)
  rw [hgrid]
  congr 1; ext x; simp only [Finset.mem_filter, mem_triangleGrid_iff, Nat.cast_one]
  constructor <;> rintro ⟨hx, hp⟩ <;> refine ⟨hx, ?_⟩
  · rwa [Int.toNat_of_nonneg hx.1, Int.toNat_of_nonneg hx.2.1] at hp
  · rwa [Int.toNat_of_nonneg hx.1, Int.toNat_of_nonneg hx.2.1]

private lemma dw_countUpper_eq (I : DetermineWeightInstance) (hwf : I.IsWellFormed)
    {a₀ b₀ : ℕ} (hlt0 : a₀ + b₀ + 1 ≤ I.totalSupply) {q : ℝ × ℝ}
    (hq : lowerTriSlope I.valFn (a₀ : ℤ) (b₀ : ℤ) = q) :
    ((List.range (I.totalSupply * I.totalSupply)).filter fun s ↦
      decide (s / I.totalSupply + s % I.totalSupply + 2 ≤ I.totalSupply) &&
        dwUpperEqLower I (s / I.totalSupply) (s % I.totalSupply) a₀ b₀).length =
    ((triangleGrid ((I.totalSupply : ℤ) - 2)).filter fun x ↦
      upperTriSlope I.valFn x.1 x.2 = q).card := by
  classical
  have hΦpos : 0 < I.totalSupply := (DetermineWeightInstance.isWellFormed_def I ▸ hwf).1
  have hflt : ((List.range (I.totalSupply * I.totalSupply)).filter fun s ↦
      decide (s / I.totalSupply + s % I.totalSupply + 2 ≤ I.totalSupply) &&
        dwUpperEqLower I (s / I.totalSupply) (s % I.totalSupply) a₀ b₀) =
      ((List.range (I.totalSupply * I.totalSupply)).filter fun s ↦
        decide (s / I.totalSupply + s % I.totalSupply + 2 ≤ I.totalSupply) &&
          decide (upperTriSlope I.valFn (s / I.totalSupply : ℕ) (s % I.totalSupply : ℕ) = q)) := by
    refine List.filter_congr fun s _ ↦ ?_
    by_cases hs : s / I.totalSupply + s % I.totalSupply + 2 ≤ I.totalSupply
    · simp only [hs, decide_true, Bool.true_and]
      exact Bool.eq_iff_iff.mpr ((dwUpperEqLower_iff I hwf hs hlt0).trans (by rw [hq]; simp))
    · simp [hs]
  rw [hflt]
  have hgrid := card_filter_grid_eq_range_sq (Φ := I.totalSupply) (m := 2) hΦpos (by decide)
    (fun a b ↦ upperTriSlope I.valFn (a : ℤ) (b : ℤ) = q)
  rw [hgrid]
  congr 1; ext x; simp only [Finset.mem_filter, mem_triangleGrid_iff, Nat.cast_ofNat]
  constructor <;> rintro ⟨hx, hp⟩ <;> refine ⟨hx, ?_⟩
  · rwa [Int.toNat_of_nonneg hx.1, Int.toNat_of_nonneg hx.2.1] at hp
  · rwa [Int.toNat_of_nonneg hx.1, Int.toNat_of_nonneg hx.2.1]

private lemma list_sum_map_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_singleton, ih, Finset.sum_range_succ]

private lemma dw_sumSupplyMatch_eq (I : DetermineWeightInstance) (hwf : I.IsWellFormed)
    (wBits : List Bool) (w : Fin I.supplies.length → ℝ × ℝ)
    (hbound : ∀ i : Fin I.supplies.length,
      nthUnaryToken wBits (2 * i.1) + nthUnaryToken wBits (2 * i.1 + 1) + 1 ≤ I.totalSupply)
    (hslope : ∀ i : Fin I.supplies.length,
      lowerTriSlope I.valFn (nthUnaryToken wBits (2 * i.1) : ℤ)
        (nthUnaryToken wBits (2 * i.1 + 1) : ℤ) = w i)
    {a₀ b₀ : ℕ} (hlt0 : a₀ + b₀ + 1 ≤ I.totalSupply) {q : ℝ × ℝ}
    (hq : lowerTriSlope I.valFn (a₀ : ℤ) (b₀ : ℤ) = q) :
    ((List.range I.supplies.length).map fun i ↦
      if dwLowerEqLower I (nthUnaryToken wBits (2 * i))
          (nthUnaryToken wBits (2 * i + 1)) a₀ b₀ = true then
        I.toNatList.getD (3 + i) 0 else 0).sum =
    ∑ i : Fin I.supplies.length, if q = w i then I.supplies[i.1] else 0 := by
  classical
  rw [list_sum_map_range, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dw_getD_supply I i.2]
  by_cases hqw : q = w i
  · have hdw : dwLowerEqLower I (nthUnaryToken wBits (2 * i.1))
        (nthUnaryToken wBits (2 * i.1 + 1)) a₀ b₀ = true :=
      (dwLowerEqLower_iff I hwf (hbound i) hlt0).mpr ((hslope i).trans (hqw.symm.trans hq.symm))
    simp [hdw, hqw]
  · have hdw : dwLowerEqLower I (nthUnaryToken wBits (2 * i.1))
        (nthUnaryToken wBits (2 * i.1 + 1)) a₀ b₀ ≠ true := fun h ↦
      hqw (((hslope i).symm.trans ((dwLowerEqLower_iff I hwf (hbound i) hlt0).mp h)).trans hq).symm
    simp [hdw, hqw]

private lemma witness_tokens_getD (n : ℕ) (a b : Fin n → ℕ) :
    let wList := (List.range n).flatMap fun i ↦ if hi : i < n then [a ⟨i, hi⟩, b ⟨i, hi⟩] else []
    wList.length = 2 * n ∧
    wList.sum = ∑ i : Fin n, (a i + b i) ∧
    (∀ i : Fin n, wList.getD (2 * i.1) 0 = a i ∧ wList.getD (2 * i.1 + 1) 0 = b i) := by
  intro wList
  have haux : ∀ (k : ℕ) (hk : k ≤ n),
      let L := (List.range k).flatMap fun i ↦ if hi : i < n then [a ⟨i, hi⟩, b ⟨i, hi⟩] else []
      L.length = 2 * k ∧
      L.sum = ∑ i ∈ Finset.range k, (if hi : i < n then a ⟨i, hi⟩ + b ⟨i, hi⟩ else 0) ∧
      (∀ (i : ℕ) (hi : i < k),
        L.getD (2 * i) 0 = a ⟨i, lt_of_lt_of_le hi hk⟩ ∧
        L.getD (2 * i + 1) 0 = b ⟨i, lt_of_lt_of_le hi hk⟩) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨hlen, hsum, hget⟩ := ih (by omega)
      have hkn : k < n := by omega
      have hstep : ((List.range (k + 1)).flatMap fun i ↦
          if hi : i < n then [a ⟨i, hi⟩, b ⟨i, hi⟩] else []) =
          ((List.range k).flatMap fun i ↦ if hi : i < n then [a ⟨i, hi⟩, b ⟨i, hi⟩] else []) ++
          [a ⟨k, hkn⟩, b ⟨k, hkn⟩] := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
        simp only [hkn, ↓reduceDIte]
      refine ⟨?_, ?_, ?_⟩
      · rw [hstep, List.length_append, hlen]; simp; omega
      · rw [hstep, List.sum_append, hsum, Finset.sum_range_succ]
        simp only [hkn, ↓reduceDIte, List.sum_cons, List.sum_nil, add_zero]
      · intro i hi
        rw [hstep]
        by_cases hik : i < k
        · have h1 : 2 * i < ((List.range k).flatMap fun j ↦
              if hj : j < n then [a ⟨j, hj⟩, b ⟨j, hj⟩] else []).length := by omega
          have h2 : 2 * i + 1 < ((List.range k).flatMap fun j ↦
              if hj : j < n then [a ⟨j, hj⟩, b ⟨j, hj⟩] else []).length := by omega
          refine ⟨?_, ?_⟩
          · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h1,
              ← List.getD_eq_getElem?_getD]
            exact (hget i hik).1
          · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h2,
              ← List.getD_eq_getElem?_getD]
            exact (hget i hik).2
        · have hik_eq : i = k := by omega
          subst hik_eq
          refine ⟨?_, ?_⟩
          · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen,
              Nat.sub_self]
            simp
          · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen,
              show 2 * i + 1 - 2 * i = 1 by omega]
            simp
  obtain ⟨hlen, hsum, hget⟩ := haux n le_rfl
  refine ⟨hlen, ?_, fun i ↦ hget i.1 i.2⟩
  rw [hsum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ by simp [i.2]

private def dwVerify (I : DetermineWeightInstance) (wBits : List Bool) : Bool :=
  let Φ := dwPhiClamp I
  let n := I.supplies.length
  let m := I.valPos.length
  let Φ2 := Φ * Φ
  let cWF :=
    decide (Φ = I.toNatList.getD 0 0) &&
    decide (0 < Φ) &&
    decide (m = triGridSize Φ) &&
    decide (I.toNatList.length = 3 + n + m + triGridSize Φ) &&
    ((List.range n).all fun i ↦ decide (0 < I.toNatList.getD (3 + i) 0)) &&
    decide (((List.range n).map fun i ↦ I.toNatList.getD (3 + i) 0).sum = I.toNatList.getD 0 0)
  let cValZero := decide (dwValPosAt I 0 = dwValNegAt I 0)
  let cLocal := (List.range Φ2).all fun t ↦
    !(decide (t / Φ + t % Φ + 2 ≤ Φ)) || dwLocalIneqAt I (t / Φ) (t % Φ)
  let cWit := (List.range n).all fun i ↦
    decide (nthUnaryToken wBits (2 * i) + nthUnaryToken wBits (2 * i + 1) + 1 ≤ Φ)
  let cLowerMatch := (List.range Φ2).all fun t ↦
    !(decide (t / Φ + t % Φ + 1 ≤ Φ)) ||
      decide (
        ((List.range Φ2).filter fun s ↦
          decide (s / Φ + s % Φ + 1 ≤ Φ) &&
            dwLowerEqLower I (s / Φ) (s % Φ) (t / Φ) (t % Φ)).length =
        ((List.range Φ2).filter fun s ↦
          decide (s / Φ + s % Φ + 2 ≤ Φ) &&
            dwUpperEqLower I (s / Φ) (s % Φ) (t / Φ) (t % Φ)).length +
        ((List.range n).map fun i ↦
          if dwLowerEqLower I (nthUnaryToken wBits (2 * i))
              (nthUnaryToken wBits (2 * i + 1)) (t / Φ) (t % Φ) = true then
            I.toNatList.getD (3 + i) 0
          else 0).sum)
  let cUpperCover := (List.range Φ2).all fun t ↦
    !(decide (t / Φ + t % Φ + 2 ≤ Φ)) ||
      ((List.range Φ2).any fun s ↦
        decide (s / Φ + s % Φ + 1 ≤ Φ) &&
          dwUpperEqLower I (t / Φ) (t % Φ) (s / Φ) (s % Φ))
  ((((cWF && cValZero) && cLocal) && cWit) && cLowerMatch) && cUpperCover

private lemma dwVerify_poly :
    ComputableInPolyTime (encodeProdList encodeBinaryDetermineWeight (id : List Bool → List Bool))
      encodeBool (fun p ↦ dwVerify p.1 p.2) := by
  let eid := (id : List Bool → List Bool)
  let enc := encodeProdList encodeBinaryDetermineWeight eid
  let encU := encodeProdList enc unaryUnit
  let encUU := encodeProdList encU unaryUnit
  have hI : ComputableInPolyTime enc encodeBinaryDetermineWeight Prod.fst := pfst
  have hIU : ComputableInPolyTime encU encodeBinaryDetermineWeight (fun q ↦ q.1.1) := pfst.comp hI
  have hIUU : ComputableInPolyTime encUU encodeBinaryDetermineWeight (fun r ↦ r.1.1.1) :=
    pfst.comp hIU
  have hL : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.toNatList.length) :=
    (hI.comp dwList_poly).comp computableInPolyTime_length_binaryNatList
  have hPhi : ComputableInPolyTime enc unaryUnit (fun p ↦ dwPhiClamp p.1) :=
    hI.comp dwPhiClamp_poly
  have hn : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.supplies.length) :=
    hI.comp dwSupLen_poly
  have hm : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.valPos.length) :=
    hI.comp dwValPosLen_poly
  have hPhiSq : ComputableInPolyTime enc unaryUnit (fun p ↦ dwPhiClamp p.1 * dwPhiClamp p.1) :=
    pmul hPhi hPhi
  have hPhiBin : ComputableInPolyTime enc encodeBinaryNat (fun p ↦ p.1.toNatList.getD 0 0) :=
    dwGetD_poly hI (pnat 0)
  have hTriSize : ComputableInPolyTime enc unaryUnit (fun p ↦ triGridSize (dwPhiClamp p.1)) :=
    (pdiv (pmul (padd hPhi (pnat 1)) (padd hPhi (pnat 2))) (pnat 2)).of_eq fun p ↦
      (triGridSize_def (dwPhiClamp p.1)).symm
  have cPhiEq := pbeq (pu2b hPhi) hPhiBin
  have cPhiPos := plt (pnat 0) hPhi
  have cValPosLen := peq hm hTriSize
  have cValNegLen := peq hL (padd (padd (padd (pnat 3) hn) hm) hTriSize)
  have hSupAtU : ComputableInPolyTime encU encodeBinaryNat
      (fun q ↦ q.1.1.toNatList.getD (3 + q.2) 0) :=
    dwGetD_poly hIU (padd (pnat 3) psnd)
  have cSupPos := hn.forall_lt (pblt (pconst (eb := encodeBinaryNat) 0) hSupAtU)
  have hSupSum := (hn.build_binaryNatList hSupAtU).comp computableInPolyTime_sum_binaryNatList
  have cSupSum := pbeq hSupSum hPhiBin
  have cWF := ((((cPhiEq.and cPhiPos).and cValPosLen).and cValNegLen).and cSupPos).and cSupSum
  have cValZero := pbeq (dwValPosAt_poly hI (pnat 0)) (dwValNegAt_poly hI (pnat 0))
  have hPhiU : ComputableInPolyTime encU unaryUnit (fun q ↦ dwPhiClamp q.1.1) := pfst.comp hPhi
  have hAk := pdiv psnd hPhiU
  have hBh := pmod psnd hPhiU
  have cLocal := hPhiSq.forall_lt
    ((ple (padd (padd hAk hBh) (pnat 2)) hPhiU).not.or (dwLocalIneqAt_poly hIU hAk hBh))
  have hWitA : ComputableInPolyTime encU unaryUnit
      (fun q ↦ nthUnaryToken q.1.2 (2 * q.2)) :=
    ((pfst.comp psnd).prodMk (pmul (pnat 2) psnd)).comp computableInPolyTime_nthUnaryToken
  have hWitB : ComputableInPolyTime encU unaryUnit
      (fun q ↦ nthUnaryToken q.1.2 (2 * q.2 + 1)) :=
    ((pfst.comp psnd).prodMk (padd (pmul (pnat 2) psnd) (pnat 1))).comp
      computableInPolyTime_nthUnaryToken
  have cWit := hn.forall_lt (ple (padd (padd hWitA hWitB) (pnat 1)) hPhiU)
  have hPhiUU : ComputableInPolyTime encUU unaryUnit (fun r ↦ dwPhiClamp r.1.1.1) :=
    pfst.comp hPhiU
  have hA0 : ComputableInPolyTime encUU unaryUnit (fun r ↦ r.1.2 / dwPhiClamp r.1.1.1) :=
    pfst.comp hAk
  have hB0 : ComputableInPolyTime encUU unaryUnit (fun r ↦ r.1.2 % dwPhiClamp r.1.1.1) :=
    pfst.comp hBh
  have hA2 : ComputableInPolyTime encUU unaryUnit (fun r ↦ r.2 / dwPhiClamp r.1.1.1) :=
    pdiv psnd hPhiUU
  have hB2 : ComputableInPolyTime encUU unaryUnit (fun r ↦ r.2 % dwPhiClamp r.1.1.1) :=
    pmod psnd hPhiUU
  have hCntL := (pfst.comp hPhiSq).count_lt
    ((ple (padd (padd hA2 hB2) (pnat 1)) hPhiUU).and
      (dwLowerEqLower_poly hIUU hA2 hB2 hA0 hB0))
  have hCntU := (pfst.comp hPhiSq).count_lt
    ((ple (padd (padd hA2 hB2) (pnat 2)) hPhiUU).and
      (dwUpperEqLower_poly hIUU hA2 hB2 hA0 hB0))
  have hWitAUU : ComputableInPolyTime encUU unaryUnit
      (fun r ↦ nthUnaryToken r.1.1.2 (2 * r.2)) :=
    (((pfst.comp pfst).comp psnd).prodMk (pmul (pnat 2) psnd)).comp
      computableInPolyTime_nthUnaryToken
  have hWitBUU : ComputableInPolyTime encUU unaryUnit
      (fun r ↦ nthUnaryToken r.1.1.2 (2 * r.2 + 1)) :=
    (((pfst.comp pfst).comp psnd).prodMk (padd (pmul (pnat 2) psnd) (pnat 1))).comp
      computableInPolyTime_nthUnaryToken
  have hHitWit := dwLowerEqLower_poly hIUU hWitAUU hWitBUU hA0 hB0
  have hSupAtUU := dwGetD_poly hIUU (padd (pnat 3) psnd)
  have hSupTerm := ComputableInPolyTime.ite hHitWit hSupAtUU (pconst (eb := encodeBinaryNat) 0)
  have hSupMatchSum := ((pfst.comp hn).build_binaryNatList hSupTerm).comp
    computableInPolyTime_sum_binaryNatList
  have cLowerMatch := hPhiSq.forall_lt
    ((ple (padd (padd hAk hBh) (pnat 1)) hPhiU).not.or
      (pbeq (pu2b hCntL) (pbadd (pu2b hCntU) hSupMatchSum)))
  have hExLower := (pfst.comp hPhiSq).exists_lt
    ((ple (padd (padd hA2 hB2) (pnat 1)) hPhiUU).and
      (dwUpperEqLower_poly hIUU hA0 hB0 hA2 hB2))
  have cUpperCover := hPhiSq.forall_lt
    ((ple (padd (padd hAk hBh) (pnat 2)) hPhiU).not.or hExLower)
  exact (((((cWF.and cValZero).and cLocal).and cWit).and cLowerMatch).and cUpperCover).of_eq
    fun _ ↦ rfl

private lemma dw_map_supplies (I : DetermineWeightInstance) :
    (List.range I.supplies.length).map (fun i ↦ I.toNatList.getD (3 + i) 0) = I.supplies := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [List.getElem_map, List.getElem_range]
  exact dw_getD_supply I (by simpa using hi)

private lemma dwVerify_complete (I : DetermineWeightInstance)
    (hmem : I ∈ determineWeightLanguage) :
    ∃ wBits : List Bool,
      wBits.length ≤ (Polynomial.X ^ 2 : Polynomial ℕ).eval (encodeBinaryDetermineWeight I).length ∧
      dwVerify I wBits = true := by
  rw [mem_determineWeightLanguage_iff, DetermineWeightInstance.hasWeightRep_def] at hmem
  obtain ⟨hwf, hpos, w, hval_eq⟩ := hmem
  have hwf' := DetermineWeightInstance.isWellFormed_def I ▸ hwf
  have hΦpos : 0 < I.totalSupply := hwf'.1
  have hΦposZ : (0 : ℤ) < (I.totalSupply : ℤ) := Nat.cast_pos.mpr hΦpos
  have hΦ_eq : dwPhiClamp I = I.totalSupply := by
    have h1 := lt_triGridSize I.totalSupply
    rw [← hwf'.2.2.2.1] at h1
    have hlt : I.totalSupply < I.toNatList.length := by
      rw [DetermineWeightInstance.toNatList_def]
      simp only [List.length_cons, List.length_append]; omega
    exact min_eq_right hlt.le
  have hget0 : I.toNatList.getD 0 0 = I.totalSupply := by
    rw [DetermineWeightInstance.toNatList_def]; rfl
  let R := I.mkRep hpos w
  have hRtot : R.totalSupply = I.totalSupply := by
    rw [I.mkRep_totalSupply hpos w]; exact hwf'.2.2.1
  have hRtotZ : (R.totalSupply : ℤ) = (I.totalSupply : ℤ) := by exact_mod_cast hRtot
  have hf_mc : IsMNaturalConcave (I.totalSupply : ℤ) I.valFn :=
    isMNaturalConcave_congr (hRtotZ ▸ R.isMNaturalConcave_valuation)
      fun x hx ↦ (hval_eq x hx).symm
  have hloc : SatisfiesLocalMNaturalIneq (I.totalSupply : ℤ) I.valFn :=
    (isMNaturalConcave_iff_satisfiesLocalMNaturalIneq _ _).mp hf_mc
  have hf0 : I.valFn (0, 0) = 0 := by
    rw [hval_eq (0, 0) (mem_triangleGrid_iff.mpr ⟨le_rfl, le_rfl, by omega⟩), R.valuation_zero]
  have htype_all : ∀ q : ℝ × ℝ,
      (((triangleGrid ((I.totalSupply : ℤ) - 1)).filter fun x ↦
          lowerTriSlope I.valFn x.1 x.2 = q).card : ℤ) -
      (((triangleGrid ((I.totalSupply : ℤ) - 2)).filter fun x ↦
          upperTriSlope I.valFn x.1 x.2 = q).card : ℤ) =
      ∑ i : Fin I.supplies.length, if q = w i then (I.supplies[i.1] : ℤ) else 0 := fun q ↦ by
    have hm_eq : maximizerFinset (I.totalSupply : ℤ) I.valFn q =
        maximizerFinset (R.totalSupply : ℤ) R.valuation q := by
      rw [hRtotZ]; exact maximizerFinset_congr hval_eq q
    have hconv : IsMNaturalConvexSet2D
        ((maximizerFinset (I.totalSupply : ℤ) I.valFn q : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) :=
      (coe_maximizerFinset _ _ _).symm ▸ hf_mc.isMNaturalConvexSet2D_maximizerSet q
    rw [← lowerTriAnchors_maximizerFinset_eq hf_mc q,
      ← upperTriAnchors_maximizerFinset_eq hf_mc q,
      card_lowerTriAnchors_sub_upperTriAnchors_eq_setTypeIndex
        (maximizerFinset_nonempty hΦposZ.le I.valFn q) hconv,
      hm_eq]
    exact I.mkRep_setTypeIndex_maximizerFinset hpos w q
  have hex_anchor : ∀ i : Fin I.supplies.length,
      ∃ a b : ℕ, a + b + 1 ≤ I.totalSupply ∧
        lowerTriSlope I.valFn (a : ℤ) (b : ℤ) = w i := fun i ↦ by
    have ht := htype_all (w i)
    have hsum_pos : (0 : ℤ) <
        ∑ j : Fin I.supplies.length, if w i = w j then (I.supplies[j.1] : ℤ) else 0 := by
      have h1 : (I.supplies[i.1] : ℤ) ≤
          ∑ j : Fin I.supplies.length, if w i = w j then (I.supplies[j.1] : ℤ) else 0 := by
        simpa using Finset.single_le_sum
          (f := fun j : Fin I.supplies.length ↦ if w i = w j then (I.supplies[j.1] : ℤ) else 0)
          (fun j _ ↦ by split_ifs <;> positivity) (Finset.mem_univ i)
      have hi_pos : (0 : ℤ) < (I.supplies[i.1] : ℤ) :=
        Nat.cast_pos.mpr (hwf'.2.1 _ (List.getElem_mem i.2))
      omega
    have hcard_pos : 0 < ((triangleGrid ((I.totalSupply : ℤ) - 1)).filter fun x ↦
        lowerTriSlope I.valFn x.1 x.2 = w i).card := by omega
    obtain ⟨⟨x₁, x₂⟩, hx⟩ := Finset.card_pos.mp hcard_pos
    rw [Finset.mem_filter, mem_triangleGrid_iff] at hx
    refine ⟨x₁.toNat, x₂.toNat, by omega, ?_⟩
    rw [Int.toNat_of_nonneg hx.1.1, Int.toNat_of_nonneg hx.1.2.1]
    exact hx.2
  choose a b hab hslope_w using hex_anchor
  let wList : List ℕ := (List.range I.supplies.length).flatMap fun i ↦
    if hi : i < I.supplies.length then [a ⟨i, hi⟩, b ⟨i, hi⟩] else []
  let wBits : List Bool := encodeUnaryNatList wList
  obtain ⟨hwLen, hwSum, hwGet⟩ := witness_tokens_getD I.supplies.length a b
  have hw_len : wBits.length ≤ (Polynomial.X ^ 2 : Polynomial ℕ).eval
      (encodeBinaryDetermineWeight I).length := by
    have henc_ge : I.toNatList.length ≤ (encodeBinaryDetermineWeight I).length := by
      rw [encodeBinaryDetermineWeight_def]
      exact length_le_length_encodeBinaryNatList I.toNatList
    have hL_ge_n : I.supplies.length ≤ I.toNatList.length := by
      rw [DetermineWeightInstance.toNatList_def]; simp; omega
    have hL_ge_phi1 : I.totalSupply + 1 ≤ I.toNatList.length := by
      have h1 := lt_triGridSize I.totalSupply
      rw [← hwf'.2.2.2.1] at h1
      rw [DetermineWeightInstance.toNatList_def]
      simp only [List.length_cons, List.length_append]; omega
    have hsum_le : wList.sum ≤ I.supplies.length * (I.totalSupply - 1) := by
      rw [hwSum]
      calc ∑ i : Fin I.supplies.length, (a i + b i)
          ≤ ∑ _i : Fin I.supplies.length, (I.totalSupply - 1) :=
            Finset.sum_le_sum fun i _ ↦ by have := hab i; omega
        _ = I.supplies.length * (I.totalSupply - 1) := by simp
    rw [length_encodeUnaryNatList, hwLen]
    simp only [Polynomial.eval_pow, Polynomial.eval_X]
    have hbound : 2 * I.supplies.length + I.supplies.length * (I.totalSupply - 1) ≤
        I.supplies.length * (I.totalSupply + 1) := by
      have : 2 + (I.totalSupply - 1) = I.totalSupply + 1 := by omega
      nlinarith
    nlinarith
  have htokA : ∀ i : Fin I.supplies.length, nthUnaryToken wBits (2 * i.1) = a i := fun i ↦ by
    rw [show wBits = wList.flatMap encodeUnaryNat from rfl, nthUnaryToken_flatMap_encodeUnaryNat]
    exact (hwGet i).1
  have htokB : ∀ i : Fin I.supplies.length, nthUnaryToken wBits (2 * i.1 + 1) = b i := fun i ↦ by
    rw [show wBits = wList.flatMap encodeUnaryNat from rfl, nthUnaryToken_flatMap_encodeUnaryNat]
    exact (hwGet i).2
  refine ⟨wBits, hw_len, ?_⟩
  simp only [dwVerify, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, List.all_eq_true, List.any_eq_true, List.mem_range,
    dw_map_supplies I, hget0, hΦ_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial, hΦpos⟩, hwf'.2.2.2.1⟩, ?_⟩, fun i hi ↦ ?_⟩, hwf'.2.2.1⟩, ?_⟩,
    fun t _ ↦ ?_⟩, fun i hi ↦ ?_⟩, fun t _ ↦ ?_⟩, fun t _ ↦ ?_⟩
  · rw [DetermineWeightInstance.toNatList_def]
    simp only [List.length_cons, List.length_append, hwf'.2.2.2.2]; omega
  · rw [dw_getD_supply I hi]; exact hwf'.2.1 _ (List.getElem_mem hi)
  · have h0 := dw_valFn_eq I hwf (a := 0) (b := 0) (by omega)
    rw [triIdx_def] at h0
    simp only [add_zero, zero_mul, Nat.zero_div, Nat.cast_zero] at h0
    rw [hf0] at h0
    have : (dwValPosAt I 0 : ℝ) = (dwValNegAt I 0 : ℝ) := by linarith
    exact_mod_cast this
  · by_cases hkh : t / I.totalSupply + t % I.totalSupply + 2 ≤ I.totalSupply
    · right
      rw [satisfiesLocalMNaturalIneq_def] at hloc
      have hloc_kh := hloc (t / I.totalSupply : ℕ) (t % I.totalSupply : ℕ)
        (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by omega)
      simp only [dwLocalIneqAt, Bool.and_eq_true]
      refine ⟨⟨(dwSumLe_iff I hwf (by omega) (by omega) (by omega) (by omega)).mpr ?_,
        (dwSumLe_iff I hwf (by omega) (by omega) (by omega) (by omega)).mpr ?_⟩,
        (dwSumLe_iff I hwf (by omega) (by omega) (by omega) (by omega)).mpr ?_⟩
      · exact_mod_cast hloc_kh.1
      · exact_mod_cast hloc_kh.2.1
      · exact_mod_cast hloc_kh.2.2
    · exact Or.inl hkh
  · rw [htokA ⟨i, hi⟩, htokB ⟨i, hi⟩]; exact hab ⟨i, hi⟩
  · by_cases hlt0 : t / I.totalSupply + t % I.totalSupply + 1 ≤ I.totalSupply
    · right
      set a₀ := t / I.totalSupply
      set b₀ := t % I.totalSupply
      rw [dw_countLower_eq I hwf hlt0 rfl, dw_countUpper_eq I hwf hlt0 rfl,
        dw_sumSupplyMatch_eq I hwf wBits w (fun i ↦ by rw [htokA i, htokB i]; exact hab i)
          (fun i ↦ by rw [htokA i, htokB i]; exact hslope_w i) hlt0 rfl]
      have ht := htype_all (lowerTriSlope I.valFn (a₀ : ℤ) (b₀ : ℤ))
      have hS_cast : ((∑ i : Fin I.supplies.length,
          if lowerTriSlope I.valFn (a₀ : ℤ) (b₀ : ℤ) = w i then I.supplies[i.1] else 0 : ℕ) : ℤ) =
          ∑ i : Fin I.supplies.length,
            if lowerTriSlope I.valFn (a₀ : ℤ) (b₀ : ℤ) = w i then (I.supplies[i.1] : ℤ) else 0 := by
        push_cast; refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
      omega
    · exact Or.inl hlt0
  · by_cases hlt0 : t / I.totalSupply + t % I.totalSupply + 2 ≤ I.totalSupply
    · right
      set a₀ := t / I.totalSupply
      set b₀ := t % I.totalSupply
      let q := upperTriSlope I.valFn (a₀ : ℤ) (b₀ : ℤ)
      have hU_pos : 1 ≤ ((triangleGrid ((I.totalSupply : ℤ) - 2)).filter fun x ↦
          upperTriSlope I.valFn x.1 x.2 = q).card := by
        refine Finset.card_pos.mpr ⟨((a₀ : ℤ), (b₀ : ℤ)), ?_⟩
        simp only [Finset.mem_filter, mem_triangleGrid_iff, q]
        exact ⟨⟨Nat.cast_nonneg _, Nat.cast_nonneg _, by omega⟩, trivial⟩
      have hsum_nn : (0 : ℤ) ≤
          ∑ i : Fin I.supplies.length, if q = w i then (I.supplies[i.1] : ℤ) else 0 :=
        Finset.sum_nonneg fun i _ ↦ by split_ifs <;> positivity
      have ht := htype_all q
      have hL_pos : 0 < ((triangleGrid ((I.totalSupply : ℤ) - 1)).filter fun x ↦
          lowerTriSlope I.valFn x.1 x.2 = q).card := by omega
      obtain ⟨⟨x₁, x₂⟩, hx⟩ := Finset.card_pos.mp hL_pos
      rw [Finset.mem_filter, mem_triangleGrid_iff] at hx
      have ha_lt : x₁.toNat < I.totalSupply := by omega
      have hb_lt : x₂.toNat < I.totalSupply := by omega
      have hdiv : (I.totalSupply * x₁.toNat + x₂.toNat) / I.totalSupply = x₁.toNat := by
        rw [Nat.mul_add_div hΦpos, Nat.div_eq_of_lt hb_lt, add_zero]
      have hmod : (I.totalSupply * x₁.toNat + x₂.toNat) % I.totalSupply = x₂.toNat := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb_lt]
      refine ⟨I.totalSupply * x₁.toNat + x₂.toNat, by nlinarith, by rw [hdiv, hmod]; omega, ?_⟩
      rw [hdiv, hmod]
      refine (dwUpperEqLower_iff I hwf hlt0 (by omega)).mpr ?_
      rw [Int.toNat_of_nonneg hx.1.1, Int.toNat_of_nonneg hx.1.2.1]
      exact hx.2.symm
    · exact Or.inl hlt0

private lemma dwVerify_sound (I : DetermineWeightInstance) (wBits : List Bool)
    (hVw : dwVerify I wBits = true) : I ∈ determineWeightLanguage := by
  have hget0 : I.toNatList.getD 0 0 = I.totalSupply := by
    rw [DetermineWeightInstance.toNatList_def]; rfl
  simp only [dwVerify, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, List.all_eq_true, List.any_eq_true, List.mem_range,
    dw_map_supplies I, hget0] at hVw
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hPhi_eq_raw, hPhi_pos⟩, hValPosLen⟩, hValNegLen⟩, hSupPos⟩, hSupSum⟩,
    hValZero⟩, hLocal⟩, hWit⟩, hLowerMatch⟩, hUpperCover⟩ := hVw
  have hΦ_eq : dwPhiClamp I = I.totalSupply := hPhi_eq_raw
  simp only [hΦ_eq] at hPhi_pos hValPosLen hValNegLen hLocal hWit hLowerMatch hUpperCover
  have hwf : I.IsWellFormed := by
    rw [DetermineWeightInstance.isWellFormed_def]
    refine ⟨hPhi_pos, fun a ha ↦ ?_, hSupSum, hValPosLen, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      have h := hSupPos i hi
      rwa [dw_getD_supply I hi] at h
    · rw [DetermineWeightInstance.toNatList_def] at hValNegLen
      simp only [List.length_cons, List.length_append] at hValNegLen
      omega
  have hwf' := DetermineWeightInstance.isWellFormed_def I ▸ hwf
  have hΦposZ : (0 : ℤ) < (I.totalSupply : ℤ) := Nat.cast_pos.mpr hPhi_pos
  have hf0 : I.valFn (0, 0) = 0 := by
    have h0 := dw_valFn_eq I hwf (a := 0) (b := 0) (by omega)
    rw [triIdx_def] at h0
    simp only [add_zero, zero_mul, Nat.zero_div, Nat.cast_zero] at h0
    rw [h0, hValZero]; ring
  have hloc : SatisfiesLocalMNaturalIneq (I.totalSupply : ℤ) I.valFn := by
    rw [satisfiesLocalMNaturalIneq_def]
    intro k h hk hh hkh
    have hk_lt : k.toNat < I.totalSupply := by omega
    have hh_lt : h.toNat < I.totalSupply := by omega
    have ht_lt : I.totalSupply * k.toNat + h.toNat < I.totalSupply * I.totalSupply := by nlinarith
    have hdiv : (I.totalSupply * k.toNat + h.toNat) / I.totalSupply = k.toNat := by
      rw [Nat.mul_add_div hPhi_pos, Nat.div_eq_of_lt hh_lt, add_zero]
    have hmod : (I.totalSupply * k.toNat + h.toNat) % I.totalSupply = h.toNat := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hh_lt]
    have hcase := hLocal (I.totalSupply * k.toNat + h.toNat) ht_lt
    rw [hdiv, hmod] at hcase
    have hkhN : k.toNat + h.toNat + 2 ≤ I.totalSupply := by omega
    have hlocN : dwLocalIneqAt I k.toNat h.toNat = true := hcase.resolve_left (not_not.mpr hkhN)
    simp only [dwLocalIneqAt, Bool.and_eq_true] at hlocN
    have h1 := (dwSumLe_iff I hwf (by omega) (by omega) (by omega) (by omega)).mp hlocN.1.1
    have h2 := (dwSumLe_iff I hwf (by omega) (by omega) (by omega) (by omega)).mp hlocN.1.2
    have h3 := (dwSumLe_iff I hwf (by omega) (by omega) (by omega) (by omega)).mp hlocN.2
    have hkeq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk
    have hheq : (h.toNat : ℤ) = h := Int.toNat_of_nonneg hh
    refine ⟨?_, ?_, ?_⟩
    · simpa [hkeq, hheq] using h1
    · simpa [hkeq, hheq] using h2
    · simpa [hkeq, hheq] using h3
  have hf_mc : IsMNaturalConcave (I.totalSupply : ℤ) I.valFn :=
    (isMNaturalConcave_iff_satisfiesLocalMNaturalIneq _ _).mpr hloc
  let aW : Fin I.supplies.length → ℕ := fun i ↦ nthUnaryToken wBits (2 * i.1)
  let bW : Fin I.supplies.length → ℕ := fun i ↦ nthUnaryToken wBits (2 * i.1 + 1)
  have habW : ∀ i : Fin I.supplies.length, aW i + bW i + 1 ≤ I.totalSupply := fun i ↦ hWit i.1 i.2
  let w : Fin I.supplies.length → ℝ × ℝ := fun i ↦
    lowerTriSlope I.valFn (aW i : ℤ) (bW i : ℤ)
  let R := I.mkRep hwf'.2.1 w
  have hRtot : R.totalSupply = I.totalSupply := by
    rw [I.mkRep_totalSupply hwf'.2.1 w]; exact hwf'.2.2.1
  have hRtotZ : (R.totalSupply : ℤ) = (I.totalSupply : ℤ) := by exact_mod_cast hRtot
  have hR_mc : IsMNaturalConcave (I.totalSupply : ℤ) R.valuation :=
    hRtotZ ▸ R.isMNaturalConcave_valuation
  have htype_eq : ∀ q : ℝ × ℝ,
      setTypeIndex (maximizerFinset (I.totalSupply : ℤ) I.valFn q) =
      setTypeIndex (maximizerFinset (I.totalSupply : ℤ) R.valuation q) := fun q ↦ by
    have hconv : IsMNaturalConvexSet2D
        ((maximizerFinset (I.totalSupply : ℤ) I.valFn q : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) :=
      (coe_maximizerFinset _ _ _).symm ▸ hf_mc.isMNaturalConvexSet2D_maximizerSet q
    have hRtype := I.mkRep_setTypeIndex_maximizerFinset hwf'.2.1 w q
    rw [hRtotZ] at hRtype
    rw [← card_lowerTriAnchors_sub_upperTriAnchors_eq_setTypeIndex
      (maximizerFinset_nonempty hΦposZ.le I.valFn q) hconv,
      lowerTriAnchors_maximizerFinset_eq hf_mc q,
      upperTriAnchors_maximizerFinset_eq hf_mc q, hRtype]
    by_cases hLne : ((triangleGrid ((I.totalSupply : ℤ) - 1)).filter fun x ↦
        lowerTriSlope I.valFn x.1 x.2 = q).Nonempty
    · obtain ⟨⟨x₁, x₂⟩, hx⟩ := hLne
      rw [Finset.mem_filter, mem_triangleGrid_iff] at hx
      set a₀ := x₁.toNat
      set b₀ := x₂.toNat
      have hlt0 : a₀ + b₀ + 1 ≤ I.totalSupply := by omega
      have ha_lt : a₀ < I.totalSupply := by omega
      have hb_lt : b₀ < I.totalSupply := by omega
      have hq_eq : lowerTriSlope I.valFn (a₀ : ℤ) (b₀ : ℤ) = q := by
        rw [Int.toNat_of_nonneg hx.1.1, Int.toNat_of_nonneg hx.1.2.1]; exact hx.2
      have ht_lt : I.totalSupply * a₀ + b₀ < I.totalSupply * I.totalSupply := by nlinarith
      have hdiv : (I.totalSupply * a₀ + b₀) / I.totalSupply = a₀ := by
        rw [Nat.mul_add_div hPhi_pos, Nat.div_eq_of_lt hb_lt, add_zero]
      have hmod : (I.totalSupply * a₀ + b₀) % I.totalSupply = b₀ := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb_lt]
      have hmatch := hLowerMatch (I.totalSupply * a₀ + b₀) ht_lt
      rw [hdiv, hmod] at hmatch
      have heqN := hmatch.resolve_left (not_not.mpr hlt0)
      rw [dw_countLower_eq I hwf hlt0 hq_eq, dw_countUpper_eq I hwf hlt0 hq_eq,
        dw_sumSupplyMatch_eq I hwf wBits w habW (fun _ ↦ rfl) hlt0 hq_eq] at heqN
      have hS_cast : ((∑ i : Fin I.supplies.length,
          if q = w i then I.supplies[i.1] else 0 : ℕ) : ℤ) =
          ∑ i : Fin I.supplies.length, if q = w i then (I.supplies[i.1] : ℤ) else 0 := by
        push_cast; refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
      omega
    · have hL_emp : ((triangleGrid ((I.totalSupply : ℤ) - 1)).filter fun x ↦
          lowerTriSlope I.valFn x.1 x.2 = q) = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hLne
      have hU_emp : ((triangleGrid ((I.totalSupply : ℤ) - 2)).filter fun x ↦
          upperTriSlope I.valFn x.1 x.2 = q) = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun ⟨x₁, x₂⟩ hx ↦ ?_
        rw [Finset.mem_filter, mem_triangleGrid_iff] at hx
        set a₀ := x₁.toNat
        set b₀ := x₂.toNat
        have hlt0 : a₀ + b₀ + 2 ≤ I.totalSupply := by omega
        have ha_lt : a₀ < I.totalSupply := by omega
        have hb_lt : b₀ < I.totalSupply := by omega
        have ht_lt : I.totalSupply * a₀ + b₀ < I.totalSupply * I.totalSupply := by nlinarith
        have hdiv : (I.totalSupply * a₀ + b₀) / I.totalSupply = a₀ := by
          rw [Nat.mul_add_div hPhi_pos, Nat.div_eq_of_lt hb_lt, add_zero]
        have hmod : (I.totalSupply * a₀ + b₀) % I.totalSupply = b₀ := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb_lt]
        have hcov := hUpperCover (I.totalSupply * a₀ + b₀) ht_lt
        rw [hdiv, hmod] at hcov
        obtain ⟨s, _, hs_le, hs_eq⟩ := hcov.resolve_left (not_not.mpr hlt0)
        have hslope := (dwUpperEqLower_iff I hwf hlt0 hs_le).mp hs_eq
        have hq_u : upperTriSlope I.valFn (a₀ : ℤ) (b₀ : ℤ) = q := by
          rw [Int.toNat_of_nonneg hx.1.1, Int.toNat_of_nonneg hx.1.2.1]; exact hx.2
        have hmem : (((s / I.totalSupply : ℕ) : ℤ), ((s % I.totalSupply : ℕ) : ℤ)) ∈
            (triangleGrid ((I.totalSupply : ℤ) - 1)).filter fun x ↦
              lowerTriSlope I.valFn x.1 x.2 = q := by
          simp only [Finset.mem_filter, mem_triangleGrid_iff]
          exact ⟨⟨Nat.cast_nonneg _, Nat.cast_nonneg _, by omega⟩, hslope.symm.trans hq_u⟩
        exact hLne ⟨_, hmem⟩
      have hS_zero : (∑ i : Fin I.supplies.length,
          if q = w i then (I.supplies[i.1] : ℤ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun hqw ↦ ?_
        have hmem : ((aW i : ℤ), (bW i : ℤ)) ∈
            (triangleGrid ((I.totalSupply : ℤ) - 1)).filter fun x ↦
              lowerTriSlope I.valFn x.1 x.2 = q := by
          have := habW i
          simp only [Finset.mem_filter, mem_triangleGrid_iff]
          exact ⟨⟨Nat.cast_nonneg _, Nat.cast_nonneg _, by omega⟩, hqw.symm⟩
        exact absurd ⟨_, hmem⟩ hLne
      rw [hL_emp, hU_emp, hS_zero]; simp
  rw [mem_determineWeightLanguage_iff, DetermineWeightInstance.hasWeightRep_def]
  exact ⟨hwf, hwf'.2.1, w,
    eq_on_triangleGrid_of_setTypeIndex_eq hΦposZ hf_mc hR_mc hf0 R.valuation_zero htype_eq⟩

/-- `determineWeightLanguage` belongs unconditionally to `InNP encodeBinaryDetermineWeight`. -/
theorem determineWeightLanguage_inNP_binary :
    InNP encodeBinaryDetermineWeight determineWeightLanguage :=
  inNP_iff.mpr
    ⟨Polynomial.X ^ 2, fun p ↦ dwVerify p.1 p.2, dwVerify_poly,
      fun I ↦ ⟨dwVerify_complete I, fun ⟨wBits, _, hVw⟩ ↦ dwVerify_sound I wBits hVw⟩⟩

/-- `determineWeightLanguage` belongs unconditionally to `InNP encodeUnaryDetermineWeight`. -/
theorem determineWeightLanguage_inNP_unary :
    InNP encodeUnaryDetermineWeight determineWeightLanguage :=
  InNP.of_manyOneReducible
    (polyTimeManyOneReducible_iff.mpr
      ⟨id, computableInPolyTime_unaryToBinary_determineWeight, fun _ ↦ Iff.rfl⟩)
    determineWeightLanguage_inNP_binary

/-! ### Section 3: Strong $\mathrm{NP}$-Completeness of `Determine-Weight` (Theorem 3.3) -/

/-- `determineWeightLanguage` is strongly $\mathrm{NP}$-complete relative to
`(encodeBinaryDetermineWeight, encodeUnaryDetermineWeight)`. -/
theorem determineWeightLanguage_isStronglyNPComplete :
    IsStronglyNPComplete encodeBinaryDetermineWeight encodeUnaryDetermineWeight
      determineWeightLanguage :=
  IsStronglyNPComplete.of_threeSAT_reducible determineWeightLanguage_inNP_binary
    (polyTimeManyOneReducible_threeSAT_threePartition.trans
      polyTimeManyOneReducible_threePartition_determineWeight)

/-- `determineWeightLanguage` is $\mathrm{NP}$-complete under the unary encoding
`encodeUnaryDetermineWeight`. -/
theorem determineWeightLanguage_isNPComplete_unary :
    IsNPComplete encodeUnaryDetermineWeight determineWeightLanguage :=
  determineWeightLanguage_isStronglyNPComplete.isNPComplete_unary
    computableInPolyTime_unaryToBinary_determineWeight

/-- `determineWeightLanguage` is $\mathrm{NP}$-complete under the binary encoding
`encodeBinaryDetermineWeight`. -/
theorem determineWeightLanguage_isNPComplete_binary :
    IsNPComplete encodeBinaryDetermineWeight determineWeightLanguage :=
  determineWeightLanguage_isStronglyNPComplete.isNPComplete_binary
    computableInPolyTime_unaryToBinary_determineWeight
    (polyTimeManyOneReducible_threeSAT_threePartition.trans
      polyTimeManyOneReducible_threePartition_determineWeight)

/-! ### Section 4: Strong $\mathrm{NP}$-Hardness of `Determine-Opt-Weight` (Corollary 3.4) -/

/-- The zero-threshold reduction `determineWeightToOptWeight` is computable in polynomial time
under `(encodeUnaryDetermineWeight, encodeUnaryDetermineOptWeight)`. -/
theorem computableInPolyTime_determineWeightToOptWeight :
    ComputableInPolyTime encodeUnaryDetermineWeight encodeUnaryDetermineOptWeight
      determineWeightToOptWeight := by
  let eid := (id : List Bool → List Bool)
  have happ : ComputableInPolyTime eid eid (fun L : List Bool ↦ L ++ [false]) :=
    papp (computableInPolyTime_id eid) (pconst (eb := eid) [false])
  refine happ.reencode fun I ↦ ?_
  rw [encodeUnaryDetermineOptWeight_def, DetermineOptWeightInstance.toNatList_def,
    determineWeightToOptWeight_def, encodeUnaryDetermineWeight_def, encodeUnaryNatList_append,
    encodeUnaryNatList_cons, encodeUnaryNatList_nil, List.append_nil]
  rfl

/-- `determineOptWeightL1Language` is strongly $\mathrm{NP}$-hard under
`encodeUnaryDetermineOptWeight`. -/
theorem determineOptWeightL1Language_isStronglyNPHard :
    IsStronglyNPHard encodeUnaryDetermineOptWeight determineOptWeightL1Language :=
  IsStronglyNPHard.of_threeSAT_reducible
    ((polyTimeManyOneReducible_threeSAT_threePartition.trans
        polyTimeManyOneReducible_threePartition_determineWeight).trans
      (polyTimeManyOneReducible_iff.mpr
        ⟨determineWeightToOptWeight, computableInPolyTime_determineWeightToOptWeight,
          fun I ↦ (determineWeightToOptWeight_mem_L1_iff I).symm⟩))

/-- `determineOptWeightLinfLanguage` is strongly $\mathrm{NP}$-hard under
`encodeUnaryDetermineOptWeight`. -/
theorem determineOptWeightLinfLanguage_isStronglyNPHard :
    IsStronglyNPHard encodeUnaryDetermineOptWeight determineOptWeightLinfLanguage :=
  IsStronglyNPHard.of_threeSAT_reducible
    ((polyTimeManyOneReducible_threeSAT_threePartition.trans
        polyTimeManyOneReducible_threePartition_determineWeight).trans
      (polyTimeManyOneReducible_iff.mpr
        ⟨determineWeightToOptWeight, computableInPolyTime_determineWeightToOptWeight,
          fun I ↦ (determineWeightToOptWeight_mem_Linf_iff I).symm⟩))

end Papers.arxiv_2406_06152
