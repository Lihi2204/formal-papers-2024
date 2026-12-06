module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mithilesh Kumar, "Schmidt Decomposition of
   Multipartite States", arXiv:2411.02473 (v5), https://arxiv.org/abs/2411.02473. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02473.ComplexityDefs

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNat
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Unconditional `NP` Membership of Qubit-System `SCHMIDT-PARTITION`

Proves unconditional membership `InNP encodeSchmidtPartition schmidtPartitionLanguage` for v5
qubit-system `SCHMIDT-PARTITION` under standard Lean axioms, using polynomial-time binary subset-sum
verification over `encodeBinaryNatList`.

## Source correspondence

- `main.tex` (`arXiv:2411.02473v5`): lines 529–534 (`InNP` half of Theorem 9).
-/

public section

namespace Papers.arxiv_2411_02473

open Computability

section PolyTimeHelpers

private abbrev CIP := @ComputableInPolyTime
private abbrev idB : List Bool → List Bool := id

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    CIP (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    CIP (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} (b : β) :
    CIP ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

end PolyTimeHelpers

private def spSideSum (side : Bool) (xs : List ℕ) (w : List Bool) : ℕ :=
  ∑ j ∈ Finset.range xs.tail.length,
    if w.getD j false == side then xs.tail.getD j 0 else 0

private lemma spSideSum_true_eq (ds : List ℕ) (w : List Bool) :
    spSideSum true (0 :: ds) w =
      ∑ i ∈ Finset.univ.filter (fun j : Fin ds.length ↦ w.getD j.1 false = true), ds[i] := by
  dsimp [spSideSum]
  rw [← Fin.sum_univ_eq_sum_range
    (fun j ↦ if w.getD j false == true then ds.getD j 0 else 0) ds.length, ← Finset.sum_filter]
  refine Finset.sum_congr (by ext j; simp) fun j _ ↦ ?_
  simp [List.getD_eq_getElem?_getD]

private lemma spSideSum_false_eq (ds : List ℕ) (w : List Bool) :
    spSideSum false (0 :: ds) w =
      ∑ i ∈ (Finset.univ.filter (fun j : Fin ds.length ↦ w.getD j.1 false = true))ᶜ, ds[i] := by
  dsimp [spSideSum]
  rw [← Fin.sum_univ_eq_sum_range
    (fun j ↦ if w.getD j false == false then ds.getD j 0 else 0) ds.length, ← Finset.sum_filter]
  refine Finset.sum_congr (by ext j; simp) fun j _ ↦ ?_
  simp [List.getD_eq_getElem?_getD]

private lemma computableInPolyTime_spHeader :
    ComputableInPolyTime encodeBinaryNatList encodeBool
      (fun xs : List ℕ ↦
        decide (2 ≤ xs.length) &&
          ((List.range xs.tail.length).all fun j ↦ decide (1 ≤ xs.tail.getD j 0)) &&
          decide (1 ≤ xs.headD 0)) := by
  have hW : ComputableInPolyTime encodeBinaryNatList encodeBinaryNat (fun xs ↦ xs.headD 0) :=
    computableInPolyTime_headD_binNatList
  have has : ComputableInPolyTime encodeBinaryNatList encodeBinaryNatList List.tail :=
    computableInPolyTime_tail_binNatList
  have hN : ComputableInPolyTime encodeBinaryNatList unaryUnit (fun xs ↦ xs.tail.length) :=
    has.comp computableInPolyTime_length_binNatList
  have hlen2 : ComputableInPolyTime encodeBinaryNatList encodeBool
      (fun xs ↦ decide (2 ≤ xs.length)) :=
    ((pconst 2).prodMk computableInPolyTime_length_binNatList).comp computableInPolyTime_le_unary
  have hallPos : ComputableInPolyTime encodeBinaryNatList encodeBool
      (fun xs ↦ (List.range xs.tail.length).all fun j ↦ decide (1 ≤ xs.tail.getD j 0)) :=
    hN.forall_lt (((pconst 1).prodMk
      (((pfst.comp has).prodMk psnd).comp computableInPolyTime_getD_binNatList)).comp
      computableInPolyTime_le_binNat)
  have hW1 : ComputableInPolyTime encodeBinaryNatList encodeBool
      (fun xs ↦ decide (1 ≤ xs.headD 0)) :=
    ((pconst 1).prodMk hW).comp computableInPolyTime_le_binNat
  exact (hlen2.and hallPos).and hW1

private lemma computableInPolyTime_spSideSum (side : Bool) :
    ComputableInPolyTime (encodeProdList encodeBinaryNatList idB) encodeBinaryNat
      (fun p : List ℕ × List Bool ↦ spSideSum side p.1 p.2) := by
  let enc := encodeProdList encodeBinaryNatList idB
  have hxs : ComputableInPolyTime enc encodeBinaryNatList Prod.fst := pfst
  have hw : ComputableInPolyTime enc idB Prod.snd := psnd
  have has : ComputableInPolyTime enc encodeBinaryNatList (fun p ↦ p.1.tail) :=
    hxs.comp computableInPolyTime_tail_binNatList
  have hN : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.tail.length) :=
    has.comp computableInPolyTime_length_binNatList
  let enc1 := encodeProdList enc unaryUnit
  have hbit : ComputableInPolyTime enc1 encodeBool
      (fun q : (List ℕ × List Bool) × ℕ ↦ q.1.2.getD q.2 false == side) :=
    (((pfst.comp hw).prodMk psnd).comp computableInPolyTime_list_getD).beq_bool (pconst side)
  have hterm : ComputableInPolyTime enc1 encodeBinaryNat
      (fun q : (List ℕ × List Bool) × ℕ ↦
        if q.1.2.getD q.2 false == side then q.1.1.tail.getD q.2 0 else 0) :=
    ComputableInPolyTime.ite hbit
      (((pfst.comp has).prodMk psnd).comp computableInPolyTime_getD_binNatList)
      (pconst 0)
  exact computableInPolyTime_sum_range_binNat hN hterm

/-- Unconditional `NP` membership of qubit-system `schmidtPartitionLanguage` under
`encodeSchmidtPartition`. -/
theorem schmidtPartitionLanguage_inNP :
    InNP encodeSchmidtPartition schmidtPartitionLanguage := by
  let encList : SchmidtPartitionInstance → List ℕ := fun I ↦ I.logTarget :: I.qubits
  have hEnc : ComputableInPolyTime encodeSchmidtPartition encodeBinaryNatList encList :=
    (computableInPolyTime_id idB).reencode fun I ↦ (encodeSchmidtPartition_def I).symm
  let encP := encodeProdList encodeBinaryNatList idB
  have hW : ComputableInPolyTime encP encodeBinaryNat (fun p : List ℕ × List Bool ↦ p.1.headD 0) :=
    pfst.comp computableInPolyTime_headD_binNatList
  have hCheckT : ComputableInPolyTime encP encodeBool
      (fun p : List ℕ × List Bool ↦ decide (p.1.headD 0 ≤ spSideSum true p.1 p.2)) :=
    (hW.prodMk (computableInPolyTime_spSideSum true)).comp computableInPolyTime_le_binNat
  have hCheckF : ComputableInPolyTime encP encodeBool
      (fun p : List ℕ × List Bool ↦ decide (p.1.headD 0 ≤ spSideSum false p.1 p.2)) :=
    (hW.prodMk (computableInPolyTime_spSideSum false)).comp computableInPolyTime_le_binNat
  have hV0 : ComputableInPolyTime encP encodeBool
      (fun p : List ℕ × List Bool ↦
        (decide (2 ≤ p.1.length) &&
          ((List.range p.1.tail.length).all fun j ↦ decide (1 ≤ p.1.tail.getD j 0)) &&
          decide (1 ≤ p.1.headD 0)) &&
          (decide (p.1.headD 0 ≤ spSideSum true p.1 p.2) &&
           decide (p.1.headD 0 ≤ spSideSum false p.1 p.2))) :=
    (pfst.comp computableInPolyTime_spHeader).and (hCheckT.and hCheckF)
  have hV : ComputableInPolyTime (encodeProdList encodeSchmidtPartition idB) encodeBool
      (fun p : SchmidtPartitionInstance × List Bool ↦
        (decide (2 ≤ (encList p.1).length) &&
          ((List.range (encList p.1).tail.length).all fun j ↦
            decide (1 ≤ (encList p.1).tail.getD j 0)) &&
          decide (1 ≤ (encList p.1).headD 0)) &&
          (decide ((encList p.1).headD 0 ≤ spSideSum true (encList p.1) p.2) &&
           decide ((encList p.1).headD 0 ≤ spSideSum false (encList p.1) p.2))) :=
    ((pfst.comp hEnc).prodMk psnd).comp hV0
  refine inNP_iff.mpr ⟨Polynomial.X, _, hV, fun I ↦ ?_⟩
  rw [mem_schmidtPartitionLanguage_iff, SchmidtPartitionInstance.isWellFormed_iff]
  constructor
  · rintro ⟨⟨hpos, hk⟩, E, hE0, hE1⟩
    let w : List Bool := (List.finRange I.qubits.length).map fun j ↦ decide (j ∈ E)
    have hw_len : w.length ≤ Polynomial.X.eval (encodeSchmidtPartition I).length := by
      have hlen := length_add_one_le_length_encodeSchmidtPartition I
      simp only [w, List.length_map, List.length_finRange, Polynomial.eval_X]
      omega
    have hflt : (Finset.univ.filter fun j : Fin I.qubits.length ↦ w.getD j.1 false = true) = E := by
      ext j; simp [w, List.getD_eq_getElem?_getD]
    have hsumT : spSideSum true (I.logTarget :: I.qubits) w = ∑ i ∈ E, I.qubits[i] := by
      have h0 : spSideSum true (I.logTarget :: I.qubits) w = spSideSum true (0 :: I.qubits) w := rfl
      rw [h0, spSideSum_true_eq, hflt]
    have hsumF : spSideSum false (I.logTarget :: I.qubits) w = ∑ i ∈ Eᶜ, I.qubits[i] := by
      have h0 : spSideSum false (I.logTarget :: I.qubits) w =
        spSideSum false (0 :: I.qubits) w := rfl
      rw [h0, spSideSum_false_eq, hflt]
    have hne : I.qubits ≠ [] := by
      intro hnil
      have hlt : I.logTarget ≤ I.qubits.sum := by
        simpa [Fin.sum_univ_getElem] using
          hE0.trans (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
      rw [hnil, List.sum_nil] at hlt
      omega
    have hlen2 : 2 ≤ (encList I).length := by
      cases hq : I.qubits with
      | nil => exact absurd hq hne
      | cons d ds => simp [encList, hq]
    refine ⟨w, hw_len, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    dsimp only [encList]
    simp only [List.tail_cons, List.headD_cons]
    exact ⟨⟨⟨hlen2, (forall_mem_one_le_iff_all_range I.qubits).mp hpos⟩, hk⟩,
      hsumT ▸ hE0, hsumF ▸ hE1⟩
  · rintro ⟨w, _, hVw⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hVw
    dsimp only [encList] at hVw
    simp only [List.tail_cons, List.headD_cons] at hVw
    obtain ⟨⟨⟨_, hall⟩, hk⟩, hT, hF⟩ := hVw
    let E : Finset (Fin I.qubits.length) :=
      Finset.univ.filter fun j ↦ w.getD j.1 false = true
    have hsumT : spSideSum true (I.logTarget :: I.qubits) w = ∑ i ∈ E, I.qubits[i] := by
      have h0 : spSideSum true (I.logTarget :: I.qubits) w = spSideSum true (0 :: I.qubits) w := rfl
      rw [h0, spSideSum_true_eq]
    have hsumF : spSideSum false (I.logTarget :: I.qubits) w = ∑ i ∈ Eᶜ, I.qubits[i] := by
      have h0 : spSideSum false (I.logTarget :: I.qubits) w =
        spSideSum false (0 :: I.qubits) w := rfl
      rw [h0, spSideSum_false_eq]
    exact ⟨⟨(forall_mem_one_le_iff_all_range I.qubits).mpr hall, hk⟩, E,
      hsumT ▸ hT, hsumF ▸ hF⟩

end Papers.arxiv_2411_02473
