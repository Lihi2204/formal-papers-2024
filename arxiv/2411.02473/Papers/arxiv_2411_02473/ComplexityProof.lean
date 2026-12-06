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

public import PaperLib.Computability.Complexity.ThreeSAT
public import Papers.arxiv_2411_02473.BinaryBigInt
public import Papers.arxiv_2411_02473.ComplexityDefs

import PaperLib.Computability.Complexity.BinaryNat
import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PartitionReduction
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNat
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Papers.arxiv_2411_02473.ComplexityNP

/-!
# `NP`-Completeness of Qubit-System `SCHMIDT-PARTITION` and Optimization Corollary

Completes the complexity formalization of Section 5 (`main.tex`, lines 525–538) for
`arXiv:2411.02473v5`:

1. Polynomial-time Karp reduction `posPartitionToSchmidtPartition` from
   `posPartitionLanguage` to qubit-system `schmidtPartitionLanguage`
   (`polyTimeManyOneReducible_posPartition_schmidtPartition`).
2. Unconditional `NP`-hardness and `NP`-completeness of `schmidtPartitionLanguage`
   (`schmidtPartitionLanguage_isNPHard`, `schmidtPartitionLanguage_isNPComplete`,
   `inP_schmidtPartitionLanguage_iff_eq`, `schmidtPartitionLanguage_witness_separation`,
   `schmidtPartition_asymmetric_witness`).
3. Optimization Corollary (`main.tex:536–538`): achievability and optimality of
   `maxBipartitionSchmidtRank` on `n` systems of `ds` qubits
   (`exists_bipartition_achieving_maxBipartitionSchmidtRank`,
   `rank_le_maxBipartitionSchmidtRank_of_hasPartitionedSchmidtDecomp`), polynomial-time
   `P = NP` collapse criteria from poly-time computability of `maxBipartitionQubitExponent`
   (`inP_schmidtPartitionLanguage_of_computableInPolyTime_maxBipartitionQubitExponent`,
   `inP_eq_inNP_of_computableInPolyTime_maxBipartitionQubitExponent`,
   `inP_posPartition_of_computableInPolyTime_maxBipartitionQubitExponent`), and the
   unconditional exponential output-length impossibility of computing raw
   `maxBipartitionSchmidtRank` in binary in polynomial time
   (`not_computableInPolyTime_maxBipartitionSchmidtRank`), while preserving
   `inP_schmidtPartitionLanguage_of_computableInPolyTime_maxBipartitionSchmidtRank` and
   `inP_eq_inNP_of_computableInPolyTime_maxBipartitionSchmidtRank` via bit-length extraction.

## Source correspondence

- `main.tex` (`arXiv:2411.02473v5`): lines 525–538 (Theorem 9 and Corollary 1).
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

/-! ### 1. Polynomial-time Karp reduction from `posPartitionLanguage` (`thm:Spart`) -/

/-- Polynomial-time Karp reduction from `posPartitionLanguage` (`PARTITION` on positive integers)
to qubit-system `schmidtPartitionLanguage`: maps well-formed even-sum lists `ds` to
`⟨ds, ds.sum / 2⟩` (target Schmidt number `2 ^ (ds.sum / 2)`), and all other inputs to the
canonical non-member `⟨[1], 1⟩`. -/
def posPartitionToSchmidtPartition (ds : List ℕ) : SchmidtPartitionInstance :=
  if decide (2 ≤ ds.length) &&
      ((List.range ds.length).all fun j ↦ decide (1 ≤ ds.getD j 0)) &&
      decide (ds.sum % 2 = 0) then
    ⟨ds, ds.sum / 2⟩
  else
    ⟨[1], 1⟩

/-- Definitional expansion of `posPartitionToSchmidtPartition`. -/
theorem posPartitionToSchmidtPartition_def (ds : List ℕ) :
    posPartitionToSchmidtPartition ds =
      if decide (2 ≤ ds.length) &&
          ((List.range ds.length).all fun j ↦ decide (1 ≤ ds.getD j 0)) &&
          decide (ds.sum % 2 = 0) then
        ⟨ds, ds.sum / 2⟩
      else
        ⟨[1], 1⟩ := by rfl

/-- `posPartitionToSchmidtPartition` is computable in polynomial time from `encodeBinaryNatList`
to `encodeSchmidtPartition`. -/
theorem computableInPolyTime_posPartitionToSchmidtPartition :
    ComputableInPolyTime encodeBinaryNatList encodeSchmidtPartition
      posPartitionToSchmidtPartition := by
  have hlen2 : ComputableInPolyTime encodeBinaryNatList encodeBool
      (fun ds ↦ decide (2 ≤ ds.length)) :=
    ((pconst 2).prodMk computableInPolyTime_length_binNatList).comp computableInPolyTime_le_unary
  have hallPos : ComputableInPolyTime encodeBinaryNatList encodeBool
      (fun ds ↦ (List.range ds.length).all fun j ↦ decide (1 ≤ ds.getD j 0)) :=
    computableInPolyTime_length_binNatList.forall_lt
      (((pconst 1).prodMk computableInPolyTime_getD_binNatList).comp
        computableInPolyTime_le_binNat)
  have heven : ComputableInPolyTime encodeBinaryNatList encodeBool
      (fun ds ↦ decide (ds.sum % 2 = 0)) :=
    computableInPolyTime_sum_binNatList.comp computableInPolyTime_mod2_eq_zero_binNat
  have hhalfCons : ComputableInPolyTime encodeBinaryNatList encodeBinaryNatList
      (fun ds ↦ (ds.sum / 2) :: ds) :=
    ((computableInPolyTime_sum_binNatList.comp computableInPolyTime_div2_binNat).prodMk
      (computableInPolyTime_id encodeBinaryNatList)).comp computableInPolyTime_cons_binNatList
  have hraw : ComputableInPolyTime encodeBinaryNatList idB
      (fun ds ↦ encodeSchmidtPartition (posPartitionToSchmidtPartition ds)) := by
    refine ((ComputableInPolyTime.ite ((hlen2.and hallPos).and heven)
      hhalfCons (pconst ([1, 1] : List ℕ))).comp computableInPolyTime_encodeBinaryNatList_raw).of_eq
      fun ds ↦ ?_
    dsimp only [Function.comp_def]
    rw [posPartitionToSchmidtPartition_def]
    split_ifs <;> rw [encodeSchmidtPartition_def]
  exact computableInPolyTime_of_raw hraw fun _ ↦ rfl

private lemma one_one_not_mem_schmidtPartitionLanguage :
    (⟨[1], 1⟩ : SchmidtPartitionInstance) ∉ schmidtPartitionLanguage := by
  rw [mem_schmidtPartitionLanguage_iff]
  rintro ⟨_, E, hE0, hE1⟩
  have hsub : E = ∅ ∨ E = {0} := by
    by_cases h0 : (0 : Fin 1) ∈ E
    · right; ext x; fin_cases x; simp [h0]
    · left; ext x; fin_cases x; simp [h0]
  rcases hsub with rfl | rfl
  · simp at hE0
  · have hEc : ({0} : Finset (Fin 1))ᶜ = ∅ := by decide
    rw [hEc, Finset.sum_empty] at hE1
    simp at hE1

private lemma maskedSum_true_eq_sum_fin (ds : List ℕ) (mask : List Bool)
    (hlen : mask.length = ds.length) :
    maskedSum ds mask true =
      ∑ j : Fin ds.length, if mask.getD j.1 false then ds[j] else 0 := by
  induction ds generalizing mask with
  | nil => simp
  | cons d ds ih =>
    cases mask with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [maskedSum_cons]
      change _ = ∑ j : Fin (ds.length + 1), if (b :: bs).getD j.1 false then (d :: ds)[j] else 0
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, Fin.getElem_fin, List.getD_cons_zero,
        List.getD_cons_succ, List.getElem_cons_zero, List.getElem_cons_succ]
      congr 1
      exact ih bs hlen

/-- Exact membership equivalence for `posPartitionToSchmidtPartition`. -/
theorem posPartitionToSchmidtPartition_mem_iff (ds : List ℕ) :
    posPartitionToSchmidtPartition ds ∈ schmidtPartitionLanguage ↔ ds ∈ posPartitionLanguage := by
  rw [posPartitionToSchmidtPartition_def]
  by_cases hcond : (2 ≤ ds.length ∧ ∀ d ∈ ds, 1 ≤ d) ∧ ds.sum % 2 = 0
  · obtain ⟨⟨hlen, hpos⟩, heven⟩ := hcond
    have hall : ((List.range ds.length).all fun j ↦ decide (1 ≤ ds.getD j 0)) = true :=
      (forall_mem_one_le_iff_all_range ds).mp hpos
    have htrue : (decide (2 ≤ ds.length) &&
        ((List.range ds.length).all fun j ↦ decide (1 ≤ ds.getD j 0)) &&
        decide (ds.sum % 2 = 0)) = true := by
      rw [decide_eq_true hlen, hall, decide_eq_true heven]; rfl
    rw [ite_eq_left htrue, mem_schmidtPartitionLanguage_iff, mem_posPartitionLanguage_iff,
      mem_partitionLanguage_iff, SchmidtPartitionInstance.isWellFormed_iff]
    have hsum_ge2 : 2 ≤ ds.sum := by
      rcases ds with _ | ⟨d₀, _ | ⟨d₁, rest⟩⟩
      · simp at hlen
      · simp at hlen
      · have h0 := hpos d₀ (List.mem_cons_self ..)
        have h1 := hpos d₁ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        simp only [List.sum_cons]; omega
    constructor
    · rintro ⟨_, E, hE0, hE1⟩
      have hE0' : ds.sum / 2 ≤ ∑ i ∈ E, ds[i] := hE0
      have hE1' : ds.sum / 2 ≤ ∑ i ∈ Eᶜ, ds[i] := hE1
      have htot : (∑ i ∈ E, ds[i]) + (∑ i ∈ Eᶜ, ds[i]) = ds.sum := by
        rw [Finset.sum_add_sum_compl]; simp [Fin.sum_univ_getElem]
      have hhalf : (∑ i ∈ E, ds[i]) = ds.sum / 2 := by omega
      let mask : List Bool := (List.finRange ds.length).map fun j ↦ decide (j ∈ E)
      have hml : mask.length = ds.length := by simp [mask]
      have hT : maskedSum ds mask true = ds.sum / 2 := by
        rw [maskedSum_true_eq_sum_fin ds mask hml, ← hhalf, ← Finset.sum_filter]
        congr 1; ext j
        simp [mask, List.getD_eq_getElem?_getD]
      have hmt := maskedSum_true_add_false ds mask hml
      exact ⟨hlen, hpos, mask, hml, by omega⟩
    · rintro ⟨_, _, mask, hml, hmeq⟩
      have hmt := maskedSum_true_add_false ds mask hml
      have hT : maskedSum ds mask true = ds.sum / 2 := by omega
      let E : Finset (Fin ds.length) := Finset.univ.filter fun j ↦ mask.getD j.1 false = true
      have hsumE : (∑ i ∈ E, ds[i]) = ds.sum / 2 := by
        rw [← hT, maskedSum_true_eq_sum_fin ds mask hml, Finset.sum_filter]
      have htot : (∑ i ∈ E, ds[i]) + (∑ i ∈ Eᶜ, ds[i]) = ds.sum := by
        rw [Finset.sum_add_sum_compl]; simp [Fin.sum_univ_getElem]
      have hhalf_ge1 : 1 ≤ ds.sum / 2 := by omega
      exact ⟨⟨hpos, hhalf_ge1⟩, E, by dsimp only; omega, by dsimp only; omega⟩
  · have hfalse : (decide (2 ≤ ds.length) &&
        ((List.range ds.length).all fun j ↦ decide (1 ≤ ds.getD j 0)) &&
        decide (ds.sum % 2 = 0)) = false := by
      rw [Bool.eq_false_iff]
      intro ht
      simp only [Bool.and_eq_true, decide_eq_true_eq, ← forall_mem_one_le_iff_all_range] at ht
      exact hcond ht
    rw [ite_eq_right (by rw [hfalse]; decide), mem_posPartitionLanguage_iff,
      mem_partitionLanguage_iff]
    constructor
    · intro hmem; exact (one_one_not_mem_schmidtPartitionLanguage hmem).elim
    · rintro ⟨hlen, hpos, mask, hml, hmeq⟩
      have hmt := maskedSum_true_add_false ds mask hml
      exact (hcond ⟨⟨hlen, hpos⟩, by omega⟩).elim

/-! ### 2. Unconditional `NP`-hardness and `NP`-completeness (`thm:Spart`) -/

/-- `posPartitionLanguage` is polynomial-time many-one reducible to `schmidtPartitionLanguage`. -/
theorem polyTimeManyOneReducible_posPartition_schmidtPartition :
    PolyTimeManyOneReducible encodeBinaryNatList encodeSchmidtPartition
      posPartitionLanguage schmidtPartitionLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨posPartitionToSchmidtPartition, computableInPolyTime_posPartitionToSchmidtPartition,
      fun ds ↦ (posPartitionToSchmidtPartition_mem_iff ds).symm⟩

/-- `threeSATLanguage` is polynomial-time many-one reducible to `schmidtPartitionLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_schmidtPartition :
    PolyTimeManyOneReducible encodeThreeSAT encodeSchmidtPartition
      threeSATLanguage schmidtPartitionLanguage :=
  polyTimeManyOneReducible_threeSAT_posPartition.trans
    polyTimeManyOneReducible_posPartition_schmidtPartition

/-- `schmidtPartitionLanguage` is unconditionally `NP`-hard under `encodeSchmidtPartition`. -/
theorem schmidtPartitionLanguage_isNPHard :
    IsNPHard encodeSchmidtPartition schmidtPartitionLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_schmidtPartition

/-- **Theorem 9 (`thm:Spart`, `main.tex:529–534`)**: qubit-system `schmidtPartitionLanguage`
is unconditionally `NP`-complete under `encodeSchmidtPartition`. -/
theorem schmidtPartitionLanguage_isNPComplete :
    IsNPComplete encodeSchmidtPartition schmidtPartitionLanguage :=
  IsNPComplete.of_threeSAT_reducible schmidtPartitionLanguage_inNP
    polyTimeManyOneReducible_threeSAT_schmidtPartition

/-- `P = NP` collapse equivalence at `schmidtPartitionLanguage`. -/
theorem inP_schmidtPartitionLanguage_iff_eq :
    InP encodeSchmidtPartition schmidtPartitionLanguage ↔
      {S : Set SchmidtPartitionInstance | InP encodeSchmidtPartition S} =
        {S : Set SchmidtPartitionInstance | InNP encodeSchmidtPartition S} :=
  schmidtPartitionLanguage_isNPComplete.inP_iff_eq

/-- Concrete non-vacuity separation witness for `schmidtPartitionLanguage`. -/
theorem schmidtPartitionLanguage_witness_separation :
    yesWitnessSchmidtPartition ∈ schmidtPartitionLanguage ∧
      noWitnessSchmidtPartition ∉ schmidtPartitionLanguage :=
  ⟨yesWitnessSchmidtPartition_mem, noWitnessSchmidtPartition_not_mem⟩

/-- Concrete witness for the `main.tex:533` inequality vs. equality discrepancy:
`qubits = [2, 2, 2], logTarget = 2` (`K = 4`) belongs to `schmidtPartitionLanguage`, even though
no bipartition gives equal qubit sums on both sides. -/
theorem schmidtPartition_asymmetric_witness :
    (⟨[2, 2, 2], 2⟩ : SchmidtPartitionInstance) ∈ schmidtPartitionLanguage ∧
      ¬ ∃ E : Finset (Fin ([2, 2, 2] : List ℕ).length),
        (∑ i ∈ E, ([2, 2, 2] : List ℕ)[i]) = ∑ i ∈ Eᶜ, ([2, 2, 2] : List ℕ)[i] := by
  refine ⟨(mem_schmidtPartitionLanguage_iff _).mpr
    ⟨(SchmidtPartitionInstance.isWellFormed_iff _).mpr ⟨by decide, by decide⟩, {0}, by decide,
      by decide⟩, by decide⟩

/-! ### 3. Optimization Corollary (`main.tex:536–538`) -/

/-- **Optimization Corollary (Existence and Achievability, `main.tex:536–538`)**: for any
system of `ds` qubits (`ds : List ℕ`), there exists a bipartition `π` and a normalized state `ψ`
achieving `maxBipartitionSchmidtRank ds`. -/
theorem exists_bipartition_achieving_maxBipartitionSchmidtRank (ds : List ℕ) :
    ∃ π : Fin ds.length → Fin 2, ∃ ψ : (∀ j : Fin ds.length, Fin (2 ^ ds[j])) → ℂ,
      IsNormalizedVec ψ ∧ HasPartitionedSchmidtDecompOfRank π ψ (maxBipartitionSchmidtRank ds) := by
  rw [maxBipartitionSchmidtRank_def]
  refine (exists_bipartition_hasPartitionedSchmidtDecomp_qubit_pow_iff ds
    (maxBipartitionQubitExponent ds)).mpr ?_
  obtain ⟨E, _, hE⟩ := Finset.exists_mem_eq_sup' ⟨∅, Finset.mem_univ ∅⟩
    (fun F : Finset (Fin ds.length) ↦ min (∑ i ∈ F, ds[i]) (∑ i ∈ Fᶜ, ds[i]))
  rw [← maxBipartitionQubitExponent_def] at hE
  exact ⟨E, hE.symm ▸ min_le_left _ _, hE.symm ▸ min_le_right _ _⟩

/-- **Optimization Corollary (Optimality Upper Bound, `main.tex:536–538`)**: no partitioned
Schmidt decomposition across any bipartition of `n` systems of `ds` qubits can exceed
`maxBipartitionSchmidtRank ds`. -/
theorem rank_le_maxBipartitionSchmidtRank_of_hasPartitionedSchmidtDecomp {ds : List ℕ}
    {π : Fin ds.length → Fin 2} {ψ : (∀ j : Fin ds.length, Fin (2 ^ ds[j])) → ℂ} {r : ℕ}
    (hdecomp : HasPartitionedSchmidtDecompOfRank π ψ r) :
    r ≤ maxBipartitionSchmidtRank ds := by
  obtain ⟨_, u, _, horth, _⟩ := (hasPartitionedSchmidtDecompOfRank_iff π ψ r).mp hdecomp
  let E : Finset (Fin ds.length) := Finset.univ.filter fun j ↦ π j = 0
  have hEc : Eᶜ = Finset.univ.filter fun j ↦ π j = 1 := by
    ext j
    simp only [E, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases (by omega : (π j).1 = 0 ∨ (π j).1 = 1) with h | h <;> simp [Fin.ext_iff, h]
  have hcard (p : Fin 2) :
      Fintype.card (PartitionPartIdx (fun j ↦ 2 ^ ds[j]) π p) =
        ∏ i ∈ Finset.univ.filter (fun j ↦ π j = p), 2 ^ ds[i] := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    exact (Finset.prod_subtype (Finset.univ.filter fun j ↦ π j = p)
      (fun _ ↦ by simp) (fun j ↦ 2 ^ ds[j])).symm
  have hle (p : Fin 2) : r ≤ Fintype.card (PartitionPartIdx (fun j ↦ 2 ^ ds[j]) π p) := by
    have ho := (isOrthonormalVecFamily_iff_orthonormal (u p)).mp (horth p)
    simpa [Fintype.card_fin, finrank_euclideanSpace] using
      ho.linearIndependent.fintype_card_le_finrank
  have h0 : r ≤ ∏ i ∈ E, 2 ^ ds[i] := (hle 0).trans_eq (hcard 0)
  have h1 : r ≤ ∏ i ∈ Eᶜ, 2 ^ ds[i] := (hle 1).trans_eq ((hcard 1).trans (by rw [hEc]))
  rw [maxBipartitionSchmidtRank_eq_sup']
  exact (le_min h0 h1).trans (Finset.le_sup'
    (fun F : Finset (Fin ds.length) ↦ min (∏ i ∈ F, 2 ^ ds[i]) (∏ i ∈ Fᶜ, 2 ^ ds[i]))
    (Finset.mem_univ E))

/-- **Optimization Corollary (Polynomial-Time Collapse via Exponent, `main.tex:536–538`)**: if
`maxBipartitionQubitExponent` is computable in polynomial time under binary encodings
`(encodeBinaryNatList, encodeBinaryNat)`, then `schmidtPartitionLanguage` belongs to
`InP encodeSchmidtPartition`. -/
theorem inP_schmidtPartitionLanguage_of_computableInPolyTime_maxBipartitionQubitExponent
    (hopt : ComputableInPolyTime encodeBinaryNatList encodeBinaryNat maxBipartitionQubitExponent) :
    InP encodeSchmidtPartition schmidtPartitionLanguage := by
  let encList : SchmidtPartitionInstance → List ℕ := fun I ↦ I.logTarget :: I.qubits
  have hEnc : ComputableInPolyTime encodeSchmidtPartition encodeBinaryNatList encList :=
    (computableInPolyTime_id idB).reencode fun I ↦ (encodeSchmidtPartition_def I).symm
  have hWF : ComputableInPolyTime encodeSchmidtPartition encodeBool
      (fun I ↦
        ((List.range I.qubits.length).all fun j ↦ decide (1 ≤ I.qubits.getD j 0)) &&
          decide (1 ≤ I.logTarget)) := by
    have hq : ComputableInPolyTime encodeSchmidtPartition encodeBinaryNatList
        (fun I ↦ I.qubits) :=
      hEnc.comp computableInPolyTime_tail_binNatList
    have hqn : ComputableInPolyTime encodeSchmidtPartition unaryUnit
        (fun I ↦ I.qubits.length) :=
      hq.comp computableInPolyTime_length_binNatList
    have hall : ComputableInPolyTime encodeSchmidtPartition encodeBool
        (fun I ↦ (List.range I.qubits.length).all fun j ↦ decide (1 ≤ I.qubits.getD j 0)) :=
      hqn.forall_lt (((pconst 1).prodMk
        (((pfst.comp hq).prodMk psnd).comp computableInPolyTime_getD_binNatList)).comp
        computableInPolyTime_le_binNat)
    have hk : ComputableInPolyTime encodeSchmidtPartition encodeBool
        (fun I ↦ decide (1 ≤ I.logTarget)) :=
      ((pconst 1).prodMk (hEnc.comp computableInPolyTime_headD_binNatList)).comp
        computableInPolyTime_le_binNat
    exact hall.and hk
  have hK : ComputableInPolyTime encodeSchmidtPartition encodeBinaryNat
      (fun I ↦ I.logTarget) :=
    hEnc.comp computableInPolyTime_headD_binNatList
  have hOptI : ComputableInPolyTime encodeSchmidtPartition encodeBinaryNat
      (fun I ↦ maxBipartitionQubitExponent I.qubits) :=
    (hEnc.comp computableInPolyTime_tail_binNatList).comp hopt
  have hCmp : ComputableInPolyTime encodeSchmidtPartition encodeBool
      (fun I ↦ decide (I.logTarget ≤ maxBipartitionQubitExponent I.qubits)) :=
    (hK.prodMk hOptI).comp computableInPolyTime_le_binNat
  refine inP_iff.mpr ⟨_, fun I ↦ ?_, hWF.and hCmp⟩
  rw [mem_schmidtPartitionLanguage_iff_le_maxBipartitionQubitExponent,
    SchmidtPartitionInstance.isWellFormed_iff, Bool.and_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, decide_eq_true_eq, forall_mem_one_le_iff_all_range]

/-- **Optimization Corollary (`P = NP` Collapse via Exponent, `main.tex:536–538`)**: if
`maxBipartitionQubitExponent` is computable in polynomial time under binary encodings, then
`InP encodeSchmidtPartition` equals `InNP encodeSchmidtPartition`. -/
theorem inP_eq_inNP_of_computableInPolyTime_maxBipartitionQubitExponent
    (hopt : ComputableInPolyTime encodeBinaryNatList encodeBinaryNat maxBipartitionQubitExponent) :
    {S : Set SchmidtPartitionInstance | InP encodeSchmidtPartition S} =
      {S : Set SchmidtPartitionInstance | InNP encodeSchmidtPartition S} :=
  inP_schmidtPartitionLanguage_iff_eq.mp
    (inP_schmidtPartitionLanguage_of_computableInPolyTime_maxBipartitionQubitExponent hopt)

/-- **Optimization Corollary (`PARTITION` Collapse, `main.tex:536–538`)**: if
`maxBipartitionQubitExponent` is computable in polynomial time, then `posPartitionLanguage` belongs
to `InP encodeBinaryNatList`. -/
theorem inP_posPartition_of_computableInPolyTime_maxBipartitionQubitExponent
    (hopt : ComputableInPolyTime encodeBinaryNatList encodeBinaryNat maxBipartitionQubitExponent) :
    InP encodeBinaryNatList posPartitionLanguage :=
  InP.of_manyOneReducible polyTimeManyOneReducible_posPartition_schmidtPartition
    (inP_schmidtPartitionLanguage_of_computableInPolyTime_maxBipartitionQubitExponent hopt)

private lemma length_encodeBinaryNat_two_pow (k : ℕ) :
    (encodeBinaryNat (2 ^ k)).length = k + 1 := by
  have hle : (encodeBinaryNat (2 ^ k)).length ≤ k + 1 :=
    length_encodeBinaryNat_le_of_lt_two_pow (2 ^ k) (k + 1)
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self k))
  have hge : k + 1 ≤ (encodeBinaryNat (2 ^ k)).length := by
    have hlog := length_encodeBinaryNat_ge_log2_succ (Nat.one_le_pow k 2 (by decide))
    rwa [Nat.log_pow (by decide : 1 < 2)] at hlog
  omega

/-- Unconditional impossibility of computing raw `maxBipartitionSchmidtRank` in binary in
polynomial time from binary qubit-count inputs: on `ds = [2 ^ k, 2 ^ k]`, the input length is
linear in `k` (`4 * k + 8`), whereas the binary output length of
`maxBipartitionSchmidtRank [2 ^ k, 2 ^ k] = 2 ^ (2 ^ k)` is `2 ^ k + 1` (exponential in `k`),
contradicting `ComputableInPolyTime.exists_output_length_poly`. Hence the `P = NP` collapse for
Corollary 1 (`main.tex:536–538`) is formulated via `maxBipartitionQubitExponent`. -/
theorem not_computableInPolyTime_maxBipartitionSchmidtRank :
    ¬ ComputableInPolyTime encodeBinaryNatList encodeBinaryNat maxBipartitionSchmidtRank := by
  intro hopt
  obtain ⟨B, hB⟩ := hopt.exists_output_length_poly
  obtain ⟨N, hN⟩ := exists_poly_lt_two_pow (B.comp (Polynomial.C 4 * Polynomial.X + Polynomial.C 8))
  let ds : List ℕ := [2 ^ N, 2 ^ N]
  have hlen_in : (encodeBinaryNatList ds).length = 4 * N + 8 := by
    simp [ds, encodeBinaryNatList_cons, encodeBinaryNatList_nil, length_encodeBinaryNat_two_pow]
    ring
  have hE : (2 ^ N : ℕ) ≤ maxBipartitionQubitExponent ds := by
    rw [maxBipartitionQubitExponent_def]
    have h0 : min (∑ i ∈ ({0} : Finset (Fin ds.length)), ds[i])
        (∑ i ∈ ({0} : Finset (Fin ds.length))ᶜ, ds[i]) ≤
        Finset.univ.sup' ⟨∅, Finset.mem_univ ∅⟩
          (fun E : Finset (Fin ds.length) ↦ min (∑ i ∈ E, ds[i]) (∑ i ∈ Eᶜ, ds[i])) :=
      Finset.le_sup'
        (fun E : Finset (Fin ds.length) ↦ min (∑ i ∈ E, ds[i]) (∑ i ∈ Eᶜ, ds[i]))
        (Finset.mem_univ _)
    have hmin : min (∑ i ∈ ({0} : Finset (Fin ds.length)), ds[i])
        (∑ i ∈ ({0} : Finset (Fin ds.length))ᶜ, ds[i]) = 2 ^ N := by
      have hc : ({0} : Finset (Fin ds.length))ᶜ = {1} := by
        ext i; fin_cases i <;> simp [ds]
      simp [ds, hc]
    omega
  have hrank : 2 ^ (2 ^ N) ≤ maxBipartitionSchmidtRank ds := by
    rw [maxBipartitionSchmidtRank_def]
    exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) hE
  have hlen_out : 2 ^ N + 1 ≤ (encodeBinaryNat (maxBipartitionSchmidtRank ds)).length := by
    rw [← length_encodeBinaryNat_two_pow (2 ^ N)]
    exact length_encodeBinaryNat_mono hrank
  have hpoly : B.eval (4 * N + 8) < 2 ^ N := by
    have hlt := hN N le_rfl
    simpa [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X] using hlt
  have hle := hB ds
  rw [hlen_in] at hle
  omega

/-- **Optimization Corollary (Polynomial-Time Collapse via Raw Rank, `main.tex:536–538`)**: if
`maxBipartitionSchmidtRank` were computable in polynomial time under binary encodings
`(encodeBinaryNatList, encodeBinaryNat)`, then taking `(encodeBinaryNat _).length - 1` computes
`maxBipartitionQubitExponent` in polynomial time and hence `schmidtPartitionLanguage` belongs to
`InP encodeSchmidtPartition`. (Note that `not_computableInPolyTime_maxBipartitionSchmidtRank`
establishes unconditionally that the hypothesis is vacuous.) -/
theorem inP_schmidtPartitionLanguage_of_computableInPolyTime_maxBipartitionSchmidtRank
    (hopt : ComputableInPolyTime encodeBinaryNatList encodeBinaryNat maxBipartitionSchmidtRank) :
    InP encodeSchmidtPartition schmidtPartitionLanguage := by
  have hraw : ComputableInPolyTime encodeBinaryNatList idB
      (fun ds ↦ encodeBinaryNat (maxBipartitionSchmidtRank ds)) :=
    hopt.comp computableInPolyTime_encodeBinaryNat_raw
  have hlen : ComputableInPolyTime encodeBinaryNatList unaryUnit
      (fun ds ↦ (encodeBinaryNat (maxBipartitionSchmidtRank ds)).length) :=
    hraw.comp (computableInPolyTime_length idB)
  have hsub : ComputableInPolyTime encodeBinaryNatList unaryUnit
      (fun ds ↦ (encodeBinaryNat (maxBipartitionSchmidtRank ds)).length - 1) :=
    (hlen.prodMk (pconst 1)).comp computableInPolyTime_sub_unary
  have hexp : ComputableInPolyTime encodeBinaryNatList encodeBinaryNat
      maxBipartitionQubitExponent :=
    (hsub.comp computableInPolyTime_unaryToBinary).of_eq fun ds ↦ by
      dsimp only [Function.comp_def, id_eq]
      rw [maxBipartitionSchmidtRank_def, length_encodeBinaryNat_two_pow]
      omega
  exact inP_schmidtPartitionLanguage_of_computableInPolyTime_maxBipartitionQubitExponent hexp

/-- **Optimization Corollary (`P = NP` Collapse via Raw Rank, `main.tex:536–538`)**: if
`maxBipartitionSchmidtRank` were computable in polynomial time under binary encodings, then
`InP encodeSchmidtPartition` would equal `InNP encodeSchmidtPartition`. -/
theorem inP_eq_inNP_of_computableInPolyTime_maxBipartitionSchmidtRank
    (hopt : ComputableInPolyTime encodeBinaryNatList encodeBinaryNat maxBipartitionSchmidtRank) :
    {S : Set SchmidtPartitionInstance | InP encodeSchmidtPartition S} =
      {S : Set SchmidtPartitionInstance | InNP encodeSchmidtPartition S} :=
  inP_schmidtPartitionLanguage_iff_eq.mp
    (inP_schmidtPartitionLanguage_of_computableInPolyTime_maxBipartitionSchmidtRank hopt)

/-! ### 4. Arbitrary-local-dimension (qudit) X3C reduction correctness -/

private lemma prime_dvd_finset_prod_iff {ι : Type*} {p : ℕ} (hp : Nat.Prime p)
    (s : Finset ι) (f : ι → ℕ) :
    p ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, hp.dvd_mul, ih]
    simp

private lemma tripleWeight_eq_prod_toFinset {n : ℕ} {t : ExactThreeCoverTriple}
    (ht : t.WellFormed n) :
    tripleWeight t = ∏ x ∈ t.toFinset n, primeOfIdx x.1 := by
  have hwf := ExactThreeCoverTriple.wellFormed_iff.mp ht
  have h12 : t.a₁ ≠ t.a₂ := by omega
  have h13 : t.a₁ ≠ t.a₃ := by omega
  have h23 : t.a₂ ≠ t.a₃ := by omega
  rw [t.toFinset_eq_of_wellFormed ht, Finset.prod_insert (by simp [Fin.ext_iff, h12, h13]),
    Finset.prod_insert (by simp [Fin.ext_iff, h23]), Finset.prod_singleton, tripleWeight_def,
    mul_assoc]

private lemma prime_numElts_not_dvd_tripleWeight {n : ℕ} {t : ExactThreeCoverTriple}
    (ht : t.WellFormed n) : ¬ primeOfIdx n ∣ tripleWeight t := by
  intro hdvd
  rw [tripleWeight_def] at hdvd
  have hp := prime_primeOfIdx n
  have hdvd3 : primeOfIdx n ∣ primeOfIdx t.a₁ ∨
      primeOfIdx n ∣ primeOfIdx t.a₂ ∨ primeOfIdx n ∣ primeOfIdx t.a₃ := by
    rcases hp.dvd_mul.mp hdvd with h12 | h3
    · rcases hp.dvd_mul.mp h12 with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  have hne : ∀ {k : ℕ}, k < n → ¬ primeOfIdx n ∣ primeOfIdx k := fun {k} hk hdiv ↦ by
    have heq : primeOfIdx n = primeOfIdx k :=
      ((prime_primeOfIdx k).dvd_iff_eq hp.ne_one).mp hdiv |>.symm
    have hnk := primeOfIdx_strictMono.injective heq
    omega
  rcases hdvd3 with h1 | h2 | h3
  · exact hne ht.a₁_lt h1
  · exact hne ht.a₂_lt h2
  · exact hne ht.a₃_lt h3

private lemma list_prod_eq_fin_prod (l : List ℕ) :
    l.prod = ∏ i : Fin l.length, l[i] := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.prod_cons, List.length_cons, Fin.prod_univ_succ, ih]
    rfl

private lemma x3cProdM_eq_prod_fin (I : ExactThreeCoverInstance) :
    x3cProdM I = ∏ i : Fin I.triples.length, tripleWeight I.triples[i] := by
  rw [x3cProdM_def, list_prod_eq_fin_prod]
  exact Fintype.prod_equiv
    (finCongr (show (I.triples.map tripleWeight).length = I.triples.length by simp))
    _ _ fun i ↦ by simp [List.getElem_map]

private lemma x3cToSchmidtPartition_prod_dims {I : ExactThreeCoverInstance}
    (hWF : I.IsWellFormed) (hdvd : x3cProdP I.numElts ∣ x3cProdM I) :
    (∏ k : Fin (x3cToSchmidtPartition I).dims.length,
        (x3cToSchmidtPartition I).dims[k]) =
      (primeOfIdx I.numElts * x3cProdM I) * (primeOfIdx I.numElts * x3cProdM I) := by
  rw [← list_prod_eq_fin_prod, x3cToSchmidtPartition_of_pos hWF hdvd]
  dsimp only
  rw [List.prod_append, List.prod_cons, List.prod_cons, List.prod_nil, mul_one, ← x3cProdM_def I]
  have hmul : (x3cProdM I / x3cProdP I.numElts) * x3cProdP I.numElts = x3cProdM I :=
    Nat.div_mul_cancel hdvd
  calc x3cProdM I * ((primeOfIdx I.numElts * (x3cProdM I / x3cProdP I.numElts)) *
          (primeOfIdx I.numElts * x3cProdP I.numElts))
      = (primeOfIdx I.numElts * x3cProdM I) *
          (primeOfIdx I.numElts * ((x3cProdM I / x3cProdP I.numElts) * x3cProdP I.numElts)) := by
        ring
    _ = (primeOfIdx I.numElts * x3cProdM I) * (primeOfIdx I.numElts * x3cProdM I) := by
        rw [hmul]

private lemma prod_filter_fin_add_two {m : ℕ} (P : Fin (m + 2) → Prop) [DecidablePred P]
    (f : Fin (m + 2) → ℕ) :
    (∏ k ∈ Finset.univ.filter P, f k) =
      (∏ i : Fin m, if P ⟨i.1, by omega⟩ then f ⟨i.1, by omega⟩ else 1) *
        (if P ⟨m, by omega⟩ then f ⟨m, by omega⟩ else 1) *
        (if P ⟨m + 1, by omega⟩ then f ⟨m + 1, by omega⟩ else 1) := by
  rw [Finset.prod_filter, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  rfl

private lemma x3cToSchmidtPartition_mem_of_mem {I : ExactThreeCoverInstance}
    (hI : I ∈ exactThreeCoverLanguage) :
    x3cToSchmidtPartition I ∈ quditSchmidtPartitionLanguage := by
  obtain ⟨hWF, C, hC⟩ := (mem_exactThreeCoverLanguage_iff).mp hI
  obtain ⟨hsub, hdisj, huni⟩ :=
    (ExactThreeCoverInstance.isExactCover_iff_pairwiseDisjoint_biUnion I C).mp hC
  have hex : ∀ S : ↥C, ∃ j : Fin I.triples.length,
      (I.triples[j]).toFinset I.numElts = S.1 := by
    intro ⟨S, hSC⟩
    obtain ⟨t, ht, hSt⟩ :=
      (ExactThreeCoverInstance.mem_collection_iff).mp (hsub hSC)
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
    exact ⟨⟨j, hj⟩, hSt⟩
  choose idx hidx using hex
  have hidx_inj : Function.Injective idx := fun S₁ S₂ h ↦ by
    apply Subtype.ext
    rw [← hidx S₁, ← hidx S₂, h]
  let E_T : Finset (Fin I.triples.length) := Finset.univ.image idx
  have hprod_ET : (∏ i ∈ E_T, tripleWeight I.triples[i]) = x3cProdP I.numElts := by
    calc (∏ i ∈ E_T, tripleWeight I.triples[i])
        = ∏ S ∈ (Finset.univ : Finset ↥C), tripleWeight I.triples[idx S] :=
          Finset.prod_image fun a _ b _ h ↦ hidx_inj h
      _ = ∏ S ∈ C.attach, ∏ x ∈ S.1, primeOfIdx x.1 := by
          refine Finset.prod_congr rfl fun S _ ↦ ?_
          have ht : (I.triples[idx S]).WellFormed I.numElts :=
            hWF.2 I.triples[(idx S).1] (List.getElem_mem (idx S).2)
          rw [tripleWeight_eq_prod_toFinset ht]
          exact congrArg (Finset.prod · fun x ↦ primeOfIdx x.1) (hidx S)
      _ = ∏ S ∈ C, ∏ x ∈ S, primeOfIdx x.1 := by
          simpa using Finset.prod_attach C (fun S ↦ ∏ x ∈ S, primeOfIdx x.1)
      _ = ∏ x ∈ C.biUnion id, primeOfIdx x.1 := (Finset.prod_biUnion hdisj).symm
      _ = ∏ x : Fin I.numElts, primeOfIdx x.1 := by rw [huni]
      _ = x3cProdP I.numElts := (x3cProdP_def I.numElts).symm
  have hmulM : (∏ i ∈ E_T, tripleWeight I.triples[i]) *
      (∏ i ∈ E_Tᶜ, tripleWeight I.triples[i]) = x3cProdM I := by
    rw [Finset.prod_mul_prod_compl E_T, x3cProdM_eq_prod_fin]
  have hdvd : x3cProdP I.numElts ∣ x3cProdM I :=
    ⟨∏ i ∈ E_Tᶜ, tripleWeight I.triples[i], by rw [← hmulM, hprod_ET]⟩
  have hcompl : (∏ i ∈ E_Tᶜ, tripleWeight I.triples[i]) =
      x3cProdM I / x3cProdP I.numElts := by
    rw [hprod_ET, mul_comm] at hmulM
    exact Nat.eq_div_of_mul_eq_left (x3cProdP_pos I.numElts).ne' hmulM
  let J := x3cToSchmidtPartition I
  have hJ : J = ⟨I.triples.map tripleWeight ++
      [primeOfIdx I.numElts * (x3cProdM I / x3cProdP I.numElts),
        primeOfIdx I.numElts * x3cProdP I.numElts],
      primeOfIdx I.numElts * x3cProdM I⟩ := x3cToSchmidtPartition_of_pos hWF hdvd
  have hdiv_pos : 1 ≤ x3cProdM I / x3cProdP I.numElts :=
    Nat.div_pos (Nat.le_of_dvd (x3cProdM_pos I) hdvd) (x3cProdP_pos I.numElts)
  have hJwf : J.IsWellFormed := by
    rw [QuditSchmidtPartitionInstance.isWellFormed_iff, hJ]
    refine ⟨fun d hd ↦ ?_, Nat.mul_pos (primeOfIdx_pos I.numElts) (x3cProdM_pos I)⟩
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with ⟨t, _, rfl⟩ | rfl | rfl
    · exact tripleWeight_pos t
    · exact Nat.mul_pos (primeOfIdx_pos I.numElts) hdiv_pos
    · exact Nat.mul_pos (primeOfIdx_pos I.numElts) (x3cProdP_pos I.numElts)
  let m := I.triples.length
  have hlen : J.dims.length = m + 2 := by rw [hJ]; simp [m]
  let P_E : Fin J.dims.length → Bool := fun k ↦
    if h : k.1 < m then decide (⟨k.1, h⟩ ∈ E_T) else decide (k.1 = m)
  let E : Finset (Fin J.dims.length) := Finset.univ.filter (fun k ↦ P_E k = true)
  let dimsAt : Fin (m + 2) → ℕ := fun k ↦ J.dims[Fin.cast hlen.symm k]
  have hdims_lt : ∀ i : Fin m, dimsAt ⟨i.1, by omega⟩ = tripleWeight I.triples[i] := fun i ↦ by
    dsimp [dimsAt]
    simp only [hJ]
    rw [List.getElem_append_left (by simp [m])]
    simp
  have hdims_m : dimsAt ⟨m, by omega⟩ =
      primeOfIdx I.numElts * (x3cProdM I / x3cProdP I.numElts) := by
    dsimp [dimsAt]; simp only [hJ]; rw [List.getElem_append_right (by simp [m])]; simp [m]
  have hdims_m1 : dimsAt ⟨m + 1, by omega⟩ = primeOfIdx I.numElts * x3cProdP I.numElts := by
    dsimp [dimsAt]; simp only [hJ]; rw [List.getElem_append_right (by simp [m])]; simp [m]
  let E' : Finset (Fin (m + 2)) := E.map (finCongr hlen).toEmbedding
  have hE'mem (k : Fin (m + 2)) :
      k ∈ E' ↔ (if h : k.1 < m then ⟨k.1, h⟩ ∈ E_T else k.1 = m) := by
    simp only [E', Finset.mem_map, Equiv.coe_toEmbedding, finCongr_apply, E, Finset.mem_filter,
      Finset.mem_univ, true_and, Fin.ext_iff, Fin.val_cast]
    constructor
    · rintro ⟨a, ha, hval⟩
      dsimp only [P_E] at ha
      by_cases hk : k.1 < m
      · split_ifs at ha with ha_lt
        · simp only [decide_eq_true_eq] at ha
          simpa [hk, Fin.ext_iff, hval] using ha
        · omega
      · split_ifs at ha with ha_lt
        · omega
        · simp only [decide_eq_true_eq] at ha
          simpa [hk] using hval.symm.trans ha
    · intro hk
      refine ⟨Fin.cast hlen.symm k, ?_, rfl⟩
      dsimp only [P_E]
      simp only [Fin.val_cast]
      split_ifs <;> simp_all
  have hprodE : (∏ k ∈ E, J.dims[k]) = J.target := by
    have hcong : (∏ k ∈ E, J.dims[k]) = ∏ k ∈ E', dimsAt k := by
      rw [Finset.prod_map]; exact Finset.prod_congr rfl fun k _ ↦ rfl
    have hsplit : (∏ k ∈ E', dimsAt k) =
        (∏ k ∈ Finset.univ.filter (fun k : Fin (m + 2) ↦ k ∈ E'), dimsAt k) := by
      congr 1; ext k; simp
    rw [hcong, hsplit, prod_filter_fin_add_two]
    have h1 : (∏ i : Fin m, if (⟨i.1, by omega⟩ : Fin (m + 2)) ∈ E'
        then dimsAt ⟨i.1, by omega⟩ else 1) = ∏ i ∈ E_T, tripleWeight I.triples[i] := by
      rw [← Finset.prod_filter]
      refine Finset.prod_congr (by ext i; simp [hE'mem]) fun i _ ↦ hdims_lt i
    have hm_in : (⟨m, by omega⟩ : Fin (m + 2)) ∈ E' := (hE'mem _).mpr (by simp)
    have hm1_notin : (⟨m + 1, by omega⟩ : Fin (m + 2)) ∉ E' := by simp [hE'mem]
    have h2 : (if (⟨m, by omega⟩ : Fin (m + 2)) ∈ E' then dimsAt ⟨m, by omega⟩ else 1) =
        primeOfIdx I.numElts * (x3cProdM I / x3cProdP I.numElts) := by
      simp only [hm_in, ↓reduceIte, hdims_m]
    have h3 : (if (⟨m + 1, by omega⟩ : Fin (m + 2)) ∈ E'
        then dimsAt ⟨m + 1, by omega⟩ else 1) = 1 := by
      simp only [hm1_notin, ↓reduceIte]
    rw [h1, h2, h3, mul_one, hprod_ET, hJ]
    dsimp only
    rw [mul_left_comm, Nat.mul_div_cancel' hdvd]
  have hprodEc : (∏ k ∈ Eᶜ, J.dims[k]) = J.target := by
    have hEc : Eᶜ.map (finCongr hlen).toEmbedding = E'ᶜ := by
      ext k; simp [E', Finset.mem_compl]
    have hcong : (∏ k ∈ Eᶜ, J.dims[k]) = ∏ k ∈ E'ᶜ, dimsAt k := by
      rw [← hEc, Finset.prod_map]; exact Finset.prod_congr rfl fun k _ ↦ rfl
    have hsplit : (∏ k ∈ E'ᶜ, dimsAt k) =
        (∏ k ∈ Finset.univ.filter (fun k : Fin (m + 2) ↦ k ∉ E'), dimsAt k) := by
      congr 1; ext k; simp
    rw [hcong, hsplit, prod_filter_fin_add_two]
    have h1 : (∏ i : Fin m, if (⟨i.1, by omega⟩ : Fin (m + 2)) ∉ E'
        then dimsAt ⟨i.1, by omega⟩ else 1) = ∏ i ∈ E_Tᶜ, tripleWeight I.triples[i] := by
      rw [← Finset.prod_filter]
      refine Finset.prod_congr (by ext i; simp [hE'mem]) fun i _ ↦ hdims_lt i
    have hm_in : (⟨m, by omega⟩ : Fin (m + 2)) ∈ E' := (hE'mem _).mpr (by simp)
    have hm1_notin : (⟨m + 1, by omega⟩ : Fin (m + 2)) ∉ E' := by simp [hE'mem]
    have h2 : (if (⟨m, by omega⟩ : Fin (m + 2)) ∉ E' then dimsAt ⟨m, by omega⟩ else 1) = 1 := by
      simp only [hm_in, not_true_eq_false, ↓reduceIte]
    have h3 : (if (⟨m + 1, by omega⟩ : Fin (m + 2)) ∉ E'
        then dimsAt ⟨m + 1, by omega⟩ else 1) = primeOfIdx I.numElts * x3cProdP I.numElts := by
      simp only [hm1_notin, not_false_eq_true, ↓reduceIte, hdims_m1]
    rw [h1, h2, h3, mul_one, hcompl, hJ]
    dsimp only
    rw [mul_left_comm, Nat.div_mul_cancel hdvd]
  exact (mem_quditSchmidtPartitionLanguage_iff J).mpr ⟨hJwf, E, hprodE.ge, hprodEc.ge⟩

private lemma exactCover_of_prod_tripleWeight_eq {I : ExactThreeCoverInstance}
    (hWF : I.IsWellFormed) (F : Finset (Fin I.triples.length))
    (hprod : (∏ i ∈ F, tripleWeight I.triples[i]) = x3cProdP I.numElts) :
    I.HasExactCover := by
  let n := I.numElts
  let S : Fin I.triples.length → Finset (Fin n) := fun i ↦ (I.triples[i]).toFinset n
  have hprodS : (∏ i ∈ F, ∏ x ∈ S i, primeOfIdx x.1) = ∏ x : Fin n, primeOfIdx x.1 := by
    calc (∏ i ∈ F, ∏ x ∈ S i, primeOfIdx x.1)
        = ∏ i ∈ F, tripleWeight I.triples[i] := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          exact (tripleWeight_eq_prod_toFinset (hWF.2 _ (List.getElem_mem _))).symm
      _ = x3cProdP n := hprod
      _ = ∏ x : Fin n, primeOfIdx x.1 := x3cProdP_def n
  have hcov : ∀ x : Fin n, ∃ i ∈ F, x ∈ S i := by
    intro x
    have hdx : primeOfIdx x.1 ∣ ∏ i ∈ F, ∏ y ∈ S i, primeOfIdx y.1 := by
      rw [hprodS]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ x)
    obtain ⟨i, hiF, hdi⟩ :=
      (prime_dvd_finset_prod_iff (prime_primeOfIdx x.1) _ _).mp hdx
    obtain ⟨y, hyS, hxy⟩ :=
      (prime_dvd_finset_prod_iff (prime_primeOfIdx x.1) _ _).mp hdi
    have hpk := prime_primeOfIdx y.1
    have hpx := prime_primeOfIdx x.1
    have heq : primeOfIdx x.1 = primeOfIdx y.1 := (hpk.dvd_iff_eq hpx.ne_one).mp hxy |>.symm
    have hval : x = y := Fin.ext (primeOfIdx_strictMono.injective heq)
    exact ⟨i, hiF, hval ▸ hyS⟩
  have hdisj : ∀ i₁ ∈ F, ∀ i₂ ∈ F, i₁ ≠ i₂ → Disjoint (S i₁) (S i₂) := by
    intro i₁ hi₁ i₂ hi₂ hne
    rw [Finset.disjoint_left]
    intro x₀ hx₁ hx₂
    have hrhs : (∏ x : Fin n, primeOfIdx x.1) =
        primeOfIdx x₀.1 * ∏ x ∈ Finset.univ.erase x₀, primeOfIdx x.1 :=
      (Finset.mul_prod_erase Finset.univ (fun x : Fin n ↦ primeOfIdx x.1)
        (Finset.mem_univ x₀)).symm
    have hlhs : primeOfIdx x₀.1 * primeOfIdx x₀.1 ∣
        ∏ i ∈ F, ∏ y ∈ S i, primeOfIdx y.1 := by
      have h1 : (∏ i ∈ F, ∏ y ∈ S i, primeOfIdx y.1) =
          (∏ y ∈ S i₁, primeOfIdx y.1) *
            ∏ i ∈ F.erase i₁, ∏ y ∈ S i, primeOfIdx y.1 :=
        (Finset.mul_prod_erase F (fun i ↦ ∏ y ∈ S i, primeOfIdx y.1) hi₁).symm
      have h2 : (∏ i ∈ F.erase i₁, ∏ y ∈ S i, primeOfIdx y.1) =
          (∏ y ∈ S i₂, primeOfIdx y.1) *
            ∏ i ∈ (F.erase i₁).erase i₂, ∏ y ∈ S i, primeOfIdx y.1 :=
        (Finset.mul_prod_erase (F.erase i₁) (fun i ↦ ∏ y ∈ S i, primeOfIdx y.1)
          (Finset.mem_erase.mpr ⟨hne.symm, hi₂⟩)).symm
      rw [h1, h2]
      have hd1 : primeOfIdx x₀.1 ∣ ∏ y ∈ S i₁, primeOfIdx y.1 :=
        Finset.dvd_prod_of_mem _ hx₁
      have hd2 : primeOfIdx x₀.1 ∣ ∏ y ∈ S i₂, primeOfIdx y.1 :=
        Finset.dvd_prod_of_mem _ hx₂
      calc primeOfIdx x₀.1 * primeOfIdx x₀.1
          ∣ (∏ y ∈ S i₁, primeOfIdx y.1) * (∏ y ∈ S i₂, primeOfIdx y.1) := mul_dvd_mul hd1 hd2
        _ ∣ (∏ y ∈ S i₁, primeOfIdx y.1) *
              ((∏ y ∈ S i₂, primeOfIdx y.1) *
                ∏ i ∈ (F.erase i₁).erase i₂, ∏ y ∈ S i, primeOfIdx y.1) := by
          rw [← mul_assoc]
          exact dvd_mul_right _ _
    rw [hprodS, hrhs] at hlhs
    have hdiv : primeOfIdx x₀.1 ∣ ∏ x ∈ Finset.univ.erase x₀, primeOfIdx x.1 :=
      (Nat.mul_dvd_mul_iff_left (primeOfIdx_pos x₀.1)).mp hlhs
    obtain ⟨y, hy, hxy⟩ :=
      (prime_dvd_finset_prod_iff (prime_primeOfIdx x₀.1) _ _).mp hdiv
    have heq : primeOfIdx x₀.1 = primeOfIdx y.1 :=
      ((prime_primeOfIdx y.1).dvd_iff_eq (prime_primeOfIdx x₀.1).ne_one).mp hxy |>.symm
    have hval : x₀ = y := Fin.ext (primeOfIdx_strictMono.injective heq)
    exact (Finset.mem_erase.mp hy).1 hval.symm
  let C : Finset (Finset (Fin n)) := F.image S
  refine ⟨C, (ExactThreeCoverInstance.isExactCover_iff_pairwiseDisjoint_biUnion I C).mpr
    ⟨?_, ?_, ?_⟩⟩
  · intro A hA
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
    exact (ExactThreeCoverInstance.mem_collection_iff).mpr
      ⟨I.triples[i], List.getElem_mem _, rfl⟩
  · intro A₁ hA₁ A₂ hA₂ hne
    obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp hA₁
    obtain ⟨i₂, hi₂, rfl⟩ := Finset.mem_image.mp hA₂
    have hi_ne : i₁ ≠ i₂ := fun h ↦ hne (congrArg S h)
    exact hdisj i₁ hi₁ i₂ hi₂ hi_ne
  · ext x
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    obtain ⟨i, hiF, hxi⟩ := hcov x
    exact ⟨S i, Finset.mem_image_of_mem S hiF, hxi⟩

private lemma mem_of_x3cToSchmidtPartition_mem {I : ExactThreeCoverInstance}
    (hJ : x3cToSchmidtPartition I ∈ quditSchmidtPartitionLanguage) :
    I ∈ exactThreeCoverLanguage := by
  have hcond : I.IsWellFormed ∧ x3cProdP I.numElts ∣ x3cProdM I := by
    by_contra hneg
    rw [x3cToSchmidtPartition_of_neg hneg] at hJ
    exact noWitnessQuditSchmidtPartition_not_mem hJ
  obtain ⟨hWF, hdvd⟩ := hcond
  let J := x3cToSchmidtPartition I
  have hJeq : J = ⟨I.triples.map tripleWeight ++
      [primeOfIdx I.numElts * (x3cProdM I / x3cProdP I.numElts),
        primeOfIdx I.numElts * x3cProdP I.numElts],
      primeOfIdx I.numElts * x3cProdM I⟩ := x3cToSchmidtPartition_of_pos hWF hdvd
  obtain ⟨_, E, hEge, hEcge⟩ := (mem_quditSchmidtPartitionLanguage_iff J).mp hJ
  let T := primeOfIdx I.numElts * x3cProdM I
  have hTpos : 0 < T := Nat.mul_pos (primeOfIdx_pos I.numElts) (x3cProdM_pos I)
  have hTge1 : T ≤ ∏ k ∈ E, J.dims[k] := by simpa [J, hJeq, T] using hEge
  have hTge2 : T ≤ ∏ k ∈ Eᶜ, J.dims[k] := by simpa [J, hJeq, T] using hEcge
  have hprodAll : (∏ k ∈ E, J.dims[k]) * (∏ k ∈ Eᶜ, J.dims[k]) = T * T := by
    rw [Finset.prod_mul_prod_compl E]
    exact x3cToSchmidtPartition_prod_dims hWF hdvd
  have hEeq : (∏ k ∈ E, J.dims[k]) = T := by nlinarith
  have hEceq : (∏ k ∈ Eᶜ, J.dims[k]) = T := by nlinarith
  let m := I.triples.length
  have hlen : J.dims.length = m + 2 := by rw [hJeq]; simp [m]
  let dimsAt : Fin (m + 2) → ℕ := fun k ↦ J.dims[Fin.cast hlen.symm k]
  have hdims_lt : ∀ i : Fin m, dimsAt ⟨i.1, by omega⟩ = tripleWeight I.triples[i] := fun i ↦ by
    dsimp [dimsAt]; simp only [hJeq]
    rw [List.getElem_append_left (by simp [m])]; simp
  have hdims_m : dimsAt ⟨m, by omega⟩ =
      primeOfIdx I.numElts * (x3cProdM I / x3cProdP I.numElts) := by
    dsimp [dimsAt]; simp only [hJeq]; rw [List.getElem_append_right (by simp [m])]; simp [m]
  have hdims_m1 : dimsAt ⟨m + 1, by omega⟩ = primeOfIdx I.numElts * x3cProdP I.numElts := by
    dsimp [dimsAt]; simp only [hJeq]; rw [List.getElem_append_right (by simp [m])]; simp [m]
  let E' : Finset (Fin (m + 2)) := E.map (finCongr hlen).toEmbedding
  have hprodE' : (∏ k ∈ E', dimsAt k) = T := by
    rw [← hEeq, Finset.prod_map]; exact Finset.prod_congr rfl fun k _ ↦ rfl
  have hprodEc' : (∏ k ∈ E'ᶜ, dimsAt k) = T := by
    have hEc : Eᶜ.map (finCongr hlen).toEmbedding = E'ᶜ := by
      ext k; simp [E', Finset.mem_compl]
    rw [← hEceq, ← hEc, Finset.prod_map]; exact Finset.prod_congr rfl fun k _ ↦ rfl
  have hnot_dvd : ∀ S : Finset (Fin m),
      ¬ primeOfIdx I.numElts ∣ ∏ i ∈ S, tripleWeight I.triples[i] := by
    intro S hd
    obtain ⟨i, _, hi⟩ := (prime_dvd_finset_prod_iff (prime_primeOfIdx I.numElts) _ _).mp hd
    exact prime_numElts_not_dvd_tripleWeight (hWF.2 _ (List.getElem_mem _)) hi
  let k1 : Fin (m + 2) := ⟨m, by omega⟩
  let k2 : Fin (m + 2) := ⟨m + 1, by omega⟩
  have splitProd (S : Finset (Fin (m + 2))) :
      (∏ k ∈ S, dimsAt k) =
        (∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ (⟨i.1, by omega⟩ : Fin (m + 2)) ∈ S),
          tripleWeight I.triples[i]) *
        (if k1 ∈ S then primeOfIdx I.numElts * (x3cProdM I / x3cProdP I.numElts) else 1) *
        (if k2 ∈ S then primeOfIdx I.numElts * x3cProdP I.numElts else 1) := by
    have hflt : (∏ k ∈ S, dimsAt k) =
        ∏ k ∈ Finset.univ.filter (fun k : Fin (m + 2) ↦ k ∈ S), dimsAt k := by
      congr 1; ext k; simp
    rw [hflt, prod_filter_fin_add_two]
    have hpre : (∏ i : Fin m, if (⟨i.1, by omega⟩ : Fin (m + 2)) ∈ S
        then dimsAt ⟨i.1, by omega⟩ else 1) =
        ∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ (⟨i.1, by omega⟩ : Fin (m + 2)) ∈ S),
          tripleWeight I.triples[i] := by
      rw [← Finset.prod_filter]
      exact Finset.prod_congr rfl fun i _ ↦ hdims_lt i
    rw [hpre, hdims_m, hdims_m1]
  have hk12 : (k1 ∈ E' ∧ k2 ∉ E') ∨ (k1 ∉ E' ∧ k2 ∈ E') := by
    by_cases h1 : k1 ∈ E' <;> by_cases h2 : k2 ∈ E'
    · exfalso
      have hsp := splitProd E'ᶜ
      simp only [Finset.mem_compl, h1, h2, not_true_eq_false, ↓reduceIte, mul_one] at hsp
      rw [hprodEc'] at hsp
      exact hnot_dvd _ ⟨x3cProdM I, by simpa [T] using hsp.symm⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exfalso
      have hsp := splitProd E'
      simp only [h1, h2, ↓reduceIte, mul_one] at hsp
      rw [hprodE'] at hsp
      exact hnot_dvd _ ⟨x3cProdM I, by simpa [T] using hsp.symm⟩
  have hF_eq : ∃ F : Finset (Fin m), (∏ i ∈ F, tripleWeight I.triples[i]) = x3cProdP I.numElts := by
    have extractF : ∀ {F : Finset (Fin m)},
        (∏ i ∈ F, tripleWeight I.triples[i]) *
          (primeOfIdx I.numElts * (x3cProdM I / x3cProdP I.numElts)) = T →
        (∏ i ∈ F, tripleWeight I.triples[i]) = x3cProdP I.numElts := by
      intro F hF
      have hP_eq : x3cProdP I.numElts *
          (primeOfIdx I.numElts * (x3cProdM I / x3cProdP I.numElts)) = T := by
        dsimp only [T]
        rw [mul_left_comm, Nat.mul_div_cancel' hdvd]
      have hpos : 0 < primeOfIdx I.numElts * (x3cProdM I / x3cProdP I.numElts) :=
        Nat.mul_pos (primeOfIdx_pos _)
          (Nat.div_pos (Nat.le_of_dvd (x3cProdM_pos _) hdvd) (x3cProdP_pos _))
      exact Nat.mul_right_cancel hpos (hF.trans hP_eq.symm)
    rcases hk12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hsp := splitProd E'
      simp only [h1, h2, ↓reduceIte, mul_one] at hsp
      exact ⟨_, extractF (hsp.symm.trans hprodE')⟩
    · have hsp := splitProd E'ᶜ
      simp only [Finset.mem_compl, h1, h2, not_false_eq_true, not_true_eq_false, ↓reduceIte,
        mul_one] at hsp
      exact ⟨_, extractF (hsp.symm.trans hprodEc')⟩
  obtain ⟨F, hF⟩ := hF_eq
  exact (mem_exactThreeCoverLanguage_iff).mpr
    ⟨hWF, exactCover_of_prod_tripleWeight_eq hWF F hF⟩

/-- Exact membership equivalence for the prime-product Karp reduction `x3cToSchmidtPartition`. -/
theorem x3cToSchmidtPartition_mem_iff (I : ExactThreeCoverInstance) :
    I ∈ exactThreeCoverLanguage ↔ x3cToSchmidtPartition I ∈ quditSchmidtPartitionLanguage :=
  ⟨x3cToSchmidtPartition_mem_of_mem, mem_of_x3cToSchmidtPartition_mem⟩

/-- `exactThreeCoverLanguage` is polynomial-time many-one reducible to
`quditSchmidtPartitionLanguage`. -/
theorem polyTimeManyOneReducible_exactThreeCover_schmidtPartition :
    PolyTimeManyOneReducible encodeExactThreeCover encodeQuditSchmidtPartition
      exactThreeCoverLanguage quditSchmidtPartitionLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨x3cToSchmidtPartition, computableInPolyTime_x3cToSchmidtPartition,
      x3cToSchmidtPartition_mem_iff⟩

end Papers.arxiv_2411_02473
