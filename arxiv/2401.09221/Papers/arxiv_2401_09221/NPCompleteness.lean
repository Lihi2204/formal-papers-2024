module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yair Zadok, Nadav Voloch, Noa Voloch-Bloch,
   Maor Meir Hajaj, "Multiple Subset Problem as an encryption scheme for communication",
   arXiv:2401.09221, https://arxiv.org/abs/2401.09221. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.SubsetSum
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Basic
public import Papers.arxiv_2401_09221.Defs

import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# NP-Completeness of the Multiple Integrated Subset Problem (MISSP)

This module proves that the Multiple Integrated Subset Problem (`MISSP`), as well as its
cryptographic equal-size positive-integer specialization (`EqualSizePositiveMISSP`), are
`NP`-complete (`arXiv:2401.09221`, Abstract and §2–§3) in `Cslib.Complexity`'s multi-tape Turing
machine complexity framework under standard Lean axioms.

## Main definitions

- `Papers.arxiv_2401_09221.encMISSP`: canonical binary encoding of `MISSPInstance`.
- `Papers.arxiv_2401_09221.misspCheck`: polynomial-time mask witness checker for `MISSP`.
- `Papers.arxiv_2401_09221.isEqualSizePositiveBool`: polynomial-time check of equal positive set
  sizes and strictly positive entries.
- `Papers.arxiv_2401_09221.subsetSumToMISSP`: polynomial-time many-one reduction from
  `Cslib.Complexity.SubsetSum` to `MISSP`.
- `Papers.arxiv_2401_09221.subsetSumToEqualSizePositiveMISSP`: polynomial-time many-one reduction
  from `Cslib.Complexity.SubsetSum` to `EqualSizePositiveMISSP`.

## Main results

- `Papers.arxiv_2401_09221.missp_mem_NP`: `MISSP ∈ NP encMISSP`.
- `Papers.arxiv_2401_09221.polyTimeReducible_subsetSum_missp`,
  `Papers.arxiv_2401_09221.missp_npHard`, `Papers.arxiv_2401_09221.missp_npComplete`:
  `MISSP` is `NP`-complete.
- `Papers.arxiv_2401_09221.equalSizePositiveMISSP_mem_NP`,
  `Papers.arxiv_2401_09221.polyTimeReducible_subsetSum_equalSizePositiveMISSP`,
  `Papers.arxiv_2401_09221.equalSizePositiveMISSP_npHard`,
  `Papers.arxiv_2401_09221.equalSizePositiveMISSP_npComplete`:
  `EqualSizePositiveMISSP` is `NP`-complete.
-/

public section

namespace Papers.arxiv_2401_09221

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Binary Encoding of MISSP Instances -/

/-- Canonical binary encoding of `MISSPInstance`: a framed list of framed lists of binary natural
numbers. -/
@[expose] def encMISSP : MISSPInstance ↪ List Bool :=
  ⟨fun x ↦ encList (encList encNat) x.sets, fun _ _ h ↦
    MISSPInstance.ext ((encList (encList encNat)).injective h)⟩

@[local fun_prop]
private theorem computableInPolyTime_misspSets :
    ComputableInPolyTime MISSPInstance.sets encMISSP (encList (encList encNat)) :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

@[local fun_prop]
private theorem computableInPolyTime_misspMk :
    ComputableInPolyTime MISSPInstance.mk (encList (encList encNat)) encMISSP :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

/-! ### NP Membership of MISSP and EqualSizePositiveMISSP -/

/-- Polynomial-time certificate check for `MISSP`: given an instance `x` and a list of Boolean
selection masks `masks` (one per set in `x.sets`), check that `x.sets` is nonempty, `masks` has
the same length as `x.sets`, every selected sublist is nonempty, and all selected sublists have the
same sum. -/
@[expose] def misspCheck (p : MISSPInstance × List (List Bool)) : Bool :=
  let sets := p.1.sets
  let masks := p.2
  let selected := (sets.zip masks).map fun pair ↦ maskSelect pair.1 pair.2
  let sums : List ℕ := selected.map List.sum
  let target : ℕ := sums.headD 0
  !sets.isEmpty && decide (masks.length = sets.length) &&
    selected.all (fun s ↦ !s.isEmpty) &&
    sums.all (fun s ↦ decide (s = target))

/-- Polynomial-time check of `IsEqualSizePositive`: `x.sets` is nonempty, the common set length
`m` is positive, every set has length `m`, and every item is nonzero. -/
@[expose] def isEqualSizePositiveBool (x : MISSPInstance) : Bool :=
  let m := (x.sets.headD []).length
  !x.sets.isEmpty && decide (0 < m) &&
    x.sets.all (fun B ↦ decide (B.length = m)) &&
    x.sets.all (fun B ↦ B.all (fun a ↦ decide (a ≠ 0)))

/-- Polynomial-time certificate check for `EqualSizePositiveMISSP`. -/
@[expose] def equalSizePositiveCheck (p : MISSPInstance × List (List Bool)) : Bool :=
  isEqualSizePositiveBool p.1 && misspCheck p

private theorem length_encList_masks_le {As : List (List ℕ)} {masks : List (List Bool)}
    (hlen : masks.length = As.length)
    (hrow : ∀ i (hi : i < As.length), (masks[i]'(hlen ▸ hi)).length = As[i].length) :
    (encList encBits masks).length ≤ (encList (encList encNat) As).length := by
  induction As generalizing masks with
  | nil =>
    have hnil : masks = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst hnil
    simp
  | cons A As ih =>
    cases masks with
    | nil => simp at hlen
    | cons m ms =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hm : m.length = A.length := hrow 0 (by simp)
      have hms : (encList encBits ms).length ≤ (encList (encList encNat) As).length := by
        refine ih hlen fun i hi ↦ hrow (i + 1) (by simpa using hi)
      have hA : A.length ≤ (encList encNat A).length := length_le_length_encList encNat A
      have hm_enc : (encBits m).length = m.length := rfl
      simp only [encList_cons, List.length_append, length_frame, hm_enc]
      omega

private theorem misspCheck_sound {x : MISSPInstance} {masks : List (List Bool)}
    (h : misspCheck (x, masks) = true) : x ∈ MISSP := by
  simp only [misspCheck, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    decide_eq_true_eq, List.all_eq_true, List.mem_map] at h
  rcases h with ⟨⟨⟨hne, hlen⟩, hnonempty⟩, hsums⟩
  set selected := (x.sets.zip masks).map fun pair ↦ maskSelect pair.1 pair.2
  set target := (selected.map List.sum).headD 0
  refine mem_MISSP_iff.mpr ⟨target, isCommonSubsetSum_iff.mpr ⟨hne, fun A hA ↦ ?_⟩⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hA
  have him : i < masks.length := hlen.symm ▸ hi
  have hpair : (x.sets[i], masks[i]) ∈ x.sets.zip masks := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [hi, him], by simp⟩
  have hsel_ne : maskSelect x.sets[i] masks[i] ≠ [] :=
    hnonempty _ ⟨(x.sets[i], masks[i]), hpair, rfl⟩
  have hsel_sum : (maskSelect x.sets[i] masks[i]).sum = target :=
    hsums _ ⟨maskSelect x.sets[i] masks[i], ⟨(x.sets[i], masks[i]), hpair, rfl⟩, rfl⟩
  exact isNonemptySubsetSum_of_sublist (maskSelect_sublist _ _) hsel_ne hsel_sum

private theorem misspCheck_complete {x : MISSPInstance} (hx : x ∈ MISSP) :
    ∃ masks : List (List Bool), misspCheck (x, masks) = true ∧
      (encList encBits masks).length ≤ (Polynomial.X).eval (encMISSP x).length := by
  obtain ⟨s, hs⟩ := mem_MISSP_iff.mp hx
  obtain ⟨hne, hall⟩ := isCommonSubsetSum_iff.mp hs
  have hex : ∀ A ∈ x.sets, ∃ m : List Bool, m.length = A.length ∧
      maskSelect A m ≠ [] ∧ (maskSelect A m).sum = s := by
    intro A hA
    obtain ⟨B, hB, hBne, hBsum⟩ := isNonemptySubsetSum_iff_sublist.mp (hall A hA)
    obtain ⟨m, hmlen, hmsel⟩ := exists_maskSelect_eq hB
    exact ⟨m, hmlen, hmsel ▸ hBne, hmsel ▸ hBsum⟩
  classical
  let mkMask (A : List ℕ) : List Bool :=
    if h : A ∈ x.sets then (hex A h).choose else []
  let masks := x.sets.map mkMask
  have hlen : masks.length = x.sets.length := List.length_map _
  have hrow : ∀ i (hi : i < x.sets.length),
      (masks[i]'(hlen ▸ hi)).length = x.sets[i].length ∧
        maskSelect x.sets[i] (masks[i]'(hlen ▸ hi)) ≠ [] ∧
        (maskSelect x.sets[i] (masks[i]'(hlen ▸ hi))).sum = s := by
    intro i hi
    have hmem : x.sets[i] ∈ x.sets := List.getElem_mem hi
    have hmask : masks[i]'(hlen ▸ hi) = (hex x.sets[i] hmem).choose := by
      simp [masks, mkMask, hmem]
    rw [hmask]
    exact (hex x.sets[i] hmem).choose_spec
  have hsel_all : ∀ p ∈ (x.sets.zip masks),
      maskSelect p.1 p.2 ≠ [] ∧ (maskSelect p.1 p.2).sum = s := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    have hi' : i < x.sets.length := by simpa [hlen] using hi
    simpa [List.getElem_zip] using (hrow i hi').2
  have hhead : (((x.sets.zip masks).map fun pair ↦ maskSelect pair.1 pair.2).map
      List.sum).headD 0 = s := by
    have hzip_ne : x.sets.zip masks ≠ [] := by
      intro hnil
      have hlen0 := congrArg List.length hnil
      simp only [List.length_zip, hlen, min_self, List.length_nil] at hlen0
      exact hne (List.eq_nil_of_length_eq_zero hlen0)
    cases hz : x.sets.zip masks with
    | nil => exact (hzip_ne hz).elim
    | cons p ps =>
      have hp : p ∈ x.sets.zip masks := by simp [hz]
      simpa only [List.map_cons, List.headD_cons] using (hsel_all p hp).2
  refine ⟨masks, ?_, ?_⟩
  · simp only [misspCheck, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      decide_eq_true_eq, List.all_eq_true, List.mem_map]
    refine ⟨⟨⟨hne, hlen⟩, ?_⟩, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact (hsel_all p hp).1
    · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      rw [hhead]
      exact (hsel_all p hp).2
  · rw [Polynomial.eval_X]
    exact length_encList_masks_le hlen (fun i hi ↦ (hrow i hi).1)

private theorem isEqualSizePositiveBool_eq_true_iff (x : MISSPInstance) :
    isEqualSizePositiveBool x = true ↔ IsEqualSizePositive x := by
  simp only [isEqualSizePositiveBool, isEqualSizePositive_iff, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨hne, hpos⟩, hlen⟩, hall⟩
    refine ⟨hne, ⟨(x.sets.headD []).length, hpos, hlen⟩, fun A hA a ha ↦ ?_⟩
    exact Nat.pos_of_ne_zero (hall A hA a ha)
  · rintro ⟨hne, ⟨m, hm, hlen⟩, hall⟩
    have hhead_mem : x.sets.headD [] ∈ x.sets := by
      cases hs : x.sets with
      | nil => exact (hne hs).elim
      | cons A As => simp
    have hhead_len : (x.sets.headD []).length = m := hlen _ hhead_mem
    refine ⟨⟨⟨hne, hhead_len ▸ hm⟩, fun B hB ↦ hhead_len ▸ hlen B hB⟩,
      fun B hB a ha ↦ Nat.ne_of_gt (hall B hB a ha)⟩

private theorem computableInPolyTime_misspCheck :
    ComputableInPolyTime misspCheck (encPair encMISSP (encList encBits)) encBool := by
  have hsets : ComputableInPolyTime (fun p : MISSPInstance × List (List Bool) ↦ p.1.sets)
      (encPair encMISSP (encList encBits)) (encList (encList encNat)) := by fun_prop
  have hmasks : ComputableInPolyTime (fun p : MISSPInstance × List (List Bool) ↦ p.2)
      (encPair encMISSP (encList encBits)) (encList encBits) := by fun_prop
  have hzip : ComputableInPolyTime
      (fun p : MISSPInstance × List (List Bool) ↦ p.1.sets.zip p.2)
      (encPair encMISSP (encList encBits)) (encList (encPair (encList encNat) encBits)) :=
    (zip (encList encNat) encBits).comp (hsets.prod hmasks)
  have hsel : ComputableInPolyTime
      (fun p : MISSPInstance × List (List Bool) ↦
        (p.1.sets.zip p.2).map fun pair ↦ maskSelect pair.1 pair.2)
      (encPair encMISSP (encList encBits)) (encList (encList encNat)) :=
    (ComputableInPolyTime.map (computableInPolyTime_maskSelect encNat)).comp hzip
  have hsums : ComputableInPolyTime
      (fun p : MISSPInstance × List (List Bool) ↦
        ((p.1.sets.zip p.2).map fun pair ↦ maskSelect pair.1 pair.2).map List.sum)
      (encPair encMISSP (encList encBits)) (encList encNat) :=
    (ComputableInPolyTime.map binary_sum).comp hsel
  have htarget : ComputableInPolyTime
      (fun p : MISSPInstance × List (List Bool) ↦
        (((p.1.sets.zip p.2).map fun pair ↦ maskSelect pair.1 pair.2).map List.sum).headD 0)
      (encPair encMISSP (encList encBits)) encNat :=
    listHeadDWithInput hsums (const 0)
  have hne : ComputableInPolyTime (fun p : MISSPInstance × List (List Bool) ↦ !p.1.sets.isEmpty)
      (encPair encMISSP (encList encBits)) encBool :=
    bool_not.comp ((listIsEmpty' (encList encNat)).comp hsets)
  have hlen : ComputableInPolyTime
      (fun p : MISSPInstance × List (List Bool) ↦ decide (p.2.length = p.1.sets.length))
      (encPair encMISSP (encList encBits)) encBool :=
    decide_eq' ((length_list encBits).comp hmasks) ((length_list (encList encNat)).comp hsets)
  have hsel_ne : ComputableInPolyTime
      (fun p : MISSPInstance × List (List Bool) ↦
        ((p.1.sets.zip p.2).map fun pair ↦ maskSelect pair.1 pair.2).all fun s ↦ !s.isEmpty)
      (encPair encMISSP (encList encBits)) encBool :=
    allWithInput hsel
      (bool_not.comp ((listIsEmpty' encNat).comp (snd (encPair encMISSP (encList encBits))
        (encList encNat))))
  have hsums_eq : ComputableInPolyTime
      (fun p : MISSPInstance × List (List Bool) ↦
        (((p.1.sets.zip p.2).map fun pair ↦ maskSelect pair.1 pair.2).map List.sum).all
          fun s ↦ decide (s = (((p.1.sets.zip p.2).map fun pair ↦ maskSelect pair.1 pair.2).map
            List.sum).headD 0))
      (encPair encMISSP (encList encBits)) encBool :=
    allWithInput hsums
      (decide_eq' (snd (encPair encMISSP (encList encBits)) encNat)
        (htarget.comp (fst (encPair encMISSP (encList encBits)) encNat)))
  unfold misspCheck
  exact bool_and' (bool_and' (bool_and' hne hlen) hsel_ne) hsums_eq

private theorem computableInPolyTime_isEqualSizePositiveBool :
    ComputableInPolyTime isEqualSizePositiveBool encMISSP encBool := by
  have hsets : ComputableInPolyTime MISSPInstance.sets encMISSP (encList (encList encNat)) := by
    fun_prop
  have hhead : ComputableInPolyTime (fun x : MISSPInstance ↦ x.sets.headD [])
      encMISSP (encList encNat) :=
    listHeadDWithInput hsets (const [])
  have hm : ComputableInPolyTime (fun x : MISSPInstance ↦ (x.sets.headD []).length)
      encMISSP encUnary :=
    (length_list encNat).comp hhead
  have hne : ComputableInPolyTime (fun x : MISSPInstance ↦ !x.sets.isEmpty) encMISSP encBool :=
    bool_not.comp ((listIsEmpty' (encList encNat)).comp hsets)
  have hmpos : ComputableInPolyTime
      (fun x : MISSPInstance ↦ decide (0 < (x.sets.headD []).length)) encMISSP encBool := by
    fun_prop
  have hlen : ComputableInPolyTime
      (fun x : MISSPInstance ↦ x.sets.all fun B ↦ decide (B.length = (x.sets.headD []).length))
      encMISSP encBool :=
    allWithInput hsets
      (decide_eq' ((length_list encNat).comp (snd encMISSP (encList encNat)))
        (hm.comp (fst encMISSP (encList encNat))))
  have hpos_entries : ComputableInPolyTime
      (fun x : MISSPInstance ↦ x.sets.all fun B ↦ B.all fun a ↦ decide (a ≠ 0))
      encMISSP encBool := by
    refine allWithInput hsets ?_
    refine allWithInput (snd encMISSP (encList encNat)) ?_
    exact decide_ne (snd (encPair encMISSP (encList encNat)) encNat) (const 0)
  unfold isEqualSizePositiveBool
  exact bool_and' (bool_and' (bool_and' hne hmpos) hlen) hpos_entries

/-- `MISSP` belongs to `NP` (`arXiv:2401.09221`, Abstract and §2). -/
theorem missp_mem_NP : MISSP ∈ NP encMISSP :=
  mem_NP_of_check (Decoder.list Decoder.bits) (p := Polynomial.X)
    computableInPolyTime_misspCheck
    (fun _ _ h ↦ misspCheck_sound h)
    (fun _ hx ↦ misspCheck_complete hx)

/-- `EqualSizePositiveMISSP` belongs to `NP` (`arXiv:2401.09221`, §2–§3). -/
theorem equalSizePositiveMISSP_mem_NP : EqualSizePositiveMISSP ∈ NP encMISSP := by
  refine mem_NP_of_check (Decoder.list Decoder.bits) (p := Polynomial.X)
    (check := equalSizePositiveCheck) ?_ ?_ ?_
  · unfold equalSizePositiveCheck
    exact bool_and' (computableInPolyTime_isEqualSizePositiveBool.comp
      (fst encMISSP (encList encBits))) computableInPolyTime_misspCheck
  · intro x masks h
    simp only [equalSizePositiveCheck, Bool.and_eq_true] at h
    exact mem_equalSizePositiveMISSP_iff.mpr
      ⟨(isEqualSizePositiveBool_eq_true_iff x).mp h.1, misspCheck_sound h.2⟩
  · intro x hx
    obtain ⟨heq, hmissp⟩ := mem_equalSizePositiveMISSP_iff.mp hx
    obtain ⟨masks, hchk, hlen⟩ := misspCheck_complete hmissp
    exact ⟨masks, by simp [equalSizePositiveCheck, (isEqualSizePositiveBool_eq_true_iff x).mpr heq,
      hchk], hlen⟩

/-! ### Polynomial-Time Reduction from SubsetSum to MISSP (Abstract & §2) -/

/-- Many-one reduction from `SubsetSum` to `MISSP`: if the target is `0` (trivially solvable by the
empty subset), emit the fixed YES-instance `[[1], [1]]`; otherwise emit `[x.numbers, [x.target]]`,
whose unique possible common nonempty subset sum is `x.target`. -/
@[expose] def subsetSumToMISSP (x : SubsetSumInstance) : MISSPInstance :=
  if x.target == 0 then ⟨[[1], [1]]⟩ else ⟨[x.numbers, [x.target]]⟩

/-- Correctness of `subsetSumToMISSP`: `x ∈ SubsetSum ↔ subsetSumToMISSP x ∈ MISSP`. -/
theorem subsetSumToMISSP_mem_iff (x : SubsetSumInstance) :
    x ∈ SubsetSum ↔ subsetSumToMISSP x ∈ MISSP := by
  unfold subsetSumToMISSP
  by_cases ht : x.target = 0
  · simp only [ht, beq_self_eq_true, ↓reduceIte, mem_MISSP_iff, isCommonSubsetSum_iff]
    constructor
    · intro _
      refine ⟨1, by simp, fun A hA ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
      rcases hA with rfl | rfl <;> simp
    · intro _
      exact ⟨0, Multiset.zero_le _, by simp [ht]⟩
  · have hbeq : (x.target == 0) = false := beq_false_of_ne ht
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, mem_MISSP_iff, isCommonSubsetSum_iff]
    constructor
    · rintro ⟨B, hB, hsum⟩
      refine ⟨x.target, by simp, fun A hA ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
      rcases hA with rfl | rfl
      · refine isNonemptySubsetSum_iff.mpr ⟨B, hB, ?_, hsum⟩
        intro h0
        subst h0
        simp at hsum
        exact ht hsum.symm
      · simp
    · rintro ⟨s, -, hall⟩
      have hs : s = x.target := isNonemptySubsetSum_singleton_iff.mp (hall [x.target] (by simp))
      subst hs
      obtain ⟨B, hB, -, hsum⟩ := isNonemptySubsetSum_iff.mp (hall x.numbers (by simp))
      exact ⟨B, hB, hsum⟩

private theorem computableInPolyTime_subsetSumToMISSP :
    ComputableInPolyTime subsetSumToMISSP encSubsetSum encMISSP := by
  have hcond : ComputableInPolyTime (fun x : SubsetSumInstance ↦ x.target == 0)
      encSubsetSum encBool := by fun_prop
  have hnums : ComputableInPolyTime (fun x : SubsetSumInstance ↦ x.numbers)
      encSubsetSum (encList encNat) := by fun_prop
  have htarg : ComputableInPolyTime (fun x : SubsetSumInstance ↦ x.target)
      encSubsetSum encNat := by fun_prop
  have hsing : ComputableInPolyTime (fun x : SubsetSumInstance ↦ [x.target])
      encSubsetSum (encList encNat) :=
    (cons encNat).comp (htarg.prod (const []))
  have hpair : ComputableInPolyTime (fun x : SubsetSumInstance ↦ [x.numbers, [x.target]])
      encSubsetSum (encList (encList encNat)) :=
    (cons (encList encNat)).comp (hnums.prod ((cons (encList encNat)).comp
      (hsing.prod (const []))))
  have hmk : ComputableInPolyTime (fun x : SubsetSumInstance ↦ MISSPInstance.mk [x.numbers,
      [x.target]]) encSubsetSum encMISSP :=
    computableInPolyTime_misspMk.comp hpair
  unfold subsetSumToMISSP
  exact hcond.ite (const (⟨[[1], [1]]⟩ : MISSPInstance)) hmk

/-- `SubsetSum` reduces to `MISSP` in polynomial time. -/
theorem polyTimeReducible_subsetSum_missp :
    PolyTimeReducible encSubsetSum encMISSP SubsetSum MISSP :=
  ⟨subsetSumToMISSP, computableInPolyTime_subsetSumToMISSP, subsetSumToMISSP_mem_iff⟩

/-- `MISSP` is `NP`-hard (`arXiv:2401.09221`, Abstract and §2). -/
theorem missp_npHard : NPHard encMISSP MISSP :=
  SubsetSum_npHard.trans polyTimeReducible_subsetSum_missp

/-- **`MISSP` is `NP`-complete** (`arXiv:2401.09221`, Abstract and §2). -/
theorem missp_npComplete : NPComplete encMISSP MISSP :=
  ⟨missp_mem_NP, missp_npHard⟩

/-! ### NP-Completeness of Equal-Size Positive MISSP (§2–§3 Cryptographic Variant) -/

/-- Many-one reduction from `SubsetSum` to `EqualSizePositiveMISSP`: filter zeros from `x.numbers`
to obtain a positive list `xs`, and pad `[x.target]` with `xs.length - 1` copies of `xs.sum + 1`,
which strictly exceeds every subset sum of `xs` and therefore cannot participate in any common
subset sum. -/
@[expose] def subsetSumToEqualSizePositiveMISSP (x : SubsetSumInstance) : MISSPInstance :=
  if x.target == 0 then
    ⟨[[1], [1]]⟩
  else
    let xs := x.numbers.filter (fun a ↦ decide (a ≠ 0))
    if xs.isEmpty then
      ⟨[[1], [2]]⟩
    else
      let big := xs.sum + 1
      ⟨[xs, x.target :: List.replicate (xs.length - 1) big]⟩

/-- Correctness of `subsetSumToEqualSizePositiveMISSP`. -/
theorem subsetSumToEqualSizePositiveMISSP_mem_iff (x : SubsetSumInstance) :
    x ∈ SubsetSum ↔ subsetSumToEqualSizePositiveMISSP x ∈ EqualSizePositiveMISSP := by
  unfold subsetSumToEqualSizePositiveMISSP
  by_cases ht : x.target = 0
  · simp only [ht, beq_self_eq_true, ↓reduceIte, mem_equalSizePositiveMISSP_iff,
      isEqualSizePositive_iff, mem_MISSP_iff, isCommonSubsetSum_iff]
    constructor
    · intro _
      refine ⟨⟨by simp, ⟨1, by omega, ?_⟩, ?_⟩, ⟨1, by simp, ?_⟩⟩
      · intro A hA
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
        rcases hA with rfl | rfl <;> rfl
      · intro A hA a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
        rcases hA with rfl | rfl <;> simp at ha <;> omega
      · intro A hA
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
        rcases hA with rfl | rfl <;> simp
    · intro _
      exact ⟨0, Multiset.zero_le _, by simp [ht]⟩
  · have htpos : 0 < x.target := Nat.pos_of_ne_zero ht
    have hbeq : (x.target == 0) = false := beq_false_of_ne ht
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    set xs := x.numbers.filter (fun a ↦ decide (a ≠ 0))
    by_cases hxs : xs.isEmpty = true
    · simp only [hxs, ↓reduceIte, mem_equalSizePositiveMISSP_iff, mem_MISSP_iff,
        isCommonSubsetSum_iff]
      have hnil : xs = [] := List.isEmpty_iff.mp hxs
      refine iff_of_false ?_ ?_
      · intro hx
        obtain ⟨B, hB, hsum⟩ := hx
        have hBne : B ≠ 0 := by
          intro h0
          subst h0
          simp at hsum
          omega
        have hpos_sum : IsNonemptySubsetSum x.numbers x.target :=
          isNonemptySubsetSum_iff.mpr ⟨B, hB, hBne, hsum⟩
        have hfilt := (isNonemptySubsetSum_filter_ne_zero htpos).mpr hpos_sum
        have heq_filter : x.numbers.filter (· != 0) = xs := by
          refine List.filter_congr fun a _ ↦ ?_
          cases a <;> rfl
        rw [heq_filter, hnil] at hfilt
        exact isNonemptySubsetSum_nil_iff hfilt
      · rintro ⟨-, s, -, hall⟩
        have h1 : s = 1 := isNonemptySubsetSum_singleton_iff.mp (hall [1] (by simp))
        have h2 : s = 2 := isNonemptySubsetSum_singleton_iff.mp (hall [2] (by simp))
        omega
    · have hxs_false : xs.isEmpty = false := Bool.eq_false_iff.mpr hxs
      simp only [hxs_false, Bool.false_eq_true, ↓reduceIte]
      have hxs_ne : xs ≠ [] := List.isEmpty_eq_false_iff.mp hxs_false
      have hxs_len_pos : 0 < xs.length := List.length_pos_iff.mpr hxs_ne
      set big := xs.sum + 1
      set row2 := x.target :: List.replicate (xs.length - 1) big
      have heq_filter : x.numbers.filter (· != 0) = xs := by
        refine List.filter_congr fun a _ ↦ ?_
        cases a <;> rfl
      have hvalid : IsEqualSizePositive ⟨[xs, row2]⟩ := by
        rw [isEqualSizePositive_iff]
        refine ⟨by simp, ⟨xs.length, hxs_len_pos, ?_⟩, ?_⟩
        · intro A hA
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
          rcases hA with rfl | rfl
          · rfl
          · simp only [row2, List.length_cons, List.length_replicate]
            omega
        · intro A hA a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
          rcases hA with rfl | rfl
          · have hmem := (List.mem_filter.mp ha).2
            simp only [decide_eq_true_eq] at hmem
            exact Nat.pos_of_ne_zero hmem
          · simp only [row2, List.mem_cons, List.mem_replicate] at ha
            rcases ha with rfl | ⟨-, rfl⟩
            · exact htpos
            · omega
      simp_rw [mem_equalSizePositiveMISSP_iff, mem_MISSP_iff, isCommonSubsetSum_iff]
      constructor
      · intro hx
        obtain ⟨B, hB, hsum⟩ := hx
        have hBne : B ≠ 0 := by
          intro h0
          subst h0
          simp at hsum
          omega
        have h1 : IsNonemptySubsetSum xs x.target := by
          rw [← heq_filter]
          exact (isNonemptySubsetSum_filter_ne_zero htpos).mpr
            (isNonemptySubsetSum_iff.mpr ⟨B, hB, hBne, hsum⟩)
        have h2 : IsNonemptySubsetSum row2 x.target :=
          isNonemptySubsetSum_of_mem (by simp [row2])
        refine ⟨hvalid, x.target, by simp, fun A hA ↦ ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
        rcases hA with rfl | rfl
        · exact h1
        · exact h2
      · rintro ⟨-, s, -, hall⟩
        have hs1 : IsNonemptySubsetSum xs s := hall xs (by simp)
        have hs2 : IsNonemptySubsetSum row2 s := hall row2 (by simp)
        have hs_le : s ≤ xs.sum := le_sum_of_isNonemptySubsetSum hs1
        obtain ⟨B, hB, hBne, hBsum⟩ := isNonemptySubsetSum_iff_sublist.mp hs2
        have hno_big : ∀ b ∈ B, b ≠ big := by
          intro b hb hEq
          subst hEq
          have hbig_le : big ≤ B.sum := by
            clear hB hBne hBsum
            induction B with
            | nil => simp at hb
            | cons x xs ih =>
              simp only [List.sum_cons]
              rcases List.mem_cons.mp hb with rfl | hmem
              · omega
              · have := ih hmem
                omega
          omega
        have hB_eq : B = [x.target] := by
          dsimp only [row2] at hB
          cases hB with
          | cons _ hB' =>
            cases B with
            | nil => exact (hBne rfl).elim
            | cons b bs =>
              have hb : b ∈ List.replicate (xs.length - 1) big := hB'.subset (by simp)
              have hEq : b = big := (List.mem_replicate.mp hb).2
              exact (hno_big b (by simp) hEq).elim
          | cons_cons _ hB' =>
            rename_i bs
            cases bs with
            | nil => rfl
            | cons b rest =>
              have hb : b ∈ List.replicate (xs.length - 1) big := hB'.subset (by simp)
              have hEq : b = big := (List.mem_replicate.mp hb).2
              exact (hno_big b (by simp) hEq).elim
        have hs_eq : s = x.target := by
          rw [← hBsum, hB_eq]
          simp
        subst hs_eq
        have hx' : IsNonemptySubsetSum x.numbers x.target :=
          (isNonemptySubsetSum_filter_ne_zero htpos).mp (heq_filter.symm ▸ hs1)
        obtain ⟨B₀, hB₀, -, hsum₀⟩ := isNonemptySubsetSum_iff.mp hx'
        exact ⟨B₀, hB₀, hsum₀⟩

private theorem computableInPolyTime_subsetSumToEqualSizePositiveMISSP :
    ComputableInPolyTime subsetSumToEqualSizePositiveMISSP encSubsetSum encMISSP := by
  have hcond0 : ComputableInPolyTime (fun x : SubsetSumInstance ↦ x.target == 0)
      encSubsetSum encBool := by fun_prop
  have hnums : ComputableInPolyTime (fun x : SubsetSumInstance ↦ x.numbers)
      encSubsetSum (encList encNat) := by fun_prop
  have htarg : ComputableInPolyTime (fun x : SubsetSumInstance ↦ x.target)
      encSubsetSum encNat := by fun_prop
  have hxs : ComputableInPolyTime
      (fun x : SubsetSumInstance ↦ x.numbers.filter fun a ↦ decide (a ≠ 0))
      encSubsetSum (encList encNat) :=
    (ComputableInPolyTime.filter (decide_ne id' (const 0))).comp hnums
  have hxs_emp : ComputableInPolyTime
      (fun x : SubsetSumInstance ↦ (x.numbers.filter fun a ↦ decide (a ≠ 0)).isEmpty)
      encSubsetSum encBool :=
    (listIsEmpty' encNat).comp hxs
  have hbig : ComputableInPolyTime
      (fun x : SubsetSumInstance ↦ (x.numbers.filter fun a ↦ decide (a ≠ 0)).sum + 1)
      encSubsetSum encNat :=
    binary_add' (binary_sum.comp hxs) (const 1)
  have hcnt : ComputableInPolyTime
      (fun x : SubsetSumInstance ↦ (x.numbers.filter fun a ↦ decide (a ≠ 0)).length - 1)
      encSubsetSum encUnary := by
    have hlen : ComputableInPolyTime
        (fun x : SubsetSumInstance ↦ (x.numbers.filter fun a ↦ decide (a ≠ 0)).length)
        encSubsetSum encUnary :=
      (length_list encNat).comp hxs
    fun_prop
  have hrep : ComputableInPolyTime
      (fun x : SubsetSumInstance ↦
        List.replicate ((x.numbers.filter fun a ↦ decide (a ≠ 0)).length - 1)
          ((x.numbers.filter fun a ↦ decide (a ≠ 0)).sum + 1))
      encSubsetSum (encList encNat) :=
    ComputableInPolyTime.replicate hcnt hbig
  have hrow2 : ComputableInPolyTime
      (fun x : SubsetSumInstance ↦
        x.target :: List.replicate ((x.numbers.filter fun a ↦ decide (a ≠ 0)).length - 1)
          ((x.numbers.filter fun a ↦ decide (a ≠ 0)).sum + 1))
      encSubsetSum (encList encNat) :=
    (cons encNat).comp (htarg.prod hrep)
  have hpair : ComputableInPolyTime
      (fun x : SubsetSumInstance ↦
        [x.numbers.filter fun a ↦ decide (a ≠ 0),
          x.target :: List.replicate ((x.numbers.filter fun a ↦ decide (a ≠ 0)).length - 1)
            ((x.numbers.filter fun a ↦ decide (a ≠ 0)).sum + 1)])
      encSubsetSum (encList (encList encNat)) :=
    (cons (encList encNat)).comp (hxs.prod ((cons (encList encNat)).comp
      (hrow2.prod (const []))))
  have hmk : ComputableInPolyTime
      (fun x : SubsetSumInstance ↦
        MISSPInstance.mk [x.numbers.filter fun a ↦ decide (a ≠ 0),
          x.target :: List.replicate ((x.numbers.filter fun a ↦ decide (a ≠ 0)).length - 1)
            ((x.numbers.filter fun a ↦ decide (a ≠ 0)).sum + 1)])
      encSubsetSum encMISSP :=
    computableInPolyTime_misspMk.comp hpair
  unfold subsetSumToEqualSizePositiveMISSP
  exact hcond0.ite (const (⟨[[1], [1]]⟩ : MISSPInstance))
    (hxs_emp.ite (const (⟨[[1], [2]]⟩ : MISSPInstance)) hmk)

/-- `SubsetSum` reduces to `EqualSizePositiveMISSP` in polynomial time. -/
theorem polyTimeReducible_subsetSum_equalSizePositiveMISSP :
    PolyTimeReducible encSubsetSum encMISSP SubsetSum EqualSizePositiveMISSP :=
  ⟨subsetSumToEqualSizePositiveMISSP, computableInPolyTime_subsetSumToEqualSizePositiveMISSP,
    subsetSumToEqualSizePositiveMISSP_mem_iff⟩

/-- `EqualSizePositiveMISSP` is `NP`-hard (`arXiv:2401.09221`, §2–§3). -/
theorem equalSizePositiveMISSP_npHard : NPHard encMISSP EqualSizePositiveMISSP :=
  SubsetSum_npHard.trans polyTimeReducible_subsetSum_equalSizePositiveMISSP

/-- **`EqualSizePositiveMISSP` is `NP`-complete** (`arXiv:2401.09221`, §2–§3). -/
theorem equalSizePositiveMISSP_npComplete : NPComplete encMISSP EqualSizePositiveMISSP :=
  ⟨equalSizePositiveMISSP_mem_NP, equalSizePositiveMISSP_npHard⟩

end Papers.arxiv_2401_09221
