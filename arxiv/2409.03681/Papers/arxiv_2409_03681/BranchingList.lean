module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Rohwedder, Karol Węgrzycki,
   "Space-Efficient Algorithm for Integer Programming with Few Constraints", arXiv:2409.03681,
   https://arxiv.org/abs/2409.03681. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_03681/README.md.
-/

public import Papers.arxiv_2409_03681.Branching
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.PolyTime.Int.DotProduct
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith

/-!
# List-Level Primitives and Poly-Time Certificates for Algorithm 1

This module provides list-encoded versions of the elementary vector, mixed-radix box decoding,
lexicographical comparison, and base-case (`s ≤ 1`) operations of Algorithm 1 (`Branching.lean`),
together with exact `List.ofFn` agreement lemmas and `ComputableInPolyTime` certificates.

## Main definitions

* `Papers.arxiv_2409_03681.vecAddList`, `vecSubList`, `objValList`, `listNatSum`, `lexLTList`:
  list-encoded arithmetic and lexicographical comparison primitives.
* `Papers.arxiv_2409_03681.natPowUnary`, `decodeBoxList`: mixed-radix box enumeration primitives.
* `Papers.arxiv_2409_03681.baseColCandidateList`, `branchBaseList`: list-level base case `s ≤ 1`.

## Main results

* `Papers.arxiv_2409_03681.branchBaseList_eq_map`: exact correspondence with `branchBase`.
* `Papers.arxiv_2409_03681.branchBaseList_poly`: polynomial-time computability of the base case.
* `Papers.arxiv_2409_03681.encNat_length`: bit-length identity for binary natural encodings.
-/

public section

namespace Papers.arxiv_2409_03681

open Mathlib.Tactic.Matrix Turing.MultiTapeTM ComputableInPolyTime EqILPInput

section ListHelpers

/-- Entrywise addition of two length-`n` natural-number vectors represented as lists. -/
@[expose] def vecAddList (n : ℕ) (u v : List ℕ) : List ℕ :=
  (List.range n).map fun j ↦ u.getD j 0 + v.getD j 0

/-- Entrywise subtraction of two length-`m` integer vectors represented as lists. -/
@[expose] def vecSubList (m : ℕ) (u v : List ℤ) : List ℤ :=
  (List.range m).map fun r ↦ u.getD r 0 - v.getD r 0

/-- Integer dot product `cᵀ x` for `c : List ℤ` and `x : List ℕ` of length `n`. -/
@[expose] def objValList (n : ℕ) (c : List ℤ) (x : List ℕ) : ℤ :=
  ListMatrix.dotProduct n c (x.map (fun k : ℕ ↦ (k : ℤ)))

/-- Sum of entries (`‖x‖₁`) of a list of natural numbers. -/
@[expose] def listNatSum (x : List ℕ) : ℕ :=
  (x.map (fun k : ℕ ↦ (k : ℤ))).sum.toNat

/-- Lexicographical strict comparison `x ≺_lex y` on length-`n` natural-number lists. -/
@[expose] def lexLTList (n : ℕ) (x y : List ℕ) : Bool :=
  ((List.range n).find? fun j ↦ decide (x.getD j 0 ≠ y.getD j 0)).elim false fun j ↦
    decide (x.getD j 0 < y.getD j 0)

/-- Cost-then-lexicographical strict improvement predicate (`main.tex:710-711`) on lists. -/
@[expose] def isBetterList (n : ℕ) (c : List ℤ) (cand : List ℕ) (cur : Option (List ℕ)) : Bool :=
  cur.elim true fun z ↦
    let vc := objValList n c cand
    let vz := objValList n c z
    decide (vc < vz) || (decide (vc = vz) && lexLTList n cand z)

/-- Choose the better of `cur` and `cand` under `isBetterList`. -/
@[expose] def pickBestList (n : ℕ) (c : List ℤ) (cur cand : Option (List ℕ)) : Option (List ℕ) :=
  cand.elim cur fun x ↦ if isBetterList n c x cur then some x else cur

/-- Binary-base power `a ^ m` for binary `a : ℕ` and unary `m : ℕ`. -/
@[expose] def natPowUnary (a m : ℕ) : ℕ :=
  ((a : ℤ) ^ m).toNat

/-- Mixed-radix box decoding `decodeBox m B idx` returning a length-`m` list of integers. -/
@[expose] def decodeBoxList (m B idx : ℕ) : List ℤ :=
  (List.range m).map fun r ↦
    let base := 2 * B + 1
    let digit := (idx / natPowUnary base r) % base
    (digit : ℤ) - (B : ℤ)

/-- Column-`i` base-case candidate `z • e_i` for `s = 1` using unsigned `natAbs` division. -/
@[expose] def baseColCandidateList (P : EqILPInput) (σ i : ℕ) : Option (List ℕ) :=
  let findRow := (List.range P.numRows).find? fun r ↦
    decide ((P.rows.getD r []).getD i 0 ≠ 0)
  findRow.elim none fun r ↦
    let a := (P.rows.getD r []).getD i 0
    let br := P.rhs.getD r 0
    let z := br.natAbs / a.natAbs
    if decide (z ≤ σ) && (List.range P.numRows).all fun r' ↦
        decide ((P.rows.getD r' []).getD i 0 * (z : ℤ) = P.rhs.getD r' 0) then
      some ((List.range P.numCols).map fun j ↦ if j = i then z else 0)
    else none

/-- List-level base case `s ≤ 1` of Algorithm 1. -/
@[expose] def branchBaseList (P : EqILPInput) (σ s : ℕ) : Option (List ℕ) :=
  let isZeroB := (List.range P.numRows).all fun r ↦ decide (P.rhs.getD r 0 = 0)
  let zeroCand : Option (List ℕ) :=
    if isZeroB then some (List.replicate P.numCols 0) else none
  if s = 0 then zeroCand
  else
    (List.range P.numCols).foldl
      (fun acc i ↦ pickBestList P.numCols P.obj acc (baseColCandidateList P σ i))
      zeroCand

/-- Flattening `Option (Option α) → Option α` via `Option.elim`. -/
@[expose] def optionJoin {α : Type*} (o : Option (Option α)) : Option α :=
  o.elim none id

theorem optionJoin_eq_join {α : Type*} (o : Option (Option α)) : optionJoin o = o.join := by
  cases o <;> rfl

theorem natPowUnary_eq (a m : ℕ) : natPowUnary a m = a ^ m := by
  unfold natPowUnary
  rw [← Nat.cast_pow, Int.toNat_natCast]

theorem listNatSum_eq (x : List ℕ) : listNatSum x = x.sum := by
  unfold listNatSum
  have h : (x.map (fun k : ℕ ↦ (k : ℤ))).sum = (x.sum : ℤ) := by
    induction x with
    | nil => simp
    | cons a tl ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
  rw [h, Int.toNat_natCast]

/-- Encoded bit-length of a binary natural number equals `Nat.size`. -/
theorem encNat_length (n : ℕ) : (encNat n).length = n.size :=
  Nat.size_eq_bits_len n

private lemma finRange_map_val (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro j hj1 hj2
    rw [List.getElem_map, List.getElem_finRange, List.getElem_range]
    rfl

theorem getD_ofFn_nat {n : ℕ} (x : Fin n → ℕ) (j : ℕ) :
    (List.ofFn x).getD j 0 = if h : j < n then x ⟨j, h⟩ else 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split_ifs <;> rfl

theorem getD_ofFn_int {n : ℕ} (x : Fin n → ℤ) (j : ℕ) :
    (List.ofFn x).getD j 0 = if h : j < n then x ⟨j, h⟩ else 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split_ifs <;> rfl

theorem vecAddList_ofFn {n : ℕ} (u v : Fin n → ℕ) :
    vecAddList n (List.ofFn u) (List.ofFn v) = List.ofFn (u + v) := by
  apply List.ext_getElem
  · simp [vecAddList]
  · intro j hj1 hj2
    simp only [vecAddList, List.length_map, List.length_range] at hj1
    rw [List.getElem_ofFn]
    simp only [vecAddList, List.getElem_map, List.getElem_range, Pi.add_apply, getD_ofFn_nat,
      hj1, dite_true]

/-- Length of `vecAddList n u v`. -/
theorem vecAddList_length (n : ℕ) (u v : List ℕ) : (vecAddList n u v).length = n := by
  simp [vecAddList]

/-- Length of `vecSubList m u v`. -/
theorem vecSubList_length (m : ℕ) (u v : List ℤ) : (vecSubList m u v).length = m := by
  simp [vecSubList]

/-- Membership characterization for `vecSubList m u v`. -/
theorem mem_vecSubList_iff {m : ℕ} {u v : List ℤ} {z : ℤ} :
    z ∈ vecSubList m u v ↔ ∃ r < m, u.getD r 0 - v.getD r 0 = z := by
  simp [vecSubList]

/-- Length of `decodeBoxList m B idx`. -/
theorem decodeBoxList_length (m B idx : ℕ) : (decodeBoxList m B idx).length = m := by
  simp [decodeBoxList]

/-- Evaluation of `pickBestList` against `some x`. -/
theorem pickBestList_some (n : ℕ) (c : List ℤ) (cur : Option (List ℕ)) (x : List ℕ) :
    pickBestList n c cur (some x) = if isBetterList n c x cur then some x else cur := rfl

theorem vecSubList_toRhs (P : EqILPInput) {v : Fin P.numRows → ℤ} (r : ℕ) :
    (vecSubList P.numRows P.rhs (List.ofFn v)).getD r 0 =
      if h : r < P.numRows then P.toRhs ⟨r, h⟩ - v ⟨r, h⟩ else 0 := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hr : r < P.numRows
  · have hlen : r < (vecSubList P.numRows P.rhs (List.ofFn v)).length := by
      simp [vecSubList, hr]
    rw [List.getElem?_eq_getElem hlen]
    simp only [Option.getD_some, vecSubList, List.getElem_map, List.getElem_range, hr, dite_true,
      EqILPInput.toRhs_apply, getD_ofFn_int]
  · have hlen : (vecSubList P.numRows P.rhs (List.ofFn v)).length ≤ r := by
      simp [vecSubList]; omega
    rw [List.getElem?_eq_none hlen]
    simp [hr]

theorem objValList_ofFn (P : EqILPInput) (x : Fin P.numCols → ℕ) :
    objValList P.numCols P.obj (List.ofFn x) = objVal P.toObj x := by
  unfold objValList
  rw [objVal_eq_dotProduct, ListMatrix.dotProduct_eq_sum_map_range, dotProduct]
  have hsum : ∑ i : Fin P.numCols, P.toObj i * toIntVec x i =
      ((List.range P.numCols).map fun i ↦
        P.obj.getD i 0 * ((List.ofFn x).map (fun k : ℕ ↦ (k : ℤ))).getD i 0).sum := by
    rw [← List.sum_ofFn]
    congr 1
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.length_ofFn] at hj1
      simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, EqILPInput.toObj_apply,
        toIntVec_apply]
      have hget : ((List.ofFn x).map (fun k : ℕ ↦ (k : ℤ))).getD j 0 = (x ⟨j, hj1⟩ : ℤ) := by
        simp [List.getD_eq_getElem?_getD, hj1]
      rw [hget]
  exact hsum.symm

theorem listNatSum_ofFn {n : ℕ} (x : Fin n → ℕ) :
    listNatSum (List.ofFn x) = l1Norm x := by
  rw [listNatSum_eq, List.sum_ofFn, l1Norm_eq_sum]

theorem lexLTList_ofFn {n : ℕ} (x y : Fin n → ℕ) :
    lexLTList n (List.ofFn x) (List.ofFn y) = decide (lexLT x y) := by
  unfold lexLTList
  cases hfind : (List.range n).find? (fun j ↦ decide ((List.ofFn x).getD j 0 ≠
      (List.ofFn y).getD j 0)) with
  | none =>
    simp only [Option.elim_none, Bool.false_eq, decide_eq_false_iff_not]
    rintro ⟨i, _, hi_lt⟩
    have hnone := List.find?_eq_none.mp hfind i.val (List.mem_range.mpr i.isLt)
    simp only [getD_ofFn_nat, i.isLt, dite_true, Fin.eta, decide_eq_true_eq, not_not] at hnone
    omega
  | some j =>
    have hj_mem : j ∈ List.range n := List.mem_of_find?_eq_some hfind
    have hj_lt : j < n := List.mem_range.mp hj_mem
    have hj_ne : x ⟨j, hj_lt⟩ ≠ y ⟨j, hj_lt⟩ := by
      have hpred := List.find?_some hfind
      simpa [getD_ofFn_nat, hj_lt] using hpred
    have hbefore : ∀ k : Fin n, k.val < j → x k = y k := by
      intro k hk
      by_contra hne
      have hidx := List.find?_eq_some_iff_append.mp hfind
      rcases hidx with ⟨_, as, bs, hrange, hnot⟩
      have hk_in : k.val ∈ as := by
        have hmem_all : k.val ∈ as ++ j :: bs := by
          rw [← hrange]; exact List.mem_range.mpr k.isLt
        rcases List.mem_append.mp hmem_all with h1 | h2
        · exact h1
        · have hsorted : (as ++ j :: bs).Pairwise (· < ·) := by
            rw [← hrange]; exact List.pairwise_lt_range
          have hjb : ∀ b ∈ bs, j < b :=
            (List.pairwise_cons.mp (List.pairwise_append.mp hsorted).2.1).1
          simp only [List.mem_cons] at h2
          rcases h2 with rfl | hb
          · omega
          · have := hjb k.val hb; omega
      have hfalse := hnot k.val hk_in
      simp [k.isLt, hne] at hfalse
    simp only [Option.elim_some, getD_ofFn_nat, hj_lt, dite_true]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    constructor
    · intro hlt
      exact ⟨⟨j, hj_lt⟩, fun k hk ↦ hbefore k hk, hlt⟩
    · rintro ⟨i, hi_eq, hi_lt⟩
      rcases lt_trichotomy i.val j with hij | hij | hji
      · exact (ne_of_lt hi_lt (hbefore i hij)).elim
      · have : i = ⟨j, hj_lt⟩ := Fin.ext hij
        subst this
        exact hi_lt
      · exact (hj_ne (hi_eq ⟨j, hj_lt⟩ hji)).elim

theorem isBetterList_ofFn (P : EqILPInput) (cand : Fin P.numCols → ℕ)
    (cur : Option (Fin P.numCols → ℕ)) :
    isBetterList P.numCols P.obj (List.ofFn cand) (cur.map List.ofFn) =
      isBetter P.toObj cand cur := by
  cases cur with
  | none => rfl
  | some z =>
    simp only [Option.map_some, isBetterList, Option.elim_some, objValList_ofFn, lexLTList_ofFn,
      isBetter_some]
    by_cases h1 : objVal P.toObj cand < objVal P.toObj z
    · simp [h1]
    · by_cases h2 : objVal P.toObj cand = objVal P.toObj z
      · simp [h2]
      · simp [h1, h2]

theorem pickBestList_ofFn (P : EqILPInput) (cur cand : Option (Fin P.numCols → ℕ)) :
    pickBestList P.numCols P.obj (cur.map List.ofFn) (cand.map List.ofFn) =
      (pickBest P.toObj cur cand).map List.ofFn := by
  cases cand with
  | none => rfl
  | some x =>
    simp only [Option.map_some, pickBestList, Option.elim_some, isBetterList_ofFn, pickBest_some]
    split_ifs <;> rfl

theorem decodeBoxList_eq_ofFn (m B idx : ℕ) :
    decodeBoxList m B idx = List.ofFn (decodeBox m B idx) := by
  apply List.ext_getElem
  · simp [decodeBoxList]
  · intro r hr1 hr2
    rw [List.getElem_ofFn]
    simp only [decodeBoxList, List.getElem_map, List.getElem_range, decodeBox_apply, natPowUnary_eq]

theorem baseColCandidateList_eq_map (P : EqILPInput) (σ : ℕ) (i : Fin P.numCols) :
    baseColCandidateList P σ i.val = (baseColCandidate P.toMatrix P.toRhs σ i).map List.ofFn := by
  unfold baseColCandidateList
  rw [baseColCandidate_eq_match]
  have hfind_eq : ((List.range P.numRows).find? fun r ↦
      decide ((P.rows.getD r []).getD i.val 0 ≠ 0)) =
      ((List.finRange P.numRows).find? fun r ↦ decide (P.toMatrix r i ≠ 0)).map Fin.val := by
    rw [← finRange_map_val, List.find?_map]
    rfl
  rw [hfind_eq]
  cases hfind : (List.finRange P.numRows).find? (fun r ↦ decide (P.toMatrix r i ≠ 0)) with
  | none => rfl
  | some r =>
    have hAri : P.toMatrix r i ≠ 0 := by
      have := List.find?_some hfind
      simpa using this
    simp only [Option.map_some, Option.elim_some]
    set a := P.toMatrix r i
    set br := P.toRhs r
    have ha_eq : (P.rows.getD r.val []).getD i.val 0 = a := rfl
    have hbr_eq : P.rhs.getD r.val 0 = br := rfl
    rw [ha_eq, hbr_eq]
    have hall_iff : ((List.range P.numRows).all fun r' ↦
        decide ((P.rows.getD r' []).getD i.val 0 * ((br.natAbs / a.natAbs : ℕ) : ℤ) =
          P.rhs.getD r' 0)) = true ↔
        ∀ r' : Fin P.numRows, P.toMatrix r' i * ((br.natAbs / a.natAbs : ℕ) : ℤ) = P.toRhs r' := by
      simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
      exact ⟨fun h r' ↦ h r'.val r'.isLt, fun h r' hr' ↦ h ⟨r', hr'⟩⟩
    have hcond_iff : (decide (br.natAbs / a.natAbs ≤ σ) &&
        (List.range P.numRows).all fun r' ↦
          decide ((P.rows.getD r' []).getD i.val 0 * ((br.natAbs / a.natAbs : ℕ) : ℤ) =
            P.rhs.getD r' 0)) = true ↔
        (br % a = 0 ∧ 0 ≤ br / a) ∧
        ((br / a).toNat ≤ σ ∧ ∀ r' : Fin P.numRows, P.toMatrix r' i * ((br / a).toNat : ℤ) =
          P.toRhs r') := by
      rw [Bool.and_eq_true, decide_eq_true_eq, hall_iff]
      constructor
      · rintro ⟨hle, hall⟩
        have hr_eq : a * ((br.natAbs / a.natAbs : ℕ) : ℤ) = br := hall r
        have hdiv_z : br / a = (br.natAbs / a.natAbs : ℕ) := by
          conv_lhs => rw [← hr_eq]
          rw [Int.mul_ediv_cancel_left _ hAri]
        have hmod : br % a = 0 := by
          conv_lhs => rw [← hr_eq]
          rw [Int.mul_emod_right]
        have htoNat : (br / a).toNat = br.natAbs / a.natAbs := by
          rw [hdiv_z, Int.toNat_natCast]
        refine ⟨⟨hmod, hdiv_z ▸ Int.natCast_nonneg _⟩, htoNat ▸ hle, fun r' ↦ ?_⟩
        rw [htoNat]
        exact hall r'
      · rintro ⟨⟨_, _⟩, hle, hall⟩
        have hr_eq : a * ((br / a).toNat : ℤ) = br := hall r
        have hnat_eq : br.natAbs / a.natAbs = (br / a).toNat := by
          have habs : br.natAbs = a.natAbs * (br / a).toNat := by
            have h := congrArg Int.natAbs hr_eq
            rw [Int.natAbs_mul, Int.natAbs_natCast] at h
            exact h.symm
          have ha_pos : 0 < a.natAbs := Int.natAbs_pos.mpr hAri
          rw [habs, Nat.mul_div_cancel_left _ ha_pos]
        rw [hnat_eq]
        exact ⟨hle, hall⟩
    by_cases hcond : (decide (br.natAbs / a.natAbs ≤ σ) &&
        (List.range P.numRows).all fun r' ↦
          decide ((P.rows.getD r' []).getD i.val 0 * ((br.natAbs / a.natAbs : ℕ) : ℤ) =
            P.rhs.getD r' 0)) = true
    · obtain ⟨hdiv, hle, hall⟩ := hcond_iff.mp hcond
      have hnat_eq : br.natAbs / a.natAbs = (br / a).toNat := by
        have hr_eq : a * ((br / a).toNat : ℤ) = br := hall r
        have habs : br.natAbs = a.natAbs * (br / a).toNat := by
          have h := congrArg Int.natAbs hr_eq
          rw [Int.natAbs_mul, Int.natAbs_natCast] at h
          exact h.symm
        rw [habs, Nat.mul_div_cancel_left _ (Int.natAbs_pos.mpr hAri)]
      simp only [hcond, ↓reduceIte, hdiv, and_self, hle, hall, implies_true, Option.map_some,
        Option.some.injEq]
      apply List.ext_getElem
      · simp
      · intro j hj1 hj2
        simp only [List.length_map, List.length_range] at hj1
        simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, hnat_eq]
        by_cases hji : j = i.val
        · simp [hji]
        · have hjfin : (⟨j, hj1⟩ : Fin P.numCols) ≠ i := fun h ↦ hji (congrArg Fin.val h)
          simp only [hji, hjfin, ↓reduceIte]
    · have hfalse : (decide (br.natAbs / a.natAbs ≤ σ) &&
          (List.range P.numRows).all fun r' ↦
            decide ((P.rows.getD r' []).getD i.val 0 * ((br.natAbs / a.natAbs : ℕ) : ℤ) =
              P.rhs.getD r' 0)) = false := Bool.eq_false_iff.mpr hcond
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      split_ifs with h1 h2
      · exact (hcond (hcond_iff.mpr ⟨h1, h2⟩)).elim
      · rfl
      · rfl

theorem branchBaseList_eq_map (P : EqILPInput) (σ s : ℕ) :
    branchBaseList P σ s = (branchBase P.toMatrix P.toRhs P.toObj σ s).map List.ofFn := by
  unfold branchBaseList
  rw [branchBase_eq_fold]
  have hzero_iff : ((List.range P.numRows).all fun r ↦ decide (P.rhs.getD r 0 = 0)) = true ↔
      P.toRhs = 0 := by
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
    constructor
    · intro h; ext r; exact h r.val r.isLt
    · intro h r hr; exact congrFun h ⟨r, hr⟩
  have hzero_eq : (if ((List.range P.numRows).all fun r ↦ decide (P.rhs.getD r 0 = 0)) = true then
      some (List.replicate P.numCols 0) else none) =
      (if P.toRhs = 0 then some (0 : Fin P.numCols → ℕ) else none).map List.ofFn := by
    by_cases hb : P.toRhs = 0
    · have htrue := hzero_iff.mpr hb
      rw [htrue]
      simp only [hb, ↓reduceIte, Option.map_some, Option.some.injEq]
      apply List.ext_getElem <;> simp
    · have hfalse : ((List.range P.numRows).all fun r ↦ decide (P.rhs.getD r 0 = 0)) = false :=
        Bool.eq_false_iff.mpr (mt hzero_iff.mp hb)
      rw [hfalse]
      simp [hb]
  by_cases hs0 : s = 0
  · simp only [hs0, ↓reduceIte]
    exact hzero_eq
  · simp only [hs0, ↓reduceIte]
    rw [hzero_eq, ← finRange_map_val, List.foldl_map]
    generalize (if P.toRhs = 0 then some (0 : Fin P.numCols → ℕ) else none) = init
    induction List.finRange P.numCols generalizing init with
    | nil => rfl
    | cons i tl ih =>
      simp only [List.foldl_cons]
      rw [baseColCandidateList_eq_map, pickBestList_ofFn]
      exact ih _

end ListHelpers

section PolyTimeHelpers

private theorem boolOr_poly {α : Type} {encIn : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f encIn encBool) (hg : ComputableInPolyTime g encIn encBool) :
    ComputableInPolyTime (fun x ↦ f x || g x) encIn encBool :=
  (ite hf (const true) hg).of_enc_eq fun x ↦ congrArg encBool (by cases f x <;> rfl)

private theorem boolAnd_poly {α : Type} {encIn : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f encIn encBool) (hg : ComputableInPolyTime g encIn encBool) :
    ComputableInPolyTime (fun x ↦ f x && g x) encIn encBool :=
  (ite hf hg (const false)).of_enc_eq fun x ↦ congrArg encBool (by cases f x <;> rfl)

/-- Poly-time certificate for `optionJoin`. -/
theorem optionJoin_poly {α : Type} (encA : α ↪ List Bool) :
    ComputableInPolyTime (optionJoin (α := α)) (encOption (encOption encA)) (encOption encA) := by
  unfold optionJoin
  refine optionElimWithInput (ComputableInPolyTime.id' (encIn := encOption (encOption encA)))
    (const none) (snd _ _)

/-- Poly-time certificate for `natPowUnary`. -/
theorem natPowUnary_poly :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ natPowUnary p.1 p.2)
      (encPair encNat encUnary) encNat := by
  unfold natPowUnary
  fun_prop

/-- Compositional poly-time certificate for `natPowUnary`. -/
theorem natPowUnary_poly' {α : Type} {encIn : α ↪ List Bool} {a m : α → ℕ}
    (ha : ComputableInPolyTime a encIn encNat)
    (hm : ComputableInPolyTime m encIn encUnary) :
    ComputableInPolyTime (fun x ↦ natPowUnary (a x) (m x)) encIn encNat :=
  natPowUnary_poly.comp (ha.prod hm)

/-- Poly-time certificate for `vecAddList`. -/
theorem vecAddList_poly :
    ComputableInPolyTime (fun p : ℕ × List ℕ × List ℕ ↦ vecAddList p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair (encList encNat) (encList encNat))) (encList encNat) := by
  unfold vecAddList
  refine mapWithInput (unary_range' (fst _ _)) ?_
  have h1 : ComputableInPolyTime
      (fun p : (ℕ × List ℕ × List ℕ) × ℕ ↦ p.1.2.1.getD p.2 0)
      (encPair (encPair encUnary (encPair (encList encNat) (encList encNat))) encUnary) encNat :=
    listGetDWithInput (by fun_prop) (by fun_prop) 0
  have h2 : ComputableInPolyTime
      (fun p : (ℕ × List ℕ × List ℕ) × ℕ ↦ p.1.2.2.getD p.2 0)
      (encPair (encPair encUnary (encPair (encList encNat) (encList encNat))) encUnary) encNat :=
    listGetDWithInput (by fun_prop) (by fun_prop) 0
  fun_prop

/-- Poly-time certificate for `vecSubList`. -/
theorem vecSubList_poly :
    ComputableInPolyTime (fun p : ℕ × List ℤ × List ℤ ↦ vecSubList p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair (encList encIntBin) (encList encIntBin))) (encList encIntBin) := by
  unfold vecSubList
  refine mapWithInput (unary_range' (fst _ _)) ?_
  have h1 : ComputableInPolyTime
      (fun p : (ℕ × List ℤ × List ℤ) × ℕ ↦ p.1.2.1.getD p.2 0)
      (encPair (encPair encUnary (encPair (encList encIntBin) (encList encIntBin))) encUnary)
      encIntBin :=
    listGetDWithInput (by fun_prop) (by fun_prop) 0
  have h2 : ComputableInPolyTime
      (fun p : (ℕ × List ℤ × List ℤ) × ℕ ↦ p.1.2.2.getD p.2 0)
      (encPair (encPair encUnary (encPair (encList encIntBin) (encList encIntBin))) encUnary)
      encIntBin :=
    listGetDWithInput (by fun_prop) (by fun_prop) 0
  fun_prop

/-- Poly-time certificate for `objValList`. -/
theorem objValList_poly :
    ComputableInPolyTime (fun p : ℕ × List ℤ × List ℕ ↦ objValList p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair (encList encIntBin) (encList encNat))) encIntBin := by
  unfold objValList
  let encP := encPair encUnary (encPair (encList encIntBin) (encList encNat))
  have h1 : ComputableInPolyTime (fun p : ℕ × List ℤ × List ℕ ↦ p.1) encP encUnary :=
    fst encUnary (encPair (encList encIntBin) (encList encNat))
  have h2 : ComputableInPolyTime (fun p : ℕ × List ℤ × List ℕ ↦ p.2.1) encP (encList encIntBin) :=
    (fst (encList encIntBin) (encList encNat)).comp
      (snd encUnary (encPair (encList encIntBin) (encList encNat)))
  have h3 : ComputableInPolyTime (fun p : ℕ × List ℤ × List ℕ ↦ p.2.2) encP (encList encNat) :=
    (snd (encList encIntBin) (encList encNat)).comp
      (snd encUnary (encPair (encList encIntBin) (encList encNat)))
  have hmap : ComputableInPolyTime
      (fun p : ℕ × List ℤ × List ℕ ↦ p.2.2.map (fun k : ℕ ↦ (k : ℤ)))
      encP (encList encIntBin) :=
    mapWithInput h3 (intBin_natCast.comp (snd encP encNat))
  exact ComputableInPolyTime.listDotProduct.comp (h1.prod (h2.prod hmap))

/-- Poly-time certificate for `listNatSum`. -/
theorem listNatSum_poly :
    ComputableInPolyTime listNatSum (encList encNat) encNat := by
  unfold listNatSum
  have hmap : ComputableInPolyTime (fun x : List ℕ ↦ x.map (fun k : ℕ ↦ (k : ℤ)))
      (encList encNat) (encList encIntBin) :=
    mapWithInput (by fun_prop) (by fun_prop)
  exact intBin_toNat.comp (intBin_sum.comp hmap)

/-- Poly-time certificate for `lexLTList`. -/
theorem lexLTList_poly :
    ComputableInPolyTime (fun p : ℕ × List ℕ × List ℕ ↦ lexLTList p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair (encList encNat) (encList encNat))) encBool := by
  unfold lexLTList
  let encP := encPair encUnary (encPair (encList encNat) (encList encNat))
  let encQ := encPair encP encUnary
  have hpx : ComputableInPolyTime (fun q : (ℕ × List ℕ × List ℕ) × ℕ ↦ q.1.2.1)
      encQ (encList encNat) :=
    ((fst (encList encNat) (encList encNat)).comp
      (snd encUnary (encPair (encList encNat) (encList encNat)))).comp (fst encP encUnary)
  have hpy : ComputableInPolyTime (fun q : (ℕ × List ℕ × List ℕ) × ℕ ↦ q.1.2.2)
      encQ (encList encNat) :=
    ((snd (encList encNat) (encList encNat)).comp
      (snd encUnary (encPair (encList encNat) (encList encNat)))).comp (fst encP encUnary)
  have h1 : ComputableInPolyTime (fun q : (ℕ × List ℕ × List ℕ) × ℕ ↦ q.1.2.1.getD q.2 0)
      encQ encNat := listGetDWithInput hpx (snd encP encUnary) 0
  have h2 : ComputableInPolyTime (fun q : (ℕ × List ℕ × List ℕ) × ℕ ↦ q.1.2.2.getD q.2 0)
      encQ encNat := listGetDWithInput hpy (snd encP encUnary) 0
  have hfind : ComputableInPolyTime
      (fun p : ℕ × List ℕ × List ℕ ↦
        (List.range p.1).find? fun j ↦ decide (p.2.1.getD j 0 ≠ p.2.2.getD j 0))
      encP (encOption encUnary) := by
    refine findWithInput (unary_range' (fst _ _)) ?_
    have hlt1 : ComputableInPolyTime
        (fun q : (ℕ × List ℕ × List ℕ) × ℕ ↦ decide (q.1.2.1.getD q.2 0 < q.1.2.2.getD q.2 0))
        encQ encBool := binary_lt.comp (h1.prod h2)
    have hlt2 : ComputableInPolyTime
        (fun q : (ℕ × List ℕ × List ℕ) × ℕ ↦ decide (q.1.2.2.getD q.2 0 < q.1.2.1.getD q.2 0))
        encQ encBool := binary_lt.comp (h2.prod h1)
    exact (boolOr_poly hlt1 hlt2).of_enc_eq fun q ↦ congrArg encBool <| by
      rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      omega
  refine optionElimWithInput hfind (const false) ?_
  exact binary_lt.comp (h1.prod h2)

/-- Poly-time certificate for `isBetterList`. -/
theorem isBetterList_poly :
    ComputableInPolyTime
      (fun p : (ℕ × List ℤ) × List ℕ × Option (List ℕ) ↦ isBetterList p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary (encList encIntBin))
        (encPair (encList encNat) (encOption (encList encNat)))) encBool := by
  unfold isBetterList
  let encP := encPair (encPair encUnary (encList encIntBin))
    (encPair (encList encNat) (encOption (encList encNat)))
  let encQ := encPair encP (encList encNat)
  have hcur : ComputableInPolyTime
      (fun p : (ℕ × List ℤ) × List ℕ × Option (List ℕ) ↦ p.2.2)
      encP (encOption (encList encNat)) :=
    (snd (encList encNat) (encOption (encList encNat))).comp
      (snd (encPair encUnary (encList encIntBin))
        (encPair (encList encNat) (encOption (encList encNat))))
  refine optionElimWithInput hcur (const true) ?_
  have hq1 : ComputableInPolyTime
      (fun q : ((ℕ × List ℤ) × List ℕ × Option (List ℕ)) × List ℕ ↦ q.1) encQ encP :=
    fst encP (encList encNat)
  have hn : ComputableInPolyTime
      (fun q : ((ℕ × List ℤ) × List ℕ × Option (List ℕ)) × List ℕ ↦ q.1.1.1) encQ encUnary :=
    ((fst encUnary (encList encIntBin)).comp (fst _ _)).comp hq1
  have hc : ComputableInPolyTime
      (fun q : ((ℕ × List ℤ) × List ℕ × Option (List ℕ)) × List ℕ ↦ q.1.1.2)
      encQ (encList encIntBin) :=
    ((snd encUnary (encList encIntBin)).comp (fst _ _)).comp hq1
  have hcand : ComputableInPolyTime
      (fun q : ((ℕ × List ℤ) × List ℕ × Option (List ℕ)) × List ℕ ↦ q.1.2.1)
      encQ (encList encNat) :=
    ((fst (encList encNat) (encOption (encList encNat))).comp (snd _ _)).comp hq1
  have hz : ComputableInPolyTime
      (fun q : ((ℕ × List ℤ) × List ℕ × Option (List ℕ)) × List ℕ ↦ q.2)
      encQ (encList encNat) := snd encP (encList encNat)
  have hvc : ComputableInPolyTime
      (fun q : ((ℕ × List ℤ) × List ℕ × Option (List ℕ)) × List ℕ ↦
        objValList q.1.1.1 q.1.1.2 q.1.2.1) encQ encIntBin :=
    objValList_poly.comp (hn.prod (hc.prod hcand))
  have hvz : ComputableInPolyTime
      (fun q : ((ℕ × List ℤ) × List ℕ × Option (List ℕ)) × List ℕ ↦
        objValList q.1.1.1 q.1.1.2 q.2) encQ encIntBin :=
    objValList_poly.comp (hn.prod (hc.prod hz))
  have hlex : ComputableInPolyTime
      (fun q : ((ℕ × List ℤ) × List ℕ × Option (List ℕ)) × List ℕ ↦
        lexLTList q.1.1.1 q.1.2.1 q.2) encQ encBool :=
    lexLTList_poly.comp (hn.prod (hcand.prod hz))
  have hlt : ComputableInPolyTime
      (fun q : ((ℕ × List ℤ) × List ℕ × Option (List ℕ)) × List ℕ ↦
        decide (objValList q.1.1.1 q.1.1.2 q.1.2.1 < objValList q.1.1.1 q.1.1.2 q.2))
      encQ encBool := intBin_lt.comp (hvc.prod hvz)
  have heq : ComputableInPolyTime
      (fun q : ((ℕ × List ℤ) × List ℕ × Option (List ℕ)) × List ℕ ↦
        decide (objValList q.1.1.1 q.1.1.2 q.1.2.1 = objValList q.1.1.1 q.1.1.2 q.2))
      encQ encBool :=
    (boolAnd_poly (intBin_le.comp (hvc.prod hvz)) (intBin_le.comp (hvz.prod hvc))).of_enc_eq
      fun q ↦ congrArg encBool <| by
        rw [Bool.eq_iff_iff]
        simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
        omega
  exact boolOr_poly hlt (boolAnd_poly heq hlex)

/-- Poly-time certificate for `pickBestList`. -/
theorem pickBestList_poly :
    ComputableInPolyTime
      (fun p : (ℕ × List ℤ) × Option (List ℕ) × Option (List ℕ) ↦
        pickBestList p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary (encList encIntBin))
        (encPair (encOption (encList encNat)) (encOption (encList encNat))))
      (encOption (encList encNat)) := by
  unfold pickBestList
  let encP := encPair (encPair encUnary (encList encIntBin))
    (encPair (encOption (encList encNat)) (encOption (encList encNat)))
  let encQ := encPair encP (encList encNat)
  have hcurP : ComputableInPolyTime
      (fun p : (ℕ × List ℤ) × Option (List ℕ) × Option (List ℕ) ↦ p.2.1)
      encP (encOption (encList encNat)) :=
    (fst _ _).comp (snd _ _)
  have hcandP : ComputableInPolyTime
      (fun p : (ℕ × List ℤ) × Option (List ℕ) × Option (List ℕ) ↦ p.2.2)
      encP (encOption (encList encNat)) :=
    (snd _ _).comp (snd _ _)
  refine optionElimWithInput hcandP hcurP ?_
  have hq1 : ComputableInPolyTime
      (fun q : ((ℕ × List ℤ) × Option (List ℕ) × Option (List ℕ)) × List ℕ ↦ q.1) encQ encP :=
    fst encP (encList encNat)
  have hnc : ComputableInPolyTime
      (fun q : ((ℕ × List ℤ) × Option (List ℕ) × Option (List ℕ)) × List ℕ ↦ q.1.1)
      encQ (encPair encUnary (encList encIntBin)) := (fst _ _).comp hq1
  have hcur : ComputableInPolyTime
      (fun q : ((ℕ × List ℤ) × Option (List ℕ) × Option (List ℕ)) × List ℕ ↦ q.1.2.1)
      encQ (encOption (encList encNat)) := hcurP.comp hq1
  have hx : ComputableInPolyTime
      (fun q : ((ℕ × List ℤ) × Option (List ℕ) × Option (List ℕ)) × List ℕ ↦ q.2)
      encQ (encList encNat) := snd encP (encList encNat)
  have hbet : ComputableInPolyTime
      (fun q : ((ℕ × List ℤ) × Option (List ℕ) × Option (List ℕ)) × List ℕ ↦
        isBetterList q.1.1.1 q.1.1.2 q.2 q.1.2.1) encQ encBool :=
    isBetterList_poly.comp (hnc.prod (hx.prod hcur))
  exact ite hbet ((optionSome (encList encNat)).comp hx) hcur

/-- Poly-time certificate for `decodeBoxList`. -/
theorem decodeBoxList_poly :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ ↦ decodeBoxList p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encNat encNat)) (encList encIntBin) := by
  unfold decodeBoxList
  refine mapWithInput (unary_range' (fst _ _)) ?_
  let encP := encPair encUnary (encPair encNat encNat)
  let encQ := encPair encP encUnary
  have hB : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ) × ℕ ↦ q.1.2.1) encQ encNat :=
    ((fst encNat encNat).comp (snd encUnary (encPair encNat encNat))).comp (fst encP encUnary)
  have hidx : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ) × ℕ ↦ q.1.2.2) encQ encNat :=
    ((snd encNat encNat).comp (snd encUnary (encPair encNat encNat))).comp (fst encP encUnary)
  have hr : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ) × ℕ ↦ q.2) encQ encUnary :=
    snd encP encUnary
  have hbase : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ) × ℕ ↦ 2 * q.1.2.1 + 1) encQ encNat :=
    binary_add.comp ((binary_mul.comp ((const 2).prod hB)).prod (const 1))
  have hpow : ComputableInPolyTime
      (fun q : (ℕ × ℕ × ℕ) × ℕ ↦ natPowUnary (2 * q.1.2.1 + 1) q.2) encQ encNat :=
    natPowUnary_poly' hbase hr
  have hdiv : ComputableInPolyTime
      (fun q : (ℕ × ℕ × ℕ) × ℕ ↦ q.1.2.2 / natPowUnary (2 * q.1.2.1 + 1) q.2) encQ encNat :=
    binary_div.comp (hidx.prod hpow)
  have hdig : ComputableInPolyTime
      (fun q : (ℕ × ℕ × ℕ) × ℕ ↦
        (q.1.2.2 / natPowUnary (2 * q.1.2.1 + 1) q.2) % (2 * q.1.2.1 + 1)) encQ encNat :=
    binary_mod' hdiv hbase
  have hdigZ : ComputableInPolyTime
      (fun q : (ℕ × ℕ × ℕ) × ℕ ↦
        (((q.1.2.2 / natPowUnary (2 * q.1.2.1 + 1) q.2) % (2 * q.1.2.1 + 1) : ℕ) : ℤ))
      encQ encIntBin := intBin_natCast.comp hdig
  have hBZ : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ) × ℕ ↦ (q.1.2.1 : ℤ)) encQ encIntBin :=
    intBin_natCast.comp hB
  exact intBin_sub.comp (hdigZ.prod hBZ)

/-- Poly-time certificate for `baseColCandidateList`. -/
theorem baseColCandidateList_poly :
    ComputableInPolyTime (fun p : (EqILPInput × ℕ) × ℕ ↦ baseColCandidateList p.1.1 p.1.2 p.2)
      (encPair (encPair EqILPInput.enc encNat) encUnary) (encOption (encList encNat)) := by
  unfold baseColCandidateList
  let encP := encPair (encPair EqILPInput.enc encNat) encUnary
  let encQ := encPair encP encUnary
  have hprogP : ComputableInPolyTime (fun p : (EqILPInput × ℕ) × ℕ ↦ p.1.1) encP EqILPInput.enc :=
    (fst EqILPInput.enc encNat).comp (fst (encPair EqILPInput.enc encNat) encUnary)
  have hnumRowsP : ComputableInPolyTime (fun p : (EqILPInput × ℕ) × ℕ ↦ p.1.1.numRows)
      encP encUnary := EqILPInput.enc_numRows_polyTime hprogP
  have hprogQ : ComputableInPolyTime (fun p : ((EqILPInput × ℕ) × ℕ) × ℕ ↦ p.1.1.1)
      encQ EqILPInput.enc := hprogP.comp (fst encP encUnary)
  have hsigQ : ComputableInPolyTime (fun p : ((EqILPInput × ℕ) × ℕ) × ℕ ↦ p.1.1.2)
      encQ encNat := ((snd EqILPInput.enc encNat).comp (fst _ _)).comp (fst encP encUnary)
  have hiQ : ComputableInPolyTime (fun p : ((EqILPInput × ℕ) × ℕ) × ℕ ↦ p.1.2)
      encQ encUnary := (snd (encPair EqILPInput.enc encNat) encUnary).comp (fst encP encUnary)
  have hrQ : ComputableInPolyTime (fun p : ((EqILPInput × ℕ) × ℕ) × ℕ ↦ p.2)
      encQ encUnary := snd encP encUnary
  have hrowsQ : ComputableInPolyTime (fun p : ((EqILPInput × ℕ) × ℕ) × ℕ ↦ p.1.1.1.rows)
      encQ (encList (encList encIntBin)) := EqILPInput.enc_rows_polyTime hprogQ
  have hrhsQ : ComputableInPolyTime (fun p : ((EqILPInput × ℕ) × ℕ) × ℕ ↦ p.1.1.1.rhs)
      encQ (encList encIntBin) := EqILPInput.enc_rhs_polyTime hprogQ
  have ha : ComputableInPolyTime
      (fun p : ((EqILPInput × ℕ) × ℕ) × ℕ ↦ (p.1.1.1.rows.getD p.2 []).getD p.1.2 0)
      encQ encIntBin :=
    listGetDWithInput (listGetDWithInput hrowsQ hrQ []) hiQ 0
  have hfind : ComputableInPolyTime
      (fun p : (EqILPInput × ℕ) × ℕ ↦
        (List.range p.1.1.numRows).find? fun r ↦
          decide ((p.1.1.rows.getD r []).getD p.2 0 ≠ 0))
      encP (encOption encUnary) := by
    refine findWithInput (unary_range' hnumRowsP) ?_
    have hlt1 := intBin_lt.comp (ha.prod (const (0 : ℤ)))
    have hlt2 := intBin_lt.comp ((const (0 : ℤ)).prod ha)
    exact (boolOr_poly hlt1 hlt2).of_enc_eq fun p ↦ congrArg encBool <| by
      rw [Bool.eq_iff_iff]
      simp only [Function.comp_apply, Bool.or_eq_true, decide_eq_true_eq]
      omega
  refine optionElimWithInput hfind (const none) ?_
  have hbr : ComputableInPolyTime
      (fun p : ((EqILPInput × ℕ) × ℕ) × ℕ ↦ p.1.1.1.rhs.getD p.2 0) encQ encIntBin :=
    listGetDWithInput hrhsQ hrQ 0
  have hz : ComputableInPolyTime
      (fun p : ((EqILPInput × ℕ) × ℕ) × ℕ ↦
        (p.1.1.1.rhs.getD p.2 0).natAbs / ((p.1.1.1.rows.getD p.2 []).getD p.1.2 0).natAbs)
      encQ encNat :=
    binary_div.comp ((intBin_natAbs.comp hbr).prod (intBin_natAbs.comp ha))
  have hzle : ComputableInPolyTime
      (fun p : ((EqILPInput × ℕ) × ℕ) × ℕ ↦
        decide ((p.1.1.1.rhs.getD p.2 0).natAbs /
          ((p.1.1.1.rows.getD p.2 []).getD p.1.2 0).natAbs ≤ p.1.1.2))
      encQ encBool := binary_le.comp (hz.prod hsigQ)
  have hall : ComputableInPolyTime
      (fun p : ((EqILPInput × ℕ) × ℕ) × ℕ ↦
        (List.range p.1.1.1.numRows).all fun r' ↦
          decide ((p.1.1.1.rows.getD r' []).getD p.1.2 0 *
            (((p.1.1.1.rhs.getD p.2 0).natAbs /
              ((p.1.1.1.rows.getD p.2 []).getD p.1.2 0).natAbs : ℕ) : ℤ) =
            p.1.1.1.rhs.getD r' 0))
      encQ encBool := by
    refine allWithInput (unary_range' (EqILPInput.enc_numRows_polyTime hprogQ)) ?_
    let encR := encPair encQ encUnary
    have hqR := fst encQ encUnary
    have hr'R := snd encQ encUnary
    have ha' : ComputableInPolyTime
        (fun q : (((EqILPInput × ℕ) × ℕ) × ℕ) × ℕ ↦ (q.1.1.1.1.rows.getD q.2 []).getD q.1.1.2 0)
        encR encIntBin :=
      listGetDWithInput (listGetDWithInput (hrowsQ.comp hqR) hr'R []) (hiQ.comp hqR) 0
    have hb' : ComputableInPolyTime
        (fun q : (((EqILPInput × ℕ) × ℕ) × ℕ) × ℕ ↦ q.1.1.1.1.rhs.getD q.2 0)
        encR encIntBin := listGetDWithInput (hrhsQ.comp hqR) hr'R 0
    have hlhs : ComputableInPolyTime
        (fun q : (((EqILPInput × ℕ) × ℕ) × ℕ) × ℕ ↦
          (q.1.1.1.1.rows.getD q.2 []).getD q.1.1.2 0 *
            (((q.1.1.1.1.rhs.getD q.1.2 0).natAbs /
              ((q.1.1.1.1.rows.getD q.1.2 []).getD q.1.1.2 0).natAbs : ℕ) : ℤ))
        encR encIntBin := intBin_mul.comp (ha'.prod (intBin_natCast.comp (hz.comp hqR)))
    exact (boolAnd_poly (intBin_le.comp (hlhs.prod hb'))
      (intBin_le.comp (hb'.prod hlhs))).of_enc_eq fun q ↦ congrArg encBool <| by
        rw [Bool.eq_iff_iff]
        simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
        omega
  have hvec : ComputableInPolyTime
      (fun p : ((EqILPInput × ℕ) × ℕ) × ℕ ↦
        (List.range p.1.1.1.numCols).map fun j ↦
          if j = p.1.2 then
            (p.1.1.1.rhs.getD p.2 0).natAbs / ((p.1.1.1.rows.getD p.2 []).getD p.1.2 0).natAbs
          else 0)
      encQ (encList encNat) := by
    refine mapWithInput (unary_range' (EqILPInput.enc_numCols_polyTime hprogQ)) ?_
    let encR := encPair encQ encUnary
    have hqR := fst encQ encUnary
    have hjR := snd encQ encUnary
    have hcond : ComputableInPolyTime
        (fun q : (((EqILPInput × ℕ) × ℕ) × ℕ) × ℕ ↦ decide (q.2 = q.1.1.2)) encR encBool :=
      (boolAnd_poly (unary_le.comp (hjR.prod (hiQ.comp hqR)))
        (unary_le.comp ((hiQ.comp hqR).prod hjR))).of_enc_eq fun q ↦ congrArg encBool <| by
          rw [Bool.eq_iff_iff]
          simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
          omega
    exact (ite hcond (hz.comp hqR) (const 0)).of_enc_eq fun q ↦ congrArg encNat <| by
      by_cases h : q.2 = q.1.1.2 <;> simp [h]
  exact (ite (boolAnd_poly hzle hall)
    ((optionSome (encList encNat)).comp hvec) (const none)).of_enc_eq fun p ↦
      congrArg (encOption (encList encNat)) <| by
        simp only [Bool.and_eq_true]
        split_ifs <;> rfl

/-- Poly-time certificate for `branchBaseList`. -/
theorem branchBaseList_poly :
    ComputableInPolyTime (fun p : (EqILPInput × ℕ) × ℕ ↦ branchBaseList p.1.1 p.1.2 p.2)
      (encPair (encPair EqILPInput.enc encNat) encNat) (encOption (encList encNat)) := by
  unfold branchBaseList
  let encP := encPair (encPair EqILPInput.enc encNat) encNat
  have hprogP : ComputableInPolyTime (fun p : (EqILPInput × ℕ) × ℕ ↦ p.1.1) encP EqILPInput.enc :=
    (fst EqILPInput.enc encNat).comp (fst (encPair EqILPInput.enc encNat) encNat)
  have hnumRowsP : ComputableInPolyTime (fun p : (EqILPInput × ℕ) × ℕ ↦ p.1.1.numRows)
      encP encUnary := EqILPInput.enc_numRows_polyTime hprogP
  have hnumColsP : ComputableInPolyTime (fun p : (EqILPInput × ℕ) × ℕ ↦ p.1.1.numCols)
      encP encUnary := EqILPInput.enc_numCols_polyTime hprogP
  have hisZero : ComputableInPolyTime
      (fun p : (EqILPInput × ℕ) × ℕ ↦
        (List.range p.1.1.numRows).all fun r ↦ decide (p.1.1.rhs.getD r 0 = 0))
      encP encBool := by
    refine allWithInput (unary_range' hnumRowsP) ?_
    let encQ := encPair encP encUnary
    have hbr : ComputableInPolyTime
        (fun q : ((EqILPInput × ℕ) × ℕ) × ℕ ↦ q.1.1.1.rhs.getD q.2 0) encQ encIntBin :=
      listGetDWithInput ((EqILPInput.enc_rhs_polyTime hprogP).comp (fst encP encUnary))
        (snd encP encUnary) 0
    exact (boolAnd_poly (intBin_le.comp (hbr.prod (const (0 : ℤ))))
      (intBin_le.comp ((const (0 : ℤ)).prod hbr))).of_enc_eq fun q ↦ congrArg encBool <| by
        rw [Bool.eq_iff_iff]
        simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
        omega
  have hzeroCand : ComputableInPolyTime
      (fun p : (EqILPInput × ℕ) × ℕ ↦
        if (List.range p.1.1.numRows).all (fun r ↦ decide (p.1.1.rhs.getD r 0 = 0)) then
          some (List.replicate p.1.1.numCols 0)
        else none)
      encP (encOption (encList encNat)) := by
    have hrep : ComputableInPolyTime
        (fun p : (EqILPInput × ℕ) × ℕ ↦ List.replicate p.1.1.numCols (0 : ℕ))
        encP (encList encNat) :=
      ComputableInPolyTime.replicate hnumColsP (const 0)
    exact ite hisZero ((optionSome (encList encNat)).comp hrep) (const none)
  have hfold : ComputableInPolyTime
      (fun p : (EqILPInput × ℕ) × ℕ ↦
        (List.range p.1.1.numCols).foldl
          (fun acc i ↦ pickBestList p.1.1.numCols p.1.1.obj acc
            (baseColCandidateList p.1.1 p.1.2 i))
          (if (List.range p.1.1.numRows).all (fun r ↦ decide (p.1.1.rhs.getD r 0 = 0)) then
            some (List.replicate p.1.1.numCols 0)
          else none))
      encP (encOption (encList encNat)) := by
    have hbound : PolyBounded (fun p : (EqILPInput × ℕ) × ℕ ↦ (encP p).length)
        (fun p ↦ p.1.1.numCols * (2 * (encNat p.1.2).length + 3) + 4) := by
      refine PolyBounded.of_forall_le 10 2 fun p ↦ ?_
      have hcols : p.1.1.numCols ≤ (EqILPInput.enc p.1.1).length :=
        (List.length_replicate (n := p.1.1.numCols) (a := true)).symm.trans_le
          (EqILPInput.enc_numCols_length_le p.1.1)
      have hlen1 : (EqILPInput.enc p.1.1).length ≤ (encPair EqILPInput.enc encNat p.1).length := by
        simp only [length_encPair]; omega
      have hlen2 : (encPair EqILPInput.enc encNat p.1).length ≤ (encP p).length := by
        simp only [encP, length_encPair]; omega
      have hsig : (encNat p.1.2).length ≤ (encP p).length := by
        simp only [encP, length_encPair]; omega
      nlinarith
    have hstep : ComputableInPolyTime
        (fun q : (((EqILPInput × ℕ) × ℕ) × Option (List ℕ)) × ℕ ↦
          pickBestList q.1.1.1.1.numCols q.1.1.1.1.obj q.1.2
            (baseColCandidateList q.1.1.1.1 q.1.1.1.2 q.2))
        (encPair (encPair encP (encOption (encList encNat))) encUnary)
        (encOption (encList encNat)) := by
      let encS := encPair (encPair encP (encOption (encList encNat))) encUnary
      have hpS : ComputableInPolyTime
          (fun q : (((EqILPInput × ℕ) × ℕ) × Option (List ℕ)) × ℕ ↦ q.1.1) encS encP :=
        (fst encP (encOption (encList encNat))).comp (fst _ _)
      have haccS : ComputableInPolyTime
          (fun q : (((EqILPInput × ℕ) × ℕ) × Option (List ℕ)) × ℕ ↦ q.1.2)
          encS (encOption (encList encNat)) :=
        (snd encP (encOption (encList encNat))).comp (fst _ _)
      have hiS : ComputableInPolyTime
          (fun q : (((EqILPInput × ℕ) × ℕ) × Option (List ℕ)) × ℕ ↦ q.2) encS encUnary :=
        snd _ _
      have hp1S : ComputableInPolyTime
          (fun q : (((EqILPInput × ℕ) × ℕ) × Option (List ℕ)) × ℕ ↦ q.1.1.1)
          encS (encPair EqILPInput.enc encNat) := (fst _ _).comp hpS
      have hcand : ComputableInPolyTime
          (fun q : (((EqILPInput × ℕ) × ℕ) × Option (List ℕ)) × ℕ ↦
            baseColCandidateList q.1.1.1.1 q.1.1.1.2 q.2) encS (encOption (encList encNat)) :=
        baseColCandidateList_poly.comp (hp1S.prod hiS)
      have hnc : ComputableInPolyTime
          (fun q : (((EqILPInput × ℕ) × ℕ) × Option (List ℕ)) × ℕ ↦
            (q.1.1.1.1.numCols, q.1.1.1.1.obj))
          encS (encPair encUnary (encList encIntBin)) :=
        (hnumColsP.comp hpS).prod (EqILPInput.enc_obj_polyTime (hprogP.comp hpS))
      exact pickBestList_poly.comp (hnc.prod (haccS.prod hcand))
    refine foldlWith (ComputableInPolyTime.id' (encIn := encP)) (unary_range' hnumColsP)
      hzeroCand hstep hbound fun p i _ ↦ ?_
    have hinv : ∀ l : List ℕ,
        let acc := l.foldl (fun acc j ↦ pickBestList p.1.1.numCols p.1.1.obj acc
          (baseColCandidateList p.1.1 p.1.2 j))
          (if (List.range p.1.1.numRows).all (fun r ↦ decide (p.1.1.rhs.getD r 0 = 0)) then
            some (List.replicate p.1.1.numCols 0)
          else none)
        ∀ xs, acc = some xs → xs.length = p.1.1.numCols ∧ ∀ v ∈ xs, v ≤ p.1.2 := by
      have hstep_inv : ∀ (acc : Option (List ℕ)) (j : ℕ),
          (∀ xs, acc = some xs → xs.length = p.1.1.numCols ∧ ∀ v ∈ xs, v ≤ p.1.2) →
          ∀ xs, pickBestList p.1.1.numCols p.1.1.obj acc (baseColCandidateList p.1.1 p.1.2 j) =
            some xs → xs.length = p.1.1.numCols ∧ ∀ v ∈ xs, v ≤ p.1.2 := by
        intro acc j hinv_acc xs hxs
        unfold pickBestList at hxs
        cases hc : baseColCandidateList p.1.1 p.1.2 j with
        | none => rw [hc] at hxs; exact hinv_acc xs hxs
        | some cand =>
          rw [hc] at hxs
          simp only [Option.elim_some] at hxs
          split_ifs at hxs
          · injection hxs with hxs; subst hxs
            unfold baseColCandidateList at hc
            cases hfind : (List.range p.1.1.numRows).find? (fun r ↦
                decide ((p.1.1.rows.getD r []).getD j 0 ≠ 0)) with
            | none => rw [hfind] at hc; cases hc
            | some r =>
              rw [hfind] at hc
              simp only [Option.elim_some] at hc
              split_ifs at hc with hchk
              · injection hc with hc; subst hc
                have hle : (p.1.1.rhs.getD r 0).natAbs /
                    ((p.1.1.rows.getD r []).getD j 0).natAbs ≤ p.1.2 :=
                  of_decide_eq_true ((Bool.and_eq_true _ _).mp hchk).1
                refine ⟨by simp, fun v hv ↦ ?_⟩
                rcases List.mem_map.mp hv with ⟨k, _, rfl⟩
                split_ifs <;> omega
          · exact hinv_acc xs hxs
      have hgen : ∀ (l : List ℕ) (init : Option (List ℕ)),
          (∀ xs, init = some xs → xs.length = p.1.1.numCols ∧ ∀ v ∈ xs, v ≤ p.1.2) →
          ∀ xs, l.foldl (fun acc j ↦ pickBestList p.1.1.numCols p.1.1.obj acc
            (baseColCandidateList p.1.1 p.1.2 j)) init = some xs →
            xs.length = p.1.1.numCols ∧ ∀ v ∈ xs, v ≤ p.1.2 := by
        intro l
        induction l with
        | nil => intro init hinit; exact hinit
        | cons j tl ih =>
          intro init hinit
          simp only [List.foldl_cons]
          exact ih _ (hstep_inv init j hinit)
      intro l
      refine hgen l _ fun xs hxs ↦ ?_
      split_ifs at hxs
      · injection hxs with hxs; subst hxs
        exact ⟨List.length_replicate, fun v hv ↦ by rw [List.mem_replicate] at hv; omega⟩
    have hacc_inv := hinv ((List.range p.1.1.numCols).take i)
    generalize ((List.range p.1.1.numCols).take i).foldl _ _ = acc at hacc_inv ⊢
    cases acc with
    | none => simp [encOption_none]
    | some xs =>
      obtain ⟨hlen, hle⟩ := hacc_inv xs rfl
      simp only [encOption_some, List.length_cons, length_encList]
      have hsum : (xs.map fun v ↦ 2 * (encNat v).length + 1).sum ≤
          xs.length * (2 * (encNat p.1.2).length + 1) := by
        calc (xs.map fun v ↦ 2 * (encNat v).length + 1).sum
            ≤ (xs.map fun v ↦ 2 * (encNat v).length + 1).length •
              (2 * (encNat p.1.2).length + 1) :=
              List.sum_le_length_nsmul _ _ fun k hk ↦ by
                rcases List.mem_map.mp hk with ⟨v, hv, rfl⟩
                have hsz : v.size ≤ p.1.2.size := Nat.size_le_size (hle v hv)
                simp only [encNat_length]
                omega
          _ = xs.length * (2 * (encNat p.1.2).length + 1) := by simp [smul_eq_mul]
      rw [hlen] at hsum
      nlinarith
  have hs0 : ComputableInPolyTime (fun p : (EqILPInput × ℕ) × ℕ ↦ decide (p.2 = 0))
      encP encBool :=
    (binary_le.comp ((snd (encPair EqILPInput.enc encNat) encNat).prod (const 0))).of_enc_eq
      fun p ↦ congrArg encBool (by simp)
  exact (ite hs0 hzeroCand hfold).of_enc_eq fun p ↦
    congrArg (encOption (encList encNat)) <| by
      by_cases h : p.2 = 0 <;> simp [h]

end PolyTimeHelpers

end Papers.arxiv_2409_03681
